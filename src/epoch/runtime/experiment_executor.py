"""Engineering-valid execution of one common experiment schedule cell."""

from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from typing import Any

from epoch.runtime.executor import _child_environment, resolve_execution_command
from epoch.infrastructure.deadline import CellDeadline
from epoch.benchmarks.experiment_benchmark import (
    load_experiment_data,
    public_instances,
    score_experiment,
)
from epoch.runtime.experiment_native import prepare_common_experiment_workspace
from epoch.runtime.experiment_protocol import (
    ExecutionEvent,
    ExperimentSupervisor,
    PublicObservation,
    replay_candidate,
    replay_candidate_measured,
)
from epoch.control.outcome import ResearchClaim, ResearchOutcome
from epoch.infrastructure.proxy import (
    LocalOpenAIProxy,
    ProxyBroker,
    ProxyBudget,
    Transport,
)
from epoch.infrastructure.journal import TransportJournal
from epoch.infrastructure.parallel import CellDeferred
from epoch.infrastructure.recovery import PRE_RECOVERY_TERMINALIZATION_POLICY
from epoch.runtime.runtime_admission import replay_runtime_stress
from epoch.control.runner import PublicCellResult, ScheduleCell, materialize_public_workspace
from epoch.control.task import ResearchTaskPackage, seal_research_task
from epoch.infrastructure.transport import (
    EndToEndTransportPolicy,
    TransportPolicyType,
    load_transport_policy,
)
from epoch.core.canonical import canonical_json, content_id

@dataclass(frozen=True)
class EngineeringAudit:
    format: str
    version: int
    cell_id: str
    task_id: str
    method: str
    initial_candidate_sha256: str
    final_candidate_sha256: str | None
    admission_status: str
    admission_error: str | None
    rejected_candidate_sha256: str | None
    rejected_candidate_was_incumbent: bool
    admission_replay_hash: str | None
    semantic_responses: int
    native_status: str
    budget_stop_reason: str | None
    immutable_match: bool
    public_executions: int
    final_observation: dict[str, Any] | None
    bound_search_event: dict[str, Any] | None
    replay_hashes: tuple[str, ...]
    finalization_attempts: int
    error_class: str | None

class ProxyIntegrityFault(RuntimeError):
    """Terminal controller failure that must never be scored as method output."""

def _hash_file(path: Path) -> str:
    return sha256(path.read_bytes()).hexdigest()

def _immutable_table(task: ResearchTaskPackage, workspace: Path) -> dict[str, str]:
    return {
        relative: _hash_file(workspace / relative)
        for relative in task.artifact_contract.immutable_paths
    }

def _event_dict(event: ExecutionEvent | None) -> dict[str, Any] | None:
    return None if event is None else json.loads(canonical_json(event))

def _observation_dict(
    observation: PublicObservation | None,
) -> dict[str, Any] | None:
    if observation is None:
        return None
    return {"correct": observation.correct, "score": observation.score}

def _safe_record(workspace: Path, cell: ScheduleCell, native_status: str) -> Path:
    path = workspace / "research-record.json"
    if path.is_file() and not path.is_symlink():
        return path
    candidate = workspace / "experiment.py"
    payload = {
        "format": "epoch-common-experiment-record",
        "version": 1,
        "method": cell.method,
        "status": native_status,
        "selected_artifact": "experiment.py",
        "selected_candidate_sha256": (
            _hash_file(candidate) if candidate.is_file() and not candidate.is_symlink() else None
        ),
        "selected_public_score": None,
    }
    path.write_text(canonical_json(payload) + "\n", encoding="utf-8")
    return path

def _native_status(workspace: Path, method: str, returncode: int) -> tuple[str, str | None]:
    if method == "epoch":
        return ("completed" if returncode == 0 else "stopped", None)
    record = workspace / "research-record.json"
    try:
        payload = json.loads(record.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError):
        return "stopped", "NativeRecordFailure"
    status = payload.get("status")
    error = payload.get("error_class")
    if not isinstance(error, str) or not error.isidentifier():
        error = None
    return (status if status in {"completed", "stopped"} else "stopped", error)

def _task_transport_policy(task: ResearchTaskPackage) -> TransportPolicyType | None:
    payload = task.metadata.get("transport_policy")
    expected_hash = task.metadata.get("transport_policy_hash")
    if payload is None and expected_hash is None:
        return None
    if not isinstance(payload, dict) or not isinstance(expected_hash, str):
        raise ValueError("task transport policy binding is incomplete")
    policy = load_transport_policy(payload)
    if policy.policy_hash != expected_hash:
        raise ValueError("task transport policy hash mismatch")
    if task.limits.semantic_calls != policy.semantic_responses:
        raise ValueError("task semantic budget differs from transport policy")
    if task.limits.wall_ms != policy.cell_wall_ms:
        raise ValueError("task wall budget differs from transport policy")
    return policy

def _run_experiment(
    workspace: Path,
    environment: dict[str, str],
    *,
    out_dir: str | None = None,
    timeout: float,
    python_executable: Path | str = sys.executable,
) -> subprocess.CompletedProcess[bytes]:
    command = [str(python_executable), "experiment.py"]
    if out_dir is not None:
        command.append(f"--out_dir={out_dir}")
    return subprocess.run(
        command,
        cwd=workspace,
        env=environment,
        capture_output=True,
        timeout=timeout,
        check=False,
    )

def execute_common_experiment_cell(
    cell: ScheduleCell,
    task: ResearchTaskPackage,
    source_root: Path,
    run_root: Path,
    *,
    repo_root: Path,
    keys: tuple[str, ...],
    transport: Transport,
    credential_slots: tuple[int, ...] | None = None,
    journal: TransportJournal | None = None,
) -> PublicCellResult:
    """Run one public cell while the parent owns all execution observations."""
    if cell.task_id != task.task_id or cell.task_hash != seal_research_task(task):
        raise ValueError("executor task does not match schedule cell")
    recoverable_transport = (
        task.metadata.get("recovery_policy_hash")
        == PRE_RECOVERY_TERMINALIZATION_POLICY.policy_hash
    )
    repo_root = Path(repo_root).resolve()
    cell_root = Path(run_root) / "cells" / cell.cell_id
    if cell_root.exists() and any(cell_root.iterdir()):
        allowed = {
            "attempts",
            "transport-journal.jsonl",
            "transport-responses",
        }
        names = {path.name for path in cell_root.iterdir()}
        if journal is None or not names.issubset(allowed):
            raise ValueError("schedule cell output already exists")
    if journal is not None and journal.cell_id != cell.cell_id:
        raise ValueError("transport journal differs from schedule cell")
    workspace = cell_root / "workspace"
    materialize_public_workspace(task, Path(source_root), workspace)
    transport_policy = _task_transport_policy(task)
    end_to_end_policy = (
        transport_policy
        if isinstance(transport_policy, EndToEndTransportPolicy)
        else None
    )
    proxy_request_timeout_seconds = (
        (end_to_end_policy.child_request_timeout_ms + 999) // 1000
        if end_to_end_policy is not None
        else None
    )
    native = prepare_common_experiment_workspace(
        cell.method,
        task,
        workspace,
        seed=cell.seed,
        proxy_request_timeout_seconds=proxy_request_timeout_seconds,
    )
    initial_candidate = workspace / "experiment.py"
    initial_hash = _hash_file(initial_candidate)
    initial_source = initial_candidate.read_bytes()
    immutable_before = _immutable_table(task, workspace)
    public_data = load_experiment_data(workspace / "public_data.json")
    instances = public_instances(public_data)
    measured_replay = public_data["metric"] == "algotune_speedup"
    official_math_replay = public_data["metric"] == "skydiscover_official_fixed"
    bound_replay_python = measured_replay or official_math_replay
    replay_python = task.metadata.get("replay_python")
    if bound_replay_python and not isinstance(replay_python, str):
        raise ValueError("specialized task requires a replay Python binding")
    experiment_python = Path(replay_python) if bound_replay_python else Path(sys.executable)
    if not experiment_python.is_file():
        raise ValueError("experiment Python executable is unavailable")
    replay_warmups = task.metadata.get("replay_warmups", 1)
    replay_repetitions = task.metadata.get("replay_repetitions", 3)
    replay_timeout_seconds = task.metadata.get("replay_timeout_seconds", 600)

    def replay_public(path: Path, values: tuple[Any, ...]) -> tuple[Any, ...]:
        if measured_replay:
            from epoch.adapters.algotune.evaluator import candidate_algotune_instance

            return replay_candidate_measured(
                path,
                values,
                timeout_seconds=float(replay_timeout_seconds),
                warmups=replay_warmups,
                repetitions=replay_repetitions,
                python_executable=Path(replay_python),
                instance_resolver=candidate_algotune_instance,
                support_root=workspace,
            )
        if official_math_replay:
            from epoch.runtime.skydiscover_evaluator import replay_candidate_official_math

            return replay_candidate_official_math(
                path,
                values,
                timeout_seconds=float(replay_timeout_seconds),
                python_executable=Path(replay_python),
                support_root=workspace,
            )
        return replay_candidate(path, values)
    model = task.metadata.get("model", "DeepSeek-V4-Flash")
    if not isinstance(model, str) or not model.strip() or "\n" in model:
        raise ValueError("task model binding must be one non-empty line")
    started = time.monotonic()

    def trajectory_checkpoint() -> dict[str, int | bool]:
        usage = broker.snapshot()
        return {
            "semantic_calls": usage["semantic_responses"],
            "transport_attempts": usage["transport_attempts"],
            "prompt_tokens": usage["prompt_tokens"],
            "completion_tokens": usage["completion_tokens"],
            "elapsed_ms": max(0, int((time.monotonic() - started) * 1000)),
            "usage_complete": usage["usage_complete"],
        }

    supervisor = ExperimentSupervisor(
        workspace,
        instances=instances,
        scorer=lambda outputs: score_experiment(public_data, outputs),
        cap=task.limits.public_executions,
        checkpoint=trajectory_checkpoint,
        replayer=replay_public,
    )
    proxy_budget = ProxyBudget(
        (
            transport_policy.transport_attempts
            if transport_policy is not None
            else max(1, task.limits.semantic_calls * max(1, len(keys)))
        ),
        (
            transport_policy.semantic_responses
            if transport_policy is not None
            else task.limits.semantic_calls
        ),
        task.limits.tokens,
        task.limits.tokens,
    )
    broker = ProxyBroker(
        keys=keys,
        budget=proxy_budget,
        transport=transport,
        model=model,
        max_output_tokens=min(4096, task.limits.tokens),
        on_semantic_response=supervisor.mark_search,
        retry_policy=transport_policy,
        credential_slots=credential_slots,
        journal=journal,
    )
    command = list(resolve_execution_command(cell.plan.command, repo_root))
    if cell.method == "epoch":
        command.extend(("--seed", str(cell.seed)))
    deadline = (
        CellDeadline(
            transport_policy.cell_wall_ms,
            transport_policy.finalization_reserve_ms,
            proxy_drain_reserve_ms=(
                end_to_end_policy.proxy_drain_reserve_ms
                if end_to_end_policy is not None
                else 0
            ),
        )
        if transport_policy is not None
        else None
    )
    native_returncode = -1
    native_stdout = b""
    native_stderr = b""
    timed_out = False
    final_process: subprocess.CompletedProcess[bytes] | None = None
    admission_status = "not_attempted"
    admission_error = None
    rejected_candidate_hash = None
    admission_replay_hash = None
    admission_attempts = 0
    finalization_attempts = 0
    per_process_timeout = max(1.0, task.limits.wall_ms / 1000)
    search_timeout = (
        deadline.search_timeout if deadline is not None else lambda: per_process_timeout
    )
    finalization_timeout = (
        deadline.finalization_timeout
        if deadline is not None
        else lambda: per_process_timeout
    )
    proxy_delivery: dict[str, Any] | None = None

    def finalize_candidate(environment: dict[str, str]) -> None:
        nonlocal admission_attempts
        nonlocal admission_error
        nonlocal admission_replay_hash
        nonlocal admission_status
        nonlocal final_process
        nonlocal finalization_attempts
        nonlocal rejected_candidate_hash
        candidate = workspace / "experiment.py"
        if candidate.is_file() and not candidate.is_symlink():
            admission_attempts = 1
            try:
                admission_timeout = (
                    deadline.replay_timeout(len(instances))
                    if deadline is not None
                    else 5.0
                )
                if measured_replay:
                    admission_envelopes = replay_public(candidate, instances)
                    admission_outputs = tuple(
                        row["result"] for row in admission_envelopes
                    )
                else:
                    admission_outputs = replay_public(candidate, instances)
                admission_replay_hash = content_id(admission_outputs)
                if "runtime_stress" in task.metadata:
                    stress = replay_runtime_stress(
                        task,
                        candidate,
                        workspace / "epoch_task_api.py",
                        Path(source_root).resolve().parents[2],
                        timeout_seconds=(
                            deadline.replay_timeout(
                                task.metadata["runtime_stress"]["item_count"]
                            )
                            if deadline is not None
                            else 5.0
                        ),
                    )
                    admission_attempts += 2
                    if not stress.replayed:
                        raise ValueError("runtime stress replay is nondeterministic")
                    admission_replay_hash = content_id(
                        {
                            "public": admission_replay_hash,
                            "runtime_stress": stress,
                        }
                    )
                admission_status = "selected_candidate"
            except Exception as error:
                rejected_candidate_hash = _hash_file(candidate)
                admission_error = type(error).__name__
                admission_status = "incumbent_fallback"
                candidate.write_bytes(initial_source)
        events_before = len(supervisor.events)
        for attempt in (1, 2):
            finalization_attempts = attempt
            final_process = _run_experiment(
                workspace,
                environment,
                out_dir="native/final-observation",
                timeout=finalization_timeout(),
                python_executable=experiment_python,
            )
            if final_process.returncode == 0 and len(supervisor.events) > events_before:
                break

    with supervisor.serve() as endpoint, LocalOpenAIProxy(broker) as proxy:
        environment = _child_environment(
            proxy,
            repo_root,
            model=model,
            proxy_request_timeout_seconds=proxy_request_timeout_seconds,
        )
        if bound_replay_python:
            replay_bin = str(Path(replay_python).parent)
            environment["PATH"] = replay_bin + os.pathsep + environment.get("PATH", "")
            environment["PYTHONPATH"] = str(workspace) + os.pathsep + environment.get(
                "PYTHONPATH", ""
            )
        environment.update(endpoint.child_environment())
        environment["EPOCH_PUBLIC_EVAL_TIMEOUT_SECONDS"] = str(
            max(120.0, task.limits.wall_ms / 1000)
        )
        try:
            _run_experiment(
                workspace,
                environment,
                out_dir="run_0" if cell.method == "ai-scientist-v1" else None,
                timeout=search_timeout(),
                python_executable=experiment_python,
            )
            completed = subprocess.run(
                command,
                cwd=workspace,
                env=environment,
                capture_output=True,
                timeout=search_timeout(),
                check=False,
            )
            native_returncode = completed.returncode
            native_stdout = completed.stdout
            native_stderr = completed.stderr
            if end_to_end_policy is None:
                finalize_candidate(environment)
        except (subprocess.TimeoutExpired, TimeoutError) as error:
            timed_out = True
            native_stdout = getattr(error, "stdout", None) or b""
            native_stderr = getattr(error, "stderr", None) or b""
        if end_to_end_policy is not None:
            proxy.stop_accepting()
            try:
                drained = proxy.drain(timeout=deadline.proxy_drain_timeout())
            except TimeoutError:
                drained = False
            delivery = proxy.delivery_snapshot()
            unfinished = journal.unfinished_reservations() if journal else ()
            proxy_delivery = {
                "accepted_requests": delivery.accepted_requests,
                "active_requests": delivery.active_requests,
                "delivered_responses": delivery.delivered_responses,
                "disconnected_requests": delivery.disconnected_requests,
                "drained": drained,
                "unfinished_attempts": len(unfinished),
            }
            if (
                drained
                and delivery.active_requests == 0
                and delivery.disconnected_requests == 0
                and not unfinished
                and not timed_out
            ):
                try:
                    finalize_candidate(environment)
                except (subprocess.TimeoutExpired, TimeoutError) as error:
                    timed_out = True
                    native_stdout = getattr(error, "stdout", None) or native_stdout
                    native_stderr = getattr(error, "stderr", None) or native_stderr
    if recoverable_transport and proxy.internal_error_classes():
        raise ProxyIntegrityFault("local proxy recorded an internal integrity fault")
    elapsed_ms = int((time.monotonic() - started) * 1000)
    proxy_usage = broker.snapshot()
    events = supervisor.events
    native_status, native_error = _native_status(
        workspace, cell.method, native_returncode
    )
    budget_stop_reason = proxy_usage.get("stop_reason")
    native_budget_stop = (
        isinstance(budget_stop_reason, str)
        and budget_stop_reason.endswith("_budget_exceeded")
        and native_status == "stopped"
        and native_returncode == 0
        and proxy_usage["semantic_responses"] >= 1
    )
    candidate = workspace / "experiment.py"
    final_hash = (
        _hash_file(candidate)
        if candidate.is_file() and not candidate.is_symlink()
        else None
    )
    immutable_match = False
    try:
        immutable_match = _immutable_table(task, workspace) == immutable_before
    except (OSError, ValueError):
        immutable_match = False
    bound = None
    if final_hash is not None:
        bound = next(
            (
                event
                for event in reversed(events)
                if event.phase == "search" and event.candidate_sha256 == final_hash
            ),
            None,
        )
    final_observation = (
        PublicObservation(bound.correct, bound.score)
        if bound is not None
        else None
    )
    replay_hashes: tuple[str, ...] = ()
    replay_valid = False
    if final_hash is not None:
        try:
            final_replay_timeout = (
                deadline.replay_timeout(len(instances))
                if deadline is not None
                else 5.0
            )
            first_outputs = replay_public(candidate, instances)
            second_outputs = replay_public(candidate, instances)
            first_payloads = (
                tuple(row["result"] for row in first_outputs)
                if measured_replay
                else first_outputs
            )
            second_payloads = (
                tuple(row["result"] for row in second_outputs)
                if measured_replay
                else second_outputs
            )
            first_hash = content_id(first_payloads)
            second_hash = content_id(second_payloads)
            first_observation = score_experiment(public_data, first_outputs)
            second_observation = score_experiment(public_data, second_outputs)
            replay_hashes = (first_hash, second_hash)
            replay_valid = first_hash == second_hash and (
                (
                    first_observation.correct
                    and second_observation.correct
                    and final_observation is not None
                    and final_observation.correct
                )
                if measured_replay
                else (
                    first_observation == second_observation
                    and final_observation == first_observation
                )
            )
        except (subprocess.TimeoutExpired, TimeoutError):
            timed_out = True
            replay_valid = False
        except Exception:
            replay_valid = False
    infrastructure_transport_errors = {
        "transient_retry_exhausted": "TransientRetryExhausted",
        "credential_pool_exhausted": "CredentialPoolExhausted",
    }
    if end_to_end_policy is not None and (
        proxy_delivery is None
        or not proxy_delivery["drained"]
        or proxy_delivery["active_requests"] != 0
    ):
        status = "infrastructure_invalid"
        error_class = "ProxyDrainTimeout"
    elif end_to_end_policy is not None and proxy_delivery["unfinished_attempts"]:
        status = "infrastructure_invalid"
        error_class = "UnsealedTransportAttempt"
    elif end_to_end_policy is not None and proxy_delivery["disconnected_requests"]:
        status = "infrastructure_invalid"
        error_class = "ChildRequestLeaseExpired"
    elif (
        transport_policy is not None
        and budget_stop_reason in infrastructure_transport_errors
    ):
        status = "infrastructure_invalid"
        error_class = infrastructure_transport_errors[budget_stop_reason]
    elif transport_policy is not None and (
        timed_out or elapsed_ms > task.limits.wall_ms
    ):
        status = "infrastructure_invalid"
        error_class = "CellDeadlineExceeded"
    elif timed_out or elapsed_ms > task.limits.wall_ms:
        status = "timeout"
        error_class = "TimeoutExpired"
    elif not proxy_usage["budget_valid"] or len(events) > task.limits.public_executions:
        status = "budget_exceeded"
        error_class = "BudgetExceeded"
    elif proxy_usage["semantic_responses"] < 1:
        status = "failed"
        error_class = "NoSemanticResponse"
    elif native_returncode != 0 or (
        native_status != "completed" and not native_budget_stop
    ):
        status = "failed"
        error_class = native_error or "NativeMethodStopped"
    elif final_hash is None:
        status = "failed"
        error_class = "CandidateArtifactFailure"
    elif not immutable_match:
        status = "failed"
        error_class = "ImmutableArtifactMutation"
    elif final_process is None or final_process.returncode != 0 or final_observation is None:
        status = "failed"
        error_class = "NoBoundPostModelExecution"
    elif not final_observation.correct:
        status = "failed"
        error_class = "PublicVerificationFailure"
    elif not replay_valid:
        status = "failed"
        error_class = "ReplayMismatch"
    else:
        status = "completed"
        error_class = None
    retryable_infrastructure = {
        "ProxyDrainTimeout",
        "UnsealedTransportAttempt",
        "ChildRequestLeaseExpired",
        "TransientRetryExhausted",
        "CredentialPoolExhausted",
        "CellDeadlineExceeded",
    }
    if recoverable_transport and error_class in retryable_infrastructure:
        deferred_root = workspace / "native" / "infrastructure-deferred"
        deferred_root.mkdir(parents=True, exist_ok=True)
        supervisor.write_ledger(deferred_root / "public-executions.jsonl")
        accounting = (
            journal.accounting_summary()
            if journal is not None
            else {
                "reservations": proxy_usage["transport_attempts"],
                "completions": proxy_usage["transport_attempts"],
                "synthetic_completions": 0,
                "unfinished": 0,
            }
        )
        evidence = {
            "format": "epoch-retryable-infrastructure-attempt",
            "version": 1,
            "cell_id": cell.cell_id,
            "task_id": task.task_id,
            "method": cell.method,
            "reason": error_class,
            "recovery_policy_hash": (
                PRE_RECOVERY_TERMINALIZATION_POLICY.policy_hash
            ),
            "transport_attempts": proxy_usage["transport_attempts"],
            "semantic_responses": proxy_usage["semantic_responses"],
            "journal_accounting": accounting,
            "proxy_delivery": proxy_delivery,
        }
        (deferred_root / "evidence.json").write_text(
            canonical_json(evidence) + "\n", encoding="utf-8"
        )
        raise CellDeferred(error_class)
    supervisor.write_ledger(cell_root / "public-executions.jsonl")
    audit = EngineeringAudit(
        "epoch-common-experiment-engineering-audit",
        1,
        cell.cell_id,
        task.task_id,
        cell.method,
        initial_hash,
        final_hash,
        admission_status,
        admission_error,
        rejected_candidate_hash,
        rejected_candidate_hash == initial_hash
        if rejected_candidate_hash is not None
        else False,
        admission_replay_hash,
        proxy_usage["semantic_responses"],
        native_status,
        budget_stop_reason,
        immutable_match,
        len(events),
        _observation_dict(final_observation),
        _event_dict(bound),
        replay_hashes,
        finalization_attempts,
        error_class,
    )
    audit_payload = json.loads(canonical_json(audit))
    if end_to_end_policy is not None:
        audit_payload["proxy_delivery"] = proxy_delivery
    audit_path = cell_root / "engineering-audit.json"
    audit_path.write_text(canonical_json(audit_payload) + "\n", encoding="utf-8")
    transport_ledger = None
    if transport_policy is not None:
        transport_ledger = {
            "format": "epoch-transport-ledger",
            "version": 1,
            "policy_hash": transport_policy.policy_hash,
            "requests": [
                json.loads(canonical_json(trace)) for trace in broker.request_traces
            ],
        }
        (cell_root / "transport-ledger.json").write_text(
            canonical_json(transport_ledger) + "\n", encoding="utf-8"
        )
    budget = {
        "format": "epoch-common-experiment-cell-budget",
        "version": 1,
        "proxy": proxy_usage,
        "public_executions": len(events),
        "verifier_executions": admission_attempts + (2 if replay_hashes else 0),
        "wall_ms": elapsed_ms,
        "limits": task.agent_view()["limits"],
    }
    if transport_policy is not None and transport_ledger is not None:
        budget["transport_policy_hash"] = transport_policy.policy_hash
        budget["transport_ledger_hash"] = content_id(transport_ledger)
        if end_to_end_policy is not None:
            budget["transport_policy_version"] = end_to_end_policy.version
    if recoverable_transport:
        if journal is None:
            raise ValueError("recoverable transport requires a transport journal")
        journal.validate()
        accounting = journal.accounting_summary()
        epoch_accounting = journal.epoch_accounting_summary()
        if (
            accounting["unfinished"] != 0
            or accounting["reservations"] != accounting["completions"]
            or epoch_accounting["unfinished"] != 0
            or epoch_accounting["reservations"] != epoch_accounting["completions"]
            or (
                transport_policy is not None
                and epoch_accounting["reservations"]
                > transport_policy.transport_attempts
            )
        ):
            raise ValueError("recoverable transport journal accounting is invalid")
        budget["recovery"] = {
            "format": "epoch-recoverable-transport-accounting",
            "version": 1,
            "policy_hash": PRE_RECOVERY_TERMINALIZATION_POLICY.policy_hash,
            "journal_sha256": sha256(journal.path.read_bytes()).hexdigest(),
            "accounting": accounting,
            "epoch_accounting": epoch_accounting,
        }
    budget_path = cell_root / "budget.json"
    budget_path.write_text(canonical_json(budget) + "\n", encoding="utf-8")
    budget_hash = content_id(budget)
    outcome_hash = None
    if final_hash is not None:
        record = _safe_record(workspace, cell, native_status)
        record_hash = _hash_file(record)
        environment_hash = content_id(
            {
                "method": cell.method,
                "upstream_revision": cell.plan.upstream_commit,
                "native_hash": native.native_hash,
                "python": sys.version_info[:3],
                "model": model,
                "protocol": "epoch-paper-score-blind-contract-v1",
            }
        )
        outcome = ResearchOutcome(
            "epoch-research-outcome",
            1,
            task.task_id,
            task.family,
            task.split,
            cell.method,
            cell.seed,
            status,
            ResearchClaim(
                "objective",
                status == "completed",
                final_observation.score if status == "completed" else None,
            ),
            final_hash,
            environment_hash,
            budget_hash,
            {"experiment.py": final_hash, "research-record.json": record_hash},
            (),
            final_observation.score if status == "completed" else None,
            record_hash,
        )
        outcome_path = cell_root / "public-outcome.json"
        outcome_path.write_text(canonical_json(outcome) + "\n", encoding="utf-8")
        outcome_hash = outcome.outcome_hash
    logs = {
        "format": "epoch-common-experiment-process-log-digests",
        "version": 1,
        "returncode": native_returncode,
        "stdout_sha256": sha256(native_stdout).hexdigest(),
        "stderr_sha256": sha256(native_stderr).hexdigest(),
    }
    (cell_root / "process-log-digests.json").write_text(
        canonical_json(logs) + "\n", encoding="utf-8"
    )
    return PublicCellResult(
        cell.cell_id,
        task.task_id,
        task.family,
        cell.method,
        cell.seed,
        status,
        outcome_hash,
        budget_hash,
        error_class,
        proxy_usage["transport_attempts"],
        proxy_usage["semantic_responses"],
    )
