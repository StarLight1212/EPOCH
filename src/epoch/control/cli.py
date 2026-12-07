"""Command helpers for the frozen AutoResearch tier protocol."""

from __future__ import annotations

from hashlib import sha256
import json
from pathlib import Path
from epoch.infrastructure.journal import JournalCorruption, TransportJournal
from epoch.control.runner import (
    BenchmarkSchedule,
    PublicCellResult,
    ScheduleCell,
)
from epoch.core.canonical import content_id

_CELL_ARTIFACTS = (
    "budget.json",
    "engineering-audit.json",
    "process-log-digests.json",
    "public-cell-result.json",
    "public-executions.jsonl",
)

def public_schedule_payload(schedule: BenchmarkSchedule) -> dict:
    """Publish the frozen schedule without runtime credential variable names."""
    cells = []
    for cell in schedule.cells:
        cells.append(
            {
                "cell_id": cell.cell_id,
                "task_id": cell.task_id,
                "family": cell.family,
                "method": cell.method,
                "seed": cell.seed,
                "task_hash": cell.task_hash,
                "public_payload_hash": cell.public_payload_hash,
                "plan": {
                    "method": cell.plan.method,
                    "upstream_commit": cell.plan.upstream_commit,
                    "command": cell.plan.command,
                    "public_payload_hash": cell.plan.public_payload_hash,
                    "native_layout": cell.plan.native_layout,
                },
            }
        )
    return {
        "format": "epoch-autoresearch-public-schedule",
        "version": 1,
        "manifest_hash": schedule.manifest_hash,
        "schedule_hash": schedule.schedule_hash,
        "cells": cells,
    }

def _json_object(path: Path, label: str) -> dict:
    try:
        payload = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as error:
        raise ValueError(f"invalid {label} artifact") from error
    if not isinstance(payload, dict):
        raise ValueError(f"invalid {label} artifact")
    return payload

def _file_sha256(path: Path) -> str:
    try:
        return sha256(path.read_bytes()).hexdigest()
    except OSError as error:
        raise ValueError(f"missing cell artifact: {path.name}") from error

def _is_sha256(value) -> bool:
    return (
        isinstance(value, str)
        and len(value) == 64
        and all(character in "0123456789abcdef" for character in value)
    )

def _bound_cell_artifact_hashes(
    cell_root: Path, result: PublicCellResult, *, include_hidden: bool = True
) -> dict[str, str]:
    root = Path(cell_root)
    result_payload = _json_object(root / "public-cell-result.json", "result")
    if PublicCellResult(**result_payload) != result:
        raise ValueError("cell result artifact differs from the bound result")

    budget = _json_object(root / "budget.json", "budget")
    if result.budget_hash is None or content_id(budget) != result.budget_hash:
        raise ValueError("budget artifact hash differs from the bound result")

    audit = _json_object(root / "engineering-audit.json", "audit")
    if (
        audit.get("format") != "epoch-common-experiment-engineering-audit"
        or audit.get("version") != 1
        or audit.get("cell_id") != result.cell_id
        or audit.get("task_id") != result.task_id
        or audit.get("method") != result.method
    ):
        raise ValueError("audit artifact identity differs from the bound result")
    if "error_class" in audit and audit["error_class"] != result.error_class:
        raise ValueError("audit error attribution differs from the bound result")
    if (
        "semantic_responses" in audit
        and audit["semantic_responses"] != result.semantic_responses
    ):
        raise ValueError("audit semantic response count differs from the bound result")
    has_delivery_accounting = budget.get("transport_policy_version") == 4
    proxy_delivery = audit.get("proxy_delivery")
    if has_delivery_accounting:
        expected_delivery_fields = {
            "accepted_requests",
            "active_requests",
            "delivered_responses",
            "disconnected_requests",
            "drained",
            "unfinished_attempts",
        }
        if not isinstance(proxy_delivery, dict) or set(proxy_delivery) != expected_delivery_fields:
            raise ValueError("audit proxy delivery evidence is invalid")
        for name in expected_delivery_fields - {"drained"}:
            value = proxy_delivery[name]
            if (
                not isinstance(value, int)
                or isinstance(value, bool)
                or value < 0
            ):
                raise ValueError("audit proxy delivery evidence is invalid")
        if not isinstance(proxy_delivery["drained"], bool):
            raise ValueError("audit proxy delivery evidence is invalid")
        if proxy_delivery["accepted_requests"] != (
            proxy_delivery["active_requests"]
            + proxy_delivery["delivered_responses"]
            + proxy_delivery["disconnected_requests"]
        ):
            raise ValueError("audit proxy delivery accounting is inconsistent")
        if result.status == "completed" and (
            not proxy_delivery["drained"]
            or proxy_delivery["active_requests"] != 0
            or proxy_delivery["disconnected_requests"] != 0
            or proxy_delivery["unfinished_attempts"] != 0
        ):
            raise ValueError("completed audit has unsafe proxy delivery evidence")
    elif "proxy_delivery" in audit:
        raise ValueError("audit has delivery evidence without a bound policy version")
    native_status = audit.get("native_status")
    finalization_attempts = audit.get("finalization_attempts")
    if finalization_attempts is not None and (
        not isinstance(finalization_attempts, int)
        or isinstance(finalization_attempts, bool)
        or finalization_attempts not in {0, 1, 2}
    ):
        raise ValueError("audit finalization attempt count is invalid")
    budget_stop_reason = audit.get("budget_stop_reason")
    if native_status not in {"completed", "stopped"}:
        raise ValueError("audit native status is invalid")
    if budget_stop_reason is not None and (
        not isinstance(budget_stop_reason, str)
        or (
            not budget_stop_reason.endswith("_budget_exceeded")
            and budget_stop_reason
            not in {"transient_retry_exhausted", "credential_pool_exhausted"}
        )
    ):
        raise ValueError("audit budget stop reason is invalid")
    proxy_budget = budget.get("proxy")
    if (
        not isinstance(proxy_budget, dict)
        or proxy_budget.get("stop_reason") != budget_stop_reason
    ):
        raise ValueError("audit and budget stop reasons differ")
    if (
        result.status == "completed"
        and native_status == "stopped"
        and budget_stop_reason is None
    ):
        raise ValueError("completed stopped-native audit lacks a budget stop reason")
    initial_hash = audit.get("initial_candidate_sha256")
    final_hash = audit.get("final_candidate_sha256")
    if not _is_sha256(initial_hash) or (
        final_hash is not None and not _is_sha256(final_hash)
    ):
        raise ValueError("audit candidate hashes are invalid")
    admission = audit.get("admission_status")
    if admission == "selected_candidate":
        if (
            final_hash is None
            or audit.get("admission_error") is not None
            or audit.get("rejected_candidate_sha256") is not None
            or audit.get("rejected_candidate_was_incumbent") not in {None, False}
            or not _is_sha256(audit.get("admission_replay_hash"))
        ):
            raise ValueError("audit selected-candidate admission is inconsistent")
    elif admission == "incumbent_fallback":
        admission_error = audit.get("admission_error")
        rejected = audit.get("rejected_candidate_sha256")
        rejected_was_incumbent = audit.get("rejected_candidate_was_incumbent")
        if (
            final_hash != initial_hash
            or not isinstance(admission_error, str)
            or not admission_error.isidentifier()
            or not _is_sha256(rejected)
            or (
                rejected == final_hash
                and rejected_was_incumbent is not True
            )
            or (
                rejected != final_hash
                and rejected_was_incumbent not in {None, False}
            )
            or audit.get("admission_replay_hash") is not None
        ):
            raise ValueError("audit incumbent-fallback admission is inconsistent")
    elif admission == "not_attempted":
        if (
            result.status == "completed"
            or any(
                audit.get(name) is not None
                for name in (
                    "admission_error",
                    "rejected_candidate_sha256",
                    "admission_replay_hash",
                )
            )
            or audit.get("rejected_candidate_was_incumbent") not in {None, False}
        ):
            raise ValueError("audit non-attempted admission is inconsistent")
    else:
        raise ValueError("audit admission status is invalid")

    _json_object(root / "process-log-digests.json", "process log")
    ledger = root / "public-executions.jsonl"
    try:
        for line in ledger.read_text(encoding="utf-8").splitlines():
            if line.strip():
                if not isinstance(json.loads(line), dict):
                    raise ValueError("invalid public execution ledger artifact")
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as error:
        raise ValueError("invalid public execution ledger artifact") from error

    names = list(_CELL_ARTIFACTS)
    recovery = budget.get("recovery")
    journal_path = root / "transport-journal.jsonl"
    if recovery is None:
        if journal_path.exists():
            # A journal without public recovery accounting remains private
            # execution state and is not added to the public artifact seal.
            pass
    else:
        if (
            not isinstance(recovery, dict)
            or recovery.get("format")
            != "epoch-recoverable-transport-accounting"
            or recovery.get("version") != 1
            or not _is_sha256(recovery.get("policy_hash"))
            or not _is_sha256(recovery.get("journal_sha256"))
            or _file_sha256(journal_path) != recovery["journal_sha256"]
        ):
            raise ValueError("recovery journal binding is invalid")
        try:
            first = json.loads(
                journal_path.read_text(encoding="utf-8").splitlines()[0]
            )
            journal = TransportJournal(
                journal_path,
                root / "transport-responses",
                schedule_hash=first["schedule_hash"],
                cell_id=result.cell_id,
            )
            journal.validate()
        except (
            OSError,
            UnicodeDecodeError,
            json.JSONDecodeError,
            IndexError,
            KeyError,
            JournalCorruption,
            ValueError,
        ) as error:
            raise ValueError("recovery journal evidence is invalid") from error
        accounting = journal.accounting_summary()
        epoch_accounting = journal.epoch_accounting_summary()
        if (
            recovery.get("accounting") != accounting
            or recovery.get("epoch_accounting") != epoch_accounting
            or accounting["unfinished"] != 0
            or accounting["reservations"] != accounting["completions"]
            or epoch_accounting["unfinished"] != 0
            or epoch_accounting["reservations"]
            != epoch_accounting["completions"]
            or result.transport_attempts
            != budget.get("proxy", {}).get("transport_attempts")
            or result.transport_attempts < epoch_accounting["reservations"]
        ):
            raise ValueError("recovery journal accounting is invalid")
        names.append("transport-journal.jsonl")
    policy_hash = budget.get("transport_policy_hash")
    ledger_hash = budget.get("transport_ledger_hash")
    ledger_path = root / "transport-ledger.json"
    if policy_hash is None and ledger_hash is None:
        if ledger_path.exists():
            raise ValueError("unexpected transport ledger artifact")
    elif not _is_sha256(policy_hash) or not _is_sha256(ledger_hash):
        raise ValueError("transport ledger binding is invalid")
    else:
        ledger = _json_object(ledger_path, "transport ledger")
        if (
            ledger.get("format") != "epoch-transport-ledger"
            or ledger.get("version") != 1
            or ledger.get("policy_hash") != policy_hash
            or not isinstance(ledger.get("requests"), list)
            or content_id(ledger) != ledger_hash
        ):
            raise ValueError("transport ledger binding is invalid")
        names.append("transport-ledger.json")
    outcome_path = root / "public-outcome.json"
    if result.public_outcome_hash is None:
        if outcome_path.exists():
            raise ValueError("unexpected public outcome artifact")
    else:
        outcome = _json_object(outcome_path, "public outcome")
        if content_id(outcome) != result.public_outcome_hash:
            raise ValueError("public outcome artifact hash differs from the bound result")
        if (
            outcome.get("task_id") != result.task_id
            or outcome.get("family") != result.family
            or outcome.get("method") != result.method
            or outcome.get("seed") != result.seed
            or outcome.get("status") != result.status
            or outcome.get("budget_hash") != result.budget_hash
            or outcome.get("candidate_hash") != final_hash
        ):
            raise ValueError("public outcome identity differs from the bound result")
        artifacts = outcome.get("artifact_hashes")
        if not isinstance(artifacts, dict) or not artifacts:
            raise ValueError("public outcome has no bound candidate artifacts")
        for relative, expected in artifacts.items():
            path = root / "workspace" / relative
            if not isinstance(expected, str) or _file_sha256(path) != expected:
                raise ValueError("workspace artifact differs from the public outcome")
        names.append("public-outcome.json")
    if include_hidden and (root / "hidden-replay.json").is_file():
        _json_object(root / "hidden-replay.json", "hidden replay")
        names.append("hidden-replay.json")
    return {name: _file_sha256(root / name) for name in sorted(names)}

def seal_common_public_cell_artifacts(
    cell_root: Path, result: PublicCellResult
) -> dict:
    """Seal the completed public cell before any hidden replay is opened."""
    return {
        "format": "epoch-common-experiment-public-cell-artifact-seal",
        "version": 1,
        "cell_id": result.cell_id,
        "result_hash": content_id(result),
        "files": _bound_cell_artifact_hashes(
            cell_root, result, include_hidden=False
        ),
    }

def verify_common_public_cell_artifacts(
    cell_root: Path, result: PublicCellResult
) -> dict:
    expected = seal_common_public_cell_artifacts(cell_root, result)
    stored = _json_object(
        Path(cell_root) / "cell-public-artifact-seal.json", "public cell seal"
    )
    if stored != expected:
        raise ValueError("public cell artifact seal differs from replayed artifacts")
    return stored

def seal_common_cell_artifacts(
    cell_root: Path, result: PublicCellResult
) -> dict:
    return {
        "format": "epoch-common-experiment-cell-artifact-seal",
        "version": 1,
        "cell_id": result.cell_id,
        "result_hash": content_id(result),
        "files": _bound_cell_artifact_hashes(cell_root, result),
    }

def verify_common_cell_artifacts(
    cell_root: Path, result: PublicCellResult
) -> dict:
    expected = seal_common_cell_artifacts(cell_root, result)
    stored = _json_object(Path(cell_root) / "cell-artifact-seal.json", "cell seal")
    if stored != expected:
        raise ValueError("cell artifact seal differs from replayed artifacts")
    return stored

def load_bound_cell_result(path: Path, cell: ScheduleCell) -> PublicCellResult:
    payload = json.loads(Path(path).read_text(encoding="utf-8"))
    result = PublicCellResult(**payload)
    identity = (
        result.cell_id,
        result.task_id,
        result.family,
        result.method,
        result.seed,
    )
    expected = (
        cell.cell_id,
        cell.task_id,
        cell.family,
        cell.method,
        cell.seed,
    )
    if identity != expected:
        raise ValueError("resume identity differs from the frozen schedule cell")
    return result
