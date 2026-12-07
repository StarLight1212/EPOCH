"""EPOCH's evidence-driven executable research loop."""

from __future__ import annotations

import argparse
import ast
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from typing import Callable
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

from epoch.core.canonical import canonical_json, content_id

@dataclass(frozen=True)
class ResearchProposal:
    analysis: str
    hypothesis: str
    expected_effect: str
    failure_risk: str
    code: str

@dataclass(frozen=True)
class PublicObservation:
    correct: bool
    score: float

@dataclass(frozen=True)
class EpochResearchResult:
    task_id: str
    best_candidate_sha256: str
    best_score: float
    best_correct: bool
    semantic_calls: int
    public_executions: int
    stop_reason: str
    record_hash: str

ChatTransport = Callable[[list[dict[str, str]]], str]

class EvaluationContractError(RuntimeError):
    """The public evaluator cannot run under the task's declared contract."""

def declared_evaluation_timeout(task: dict) -> float:
    """Return the task-declared evaluator timeout after fail-closed validation.

    The timeout is an evaluator-level limit, while ``wall_ms`` is the larger
    whole-cell budget.  A historical hard-coded 600-second ceiling rejected
    valid 900-second Math14 tasks before their evaluator was dispatched.
    """
    metadata = task.get("metadata", {})
    explicitly_declared = "replay_timeout_seconds" in metadata
    value = metadata.get("replay_timeout_seconds", 120)
    wall_ms = task.get("limits", {}).get("wall_ms")
    if (
        isinstance(value, bool)
        or not isinstance(value, (int, float))
        or not math.isfinite(value)
        or value < 1
    ):
        raise EvaluationContractError("invalid declared evaluation timeout")
    if type(wall_ms) is not int or wall_ms <= 0:
        raise EvaluationContractError("invalid declared whole-cell budget")
    if explicitly_declared and value * 1000 > wall_ms:
        raise EvaluationContractError(
            "evaluation timeout exceeds declared whole-cell budget"
        )
    return float(value if explicitly_declared else min(value, wall_ms / 1000))

def _bounded_text(text: str, limit: int) -> str:
    if len(text) <= limit:
        return text
    digest = sha256(text.encode("utf-8")).hexdigest()
    marker = f"\n...[truncated sha256={digest}]...\n"
    remaining = max(0, limit - len(marker))
    head = remaining // 2
    return text[:head] + marker + text[-(remaining - head) :]

def _json_object(text: str) -> dict:
    try:
        value = json.loads(text)
        if isinstance(value, dict):
            return value
    except json.JSONDecodeError:
        pass
    for match in re.finditer(r"```(?:json)?\s*(.*?)```", text, re.DOTALL | re.IGNORECASE):
        try:
            value = json.loads(match.group(1))
        except json.JSONDecodeError:
            continue
        if isinstance(value, dict):
            return value
    decoder = json.JSONDecoder()
    for index, character in enumerate(text):
        if character != "{":
            continue
        try:
            value, _ = decoder.raw_decode(text[index:])
        except json.JSONDecodeError:
            continue
        if isinstance(value, dict):
            return value
    raise ValueError("model response does not contain one JSON object")

def parse_research_proposal(text: str) -> ResearchProposal:
    payload = _json_object(text)
    fields = ("analysis", "hypothesis", "expected_effect", "failure_risk", "code")
    if any(
        not isinstance(payload.get(field), str) or not payload[field].strip()
        for field in fields
    ):
        raise ValueError("proposal fields must be non-empty strings")
    code = payload["code"].strip() + "\n"
    if len(code.encode("utf-8")) > 100_000:
        raise ValueError("proposal code exceeds the neutral artifact limit")
    return ResearchProposal(
        *(payload[field].strip() if field != "code" else code for field in fields)
    )

def extract_fenced_python_program(text: str) -> str:
    """Recover one complete Python program from an unstructured response.

    Structured ResearchProposal JSON remains the primary contract.  This
    fallback is deliberately narrower than generic code extraction: it accepts
    only a fenced Python block that parses, defines a top-level ``solve``
    function, and fits the same neutral artifact-size bound.
    """
    candidates = []
    for match in re.finditer(
        r"```(?:python|py)\s*(.*?)```", text, re.DOTALL | re.IGNORECASE
    ):
        candidates.append(match.group(1).strip())
    for code in candidates:
        if not code:
            continue
        encoded = code.encode("utf-8")
        if len(encoded) > 100_000:
            continue
        try:
            tree = ast.parse(code)
        except SyntaxError:
            continue
        if not any(
            isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))
            and node.name == "solve"
            for node in tree.body
        ):
            continue
        return code.rstrip() + "\n"
    raise ValueError("model response does not contain one complete fenced Python program")

def _parse_observation(stdout: str, returncode: int) -> PublicObservation:
    if returncode != 0:
        return PublicObservation(False, 0.0)
    for line in reversed(stdout.splitlines()):
        try:
            payload = json.loads(line)
        except json.JSONDecodeError:
            continue
        if not isinstance(payload, dict) or "correct" not in payload or "score" not in payload:
            continue
        correct = payload["correct"] is True
        try:
            score = float(payload["score"])
        except (TypeError, ValueError):
            return PublicObservation(False, 0.0)
        if not math.isfinite(score) or not 0.0 <= score <= 1.0:
            return PublicObservation(False, 0.0)
        return PublicObservation(correct, score if correct else 0.0)
    return PublicObservation(False, 0.0)

def _evaluate_candidate(root: Path, task: dict, code: str) -> PublicObservation:
    timeout_seconds = declared_evaluation_timeout(task)
    public_files = tuple(task["public_files"])
    evaluator = tuple(task["public_evaluator"])
    candidate_path = task["artifact_contract"]["candidate_path"]
    temporary_parent = None
    if candidate_path == "experiment.py":
        temporary_parent = root / "native" / "epoch-evaluations"
        temporary_parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(
        prefix="epoch-research-eval-", dir=temporary_parent
    ) as directory:
        workspace = Path(directory)
        for relative in public_files:
            relative_path = Path(relative)
            if relative_path.is_absolute() or ".." in relative_path.parts:
                raise EvaluationContractError("unsafe public path")
            target = workspace / relative_path
            target.parent.mkdir(parents=True, exist_ok=True)
            if relative == candidate_path:
                target.write_text(code, encoding="utf-8")
            else:
                source = root / relative_path
                if not source.is_file() or source.is_symlink():
                    raise EvaluationContractError(
                        "missing immutable public support file"
                    )
                shutil.copyfile(source, target)
        try:
            result = subprocess.run(
                evaluator,
                cwd=workspace,
                capture_output=True,
                text=True,
                timeout=timeout_seconds,
            )
        except OSError as exc:
            raise EvaluationContractError(
                "evaluation process could not start"
            ) from exc
        except subprocess.TimeoutExpired:
            return PublicObservation(False, 0.0)
    return _parse_observation(result.stdout, result.returncode)

def _attribution(previous: PublicObservation, current: PublicObservation) -> str:
    if not current.correct:
        return "correctness_failure"
    if not previous.correct or current.score > previous.score:
        return "objective_gain"
    if current.score < previous.score:
        return "objective_regression"
    return "neutral_change"

def _prompt(
    root: Path,
    task: dict,
    best_code: str,
    best: PublicObservation,
    experiments: list[dict],
    *,
    seed: int,
    iteration: int,
) -> list[dict[str, str]]:
    limits = task["limits"]
    max_calls = max(
        1,
        min(int(limits["semantic_calls"]), int(limits["candidates"])),
    )
    char_budget = max(
        4000,
        min(11200, (int(limits["tokens"]) // max_calls) * 14 // 5),
    )
    public_texts = {}
    candidate_path = task["artifact_contract"]["candidate_path"]
    for relative in task["public_files"]:
        if relative == candidate_path:
            continue
        path = root / relative
        if path.is_file() and not path.is_symlink():
            public_texts[relative] = path.read_text(encoding="utf-8")
    material_budget = max(400, char_budget * 45 // 100)
    count = max(1, len(public_texts))
    base_material = min(160, material_budget // count)
    proportional_budget = max(0, material_budget - base_material * count)
    total_material_chars = max(1, sum(len(text) for text in public_texts.values()))
    materials = {
        relative: {
            "sha256": sha256(text.encode("utf-8")).hexdigest(),
            "content": _bounded_text(
                text,
                base_material
                + proportional_budget * len(text) // total_material_chars,
            ),
        }
        for relative, text in sorted(public_texts.items())
    }
    history = [
        {
            key: value
            for key, value in item.items()
            if key
            in {
                "iteration",
                "analysis",
                "hypothesis",
                "expected_effect",
                "failure_risk",
                "candidate_sha256",
                "correct",
                "score",
                "decision",
                "observed_attribution",
            }
        }
        for item in experiments
    ]
    recent = []
    for item in history[-2:]:
        recent.append(
            {
                key: _bounded_text(value, 120) if isinstance(value, str) else value
                for key, value in item.items()
            }
        )
    decisions = Counter(str(item.get("decision", "unknown")) for item in history)
    attributions = Counter(
        str(item.get("observed_attribution", "unknown")) for item in history
    )
    request = {
        "research_question": _bounded_text(task["question"], max(240, char_budget // 12)),
        "public_materials": materials,
        "current_best_program": _bounded_text(best_code, max(800, char_budget * 3 // 10)),
        "current_best_sha256": sha256(best_code.encode("utf-8")).hexdigest(),
        "current_best_observation": {"correct": best.correct, "score": best.score},
        "prior_experiment_summary": {
            "total": len(history),
            "decisions": dict(sorted(decisions.items())),
            "attributions": dict(sorted(attributions.items())),
        },
        "recent_experiments": recent,
        "iteration": iteration,
        "seed": seed,
        "required_response": {
            "analysis": "explain the main bottleneck using prior public evidence",
            "hypothesis": "state one falsifiable algorithmic change",
            "expected_effect": "state its predicted effect on correctness and objective",
            "failure_risk": "state its most likely failure mode",
            "code": "return the complete self-contained replacement program",
        },
    }
    runtime_safe = task.get("metadata", {}).get("epoch_runtime_safe_protocol") == "stage3b-v1"
    if runtime_safe:
        request["runtime_safe_requirements"] = {
            "parameter_compilation": "fit during research, but emit a compact predictor without embedded public records or import-time search",
            "complexity_witness": "name the input-size parameter and conservative time bound in analysis",
            "bounded_fallback": "replace unbounded recursion or combinatorial inference-time search with a bounded DP, greedy, or closed-form fallback",
            "counterfactual_shift": "reason about larger schema-valid inputs without assuming labels",
        }
    encoded = canonical_json(request)
    if len(encoded) > char_budget:
        excess = len(encoded) - char_budget
        request["current_best_program"] = _bounded_text(
            best_code,
            max(256, len(request["current_best_program"]) - excess - 64),
        )
        encoded = canonical_json(request)
    if len(encoded) > char_budget:
        request["public_materials"] = {
            relative: {"sha256": value["sha256"], "content": _bounded_text(value["content"], 80)}
            for relative, value in materials.items()
        }
        encoded = canonical_json(request)
    if len(encoded) > char_budget:
        raise ValueError("minimum evidence prompt exceeds per-call character budget")
    return [
        {
            "role": "system",
            "content": (
                "You are an autonomous algorithm researcher. Use only supplied public "
                "materials. Infer the principal bottleneck, make one evidence-driven "
                "hypothesis, and return exactly one JSON object. Preserve the program "
                "interface and prefer general algorithmic improvements over benchmark-specific constants."
                + (
                    " The runtime-safe protocol is mandatory: compile learned parameters into a compact final artifact, state a conservative complexity witness, use a bounded fallback, and reason about unlabeled scale shifts."
                    if runtime_safe
                    else ""
                )
            ),
        },
        {"role": "user", "content": encoded},
    ]

def run_epoch_research(
    root: Path,
    task: dict,
    transport: ChatTransport,
    *,
    seed: int,
) -> EpochResearchResult:
    root = Path(root)
    if not isinstance(seed, int) or isinstance(seed, bool) or seed < 0:
        raise ValueError("seed must be a non-negative integer")
    # Validate infrastructure before reading candidates or spending model calls.
    declared_evaluation_timeout(task)
    candidate_path = task["artifact_contract"]["candidate_path"]
    initial_path = root / candidate_path
    initial_code = initial_path.read_text(encoding="utf-8")
    best_code = initial_code
    best_hash = sha256(initial_code.encode("utf-8")).hexdigest()
    best = _evaluate_candidate(root, task, initial_code)
    if task.get("family") == "external-math-construction" and not best.correct:
        raise EvaluationContractError(
            "official mathematics starter failed internal preflight"
        )
    public_executions = 1
    semantic_calls = 0
    seen = {best_hash}
    experiments: list[dict] = []
    limits = task["limits"]
    max_calls = min(int(limits["semantic_calls"]), int(limits["candidates"]))
    stop_reason = "semantic_budget_exhausted"

    if public_executions >= int(limits["public_executions"]):
        max_calls = 0
        stop_reason = "public_execution_budget_exhausted"

    for iteration in range(1, max_calls + 1):
        if public_executions >= int(limits["public_executions"]):
            stop_reason = "public_execution_budget_exhausted"
            break
        messages = _prompt(
            root,
            task,
            best_code,
            best,
            experiments,
            seed=seed,
            iteration=iteration,
        )
        try:
            response = transport(messages)
        except Exception:
            stop_reason = "model_transport_stopped"
            break
        semantic_calls += 1
        base = {"iteration": iteration}
        proposal_format = "structured_json"
        try:
            proposal = parse_research_proposal(response)
        except ValueError:
            try:
                recovered_code = extract_fenced_python_program(response)
            except ValueError:
                experiments.append(
                    {
                        **base,
                        "decision": "invalid",
                        "proposal_format": "unrecoverable",
                        "observed_attribution": "proposal_contract_failure",
                    }
                )
                continue
            proposal_format = "fenced_python_fallback"
            proposal = ResearchProposal(
                analysis="Structured proposal fields were absent; one complete fenced program was recovered.",
                hypothesis="Evaluate the recovered program as the proposed intervention.",
                expected_effect="The public evaluator determines whether the intervention improves the objective.",
                failure_risk="Causal rationale fields were unavailable in the model response.",
                code=recovered_code,
            )
        digest = sha256(proposal.code.encode("utf-8")).hexdigest()
        entry = {
            **base,
            "proposal_format": proposal_format,
            "analysis": proposal.analysis,
            "hypothesis": proposal.hypothesis,
            "expected_effect": proposal.expected_effect,
            "failure_risk": proposal.failure_risk,
            "candidate_sha256": digest,
        }
        if digest in seen:
            experiments.append(
                {
                    **entry,
                    "decision": "duplicate",
                    "observed_attribution": "no_new_intervention",
                }
            )
            continue
        seen.add(digest)
        try:
            compile(proposal.code, candidate_path, "exec")
        except SyntaxError:
            experiments.append(
                {
                    **entry,
                    "decision": "invalid",
                    "observed_attribution": "syntax_failure",
                }
            )
            continue
        observation = _evaluate_candidate(root, task, proposal.code)
        public_executions += 1
        attribution = _attribution(best, observation)
        accepted = observation.correct and (
            not best.correct or observation.score > best.score
        )
        experiments.append(
            {
                **entry,
                "correct": observation.correct,
                "score": observation.score,
                "decision": "accepted" if accepted else "rejected",
                "observed_attribution": attribution,
            }
        )
        if accepted:
            best = observation
            best_code = proposal.code
            best_hash = digest
    initial_path.write_text(best_code, encoding="utf-8")
    record = {
        "format": "epoch-research-record",
        "version": 1,
        "method_architecture": "epoch-evidence-loop-v1",
        "task_id": task["task_id"],
        "seed": seed,
        "initial_candidate_sha256": sha256(initial_code.encode("utf-8")).hexdigest(),
        "best_candidate_sha256": best_hash,
        "best_correct": best.correct,
        "best_score": best.score,
        "semantic_calls": semantic_calls,
        "public_executions": public_executions,
        "stop_reason": stop_reason,
        "experiments": experiments,
    }
    record_path = root / "research-record.json"
    record_text = canonical_json(record) + "\n"
    record_path.write_text(record_text, encoding="utf-8")
    return EpochResearchResult(
        task["task_id"],
        best_hash,
        best.score,
        best.correct,
        semantic_calls,
        public_executions,
        stop_reason,
        sha256(record_text.encode("utf-8")).hexdigest(),
    )

def openai_http_transport() -> ChatTransport:
    base = os.environ.get("OPENAI_BASE_URL") or os.environ.get("OPENAI_API_BASE")
    key = os.environ.get("OPENAI_API_KEY")
    model = os.environ.get("EPOCH_MODEL", "DeepSeek-V4-Flash")
    if not base or not key:
        raise ValueError("local model proxy environment is unavailable")
    endpoint = base.rstrip("/") + "/chat/completions"
    timeout = float(os.environ.get("EPOCH_PROXY_REQUEST_TIMEOUT_SECONDS", "130"))

    def call(messages: list[dict[str, str]]) -> str:
        body = json.dumps(
            {
                "model": model,
                "messages": messages,
                "temperature": 0.7,
                "max_tokens": 4096,
            },
            ensure_ascii=False,
        ).encode("utf-8")
        request = Request(
            endpoint,
            data=body,
            headers={"Authorization": f"Bearer {key}", "Content-Type": "application/json"},
            method="POST",
        )
        try:
            with urlopen(request, timeout=timeout) as response:
                payload = json.loads(response.read())
        except (HTTPError, URLError, OSError, json.JSONDecodeError) as error:
            raise RuntimeError("local model proxy request failed") from error
        try:
            content = payload["choices"][0]["message"]["content"]
        except (KeyError, IndexError, TypeError) as error:
            raise RuntimeError("local model proxy response is invalid") from error
        if not isinstance(content, str):
            raise RuntimeError("local model proxy content is not text")
        return content

    return call

def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--task", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--seed", type=int, default=0)
    args = parser.parse_args(argv)
    task = json.loads(args.task.read_text(encoding="utf-8"))
    result = run_epoch_research(
        args.task.resolve().parent,
        task,
        openai_http_transport(),
        seed=args.seed,
    )
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(canonical_json(result) + "\n", encoding="utf-8")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
