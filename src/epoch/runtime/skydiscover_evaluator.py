"""Supervisor-owned replay for official SkyDiscover fixed-objective tasks."""

from __future__ import annotations
from epoch._source import project_root

import argparse
from contextlib import redirect_stderr, redirect_stdout
import importlib.util
import io
import json
import math
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
from typing import Any

from epoch.runtime.experiment_protocol import PublicObservation
from epoch.runtime.experiment_replay import CandidateReplayError, audit_candidate_source

ROOT = project_root()
BENCHMARK_PYTHON = ROOT / ".tools" / "benchmarks" / ".venv" / "bin" / "python"

def run_bounded_process(command, *, cwd: Path, env: dict[str, str], timeout_seconds: float):
    """Run a process group under an explicit monotonic deadline and reap it."""

    timeout = float(timeout_seconds)
    if timeout <= 0:
        raise ValueError("bounded process timeout must be positive")
    with tempfile.TemporaryFile(mode="w+t", encoding="utf-8") as stdout, tempfile.TemporaryFile(
        mode="w+t", encoding="utf-8"
    ) as stderr:
        process = subprocess.Popen(
            tuple(str(item) for item in command),
            cwd=cwd,
            env=env,
            stdout=stdout,
            stderr=stderr,
            text=True,
            start_new_session=True,
        )
        deadline = time.monotonic() + timeout
        timed_out = False
        while process.poll() is None:
            if time.monotonic() >= deadline:
                timed_out = True
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                break
            time.sleep(0.05)
        try:
            returncode = process.wait(timeout=2.0)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            returncode = process.wait(timeout=2.0)
        stdout.seek(0)
        stderr.seek(0)
        completed = subprocess.CompletedProcess(command, returncode, stdout.read(), stderr.read())
        if timed_out:
            raise subprocess.TimeoutExpired(command, timeout, output=completed.stdout, stderr=completed.stderr)
        return completed

def _json_safe(value: Any) -> Any:
    if isinstance(value, dict):
        return {str(key): _json_safe(item) for key, item in value.items()}
    if isinstance(value, (list, tuple)):
        return [_json_safe(item) for item in value]
    try:
        import numpy as np

        if isinstance(value, np.ndarray):
            return value.tolist()
        if isinstance(value, np.generic):
            return value.item()
    except ImportError:
        pass
    return value

def _worker(candidate: Path, evaluator: Path) -> int:
    os.environ["EPOCH_REPLAY_IMPORT"] = "1"
    spec = importlib.util.spec_from_file_location("epoch_official_skydiscover_evaluator", evaluator)
    if spec is None or spec.loader is None:
        raise RuntimeError("official SkyDiscover evaluator cannot be imported")
    module = importlib.util.module_from_spec(spec)
    captured = io.StringIO()
    with redirect_stdout(captured), redirect_stderr(captured):
        spec.loader.exec_module(module)
        evaluate = getattr(module, "evaluate", None)
        if not callable(evaluate):
            raise RuntimeError("official SkyDiscover evaluate callable is unavailable")
        metrics = evaluate(str(candidate))
    safe = _json_safe(metrics)
    if not isinstance(safe, dict):
        raise RuntimeError("official SkyDiscover evaluator returned a non-object")
    # Runtime telemetry is not part of the mathematical objective and makes a
    # byte-identical clean replay impossible.  Retain the authoritative score,
    # validity signals, and any error while dropping only explicitly volatile
    # timing/memory fields.
    volatile = {
        "eval_time",
        "evaluation_time",
        "execution_time",
        "max_execution_time_sec",
        "max_memory_usage_mib",
    }
    stable = {key: value for key, value in safe.items() if key not in volatile}
    sys.stdout.write(json.dumps(stable, sort_keys=True, separators=(",", ":")) + "\n")
    return 0

def replay_candidate_official_math(
    candidate: Path,
    instances: tuple[Any, ...],
    *,
    timeout_seconds: float = 600.0,
    python_executable: Path | None = None,
    support_root: Path | None = None,
) -> tuple[dict[str, Any], ...]:
    """Run an immutable official evaluator on the editable candidate path."""

    candidate = Path(candidate).resolve()
    if not candidate.is_file() or candidate.is_symlink():
        raise CandidateReplayError("SkyDiscover candidate must be a regular file")
    audit_candidate_source(candidate.read_text(encoding="utf-8"))
    if len(instances) != 1:
        raise ValueError("fixed-objective task requires exactly one public record")
    instance = instances[0]
    if not isinstance(instance, dict) or set(instance) != {
        "evaluator_relative_path",
        "task_id",
    }:
        raise ValueError("SkyDiscover fixed-objective instance is invalid")
    relative = instance["evaluator_relative_path"]
    if not isinstance(relative, str) or not relative or Path(relative).is_absolute():
        raise ValueError("SkyDiscover evaluator path is invalid")
    raw_support = candidate.parent if support_root is None else Path(support_root)
    if raw_support.is_symlink():
        raise ValueError("SkyDiscover support root must not be a symlink")
    resolved_support = raw_support.resolve()
    if not resolved_support.is_dir():
        raise ValueError("SkyDiscover support root is unavailable")
    evaluator = (resolved_support / relative).resolve()
    try:
        evaluator.relative_to(resolved_support)
    except ValueError as error:
        raise ValueError("SkyDiscover evaluator escapes the task root") from error
    if not evaluator.is_file() or evaluator.is_symlink():
        raise ValueError("SkyDiscover evaluator is unavailable")
    executable = Path(os.path.abspath(os.fspath(python_executable or BENCHMARK_PYTHON)))
    environment = {
        "EPOCH_REPLAY_IMPORT": "1",
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "PYTHONHASHSEED": "0",
        "OMP_NUM_THREADS": "1",
        "OPENBLAS_NUM_THREADS": "1",
        "MKL_NUM_THREADS": "1",
        "NUMEXPR_NUM_THREADS": "1",
        "TQDM_DISABLE": "1",
        "PYTHONPATH": os.pathsep.join(
            (str(ROOT / "src"), str(candidate.parent), str(resolved_support))
        ),
    }
    try:
        completed = run_bounded_process(
            (
                str(executable),
                "-m",
                "epoch.runtime.skydiscover_evaluator",
                "--worker",
                str(candidate),
                str(evaluator),
            ),
            cwd=candidate.parent,
            env=environment,
            timeout_seconds=float(timeout_seconds),
        )
    except subprocess.TimeoutExpired as error:
        raise CandidateReplayError("official SkyDiscover evaluator timed out") from error
    if completed.returncode != 0:
        raise CandidateReplayError("official SkyDiscover evaluator process failed")
    lines = completed.stdout.splitlines()
    if len(lines) != 1:
        raise CandidateReplayError("official SkyDiscover evaluator emitted invalid output")
    try:
        metrics = json.loads(lines[0])
    except json.JSONDecodeError as error:
        raise CandidateReplayError("official SkyDiscover metrics are not JSON") from error
    if not isinstance(metrics, dict):
        raise CandidateReplayError("official SkyDiscover metrics are not an object")
    return (metrics,)

def score_official_math(
    records: list[dict[str, Any]], outputs: tuple[Any, ...]
) -> PublicObservation:
    if len(records) != 1 or len(outputs) != 1:
        return PublicObservation(False, 0.0)
    record = records[0]
    output = outputs[0]
    if (
        not isinstance(record, dict)
        or set(record) != {"instance", "starter_raw_score"}
        or not isinstance(output, dict)
    ):
        return PublicObservation(False, 0.0)
    starter = record["starter_raw_score"]
    raw = output.get("combined_score")
    validity = output.get("validity")
    if (
        isinstance(starter, bool)
        or not isinstance(starter, (int, float))
        or not math.isfinite(float(starter))
        or float(starter) < 0
        or isinstance(raw, bool)
        or not isinstance(raw, (int, float))
        or not math.isfinite(float(raw))
        or float(raw) < 0
        or "error" in output
        or (
            validity is not None
            and (
                isinstance(validity, bool)
                or not isinstance(validity, (int, float))
                or not math.isfinite(float(validity))
                or float(validity) <= 0
            )
        )
    ):
        return PublicObservation(False, 0.0)
    if float(starter) == 0.0:
        return PublicObservation(True, float(raw) / (1.0 + float(raw)))
    ratio = float(raw) / float(starter)
    return PublicObservation(True, ratio / (1.0 + ratio))

def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--worker", action="store_true")
    parser.add_argument("candidate", nargs="?", type=Path)
    parser.add_argument("evaluator", nargs="?", type=Path)
    args = parser.parse_args()
    if not args.worker or args.candidate is None or args.evaluator is None:
        parser.error("worker mode requires candidate and evaluator")
    return _worker(args.candidate.resolve(), args.evaluator.resolve())

if __name__ == "__main__":
    raise SystemExit(main())
