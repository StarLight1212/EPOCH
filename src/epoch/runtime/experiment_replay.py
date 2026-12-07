"""Clean-process callable replay for common executable experiments."""

from __future__ import annotations

import ast
from contextlib import redirect_stderr, redirect_stdout
import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from typing import Any, Callable

_FORBIDDEN_IMPORTS = {
    "http",
    "importlib",
    "io",
    "multiprocessing",
    "os",
    "pathlib",
    "random",
    "requests",
    "secrets",
    "socket",
    "subprocess",
    "sys",
    "time",
    "urllib",
}
_FORBIDDEN_CALLS = {
    "__import__",
    "breakpoint",
    "compile",
    "eval",
    "exec",
    "input",
    "open",
}

class CandidatePolicyError(ValueError):
    """Candidate source requests a capability outside the replay contract."""

class CandidateReplayError(RuntimeError):
    """Candidate cannot be replayed under the declared callable contract."""

def audit_candidate_source(source: str) -> None:
    try:
        tree = ast.parse(source)
    except SyntaxError as error:
        raise CandidatePolicyError("candidate syntax is invalid") from error
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            roots = {alias.name.split(".", 1)[0] for alias in node.names}
            forbidden = sorted(roots & _FORBIDDEN_IMPORTS)
            if forbidden:
                raise CandidatePolicyError(
                    f"candidate imports forbidden module {forbidden[0]}"
                )
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".", 1)[0]
            if root in _FORBIDDEN_IMPORTS:
                raise CandidatePolicyError(f"candidate imports forbidden module {root}")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in _FORBIDDEN_CALLS:
                raise CandidatePolicyError(
                    f"candidate calls forbidden function {node.func.id}"
                )

def _worker(candidate: Path, solution_name: str) -> int:
    payload = json.loads(sys.stdin.read())
    os.environ["EPOCH_REPLAY_IMPORT"] = "1"
    sys.path.insert(0, str(candidate.parent))
    spec = importlib.util.spec_from_file_location("epoch_replay_candidate", candidate)
    if spec is None or spec.loader is None:
        raise CandidateReplayError("candidate module cannot be loaded")
    module = importlib.util.module_from_spec(spec)
    captured = io.StringIO()
    with redirect_stdout(captured), redirect_stderr(captured):
        spec.loader.exec_module(module)
        solution = getattr(module, solution_name, None)
        if not callable(solution):
            raise CandidateReplayError("candidate callable is unavailable")
        result = solution(payload)
    sys.stdout.write(json.dumps(result, sort_keys=True, separators=(",", ":")) + "\n")
    return 0

def _measured_worker(candidate: Path, solution_name: str) -> int:
    payload = json.loads(sys.stdin.read())
    if not isinstance(payload, dict) or set(payload) != {
        "instance",
        "repetitions",
        "warmups",
    }:
        raise CandidateReplayError("measured replay payload is invalid")
    warmups = payload["warmups"]
    repetitions = payload["repetitions"]
    if (
        not isinstance(warmups, int)
        or isinstance(warmups, bool)
        or not 0 <= warmups <= 3
        or not isinstance(repetitions, int)
        or isinstance(repetitions, bool)
        or not 1 <= repetitions <= 9
    ):
        raise CandidateReplayError("measured replay counts are invalid")
    os.environ["EPOCH_REPLAY_IMPORT"] = "1"
    sys.path.insert(0, str(candidate.parent))
    spec = importlib.util.spec_from_file_location("epoch_measured_replay_candidate", candidate)
    if spec is None or spec.loader is None:
        raise CandidateReplayError("candidate module cannot be loaded")
    module = importlib.util.module_from_spec(spec)
    captured = io.StringIO()
    with redirect_stdout(captured), redirect_stderr(captured):
        spec.loader.exec_module(module)
        solution = getattr(module, solution_name, None)
        if not callable(solution):
            raise CandidateReplayError("candidate callable is unavailable")
        for _ in range(warmups):
            solution(payload["instance"])
        results = []
        elapsed_ns = []
        for _ in range(repetitions):
            started = time.perf_counter_ns()
            result = solution(payload["instance"])
            elapsed_ns.append(max(1, time.perf_counter_ns() - started))
            results.append(result)
    serialized = [json.dumps(result, sort_keys=True, separators=(",", ":")) for result in results]
    if any(value != serialized[0] for value in serialized[1:]):
        raise CandidateReplayError("candidate result changed across timed repetitions")
    sys.stdout.write(
        json.dumps(
            {"elapsed_ns": elapsed_ns, "result": results[0]},
            sort_keys=True,
            separators=(",", ":"),
        )
        + "\n"
    )
    return 0

def _single_measured_worker(candidate: Path, solution_name: str) -> int:
    """Time exactly one solve call in a fresh interpreter process."""

    instance = json.loads(sys.stdin.read())
    os.environ["EPOCH_REPLAY_IMPORT"] = "1"
    sys.path.insert(0, str(candidate.parent))
    spec = importlib.util.spec_from_file_location("epoch_single_measured_replay_candidate", candidate)
    if spec is None or spec.loader is None:
        raise CandidateReplayError("candidate module cannot be loaded")
    module = importlib.util.module_from_spec(spec)
    captured = io.StringIO()
    with redirect_stdout(captured), redirect_stderr(captured):
        spec.loader.exec_module(module)
        solution = getattr(module, solution_name, None)
        if not callable(solution):
            raise CandidateReplayError("candidate callable is unavailable")
        started = time.perf_counter_ns()
        result = solution(instance)
        elapsed_ns = max(1, time.perf_counter_ns() - started)
    sys.stdout.write(
        json.dumps(
            {"elapsed_ns": elapsed_ns, "result": result},
            sort_keys=True,
            separators=(",", ":"),
        )
        + "\n"
    )
    return 0

def replay_candidate(
    candidate: Path,
    instances: tuple[Any, ...],
    *,
    solution_name: str = "solve",
    timeout_seconds: float = 5.0,
) -> tuple[Any, ...]:
    """Replay every instance in a distinct process without expected outputs."""
    candidate = Path(candidate).resolve()
    if not candidate.is_file() or candidate.is_symlink():
        raise CandidateReplayError("candidate must be a regular file")
    try:
        source = candidate.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as error:
        raise CandidateReplayError("candidate source is unreadable") from error
    audit_candidate_source(source)
    results = []
    for instance in instances:
        environment = {
            "EPOCH_REPLAY_IMPORT": "1",
            "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
            "PYTHONHASHSEED": "0",
        }
        try:
            completed = subprocess.run(
                (
                    sys.executable,
                    str(Path(__file__).resolve()),
                    "--worker",
                    str(candidate),
                    solution_name,
                ),
                cwd=candidate.parent,
                env=environment,
                input=json.dumps(instance, sort_keys=True, separators=(",", ":")),
                capture_output=True,
                text=True,
                timeout=timeout_seconds,
                check=False,
            )
        except subprocess.TimeoutExpired as error:
            raise CandidateReplayError("candidate replay timed out") from error
        if completed.returncode != 0:
            raise CandidateReplayError("candidate replay process failed")
        lines = completed.stdout.splitlines()
        if len(lines) != 1:
            raise CandidateReplayError("candidate replay emitted invalid output")
        try:
            results.append(json.loads(lines[0]))
        except json.JSONDecodeError as error:
            raise CandidateReplayError("candidate result is not JSON") from error
    return tuple(results)

def replay_candidate_measured(
    candidate: Path,
    instances: tuple[Any, ...],
    *,
    solution_name: str = "solve",
    timeout_seconds: float = 30.0,
    warmups: int = 1,
    repetitions: int = 3,
    python_executable: Path | None = None,
    instance_resolver: Callable[[Any], Any] | None = None,
    support_root: Path | None = None,
) -> tuple[dict[str, Any], ...]:
    """Replay with supervisor-owned warmups and nanosecond measurements.

    Candidate code cannot import clocks, files, subprocesses, or networking.
    Every instance runs in a fresh process; thread counts are fixed to one.
    """

    candidate = Path(candidate).resolve()
    if not candidate.is_file() or candidate.is_symlink():
        raise CandidateReplayError("candidate must be a regular file")
    try:
        source = candidate.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as error:
        raise CandidateReplayError("candidate source is unreadable") from error
    audit_candidate_source(source)
    if (
        not isinstance(warmups, int)
        or isinstance(warmups, bool)
        or not 0 <= warmups <= 3
        or not isinstance(repetitions, int)
        or isinstance(repetitions, bool)
        or not 1 <= repetitions <= 9
    ):
        raise ValueError("measured replay counts are invalid")
    # Preserve virtual-environment launcher symlinks.  Resolving them to the
    # framework interpreter drops the venv's site-packages on macOS.
    executable = Path(os.path.abspath(os.fspath(python_executable or sys.executable)))
    if not executable.is_file():
        raise ValueError("measured replay Python executable is unavailable")
    if instance_resolver is not None and not callable(instance_resolver):
        raise ValueError("measured replay instance resolver must be callable")
    resolved_support = None
    if support_root is not None:
        raw_support = Path(support_root)
        if raw_support.is_symlink():
            raise ValueError("measured replay support root must not be a symlink")
        resolved_support = raw_support.resolve()
        if not resolved_support.is_dir():
            raise ValueError("measured replay support root is unavailable")
    envelopes = []
    for instance in instances:
        environment = {
            "EPOCH_REPLAY_IMPORT": "1",
            "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
            "PYTHONHASHSEED": "0",
            "OMP_NUM_THREADS": "1",
            "OPENBLAS_NUM_THREADS": "1",
            "MKL_NUM_THREADS": "1",
            "NUMEXPR_NUM_THREADS": "1",
        }
        if resolved_support is not None:
            environment["PYTHONPATH"] = str(resolved_support)
        resolved_instance = (
            instance if instance_resolver is None else instance_resolver(instance)
        )
        encoded_instance = json.dumps(
            resolved_instance, sort_keys=True, separators=(",", ":")
        )

        def run_fresh() -> dict[str, Any]:
            try:
                completed = subprocess.run(
                    (
                        str(executable),
                        str(Path(__file__).resolve()),
                        "--single-measured-worker",
                        str(candidate),
                        solution_name,
                    ),
                    cwd=candidate.parent,
                    env=environment,
                    input=encoded_instance,
                    capture_output=True,
                    text=True,
                    timeout=timeout_seconds,
                    check=False,
                )
            except subprocess.TimeoutExpired as error:
                raise CandidateReplayError("candidate measured replay timed out") from error
            if completed.returncode != 0:
                raise CandidateReplayError("candidate measured replay process failed")
            lines = completed.stdout.splitlines()
            if len(lines) != 1:
                raise CandidateReplayError("candidate measured replay emitted invalid output")
            try:
                value = json.loads(lines[0])
            except json.JSONDecodeError as error:
                raise CandidateReplayError("candidate measured result is not JSON") from error
            if (
                not isinstance(value, dict)
                or set(value) != {"elapsed_ns", "result"}
                or type(value["elapsed_ns"]) is not int
                or value["elapsed_ns"] <= 0
            ):
                raise CandidateReplayError("candidate measured result envelope is invalid")
            return value

        # Warm operating-system/library caches in disposable processes.  No
        # candidate module state may survive into a timed repetition.
        for _ in range(warmups):
            run_fresh()
        timed = [run_fresh() for _ in range(repetitions)]
        serialized = [
            json.dumps(row["result"], sort_keys=True, separators=(",", ":"))
            for row in timed
        ]
        if any(value != serialized[0] for value in serialized[1:]):
            raise CandidateReplayError("candidate result changed across timed repetitions")
        envelopes.append(
            {
                "elapsed_ns": [row["elapsed_ns"] for row in timed],
                "result": timed[0]["result"],
            }
        )
    return tuple(envelopes)

def main() -> int:
    if len(sys.argv) == 4 and sys.argv[1] == "--worker":
        return _worker(Path(sys.argv[2]).resolve(), sys.argv[3])
    if len(sys.argv) == 4 and sys.argv[1] == "--measured-worker":
        return _measured_worker(Path(sys.argv[2]).resolve(), sys.argv[3])
    if len(sys.argv) == 4 and sys.argv[1] == "--single-measured-worker":
        return _single_measured_worker(Path(sys.argv[2]).resolve(), sys.argv[3])
    raise SystemExit(
        "usage: autoresearch_experiment_replay.py "
        "(--worker|--measured-worker|--single-measured-worker) CANDIDATE SOLUTION"
    )

if __name__ == "__main__":
    raise SystemExit(main())
