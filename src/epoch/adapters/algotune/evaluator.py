"""Supervisor-owned correctness and speed scoring for real AlgoTune tasks."""

from __future__ import annotations
from epoch._source import project_root

import argparse
import base64
import binascii
from contextlib import redirect_stderr, redirect_stdout
import importlib
import io
import json
import math
import os
from pathlib import Path
import statistics
import subprocess
import sys
from typing import Any, Callable

from epoch.runtime.experiment_protocol import PublicObservation

ROOT = project_root()
ALGOTUNE_ROOT = ROOT / ".tools" / "benchmarks" / "algotune"
ALGOTUNE_DATA_ROOT = ROOT / ".tools" / "benchmarks" / "algotune-data-jsonl" / "data"
BENCHMARK_PYTHON = ROOT / ".tools" / "benchmarks" / ".venv" / "bin" / "python"

def _task_class(task_id: str):
    from AlgoTuneTasks.base import Task

    module = importlib.import_module(f"AlgoTuneTasks.{task_id}.{task_id}")
    classes = [
        value
        for value in vars(module).values()
        if (
            isinstance(value, type)
            and value is not Task
            and issubclass(value, Task)
            and value.__module__ == module.__name__
        )
    ]
    if len(classes) != 1:
        raise RuntimeError(f"cannot identify AlgoTune task class: {task_id}")
    return classes[0]

def _decode_dataset_problem(task_id: str, value: Any) -> Any:
    base = (ALGOTUNE_DATA_ROOT / task_id).resolve()

    def external(relative: Any) -> Path:
        if not isinstance(relative, str):
            raise ValueError("AlgoTune external reference path is invalid")
        path = (base / relative).resolve()
        try:
            path.relative_to(base)
        except ValueError as error:
            raise ValueError("AlgoTune external reference escapes its task root") from error
        if not path.is_file() or path.is_symlink():
            raise ValueError("AlgoTune external reference is unavailable")
        return path

    def decode(item: Any) -> Any:
        if isinstance(item, list):
            return [decode(part) for part in item]
        if not isinstance(item, dict):
            return item
        type_name = item.get("__type__")
        if type_name == "bytes_ref":
            return external(item.get("bin_path")).read_bytes()
        if type_name == "bytes":
            try:
                return base64.b64decode(item["data_b64"], validate=True)
            except (KeyError, binascii.Error, TypeError, ValueError) as error:
                raise ValueError("AlgoTune inline bytes encoding is invalid") from error
        if type_name == "ndarray_ref":
            import numpy as np

            return np.load(external(item.get("npy_path")), allow_pickle=False)
        if type_name == "ndarray_b64":
            import numpy as np

            try:
                raw = base64.b64decode(item["data_b64"], validate=True)
                return np.frombuffer(raw, dtype=np.dtype(item["dtype"])).reshape(
                    tuple(item["shape"])
                )
            except (KeyError, binascii.Error, TypeError, ValueError) as error:
                raise ValueError("AlgoTune inline ndarray encoding is invalid") from error
        if type_name == "ndarray":
            import numpy as np

            try:
                return np.asarray(item["data"], dtype=np.dtype(item["dtype"])).reshape(
                    tuple(item["shape"])
                )
            except (KeyError, TypeError, ValueError) as error:
                raise ValueError("AlgoTune ndarray encoding is invalid") from error
        if type_name == "tuple":
            try:
                return tuple(decode(part) for part in item["data"])
            except (KeyError, TypeError) as error:
                raise ValueError("AlgoTune tuple encoding is invalid") from error
        return {key: decode(part) for key, part in item.items()}

    return decode(value)

def _candidate_wire(value: Any) -> Any:
    if isinstance(value, bytes):
        return {"__epoch_bytes_b64__": base64.b64encode(value).decode("ascii")}
    try:
        import numpy as np

        if isinstance(value, np.ndarray):
            return value.tolist()
        if isinstance(value, np.generic):
            return value.item()
    except ImportError:
        pass
    if isinstance(value, dict):
        return {str(key): _candidate_wire(item) for key, item in value.items()}
    if isinstance(value, (list, tuple)):
        return [_candidate_wire(item) for item in value]
    return value

def candidate_algotune_instance(instance: Any) -> dict[str, Any]:
    """Resolve one public AlgoTune row into a JSON-safe candidate view.

    Resolution is deliberately one instance at a time so large official byte
    payloads never need to be duplicated into the public task package.
    """

    if (
        not isinstance(instance, dict)
        or set(instance) != {"problem", "task_id"}
        or not isinstance(instance["task_id"], str)
    ):
        raise ValueError("AlgoTune candidate instance has the wrong contract")
    task_id = instance["task_id"]
    problem = _decode_dataset_problem(task_id, instance["problem"])
    return {"task_id": task_id, "problem": _candidate_wire(problem)}

def _prepare_problem(task_id: str, value: Any) -> Any:
    value = _decode_dataset_problem(task_id, value)
    if task_id == "eigenvalues_real":
        import numpy as np

        return np.asarray(value, dtype=float)
    if task_id == "convolve2d_full_fill":
        import numpy as np

        return tuple(np.asarray(part, dtype=float) for part in value)
    if task_id == "affine_transform_2d":
        import numpy as np

        result = dict(value)
        result["image"] = np.asarray(result["image"], dtype=float)
        result["matrix"] = np.asarray(result["matrix"], dtype=float)
        return result
    return value

def _prepare_result(task_id: str, value: Any) -> Any:
    if task_id == "communicability":
        if not isinstance(value, dict) or set(value) != {"communicability"}:
            raise ValueError("communicability candidate result has the wrong contract")
        matrix = value["communicability"]
        if not isinstance(matrix, dict):
            raise ValueError("communicability candidate matrix has the wrong contract")
        if any(not isinstance(row, dict) for row in matrix.values()):
            raise ValueError("communicability candidate row has the wrong contract")
        try:
            return {
                "communicability": {
                    int(left): {
                        int(right): float(score)
                        for right, score in row.items()
                    }
                    for left, row in matrix.items()
                }
            }
        except (TypeError, ValueError) as error:
            raise ValueError("communicability candidate keys are invalid") from error
    if task_id != "aes_gcm_encryption":
        return value
    if not isinstance(value, dict) or set(value) != {"ciphertext_b64", "tag_b64"}:
        raise ValueError("AES candidate result has the wrong contract")
    try:
        return {
            "ciphertext": base64.b64decode(value["ciphertext_b64"], validate=True),
            "tag": base64.b64decode(value["tag_b64"], validate=True),
        }
    except (binascii.Error, TypeError, ValueError) as error:
        raise ValueError("AES candidate result is not valid base64") from error

def _worker() -> int:
    payload = json.loads(sys.stdin.read())
    if not isinstance(payload, dict) or set(payload) != {"cases", "task_id"}:
        raise ValueError("AlgoTune validation payload is invalid")
    task_id = payload["task_id"]
    if not isinstance(task_id, str) or not task_id.isidentifier():
        raise ValueError("AlgoTune task ID is invalid")
    sys.path.insert(0, str(ALGOTUNE_ROOT))
    captured = io.StringIO()
    with redirect_stdout(captured), redirect_stderr(captured):
        task = _task_class(task_id)()
        valid = []
        for case in payload["cases"]:
            if not isinstance(case, dict) or set(case) != {"problem", "result"}:
                raise ValueError("AlgoTune validation case is invalid")
            try:
                problem = _prepare_problem(task_id, case["problem"])
                result = _prepare_result(task_id, case["result"])
                accepted = bool(task.is_solution(problem, result))
            except Exception:
                accepted = False
            valid.append(accepted)
    sys.stdout.write(json.dumps({"valid": valid}, separators=(",", ":")) + "\n")
    return 0

def _validate_batch(task_id: str, cases: list[dict[str, Any]]) -> list[bool]:
    if not BENCHMARK_PYTHON.is_file():
        raise ValueError("AlgoTune benchmark Python is unavailable")
    environment = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "PYTHONHASHSEED": "0",
        "PYTHONPATH": os.pathsep.join((str(ROOT / "src"), str(ALGOTUNE_ROOT))),
        "OMP_NUM_THREADS": "1",
        "OPENBLAS_NUM_THREADS": "1",
        "MKL_NUM_THREADS": "1",
        "NUMEXPR_NUM_THREADS": "1",
    }
    completed = subprocess.run(
        (str(BENCHMARK_PYTHON), "-m", "epoch.adapters.algotune.evaluator", "--worker"),
        cwd=ROOT,
        env=environment,
        input=json.dumps({"task_id": task_id, "cases": cases}, separators=(",", ":")),
        capture_output=True,
        text=True,
        timeout=600,
        check=False,
    )
    if completed.returncode != 0:
        raise RuntimeError("AlgoTune verifier process failed")
    payload = json.loads(completed.stdout)
    if not isinstance(payload, dict) or set(payload) != {"valid"}:
        raise RuntimeError("AlgoTune verifier returned an invalid payload")
    valid = payload["valid"]
    if not isinstance(valid, list) or len(valid) != len(cases) or any(type(value) is not bool for value in valid):
        raise RuntimeError("AlgoTune verifier returned invalid decisions")
    return valid

def score_measured_algotune(
    records: list[dict[str, Any]],
    outputs: tuple[Any, ...],
    *,
    validator: Callable[[str, list[dict[str, Any]]], list[bool]] = _validate_batch,
) -> PublicObservation:
    if len(records) != len(outputs) or not records:
        return PublicObservation(False, 0.0)
    task_ids = {record.get("task_id") for record in records if isinstance(record, dict)}
    if len(task_ids) != 1 or not all(isinstance(task_id, str) for task_id in task_ids):
        raise ValueError("AlgoTune score batch must contain exactly one task")
    task_id = next(iter(task_ids))
    cases = []
    decisions = []
    speedups = []
    for record, envelope in zip(records, outputs):
        if set(record) != {"instance", "reference_ns", "task_id"}:
            raise ValueError("AlgoTune record has the wrong contract")
        instance = record["instance"]
        if (
            not isinstance(instance, dict)
            or set(instance) != {"problem", "task_id"}
            or instance["task_id"] != task_id
        ):
            raise ValueError("AlgoTune candidate instance has the wrong contract")
        reference = record["reference_ns"]
        if not isinstance(reference, list) or not reference or any(type(value) is not int or value <= 0 for value in reference):
            raise ValueError("AlgoTune reference timing is invalid")
        if (
            not isinstance(envelope, dict)
            or set(envelope) != {"elapsed_ns", "result"}
            or not isinstance(envelope["elapsed_ns"], list)
            or not envelope["elapsed_ns"]
            or any(type(value) is not int or value <= 0 for value in envelope["elapsed_ns"])
        ):
            return PublicObservation(False, 0.0)
        reference_median = float(statistics.median(reference))
        candidate_median = float(statistics.median(envelope["elapsed_ns"]))
        speedups.append(reference_median / candidate_median)
        case = {"problem": instance["problem"], "result": envelope["result"]}
        if task_id == "aes_gcm_encryption":
            # Keep peak memory bounded for 298 MB official instances.  A
            # method-neutral verifier process still checks every case.
            decision = validator(task_id, [case])
            if len(decision) != 1:
                raise RuntimeError("AlgoTune verifier returned the wrong decision count")
            decisions.extend(decision)
        else:
            cases.append(case)
    if task_id != "aes_gcm_encryption":
        decisions = validator(task_id, cases)
    if len(decisions) != len(records) or not all(decisions):
        return PublicObservation(False, 0.0)
    geometric_speedup = math.exp(sum(math.log(value) for value in speedups) / len(speedups))
    # Monotone bounded view: 1x maps to 0.5, 16x to 1, and 1/16x to 0.
    score = min(1.0, max(0.0, 0.5 + math.log2(geometric_speedup) / 8.0))
    return PublicObservation(True, score)

def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--worker", action="store_true")
    args = parser.parse_args()
    if not args.worker:
        raise SystemExit("--worker is required")
    return _worker()

if __name__ == "__main__":
    raise SystemExit(main())
