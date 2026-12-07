"""Private unlabeled runtime-stress admission for every research method."""

from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
from typing import Any

from epoch.runtime.experiment_replay import replay_candidate
from epoch.control.task import ResearchTaskPackage
from epoch.core.canonical import content_id

_LABEL_KEYS = {"answer", "correct", "expected", "label", "optimum", "score"}

@dataclass(frozen=True)
class RuntimeAdmissionResult:
    format: str
    version: int
    commitment_sha256: str
    candidate_sha256: str
    item_count: int
    input_hash: str
    replay_hashes: tuple[str, str]
    replayed: bool

def _contains_label(value: Any) -> bool:
    if isinstance(value, dict):
        return bool(set(value) & _LABEL_KEYS) or any(
            _contains_label(item) for item in value.values()
        )
    if isinstance(value, list):
        return any(_contains_label(item) for item in value)
    return False

def load_runtime_stress_inputs(
    task: ResearchTaskPackage, benchmark_root: Path
) -> tuple[Any, ...]:
    commitment = task.metadata.get("runtime_stress")
    if not isinstance(commitment, dict) or set(commitment) != {
        "algorithm",
        "digest",
        "item_count",
        "relative_path",
    }:
        raise ValueError("runtime-stress commitment is missing or invalid")
    if commitment["algorithm"] != "sha256":
        raise ValueError("runtime-stress commitment algorithm must be sha256")
    relative = commitment["relative_path"]
    if not isinstance(relative, str) or not relative.startswith("private/runtime-stress/"):
        raise ValueError("runtime-stress path must remain private")
    root = Path(benchmark_root).resolve()
    path = (root / relative).resolve()
    try:
        path.relative_to(root / "private" / "runtime-stress")
    except ValueError as error:
        raise ValueError("runtime-stress path escapes the private root") from error
    if not path.is_file() or path.is_symlink():
        raise ValueError("runtime-stress payload must be a regular file")
    encoded = path.read_bytes()
    if sha256(encoded).hexdigest() != commitment["digest"]:
        raise ValueError("runtime-stress commitment mismatch")
    try:
        payload = json.loads(encoded)
    except (UnicodeDecodeError, json.JSONDecodeError) as error:
        raise ValueError("runtime-stress payload is invalid JSON") from error
    if (
        not isinstance(payload, dict)
        or set(payload) != {"format", "version", "task_id", "instances"}
        or payload["format"] != "epoch-runtime-stress-inputs"
        or payload["version"] != 1
        or payload["task_id"] != task.task_id
        or not isinstance(payload["instances"], list)
        or not payload["instances"]
        or len(payload["instances"]) != commitment["item_count"]
    ):
        raise ValueError("runtime-stress payload identity is invalid")
    if _contains_label(payload["instances"]):
        raise ValueError("runtime-stress inputs must not contain labels or scores")
    return tuple(payload["instances"])

def replay_runtime_stress(
    task: ResearchTaskPackage,
    candidate: Path,
    task_api: Path,
    benchmark_root: Path,
    *,
    timeout_seconds: float = 5.0,
) -> RuntimeAdmissionResult:
    instances = load_runtime_stress_inputs(task, benchmark_root)
    candidate = Path(candidate)
    task_api = Path(task_api)
    if not candidate.is_file() or candidate.is_symlink():
        raise ValueError("runtime-admission candidate must be a regular file")
    if not task_api.is_file() or task_api.is_symlink():
        raise ValueError("runtime-admission task API must be a regular file")
    with TemporaryDirectory(prefix="epoch-runtime-admission-") as directory:
        clean = Path(directory)
        clean_candidate = clean / "experiment.py"
        shutil.copyfile(candidate, clean_candidate)
        shutil.copyfile(task_api, clean / "epoch_task_api.py")
        first = replay_candidate(
            clean_candidate, instances, timeout_seconds=timeout_seconds
        )
        second = replay_candidate(
            clean_candidate, instances, timeout_seconds=timeout_seconds
        )
    first_hash = content_id(first)
    second_hash = content_id(second)
    commitment = task.metadata["runtime_stress"]
    return RuntimeAdmissionResult(
        "epoch-runtime-stress-admission",
        1,
        commitment["digest"],
        sha256(candidate.read_bytes()).hexdigest(),
        len(instances),
        content_id(instances),
        (first_hash, second_hash),
        first_hash == second_hash,
    )
