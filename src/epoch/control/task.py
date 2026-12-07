"""Neutral, content-addressed task packages for matched AutoResearch runs."""

from __future__ import annotations

from dataclasses import dataclass, fields
import json
from pathlib import Path, PurePosixPath
import re
from types import MappingProxyType
from typing import Any, Mapping

from epoch.core.canonical import canonical_json as _canonical_json
from epoch.core.canonical import content_id

_IDENTIFIER = re.compile(r"^[a-z0-9][a-z0-9._-]*$")
_SHA256 = re.compile(r"^[0-9a-f]{64}$")

def _identifier(name: str, value: str) -> None:
    if not isinstance(value, str) or _IDENTIFIER.fullmatch(value) is None:
        raise ValueError(f"{name} must be a lowercase stable identifier")

def _safe_path(value: str) -> PurePosixPath:
    if not isinstance(value, str) or not value or "\\" in value or "\x00" in value:
        raise ValueError(f"path must be a safe relative POSIX path: {value!r}")
    path = PurePosixPath(value)
    if (
        path.is_absolute()
        or value == "."
        or any(part in {"", ".", ".."} or ":" in part for part in path.parts)
    ):
        raise ValueError(f"path must be a safe relative POSIX path: {value!r}")
    return path

def _paths(values: tuple[str, ...], *, allow_empty: bool = False) -> tuple[PurePosixPath, ...]:
    if not values and not allow_empty:
        raise ValueError("path list must not be empty")
    parsed = tuple(_safe_path(value) for value in values)
    if len(set(parsed)) != len(parsed):
        raise ValueError("path list contains duplicates")
    return parsed

def _covers(parent: PurePosixPath, child: PurePosixPath) -> bool:
    return len(parent.parts) <= len(child.parts) and child.parts[: len(parent.parts)] == parent.parts

@dataclass(frozen=True)
class ArtifactContract:
    candidate_path: str
    editable_paths: tuple[str, ...]
    immutable_paths: tuple[str, ...]
    required_outputs: tuple[str, ...]

    def __post_init__(self) -> None:
        candidate = _safe_path(self.candidate_path)
        editable = _paths(self.editable_paths)
        immutable = _paths(self.immutable_paths, allow_empty=True)
        outputs = _paths(self.required_outputs)
        if any(_covers(left, right) or _covers(right, left) for left in editable for right in immutable):
            raise ValueError("editable and immutable paths must not overlap")
        if not any(_covers(path, candidate) for path in editable):
            raise ValueError("candidate path must be editable")
        if candidate not in outputs:
            raise ValueError("candidate path must be a required output")

@dataclass(frozen=True)
class ResourceLimits:
    semantic_calls: int
    tokens: int
    candidates: int
    public_executions: int
    verifier_executions: int
    cpu_ms: int
    accelerator_ms: int
    peak_memory_mb: int
    wall_ms: int

    def __post_init__(self) -> None:
        for field in fields(self):
            value = getattr(self, field.name)
            minimum = 0 if field.name == "accelerator_ms" else 1
            if not isinstance(value, int) or isinstance(value, bool) or value < minimum:
                relation = "non-negative" if minimum == 0 else "positive"
                raise ValueError(f"{field.name} must be a {relation} integer")

@dataclass(frozen=True)
class HoldoutCommitment:
    algorithm: str
    digest: str
    item_count: int

    def __post_init__(self) -> None:
        if self.algorithm != "sha256":
            raise ValueError("holdout commitment algorithm must be sha256")
        if not isinstance(self.digest, str) or _SHA256.fullmatch(self.digest) is None:
            raise ValueError("holdout commitment digest must be a lowercase SHA-256")
        if not isinstance(self.item_count, int) or isinstance(self.item_count, bool) or self.item_count <= 0:
            raise ValueError("holdout commitment item_count must be positive")

@dataclass(frozen=True)
class ResearchTaskPackage:
    format: str
    version: int
    task_id: str
    family: str
    split: str
    question: str
    workspace_hash: str
    public_files: tuple[str, ...]
    public_evaluator: tuple[str, ...]
    hidden_evaluator: str
    artifact_contract: ArtifactContract
    limits: ResourceLimits
    holdout: HoldoutCommitment
    metadata: Mapping[str, Any]

    def __post_init__(self) -> None:
        if self.format != "epoch-research-task":
            raise ValueError("expected epoch-research-task format")
        if self.version != 1:
            raise ValueError("expected epoch-research-task version 1")
        _identifier("task_id", self.task_id)
        _identifier("family", self.family)
        if self.split not in {"development", "confirmation"}:
            raise ValueError("split must be development or confirmation")
        if not isinstance(self.question, str) or not self.question.strip():
            raise ValueError("question must not be empty")
        if not isinstance(self.workspace_hash, str) or _SHA256.fullmatch(self.workspace_hash) is None:
            raise ValueError("workspace_hash must be a lowercase SHA-256")
        public = _paths(self.public_files)
        hidden = _safe_path(self.hidden_evaluator)
        if hidden in public:
            raise ValueError("hidden evaluator must not be a public file")
        if (
            not self.public_evaluator
            or any(not isinstance(item, str) or not item for item in self.public_evaluator)
        ):
            raise ValueError("public evaluator command must not be empty")
        candidate = _safe_path(self.artifact_contract.candidate_path)
        if candidate not in public:
            raise ValueError("candidate path must be public, editable, and declared as output")
        if not isinstance(self.metadata, Mapping):
            raise ValueError("metadata must be an object")
        metadata = dict(self.metadata)
        if any(not isinstance(key, str) or not key for key in metadata):
            raise ValueError("metadata keys must be non-empty strings")
        _canonical_json(metadata)
        object.__setattr__(self, "metadata", MappingProxyType(metadata))

    def agent_view(self) -> dict[str, Any]:
        return {
            "format": self.format,
            "version": self.version,
            "task_id": self.task_id,
            "family": self.family,
            "split": self.split,
            "question": self.question,
            "workspace_hash": self.workspace_hash,
            "public_files": list(self.public_files),
            "public_evaluator": list(self.public_evaluator),
            "artifact_contract": json.loads(_canonical_json(self.artifact_contract)),
            "limits": json.loads(_canonical_json(self.limits)),
            "holdout_commitment": json.loads(_canonical_json(self.holdout)),
            "metadata": json.loads(_canonical_json(self.metadata)),
        }

    def canonical_json(self) -> str:
        return _canonical_json(self)

def seal_research_task(task: ResearchTaskPackage) -> str:
    return content_id(task)

def _strict_object(value: Any, cls: type, label: str) -> dict[str, Any]:
    if not isinstance(value, dict):
        raise ValueError(f"{label} must be an object")
    expected = {field.name for field in fields(cls)}
    unknown = set(value) - expected
    missing = expected - set(value)
    if unknown:
        raise ValueError(f"unknown fields in {label}: {sorted(unknown)}")
    if missing:
        raise ValueError(f"missing fields in {label}: {sorted(missing)}")
    return value

def load_research_task(path: Path) -> ResearchTaskPackage:
    try:
        payload = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as error:
        raise ValueError(f"invalid research task: {error}") from error
    values = _strict_object(payload, ResearchTaskPackage, "research task")
    if values.get("format") != "epoch-research-task":
        raise ValueError("expected epoch-research-task format")
    if values.get("version") != 1:
        raise ValueError("expected epoch-research-task version 1")
    contract = ArtifactContract(
        **_strict_object(values["artifact_contract"], ArtifactContract, "artifact contract")
    )
    limits = ResourceLimits(
        **_strict_object(values["limits"], ResourceLimits, "resource limits")
    )
    holdout = HoldoutCommitment(
        **_strict_object(values["holdout"], HoldoutCommitment, "holdout commitment")
    )
    return ResearchTaskPackage(
        **{
            **values,
            "public_files": tuple(values["public_files"]),
            "public_evaluator": tuple(values["public_evaluator"]),
            "artifact_contract": ArtifactContract(
                candidate_path=contract.candidate_path,
                editable_paths=tuple(contract.editable_paths),
                immutable_paths=tuple(contract.immutable_paths),
                required_outputs=tuple(contract.required_outputs),
            ),
            "limits": limits,
            "holdout": holdout,
        }
    )
