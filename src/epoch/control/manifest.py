"""Sealed benchmark manifests and the benchmark-before-cases state machine."""

from __future__ import annotations

from dataclasses import dataclass, replace
import math
import re
from typing import Optional

from epoch.core.canonical import content_id

METHODS = {
    "epoch",
    "ai-scientist-v1",
    "ai-scientist-v2",
    "openevolve",
    "adaevolve",
}
PHASES = {
    "DESIGN",
    "BENCHMARK_CALIBRATION",
    "BENCHMARK_CONFIRMATION",
    "METHOD_REVISION",
    "CASES_UNLOCKED",
    "CASE_SCREEN",
    "CASE_CONFIRMATION",
    "REPORT",
}
_TRANSITIONS = {
    "DESIGN": {"BENCHMARK_CALIBRATION"},
    "BENCHMARK_CALIBRATION": {"BENCHMARK_CONFIRMATION", "METHOD_REVISION"},
    "BENCHMARK_CONFIRMATION": {"METHOD_REVISION", "CASES_UNLOCKED"},
    "METHOD_REVISION": {"BENCHMARK_CALIBRATION", "BENCHMARK_CONFIRMATION"},
    "CASES_UNLOCKED": {"CASE_SCREEN"},
    "CASE_SCREEN": {"CASE_CONFIRMATION", "METHOD_REVISION"},
    "CASE_CONFIRMATION": {"REPORT", "CASE_SCREEN"},
    "REPORT": set(),
}
_IDENTIFIER = re.compile(r"^[a-z0-9][a-z0-9._-]*$")

def _sha(name: str, value: str, length: int = 64) -> None:
    if (
        not isinstance(value, str)
        or len(value) != length
        or any(character not in "0123456789abcdef" for character in value)
    ):
        raise ValueError(f"{name} must be a {length}-character lowercase hash")

@dataclass(frozen=True)
class TaskAssignment:
    task_id: str
    task_hash: str
    family: str
    split: str
    source_fingerprint: str
    solution_fingerprint: str

    def __post_init__(self) -> None:
        for name in ("task_id", "family"):
            value = getattr(self, name)
            if not isinstance(value, str) or _IDENTIFIER.fullmatch(value) is None:
                raise ValueError(f"{name} must be a stable lowercase identifier")
        if self.split not in {"development", "confirmation"}:
            raise ValueError("task split must be development or confirmation")
        for name in ("task_hash", "source_fingerprint", "solution_fingerprint"):
            _sha(name, getattr(self, name))

@dataclass(frozen=True)
class MethodBinding:
    method: str
    revision: str
    adapter_hash: str

    def __post_init__(self) -> None:
        if self.method not in METHODS:
            raise ValueError(f"unknown method binding: {self.method}")
        _sha("method revision", self.revision, 40)
        _sha("adapter_hash", self.adapter_hash)

@dataclass(frozen=True)
class GateThresholds:
    confidence_level: float
    min_strict_family_wins: int
    family_noninferiority_margin: float
    required_replay_rate: float
    max_false_discovery_delta: float

    def __post_init__(self) -> None:
        for name in (
            "confidence_level",
            "family_noninferiority_margin",
            "required_replay_rate",
            "max_false_discovery_delta",
        ):
            value = getattr(self, name)
            if isinstance(value, bool) or not isinstance(value, (int, float)) or not math.isfinite(value):
                raise ValueError(f"{name} must be finite")
        if not 0 < self.confidence_level < 1:
            raise ValueError("confidence_level must lie between zero and one")
        if not isinstance(self.min_strict_family_wins, int) or self.min_strict_family_wins < 1:
            raise ValueError("min_strict_family_wins must be positive")
        if self.family_noninferiority_margin < 0:
            raise ValueError("family_noninferiority_margin must be non-negative")
        if not 0 <= self.required_replay_rate <= 1:
            raise ValueError("required_replay_rate must lie in [0, 1]")

@dataclass(frozen=True)
class GateBinding:
    report_hash: str
    matrix_hash: str
    passed: bool
    methods: tuple[str, ...]
    families: tuple[str, ...]

    def __post_init__(self) -> None:
        _sha("gate report_hash", self.report_hash)
        _sha("gate matrix_hash", self.matrix_hash)
        if not isinstance(self.passed, bool):
            raise ValueError("gate passed must be boolean")
        if len(set(self.methods)) != len(self.methods):
            raise ValueError("gate methods must be unique")
        if len(set(self.families)) != len(self.families) or not self.families:
            raise ValueError("gate families must be non-empty and unique")

@dataclass(frozen=True)
class BenchmarkManifest:
    format: str
    version: int
    benchmark_id: str
    phase: str
    tasks: tuple[TaskAssignment, ...]
    methods: tuple[MethodBinding, ...]
    thresholds: GateThresholds
    baseline_lock_hash: str
    opened_confirmation_task_ids: tuple[str, ...]
    gate: Optional[GateBinding]
    parent_manifest_hash: Optional[str]

    def __post_init__(self) -> None:
        if self.format != "epoch-autoresearch-manifest" or self.version != 1:
            raise ValueError("expected epoch-autoresearch-manifest version 1")
        if _IDENTIFIER.fullmatch(self.benchmark_id) is None:
            raise ValueError("benchmark_id must be a stable lowercase identifier")
        if self.phase not in PHASES:
            raise ValueError(f"unknown benchmark phase: {self.phase}")
        if not self.tasks:
            raise ValueError("benchmark manifest requires tasks")
        task_ids = [task.task_id for task in self.tasks]
        if len(set(task_ids)) != len(task_ids):
            raise ValueError("duplicate task_id across benchmark splits")
        for field in ("task_hash", "source_fingerprint", "solution_fingerprint"):
            values = [getattr(task, field) for task in self.tasks]
            if len(set(values)) != len(values):
                raise ValueError(f"duplicate {field} leaks content across tasks")
        if len(set(self.opened_confirmation_task_ids)) != len(self.opened_confirmation_task_ids):
            raise ValueError("opened confirmation task ids must be unique")
        assignment = {task.task_id: task for task in self.tasks}
        for task_id in self.opened_confirmation_task_ids:
            if task_id not in assignment or assignment[task_id].split != "confirmation":
                raise ValueError("opened confirmation evidence cannot be reclassified")
        families = {task.family for task in self.tasks}
        for family in families:
            splits = {task.split for task in self.tasks if task.family == family}
            development_only_calibration = (
                self.phase == "BENCHMARK_CALIBRATION" and splits == {"development"}
            )
            if splits != {"development", "confirmation"} and not development_only_calibration:
                raise ValueError(
                    f"family {family} requires both development and confirmation assignments"
                )
        method_names = [method.method for method in self.methods]
        if len(method_names) != len(METHODS) or set(method_names) != METHODS:
            raise ValueError("benchmark requires exactly the five reported methods")
        _sha("baseline_lock_hash", self.baseline_lock_hash)
        if self.parent_manifest_hash is not None:
            _sha("parent_manifest_hash", self.parent_manifest_hash)
        if self.phase in {"CASES_UNLOCKED", "CASE_SCREEN", "CASE_CONFIRMATION", "REPORT"}:
            if self.gate is None or not self.gate.passed:
                raise ValueError("post-benchmark phases require a passing method gate")
            if set(self.gate.methods) != METHODS or len(self.gate.methods) != len(METHODS):
                raise ValueError("post-benchmark phases require a passing five-method gate")
            if set(self.gate.families) != families:
                raise ValueError("gate families do not match the benchmark manifest")

@dataclass(frozen=True)
class ManifestSeal:
    format: str
    version: int
    manifest_hash: str
    task_table_hash: str
    method_table_hash: str
    threshold_hash: str

def seal_manifest(manifest: BenchmarkManifest) -> ManifestSeal:
    return ManifestSeal(
        "epoch-autoresearch-manifest-seal",
        1,
        content_id(manifest),
        content_id(manifest.tasks),
        content_id(manifest.methods),
        content_id(manifest.thresholds),
    )

def verify_manifest(manifest: BenchmarkManifest, seal: ManifestSeal) -> bool:
    return seal_manifest(manifest) == seal

def transition_manifest(
    manifest: BenchmarkManifest,
    phase: str,
    *,
    gate: Optional[GateBinding] = None,
) -> BenchmarkManifest:
    if phase not in _TRANSITIONS[manifest.phase]:
        raise ValueError(f"invalid benchmark phase transition: {manifest.phase} -> {phase}")
    if phase == "CASES_UNLOCKED":
        if gate is None or not gate.passed:
            raise ValueError("cases require a passing method gate")
        if set(gate.methods) != METHODS or len(gate.methods) != len(METHODS):
            raise ValueError("cases require a passing five-method gate")
        families = {task.family for task in manifest.tasks}
        if set(gate.families) != families:
            raise ValueError("gate families do not match the manifest")
    return replace(
        manifest,
        phase=phase,
        gate=gate if gate is not None else manifest.gate,
        parent_manifest_hash=seal_manifest(manifest).manifest_hash,
    )

def archive_opened_confirmation(
    manifest: BenchmarkManifest, task_id: str
) -> BenchmarkManifest:
    assignment = {task.task_id: task for task in manifest.tasks}
    if task_id not in assignment or assignment[task_id].split != "confirmation":
        raise ValueError("only a confirmation task can be archived as opened")
    opened = tuple(sorted({*manifest.opened_confirmation_task_ids, task_id}))
    return replace(
        manifest,
        opened_confirmation_task_ids=opened,
        parent_manifest_hash=seal_manifest(manifest).manifest_hash,
    )
