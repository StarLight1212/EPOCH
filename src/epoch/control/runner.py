"""Deterministic public AutoResearch scheduling without hidden-outcome access."""

from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
from types import MappingProxyType
from typing import Callable, Optional

from epoch.control.adapters import (
    AdapterExecutionPlan,
    ResearchMethodAdapter,
    assert_paper_adapter_equivalence,
)
from epoch.control.task import ResearchTaskPackage, seal_research_task
from epoch.core.canonical import canonical_json, content_id

_PAPER_METHOD_ORDER = (
    "epoch",
    "ai-scientist-v1",
    "ai-scientist-v2",
    "openevolve",
    "adaevolve",
)
_RESULT_STATUSES = {
    "completed",
    "failed",
    "timeout",
    "budget_exceeded",
    "unavailable",
    "executor_error",
    "infrastructure_invalid",
}

def _sha(name: str, value: Optional[str]) -> None:
    if value is None:
        return
    if len(value) != 64 or any(character not in "0123456789abcdef" for character in value):
        raise ValueError(f"{name} must be a lowercase SHA-256")

@dataclass(frozen=True)
class ScheduleCell:
    cell_id: str
    task_id: str
    family: str
    method: str
    seed: int
    task_hash: str
    public_payload_hash: str
    plan: AdapterExecutionPlan

    def __post_init__(self) -> None:
        for name in ("cell_id", "task_hash", "public_payload_hash"):
            _sha(name, getattr(self, name))
        if self.plan.method != self.method:
            raise ValueError("schedule cell method and adapter plan differ")
        if self.plan.public_payload_hash != self.public_payload_hash:
            raise ValueError("schedule cell and adapter public payload differ")

@dataclass(frozen=True)
class BenchmarkSchedule:
    format: str
    version: int
    manifest_hash: str
    cells: tuple[ScheduleCell, ...]

    def __post_init__(self) -> None:
        if self.format != "epoch-autoresearch-schedule" or self.version != 1:
            raise ValueError("expected epoch-autoresearch-schedule version 1")
        _sha("manifest_hash", self.manifest_hash)
        if not self.cells or len({cell.cell_id for cell in self.cells}) != len(self.cells):
            raise ValueError("schedule cells must be non-empty and unique")

    @property
    def schedule_hash(self) -> str:
        return content_id(self)

@dataclass(frozen=True)
class PublicCellResult:
    cell_id: str
    task_id: str
    family: str
    method: str
    seed: int
    status: str
    public_outcome_hash: Optional[str]
    budget_hash: Optional[str]
    error_class: Optional[str]
    transport_attempts: int
    semantic_responses: int

    def __post_init__(self) -> None:
        _sha("cell_id", self.cell_id)
        _sha("public_outcome_hash", self.public_outcome_hash)
        _sha("budget_hash", self.budget_hash)
        if self.status not in _RESULT_STATUSES:
            raise ValueError(f"unknown public result status: {self.status}")
        if self.status == "completed" and self.public_outcome_hash is None:
            raise ValueError("completed public result requires an outcome hash")
        if self.status == "completed" and self.error_class is not None:
            raise ValueError("completed public result cannot contain an error class")
        if self.error_class is not None and (
            not self.error_class or not self.error_class.replace("_", "").isalnum()
        ):
            raise ValueError("error_class must be a safe class name")
        for name in ("transport_attempts", "semantic_responses"):
            value = getattr(self, name)
            if not isinstance(value, int) or isinstance(value, bool) or value < 0:
                raise ValueError(f"{name} must be non-negative")
        if self.semantic_responses > self.transport_attempts:
            raise ValueError("semantic responses cannot exceed transport attempts")

@dataclass(frozen=True)
class PublicBenchmarkMatrix:
    format: str
    version: int
    manifest_hash: str
    schedule_hash: str
    results: tuple[PublicCellResult, ...]

    def __post_init__(self) -> None:
        if self.format != "epoch-autoresearch-public-matrix" or self.version != 1:
            raise ValueError("expected epoch-autoresearch-public-matrix version 1")
        _sha("manifest_hash", self.manifest_hash)
        _sha("schedule_hash", self.schedule_hash)

    @property
    def matrix_hash(self) -> str:
        return content_id(self)

@dataclass(frozen=True)
class PublicWorkspace:
    task_id: str
    source_workspace_hash: str
    materialized_hash: str
    file_hashes: dict[str, str]

    def __post_init__(self) -> None:
        _sha("source_workspace_hash", self.source_workspace_hash)
        _sha("materialized_hash", self.materialized_hash)
        object.__setattr__(self, "file_hashes", MappingProxyType(dict(self.file_hashes)))

def build_paper_schedule(
    tasks: tuple[ResearchTaskPackage, ...],
    adapters: tuple[ResearchMethodAdapter, ...],
    *,
    seeds: tuple[int, ...],
    manifest_hash: str,
) -> BenchmarkSchedule:
    """Build the registered five-method paper schedule."""
    _sha("manifest_hash", manifest_hash)
    if not tasks or len({task.task_id for task in tasks}) != len(tasks):
        raise ValueError("paper schedule tasks must be non-empty and unique")
    if not seeds or any(not isinstance(seed, int) or seed < 0 for seed in seeds):
        raise ValueError("paper schedule seeds must be non-empty non-negative integers")
    if len(set(seeds)) != len(seeds):
        raise ValueError("paper schedule seeds must be unique")
    adapter_by_method = {adapter.method: adapter for adapter in adapters}
    if set(adapter_by_method) != set(_PAPER_METHOD_ORDER) or len(adapters) != 5:
        raise ValueError("paper schedule requires exactly five method adapters")

    ordered_tasks = sorted(tasks, key=lambda task: (task.family, task.task_id))
    cells: list[ScheduleCell] = []
    for seed in sorted(seeds):
        for task_index, task in enumerate(ordered_tasks):
            views = tuple(adapter.workspace_view(task) for adapter in adapters)
            assert_paper_adapter_equivalence(views)
            view_by_method = {view.method: view for view in views}
            rotation = (seed + task_index) % len(_PAPER_METHOD_ORDER)
            method_order = (
                _PAPER_METHOD_ORDER[rotation:] + _PAPER_METHOD_ORDER[:rotation]
            )
            for method in method_order:
                cell_id = content_id(
                    {
                        "manifest_hash": manifest_hash,
                        "task_hash": seal_research_task(task),
                        "method": method,
                        "seed": seed,
                    }
                )
                plan = adapter_by_method[method].execution_plan(
                    task,
                    f"tasks/{task.task_id}/task.json",
                    f"outcomes/{cell_id}.json",
                )
                cells.append(
                    ScheduleCell(
                        cell_id,
                        task.task_id,
                        task.family,
                        method,
                        seed,
                        seal_research_task(task),
                        view_by_method[method].public_payload_hash,
                        plan,
                    )
                )
    return BenchmarkSchedule(
        "epoch-autoresearch-schedule", 1, manifest_hash, tuple(cells)
    )

Executor = Callable[[ScheduleCell], PublicCellResult]

def run_schedule(
    schedule: BenchmarkSchedule, executor: Executor
) -> tuple[PublicCellResult, ...]:
    results: list[PublicCellResult] = []
    for cell in schedule.cells:
        try:
            result = executor(cell)
            if (
                result.cell_id != cell.cell_id
                or result.task_id != cell.task_id
                or result.family != cell.family
                or result.method != cell.method
                or result.seed != cell.seed
            ):
                raise ValueError("executor result crossed a schedule cell boundary")
        except Exception as error:
            result = PublicCellResult(
                cell.cell_id,
                cell.task_id,
                cell.family,
                cell.method,
                cell.seed,
                "executor_error",
                None,
                None,
                type(error).__name__,
                0,
                0,
            )
        results.append(result)
    return tuple(results)

def seal_public_matrix(
    schedule: BenchmarkSchedule, results: tuple[PublicCellResult, ...]
) -> PublicBenchmarkMatrix:
    expected = {cell.cell_id: cell for cell in schedule.cells}
    result_ids = [result.cell_id for result in results]
    if len(results) != len(schedule.cells) or set(result_ids) != set(expected) or len(set(result_ids)) != len(result_ids):
        raise ValueError("public matrix requires exactly one result per schedule cell")
    by_id = {result.cell_id: result for result in results}
    ordered = []
    for cell in schedule.cells:
        result = by_id[cell.cell_id]
        if (
            result.task_id,
            result.family,
            result.method,
            result.seed,
        ) != (cell.task_id, cell.family, cell.method, cell.seed):
            raise ValueError("public matrix result crossed a schedule cell boundary")
        ordered.append(result)
    return PublicBenchmarkMatrix(
        "epoch-autoresearch-public-matrix",
        1,
        schedule.manifest_hash,
        schedule.schedule_hash,
        tuple(ordered),
    )

def write_public_matrix(path: Path, matrix: PublicBenchmarkMatrix) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(canonical_json(matrix) + "\n", encoding="utf-8")

def materialize_public_workspace(
    task: ResearchTaskPackage, source_root: Path, destination: Path
) -> PublicWorkspace:
    if destination.exists() and any(destination.iterdir()):
        raise ValueError("method workspace destination must be empty")
    contents: dict[str, bytes] = {}
    file_hashes: dict[str, str] = {}
    for relative in task.public_files:
        source = source_root / relative
        if not source.is_file() or source.is_symlink():
            raise ValueError(f"unsafe public file: {relative}")
        content = source.read_bytes()
        contents[relative] = content
        file_hashes[relative] = sha256(content).hexdigest()
    if content_id(dict(sorted(file_hashes.items()))) != task.workspace_hash:
        raise ValueError("source workspace hash mismatch")

    destination.mkdir(parents=True, exist_ok=True)
    for relative, content in contents.items():
        target = destination / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(content)
    sanitized = canonical_json(task.agent_view()) + "\n"
    (destination / "task.json").write_text(sanitized, encoding="utf-8")
    materialized_table = {
        **file_hashes,
        "task.json": sha256(sanitized.encode("utf-8")).hexdigest(),
    }
    return PublicWorkspace(
        task.task_id,
        task.workspace_hash,
        content_id(dict(sorted(materialized_table.items()))),
        materialized_table,
    )
