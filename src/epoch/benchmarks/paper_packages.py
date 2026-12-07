"""Profile-independent loader for frozen EPOCH paper component packages."""

from __future__ import annotations

from hashlib import sha256
import json
from pathlib import Path

from epoch.benchmarks.experiment_benchmark import FrozenCommonExperimentBenchmark
from epoch.control.manifest import (
    BenchmarkManifest,
    GateThresholds,
    ManifestSeal,
    MethodBinding,
    TaskAssignment,
    verify_manifest,
)
from epoch.control.task import load_research_task, seal_research_task
from epoch.core.canonical import content_id

def _sha(path: Path) -> str:
    return sha256(path.read_bytes()).hexdigest()

def load_paper_component_benchmark(root: Path) -> FrozenCommonExperimentBenchmark:
    """Verify a paper component without imposing legacy benchmark ID profiles.

    Private commitment bytes are not opened. The task-package manifest and the
    five-method paper schedule are both checked against the version-2 baseline
    lock.
    """

    root = Path(root).resolve()
    payload = json.loads((root / "manifest.json").read_text(encoding="utf-8"))
    manifest = BenchmarkManifest(
        payload["format"],
        payload["version"],
        payload["benchmark_id"],
        payload["phase"],
        tuple(TaskAssignment(**item) for item in payload["tasks"]),
        tuple(MethodBinding(**item) for item in payload["methods"]),
        GateThresholds(**payload["thresholds"]),
        payload["baseline_lock_hash"],
        tuple(payload["opened_confirmation_task_ids"]),
        None,
        payload["parent_manifest_hash"],
    )
    seal = ManifestSeal(
        **json.loads((root / "manifest-seal.json").read_text(encoding="utf-8"))
    )
    if not manifest.benchmark_id.startswith("epoch-paper-") or not verify_manifest(manifest, seal):
        raise ValueError("paper component manifest seal is invalid")
    provenance = json.loads((root / "provenance.json").read_text(encoding="utf-8"))
    if (
        not isinstance(provenance, dict)
        or provenance.get("method_outcomes_observed") is not False
        or provenance.get("generated_instances", provenance.get("generated_scoring_instances"))
        is not False
        or provenance.get("methods")
        != ["epoch", "ai-scientist-v1", "ai-scientist-v2", "openevolve", "adaevolve"]
    ):
        raise ValueError("paper component provenance gate is invalid")
    tasks = {}
    task_roots = {}
    holdout_paths = {}
    for assignment in manifest.tasks:
        task_root = root / "tasks" / assignment.split / assignment.task_id
        task = load_research_task(task_root / "task.json")
        if seal_research_task(task) != assignment.task_hash:
            raise ValueError(f"paper task hash mismatch: {assignment.task_id}")
        table = {name: _sha(task_root / name) for name in task.public_files}
        if content_id(dict(sorted(table.items()))) != task.workspace_hash:
            raise ValueError(f"paper public workspace hash mismatch: {assignment.task_id}")
        if (
            task.metadata.get("paper_role") != "external-confirmation-main"
            or task.metadata.get("test_payload_decoded_at_freeze") is not False
        ):
            raise ValueError(f"paper task provenance is invalid: {assignment.task_id}")
        tasks[task.task_id] = task
        task_roots[task.task_id] = task_root
        holdout_paths[task.task_id] = root / task.hidden_evaluator
    return FrozenCommonExperimentBenchmark(
        manifest,
        seal,
        tasks,
        task_roots,
        holdout_paths,
    )
