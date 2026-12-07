"""Paper-scoped data loading and scoring for AlgoTune and Math14.

This module intentionally contains no synthetic benchmark generators.  It only
validates frozen task packets from the two executable benchmark families
reported in the manuscript.
"""

from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path
from types import MappingProxyType
from typing import Any, Mapping

from epoch.control.manifest import BenchmarkManifest, ManifestSeal
from epoch.control.task import ResearchTaskPackage
from epoch.core.canonical import canonical_json
from epoch.runtime.experiment_protocol import PublicObservation

PAPER_FAMILIES = (
    "external-algorithm-engineering",
    "external-math-construction",
)
PAPER_METRICS = (
    "algotune_speedup",
    "skydiscover_official_fixed",
)


@dataclass(frozen=True)
class FrozenCommonExperimentBenchmark:
    """Verified public task packages plus sealed terminal-data commitments."""

    manifest: BenchmarkManifest
    seal: ManifestSeal
    tasks: Mapping[str, ResearchTaskPackage]
    task_roots: Mapping[str, Path]
    holdout_paths: Mapping[str, Path]

    def __post_init__(self) -> None:
        object.__setattr__(self, "tasks", MappingProxyType(dict(self.tasks)))
        object.__setattr__(self, "task_roots", MappingProxyType(dict(self.task_roots)))
        object.__setattr__(
            self, "holdout_paths", MappingProxyType(dict(self.holdout_paths))
        )


def _strict_data(value: Any) -> dict[str, Any]:
    expected = {
        "family",
        "format",
        "metric",
        "records",
        "solution_name",
        "split",
        "task_id",
        "version",
    }
    if not isinstance(value, dict) or set(value) != expected:
        raise ValueError("experiment data has missing or unknown fields")
    if value["format"] != "epoch-common-experiment-data" or value["version"] != 1:
        raise ValueError("expected epoch-common-experiment-data version 1")
    if value["family"] not in PAPER_FAMILIES:
        raise ValueError("task family is outside the manuscript benchmark scope")
    if value["metric"] not in PAPER_METRICS:
        raise ValueError("metric is outside the manuscript benchmark scope")
    if value["split"] not in {"public", "hidden"}:
        raise ValueError("experiment data split is invalid")
    if value["solution_name"] != "solve":
        raise ValueError("experiment solution must be solve")
    if not isinstance(value["records"], list) or not value["records"]:
        raise ValueError("experiment records must be a non-empty list")
    canonical_json(value)
    return value


def load_experiment_data(path: Path) -> dict[str, Any]:
    try:
        value = json.loads(Path(path).read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as error:
        raise ValueError("experiment data is unreadable") from error
    return _strict_data(value)


def public_instances(data: Mapping[str, Any]) -> tuple[Any, ...]:
    value = _strict_data(dict(data))
    try:
        return tuple(record["instance"] for record in value["records"])
    except (KeyError, TypeError) as error:
        raise ValueError("experiment record is missing its instance") from error


def score_experiment(
    data: Mapping[str, Any], outputs: tuple[Any, ...]
) -> PublicObservation:
    value = _strict_data(dict(data))
    records = value["records"]
    if len(outputs) != len(records):
        return PublicObservation(False, 0.0)
    if value["metric"] == "algotune_speedup":
        from epoch.adapters.algotune.evaluator import score_measured_algotune

        return score_measured_algotune(records, outputs)

    from epoch.runtime.skydiscover_evaluator import score_official_math

    return score_official_math(records, outputs)
