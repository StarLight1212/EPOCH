"""Resolve the two source files bound into paper-protocol receipts."""

from __future__ import annotations

from pathlib import Path

_MODULE_PATHS = {
    "autoresearch_experiment_replay": "runtime/experiment_replay.py",
    "epoch_algotune_evaluator": "adapters/algotune/evaluator.py",
}


def project_root() -> Path:
    return Path(__file__).resolve().parents[2]


def source_path(module: str) -> Path:
    try:
        relative = _MODULE_PATHS[module]
    except KeyError as error:
        raise ValueError(f"source module is outside the paper-scoped inventory: {module}") from error
    path = Path(__file__).resolve().parent / relative
    if not path.is_file():
        raise FileNotFoundError(path)
    return path
