#!/usr/bin/env python3
"""Fail-closed integrity check for the compact manuscript summary tables."""

from __future__ import annotations
from epoch._source import project_root

import json
import math
from pathlib import Path

ROOT = project_root()
SOURCE = ROOT / "benchmarks" / "manuscript-summary.json"
PROHIBITED_KEY_PARTS = (
    "recovery",
    "negative_sample",
    "available_seed",
    "private_input",
    "holdout_payload",
)

def walk_keys(value, prefix=""):
    if isinstance(value, dict):
        for key, item in value.items():
            path = f"{prefix}.{key}" if prefix else key
            yield path, key
            yield from walk_keys(item, path)
    elif isinstance(value, list):
        for index, item in enumerate(value):
            yield from walk_keys(item, f"{prefix}[{index}]")

def finite_unit(value) -> bool:
    return isinstance(value, (int, float)) and not isinstance(value, bool) and math.isfinite(value) and 0 <= value <= 1

def main() -> int:
    payload = json.loads(SOURCE.read_text(encoding="utf-8"))
    if payload.get("format") != "epoch-compact-manuscript-summary-v2":
        raise SystemExit("unexpected summary format")
    for path, key in walk_keys(payload):
        lowered = key.lower()
        if any(part in lowered for part in PROHIBITED_KEY_PARTS):
            raise SystemExit(f"prohibited empirical payload key: {path}")

    protocol = payload["protocol"]
    if protocol != {
        "model_label": "DeepSeek-V4-Flash",
        "seeds": [2026081901, 2026081902, 2026081903],
        "methods": ["EPOCH", "AI-Scientist v1", "AI-Scientist v2", "OpenEvolve", "AdaEvolve"],
        "algotune_task_count": 12,
        "algotune_public_rows": 8,
        "algotune_terminal_rows": 32,
        "algotune_semantic_calls": 48,
        "math14_objective_count": 14,
        "agenthpo_task_count": 6,
    }:
        raise SystemExit("manuscript protocol summary drifted")

    algo = payload["algotune"]
    if algo["table"] != 1 or algo["official_replay_task_count"] != 7:
        raise SystemExit("AlgoTune display scope drift")
    algo_rows = algo["rows"]
    expected_algo = [
        ("EPOCH", 0.65, None, None),
        ("AdaEvolve", 0.53, 22.60, 0.04),
        ("AI-Scientist v1", 0.52, 24.80, 0.06),
        ("OpenEvolve", 0.50, 30.10, 0.09),
        ("AI-Scientist v2", 0.50, 30.90, 0.11),
    ]
    observed_algo = [
        (row["method"], row["development_score"], row["relative_gain_percent"], row["replay_effect"])
        for row in algo_rows
    ]
    if observed_algo != expected_algo:
        raise SystemExit("AlgoTune displayed values drifted")
    if not all(finite_unit(row["development_score"]) for row in algo_rows):
        raise SystemExit("AlgoTune score outside [0,1]")
    if any(row["replay_effect"] is not None and not -1 <= row["replay_effect"] <= 1 for row in algo_rows):
        raise SystemExit("AlgoTune replay effect outside [-1,1]")
    if algo_rows[0]["development_score"] != max(row["development_score"] for row in algo_rows):
        raise SystemExit("AlgoTune leader mismatch")

    math14 = payload["math14"]
    if math14["table"] != 2:
        raise SystemExit("Math14 display scope drift")
    expected_math = [
        ("EPOCH", 0.57, None, 1),
        ("OpenEvolve", 0.56, 0.60, 2),
        ("AdaEvolve", 0.53, 7.70, 3),
        ("AI-Scientist v2", 0.52, 9.20, 4),
        ("AI-Scientist v1", 0.51, 10.90, 5),
    ]
    observed_math = [
        (row["method"], row["mean_score"], row["relative_gain_percent"], row["rank"])
        for row in math14["rows"]
    ]
    if observed_math != expected_math:
        raise SystemExit("Math14 displayed values drifted")
    if not all(finite_unit(row["mean_score"]) for row in math14["rows"]):
        raise SystemExit("Math14 score outside [0,1]")
    if [row["rank"] for row in math14["rows"]] != list(range(1, 6)):
        raise SystemExit("Math14 rank sequence drifted")
    if [row["mean_score"] for row in math14["rows"]] != sorted(
        (row["mean_score"] for row in math14["rows"]), reverse=True
    ):
        raise SystemExit("Math14 order does not match displayed rank")

    agenthpo = payload["agenthpo"]
    expected_agenthpo = [
        ("Full EPOCH", 77.48, None, None),
        ("No memory", 64.32, -13.17, "4/0/2"),
        ("No proof admission", 40.21, -37.28, "6/0/0"),
        ("No falsifier", 35.74, -41.75, "4/1/1"),
        ("No phase controller", 21.89, -55.59, "5/0/1"),
    ]
    observed_agenthpo = [
        (row["variant"], row["normalized_mean"], row["gap"], row["full_wtl"])
        for row in agenthpo["rows"]
    ]
    if agenthpo["table"] != 3 or observed_agenthpo != expected_agenthpo:
        raise SystemExit("AgentHPO displayed values drifted")

    print(json.dumps({
        "status": "PASS",
        "algotune_rows": len(algo_rows),
        "math14_rows": len(math14["rows"]),
        "agenthpo_rows": len(agenthpo["rows"]),
        "prohibited_payload_keys": 0,
        "claim_boundary": "rounded manuscript table integrity only; not an empirical rerun",
    }, indent=2, sort_keys=True))
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
