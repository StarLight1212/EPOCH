"""Frozen protocol constants for the experiments reported in the manuscript.

This module is a scope contract, not an experiment generator.  It prevents
unreported task families, seeds, methods, budgets, or ablations from being
labelled as paper experiments.
"""

from __future__ import annotations

from dataclasses import dataclass

METHODS = (
    "epoch",
    "ai-scientist-v1",
    "ai-scientist-v2",
    "openevolve",
    "adaevolve",
)
SEEDS = (2026081901, 2026081902, 2026081903)
MODEL_LABEL = "DeepSeek-V4-Flash"

ALGOTUNE_TASKS = (
    "affine_transform",
    "communicability",
    "convolve2d",
    "zeta_zero_count",
    "cyclic_independent_set",
    "real_eigenvalues",
    "fft_convolution",
    "maximum_common_subgraph",
    "nmf",
    "robertson_ode",
    "real_polynomial",
    "svm",
)
ALGOTUNE_PUBLIC_ROWS = 8
ALGOTUNE_TERMINAL_ROWS = 32
ALGOTUNE_SEMANTIC_CALLS = 48
ALGOTUNE_WARMUPS = 1
ALGOTUNE_REPETITIONS = 3
ALGOTUNE_TIMEOUT_SECONDS = 600

MATH14_OBJECTIVE_COUNT = 14

AGENTHPO_TASKS = (
    "ART 2048",
    "ModernBERT MNLI",
    "NoisyGL Cora",
    "RankUp UTKFace",
    "SparseTSF ETTm1",
    "TabM California",
)
AGENTHPO_VARIANTS = (
    "full",
    "no-memory",
    "no-falsifier",
    "no-proof-admission",
    "no-phase-controller",
)

DISCOVERY_CASE_IDS = (
    "A1", "A2", "A3", "A4", "M1", "M2", "M3", "M4", "M5", "M6",
)


@dataclass(frozen=True)
class ManuscriptProtocol:
    methods: tuple[str, ...] = METHODS
    seeds: tuple[int, ...] = SEEDS
    model_label: str = MODEL_LABEL
    algotune_tasks: tuple[str, ...] = ALGOTUNE_TASKS
    algotune_public_rows: int = ALGOTUNE_PUBLIC_ROWS
    algotune_terminal_rows: int = ALGOTUNE_TERMINAL_ROWS
    algotune_semantic_calls: int = ALGOTUNE_SEMANTIC_CALLS
    math14_objective_count: int = MATH14_OBJECTIVE_COUNT
    agenthpo_tasks: tuple[str, ...] = AGENTHPO_TASKS
    agenthpo_variants: tuple[str, ...] = AGENTHPO_VARIANTS
    discovery_case_ids: tuple[str, ...] = DISCOVERY_CASE_IDS


MANUSCRIPT_PROTOCOL = ManuscriptProtocol()


def validate_manuscript_protocol(protocol: ManuscriptProtocol) -> None:
    """Reject any experiment contract that drifts beyond the paper."""

    if protocol != MANUSCRIPT_PROTOCOL:
        raise ValueError("experiment contract differs from the manuscript protocol")
    if len(protocol.methods) != 5 or len(protocol.seeds) != 3:
        raise ValueError("benchmark method/seed matrix is incomplete")
    if len(protocol.algotune_tasks) != 12:
        raise ValueError("AlgoTune task cohort must contain twelve tasks")
    if (protocol.algotune_public_rows, protocol.algotune_terminal_rows) != (8, 32):
        raise ValueError("AlgoTune data views do not match the manuscript")
    if protocol.algotune_semantic_calls != 48:
        raise ValueError("AlgoTune semantic-call budget must be 48")
    if protocol.math14_objective_count != 14:
        raise ValueError("Math14 must contain fourteen objectives")
    if len(protocol.agenthpo_tasks) != 6 or len(protocol.agenthpo_variants) != 5:
        raise ValueError("AgentHPO ablation scope is incomplete")
    if protocol.discovery_case_ids != DISCOVERY_CASE_IDS:
        raise ValueError("discovery scope must be exactly four algorithmic plus six mathematical cases")
