"""Independent verifiers for external EPOCH-Math tasks."""

from __future__ import annotations

from dataclasses import dataclass
import itertools
import math
from typing import Any, Callable

import numpy as np

@dataclass(frozen=True)
class IndependentMathResult:
    score: float
    metrics: dict[str, float | int]

    def __post_init__(self) -> None:
        if not math.isfinite(self.score) or self.score < 0.0:
            raise ValueError("independent score must be finite and non-negative")

def _finite_array(value: Any, *, ndim: int | None = None) -> np.ndarray:
    array = np.asarray(value)
    if ndim is not None and array.ndim != ndim:
        raise ValueError("array rank mismatch")
    try:
        finite = np.isfinite(array)
    except TypeError as error:
        raise ValueError("array must be numeric") from error
    if not bool(np.all(finite)):
        raise ValueError("array must contain only finite values")
    return array

def _integral_array(value: Any, *, ndim: int | None = None) -> np.ndarray:
    array = _finite_array(value, ndim=ndim)
    rounded = np.rint(array)
    if not bool(np.all(array == rounded)):
        raise ValueError("array must be integer-valued")
    return rounded.astype(np.int64)

def _exact_integer(value: Any, *, label: str) -> int:
    if isinstance(value, (bool, np.bool_)):
        raise ValueError(f"{label} must be an exact integer")
    try:
        numeric = float(value)
    except (TypeError, ValueError) as error:
        raise ValueError(f"{label} must be an exact integer") from error
    if not math.isfinite(numeric) or numeric != round(numeric):
        raise ValueError(f"{label} must be an exact integer")
    return int(numeric)

def _verify_3ap(output: tuple[Any, ...]) -> IndependentMathResult:
    if len(output) != 3:
        raise ValueError("3AP output arity mismatch")
    values, reported_n, reported_range = output
    values = _integral_array(values).reshape(-1)
    if (
        _exact_integer(reported_n, label="3AP reported_n") != 40
        or _exact_integer(reported_range, label="3AP reported_range") != 400
        or len(values) != 40
    ):
        raise ValueError("3AP metadata mismatch")
    items = [int(value) for value in values]
    if len(set(items)) != 40 or min(items) < 0 or max(items) >= 400:
        raise ValueError("3AP set is invalid")
    members = set(items)
    differences = {
        b - a
        for a in members
        for b in members
        if b > a and (2 * b - a) in members
    }
    count = len(differences)
    return IndependentMathResult(count / 252.0, {"distinct_differences": count})

def _sidon(values: list[int]) -> bool:
    sums = set()
    for i, left in enumerate(values):
        for right in values[i:]:
            total = left + right
            if total in sums:
                return False
            sums.add(total)
    return True

def _verify_sidon_pair(output: tuple[Any, ...]) -> IndependentMathResult:
    if len(output) != 3:
        raise ValueError("Sidon output arity mismatch")
    left, right, reported_limit = output
    left = [int(value) for value in _integral_array(left).reshape(-1)]
    right = [int(value) for value in _integral_array(right).reshape(-1)]
    if _exact_integer(reported_limit, label="Sidon reported_limit") != 100:
        raise ValueError("Sidon limit mismatch")
    if len(set(left)) != len(left) or len(set(right)) != len(right):
        raise ValueError("Sidon pair contains duplicates")
    if any(value < 1 or value > 100 for value in (*left, *right)):
        raise ValueError("Sidon pair is out of range")
    if not _sidon(left) or not _sidon(right):
        raise ValueError("component is not Sidon")
    left_differences = {a - b for a in left for b in left if a != b}
    right_differences = {a - b for a in right for b in right if a != b}
    if left_differences & right_differences:
        raise ValueError("Sidon difference sets intersect")
    pair_sum = math.comb(len(left), 2) + math.comb(len(right), 2)
    return IndependentMathResult(pair_sum / 55.0, {"pair_sum": pair_sum})

def _verify_flat_polynomial(output: tuple[Any, ...]) -> IndependentMathResult:
    if len(output) != 2:
        raise ValueError("flat-polynomial output arity mismatch")
    coefficients, reported_n = output
    coefficients = _integral_array(coefficients).reshape(-1)
    if _exact_integer(reported_n, label="flat-polynomial reported_n") != 32 or len(coefficients) != 32:
        raise ValueError("flat-polynomial length mismatch")
    if not bool(np.all(np.isin(coefficients, (-1, 1)))):
        raise ValueError("flat-polynomial coefficients must be signs")
    grid_size = 65_536
    angles = 2.0 * math.pi * np.arange(grid_size) / grid_size
    powers = np.exp(1j * np.outer(angles, np.arange(32)))
    grid_maximum = float(np.max(np.abs(powers @ coefficients.astype(np.complex128))))
    # A direct derivative bound controls the gap between adjacent grid points.
    interpolation_slack = sum(range(32)) * math.pi / grid_size
    certified_upper = grid_maximum + interpolation_slack
    score = math.sqrt(32.0) / certified_upper
    return IndependentMathResult(
        score,
        {
            "grid_maximum": grid_maximum,
            "certified_upper": certified_upper,
            "grid_size": grid_size,
        },
    )

def _verify_kissing(output: tuple[Any, ...]) -> IndependentMathResult:
    if len(output) != 1:
        raise ValueError("kissing output arity mismatch")
    points = _integral_array(output[0], ndim=2)
    if points.shape[1] != 11 or len(points) < 2:
        raise ValueError("kissing point shape mismatch")
    rows = [tuple(int(value) for value in row) for row in points]
    if len(set(rows)) != len(rows) or any(not any(row) for row in rows):
        raise ValueError("kissing points must be distinct and nonzero")
    maximum_norm = max(sum(value * value for value in row) for row in rows)
    minimum_distance = min(
        sum((left[index] - right[index]) ** 2 for index in range(11))
        for left, right in itertools.combinations(rows, 2)
    )
    if minimum_distance < maximum_norm:
        raise ValueError("kissing distance condition failed")
    return IndependentMathResult(len(rows) / 593.0, {"point_count": len(rows)})

def _verify_square_packing(output: tuple[Any, ...]) -> IndependentMathResult:
    if len(output) != 2:
        raise ValueError("square-packing output arity mismatch")
    squares, reported_n = output
    squares = _finite_array(squares, ndim=2).astype(np.float64)
    if squares.shape != (12, 3) or _exact_integer(reported_n, label="square-packing reported_n") != 12:
        raise ValueError("square-packing shape mismatch")
    if bool(np.any(squares[:, 2] <= 0.0)):
        raise ValueError("square side must be positive")
    if bool(np.any(squares[:, :2] < -1e-12)):
        raise ValueError("square corner is out of range")
    if bool(np.any(squares[:, :2] + squares[:, 2, None] > 1.0 + 1e-12)):
        raise ValueError("square extent is out of range")
    for first, second in itertools.combinations(squares, 2):
        overlap_x = min(first[0] + first[2], second[0] + second[2]) - max(
            first[0], second[0]
        )
        overlap_y = min(first[1] + first[2], second[1] + second[2]) - max(
            first[1], second[1]
        )
        if overlap_x > 1e-12 and overlap_y > 1e-12:
            raise ValueError("square interiors overlap")
    side_sum = float(np.sum(squares[:, 2]))
    return IndependentMathResult(side_sum / (10.0 / 3.0), {"side_sum": side_sum})

def _verify_heilbronn(output: tuple[Any, ...]) -> IndependentMathResult:
    if len(output) != 2:
        raise ValueError("Heilbronn output arity mismatch")
    points, reported_n = output
    points = _finite_array(points, ndim=2).astype(np.float64)
    if points.shape != (12, 2) or _exact_integer(reported_n, label="Heilbronn reported_n") != 12:
        raise ValueError("Heilbronn point shape mismatch")
    if bool(np.any(np.sum(points * points, axis=1) > 1.0 + 1e-12)):
        raise ValueError("Heilbronn point lies outside disk")
    rounded = {tuple(round(float(value), 12) for value in row) for row in points}
    if len(rounded) != 12:
        raise ValueError("Heilbronn points are not distinct")
    minimum = math.inf
    for first, second, third in itertools.combinations(points, 3):
        determinant = (second[0] - first[0]) * (third[1] - first[1]) - (
            second[1] - first[1]
        ) * (third[0] - first[0])
        minimum = min(minimum, 0.5 * abs(float(determinant)))
    score = minimum / 0.06698729810778066
    return IndependentMathResult(score, {"minimum_area": minimum})

_VERIFIERS: dict[str, Callable[[tuple[Any, ...]], IndependentMathResult]] = {
    "erdos-1097-3ap-diffs-n40": _verify_3ap,
    "erdos-43-sidon-pair": _verify_sidon_pair,
    "erdos-flat-polynomials-n32": _verify_flat_polynomial,
    "kissing-number": _verify_kissing,
    "erdos-106-square-packing": _verify_square_packing,
    "erdos-507-heilbronn-disk-n12": _verify_heilbronn,
}

_OUTPUT_KEYS = {
    "erdos-1097-3ap-diffs-n40": ("values", "reported_n", "reported_range"),
    "erdos-43-sidon-pair": ("left", "right", "reported_limit"),
    "erdos-flat-polynomials-n32": ("coefficients", "reported_n"),
    "kissing-number": ("points",),
    "erdos-106-square-packing": ("squares", "reported_n"),
    "erdos-507-heilbronn-disk-n12": ("points", "reported_n"),
}

# Confirmation tasks live in a separate module to keep the original six-task
# canary verifier auditable.  Flat-polynomials is shared by both universes and
# therefore remains defined exactly once above.
from epoch.adapters.math.confirmation_verifier import (  # noqa: E402
    confirmation_output_keys,
    confirmation_verifiers,
)

_VERIFIERS.update(confirmation_verifiers())
_OUTPUT_KEYS.update(confirmation_output_keys())

def decode_external_math_output(task_id: str, value: Any) -> tuple[Any, ...]:
    try:
        keys = _OUTPUT_KEYS[task_id]
    except KeyError as error:
        raise ValueError(f"unknown external math task: {task_id}") from error
    if type(value) is not dict or set(value) != set(keys):
        raise ValueError("external math output has the wrong object contract")
    return tuple(value[key] for key in keys)

def verify_external_math_output(
    task_id: str, output: tuple[Any, ...]
) -> IndependentMathResult:
    try:
        verifier = _VERIFIERS[task_id]
    except KeyError as error:
        raise ValueError(f"unknown external math task: {task_id}") from error
    if not isinstance(output, tuple):
        raise ValueError("candidate output must be a tuple")
    return verifier(output)

def external_math_task_ids() -> tuple[str, ...]:
    return tuple(sorted(_VERIFIERS))
