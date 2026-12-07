"""Hardened public scoring path for selected SkyDiscover math tasks."""

from __future__ import annotations

import itertools
import math
from typing import Any

import numpy as np

from epoch.adapters.math.public_evaluator import score_with_hardened_source as _score_existing

_ARITIES = {
    "erdos-440-lcm-density": 2,
    "erdos-480-newman-density": 2,
    "erdos-654-no-four-concyclic-distances": 2,
    "erdos-659-4subset-3dist-construction": 2,
    "erdos-difference-bases-n121": 3,
    "erdos-equidistant-convex": 3,
    "erdos-flat-polynomials-n32": 2,
    "erdos-no-5-on-sphere-n8": 3,
    "heilbronn-convex-13": 1,
    "hexagon-packing-11": 3,
    "minimizing-max-min-dist-3": 1,
    "ttt-erdos-min-overlap": 3,
}

def _finite(value: Any, *, shape: tuple[int, ...] | None = None) -> np.ndarray:
    array = np.asarray(value)
    if shape is not None and array.shape != shape:
        raise ValueError(f"array shape mismatch: expected {shape}, got {array.shape}")
    try:
        finite = np.isfinite(array)
    except TypeError as error:
        raise ValueError("candidate array must be numeric") from error
    if not bool(np.all(finite)):
        raise ValueError("candidate array must contain only finite values")
    return array.astype(np.float64)

def _integral(value: Any, *, shape: tuple[int, ...] | None = None) -> np.ndarray:
    array = _finite(value, shape=shape)
    rounded = np.rint(array)
    if not bool(np.all(array == rounded)):
        raise ValueError("candidate array must be integer-valued")
    return rounded.astype(np.int64)

def _integer(value: Any) -> int:
    if isinstance(value, (bool, np.bool_)):
        raise ValueError("candidate metadata must be an integer")
    numeric = float(value)
    if not math.isfinite(numeric) or numeric != round(numeric):
        raise ValueError("candidate metadata must be finite and integral")
    return int(numeric)

def _score(task_id: str, output: tuple[Any, ...], source: Any) -> float:
    if task_id == "erdos-flat-polynomials-n32":
        return _score_existing(task_id, output, source)
    if task_id == "erdos-440-lcm-density":
        sequence = _integral(output[0]).reshape(-1)
        valid, _ = source.verify_solution(sequence, _integer(output[1]))
        return float(valid) / 186.0
    if task_id == "erdos-480-newman-density":
        value = source.verify_solution(_finite(output[0], shape=(200,)), _integer(output[1]))
        return float(value) / 0.394420
    if task_id == "erdos-654-no-four-concyclic-distances":
        value = source.verify_solution(_finite(output[0], shape=(12, 2)), _integer(output[1]))
        return 6.0 / float(value)
    if task_id == "erdos-659-4subset-3dist-construction":
        distinct, _ = source.verify_solution(_finite(output[0], shape=(16, 2)), _integer(output[1]))
        return 10.0 / float(distinct)
    if task_id == "erdos-difference-bases-n121":
        values = _integral(output[0]).reshape(-1)
        count = source.verify_solution(values, _integer(output[1]), _integer(output[2]))
        return float(count) / 12.0
    if task_id == "erdos-equidistant-convex":
        points = _finite(output[0], shape=(9, 2))
        reported = float(output[1])
        if not math.isfinite(reported):
            raise ValueError("reported polygon metric must be finite")
        spread, ratio = source.verify_solution(points, reported, _integer(output[2]))
        if not math.isclose(reported, float(spread), rel_tol=1e-9, abs_tol=1e-10):
            raise ValueError("reported polygon metric does not match public replay")
        return float(ratio) ** 2 / max(float(spread), 1e-12)
    if task_id == "erdos-no-5-on-sphere-n8":
        points = _integral(output[0])
        count = source.verify_solution(points, _integer(output[1]), _integer(output[2]))
        return float(count) / 23.0
    if task_id == "heilbronn-convex-13":
        points = _finite(output[0], shape=(13, 2))
        if len({tuple(row) for row in points}) != 13:
            raise ValueError("Heilbronn points must be distinct")
        minimum = min(
            source.triangle_area(first, second, third)
            for first, second, third in itertools.combinations(points, 3)
        )
        try:
            area = float(source.ConvexHull(points).volume)
        except Exception as error:
            raise ValueError("Heilbronn convex hull is degenerate") from error
        if not math.isfinite(area) or area <= 0.0:
            raise ValueError("Heilbronn convex hull is degenerate")
        return (float(minimum) / area) / float(source.BENCHMARK)
    if task_id == "hexagon-packing-11":
        inner = _finite(output[0], shape=(11, 3))
        outer = _finite(output[1], shape=(3,))
        side = float(output[2])
        if not math.isfinite(side) or side <= 0.0:
            raise ValueError("outer hexagon side must be finite and positive")
        source.verify_construction(inner, outer[:2], side, float(outer[2]))
        return (1.0 / side) / float(source.BENCHMARK)
    if task_id == "minimizing-max-min-dist-3":
        points = _finite(output[0], shape=(14, 3))
        distances = source.sp.spatial.distance.pdist(points)
        minimum, maximum = float(np.min(distances)), float(np.max(distances))
        if minimum <= 0.0 or maximum <= 0.0:
            raise ValueError("minimax-distance points must be distinct")
        return ((minimum / maximum) ** 2) / float(source.BENCHMARK)
    if task_id == "ttt-erdos-min-overlap":
        values = _finite(output[0], shape=(200,))
        reported = float(output[1])
        if not math.isfinite(reported) or _integer(output[2]) != 200:
            raise ValueError("minimum-overlap metadata mismatch")
        if not math.isclose(float(np.sum(values)), 100.0, rel_tol=0.0, abs_tol=1e-6):
            raise ValueError("minimum-overlap step function has the wrong integral")
        computed = float(source.verify_c5_solution(values, reported, 200))
        return float(source.BENCHMARK) / computed
    raise ValueError(f"unknown confirmation math task: {task_id}")

def score_with_hardened_confirmation_source(
    task_id: str, output: tuple[Any, ...], source_evaluator: Any
) -> float:
    try:
        arity = _ARITIES[task_id]
    except KeyError as error:
        raise ValueError(f"unknown confirmation math task: {task_id}") from error
    if not isinstance(output, tuple) or len(output) != arity:
        raise ValueError("candidate output arity mismatch")
    score = float(_score(task_id, output, source_evaluator))
    if not math.isfinite(score) or score < 0.0:
        raise ValueError("public evaluator returned a non-finite or negative score")
    return score
