"""Independent replay verifiers for the sealed EPOCH-Math task pool.

This code does not import the SkyDiscover evaluators.  It re-derives each
constraint and objective from the frozen task statement so source-evaluator
mistakes cannot silently become paper outcomes.
"""

from __future__ import annotations

from dataclasses import dataclass
import itertools
import math
from typing import Any, Callable, Sequence

import numpy as np

@dataclass(frozen=True)
class ConfirmationMathResult:
    score: float
    metrics: dict[str, float | int]

    def __post_init__(self) -> None:
        if not math.isfinite(self.score) or self.score < 0.0:
            raise ValueError("independent score must be finite and non-negative")

def _finite(value: Any, *, shape: tuple[int, ...] | None = None) -> np.ndarray:
    array = np.asarray(value)
    if shape is not None and array.shape != shape:
        raise ValueError(f"array shape mismatch: expected {shape}, got {array.shape}")
    try:
        valid = np.isfinite(array)
    except TypeError as error:
        raise ValueError("array must be numeric") from error
    if not bool(np.all(valid)):
        raise ValueError("array must contain only finite values")
    return array.astype(np.float64)

def _integral(value: Any, *, shape: tuple[int, ...] | None = None) -> np.ndarray:
    array = _finite(value, shape=shape)
    rounded = np.rint(array)
    if not bool(np.all(array == rounded)):
        raise ValueError("array must be integer-valued")
    return rounded.astype(np.int64)

def _integer(value: Any) -> int:
    if isinstance(value, (bool, np.bool_)):
        raise ValueError("metadata must be an integer")
    numeric = float(value)
    if not math.isfinite(numeric) or numeric != round(numeric):
        raise ValueError("metadata must be finite and integral")
    return int(numeric)

def _distinct_rows(points: np.ndarray, tolerance: float = 1e-9) -> None:
    for left, right in itertools.combinations(points, 2):
        if float(np.linalg.norm(left - right)) < tolerance:
            raise ValueError("candidate contains duplicate points")

def _verify_lcm_density(output: tuple[Any, ...]) -> ConfirmationMathResult:
    if len(output) != 2:
        raise ValueError("LCM-density output arity mismatch")
    values = _integral(output[0]).reshape(-1)
    if _integer(output[1]) != 10_000 or len(values) < 2:
        raise ValueError("LCM-density metadata mismatch")
    if bool(np.any(values < 1)) or not bool(np.all(values[1:] > values[:-1])):
        raise ValueError("LCM-density sequence must be positive and strictly increasing")
    valid = sum(
        math.lcm(int(left), int(right)) <= 10_000
        for left, right in zip(values[:-1], values[1:])
    )
    if valid == 0:
        raise ValueError("LCM-density sequence has no valid consecutive pair")
    return ConfirmationMathResult(valid / 186.0, {"valid_pair_count": valid})

def _verify_newman_density(output: tuple[Any, ...]) -> ConfirmationMathResult:
    if len(output) != 2:
        raise ValueError("Newman-density output arity mismatch")
    values = _finite(output[0], shape=(200,))
    if _integer(output[1]) != 200:
        raise ValueError("Newman-density metadata mismatch")
    if bool(np.any(values < 0.0)) or bool(np.any(values > 1.0)):
        raise ValueError("Newman-density sequence must lie in [0, 1]")
    best = math.inf
    for gap in range(1, 101):
        best = min(best, gap * float(np.min(np.abs(values[gap:] - values[:-gap]))))
    return ConfirmationMathResult(best / 0.394420, {"g_value": best})

def _relative_classes(values: np.ndarray, tolerance: float = 1e-9) -> np.ndarray:
    order = np.argsort(values)
    labels = np.empty(len(values), dtype=np.int64)
    current = 0
    labels[order[0]] = current
    for index in range(1, len(order)):
        previous = float(values[order[index - 1]])
        value = float(values[order[index]])
        denominator = max(abs(previous), abs(value), 1.0)
        if (value - previous) / denominator > tolerance:
            current += 1
        labels[order[index]] = current
    return labels

def _cocircular_determinant(points: np.ndarray) -> float:
    matrix = np.column_stack(
        (np.sum(points * points, axis=1), points[:, 0], points[:, 1], np.ones(4))
    )
    return float(np.linalg.det(matrix))

def _verify_distinct_distances(output: tuple[Any, ...]) -> ConfirmationMathResult:
    if len(output) != 2:
        raise ValueError("distinct-distance output arity mismatch")
    points = _finite(output[0], shape=(12, 2))
    if _integer(output[1]) != 12:
        raise ValueError("distinct-distance metadata mismatch")
    _distinct_rows(points)
    scale = max(float(np.max(points) - np.min(points)), 1.0) ** 4
    for indices in itertools.combinations(range(12), 4):
        if abs(_cocircular_determinant(points[list(indices)])) < 1e-7 * scale:
            raise ValueError("four points are cocircular or collinear")
    maximum = 0
    for index in range(12):
        squared = np.sum((points - points[index]) ** 2, axis=1)
        squared = np.delete(squared, index)
        maximum = max(maximum, int(np.max(_relative_classes(squared)) + 1))
    return ConfirmationMathResult(6.0 / maximum, {"max_vertex_distinct": maximum})

def _verify_four_subset(output: tuple[Any, ...]) -> ConfirmationMathResult:
    if len(output) != 2:
        raise ValueError("four-subset output arity mismatch")
    points = _finite(output[0], shape=(16, 2))
    if _integer(output[1]) != 16:
        raise ValueError("four-subset metadata mismatch")
    _distinct_rows(points)
    pairs = list(itertools.combinations(range(16), 2))
    squared = np.asarray([float(np.sum((points[a] - points[b]) ** 2)) for a, b in pairs])
    labels = _relative_classes(squared)
    pair_labels = {pair: int(labels[index]) for index, pair in enumerate(pairs)}
    for subset in itertools.combinations(range(16), 4):
        count = len({pair_labels[pair] for pair in itertools.combinations(subset, 2)})
        if count < 3:
            raise ValueError("a four-subset has fewer than three distinct distances")
    total = int(np.max(labels) + 1)
    return ConfirmationMathResult(10.0 / total, {"total_distinct": total})

def _verify_difference_basis(output: tuple[Any, ...]) -> ConfirmationMathResult:
    if len(output) != 3:
        raise ValueError("difference-basis output arity mismatch")
    values = [int(value) for value in _integral(output[0]).reshape(-1)]
    if _integer(output[1]) != len(values) or _integer(output[2]) != 121:
        raise ValueError("difference-basis metadata mismatch")
    if len(set(values)) != len(values) or any(value < 0 or value >= 121 for value in values):
        raise ValueError("difference-basis set is invalid")
    sums = [values[left] + values[right] for left in range(len(values)) for right in range(left, len(values))]
    if len(sums) != len(set(sums)):
        raise ValueError("difference-basis pair sums are not unique")
    return ConfirmationMathResult(len(values) / 12.0, {"set_size": len(values)})

def _convex_hull(points: np.ndarray) -> np.ndarray:
    ordered = sorted((float(x), float(y)) for x, y in points)
    if len(set(ordered)) != len(ordered):
        raise ValueError("polygon contains duplicate points")

    def cross(origin, left, right):
        return (left[0] - origin[0]) * (right[1] - origin[1]) - (left[1] - origin[1]) * (right[0] - origin[0])

    lower: list[tuple[float, float]] = []
    for point in ordered:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], point) <= 1e-10:
            lower.pop()
        lower.append(point)
    upper: list[tuple[float, float]] = []
    for point in reversed(ordered):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], point) <= 1e-10:
            upper.pop()
        upper.append(point)
    return np.asarray(lower[:-1] + upper[:-1], dtype=np.float64)

def _four_spread(values: np.ndarray) -> float:
    ordered = np.sort(values)
    best = math.inf
    for index in range(len(ordered) - 3):
        window = ordered[index : index + 4]
        median = float(np.median(window))
        if median > 0.0:
            best = min(best, float(window[-1] - window[0]) / median)
    return best

def _verify_equidistant_convex(output: tuple[Any, ...]) -> ConfirmationMathResult:
    if len(output) != 3:
        raise ValueError("equidistant-convex output arity mismatch")
    points = _finite(output[0], shape=(9, 2))
    reported = float(output[1])
    if not math.isfinite(reported) or _integer(output[2]) != 9:
        raise ValueError("equidistant-convex metadata mismatch")
    _distinct_rows(points)
    hull = _convex_hull(points)
    if len(hull) != 9:
        raise ValueError("points are not in strictly convex position")
    distance_matrix = np.linalg.norm(points[:, None, :] - points[None, :, :], axis=2)
    spread = max(_four_spread(np.delete(distance_matrix[index], index)) for index in range(9))
    if not math.isclose(reported, spread, rel_tol=1e-9, abs_tol=1e-10):
        raise ValueError("reported polygon metric does not match replay")
    sides = np.linalg.norm(hull - np.roll(hull, -1, axis=0), axis=1)
    diameter = float(np.max(distance_matrix))
    ratio = float(np.min(sides)) / diameter
    if ratio < 0.05:
        raise ValueError("min-side/diameter anti-cluster constraint failed")
    score = ratio * ratio / max(spread, 1e-12)
    return ConfirmationMathResult(score, {"polygon_spread": spread, "side_ratio": ratio})

def _determinant_bareiss(rows: Sequence[Sequence[int]]) -> int:
    matrix = [list(row) for row in rows]
    size = len(matrix)
    sign = 1
    previous = 1
    for column in range(size - 1):
        pivot = next((row for row in range(column, size) if matrix[row][column]), None)
        if pivot is None:
            return 0
        if pivot != column:
            matrix[column], matrix[pivot] = matrix[pivot], matrix[column]
            sign = -sign
        for row in range(column + 1, size):
            for target in range(column + 1, size):
                numerator = matrix[row][target] * matrix[column][column] - matrix[row][column] * matrix[column][target]
                matrix[row][target] = numerator // previous
            matrix[row][column] = 0
        previous = matrix[column][column]
    return sign * matrix[-1][-1]

def _verify_no_five_sphere(output: tuple[Any, ...]) -> ConfirmationMathResult:
    if len(output) != 3:
        raise ValueError("no-five-sphere output arity mismatch")
    points = _integral(output[0])
    if points.ndim != 2 or points.shape[1] != 3:
        raise ValueError("no-five-sphere point shape mismatch")
    count = _integer(output[1])
    if count != len(points) or _integer(output[2]) != 8 or count < 5:
        raise ValueError("no-five-sphere metadata mismatch")
    if bool(np.any(points < 0)) or bool(np.any(points >= 8)):
        raise ValueError("no-five-sphere point lies outside the grid")
    rows = [tuple(int(value) for value in row) for row in points]
    if len(set(rows)) != len(rows):
        raise ValueError("no-five-sphere set contains duplicates")
    lifted = [(x * x + y * y + z * z, x, y, z, 1) for x, y, z in rows]
    for indices in itertools.combinations(range(count), 5):
        if _determinant_bareiss([lifted[index] for index in indices]) == 0:
            raise ValueError("five points lie on a common sphere or plane")
    return ConfirmationMathResult(count / 23.0, {"point_count": count})

def _polygon_area(points: np.ndarray) -> float:
    return 0.5 * abs(float(np.dot(points[:, 0], np.roll(points[:, 1], -1)) - np.dot(points[:, 1], np.roll(points[:, 0], -1))))

def _verify_heilbronn_convex(output: tuple[Any, ...]) -> ConfirmationMathResult:
    if len(output) != 1:
        raise ValueError("Heilbronn-convex output arity mismatch")
    points = _finite(output[0], shape=(13, 2))
    _distinct_rows(points)
    hull = _convex_hull(points)
    area = _polygon_area(hull)
    if area <= 0.0:
        raise ValueError("Heilbronn-convex hull is degenerate")
    minimum = math.inf
    for first, second, third in itertools.combinations(points, 3):
        left = second - first
        right = third - first
        minimum = min(
            minimum,
            0.5 * abs(float(left[0] * right[1] - left[1] * right[0])),
        )
    score = (minimum / area) / 0.030936889034895654
    return ConfirmationMathResult(score, {"minimum_area": minimum, "hull_area": area})

def _hexagon(center_x: float, center_y: float, side: float, degrees: float) -> np.ndarray:
    angles = math.radians(degrees) + np.arange(6) * (math.pi / 3.0)
    return np.column_stack((center_x + side * np.cos(angles), center_y + side * np.sin(angles)))

def _axes(polygon: np.ndarray) -> list[np.ndarray]:
    edges = np.roll(polygon, -1, axis=0) - polygon
    return [np.asarray((-edge[1], edge[0])) / float(np.linalg.norm(edge)) for edge in edges]

def _intersects(first: np.ndarray, second: np.ndarray, tolerance: float = 1e-6) -> bool:
    for axis in _axes(first) + _axes(second):
        left = first @ axis
        right = second @ axis
        if float(np.max(left)) < float(np.min(right)) - tolerance or float(np.max(right)) < float(np.min(left)) - tolerance:
            return False
    return True

def _inside_convex(point: np.ndarray, polygon: np.ndarray, tolerance: float = 1e-6) -> bool:
    for start, end in zip(polygon, np.roll(polygon, -1, axis=0)):
        edge = end - start
        relative = point - start
        if float(edge[0] * relative[1] - edge[1] * relative[0]) < -tolerance:
            return False
    return True

def _verify_hexagon_packing(output: tuple[Any, ...]) -> ConfirmationMathResult:
    if len(output) != 3:
        raise ValueError("hexagon-packing output arity mismatch")
    inner = _finite(output[0], shape=(11, 3))
    outer = _finite(output[1], shape=(3,))
    side = float(output[2])
    if not math.isfinite(side) or side <= 0.0:
        raise ValueError("outer hexagon side must be finite and positive")
    polygons = [_hexagon(float(x), float(y), 1.0, float(angle)) for x, y, angle in inner]
    for first, second in itertools.combinations(polygons, 2):
        if _intersects(first, second):
            raise ValueError("inner hexagons intersect")
    container = _hexagon(float(outer[0]), float(outer[1]), side, float(outer[2]))
    if any(not _inside_convex(vertex, container) for polygon in polygons for vertex in polygon):
        raise ValueError("an inner hexagon is outside the container")
    return ConfirmationMathResult(3.930092 / side, {"outer_side": side})

def _verify_minimax_distance(output: tuple[Any, ...]) -> ConfirmationMathResult:
    if len(output) != 1:
        raise ValueError("minimax-distance output arity mismatch")
    points = _finite(output[0], shape=(14, 3))
    distances = [float(np.linalg.norm(left - right)) for left, right in itertools.combinations(points, 2)]
    minimum, maximum = min(distances), max(distances)
    if minimum <= 0.0 or maximum <= 0.0:
        raise ValueError("minimax-distance points must be distinct")
    ratio_squared = (minimum / maximum) ** 2
    return ConfirmationMathResult(ratio_squared / (1.0 / 4.165849767), {"ratio_squared": ratio_squared})

def _verify_minimum_overlap(output: tuple[Any, ...]) -> ConfirmationMathResult:
    if len(output) != 3:
        raise ValueError("minimum-overlap output arity mismatch")
    values = _finite(output[0], shape=(200,))
    reported = float(output[1])
    if not math.isfinite(reported) or _integer(output[2]) != 200:
        raise ValueError("minimum-overlap metadata mismatch")
    if bool(np.any(values < 0.0)) or bool(np.any(values > 1.0)):
        raise ValueError("minimum-overlap step function must lie in [0, 1]")
    if not math.isclose(float(np.sum(values)), 100.0, rel_tol=0.0, abs_tol=1e-6):
        raise ValueError("minimum-overlap step function has the wrong integral")
    correlation = np.correlate(values, 1.0 - values, mode="full") * (2.0 / 200.0)
    computed = float(np.max(correlation))
    if not math.isclose(reported, computed, rel_tol=1e-9, abs_tol=1e-8):
        raise ValueError("reported C5 bound does not match replay")
    return ConfirmationMathResult(0.38092303510845016 / computed, {"c5_bound": computed})

def confirmation_verifiers() -> dict[str, Callable[[tuple[Any, ...]], ConfirmationMathResult]]:
    return {
        "erdos-440-lcm-density": _verify_lcm_density,
        "erdos-480-newman-density": _verify_newman_density,
        "erdos-654-no-four-concyclic-distances": _verify_distinct_distances,
        "erdos-659-4subset-3dist-construction": _verify_four_subset,
        "erdos-difference-bases-n121": _verify_difference_basis,
        "erdos-equidistant-convex": _verify_equidistant_convex,
        "erdos-no-5-on-sphere-n8": _verify_no_five_sphere,
        "heilbronn-convex-13": _verify_heilbronn_convex,
        "hexagon-packing-11": _verify_hexagon_packing,
        "minimizing-max-min-dist-3": _verify_minimax_distance,
        "ttt-erdos-min-overlap": _verify_minimum_overlap,
    }

def confirmation_output_keys() -> dict[str, tuple[str, ...]]:
    return {
        "erdos-440-lcm-density": ("sequence", "x_target"),
        "erdos-480-newman-density": ("sequence", "n_terms"),
        "erdos-654-no-four-concyclic-distances": ("points", "n_points"),
        "erdos-659-4subset-3dist-construction": ("points", "n_points"),
        "erdos-difference-bases-n121": ("values", "reported_size", "n_limit"),
        "erdos-equidistant-convex": ("points", "reported_metric", "n_points"),
        "erdos-no-5-on-sphere-n8": ("points", "reported_size", "n_grid"),
        "heilbronn-convex-13": ("points",),
        "hexagon-packing-11": ("inner_hex_data", "outer_hex_data", "outer_hex_side_length"),
        "minimizing-max-min-dist-3": ("points",),
        "ttt-erdos-min-overlap": ("h_values", "c5_bound", "n_points"),
    }
