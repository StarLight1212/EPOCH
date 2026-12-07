"""Method-neutral hardening around external mathematical source evaluators."""

from __future__ import annotations

import math
from typing import Any

import numpy as np

_INTEGER_ARRAY_TASKS = {
    "erdos-1097-3ap-diffs-n40",
    "erdos-43-sidon-pair",
    "erdos-flat-polynomials-n32",
    "kissing-number",
}
_ARITIES = {
    "erdos-1097-3ap-diffs-n40": 3,
    "erdos-43-sidon-pair": 3,
    "erdos-flat-polynomials-n32": 2,
    "kissing-number": 1,
    "erdos-106-square-packing": 2,
    "erdos-507-heilbronn-disk-n12": 2,
}
_SCALAR_POSITIONS = {
    "erdos-1097-3ap-diffs-n40": (1, 2),
    "erdos-43-sidon-pair": (2,),
    "erdos-flat-polynomials-n32": (1,),
    "kissing-number": (),
    "erdos-106-square-packing": (1,),
    "erdos-507-heilbronn-disk-n12": (1,),
}

def _finite_numeric(value: Any) -> np.ndarray:
    array = np.asarray(value)
    try:
        finite = np.isfinite(array)
    except TypeError as error:
        raise ValueError("candidate arrays must be numeric") from error
    if not bool(np.all(finite)):
        raise ValueError("candidate arrays must contain only finite values")
    return array

def _integer_scalar(value: Any) -> int:
    if isinstance(value, (bool, np.bool_)):
        raise ValueError("metadata scalar must be an integer")
    try:
        numeric = float(value)
    except (TypeError, ValueError) as error:
        raise ValueError("metadata scalar must be numeric") from error
    if not math.isfinite(numeric) or numeric != round(numeric):
        raise ValueError("metadata scalar must be finite and integral")
    return int(numeric)

def harden_external_math_output(
    task_id: str, output: tuple[Any, ...]
) -> tuple[Any, ...]:
    try:
        arity = _ARITIES[task_id]
    except KeyError as error:
        raise ValueError(f"unknown external math task: {task_id}") from error
    if not isinstance(output, tuple) or len(output) != arity:
        raise ValueError("candidate output arity mismatch")
    hardened = list(output)
    scalar_positions = set(_SCALAR_POSITIONS[task_id])
    for index, value in enumerate(output):
        if index in scalar_positions:
            hardened[index] = _integer_scalar(value)
            continue
        array = _finite_numeric(value)
        if task_id in _INTEGER_ARRAY_TASKS:
            rounded = np.rint(array)
            if not bool(np.all(array == rounded)):
                raise ValueError("candidate integer array contains fractional values")
            array = rounded.astype(np.int64)
        if task_id == "kissing-number" and (array.ndim != 2 or array.shape[1] != 11):
            raise ValueError("kissing candidate must have shape (n, 11)")
        hardened[index] = array
    return tuple(hardened)

def score_with_hardened_source(
    task_id: str, output: tuple[Any, ...], source_evaluator: Any
) -> float:
    output = harden_external_math_output(task_id, output)
    if task_id == "kissing-number":
        source_evaluator.verify_sphere_packing(output[0])
        score = len(output[0]) / float(source_evaluator.BENCHMARK)
    else:
        value = source_evaluator.verify_solution(*output)
        if task_id == "erdos-1097-3ap-diffs-n40":
            score = value / 252.0
        elif task_id == "erdos-43-sidon-pair":
            score = value / 55.0
        elif task_id == "erdos-flat-polynomials-n32":
            score = math.sqrt(32.0) / value
        elif task_id == "erdos-106-square-packing":
            score = value / (10.0 / 3.0)
        elif task_id == "erdos-507-heilbronn-disk-n12":
            score = value / source_evaluator.TARGET_MIN_AREA
        else:
            raise AssertionError(task_id)
    score = float(score)
    if not math.isfinite(score) or score < 0.0:
        raise ValueError("source evaluator returned a non-finite or negative score")
    return score
