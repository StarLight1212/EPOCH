#!/usr/bin/env python3
"""Independent full-coordinate replay of a V675 border certificate."""

from __future__ import annotations

import argparse
import copy
import itertools
import json
import math
from pathlib import Path

def flat_index(indices, dims):
    value = 0
    for index, size in zip(indices, dims):
        value = value * size + index
    return value

def tensor(vectors, dims, prime):
    supports = [[(i, x % prime) for i, x in enumerate(v) if x % prime] for v in vectors]
    result = {}
    for entries in itertools.product(*supports):
        index = flat_index([entry[0] for entry in entries], dims)
        result[index] = math.prod(entry[1] for entry in entries) % prime
    return result

def add(left, right, prime, sign=1):
    result = dict(left)
    for index, value in right.items():
        result[index] = (result.get(index, 0) + sign * value) % prime
        if result[index] == 0:
            del result[index]
    return result

def matrix_product(left, right, prime):
    return [
        [sum(left[i][k] * right[k][j] for k in range(len(right))) % prime for j in range(len(right[0]))]
        for i in range(len(left))
    ]

def expected_target(parameters, full_dims, dual_dims, prime):
    d = len(parameters)
    target = {}
    for special in range(d):
        remaining = [mode for mode in range(d) if mode != special]
        for values in itertools.product(*(range(parameters[mode]) for mode in remaining)):
            assignment = dict(zip(remaining, values))
            vectors = []
            for mode in range(d):
                vector = [0] * full_dims[mode]
                if mode == special:
                    vector[flat_index(
                        [assignment[other] for other in range(d) if other != mode],
                        [parameters[other] for other in range(d) if other != mode],
                    )] = 1
                else:
                    vector[dual_dims[mode] + assignment[mode]] = 1
                vectors.append(vector)
            target = add(target, tensor(vectors, full_dims, prime), prime)
    return target

def replay(data):
    assert data["format"] == "epoch-bigcentroid-closed-form-v1"
    prime = int(data["field_prime"])
    parameters = list(map(int, data["parameters"]))
    dims = list(map(int, data["full_dimensions"]))
    dual_dims = list(map(int, data["dual_dimensions"]))
    matrices = data["coefficient_matrices"]
    inverses = data["left_inverses"]
    smallest = parameters[0]
    identity = [[int(i == j) for j in range(smallest)] for i in range(smallest)]
    assert all(matrix_product(left, matrix, prime) == identity for left, matrix in zip(inverses, matrices))
    d = len(parameters)
    coefficients = [dict() for _ in range(d + 1)]
    for path in data["base_point_paths"]:
        for choices in itertools.product((0, 1), repeat=d):
            vectors = [
                path["delta_factors"][mode] if choices[mode] else path["base_factors"][mode]
                for mode in range(d)
            ]
            degree = sum(choices)
            coefficients[degree] = add(coefficients[degree], tensor(vectors, dims, prime), prime)
    for correction in data["correction_terms"]:
        coefficients[0] = add(coefficients[0], tensor(correction, dims, prime), prime, -1)
    target = expected_target(parameters, dims, dual_dims, prime)
    stored_target = {int(index): int(value) for index, value in data["target_sparse"].items()}
    assert target == stored_target
    assert not coefficients[0]
    assert coefficients[1] == target
    weights = [len(coefficient) for coefficient in coefficients]
    assert weights == data["polynomial_coefficient_weights"]
    local_dims = [math.prod(parameters) // size + size for size in parameters]
    assert data["local_dimensions"] == local_dims
    assert len(data["base_point_paths"]) + len(data["correction_terms"]) == max(local_dims) == data["border_terms"]
    return {
        "status": "PASS_INDEPENDENT_CLOSED_FORM_REPLAY",
        "parameters": parameters,
        "field_prime": prime,
        "border_terms": data["border_terms"],
        "coefficient_weights": weights,
        "left_inverse_count": len(inverses),
        "constant_zero": True,
        "linear_target_match": True,
    }

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    data = json.loads(args.certificate.read_text())
    receipt = replay(data)
    corrupted = copy.deepcopy(data)
    corrupted["left_inverses"][0][0][0] = (corrupted["left_inverses"][0][0][0] + 1) % data["field_prime"]
    try:
        replay(corrupted)
    except AssertionError:
        receipt["left_inverse_corruption_rejected"] = True
    else:
        raise AssertionError("left-inverse corruption accepted")
    corrupted = copy.deepcopy(data)
    corrupted["base_point_paths"][0]["delta_factors"][0][0] ^= 1
    try:
        replay(corrupted)
    except AssertionError:
        receipt["path_corruption_rejected"] = True
    else:
        raise AssertionError("path corruption accepted")
    args.output.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps(receipt, sort_keys=True))

if __name__ == "__main__":
    main()
