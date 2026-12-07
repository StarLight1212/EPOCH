#!/usr/bin/env python3
"""Independent replay of a characteristic-two big-centroid certificate."""

from __future__ import annotations

import argparse
import copy
import itertools
import json
import math
from pathlib import Path

def multiply(a, b, degree, polynomial):
    result = 0
    limit = 1 << degree
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & limit:
            a ^= polynomial
    return result & (limit - 1)

def power(value, exponent, degree, polynomial):
    result = 1
    while exponent:
        if exponent & 1:
            result = multiply(result, value, degree, polynomial)
        value = multiply(value, value, degree, polynomial)
        exponent >>= 1
    return result

def rank(rows, degree, polynomial):
    size = 1 << degree
    data = [list(row) for row in rows]
    pivots = 0
    for column in range(len(data[0])):
        pivot = next((row for row in range(pivots, len(data)) if data[row][column]), None)
        if pivot is None:
            continue
        data[pivots], data[pivot] = data[pivot], data[pivots]
        inverse = power(data[pivots][column], size - 2, degree, polynomial)
        data[pivots] = [multiply(value, inverse, degree, polynomial) for value in data[pivots]]
        for row in range(len(data)):
            if row != pivots and data[row][column]:
                scalar = data[row][column]
                data[row] = [left ^ multiply(scalar, right, degree, polynomial) for left, right in zip(data[row], data[pivots])]
        pivots += 1
    return pivots

def replay(data):
    assert data["format"] == "epoch-bigcentroid-gf2k-constructor-v1"
    field = data["field"]
    degree = int(field["degree"])
    size = 1 << degree
    polynomial = int(field["modulus_binary"])
    for value in range(1, size):
        assert power(value, size - 1, degree, polynomial) == 1
    dims = list(map(int, data["ordered_dimensions"]))
    smallest = dims[0]
    matrices = data["full_rank_matrices"]
    assert all(rank(matrix, degree, polynomial) == smallest for matrix in matrices)
    assert all(value for matrix in matrices for row in matrix for value in row)
    points = []
    for indices in itertools.product(*(range(value) for value in dims[1:])):
        first = []
        for column in range(smallest):
            value = 1
            for matrix, row in zip(matrices, indices):
                value = multiply(value, matrix[row][column], degree, polynomial)
            first.append(value)
        points.append({"indices": list(indices), "first_factor": first})
    assert data["base_points"] == points
    assert data["base_point_count"] == len(points)
    terms = []
    for column in range(smallest):
        first = [0] * smallest
        first[column] = 1
        terms.append([first] + [[row[column] for row in matrix] for matrix in matrices])
    assert data["low_rank_sum_terms"] == terms
    actual = {(coordinate, *point["indices"]): value for point in points for coordinate, value in enumerate(point["first_factor"])}
    expected = {}
    for factors in terms:
        for indices in itertools.product(*(range(len(factor)) for factor in factors)):
            value = 1
            for factor, index in zip(factors, indices):
                value = multiply(value, factor[index], degree, polynomial)
            if value:
                expected[tuple(indices)] = expected.get(tuple(indices), 0) ^ value
    assert actual == expected
    product = math.prod(dims)
    local = [product // value + value for value in dims]
    assert data["local_dimensions"] == local
    assert data["minimal_border_rank"] == max(local) == product // smallest + smallest
    return {"status": "PASS_INDEPENDENT_GF2K_CONSTRUCTOR_REPLAY", "field_size": size, "parameters": dims, "base_points": len(points), "minimal_border_rank": data["minimal_border_rank"]}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    data = json.loads(args.certificate.read_text())
    result = replay(data)
    corrupted = copy.deepcopy(data)
    corrupted["full_rank_matrices"][0][0][0] = 0
    try:
        replay(corrupted)
    except AssertionError:
        result["corruption_rejected"] = True
    else:
        raise AssertionError("corruption accepted")
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps(result, sort_keys=True))

if __name__ == "__main__":
    main()
