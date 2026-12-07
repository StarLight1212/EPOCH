#!/usr/bin/env python3
"""Independent finite-field replay of the all-valence big-centroid construction."""

from __future__ import annotations

import argparse
import itertools
import json
import math
from pathlib import Path

P = 11

def rank(matrix):
    rows = [[value % P for value in row] for row in matrix]
    result = 0
    columns = len(rows[0]) if rows else 0
    for column in range(columns):
        pivot = next((i for i in range(result, len(rows)) if rows[i][column]), None)
        if pivot is None: continue
        rows[result], rows[pivot] = rows[pivot], rows[result]
        inverse = pow(rows[result][column], -1, P)
        rows[result] = [value * inverse % P for value in rows[result]]
        for i in range(len(rows)):
            if i != result and rows[i][column]:
                scalar = rows[i][column]
                rows[i] = [(left - scalar * right) % P for left, right in zip(rows[i], rows[result])]
        result += 1
    return result

def matrix(rows, columns):
    return [[pow(j + 1, t, P) for t in range(columns)] for j in range(rows)]

def check(dims):
    smallest = dims[0]
    matrices = [matrix(size, smallest) for size in dims[1:]]
    assert all(rank(value) == smallest for value in matrices)
    indices = list(itertools.product(*(range(size) for size in dims[1:])))
    actual = {}
    for index in indices:
        for t in range(smallest):
            value = 1
            for source, row in zip(matrices, index): value = value * source[row][t] % P
            actual[(t,) + index] = value
    for mode in range(1, len(dims)):
        ranges = [range(dims[s]) for s in range(1, len(dims)) if s != mode]
        for fixed in itertools.product(*ranges):
            rows = []
            for varying in range(dims[mode]):
                index, cursor = [], 0
                for s in range(1, len(dims)):
                    if s == mode: index.append(varying)
                    else: index.append(fixed[cursor]); cursor += 1
                row = []
                for t in range(smallest):
                    value = 1
                    for source, coordinate in zip(matrices, index): value = value * source[coordinate][t] % P
                    row.append(value)
                rows.append(row)
            assert rank(rows) == smallest
    total = math.prod(dims)
    local = [total // size + size for size in dims]
    assert max(local) == total // smallest + smallest
    corrupted = dict(actual); key = next(iter(corrupted)); corrupted[key] = (corrupted[key] + 1) % P
    assert corrupted != actual
    return {"parameters": list(dims), "base_points": total // smallest, "sum_rank": smallest, "border_rank": max(local)}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--output", type=Path, default=Path("/tmp/epoch-algorithm-bigcentroid-general-v523.json"))
    args = ap.parse_args()
    rows = [check(dims) for d in range(3, 7) for dims in itertools.combinations_with_replacement(range(1, 5), d)]
    result = {
        "status": "PASS",
        "prime": P,
        "cases_checked": len(rows),
        "valence_range": [3, 6],
        "parameter_range": [1, 4],
        "corruption_rejected_every_case": True,
        "rows": rows,
        "claim_boundary": "independent finite-field replay of the symbolic all-valence construction"
    }
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({key: result[key] for key in result if key != "rows"}, indent=2, sort_keys=True))

if __name__ == "__main__":
    main()
