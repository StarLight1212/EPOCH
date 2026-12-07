#!/usr/bin/env python3
"""Exact stratified-Hasse admission test for the official ss444 rank-30 Q CPD."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from .case_2adic_portfolio_v398 import (
    exact_target,
    parse,
    target_bits,
    ten,
)
from .ss444_independent_v455 import required_power_two

def bits(row):
    return sum((int(x) & 1) << i for i, x in enumerate(row))

def tangent_columns(points, dims):
    na, nb, nc = dims
    cols = []
    labels = []
    for q, (a, b, c) in enumerate(points):
        for i in range(na):
            labels.append((q, 0, i))
            cols.append(ten(1 << i, b, c, dims))
        for j in range(nb):
            labels.append((q, 1, j))
            cols.append(ten(a, 1 << j, c, dims))
        for k in range(nc):
            labels.append((q, 2, k))
            cols.append(ten(a, b, 1 << k, dims))
    return labels, cols

def dual_witness(columns, target, ncoords):
    """Return y with <y,col>=0 and <y,target>=1, or None."""
    basis = {}
    for lhs, rhs in [(c, 0) for c in columns] + [(target, 1)]:
        while lhs:
            p = lhs.bit_length() - 1
            if p in basis:
                lhs ^= basis[p][0]
                rhs ^= basis[p][1]
            else:
                basis[p] = (lhs, rhs)
                break
        if not lhs and rhs:
            return None
    sol = 0
    for p in sorted(basis):
        lhs, rhs = basis[p]
        v = rhs ^ ((lhs & ~(1 << p) & sol).bit_count() & 1)
        if v:
            sol |= 1 << p
    assert sol.bit_length() <= ncoords
    assert all(((sol & c).bit_count() & 1) == 0 for c in columns)
    assert ((sol & target).bit_count() & 1) == 1
    return sol

def solve(points, dims, target):
    labels, columns = tangent_columns(points, dims)
    basis = {}
    for idx, col in enumerate(columns):
        x = col
        trace = 1 << idx
        while x:
            p = x.bit_length() - 1
            if p in basis:
                x ^= basis[p][0]
                trace ^= basis[p][1]
            else:
                basis[p] = (x, trace)
                break
    x = target
    trace = 0
    while x:
        p = x.bit_length() - 1
        if p not in basis:
            break
        x ^= basis[p][0]
        trace ^= basis[p][1]
    if x:
        witness = dual_witness(columns, target, dims[0] * dims[1] * dims[2])
        assert witness is not None
        return {
            "rank": len(basis),
            "residual": x,
            "witness": witness,
            "derivatives": None,
        }
    deriv = [[0, 0, 0] for _ in points]
    for idx, (q, mode, pos) in enumerate(labels):
        if (trace >> idx) & 1:
            deriv[q][mode] |= 1 << pos
    return {
        "rank": len(basis),
        "residual": 0,
        "witness": None,
        "derivatives": tuple(map(tuple, deriv)),
    }

def tensor_sum(points, dims):
    out = 0
    for point in points:
        out ^= ten(*point, dims)
    return out

def quadratic(points, derivatives, dims):
    out = 0
    for (a, b, c), (da, db, dc) in zip(points, derivatives):
        out ^= ten(da, db, c, dims)
        out ^= ten(da, b, dc, dims)
        out ^= ten(a, db, dc, dims)
    return out

def expand(paths, dims):
    coeff = [0, 0, 0]
    for a, b, c in paths:
        for i in range(3):
            for j in range(3 - i):
                for k in range(3 - i - j):
                    coeff[i + j + k] ^= ten(a[i], b[j], c[k], dims)
    return tuple(coeff)

def fail_receipt(path, dims, rank, groups, phase, solve_result, output, extra=None):
    out = {
        "status": "FAIL",
        "file": path.name,
        "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "dims": dims,
        "rank": rank,
        "strata": {str(k): len(v) for k, v in groups.items()},
        "failed_phase": phase,
        "linear_rank": solve_result["rank"],
        "residual_weight": solve_result["residual"].bit_count(),
        "cokernel_witness_weight": solve_result["witness"].bit_count(),
        "cokernel_pairing": 1,
    }
    if extra:
        out.update(extra)
    output.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
    print(json.dumps(out, indent=2, sort_keys=True))
    raise SystemExit(2)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("repo", type=Path)
    ap.add_argument(
        "--output",
        type=Path,
        default=Path("/tmp/epoch-algorithm-ss444-stratified-hasse-v454.json"),
    )
    args = ap.parse_args()
    path = (
        args.repo
        / "data/schemes_paper/ss-444-rank30-rec-0-1-0-q.txt"
    )
    matrices = parse(path)
    dims = tuple(len(x[0]) for x in matrices)
    rank = len(matrices[0])
    target = target_bits(exact_target(matrices), dims)

    points = []
    heights = []
    groups = {0: [], 1: [], 2: []}
    for q in range(rank):
        exponents = [required_power_two(factor[q]) for factor in matrices]
        assert exponents[1:] == [0, 0]
        e = exponents[0]
        assert e in (0, 1, 2)
        point = (
            bits([int(x * (1 << e)) for x in matrices[0][q]]),
            bits([int(x) for x in matrices[1][q]]),
            bits([int(x) for x in matrices[2][q]]),
        )
        h = 2 - e
        points.append(point)
        heights.append(h)
        groups[h].append(q)

    p0 = [points[q] for q in groups[0]]
    p1 = [points[q] for q in groups[1]]
    p2 = [points[q] for q in groups[2]]
    coefficient_zero = tensor_sum(p0, dims)
    assert coefficient_zero == 0

    coefficient_one_base = tensor_sum(p1, dims)
    first = solve(p0, dims, coefficient_one_base)
    if first["derivatives"] is None:
        fail_receipt(path, dims, rank, groups, "coefficient_one", first, args.output)
    d1 = first["derivatives"]
    quad = quadratic(p0, d1, dims)

    coefficient_two_base = tensor_sum(p2, dims)
    second_target = target ^ coefficient_two_base ^ quad
    second = solve(p0 + p1, dims, second_target)
    if second["derivatives"] is None:
        fail_receipt(
            path,
            dims,
            rank,
            groups,
            "coefficient_two",
            second,
            args.output,
            {
                "coefficient_one_linear_rank": first["rank"],
                "quadratic_weight": quad.bit_count(),
                "second_target_weight": second_target.bit_count(),
            },
        )
    d2_all = second["derivatives"]
    d2_0 = d2_all[: len(p0)]
    d1_1 = d2_all[len(p0) :]

    pos0 = {q: i for i, q in enumerate(groups[0])}
    pos1 = {q: i for i, q in enumerate(groups[1])}
    paths = []
    for q, ((a, b, c), h) in enumerate(zip(points, heights)):
        if h == 0:
            u = d1[pos0[q]]
            v = d2_0[pos0[q]]
            paths.append(
                (
                    (a, u[0], v[0]),
                    (b, u[1], v[1]),
                    (c, u[2], v[2]),
                )
            )
        elif h == 1:
            u = d1_1[pos1[q]]
            paths.append(
                (
                    (0, a, u[0]),
                    (b, u[1], 0),
                    (c, u[2], 0),
                )
            )
        else:
            paths.append(((0, 0, a), (b, 0, 0), (c, 0, 0)))

    coefficients = expand(paths, dims)
    assert coefficients == (0, 0, target)

    corrupted = None
    for q in range(rank):
        for mode in range(3):
            for degree in range(3):
                width = dims[mode]
                for pos in range(width):
                    trial = [[list(x) for x in term] for term in paths]
                    trial[q][mode][degree] ^= 1 << pos
                    trial_paths = tuple(
                        tuple(tuple(poly) for poly in term) for term in trial
                    )
                    if expand(trial_paths, dims) != coefficients:
                        corrupted = (q, mode, degree, pos)
                        break
                if corrupted:
                    break
            if corrupted:
                break
        if corrupted:
            break
    assert corrupted is not None

    out = {
        "status": "PASS",
        "claim": "border_rank_F2(ss444) <= 30",
        "file": path.name,
        "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "dims": dims,
        "rank": rank,
        "target_weight": target.bit_count(),
        "strata": {str(k): len(v) for k, v in groups.items()},
        "coefficient_one_linear_rank": first["rank"],
        "coefficient_two_linear_rank": second["rank"],
        "quadratic_weight": quad.bit_count(),
        "coefficient_weights": [x.bit_count() for x in coefficients],
        "difference_weights": [
            coefficients[0].bit_count(),
            coefficients[1].bit_count(),
            (coefficients[2] ^ target).bit_count(),
        ],
        "first_derivatives_constant_stratum": d1,
        "second_derivatives_constant_stratum": d2_0,
        "first_derivatives_linear_stratum": d1_1,
        "paths": paths,
        "corruption_rejected": True,
        "corruption_location": corrupted,
    }
    args.output.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
    print(
        json.dumps(
            {
                k: out[k]
                for k in (
                    "status",
                    "claim",
                    "dims",
                    "rank",
                    "strata",
                    "coefficient_one_linear_rank",
                    "coefficient_two_linear_rank",
                    "quadratic_weight",
                    "coefficient_weights",
                    "difference_weights",
                    "corruption_rejected",
                )
            },
            indent=2,
            sort_keys=True,
        )
    )

if __name__ == "__main__":
    main()
