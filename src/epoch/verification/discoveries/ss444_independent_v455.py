#!/usr/bin/env python3
"""Independent dense/semantic replay of the v454 ss444 certificate."""

from __future__ import annotations

import argparse
import hashlib
import json
from fractions import Fraction
from pathlib import Path

import numpy as np

def symmetric_index(i, j, n):
    i, j = min(i, j), max(i, j)
    return (i * (2 * n - i - 1)) // 2 + j

def semantic_ss4():
    dims = (10, 10, 16)
    target = bytearray(10 * 10 * 16)
    for i in range(4):
        for j in range(4):
            for k in range(4):
                a = symmetric_index(i, j, 4)
                b = symmetric_index(j, k, 4)
                c = i * 4 + k
                target[(a * 10 + b) * 16 + c] ^= 1
    return dims, target

def decode_npy(path, rank, dims):
    raw = np.load(path).reshape(-1, 2)
    assert raw.shape == (rank * sum(dims), 2)
    factors = []
    offset = 0
    for width in dims:
        matrix = []
        for _ in range(rank):
            row = []
            for _ in range(width):
                num, den = map(int, raw[offset])
                offset += 1
                assert den > 0
                row.append(Fraction(num, den))
            matrix.append(row)
        factors.append(matrix)
    assert offset == len(raw)
    return factors

def rational_cpd(factors, dims):
    out = {}
    rank = len(factors[0])
    for q in range(rank):
        for i, x in enumerate(factors[0][q]):
            if not x:
                continue
            for j, y in enumerate(factors[1][q]):
                if not y:
                    continue
                for k, z in enumerate(factors[2][q]):
                    if z:
                        pos = (i * dims[1] + j) * dims[2] + k
                        out[pos] = out.get(pos, Fraction()) + x * y * z
    return {k: v for k, v in out.items() if v}

def required_power_two(row):
    exponent = 0
    for value in row:
        den = value.denominator
        assert den & (den - 1) == 0
        exponent = max(exponent, den.bit_length() - 1)
    return exponent

def bitmask(row):
    return sum((int(value) & 1) << i for i, value in enumerate(row))

def add_outer(out, a, b, c, dims):
    for i in range(dims[0]):
        if not ((a >> i) & 1):
            continue
        for j in range(dims[1]):
            if not ((b >> j) & 1):
                continue
            for k in range(dims[2]):
                if (c >> k) & 1:
                    out[(i * dims[1] + j) * dims[2] + k] ^= 1

def dense_expand(paths, dims, max_degree=2):
    coefficients = [
        bytearray(dims[0] * dims[1] * dims[2]) for _ in range(max_degree + 1)
    ]
    for term in paths:
        for i in range(3):
            for j in range(3):
                for k in range(3):
                    if i + j + k > max_degree:
                        continue
                    add_outer(
                        coefficients[i + j + k],
                        int(term[0][i]),
                        int(term[1][j]),
                        int(term[2][k]),
                        dims,
                    )
    return coefficients

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("repo", type=Path)
    ap.add_argument("certificate", type=Path)
    ap.add_argument(
        "--output",
        type=Path,
        default=Path("/tmp/epoch-algorithm-ss444-independent-v455.json"),
    )
    args = ap.parse_args()

    npy = args.repo / "data/schemes_paper/ss-444-rank30-rec-0-1-0-q.npy"
    cert = json.loads(args.certificate.read_text())
    assert cert["status"] == "PASS"
    rank = 30
    dims, target = semantic_ss4()
    assert tuple(cert["dims"]) == dims and cert["rank"] == rank

    factors = decode_npy(npy, rank, dims)
    rational = rational_cpd(factors, dims)
    semantic = {i: Fraction(1) for i, value in enumerate(target) if value}
    assert rational == semantic

    points = []
    heights = []
    counts = {0: 0, 1: 0, 2: 0}
    for q in range(rank):
        e0 = required_power_two(factors[0][q])
        assert required_power_two(factors[1][q]) == 0
        assert required_power_two(factors[2][q]) == 0
        assert e0 in (0, 1, 2)
        point = (
            bitmask([x * (1 << e0) for x in factors[0][q]]),
            bitmask(factors[1][q]),
            bitmask(factors[2][q]),
        )
        h = 2 - e0
        points.append(point)
        heights.append(h)
        counts[h] += 1
    assert counts == {0: 4, 1: 13, 2: 13}

    paths = cert["paths"]
    assert len(paths) == rank
    for q, ((a, b, c), h) in enumerate(zip(points, heights)):
        term = paths[q]
        assert int(term[1][0]) == b and int(term[2][0]) == c
        if h == 0:
            assert int(term[0][0]) == a
        elif h == 1:
            assert int(term[0][0]) == 0 and int(term[0][1]) == a
        else:
            assert int(term[0][0]) == 0
            assert int(term[0][1]) == 0
            assert int(term[0][2]) == a

    coefficients = dense_expand(paths, dims)
    assert not any(coefficients[0])
    assert not any(coefficients[1])
    assert coefficients[2] == target

    q, mode, degree, pos = map(int, cert["corruption_location"])
    corrupted = [[list(poly) for poly in term] for term in paths]
    corrupted[q][mode][degree] = int(corrupted[q][mode][degree]) ^ (1 << pos)
    bad = dense_expand(corrupted, dims)
    assert bad != coefficients

    full_coefficients = dense_expand(paths, dims, max_degree=6)
    full_weights = [sum(x) for x in full_coefficients]
    assert full_weights == [0, 0, 64, 314, 291, 190, 96]
    algebraic_crossover = next(
        n for n in range(1, 10000) if (4 * n + 1) * 30**n < 32**n
    )
    base_field_crossover = None
    for n in range(1, 10000):
        length = 4 * n + 1
        extension_degree = (length + 1 - 1).bit_length()
        multiplication_rank = min(
            extension_degree**2,
            3 ** ((extension_degree - 1).bit_length()),
        )
        if multiplication_rank * length * 30**n < 32**n:
            base_field_crossover = n
            break
    assert algebraic_crossover == 92 and base_field_crossover == 170

    out = {
        "status": "PASS",
        "claim_replayed": "border_rank_F2(ss444) <= 30",
        "official_npy_sha256": hashlib.sha256(npy.read_bytes()).hexdigest(),
        "certificate_sha256": hashlib.sha256(args.certificate.read_bytes()).hexdigest(),
        "rank": rank,
        "dims": dims,
        "semantic_target_weight": sum(target),
        "exact_rational_coordinates": len(rational),
        "strata": counts,
        "coefficient_weights": [sum(x) for x in coefficients],
        "full_coefficient_weights": full_weights,
        "error_degree_after_normalization": 4,
        "algebraic_closure_first_win_over_32": algebraic_crossover,
        "karatsuba_F2_first_win_over_32": base_field_crossover,
        "anchor_checks": rank,
        "corruption_rejected": True,
    }
    args.output.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
    print(json.dumps(out, indent=2, sort_keys=True))

if __name__ == "__main__":
    main()
