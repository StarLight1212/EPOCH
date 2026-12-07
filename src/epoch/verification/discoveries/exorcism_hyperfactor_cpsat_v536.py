#!/usr/bin/env python3
"""Cleanroom CP-SAT verification of arbitrary-arity EXORCISM factor packing."""

from __future__ import annotations

import argparse
import hashlib
import json
import time
from collections import Counter, defaultdict, deque
from itertools import combinations
from pathlib import Path

from ortools.sat.python import cp_model

def read_rows(path):
    result = []
    for raw in path.read_text().splitlines():
        line = raw.strip()
        if line == ".e":
            break
        if not line or line[0] not in "01-":
            continue
        tokens = line.split()
        assert tokens[-1] == "1"
        result.append(tokens[:-1])
    return result

def read_stage1(path):
    fixed, free = [], []
    for row in read_rows(path):
        if len(row) == 1:
            free.append(row[0])
        elif len(row) == 2:
            fixed.append(tuple(row))
        else:
            raise AssertionError("Stage-1 file contains a hyperfactor row")
    return fixed, free

def literals(cube):
    return frozenset(
        (index, value) for index, value in enumerate(cube) if value != "-"
    )

def tau(count):
    if count < 2:
        return 0
    if count == 2:
        return 7
    return 7 * (2 * count - 3)

def closure(term_sets):
    result = set()
    pending = deque()

    def add(factor):
        if factor and factor not in result:
            result.add(factor)
            pending.append(factor)

    for first, second in combinations(term_sets, 2):
        add(first.intersection(second))
    while pending:
        factor = pending.popleft()
        for term in term_sets:
            intersection = factor.intersection(term)
            if intersection != factor:
                add(intersection)
    return result

def factor_candidates(term_sets):
    result = []
    full_closure = closure(term_sets)
    for factor in full_closure:
        uses = []
        for term_index, term in enumerate(term_sets):
            if factor and factor < term:
                residual = len(term.difference(factor))
                benefit = tau(len(term)) - 2 * tau(residual)
                uses.append((term_index, benefit))
        if len(uses) < 2:
            continue
        ordered = sorted((benefit for _term, benefit in uses), reverse=True)
        positive = [value for value in ordered if value > 0]
        best = sum(positive) if len(positive) >= 2 else sum(ordered[:2])
        fixed_cost = 2 * tau(len(factor)) + 7
        if best > fixed_cost:
            result.append((factor, fixed_cost, uses))
    result.sort(key=lambda item: tuple(sorted(item[0])))
    return full_closure, result

def cpsat_optimum(term_sets, time_limit):
    full_closure, factors = factor_candidates(term_sets)
    model = cp_model.CpModel()
    active = [model.NewBoolVar(f"y_{index}") for index in range(len(factors))]
    assignments = {}
    by_term = defaultdict(list)
    by_factor = defaultdict(list)
    objective = []
    for factor_index, (_factor, fixed_cost, uses) in enumerate(factors):
        objective.append(-fixed_cost * active[factor_index])
        for term_index, benefit in uses:
            variable = model.NewBoolVar(f"x_{factor_index}_{term_index}")
            assignments[(factor_index, term_index)] = variable
            by_term[term_index].append(variable)
            by_factor[factor_index].append(variable)
            model.Add(variable <= active[factor_index])
            objective.append(benefit * variable)
    for variables in by_term.values():
        model.Add(sum(variables) <= 1)
    for factor_index, variable in enumerate(active):
        model.Add(sum(by_factor[factor_index]) >= 2 * variable)
    model.Maximize(sum(objective))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 1
    solver.parameters.random_seed = 0
    start = time.monotonic()
    status = solver.Solve(model)
    seconds = time.monotonic() - start
    return {
        "closure_size": len(full_closure),
        "candidate_factors": len(factors),
        "assignment_variables": len(assignments),
        "optimum": int(round(solver.ObjectiveValue())),
        "best_bound": int(round(solver.BestObjectiveBound())),
        "seconds": seconds,
        "status": solver.StatusName(status),
    }

def controls(cube):
    return sum(value != "-" for value in cube)

def executable_tcount(rows):
    total = 0
    for row in rows:
        if len(row) == 1:
            total += tau(controls(row[0]))
        elif len(row) == 2:
            total += 2 * tau(controls(row[1])) + tau(controls(row[0]) + 1)
        else:
            total += 2 * tau(controls(row[0]))
            total += 2 * sum(tau(controls(residual)) for residual in row[1:])
            total += 7
    return total

def combine(factor, residual):
    assert any(value != "-" for value in factor)
    result = []
    for shared, remainder in zip(factor, residual):
        assert not (shared != "-" and remainder != "-")
        result.append(shared if shared != "-" else remainder)
    return "".join(result)

def validate_output(fixed, free, rows):
    assert Counter(tuple(row) for row in rows if len(row) == 2) == Counter(fixed)
    remaining = Counter(free)
    for row in rows:
        if len(row) == 1:
            assert remaining[row[0]] > 0
            remaining[row[0]] -= 1
        elif len(row) >= 3:
            for residual in row[1:]:
                cube = combine(row[0], residual)
                assert remaining[cube] > 0
                remaining[cube] -= 1
    assert not +(remaining)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("repo", type=Path)
    ap.add_argument("v535_receipt", type=Path)
    ap.add_argument("v535_output_dir", type=Path)
    ap.add_argument(
        "--output",
        type=Path,
        default=Path("/tmp/epoch-algorithm-exorcism-hyperfactor-cpsat-v536.json"),
    )
    ap.add_argument("--time-limit", type=int, default=120)
    args = ap.parse_args()
    assert 1 <= args.time_limit <= 120
    v535 = json.loads(args.v535_receipt.read_text())
    assert v535["status"] == "PASS" and v535["scope"] == "nonrandom"
    expected = {row["name"]: row for row in v535["improved"]}
    assert len(expected) == 22
    rows = []
    unresolved = []
    total_seconds = 0.0
    for name in sorted(expected):
        source = args.repo / "results/eosops" / f"{name}.eosops"
        output = args.v535_output_dir / f"{name}.hyperfactor.final.eosops"
        fixed, free = read_stage1(source)
        term_sets = [literals(cube) for cube in free]
        replay = cpsat_optimum(term_sets, args.time_limit)
        total_seconds += replay["seconds"]
        if replay["status"] != "OPTIMAL":
            unresolved.append(
                {
                    "name": name,
                    "status": replay["status"],
                    "best_feasible": replay["optimum"],
                    "best_bound": replay["best_bound"],
                    "seconds": replay["seconds"],
                }
            )
            continue
        output_rows = read_rows(output)
        validate_output(fixed, free, output_rows)
        stage1_t = executable_tcount(read_rows(source))
        output_t = executable_tcount(output_rows)
        reference = expected[name]
        assert replay["optimum"] == stage1_t - output_t
        assert output_t == reference["hyperfactor_tcount"]
        assert replay["closure_size"] == reference["closure_size"]
        assert hashlib.sha256(output.read_bytes()).hexdigest() == reference["output_sha256"]
        rows.append(
            {
                "name": name,
                "closure_size": replay["closure_size"],
                "candidate_factors": replay["candidate_factors"],
                "assignment_variables": replay["assignment_variables"],
                "cpsat_optimum_saving": replay["optimum"],
                "cpsat_status": replay["status"],
                "cpsat_seconds": replay["seconds"],
                "independent_tcount": output_t,
                "output_sha256": reference["output_sha256"],
            }
        )

    first_name = rows[0]["name"]
    source = args.repo / "results/eosops" / f"{first_name}.eosops"
    output = args.v535_output_dir / f"{first_name}.hyperfactor.final.eosops"
    fixed, free = read_stage1(source)
    corrupted = [list(row) for row in read_rows(output)]
    target = next(row for row in corrupted if len(row) >= 3)
    target[0] = "-" * len(target[0])
    corruption_rejected = False
    try:
        validate_output(fixed, free, corrupted)
    except AssertionError:
        corruption_rejected = True
    assert corruption_rejected

    result = {
        "status": "PASS" if not unresolved else "PARTIAL_UNRESOLVED",
        "claim": (
            "cleanroom single-worker CP-SAT confirms all strict arbitrary-arity "
            "hyperfactor optima"
        ),
        "functions_registered": len(expected),
        "functions_checked": len(rows),
        "functions_unresolved": len(unresolved),
        "all_cpsat_statuses": "OPTIMAL" if not unresolved else "MIXED",
        "aggregate_improvement_over_pair": (
            v535["aggregate_improvement_over_pair"] if not unresolved else None
        ),
        "total_cpsat_seconds": total_seconds,
        "corruption_rejected": corruption_rejected,
        "unresolved": unresolved,
        "rows": rows,
        "claim_boundary": "V535 strict nonrandom cases only",
    }
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(
        json.dumps(
            {key: result[key] for key in (
                "status", "claim", "functions_registered", "functions_checked",
                "functions_unresolved",
                "all_cpsat_statuses", "aggregate_improvement_over_pair",
                "total_cpsat_seconds", "corruption_rejected", "unresolved",
                "claim_boundary",
            )},
            indent=2,
            sort_keys=True,
        )
    )

if __name__ == "__main__":
    main()
