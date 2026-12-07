#!/usr/bin/env python3
"""Independent SCIP verification of V535 hyperfactor optima."""

from __future__ import annotations

import argparse
import hashlib
import json
import time
from pathlib import Path

from ortools.linear_solver import pywraplp

from .exorcism_hyperfactor_cpsat_v536 import (
    executable_tcount,
    factor_candidates,
    literals,
    read_rows,
    read_stage1,
    validate_output,
)

def scip_optimum(term_sets, time_limit):
    full_closure, factors = factor_candidates(term_sets)
    solver = pywraplp.Solver.CreateSolver("SCIP")
    assert solver is not None
    solver.SetNumThreads(1)
    solver.SetTimeLimit(time_limit * 1000)
    active = [solver.BoolVar(f"y_{index}") for index in range(len(factors))]
    assignments = {}
    by_term = {index: [] for index in range(len(term_sets))}
    by_factor = {index: [] for index in range(len(factors))}
    objective = solver.Objective()
    objective.SetMaximization()
    for factor_index, (_factor, fixed_cost, uses) in enumerate(factors):
        objective.SetCoefficient(active[factor_index], -fixed_cost)
        for term_index, benefit in uses:
            variable = solver.BoolVar(f"x_{factor_index}_{term_index}")
            assignments[(factor_index, term_index)] = variable
            by_term[term_index].append(variable)
            by_factor[factor_index].append(variable)
            solver.Add(variable <= active[factor_index])
            objective.SetCoefficient(variable, benefit)
    for variables in by_term.values():
        solver.Add(sum(variables) <= 1)
    for factor_index, variable in enumerate(active):
        solver.Add(sum(by_factor[factor_index]) >= 2 * variable)
    start = time.monotonic()
    status = solver.Solve()
    seconds = time.monotonic() - start
    return {
        "closure_size": len(full_closure),
        "candidate_factors": len(factors),
        "assignment_variables": len(assignments),
        "optimum": int(round(objective.Value())),
        "seconds": seconds,
        "status_code": status,
        "status": "OPTIMAL" if status == pywraplp.Solver.OPTIMAL else str(status),
        "solver_version": solver.SolverVersion(),
    }

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("repo", type=Path)
    ap.add_argument("v535_receipt", type=Path)
    ap.add_argument("v535_output_dir", type=Path)
    ap.add_argument(
        "--output",
        type=Path,
        default=Path("/tmp/epoch-algorithm-exorcism-hyperfactor-scip-v537.json"),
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
    solver_version = None
    for name in sorted(expected):
        source = args.repo / "results/eosops" / f"{name}.eosops"
        output = args.v535_output_dir / f"{name}.hyperfactor.final.eosops"
        fixed, free = read_stage1(source)
        replay = scip_optimum([literals(cube) for cube in free], args.time_limit)
        total_seconds += replay["seconds"]
        solver_version = replay["solver_version"]
        if replay["status"] != "OPTIMAL":
            unresolved.append(
                {
                    "name": name,
                    "status": replay["status"],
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
                "scip_optimum_saving": replay["optimum"],
                "scip_status": replay["status"],
                "scip_seconds": replay["seconds"],
                "independent_tcount": output_t,
                "output_sha256": reference["output_sha256"],
            }
        )

    corruption_rejected = False
    if rows:
        first_name = rows[0]["name"]
        source = args.repo / "results/eosops" / f"{first_name}.eosops"
        output = args.v535_output_dir / f"{first_name}.hyperfactor.final.eosops"
        fixed, free = read_stage1(source)
        corrupted = [list(row) for row in read_rows(output)]
        target = next(row for row in corrupted if len(row) >= 3)
        target[0] = "-" * len(target[0])
        try:
            validate_output(fixed, free, corrupted)
        except AssertionError:
            corruption_rejected = True
        assert corruption_rejected

    result = {
        "status": "PASS" if not unresolved else "PARTIAL_UNRESOLVED",
        "claim": "SCIP branch-and-cut independently verifies V535 hyperfactor optima",
        "solver_version": solver_version,
        "functions_registered": len(expected),
        "functions_verified": len(rows),
        "functions_unresolved": len(unresolved),
        "aggregate_improvement_over_pair": (
            v535["aggregate_improvement_over_pair"] if not unresolved else None
        ),
        "total_scip_seconds": total_seconds,
        "corruption_rejected": corruption_rejected,
        "unresolved": unresolved,
        "rows": rows,
        "claim_boundary": "V535 strict nonrandom cases only",
    }
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(
        json.dumps(
            {key: result[key] for key in (
                "status", "claim", "solver_version", "functions_registered",
                "functions_verified", "functions_unresolved",
                "aggregate_improvement_over_pair", "total_scip_seconds",
                "corruption_rejected", "unresolved", "claim_boundary",
            )},
            indent=2,
            sort_keys=True,
        )
    )

if __name__ == "__main__":
    main()
