#!/usr/bin/env python3
"""Compile the scoped Lean demos and require corruption controls to fail."""

from __future__ import annotations
from epoch._source import project_root

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = project_root()
LEAN_ROOT = ROOT / "discoveries" / "lean"
OUTPUT_ROOT = ROOT / "verification-output"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound", "Lean.ofReduceBool"}

MUTATIONS = {
    "FirstOrderTransfer": ("x.1 * y.2 + x.2 * y.1", "x.1 * y.2"),
    "SS444": ("[[[0, 420, 256]", "[[[0, 421, 256]"),
    "BooleanSharing": ("((xor a b) && h)", "((xor a b) || h)"),
    "FirstOrderDegeneration": ("(Dual1.path base derivative)", "(Dual1.path base 0)"),
    "Median23TransferSoundness": ("if below < 3 then 2 - below else 11", "if below < 3 then 3 - below else 11"),
    "EqualityClassification": ("= facetProduct w ↔", "≠ facetProduct w ↔"),
    "HBetaRadial": ("Hbeta[2]! < Hbeta[3]!", "Hbeta[2]! > Hbeta[3]!"),
    "MixingClosure": ("252 * (lambda ^ 6 - lambda ^ 9) * trace6", "-252 * (lambda ^ 6 - lambda ^ 9) * trace6"),
    "BinaryTangentBlock": ("if k = 1 then", "if k = 2 then"),
    "FinitePacketDeterminant": ("M.charpolyRev = 1 - C c * X ^ degree", "M.charpolyRev = 1 + C c * X ^ degree"),
    "CriticalIdentity": ("/ (8 * Real.sinh u)", "/ (4 * Real.sinh u)"),
}

EXPECTED_THEOREMS = {
    "FirstOrderTransfer": ["first_order_transfer", "obstruction_vanishes_iff"],
    "SS444": ["coefficient_zero_vanishes", "coefficient_two_is_ss444"],
    "BooleanSharing": ["shared_factor_multioutput", "frozen_aes_savings"],
    "FirstOrderDegeneration": ["first_order_waring_degeneration"],
    "Median23TransferSoundness": ["terminalTransfer_and_policy_semantic_run"],
    "EqualityClassification": ["hypercube_equality_iff_zero_facet"],
    "HBetaRadial": ["front_loading_fails", "delta_verified"],
    "MixingClosure": ["mixedK_nonnegative"],
    "BinaryTangentBlock": ["binary_tangent_block"],
    "FinitePacketDeterminant": ["finite_packet_determinant"],
    "CriticalIdentity": ["critical_value_identity", "log_coefficient_identity"],
}

CASES = {
    "A1": ["FirstOrderTransfer", "SS444"],
    "A2": ["BooleanSharing"],
    "A3": ["FirstOrderDegeneration"],
    "A4": ["Median23TransferSoundness"],
    "M1": ["EqualityClassification"],
    "M2": ["HBetaRadial"],
    "M3": ["MixingClosure"],
    "M4": ["FirstOrderDegeneration", "BinaryTangentBlock"],
    "M5": ["FinitePacketDeterminant"],
    "M6": ["CriticalIdentity"],
}

def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()

def local_imports(text: str) -> list[str]:
    result = []
    for line in text.splitlines():
        match = re.match(r"\s*import\s+([A-Za-z0-9_'.]+)\s*$", line)
        if match:
            result.append(match.group(1).split(".")[-1])
    return result

def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--case", choices=sorted(CASES))
    parser.add_argument("--lean", type=Path)
    parser.add_argument("--lake", type=Path)
    parser.add_argument("--mathlib-root", type=Path, default=ROOT)
    parser.add_argument("--timeout", type=int, default=1200)
    args = parser.parse_args()
    if args.all == bool(args.case):
        parser.error("choose exactly one of --all or --case")

    lean = args.lean or (Path(shutil.which("lean")) if shutil.which("lean") else None)
    lake = args.lake or (Path(shutil.which("lake")) if shutil.which("lake") else None)
    if lean is None or lake is None or not lean.is_file() or not lake.is_file():
        raise SystemExit("Lean and Lake are required; pass --lean and --lake if they are not on PATH")
    mathlib_root = args.mathlib_root.resolve()
    if not mathlib_root.is_dir():
        raise SystemExit("--mathlib-root is not a directory")

    sources = {}
    for path in sorted(LEAN_ROOT.rglob("*.lean")):
        if path.stem in sources:
            raise SystemExit(f"duplicate local Lean module name: {path.stem}")
        text = path.read_text(encoding="utf-8")
        if re.search(r"\b(?:sorry|admit)\b", text) or re.search(r"^\s*axiom\b", text, re.MULTILINE):
            raise SystemExit(f"unadmitted proof token: {path.relative_to(ROOT)}")
        sources[path.stem] = path

    selected_cases = list(CASES) if args.all else [args.case]
    entries = []
    for case_id in selected_cases:
        for name in CASES[case_id]:
            if name not in entries:
                entries.append(name)
    missing = sorted(set(entries) - set(sources))
    if missing:
        raise SystemExit(f"missing Lean entry modules: {missing}")

    environment = dict(os.environ)
    environment["PATH"] = str(lake.parent) + os.pathsep + str(lean.parent) + os.pathsep + environment.get("PATH", "")
    base_path = subprocess.check_output(
        (str(lake), "env", "printenv", "LEAN_PATH"),
        cwd=mathlib_root,
        env=environment,
        text=True,
    ).strip()

    OUTPUT_ROOT.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="epoch-supplement-lean-") as raw:
        temp = Path(raw)
        build = temp / "olean"
        build.mkdir()
        source_dirs = sorted({str(path.parent) for path in sources.values()})
        run_env = dict(environment)
        run_env["LEAN_PATH"] = os.pathsep.join([str(build), *source_dirs, base_path])
        built = {}
        active = set()

        def compile_module(name: str):
            if name in built:
                return built[name]
            if name in active:
                raise SystemExit(f"local import cycle at {name}")
            active.add(name)
            source = sources[name]
            for dependency in local_imports(source.read_text(encoding="utf-8")):
                if dependency in sources:
                    compile_module(dependency)
            command = [str(lean), f"--root={ROOT}", "-o", str(build / f"{name}.olean"), str(source)]
            completed = subprocess.run(
                command,
                cwd=mathlib_root,
                env=run_env,
                capture_output=True,
                text=True,
                timeout=args.timeout,
                check=False,
            )
            active.remove(name)
            if completed.returncode != 0:
                raise SystemExit(f"Lean compile failed for {name}:\n{completed.stdout}{completed.stderr}")
            built[name] = completed
            return completed

        for entry in entries:
            compile_module(entry)

        receipts = []
        for case_id in selected_cases:
            case_entries = CASES[case_id]
            negative = {}
            axiom_reports = {}
            closure = set()

            def visit(name):
                if name in closure:
                    return
                closure.add(name)
                for dependency in local_imports(sources[name].read_text(encoding="utf-8")):
                    if dependency in sources:
                        visit(dependency)

            for entry in case_entries:
                visit(entry)
                output = built[entry].stdout + built[entry].stderr
                for theorem in EXPECTED_THEOREMS[entry]:
                    if theorem not in output:
                        raise SystemExit(f"missing axiom report for {entry}.{theorem}")
                reports = re.findall(r"depends on axioms: \[([^\]]*)\]", output)
                used = set()
                for report in reports:
                    used.update(part.strip() for part in report.split(",") if part.strip())
                if not used <= ALLOWED_AXIOMS:
                    raise SystemExit(f"unexpected axioms for {entry}: {sorted(used - ALLOWED_AXIOMS)}")
                axiom_reports[entry] = sorted(used)

                before, after = MUTATIONS[entry]
                original = sources[entry].read_text(encoding="utf-8")
                mutated = original.replace(before, after, 1)
                if mutated == original:
                    raise SystemExit(f"mutation anchor not found: {entry}")
                bad_path = temp / f"Bad{entry}.lean"
                bad_path.write_text(mutated, encoding="utf-8")
                bad = subprocess.run(
                    [str(lean), f"--root={ROOT}", str(bad_path)],
                    cwd=mathlib_root,
                    env=run_env,
                    capture_output=True,
                    text=True,
                    timeout=args.timeout,
                    check=False,
                )
                if bad.returncode == 0 or "error:" not in bad.stdout + bad.stderr:
                    raise SystemExit(f"corruption control survived: {entry}")
                negative[entry] = bad.returncode

            receipt = {
                "format": "epoch-compact-lean-replay-v1",
                "case": case_id,
                "status": "PASS",
                "lean_version": subprocess.check_output((str(lean), "--version"), text=True).splitlines()[0],
                "entrypoints": case_entries,
                "source_sha256": {
                    str(sources[name].relative_to(ROOT)): sha256(sources[name]) for name in sorted(closure)
                },
                "axioms_reported": axiom_reports,
                "negative_control_exit": negative,
            }
            output_path = OUTPUT_ROOT / f"{case_id.lower()}-lean-receipt.json"
            output_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
            receipts.append(receipt)
            print(json.dumps({"case": case_id, "status": "PASS", "modules": len(closure)}, sort_keys=True))

    print(json.dumps({
        "status": "PASS",
        "cases": selected_cases,
        "compiled_modules": len(built),
        "receipts": len(receipts),
    }, indent=2, sort_keys=True))
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
