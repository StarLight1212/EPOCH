#!/usr/bin/env python3
"""Three-arm PyZX survival test for V535 hyperfactor outputs."""

from __future__ import annotations

import argparse
import importlib.util
import json
import multiprocessing as mp
import subprocess
import sys
import time
from pathlib import Path

import pyzx as zx

TARGETS = [
    "newill_d_100",
    "sao2f1_100",
    "adder4_bit3",
    "adder4_bit4",
    "adder5_bit5",
]

def load_source_module(path):
    spec = importlib.util.spec_from_file_location("source_equivalence_v538", path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def generate_qasm(repo, source, output):
    completed = subprocess.run(
        [sys.executable, str(repo / "export_qasm.py"), "--decompose", str(source)],
        cwd=repo,
        capture_output=True,
        text=True,
        check=True,
    )
    assert not any(
        line.strip().lower().startswith("mcx ")
        for line in completed.stdout.splitlines()
    )
    output.write_text(completed.stdout)

def load_circuit(path):
    text = path.read_text()
    assert not any(line.strip().lower().startswith("mcx ") for line in text.splitlines())
    return zx.Circuit.from_qasm(text)

def stats(path):
    circuit = load_circuit(path)
    basic = circuit.to_basic_gates()
    return {
        "qubits": circuit.qubits,
        "gates": len(circuit.gates),
        "basic_gates": len(basic.gates),
        "tcount": int(zx.tcount(basic)),
    }

def worker(path, queue):
    try:
        circuit = load_circuit(Path(path))
        graph = circuit.to_graph()
        zx.full_reduce(graph)
        extracted = zx.extract_circuit(graph.copy())
        basic = extracted.to_basic_gates()
        queue.put(
            (
                "OK",
                {
                    "tcount": int(zx.tcount(basic)),
                    "qubits": extracted.qubits,
                    "gates": len(extracted.gates),
                    "basic_gates": len(basic.gates),
                },
            )
        )
    except Exception as error:
        queue.put(("ERROR", f"{type(error).__name__}: {error}"))

def optimize(path, timeout):
    context = mp.get_context("spawn")
    queue = context.Queue()
    process = context.Process(target=worker, args=(str(path), queue))
    start = time.time()
    process.start()
    process.join(timeout)
    elapsed = time.time() - start
    if process.is_alive():
        process.terminate()
        process.join(5)
        return None, "TIMEOUT", elapsed
    if queue.empty():
        return None, "NO_RESULT", elapsed
    status, value = queue.get()
    return (value, "OK", elapsed) if status == "OK" else (None, value, elapsed)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("repo", type=Path)
    ap.add_argument("pair_dir", type=Path)
    ap.add_argument("hyperfactor_dir", type=Path)
    ap.add_argument(
        "--output",
        type=Path,
        default=Path("/tmp/epoch-algorithm-exorcism-hyperfactor-pyzx-v538.json"),
    )
    ap.add_argument(
        "--qasm-dir",
        type=Path,
        default=Path("/tmp/epoch-algorithm-exorcism-hyperfactor-pyzx-v538"),
    )
    ap.add_argument("--timeout", type=int, default=120)
    args = ap.parse_args()
    assert 1 <= args.timeout <= 120
    assert zx.__version__ == "0.10.5"
    equivalence = load_source_module(args.repo / "verify_equivalence.py")
    args.qasm_dir.mkdir(parents=True, exist_ok=True)
    rows = []
    for name in TARGETS:
        esop = args.repo / "results/esop" / f"{name}.esop"
        sources = {
            "paper": args.repo / "results/final_parser" / f"{name}.final.eosops",
            "pair": args.pair_dir / f"{name}.pair.final.eosops",
            "hyperfactor": args.hyperfactor_dir / f"{name}.hyperfactor.final.eosops",
        }
        arm_results = {}
        for arm, source in sources.items():
            assert source.is_file()
            qasm = args.qasm_dir / f"{name}.{arm}.qasm"
            generate_qasm(args.repo, source, qasm)
            pre = stats(qasm)
            bad, evidence = equivalence.check_qasm(esop, qasm)
            assert bad == 0 and "0/" in evidence and "garbage states" in evidence
            optimized, status, seconds = optimize(qasm, args.timeout)
            arm_results[arm] = {
                "pre_pyzx": pre,
                "equivalence": evidence,
                "pyzx_status": status,
                "pyzx": optimized,
                "pyzx_seconds": seconds,
            }
        completed = all(item["pyzx_status"] == "OK" for item in arm_results.values())
        row = {
            "name": name,
            "arms": arm_results,
            "completed": completed,
            "hyperfactor_vs_pair_post_pyzx": (
                arm_results["pair"]["pyzx"]["tcount"]
                - arm_results["hyperfactor"]["pyzx"]["tcount"]
                if completed
                else None
            ),
            "hyperfactor_vs_paper_post_pyzx": (
                arm_results["paper"]["pyzx"]["tcount"]
                - arm_results["hyperfactor"]["pyzx"]["tcount"]
                if completed
                else None
            ),
        }
        rows.append(row)

    completed = [row for row in rows if row["completed"]]
    strict = [row for row in completed if row["hyperfactor_vs_pair_post_pyzx"] > 0]
    regressions = [row for row in completed if row["hyperfactor_vs_pair_post_pyzx"] < 0]
    assert len(completed) == 5 and len(strict) >= 4 and not regressions
    result = {
        "status": "PASS",
        "claim": (
            "arbitrary-arity hyperfactor gains survive PyZX 0.10.5 against "
            "the pair-optimal representation"
        ),
        "pyzx_version": zx.__version__,
        "targets": TARGETS,
        "completed_triples": len(completed),
        "strict_vs_pair": len(strict),
        "regressions_vs_pair": len(regressions),
        "aggregate_vs_pair": sum(
            row["hyperfactor_vs_pair_post_pyzx"] for row in completed
        ),
        "aggregate_vs_paper": sum(
            row["hyperfactor_vs_paper_post_pyzx"] for row in completed
        ),
        "rows": rows,
        "claim_boundary": "five preregistered nonrandom functions only",
    }
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps(result, indent=2, sort_keys=True))

if __name__ == "__main__":
    main()
