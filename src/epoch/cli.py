"""Unified command line for EPOCH runtime and verification operations."""
from __future__ import annotations
import argparse, importlib, json, sys
from pathlib import Path
from .core.research_policy_v2 import Budget, Observation, artifact_hash, run_policy

class _Fixture:
    def __init__(self): self.proposals=iter(["2", "9", "3"]); self.views=[]
    def propose(self, view): self.views.append(view); return next(self.proposals)
    def _obs(self, artifact, valid=True):
        return Observation(artifact_hash(artifact), "a"*64, "b"*64, "public",
            "valid" if valid else "method_failure", float(artifact),
            "deterministic_project_fixture", "fixture predicate executed")
    def evaluate(self, artifact): return self._obs(artifact)
    def challenge(self, artifact): return self._obs(artifact, artifact != "9")
    def verify(self, artifact): return self._obs(artifact)

def main():
    commands=("info","demo","verify-project","verify-package","verify-benchmarks","verify-lean")
    parser=argparse.ArgumentParser(prog="epoch")
    parser.add_argument("command", choices=commands)
    parser.add_argument("--json", action="store_true")
    args, remaining=parser.parse_known_args()
    if args.command.startswith("verify-"):
        module={"verify-project":"epoch.verification.project",
                "verify-package":"epoch.verification.package",
                "verify-benchmarks":"epoch.verification.benchmark_summary",
                "verify-lean":"epoch.verification.lean"}[args.command]
        sys.argv=[args.command,*remaining]
        return int(importlib.import_module(module).main())
    if remaining: parser.error(f"unexpected arguments: {remaining}")
    if args.command == "info":
        inventory=json.loads((Path(__file__).with_name("source_inventory.json")).read_text())
        payload={"status":"READY","implementation_modules":inventory["module_count"],
                 "implementation_lines":inventory["line_count"],
                 "source_alignment":inventory["source_alignment"]}
    else:
        adapter=_Fixture(); result=run_policy(adapter,"1",budget=Budget(3,12))
        payload={"status":"PASS" if result["selected_artifact"]=="3" else "FAIL",
                 "selected_artifact":result["selected_artifact"],
                 "counterexample_recorded":any(e.get("decision")=="counterexample_found" for e in result["events"]),
                 "claim_boundary":"deterministic integration fixture; not empirical evidence"}
    print(json.dumps(payload,indent=2,sort_keys=True) if args.json else payload)
    return 0 if payload["status"] in {"READY","PASS"} else 1

if __name__ == "__main__": raise SystemExit(main())
