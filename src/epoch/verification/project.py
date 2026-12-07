#!/usr/bin/env python3
"""Compile and test the paper-scoped EPOCH implementation."""

from __future__ import annotations
from epoch._source import project_root

import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = project_root()
def main() -> int:
    environment = dict(os.environ)
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    environment["PYTHONPATH"] = os.pathsep.join((str(ROOT / "src"), str(ROOT)))

    provenance = json.loads((ROOT / "SOURCE_PROVENANCE.json").read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory(prefix="epoch-bytecode-") as bytecode:
        compile_environment = dict(environment)
        compile_environment["PYTHONPYCACHEPREFIX"] = bytecode
        compiled = subprocess.run(
            [
                sys.executable, "-m", "compileall", "-q",
                "src/epoch", "tests",
            ],
            cwd=ROOT,
            env=compile_environment,
            text=True,
            capture_output=True,
            check=False,
        )
    if compiled.returncode != 0:
        raise SystemExit(compiled.stdout + compiled.stderr)

    tests = subprocess.run(
        [sys.executable, "-m", "unittest", "discover", "-s", "tests", "-v"],
        cwd=ROOT, env=environment, text=True, capture_output=True, check=False,
    )
    if tests.returncode != 0:
        raise SystemExit(tests.stdout + tests.stderr)
    test_output = tests.stdout + tests.stderr
    match = re.search(r"Ran (\d+) tests?", test_output)
    if not match:
        raise SystemExit("unit test count was not reported")
    test_count = int(match.group(1))

    cli_results = {}
    for command, expected in (("info", "READY"), ("demo", "PASS")):
        completed = subprocess.run(
            [sys.executable, "-m", "epoch.cli", command, "--json"],
            cwd=ROOT, env=environment, text=True, capture_output=True, check=False,
        )
        if completed.returncode != 0:
            raise SystemExit(completed.stdout + completed.stderr)
        payload = json.loads(completed.stdout)
        if payload.get("status") != expected:
            raise SystemExit(f"EPOCH CLI {command} failed")
        cli_results[command] = expected

    print(json.dumps({
        "status": "PASS",
        "implementation_modules": provenance["module_count"],
        "implementation_lines": provenance["line_count"],
        "aligned_test_files": provenance["test_file_count"],
        "external_asset_tests_documented": provenance["external_asset_test_file_count"],
        "unit_tests": test_count,
        "cli": cli_results,
        "package": "epoch-evidence-governed-search",
    }, indent=2, sort_keys=True))
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
