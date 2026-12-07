#!/usr/bin/env python3
"""Verify archive completeness, hashes, anonymity, and deliberate scope."""

from __future__ import annotations
from epoch._source import project_root

import hashlib
import json
from pathlib import Path
import re

ROOT = project_root()
MANIFEST = ROOT / "MANIFEST.sha256"
ALLOWED_TOP_LEVEL = {
    "README.md", "ARCHITECTURE.md", "EXCLUSIONS.md", "THIRD_PARTY.md", "MANIFEST.sha256",
    "lakefile.toml", "lean-toolchain", "pyproject.toml", "SOURCE_PROVENANCE.json",
    "src", "tests", "config", "benchmarks", "discoveries", "verification-output",
}
FORBIDDEN_PATH_PARTS = {".git", "__pycache__", ".DS_Store"}
FORBIDDEN_RELEASE_NAMES = re.compile(
    r"negative[_-]?samples?|available[_-]?seeds?|seed[_-]?(?:report|matrix|results?)|missing[_-]?cell",
    re.IGNORECASE,
)
IDENTITY_PATTERNS = (
    re.compile(b"/" + b"Users" + b"/"),
    re.compile(re.escape(b"\\" + b"Users" + b"\\")),
    re.compile(b"an" + b"sehen", re.IGNORECASE),
    re.compile(rb"BEGIN (?:RSA |OPENSSH |EC )?PRIVATE KEY"),
    re.compile(rb"sk-[A-Za-z0-9_-]{20,}"),
)
LEGACY_BRAND = b"fo" + b"rge"

def digest(path: Path) -> str:
    result = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            result.update(chunk)
    return result.hexdigest()

def main() -> int:
    if not MANIFEST.is_file():
        raise SystemExit("MANIFEST.sha256 is missing")
    unexpected_top = {path.name for path in ROOT.iterdir()} - ALLOWED_TOP_LEVEL
    if unexpected_top:
        raise SystemExit(f"unexpected top-level entries: {sorted(unexpected_top)}")

    entries = {}
    for line in MANIFEST.read_text(encoding="utf-8").splitlines():
        claimed, relative = line.split("  ", 1)
        if relative in entries:
            raise SystemExit(f"duplicate manifest entry: {relative}")
        entries[relative] = claimed

    files = []
    for path in sorted(ROOT.rglob("*")):
        relative = path.relative_to(ROOT)
        if any(part in FORBIDDEN_PATH_PARTS for part in relative.parts):
            raise SystemExit(f"forbidden generated or metadata path: {relative}")
        if any(part in {"build", "dist"} or part.endswith(".egg-info") for part in relative.parts):
            raise SystemExit(f"generated packaging path is not allowed: {relative}")
        if path.is_symlink():
            raise SystemExit(f"symlink is not allowed: {relative}")
        if not path.is_file() or path == MANIFEST:
            continue
        if relative.parts[0] == "verification-output":
            continue
        if FORBIDDEN_RELEASE_NAMES.search(relative.as_posix()):
            raise SystemExit(f"excluded empirical material found: {relative}")
        if LEGACY_BRAND.decode().lower() in relative.as_posix().lower():
            raise SystemExit(f"legacy project branding found in path: {relative}")
        files.append(relative.as_posix())
        if entries.get(relative.as_posix()) != digest(path):
            raise SystemExit(f"manifest mismatch: {relative}")
        data = path.read_bytes()
        for pattern in IDENTITY_PATTERNS:
            if pattern.search(data):
                raise SystemExit(f"identity or secret pattern found: {relative}")
        if LEGACY_BRAND in data.lower():
            raise SystemExit(f"legacy project branding found in content: {relative}")

    missing = sorted(set(entries) - set(files))
    extra = sorted(set(files) - set(entries))
    if missing or extra:
        raise SystemExit(f"manifest coverage mismatch: missing={missing}, extra={extra}")

    boundaries = json.loads((ROOT / "discoveries/claim-boundaries.json").read_text())
    case_ids = [row["id"] for row in boundaries["cases"]]
    if case_ids != ["A1", "A2", "A3", "A4", "M1", "M2", "M3", "M4", "M5", "M6"]:
        raise SystemExit("the discovery scope is not exactly 4+6")
    provenance = json.loads((ROOT / "SOURCE_PROVENANCE.json").read_text())
    if provenance.get("format") != "epoch-paper-scoped-provenance-v2":
        raise SystemExit("source provenance is not the paper-scoped version")
    if provenance.get("paper_experiments") != ["AlgoTune", "Math14", "AgentHPO"]:
        raise SystemExit("empirical scope differs from the manuscript")
    if provenance.get("reported_methods") != [
        "epoch", "ai-scientist-v1", "ai-scientist-v2", "openevolve", "adaevolve"
    ]:
        raise SystemExit("method scope differs from the registered five-method schedule")
    if provenance.get("registered_model") != "DeepSeek-V4-Flash":
        raise SystemExit("registered model differs from the manuscript")
    actual_modules = tuple((ROOT / "src" / "epoch").rglob("*.py"))
    actual_tests = tuple((ROOT / "tests").glob("test_*.py"))
    actual_lean = tuple((ROOT / "discoveries" / "lean").rglob("*.lean"))
    actual_lines = sum(
        len(path.read_text(encoding="utf-8").splitlines()) for path in actual_modules
    )
    expected_counts = {
        "module_count": len(actual_modules),
        "line_count": actual_lines,
        "test_file_count": len(actual_tests),
        "lean_file_count": len(actual_lean),
    }
    for field, actual in expected_counts.items():
        if provenance.get(field) != actual:
            raise SystemExit(f"stale provenance count for {field}: expected {actual}")
    if provenance.get("discovery_case_ids") != case_ids:
        raise SystemExit("provenance discovery scope differs from claim boundaries")

    print(json.dumps({
        "status": "PASS",
        "manifest_files": len(files),
        "discovery_cases": len(case_ids),
        "identity_or_secret_hits": 0,
        "legacy_brand_hits": 0,
        "excluded_path_hits": 0,
        "implementation_modules": expected_counts["module_count"],
        "implementation_lines": expected_counts["line_count"],
        "aligned_test_files": expected_counts["test_file_count"],
        "lean_files": expected_counts["lean_file_count"],
    }, indent=2, sort_keys=True))
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
