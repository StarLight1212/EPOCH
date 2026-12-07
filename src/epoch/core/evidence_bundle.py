"""Content-addressed evidence indices for proof-carrying experiments."""

from __future__ import annotations

from hashlib import sha256
from pathlib import Path
from typing import Iterable, Mapping

from epoch.core.canonical import canonical_json

EVIDENCE_INDEX_FORMAT = "epoch-evidence-index-v1"


def file_sha256(path: Path) -> str:
    return sha256(Path(path).read_bytes()).hexdigest()


def object_sha256(value: object) -> str:
    return sha256(canonical_json(value).encode("utf-8")).hexdigest()

def build_evidence_index(
    files: Iterable[Path],
    *,
    workspace: Path,
    metadata: Mapping[str, object],
) -> dict:
    root = workspace.resolve()
    entries = []
    seen = set()
    for candidate in files:
        path = candidate.resolve()
        if path in seen:
            continue
        seen.add(path)
        if not path.is_file():
            raise ValueError(f"evidence artifact is missing: {path}")
        try:
            label = str(path.relative_to(root))
        except ValueError:
            label = str(path)
        entries.append(
            {
                "path": label,
                "absolute_path": str(path),
                "bytes": path.stat().st_size,
                "sha256": file_sha256(path),
            }
        )
    entries.sort(key=lambda item: item["path"])
    payload = {
        "format": EVIDENCE_INDEX_FORMAT,
        "metadata": dict(metadata),
        "artifacts": entries,
        "artifact_count": len(entries),
        "artifact_stream_sha256": object_sha256(entries),
    }
    return {**payload, "evidence_root_sha256": object_sha256(payload)}

def verify_evidence_index(index: Mapping[str, object]) -> dict:
    payload = dict(index)
    claimed_root = payload.pop("evidence_root_sha256", None)
    if claimed_root != object_sha256(payload):
        raise ValueError("evidence root hash mismatch")
    if payload.get("format") != EVIDENCE_INDEX_FORMAT:
        raise ValueError("unknown evidence index format")
    artifacts = payload.get("artifacts")
    if not isinstance(artifacts, list) or payload.get("artifact_count") != len(artifacts):
        raise ValueError("evidence artifact count mismatch")
    if payload.get("artifact_stream_sha256") != object_sha256(artifacts):
        raise ValueError("evidence artifact stream mismatch")
    for item in artifacts:
        if not isinstance(item, dict):
            raise ValueError("malformed evidence artifact")
        path = Path(str(item.get("absolute_path", "")))
        if not path.is_file():
            raise ValueError(f"evidence artifact is missing: {path}")
        if path.stat().st_size != item.get("bytes") or file_sha256(path) != item.get("sha256"):
            raise ValueError(f"evidence artifact content mismatch: {path}")
    return dict(index)
