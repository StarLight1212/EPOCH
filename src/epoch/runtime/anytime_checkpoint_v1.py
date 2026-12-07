"""Atomic best-public-correct checkpoint storage for deadline-safe recovery."""
from __future__ import annotations

import json
import os
from hashlib import sha256
from pathlib import Path
import shutil

from epoch.core.canonical import canonical_json, content_id

class AnytimeCheckpointStore:
    def __init__(self, root: Path):
        self.root = Path(root)
        self.candidate_path = self.root / "anytime-checkpoint.py"
        self.receipt_path = self.root / "anytime-checkpoint.json"
        self.best: dict | None = None

    def retain(self, source: Path, *, score: float, phase: str, evaluation_ordinal: int) -> bool:
        source = Path(source)
        digest = sha256(source.read_bytes()).hexdigest()
        candidate = {
            "candidate_sha256": digest,
            "score": float(score),
            "phase": str(phase),
            "evaluation_ordinal": int(evaluation_ordinal),
        }
        if self.best is not None and (candidate["score"], -candidate["evaluation_ordinal"]) <= (
            self.best["score"], -self.best["evaluation_ordinal"]
        ):
            return False
        candidate_tmp = self.root / "anytime-checkpoint.candidate.tmp"
        receipt_tmp = self.root / "anytime-checkpoint.receipt.tmp"
        shutil.copyfile(source, candidate_tmp)
        os.replace(candidate_tmp, self.candidate_path)
        candidate["checkpoint_sha256"] = sha256(self.candidate_path.read_bytes()).hexdigest()
        candidate["result_sha256"] = content_id(candidate)
        receipt_tmp.write_text(canonical_json(candidate) + "\n", encoding="utf-8")
        os.replace(receipt_tmp, self.receipt_path)
        self.best = candidate
        return True

    def verify(self) -> dict:
        receipt = json.loads(self.receipt_path.read_text(encoding="utf-8"))
        body = {key: value for key, value in receipt.items() if key != "result_sha256"}
        if receipt.get("result_sha256") != content_id(body):
            raise ValueError("anytime checkpoint receipt seal invalid")
        if sha256(self.candidate_path.read_bytes()).hexdigest() != receipt["checkpoint_sha256"]:
            raise ValueError("anytime checkpoint source hash invalid")
        if receipt["candidate_sha256"] != receipt["checkpoint_sha256"]:
            raise ValueError("anytime checkpoint candidate binding invalid")
        self.best = receipt
        return receipt

    def restore(self, target: Path, *, record_path: Path, method: str) -> dict:
        receipt = self.verify()
        shutil.copyfile(self.candidate_path, target)
        record = {
            "format": "epoch-neutral-research-record",
            "version": 1,
            "method": method,
            "selected_artifact": self.candidate_path.name,
            "selected_candidate_sha256": receipt["candidate_sha256"],
            "selected_public_score": receipt["score"],
            "status": "deadline_checkpoint",
        }
        record_path.write_text(canonical_json(record) + "\n", encoding="utf-8")
        return record
