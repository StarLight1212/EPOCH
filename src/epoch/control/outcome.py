"""Common public outcomes and clean hidden replay for AutoResearch methods."""

from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
import json
import math
import os
from pathlib import Path, PurePosixPath
import subprocess
import tempfile
from types import MappingProxyType
from typing import Any, Mapping

from epoch.control.task import ResearchTaskPackage, seal_research_task
from epoch.core.canonical import canonical_json, content_id

_STATUSES = {
    "completed",
    "failed",
    "timeout",
    "budget_exceeded",
    "unavailable",
    "infrastructure_invalid",
}

def _hash(name: str, value: str) -> None:
    if (
        not isinstance(value, str)
        or len(value) != 64
        or any(character not in "0123456789abcdef" for character in value)
    ):
        raise ValueError(f"{name} must be a lowercase SHA-256")

def _finite(name: str, value: float | int | None) -> None:
    if value is None or isinstance(value, bool) or not isinstance(value, (int, float)) or not math.isfinite(value):
        raise ValueError(f"{name} must be a finite number")

def _artifact_path(value: str) -> PurePosixPath:
    if not isinstance(value, str) or not value or "\\" in value or "\x00" in value:
        raise ValueError("artifact path must be a safe relative path")
    path = PurePosixPath(value)
    if path.is_absolute() or any(part in {"", ".", ".."} for part in path.parts):
        raise ValueError("artifact path must be a safe relative path")
    return path

@dataclass(frozen=True)
class ResearchClaim:
    metric: str
    claimed_success: bool
    claimed_score: float | None

    def __post_init__(self) -> None:
        if not isinstance(self.metric, str) or not self.metric.strip():
            raise ValueError("claim metric must not be empty")
        if not isinstance(self.claimed_success, bool):
            raise ValueError("claimed_success must be boolean")
        if self.claimed_success and self.claimed_score is None:
            raise ValueError("a success claim requires a claimed score")
        if self.claimed_score is not None:
            _finite("claimed score", self.claimed_score)

@dataclass(frozen=True)
class ScorePoint:
    semantic_call: int
    candidate_hash: str
    score: float
    valid: bool

    def __post_init__(self) -> None:
        if not isinstance(self.semantic_call, int) or isinstance(self.semantic_call, bool) or self.semantic_call <= 0:
            raise ValueError("semantic_call must be positive")
        _hash("candidate_hash", self.candidate_hash)
        _finite("score", self.score)
        if not isinstance(self.valid, bool):
            raise ValueError("valid must be boolean")

@dataclass(frozen=True)
class ResearchOutcome:
    format: str
    version: int
    task_id: str
    family: str
    split: str
    method: str
    seed: int
    status: str
    claim: ResearchClaim
    candidate_hash: str
    environment_hash: str
    budget_hash: str
    artifact_hashes: Mapping[str, str]
    score_trace: tuple[ScorePoint, ...]
    public_final_score: float | None
    research_record_hash: str

    def __post_init__(self) -> None:
        if self.format != "epoch-research-outcome" or self.version != 1:
            raise ValueError("expected epoch-research-outcome version 1")
        for name in ("task_id", "family", "method"):
            value = getattr(self, name)
            if not isinstance(value, str) or not value:
                raise ValueError(f"{name} must not be empty")
        if self.split not in {"development", "confirmation"}:
            raise ValueError("split must be development or confirmation")
        if not isinstance(self.seed, int) or isinstance(self.seed, bool) or self.seed < 0:
            raise ValueError("seed must be non-negative")
        if self.status not in _STATUSES:
            raise ValueError(f"unknown outcome status: {self.status}")
        _hash("candidate_hash", self.candidate_hash)
        _hash("environment_hash", self.environment_hash)
        _hash("budget_hash", self.budget_hash)
        _hash("research_record_hash", self.research_record_hash)
        artifacts = dict(self.artifact_hashes)
        if not artifacts:
            raise ValueError("artifact_hashes must not be empty")
        for path, digest in artifacts.items():
            _artifact_path(path)
            _hash(f"artifact hash for {path}", digest)
        if self.candidate_hash not in artifacts.values():
            raise ValueError("candidate artifact is not bound to candidate_hash")
        if artifacts.get("research-record.json") != self.research_record_hash:
            raise ValueError("research record artifact hash mismatch")
        object.__setattr__(self, "artifact_hashes", MappingProxyType(artifacts))
        previous = 0
        for point in self.score_trace:
            if point.semantic_call <= previous:
                raise ValueError("score trace semantic calls must be strictly increasing")
            previous = point.semantic_call
        if self.status == "completed" and self.public_final_score is None:
            raise ValueError("completed outcome requires public_final_score")
        if self.public_final_score is not None:
            _finite("public_final_score", self.public_final_score)
        if self.claim.claimed_success:
            if self.public_final_score is None:
                raise ValueError("success claim requires public_final_score")
            if self.claim.claimed_score != self.public_final_score:
                raise ValueError("claimed score must match public_final_score")
        if self.score_trace:
            final = self.score_trace[-1]
            if final.candidate_hash != self.candidate_hash:
                raise ValueError("final score point must bind the final candidate")
            if self.public_final_score is not None and final.score != self.public_final_score:
                raise ValueError("final score point must match public_final_score")

    @property
    def outcome_hash(self) -> str:
        return content_id(self)

@dataclass(frozen=True)
class ReplayCapsule:
    task_hash: str
    environment_hash: str
    verifier_hash: str
    verifier_command: tuple[str, ...]
    artifact_hashes: Mapping[str, str]

    def __post_init__(self) -> None:
        _hash("task_hash", self.task_hash)
        _hash("environment_hash", self.environment_hash)
        _hash("verifier_hash", self.verifier_hash)
        if not self.verifier_command or "{hidden_evaluator}" not in self.verifier_command:
            raise ValueError("verifier command must contain {hidden_evaluator}")
        if any(not isinstance(item, str) or not item for item in self.verifier_command):
            raise ValueError("verifier command entries must be non-empty strings")
        artifacts = dict(self.artifact_hashes)
        for path, digest in artifacts.items():
            _artifact_path(path)
            _hash(f"artifact hash for {path}", digest)
        object.__setattr__(self, "artifact_hashes", MappingProxyType(artifacts))

@dataclass(frozen=True)
class ReplayResult:
    task_hash: str
    public_outcome_hash: str
    status: str
    correct: bool
    score: float | None
    replayed: bool
    returncode: int
    stdout_hash: str
    stderr_hash: str
    verifier_hash: str

@dataclass(frozen=True)
class HiddenEvaluation:
    status: str
    correct: bool
    score: float | None
    replayed: bool
    verifier_hash: str
    stdout_hash: str
    stderr_hash: str
    returncode: int

@dataclass(frozen=True)
class OpenedResearchOutcome:
    format: str
    version: int
    public_outcome_hash: str
    task_hash: str
    hidden: HiddenEvaluation

    @property
    def opened_hash(self) -> str:
        return content_id(self)

def _file_hash(path: Path) -> str:
    return sha256(path.read_bytes()).hexdigest()

def replay_outcome(
    task: ResearchTaskPackage,
    outcome: ResearchOutcome,
    capsule: ReplayCapsule,
    artifact_root: Path,
    verifier_root: Path,
) -> ReplayResult:
    task_hash = seal_research_task(task)
    if capsule.task_hash != task_hash:
        raise ValueError("replay capsule task hash mismatch")
    if outcome.task_id != task.task_id or outcome.family != task.family or outcome.split != task.split:
        raise ValueError("outcome does not belong to task")
    if capsule.environment_hash != outcome.environment_hash:
        raise ValueError("replay environment hash mismatch")
    if dict(capsule.artifact_hashes) != dict(outcome.artifact_hashes):
        raise ValueError("replay capsule artifact table mismatch")
    required = set(task.artifact_contract.required_outputs)
    if set(capsule.artifact_hashes) != required:
        raise ValueError("replay capsule must bind exactly the required outputs")
    if capsule.artifact_hashes[task.artifact_contract.candidate_path] != outcome.candidate_hash:
        raise ValueError("candidate artifact hash mismatch")

    verifier = verifier_root / task.hidden_evaluator
    if not verifier.is_file() or verifier.is_symlink():
        raise ValueError("hidden verifier is missing or unsafe")
    if _file_hash(verifier) != capsule.verifier_hash:
        raise ValueError("verifier hash mismatch")

    with tempfile.TemporaryDirectory(prefix="epoch-replay-") as directory:
        clean = Path(directory)
        for relative, expected in capsule.artifact_hashes.items():
            source = artifact_root / relative
            if not source.is_file() or source.is_symlink():
                raise ValueError(f"required artifact is missing or unsafe: {relative}")
            actual = _file_hash(source)
            if actual != expected:
                raise ValueError(f"artifact hash mismatch: {relative}")
            target = clean / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(source.read_bytes())

        command = [
            str(verifier) if item == "{hidden_evaluator}" else item
            for item in capsule.verifier_command
        ]
        environment = {
            "PYTHONHASHSEED": "0",
            "LANG": "C",
            "LC_ALL": "C",
        }
        path = os.environ.get("PATH")
        if path:
            environment["PATH"] = path
        try:
            completed = subprocess.run(
                command,
                cwd=clean,
                capture_output=True,
                timeout=task.limits.wall_ms / 1000,
                check=False,
                env=environment,
            )
        except subprocess.TimeoutExpired as error:
            stdout = error.stdout or b""
            stderr = error.stderr or b""
            return ReplayResult(
                task_hash,
                outcome.outcome_hash,
                "timeout",
                False,
                None,
                False,
                -1,
                sha256(stdout).hexdigest(),
                sha256(stderr).hexdigest(),
                capsule.verifier_hash,
            )

    stdout = completed.stdout
    stderr = completed.stderr
    status = "verifier_error"
    correct = False
    score: float | None = None
    replayed = False
    if completed.returncode == 0:
        try:
            lines = [line for line in stdout.decode("utf-8").splitlines() if line.strip()]
            payload: Any = json.loads(lines[-1])
            correct = payload["correct"]
            score = payload["score"]
            if not isinstance(correct, bool):
                raise ValueError("correct must be boolean")
            _finite("hidden score", score)
            replayed = True
            status = "verified" if correct else "invalid"
        except (UnicodeDecodeError, json.JSONDecodeError, KeyError, IndexError, TypeError, ValueError):
            status = "verifier_error"
            correct = False
            score = None
            replayed = False
    return ReplayResult(
        task_hash,
        outcome.outcome_hash,
        status,
        correct,
        score,
        replayed,
        completed.returncode,
        sha256(stdout).hexdigest(),
        sha256(stderr).hexdigest(),
        capsule.verifier_hash,
    )

def open_research_outcome(
    outcome: ResearchOutcome, replay: ReplayResult
) -> OpenedResearchOutcome:
    if replay.public_outcome_hash != outcome.outcome_hash:
        raise ValueError("replay result does not bind the public outcome")
    hidden = HiddenEvaluation(
        replay.status,
        replay.correct,
        replay.score,
        replay.replayed,
        replay.verifier_hash,
        replay.stdout_hash,
        replay.stderr_hash,
        replay.returncode,
    )
    return OpenedResearchOutcome(
        "epoch-opened-research-outcome",
        1,
        outcome.outcome_hash,
        replay.task_hash,
        hidden,
    )
