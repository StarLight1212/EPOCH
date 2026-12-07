"""Commitment-bound hidden replay and confirmation unlocks."""

from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from epoch.benchmarks.experiment_benchmark import (
    load_experiment_data,
    public_instances,
    score_experiment,
)
from epoch.runtime.experiment_protocol import (
    CandidatePolicyError,
    CandidateReplayError,
    replay_candidate,
    replay_candidate_measured,
    task_api_source,
)
from epoch.control.task import ResearchTaskPackage, seal_research_task
from epoch.core.canonical import content_id

@dataclass(frozen=True)
class HiddenReplayResult:
    format: str
    version: int
    task_hash: str
    candidate_sha256: str
    holdout_sha256: str
    item_count: int
    input_hash: str
    replay_hashes: tuple[str, str]
    correct: bool
    score: float
    replayed: bool

    @property
    def result_hash(self) -> str:
        return content_id(self)

@dataclass(frozen=True)
class HiddenReplayFailure:
    format: str
    version: int
    task_hash: str
    candidate_sha256: str
    holdout_sha256: str
    item_count: int
    input_hash: str
    replay_hashes: tuple[str, ...]
    correct: bool
    score: float
    replayed: bool
    error_class: str
    failure_stage: str

def _sha_file(path: Path) -> str:
    return sha256(path.read_bytes()).hexdigest()

def replay_hidden_candidate(
    task: ResearchTaskPackage,
    candidate: Path,
    task_api: Path,
    holdout: Path,
) -> HiddenReplayResult | HiddenReplayFailure:
    """Replay instances only; score against private records in this parent."""
    candidate = Path(candidate)
    task_api = Path(task_api)
    holdout = Path(holdout)
    for label, path in (("candidate", candidate), ("task API", task_api), ("holdout", holdout)):
        if not path.is_file() or path.is_symlink():
            raise ValueError(f"{label} must be a regular file")
    if _sha_file(holdout) != task.holdout.digest:
        raise ValueError("holdout commitment mismatch")
    if _sha_file(task_api) != sha256(task_api_source().encode("utf-8")).hexdigest():
        raise ValueError("task API does not match the immutable common protocol")
    data = load_experiment_data(holdout)
    if (
        data["split"] != "hidden"
        or data["task_id"] != task.task_id
        or data["family"] != task.family
        or len(data["records"]) != task.holdout.item_count
    ):
        raise ValueError("holdout payload does not match its task commitment")
    instances = public_instances(data)
    measured_replay = data["metric"] == "algotune_speedup"
    replay_python = task.metadata.get("replay_python")
    if measured_replay and not isinstance(replay_python, str):
        raise ValueError("measured task requires a replay Python binding")

    def replay(path: Path):
        if measured_replay:
            return replay_candidate_measured(
                path,
                instances,
                timeout_seconds=float(task.metadata.get("replay_timeout_seconds", 600)),
                warmups=task.metadata.get("replay_warmups", 1),
                repetitions=task.metadata.get("replay_repetitions", 3),
                python_executable=Path(replay_python),
            )
        return replay_candidate(path, instances)
    task_hash = seal_research_task(task)
    candidate_sha256 = _sha_file(candidate)
    input_hash = content_id(instances)

    def failed(error: Exception, stage: str, hashes: tuple[str, ...] = ()) -> HiddenReplayFailure:
        return HiddenReplayFailure(
            "epoch-common-experiment-hidden-replay",
            1,
            task_hash,
            candidate_sha256,
            task.holdout.digest,
            len(instances),
            input_hash,
            hashes,
            False,
            0.0,
            False,
            type(error).__name__,
            stage,
        )

    with TemporaryDirectory(prefix="epoch-common-confirmation-") as directory:
        clean = Path(directory)
        clean_candidate = clean / "experiment.py"
        clean_api = clean / "epoch_task_api.py"
        shutil.copyfile(candidate, clean_candidate)
        shutil.copyfile(task_api, clean_api)
        try:
            first = replay(clean_candidate)
        except (CandidatePolicyError, CandidateReplayError) as error:
            return failed(error, "first_replay")
        first_payloads = tuple(row["result"] for row in first) if measured_replay else first
        first_hash = content_id(first_payloads)
        try:
            second = replay(clean_candidate)
        except (CandidatePolicyError, CandidateReplayError) as error:
            return failed(error, "second_replay", (first_hash,))
    second_payloads = tuple(row["result"] for row in second) if measured_replay else second
    second_hash = content_id(second_payloads)
    first_observation = score_experiment(data, first)
    second_observation = score_experiment(data, second)
    replayed = first_hash == second_hash and (
        first_observation.correct and second_observation.correct
        if measured_replay
        else first_observation == second_observation
    )
    replay_score = (
        (first_observation.score + second_observation.score) / 2.0
        if measured_replay and replayed
        else first_observation.score if replayed else 0.0
    )
    return HiddenReplayResult(
        "epoch-common-experiment-hidden-replay",
        1,
        task_hash,
        candidate_sha256,
        task.holdout.digest,
        len(instances),
        input_hash,
        (first_hash, second_hash),
        first_observation.correct if replayed else False,
        replay_score,
        replayed,
    )
