"""Supervisor-owned public execution protocol for common experiments."""

from __future__ import annotations

from contextlib import AbstractContextManager
from dataclasses import dataclass
from hashlib import sha256
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import hmac
import json
import math
from pathlib import Path
import secrets
import shutil
from tempfile import TemporaryDirectory
from threading import Lock, Thread
from typing import Any, Callable, Mapping

import epoch.runtime.experiment_api_template as autoresearch_experiment_api_template
from epoch.runtime.experiment_replay import (
    CandidatePolicyError,
    CandidateReplayError,
    replay_candidate,
    replay_candidate_measured,
)
from epoch.core.canonical import canonical_json

@dataclass(frozen=True)
class PublicObservation:
    correct: bool
    score: float

    def __post_init__(self) -> None:
        if type(self.correct) is not bool:
            raise ValueError("observation correctness must be boolean")
        if isinstance(self.score, bool) or not isinstance(self.score, (int, float)):
            raise ValueError("observation score must be numeric")
        score = float(self.score)
        if not math.isfinite(score) or not 0.0 <= score <= 1.0:
            raise ValueError("observation score must lie in [0,1]")
        object.__setattr__(self, "score", score)

@dataclass(frozen=True)
class ExecutionEvent:
    ordinal: int
    phase: str
    candidate_sha256: str
    observation_sha256: str
    correct: bool
    score: float
    semantic_calls: int = 0
    transport_attempts: int = 0
    prompt_tokens: int = 0
    completion_tokens: int = 0
    elapsed_ms: int = 0
    usage_complete: bool = True

    def __post_init__(self) -> None:
        for name in (
            "semantic_calls",
            "transport_attempts",
            "prompt_tokens",
            "completion_tokens",
            "elapsed_ms",
        ):
            value = getattr(self, name)
            if not isinstance(value, int) or isinstance(value, bool) or value < 0:
                raise ValueError(f"{name} must be a non-negative integer")
        if not isinstance(self.usage_complete, bool):
            raise ValueError("usage_complete must be boolean")

@dataclass(frozen=True)
class ExperimentEndpoint:
    url: str
    token: str

    def child_environment(self) -> dict[str, str]:
        return {
            "EPOCH_PUBLIC_EVAL_URL": self.url,
            "EPOCH_PUBLIC_EVAL_TOKEN": self.token,
        }

Scorer = Callable[[tuple[Any, ...]], PublicObservation]
Checkpoint = Callable[[], Mapping[str, int | bool]]
Replayer = Callable[[Path, tuple[Any, ...]], tuple[Any, ...]]

def task_api_source() -> str:
    return Path(autoresearch_experiment_api_template.__file__).read_text(
        encoding="utf-8"
    )

class _SupervisorService(AbstractContextManager[ExperimentEndpoint]):
    def __init__(self, supervisor: "ExperimentSupervisor"):
        self.supervisor = supervisor
        self.token = secrets.token_urlsafe(32)
        outer = self

        class Handler(BaseHTTPRequestHandler):
            def do_POST(self):
                if self.path != "/evaluate":
                    self.send_error(404)
                    return
                supplied = self.headers.get("Authorization", "")
                if not hmac.compare_digest(supplied, "Bearer " + outer.token):
                    self._reply(403, {"error": {"code": "unauthorized"}})
                    return
                try:
                    length = int(self.headers.get("Content-Length", "0"))
                except ValueError:
                    self._reply(400, {"error": {"code": "invalid_length"}})
                    return
                if not 0 < length <= 1024 * 1024:
                    self._reply(400, {"error": {"code": "invalid_length"}})
                    return
                try:
                    payload = json.loads(self.rfile.read(length))
                except (UnicodeDecodeError, json.JSONDecodeError):
                    self._reply(400, {"error": {"code": "invalid_json"}})
                    return
                if not isinstance(payload, dict) or set(payload) != {"candidate"}:
                    self._reply(400, {"error": {"code": "invalid_request"}})
                    return
                try:
                    observation = outer.supervisor.evaluate(Path(payload["candidate"]))
                except (CandidatePolicyError, CandidateReplayError, ValueError, RuntimeError) as error:
                    self._reply(
                        422,
                        {"error": {"code": type(error).__name__}},
                    )
                    return
                self._reply(
                    200,
                    {"correct": observation.correct, "score": observation.score},
                )

            def _reply(self, status: int, payload: dict[str, Any]) -> None:
                body = json.dumps(
                    payload, sort_keys=True, separators=(",", ":")
                ).encode("utf-8")
                self.send_response(status)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(body)))
                try:
                    self.end_headers()
                    self.wfile.write(body)
                except (BrokenPipeError, ConnectionResetError, OSError):
                    pass

            def log_message(self, format, *args):
                return

        self.server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        self.thread = Thread(target=self.server.serve_forever, daemon=True)

    def __enter__(self) -> ExperimentEndpoint:
        self.thread.start()
        host, port = self.server.server_address
        return ExperimentEndpoint(f"http://{host}:{port}/evaluate", self.token)

    def __exit__(self, exc_type, exc_value, traceback) -> None:
        self.server.shutdown()
        self.server.server_close()
        self.thread.join(timeout=2)

class ExperimentSupervisor:
    """Independently replay candidates and retain the authoritative event log."""

    def __init__(
        self,
        workspace: Path,
        *,
        instances: tuple[Any, ...],
        scorer: Scorer,
        cap: int,
        solution_name: str = "solve",
        checkpoint: Checkpoint | None = None,
        replayer: Replayer | None = None,
    ):
        workspace = Path(workspace).resolve()
        if not workspace.is_dir():
            raise ValueError("supervisor workspace must be a directory")
        if not instances:
            raise ValueError("supervisor instances must not be empty")
        if not callable(scorer):
            raise ValueError("supervisor scorer must be callable")
        if not isinstance(cap, int) or isinstance(cap, bool) or cap <= 0:
            raise ValueError("supervisor cap must be positive")
        if not solution_name.isidentifier():
            raise ValueError("solution name must be an identifier")
        if checkpoint is not None and not callable(checkpoint):
            raise ValueError("checkpoint provider must be callable")
        if replayer is not None and not callable(replayer):
            raise ValueError("replayer must be callable")
        self.workspace = workspace
        self.instances = tuple(instances)
        self.scorer = scorer
        self.cap = cap
        self.solution_name = solution_name
        self.checkpoint = checkpoint
        self.replayer = replay_candidate if replayer is None else replayer
        self._phase = "initial"
        self._events: list[ExecutionEvent] = []
        self._lock = Lock()
        self._evaluation_lock = Lock()

    @property
    def events(self) -> tuple[ExecutionEvent, ...]:
        with self._lock:
            return tuple(self._events)

    def mark_search(self) -> None:
        with self._lock:
            self._phase = "search"

    def serve(self) -> _SupervisorService:
        return _SupervisorService(self)

    def _candidate(self, path: Path) -> Path:
        if not isinstance(path, Path):
            raise ValueError("candidate path must be a path")
        candidate = path.resolve()
        try:
            candidate.relative_to(self.workspace)
        except ValueError as error:
            raise ValueError("candidate is outside the public workspace") from error
        if candidate.name != "experiment.py":
            raise ValueError("candidate must be named experiment.py")
        if not candidate.is_file() or candidate.is_symlink():
            raise ValueError("candidate must be a regular file")
        return candidate

    def evaluate(self, path: Path) -> PublicObservation:
        with self._evaluation_lock:
            candidate = self._candidate(path)
            source = candidate.read_bytes()
            digest = sha256(source).hexdigest()
            with self._lock:
                if len(self._events) >= self.cap:
                    raise RuntimeError("public execution budget exceeded")
                phase = self._phase
                ordinal = len(self._events) + 1
            api = candidate.parent / "epoch_task_api.py"
            if not api.is_file():
                api = self.workspace / "epoch_task_api.py"
            if not api.is_file() or api.is_symlink():
                raise ValueError("immutable task API is unavailable")
            with TemporaryDirectory(prefix="epoch-common-public-") as directory:
                clean = Path(directory)
                replay_path = clean / "experiment.py"
                replay_path.write_bytes(source)
                shutil.copyfile(api, clean / "epoch_task_api.py")
                outputs = self.replayer(replay_path, self.instances)
            observation = self.scorer(outputs)
            if not isinstance(observation, PublicObservation):
                raise ValueError("supervisor scorer returned an invalid observation")
            observation_hash = sha256(
                canonical_json(
                    {"correct": observation.correct, "score": observation.score}
                ).encode("utf-8")
            ).hexdigest()
            checkpoint = dict(self.checkpoint()) if self.checkpoint is not None else {}
            event = ExecutionEvent(
                ordinal,
                phase,
                digest,
                observation_hash,
                observation.correct,
                observation.score,
                checkpoint.get("semantic_calls", 0),
                checkpoint.get("transport_attempts", 0),
                checkpoint.get("prompt_tokens", 0),
                checkpoint.get("completion_tokens", 0),
                checkpoint.get("elapsed_ms", 0),
                checkpoint.get("usage_complete", True),
            )
            with self._lock:
                if self._events:
                    previous = self._events[-1]
                    for name in (
                        "semantic_calls",
                        "transport_attempts",
                        "prompt_tokens",
                        "completion_tokens",
                        "elapsed_ms",
                    ):
                        if getattr(event, name) < getattr(previous, name):
                            raise ValueError("trajectory checkpoint resources decreased")
                self._events.append(event)
            return observation

    def write_ledger(self, path: Path) -> None:
        lines = [canonical_json(event) for event in self.events]
        Path(path).write_text("\n".join(lines) + ("\n" if lines else ""), encoding="utf-8")
