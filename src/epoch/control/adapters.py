"""Information-equivalent adapters that preserve native baseline search logic."""

from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path, PurePosixPath
import re
import sys
from types import MappingProxyType
from typing import Any, Mapping

from epoch.control.task import ResearchTaskPackage, seal_research_task
from epoch.core.canonical import canonical_json, content_id

PAPER_BASELINE_METHODS = {
    "ai-scientist-v1",
    "ai-scientist-v2",
    "openevolve",
    "adaevolve",
}
PAPER_ALL_METHODS = {"epoch", *PAPER_BASELINE_METHODS}
ENVIRONMENT_NAMES = (
    "OPENAI_API_KEY",
    "OPENAI_BASE_URL",
    "OPENAI_API_BASE",
    "EPOCH_MODEL",
)
BASELINE_PYTHON = ".tools/baselines/.venv/bin/python"
_COMMIT = re.compile(r"^[0-9a-f]{40}$")
_SHA256 = re.compile(r"^[0-9a-f]{64}$")

def _safe_relative(value: str) -> None:
    if not isinstance(value, str) or not value or "\\" in value:
        raise ValueError("entrypoint and patch paths must be safe and relative")
    path = PurePosixPath(value)
    if path.is_absolute() or any(part in {"", ".", ".."} for part in path.parts):
        raise ValueError("entrypoint and patch paths must be safe and relative")

@dataclass(frozen=True)
class PatchLock:
    path: str
    sha256: str

    def __post_init__(self) -> None:
        _safe_relative(self.path)
        if _SHA256.fullmatch(self.sha256) is None:
            raise ValueError("patch sha256 must be a lowercase SHA-256")

@dataclass(frozen=True)
class MethodLock:
    method: str
    repository: str
    commit: str
    entrypoint: str
    license: str
    patches: tuple[PatchLock, ...]

    def __post_init__(self) -> None:
        if self.method not in PAPER_BASELINE_METHODS:
            raise ValueError(
                "baseline methods are restricted to official "
                f"AI-Scientist v1/v2, OpenEvolve, and AdaEvolve; got {self.method}"
            )
        if not self.repository.startswith("https://github.com/") or not self.repository.endswith(".git"):
            raise ValueError("baseline repository must be an official HTTPS GitHub URL")
        if _COMMIT.fullmatch(self.commit) is None:
            raise ValueError("baseline commit must be a 40-character lowercase hash")
        _safe_relative(self.entrypoint)
        if not self.entrypoint.endswith(".py"):
            raise ValueError("baseline entrypoint must be a Python file")
        if not isinstance(self.license, str) or not self.license:
            raise ValueError("baseline license must not be empty")

@dataclass(frozen=True)
class PaperBaselineLock:
    format: str
    version: int
    as_of: str
    methods: Mapping[str, MethodLock]

    def __post_init__(self) -> None:
        if self.format != "epoch-paper-baseline-lock" or self.version != 2:
            raise ValueError("expected epoch-paper-baseline-lock version 2")
        methods = dict(self.methods)
        if set(methods) != PAPER_BASELINE_METHODS:
            raise ValueError(
                "paper baseline methods must be exactly AI-Scientist v1/v2, "
                "OpenEvolve, and AdaEvolve"
            )
        object.__setattr__(self, "methods", MappingProxyType(methods))

    @property
    def lock_hash(self) -> str:
        return content_id(self)

@dataclass(frozen=True)
class MethodWorkspaceView:
    method: str
    task_hash: str
    public_payload_hash: str
    public_payload: Mapping[str, Any]

    @classmethod
    def create(
        cls,
        method: str,
        task: ResearchTaskPackage,
        public_payload: Mapping[str, Any],
    ) -> "MethodWorkspaceView":
        if method not in PAPER_ALL_METHODS:
            raise ValueError(f"unknown research method: {method}")
        payload = dict(public_payload)
        encoded = canonical_json(payload)
        if "hidden_evaluator" in encoded or task.hidden_evaluator in encoded:
            raise ValueError("public method view exposes hidden evaluator information")
        return cls(method, seal_research_task(task), content_id(payload), MappingProxyType(payload))

@dataclass(frozen=True)
class AdapterExecutionPlan:
    method: str
    upstream_commit: str
    command: tuple[str, ...]
    environment_names: tuple[str, ...]
    public_payload_hash: str
    native_layout: Mapping[str, str]

    def __post_init__(self) -> None:
        if self.method not in PAPER_ALL_METHODS or not self.command:
            raise ValueError("invalid adapter execution plan")
        if any(not isinstance(item, str) or not item for item in self.command):
            raise ValueError("adapter command entries must be non-empty strings")
        if tuple(self.environment_names) != ENVIRONMENT_NAMES:
            raise ValueError("adapter environment boundary changed")
        layout = dict(self.native_layout)
        canonical_json(layout)
        object.__setattr__(self, "native_layout", MappingProxyType(layout))

class ResearchMethodAdapter:
    method: str

    def workspace_view(self, task: ResearchTaskPackage) -> MethodWorkspaceView:
        return MethodWorkspaceView.create(self.method, task, task.agent_view())

    def execution_plan(
        self, task: ResearchTaskPackage, task_path: str, outcome_path: str
    ) -> AdapterExecutionPlan:
        raise NotImplementedError

class EpochAdapter(ResearchMethodAdapter):
    method = "epoch"

    def execution_plan(self, task, task_path, outcome_path):
        view = self.workspace_view(task)
        return AdapterExecutionPlan(
            self.method,
            "worktree",
            (
                sys.executable,
                "-m",
                "epoch.runtime.worker",
                "--task",
                "task.json",
                "--output",
                "public-worker-result.json",
            ),
            ENVIRONMENT_NAMES,
            view.public_payload_hash,
            {"workspace": ".", "candidate": task.artifact_contract.candidate_path},
        )

class LockedBaselineAdapter(ResearchMethodAdapter):
    def __init__(self, lock: MethodLock):
        self.lock = lock
        self.method = lock.method

    @property
    def source_root(self) -> str:
        return f".tools/baselines/{self.method}"

    @property
    def entrypoint(self) -> str:
        return f"{self.source_root}/{self.lock.entrypoint}"

class OpenEvolveAdapter(LockedBaselineAdapter):
    def execution_plan(self, task, task_path, outcome_path):
        view = self.workspace_view(task)
        return AdapterExecutionPlan(
            self.method,
            self.lock.commit,
            (
                BASELINE_PYTHON,
                "integrations/openevolve/run_neutral.py",
                "--workspace",
                ".",
                "--upstream",
                self.source_root,
            ),
            ENVIRONMENT_NAMES,
            view.public_payload_hash,
            {
                "task": task_path,
                "outcome": outcome_path,
                "config": "native/openevolve.yaml",
            },
        )

class AdaEvolveAdapter(LockedBaselineAdapter):
    @property
    def source_root(self) -> str:
        return ".tools/baselines/skydiscover"

    def execution_plan(self, task, task_path, outcome_path):
        view = self.workspace_view(task)
        return AdapterExecutionPlan(
            self.method,
            self.lock.commit,
            (
                BASELINE_PYTHON,
                "integrations/adaevolve/run_neutral.py",
                "--workspace",
                ".",
                "--upstream",
                self.source_root,
            ),
            ENVIRONMENT_NAMES,
            view.public_payload_hash,
            {
                "task": task_path,
                "outcome": outcome_path,
                "config": "native/adaevolve.yaml",
            },
        )

class AIScientistV1Adapter(LockedBaselineAdapter):
    def execution_plan(self, task, task_path, outcome_path):
        view = self.workspace_view(task)
        return AdapterExecutionPlan(
            self.method,
            self.lock.commit,
            (
                BASELINE_PYTHON,
                "integrations/ai-scientist-v1/run_neutral.py",
                "--workspace",
                ".",
                "--upstream",
                self.source_root,
            ),
            ENVIRONMENT_NAMES,
            view.public_payload_hash,
            {
                "task": task_path,
                "outcome": outcome_path,
                "template": "templates/epoch-neutral",
            },
        )

class AIScientistV2Adapter(LockedBaselineAdapter):
    def execution_plan(self, task, task_path, outcome_path):
        view = self.workspace_view(task)
        return AdapterExecutionPlan(
            self.method,
            self.lock.commit,
            (
                BASELINE_PYTHON,
                "integrations/ai-scientist-v2/run_neutral.py",
                "--workspace",
                ".",
                "--upstream",
                self.source_root,
            ),
            ENVIRONMENT_NAMES,
            view.public_payload_hash,
            {
                "task": task_path,
                "outcome": outcome_path,
                "idea": "native/epoch-neutral-idea.json",
                "config": "bfts_config.yaml",
            },
        )

def build_paper_adapters(
    lock: PaperBaselineLock,
) -> tuple[ResearchMethodAdapter, ...]:
    return (
        EpochAdapter(),
        AIScientistV1Adapter(lock.methods["ai-scientist-v1"]),
        AIScientistV2Adapter(lock.methods["ai-scientist-v2"]),
        OpenEvolveAdapter(lock.methods["openevolve"]),
        AdaEvolveAdapter(lock.methods["adaevolve"]),
    )

def assert_paper_adapter_equivalence(
    views: tuple[MethodWorkspaceView, ...],
) -> None:
    if {view.method for view in views} != PAPER_ALL_METHODS or len(views) != len(
        PAPER_ALL_METHODS
    ):
        raise ValueError("paper adapter information boundary requires exactly five methods")
    task_hashes = {view.task_hash for view in views}
    payloads = {canonical_json(view.public_payload) for view in views}
    hashes = {view.public_payload_hash for view in views}
    if len(task_hashes) != 1 or len(payloads) != 1 or len(hashes) != 1:
        raise ValueError("paper adapter information boundary differs across methods")

def load_paper_baseline_lock(
    path: Path, *, repository_root: Path | None = None
) -> PaperBaselineLock:
    repository_root = (
        Path.cwd() if repository_root is None else Path(repository_root).resolve()
    )
    try:
        payload = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as error:
        raise ValueError(f"invalid paper baseline lock: {error}") from error
    if set(payload) != {"format", "version", "as_of", "methods"}:
        raise ValueError("paper baseline lock has missing or unknown fields")
    raw_methods = payload["methods"]
    if not isinstance(raw_methods, list):
        raise ValueError("paper baseline lock methods must be a list")
    methods: dict[str, MethodLock] = {}
    for raw in raw_methods:
        if not isinstance(raw, dict) or set(raw) != {
            "method",
            "repository",
            "commit",
            "entrypoint",
            "license",
            "patches",
        }:
            raise ValueError("paper baseline method lock has missing or unknown fields")
        patches = tuple(PatchLock(**patch) for patch in raw["patches"])
        method = MethodLock(**{**raw, "patches": patches})
        if method.method in methods:
            raise ValueError(f"duplicate paper baseline method: {method.method}")
        methods[method.method] = method
    lock = PaperBaselineLock(
        payload["format"], payload["version"], payload["as_of"], methods
    )
    for method in lock.methods.values():
        for patch in method.patches:
            patch_path = repository_root / patch.path
            if not patch_path.is_file():
                raise ValueError(f"locked paper patch is missing: {patch.path}")
            actual = sha256(patch_path.read_bytes()).hexdigest()
            if actual != patch.sha256:
                raise ValueError(f"locked paper patch hash mismatch: {patch.path}")
    return lock
