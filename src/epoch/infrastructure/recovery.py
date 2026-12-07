"""Classify and preserve interrupted common-experiment cells."""

from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
import json
import os
from pathlib import Path

from epoch.control.cli import (
    load_bound_cell_result,
    verify_common_public_cell_artifacts,
)
from epoch.infrastructure.journal import JournalCorruption, TransportJournal
from epoch.core.canonical import canonical_json, content_id

@dataclass(frozen=True)
class PreRecoveryTerminalizationPolicy:
    format: str
    version: int
    status: int
    synthetic_reason: str
    cooldown_seconds: int

    def __post_init__(self) -> None:
        if (
            self.format != "epoch-pre-recovery-terminalization-policy"
            or self.version != 1
            or self.status != 503
            or self.synthetic_reason != "interrupted_before_response"
            or not isinstance(self.cooldown_seconds, int)
            or isinstance(self.cooldown_seconds, bool)
            or self.cooldown_seconds <= 0
        ):
            raise ValueError("pre-recovery terminalization policy is invalid")

    @property
    def policy_hash(self) -> str:
        return content_id(self)

PRE_RECOVERY_TERMINALIZATION_POLICY = PreRecoveryTerminalizationPolicy(
    "epoch-pre-recovery-terminalization-policy",
    1,
    503,
    "interrupted_before_response",
    30,
)

@dataclass(frozen=True)
class CellRecoveryState:
    kind: str
    attempt: int
    reason: str | None

    def __post_init__(self) -> None:
        if self.kind not in {"sealed", "fresh", "recoverable", "invalid"}:
            raise ValueError("unknown cell recovery state")
        if (
            not isinstance(self.attempt, int)
            or isinstance(self.attempt, bool)
            or self.attempt <= 0
        ):
            raise ValueError("cell recovery attempt must be positive")
        if self.reason is not None and (
            not isinstance(self.reason, str)
            or not self.reason
            or not self.reason.replace("_", "").isalnum()
        ):
            raise ValueError("cell recovery reason is invalid")

def _fsync_directory(path: Path) -> None:
    descriptor = os.open(path, os.O_RDONLY)
    try:
        os.fsync(descriptor)
    finally:
        os.close(descriptor)

def _write_atomic(path: Path, payload: dict) -> None:
    encoded = (canonical_json(payload) + "\n").encode("utf-8")
    temporary = path.with_name(f".{path.name}.{os.getpid()}.tmp")
    descriptor = os.open(
        temporary,
        os.O_CREAT | os.O_EXCL | os.O_WRONLY,
        0o600,
    )
    try:
        written = os.write(descriptor, encoded)
        if written != len(encoded):
            raise OSError("short recovery seal write")
        os.fsync(descriptor)
    finally:
        os.close(descriptor)
    os.replace(temporary, path)
    _fsync_directory(path.parent)

def _workspace_files(workspace: Path) -> tuple[dict, ...]:
    if not workspace.is_dir() or workspace.is_symlink():
        raise ValueError("partial workspace must be a regular directory")
    records: list[dict] = []
    for path in sorted(workspace.rglob("*")):
        if path.is_symlink():
            raise ValueError("partial workspace contains a symlink")
        if path.is_dir():
            continue
        if not path.is_file():
            raise ValueError("partial workspace contains a non-regular file")
        body = path.read_bytes()
        records.append(
            {
                "path": path.relative_to(workspace).as_posix(),
                "bytes": len(body),
                "sha256": sha256(body).hexdigest(),
            }
        )
    return tuple(records)

def archive_partial_workspace(cell_root: Path, *, attempt: int) -> dict:
    """Move an interrupted workspace under immutable attempt evidence."""
    if (
        not isinstance(attempt, int)
        or isinstance(attempt, bool)
        or attempt <= 0
    ):
        raise ValueError("recovery attempt must be positive")
    cell_root = Path(cell_root)
    workspace = cell_root / "workspace"
    files = _workspace_files(workspace)
    attempt_root = cell_root / "attempts" / str(attempt)
    if attempt_root.exists():
        raise ValueError("recovery attempt already exists")
    attempt_root.parent.mkdir(parents=True, exist_ok=True)
    attempt_root.mkdir()
    archived_workspace = attempt_root / "workspace"
    os.replace(workspace, archived_workspace)
    _fsync_directory(cell_root)
    _fsync_directory(attempt_root)
    seal = json.loads(canonical_json({
        "format": "epoch-partial-workspace-seal",
        "version": 1,
        "attempt": attempt,
        "files": files,
        "workspace_hash": content_id(files),
    }))
    _write_atomic(attempt_root / "partial-workspace-seal.json", seal)
    return seal

def _next_attempt(cell_root: Path) -> int:
    attempts = cell_root / "attempts"
    if not attempts.exists():
        return 1
    if not attempts.is_dir() or attempts.is_symlink():
        raise JournalCorruption("recovery attempts root is invalid")
    values: list[int] = []
    for path in attempts.iterdir():
        if not path.is_dir() or path.is_symlink() or not path.name.isdigit():
            raise JournalCorruption("recovery attempt directory is invalid")
        value = int(path.name)
        seal_path = path / "partial-workspace-seal.json"
        if value <= 0 or not seal_path.is_file() or seal_path.is_symlink():
            raise JournalCorruption("recovery attempt is not sealed")
        try:
            seal = json.loads(seal_path.read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError, json.JSONDecodeError) as error:
            raise JournalCorruption("recovery attempt seal is unreadable") from error
        if (
            not isinstance(seal, dict)
            or seal.get("format") != "epoch-partial-workspace-seal"
            or seal.get("version") != 1
            or seal.get("attempt") != value
        ):
            raise JournalCorruption("recovery attempt seal identity is invalid")
        values.append(value)
    if values and sorted(values) != list(range(1, max(values) + 1)):
        raise JournalCorruption("recovery attempt sequence is not contiguous")
    return (max(values) + 1) if values else 1

def _validate_journal_identity(
    cell_root: Path, cell_id: str
) -> TransportJournal:
    journal_path = cell_root / "transport-journal.jsonl"
    if not journal_path.is_file() or journal_path.is_symlink():
        raise JournalCorruption("transport journal is missing")
    try:
        first_line = journal_path.read_text(encoding="utf-8").splitlines()[0]
        first = json.loads(first_line)
    except (OSError, UnicodeDecodeError, json.JSONDecodeError, IndexError) as error:
        raise JournalCorruption("transport journal has no reservation") from error
    if (
        not isinstance(first, dict)
        or first.get("kind") != "attempt_reserved"
        or first.get("cell_id") != cell_id
        or not isinstance(first.get("schedule_hash"), str)
    ):
        raise JournalCorruption("transport journal identity differs from cell")
    journal = TransportJournal(
        journal_path,
        cell_root / "transport-responses",
        schedule_hash=first["schedule_hash"],
        cell_id=cell_id,
    )
    journal.validate()
    return journal

def terminalize_recoverable_transport(
    cell_root: Path,
    cell_id: str,
    *,
    transport_cap: int | None = None,
) -> dict:
    """Close crash-orphaned attempts before any recovery process starts."""
    if transport_cap is not None and (
        not isinstance(transport_cap, int)
        or isinstance(transport_cap, bool)
        or transport_cap <= 0
    ):
        raise ValueError("recovery transport cap must be positive")
    cell_root = Path(cell_root)
    journal = _validate_journal_identity(cell_root, cell_id)
    created = journal.terminalize_interrupted()
    accounting = journal.accounting_summary()
    epoch_accounting = journal.epoch_accounting_summary()
    if (
        accounting["unfinished"] != 0
        or accounting["reservations"] != accounting["completions"]
        or epoch_accounting["unfinished"] != 0
        or epoch_accounting["reservations"] != epoch_accounting["completions"]
        or (
            transport_cap is not None
            and epoch_accounting["reservations"] > transport_cap
        )
    ):
        raise JournalCorruption("pre-recovery transport accounting is invalid")
    journal_path = cell_root / "transport-journal.jsonl"
    return json.loads(
        canonical_json(
            {
                "format": "epoch-pre-recovery-terminalization",
                "version": 1,
                "cell_id": cell_id,
                "policy_hash": PRE_RECOVERY_TERMINALIZATION_POLICY.policy_hash,
                "created_completions": len(created),
                "created_reservation_sequences": tuple(
                    event["reservation_sequence"] for event in created
                ),
                "accounting": accounting,
                "epoch_accounting": epoch_accounting,
                "journal_sha256": sha256(journal_path.read_bytes()).hexdigest(),
            }
        )
    )

def begin_recoverable_retry_epoch(
    cell_root: Path,
    cell_id: str,
    *,
    recovery_attempt: int,
    reason: str,
) -> dict:
    """Idempotently open a fresh API retry epoch without changing method state."""
    cell_root = Path(cell_root)
    journal = _validate_journal_identity(cell_root, cell_id)
    retry_epoch = journal.begin_retry_epoch(
        recovery_attempt=recovery_attempt,
        reason=reason,
    )
    journal_path = cell_root / "transport-journal.jsonl"
    return json.loads(
        canonical_json(
            {
                "format": "epoch-recoverable-retry-epoch",
                "version": 1,
                "cell_id": cell_id,
                "policy_hash": PRE_RECOVERY_TERMINALIZATION_POLICY.policy_hash,
                "recovery_attempt": recovery_attempt,
                "retry_epoch": retry_epoch,
                "accounting": journal.accounting_summary(),
                "epoch_accounting": journal.epoch_accounting_summary(),
                "journal_sha256": sha256(journal_path.read_bytes()).hexdigest(),
            }
        )
    )

def classify_cell(cell_root: Path, cell) -> CellRecoveryState:
    """Classify one cell without deleting or replacing any evidence."""
    cell_root = Path(cell_root)
    if not cell_root.exists():
        return CellRecoveryState("fresh", 1, None)
    if not cell_root.is_dir() or cell_root.is_symlink():
        return CellRecoveryState("invalid", 1, "InvalidCellRoot")
    if not any(cell_root.iterdir()):
        return CellRecoveryState("fresh", 1, None)

    result_path = cell_root / "public-cell-result.json"
    seal_path = cell_root / "cell-public-artifact-seal.json"
    if result_path.exists() or seal_path.exists():
        if not result_path.is_file() or not seal_path.is_file():
            return CellRecoveryState("invalid", 1, "IncompletePublicSeal")
        try:
            result = load_bound_cell_result(result_path, cell)
            verify_common_public_cell_artifacts(cell_root, result)
        except Exception:
            return CellRecoveryState("invalid", 1, "InvalidPublicSeal")
        return CellRecoveryState("sealed", 1, None)

    try:
        attempt = _next_attempt(cell_root)
    except JournalCorruption:
        return CellRecoveryState("invalid", 1, "InvalidAttemptArchive")
    journal_path = cell_root / "transport-journal.jsonl"
    if not journal_path.exists():
        return CellRecoveryState("invalid", attempt, "MissingTransportJournal")
    try:
        _validate_journal_identity(cell_root, cell.cell_id)
    except JournalCorruption:
        return CellRecoveryState("invalid", attempt, "InvalidTransportJournal")
    return CellRecoveryState("recoverable", attempt, None)
