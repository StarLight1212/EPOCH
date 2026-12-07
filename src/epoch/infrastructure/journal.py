"""Crash-safe, secret-free accounting for upstream transport attempts."""

from __future__ import annotations

from hashlib import sha256
import json
import os
from pathlib import Path
from threading import RLock
import time
from typing import Callable

from epoch.infrastructure.upstream import ProxyTransportResponse
from epoch.core.canonical import canonical_json

class JournalCorruption(ValueError):
    """Raised when persisted transport evidence is incomplete or inconsistent."""

class ReplayDivergence(ValueError):
    """Raised when a restarted method does not reproduce its recorded request."""

def _is_sha256(value: object) -> bool:
    return (
        isinstance(value, str)
        and len(value) == 64
        and all(character in "0123456789abcdef" for character in value)
    )

def _fsync_directory(path: Path) -> None:
    descriptor = os.open(path, os.O_RDONLY)
    try:
        os.fsync(descriptor)
    finally:
        os.close(descriptor)

class TransportJournal:
    """Append and replay one cell's upstream transport evidence."""

    def __init__(
        self,
        path: Path,
        response_root: Path,
        *,
        schedule_hash: str,
        cell_id: str,
        clock: Callable[[], float] = time.monotonic,
    ):
        if not _is_sha256(schedule_hash) or not _is_sha256(cell_id):
            raise ValueError("transport journal identity must be SHA-256")
        self.path = Path(path)
        self.response_root = Path(response_root)
        self.schedule_hash = schedule_hash
        self.cell_id = cell_id
        self._clock = clock
        self._lock = RLock()
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self.response_root.mkdir(parents=True, exist_ok=True)
        self._events = self._read_and_validate()

    @staticmethod
    def _request_hash(request: dict) -> str:
        if not isinstance(request, dict):
            raise ValueError("journal request must be an object")
        return sha256(canonical_json(request).encode("utf-8")).hexdigest()

    def _read_lines(self) -> list[dict]:
        if not self.path.exists():
            return []
        if not self.path.is_file() or self.path.is_symlink():
            raise JournalCorruption("transport journal must be a regular file")
        events: list[dict] = []
        try:
            with self.path.open("r", encoding="utf-8") as handle:
                for line_number, line in enumerate(handle, start=1):
                    if not line.endswith("\n"):
                        raise JournalCorruption(
                            f"transport journal line {line_number} is not terminated"
                        )
                    event = json.loads(line)
                    if not isinstance(event, dict):
                        raise JournalCorruption(
                            f"transport journal line {line_number} is not an object"
                        )
                    events.append(event)
        except (OSError, UnicodeDecodeError, json.JSONDecodeError) as error:
            raise JournalCorruption("transport journal is unreadable") from error
        return events

    def _read_and_validate(self) -> list[dict]:
        events = self._read_lines()
        reservations: dict[int, dict] = {}
        completions: set[int] = set()
        identities: set[tuple[int, int, int]] = set()
        recovery_attempts: set[int] = set()
        current_retry_epoch = 1
        for expected_sequence, event in enumerate(events, start=1):
            if event.get("sequence") != expected_sequence:
                raise JournalCorruption("transport journal sequence is not contiguous")
            kind = event.get("kind")
            if kind == "attempt_reserved":
                retry_epoch = event.get("retry_epoch", 1)
                required = {
                    "retry_epoch": retry_epoch,
                    "request_ordinal": event.get("request_ordinal"),
                    "attempt_ordinal": event.get("attempt_ordinal"),
                    "credential_slot": event.get("credential_slot"),
                    "max_output_tokens": event.get("max_output_tokens"),
                }
                if any(
                    not isinstance(value, int)
                    or isinstance(value, bool)
                    or value <= 0
                    for value in required.values()
                ):
                    raise JournalCorruption("transport reservation ordinals are invalid")
                if (
                    retry_epoch != current_retry_epoch
                    or event.get("schedule_hash") != self.schedule_hash
                    or event.get("cell_id") != self.cell_id
                    or not _is_sha256(event.get("request_hash"))
                    or not isinstance(event.get("model"), str)
                    or not event["model"]
                ):
                    raise JournalCorruption("transport reservation identity is invalid")
                identity = (
                    retry_epoch,
                    event["request_ordinal"],
                    event["attempt_ordinal"],
                )
                if identity in identities:
                    raise JournalCorruption("transport reservation is duplicated")
                identities.add(identity)
                reservations[expected_sequence] = event
            elif kind == "attempt_completed":
                reservation_sequence = event.get("reservation_sequence")
                if (
                    not isinstance(reservation_sequence, int)
                    or isinstance(reservation_sequence, bool)
                    or reservation_sequence not in reservations
                    or reservation_sequence in completions
                ):
                    raise JournalCorruption("transport completion reservation is invalid")
                status = event.get("status")
                if (
                    not isinstance(status, int)
                    or isinstance(status, bool)
                    or not 100 <= status <= 599
                    or not _is_sha256(event.get("response_hash"))
                    or not isinstance(event.get("response_bytes"), int)
                    or isinstance(event.get("response_bytes"), bool)
                    or event["response_bytes"] < 0
                    or not isinstance(event.get("duration_ms"), int)
                    or isinstance(event.get("duration_ms"), bool)
                    or event["duration_ms"] < 0
                ):
                    raise JournalCorruption("transport completion payload is invalid")
                response_path = self.response_root / f"{event['response_hash']}.bin"
                if (
                    not response_path.is_file()
                    or response_path.is_symlink()
                    or response_path.stat().st_size != event["response_bytes"]
                    or sha256(response_path.read_bytes()).hexdigest()
                    != event["response_hash"]
                ):
                    raise JournalCorruption("transport response artifact is invalid")
                synthetic_reason = event.get("synthetic_reason")
                if synthetic_reason is not None and synthetic_reason != "interrupted_before_response":
                    raise JournalCorruption("transport synthetic reason is invalid")
                completions.add(reservation_sequence)
            elif kind == "retry_epoch_started":
                retry_epoch = event.get("retry_epoch")
                recovery_attempt = event.get("recovery_attempt")
                reason = event.get("reason")
                unfinished = set(reservations) - completions
                if (
                    unfinished
                    or not isinstance(retry_epoch, int)
                    or isinstance(retry_epoch, bool)
                    or retry_epoch != current_retry_epoch + 1
                    or not isinstance(recovery_attempt, int)
                    or isinstance(recovery_attempt, bool)
                    or recovery_attempt <= 0
                    or recovery_attempt in recovery_attempts
                    or not isinstance(reason, str)
                    or not reason
                    or not reason.replace("_", "").isalnum()
                    or event.get("schedule_hash") != self.schedule_hash
                    or event.get("cell_id") != self.cell_id
                ):
                    raise JournalCorruption("transport retry epoch is invalid")
                recovery_attempts.add(recovery_attempt)
                current_retry_epoch = retry_epoch
            else:
                raise JournalCorruption("transport journal event kind is invalid")
        return events

    def _append(self, event: dict) -> dict:
        encoded = (canonical_json(event) + "\n").encode("utf-8")
        descriptor = os.open(
            self.path,
            os.O_APPEND | os.O_CREAT | os.O_WRONLY,
            0o600,
        )
        try:
            written = os.write(descriptor, encoded)
            if written != len(encoded):
                raise OSError("short transport journal write")
            os.fsync(descriptor)
        finally:
            os.close(descriptor)
        _fsync_directory(self.path.parent)
        self._events.append(event)
        return event

    def _store_response(self, body: bytes) -> tuple[str, int]:
        response_hash = sha256(body).hexdigest()
        target = self.response_root / f"{response_hash}.bin"
        if target.exists():
            if (
                not target.is_file()
                or target.is_symlink()
                or sha256(target.read_bytes()).hexdigest() != response_hash
            ):
                raise JournalCorruption("existing response artifact is invalid")
            return response_hash, len(body)
        temporary = self.response_root / f".{response_hash}.{os.getpid()}.tmp"
        descriptor = os.open(
            temporary,
            os.O_CREAT | os.O_EXCL | os.O_WRONLY,
            0o600,
        )
        try:
            written = os.write(descriptor, body)
            if written != len(body):
                raise OSError("short response artifact write")
            os.fsync(descriptor)
        finally:
            os.close(descriptor)
        os.replace(temporary, target)
        _fsync_directory(self.response_root)
        return response_hash, len(body)

    def _current_retry_epoch(self) -> int:
        return max(
            (
                event["retry_epoch"]
                for event in self._events
                if event.get("kind") == "retry_epoch_started"
            ),
            default=1,
        )

    def _reservation_for(
        self,
        retry_epoch: int,
        request_ordinal: int,
        attempt_ordinal: int,
    ) -> dict | None:
        for event in self._events:
            if (
                event.get("kind") == "attempt_reserved"
                and event.get("retry_epoch", 1) == retry_epoch
                and event.get("request_ordinal") == request_ordinal
                and event.get("attempt_ordinal") == attempt_ordinal
            ):
                return event
        return None

    def _reservations_for_request(self, request_ordinal: int) -> tuple[dict, ...]:
        return tuple(
            event
            for event in self._events
            if event.get("kind") == "attempt_reserved"
            and event.get("request_ordinal") == request_ordinal
        )

    def _completion_for(self, reservation_sequence: int) -> dict | None:
        for event in self._events:
            if (
                event.get("kind") == "attempt_completed"
                and event.get("reservation_sequence") == reservation_sequence
            ):
                return event
        return None

    def _complete(
        self,
        reservation: dict,
        response: ProxyTransportResponse,
        *,
        duration_ms: int,
        synthetic_reason: str | None = None,
    ) -> ProxyTransportResponse:
        if not isinstance(response, ProxyTransportResponse):
            raise ValueError("upstream response has invalid type")
        status = response.status
        if (
            not isinstance(status, int)
            or isinstance(status, bool)
            or not 100 <= status <= 599
        ):
            raise ValueError("upstream status is invalid")
        body = response.body if status == 200 else b""
        if not isinstance(body, bytes):
            raise ValueError("upstream body is invalid")
        response_hash, response_bytes = self._store_response(body)
        event = {
            "kind": "attempt_completed",
            "sequence": len(self._events) + 1,
            "reservation_sequence": reservation["sequence"],
            "status": status,
            "response_hash": response_hash,
            "response_bytes": response_bytes,
            "duration_ms": max(0, int(duration_ms)),
        }
        if synthetic_reason is not None:
            event["synthetic_reason"] = synthetic_reason
        self._append(event)
        return ProxyTransportResponse(status, body)

    def dispatch(
        self,
        *,
        request_ordinal: int,
        attempt_ordinal: int,
        request: dict,
        credential_slot: int,
        model: str,
        max_output_tokens: int,
        upstream: Callable[[], ProxyTransportResponse],
    ) -> ProxyTransportResponse:
        """Replay or durably execute one transport attempt."""
        positive_ints = (
            request_ordinal,
            attempt_ordinal,
            credential_slot,
            max_output_tokens,
        )
        if any(
            not isinstance(value, int)
            or isinstance(value, bool)
            or value <= 0
            for value in positive_ints
        ):
            raise ValueError("transport attempt ordinals must be positive")
        if not isinstance(model, str) or not model:
            raise ValueError("transport model must be non-empty")
        request_hash = self._request_hash(request)
        with self._lock:
            current_retry_epoch = self._current_retry_epoch()
            prior_reservations = self._reservations_for_request(request_ordinal)
            observed_request = (request_hash, model, max_output_tokens)
            for prior in prior_reservations:
                expected_request = (
                    prior["request_hash"],
                    prior["model"],
                    prior["max_output_tokens"],
                )
                if observed_request != expected_request:
                    raise ReplayDivergence("transport replay request diverged")
                completion = self._completion_for(prior["sequence"])
                if completion is not None and completion["status"] == 200:
                    response_path = (
                        self.response_root / f"{completion['response_hash']}.bin"
                    )
                    return ProxyTransportResponse(200, response_path.read_bytes())

            reservation = self._reservation_for(
                current_retry_epoch,
                request_ordinal,
                attempt_ordinal,
            )
            if reservation is not None:
                expected = (
                    reservation["request_hash"],
                    reservation["credential_slot"],
                    reservation["model"],
                    reservation["max_output_tokens"],
                )
                observed = (
                    request_hash,
                    credential_slot,
                    model,
                    max_output_tokens,
                )
                if observed != expected:
                    raise ReplayDivergence("transport replay request diverged")
                completion = self._completion_for(reservation["sequence"])
                if completion is None:
                    return self._complete(
                        reservation,
                        ProxyTransportResponse(503, b""),
                        duration_ms=0,
                        synthetic_reason="interrupted_before_response",
                    )
                response_path = self.response_root / f"{completion['response_hash']}.bin"
                return ProxyTransportResponse(
                    completion["status"], response_path.read_bytes()
                )

            reservation_event = {
                "kind": "attempt_reserved",
                "sequence": len(self._events) + 1,
                "request_ordinal": request_ordinal,
                "attempt_ordinal": attempt_ordinal,
                "request_hash": request_hash,
                "credential_slot": credential_slot,
                "model": model,
                "max_output_tokens": max_output_tokens,
                "schedule_hash": self.schedule_hash,
                "cell_id": self.cell_id,
            }
            if current_retry_epoch > 1:
                reservation_event["retry_epoch"] = current_retry_epoch
            reservation = self._append(reservation_event)
            started = self._clock()
            response = upstream()
            duration_ms = max(0, int((self._clock() - started) * 1000))
            return self._complete(
                reservation,
                response,
                duration_ms=duration_ms,
            )

    def begin_retry_epoch(self, *, recovery_attempt: int, reason: str) -> int:
        """Open one idempotent infrastructure retry epoch after all attempts close."""
        if (
            not isinstance(recovery_attempt, int)
            or isinstance(recovery_attempt, bool)
            or recovery_attempt <= 0
            or not isinstance(reason, str)
            or not reason
            or not reason.replace("_", "").isalnum()
        ):
            raise ValueError("transport retry epoch identity is invalid")
        with self._lock:
            self._events = self._read_and_validate()
            for event in self._events:
                if (
                    event.get("kind") == "retry_epoch_started"
                    and event.get("recovery_attempt") == recovery_attempt
                ):
                    return event["retry_epoch"]
            if self.unfinished_reservations():
                raise JournalCorruption(
                    "transport retry epoch requires terminal attempts"
                )
            current_retry_epoch = self._current_retry_epoch()
            if (
                current_retry_epoch > 1
                and self.epoch_accounting_summary()["reservations"] == 0
            ):
                return current_retry_epoch
            retry_epoch = current_retry_epoch + 1
            self._append(
                {
                    "kind": "retry_epoch_started",
                    "sequence": len(self._events) + 1,
                    "retry_epoch": retry_epoch,
                    "recovery_attempt": recovery_attempt,
                    "reason": reason,
                    "schedule_hash": self.schedule_hash,
                    "cell_id": self.cell_id,
                }
            )
            return retry_epoch

    def validate(self) -> tuple[dict, ...]:
        """Re-read all evidence and return a detached canonical record tuple."""
        with self._lock:
            self._events = self._read_and_validate()
            return tuple(json.loads(canonical_json(event)) for event in self._events)

    def unfinished_reservations(self) -> tuple[dict, ...]:
        """Return detached reservations that lack a durable completion record."""
        with self._lock:
            self._events = self._read_and_validate()
            completed = {
                event["reservation_sequence"]
                for event in self._events
                if event["kind"] == "attempt_completed"
            }
            return tuple(
                json.loads(canonical_json(event))
                for event in self._events
                if event["kind"] == "attempt_reserved"
                and event["sequence"] not in completed
            )

    def terminalize_interrupted(self) -> tuple[dict, ...]:
        """Append synthetic terminal failures for every interrupted attempt."""
        with self._lock:
            self._events = self._read_and_validate()
            completed = {
                event["reservation_sequence"]
                for event in self._events
                if event["kind"] == "attempt_completed"
            }
            unfinished = tuple(
                event
                for event in self._events
                if event["kind"] == "attempt_reserved"
                and event["sequence"] not in completed
            )
            created = []
            for reservation in unfinished:
                self._complete(
                    reservation,
                    ProxyTransportResponse(503, b""),
                    duration_ms=0,
                    synthetic_reason="interrupted_before_response",
                )
                completion = self._completion_for(reservation["sequence"])
                if completion is None:
                    raise JournalCorruption(
                        "transport interruption terminalization was not persisted"
                    )
                created.append(json.loads(canonical_json(completion)))
            return tuple(created)

    def accounting_summary(self) -> dict[str, int]:
        """Return content-free cumulative attempt accounting."""
        with self._lock:
            self._events = self._read_and_validate()
            reservations = [
                event for event in self._events if event["kind"] == "attempt_reserved"
            ]
            completions = [
                event for event in self._events if event["kind"] == "attempt_completed"
            ]
            completed_sequences = {
                event["reservation_sequence"] for event in completions
            }
            return {
                "reservations": len(reservations),
                "completions": len(completions),
                "synthetic_completions": sum(
                    event.get("synthetic_reason")
                    == "interrupted_before_response"
                    for event in completions
                ),
                "unfinished": sum(
                    event["sequence"] not in completed_sequences
                    for event in reservations
                ),
            }

    def epoch_accounting_summary(self) -> dict[str, int]:
        """Return content-free accounting for the active retry epoch only."""
        with self._lock:
            self._events = self._read_and_validate()
            retry_epoch = self._current_retry_epoch()
            reservations = [
                event
                for event in self._events
                if event["kind"] == "attempt_reserved"
                and event.get("retry_epoch", 1) == retry_epoch
            ]
            sequences = {event["sequence"] for event in reservations}
            completions = [
                event
                for event in self._events
                if event["kind"] == "attempt_completed"
                and event["reservation_sequence"] in sequences
            ]
            completed_sequences = {
                event["reservation_sequence"] for event in completions
            }
            return {
                "retry_epoch": retry_epoch,
                "reservations": len(reservations),
                "completions": len(completions),
                "unfinished": sum(
                    event["sequence"] not in completed_sequences
                    for event in reservations
                ),
            }
