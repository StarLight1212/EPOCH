"""Deterministic bounded concurrency for common-experiment schedule cells."""

from __future__ import annotations

from concurrent.futures import FIRST_COMPLETED, Future, ThreadPoolExecutor, wait
import json
import os
from pathlib import Path
from threading import RLock
from typing import Callable

from epoch.control.runner import PublicCellResult
from epoch.core.canonical import canonical_json, content_id

class CellDeferred(RuntimeError):
    """Retryable infrastructure state that must never become a method result."""

    def __init__(self, reason: str):
        if (
            not isinstance(reason, str)
            or not reason
            or not reason.replace("_", "").isalnum()
        ):
            raise ValueError("cell deferral reason is invalid")
        super().__init__(reason)
        self.reason = reason

class RunInterrupted(RuntimeError):
    def __init__(
        self,
        first_invalid_ordinal: int,
        results: tuple[PublicCellResult, ...],
        post_stop_ordinals: tuple[int, ...],
    ):
        super().__init__(
            f"parallel benchmark stopped at invalid cell {first_invalid_ordinal}"
        )
        self.first_invalid_ordinal = first_invalid_ordinal
        self.results = results
        self.post_stop_ordinals = post_stop_ordinals

class _RunJournal:
    def __init__(self, path: Path, schedule_hash: str):
        self.path = Path(path)
        self.schedule_hash = schedule_hash
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self._lock = RLock()
        self._events = self._read()

    def _read(self) -> list[dict]:
        if not self.path.exists():
            return []
        try:
            events = [
                json.loads(line)
                for line in self.path.read_text(encoding="utf-8").splitlines()
                if line
            ]
        except (OSError, UnicodeDecodeError, json.JSONDecodeError) as error:
            raise ValueError("run journal is unreadable") from error
        for sequence, event in enumerate(events, start=1):
            if (
                not isinstance(event, dict)
                or event.get("sequence") != sequence
                or event.get("schedule_hash") != self.schedule_hash
            ):
                raise ValueError("run journal sequence or identity is invalid")
        return events

    def append(self, kind: str, **payload) -> dict:
        with self._lock:
            event = {
                "kind": kind,
                "sequence": len(self._events) + 1,
                "schedule_hash": self.schedule_hash,
                **payload,
            }
            encoded = (canonical_json(event) + "\n").encode("utf-8")
            descriptor = os.open(
                self.path,
                os.O_APPEND | os.O_CREAT | os.O_WRONLY,
                0o600,
            )
            try:
                if os.write(descriptor, encoded) != len(encoded):
                    raise OSError("short run journal write")
                os.fsync(descriptor)
            finally:
                os.close(descriptor)
            directory = os.open(self.path.parent, os.O_RDONLY)
            try:
                os.fsync(directory)
            finally:
                os.close(directory)
            self._events.append(event)
            return event

    @property
    def events(self) -> tuple[dict, ...]:
        return tuple(json.loads(canonical_json(event)) for event in self._events)

class ParallelCellScheduler:
    """Submit cells incrementally while retaining deterministic result order."""

    def __init__(self, schedule, *, workers: int, run_journal: Path):
        if (
            not isinstance(workers, int)
            or isinstance(workers, bool)
            or workers <= 0
            or workers > 5
        ):
            raise ValueError("parallel worker count must be in [1, 5]")
        if not getattr(schedule, "cells", None):
            raise ValueError("parallel schedule must contain cells")
        schedule_hash = getattr(schedule, "schedule_hash", None)
        if (
            not isinstance(schedule_hash, str)
            or len(schedule_hash) != 64
            or any(character not in "0123456789abcdef" for character in schedule_hash)
        ):
            raise ValueError("parallel schedule hash is invalid")
        self.schedule = schedule
        self.workers = workers
        self._journal = _RunJournal(run_journal, schedule_hash)
        self._reserved: set[int] = set()
        self._sealed: dict[int, dict] = {}
        self._interrupted = False
        cells = tuple(schedule.cells)
        for event in self._journal.events:
            kind = event.get("kind")
            if kind == "run_interrupted":
                self._interrupted = True
                continue
            ordinal = event.get("ordinal")
            if (
                not isinstance(ordinal, int)
                or isinstance(ordinal, bool)
                or not 1 <= ordinal <= len(cells)
                or event.get("cell_id") != cells[ordinal - 1].cell_id
            ):
                raise ValueError("run journal cell identity is invalid")
            if kind == "cell_reserved":
                if ordinal in self._reserved:
                    raise ValueError("run journal cell reservation is duplicated")
                self._reserved.add(ordinal)
            elif kind == "cell_resumed":
                if ordinal not in self._reserved or ordinal in self._sealed:
                    raise ValueError("run journal cell resume is invalid")
            elif kind == "cell_deferred":
                reason = event.get("reason")
                attempt = event.get("attempt")
                if (
                    ordinal not in self._reserved
                    or ordinal in self._sealed
                    or not isinstance(reason, str)
                    or not reason
                    or not reason.replace("_", "").isalnum()
                    or not isinstance(attempt, int)
                    or isinstance(attempt, bool)
                    or attempt <= 0
                ):
                    raise ValueError("run journal cell deferral is invalid")
            elif kind == "cell_sealed":
                if ordinal not in self._reserved or ordinal in self._sealed:
                    raise ValueError("run journal cell seal is invalid")
                self._sealed[ordinal] = event
            else:
                raise ValueError("run journal event kind is invalid")

    @staticmethod
    def _validate_result(cell, result: PublicCellResult) -> None:
        if not isinstance(result, PublicCellResult):
            raise ValueError("parallel executor did not return a public cell result")
        observed = (
            result.cell_id,
            result.task_id,
            result.family,
            result.method,
            result.seed,
        )
        expected = (
            cell.cell_id,
            cell.task_id,
            cell.family,
            cell.method,
            cell.seed,
        )
        if observed != expected:
            raise ValueError("parallel executor crossed a schedule cell boundary")

    @staticmethod
    def _executor_error(cell, error: Exception) -> PublicCellResult:
        return PublicCellResult(
            cell.cell_id,
            cell.task_id,
            cell.family,
            cell.method,
            cell.seed,
            "executor_error",
            None,
            None,
            type(error).__name__,
            0,
            0,
        )

    def run(
        self,
        execute: Callable[[int, object], PublicCellResult],
        *,
        existing_results: dict[int, PublicCellResult] | None = None,
    ) -> tuple[PublicCellResult, ...]:
        cells = tuple(self.schedule.cells)
        if self._interrupted:
            raise ValueError("an officially interrupted run cannot resume")
        results: dict[int, PublicCellResult] = dict(existing_results or {})
        for ordinal, result in results.items():
            if not 1 <= ordinal <= len(cells):
                raise ValueError("existing result ordinal is invalid")
            self._validate_result(cells[ordinal - 1], result)
            if ordinal not in self._sealed:
                if ordinal not in self._reserved:
                    raise ValueError(
                        "existing result has no run journal reservation"
                    )
                event = self._journal.append(
                    "cell_sealed",
                    ordinal=ordinal,
                    cell_id=cells[ordinal - 1].cell_id,
                    status=result.status,
                    result_hash=content_id(result),
                    post_stop_inflight=False,
                    recovered_after_crash=True,
                )
                self._sealed[ordinal] = event
            if content_id(result) != self._sealed[ordinal].get("result_hash"):
                raise ValueError("existing result differs from run journal seal")
            if result.status != "completed":
                raise ValueError("an invalid sealed result cannot resume")
        if set(results) != set(self._sealed):
            raise ValueError("sealed run journal cells are missing public results")
        first_invalid: int | None = None
        post_stop: set[int] = set()
        pending = [
            ordinal
            for ordinal in range(1, len(cells) + 1)
            if ordinal not in results
        ]
        next_pending = 0
        deferred_counts = {
            ordinal: sum(
                event.get("kind") == "cell_deferred"
                and event.get("ordinal") == ordinal
                for event in self._journal.events
            )
            for ordinal in pending
        }

        def submit(
            executor: ThreadPoolExecutor,
            active: dict[Future, tuple[int, object]],
            ordinal: int,
        ) -> None:
            cell = cells[ordinal - 1]
            if ordinal in self._reserved:
                self._journal.append(
                    "cell_resumed",
                    ordinal=ordinal,
                    cell_id=cell.cell_id,
                )
            else:
                self._journal.append(
                    "cell_reserved",
                    ordinal=ordinal,
                    cell_id=cell.cell_id,
                    method=cell.method,
                    task_id=cell.task_id,
                    seed=cell.seed,
                )
                self._reserved.add(ordinal)
            active[executor.submit(execute, ordinal, cell)] = (ordinal, cell)

        with ThreadPoolExecutor(max_workers=self.workers) as executor:
            active: dict[Future, tuple[int, object]] = {}
            while next_pending < len(pending) and len(active) < self.workers:
                submit(executor, active, pending[next_pending])
                next_pending += 1

            while active:
                completed, _ = wait(tuple(active), return_when=FIRST_COMPLETED)
                for future in sorted(completed, key=lambda item: active[item][0]):
                    ordinal, cell = active.pop(future)
                    try:
                        result = future.result()
                        self._validate_result(cell, result)
                    except CellDeferred as deferred:
                        deferred_counts[ordinal] = deferred_counts.get(ordinal, 0) + 1
                        self._journal.append(
                            "cell_deferred",
                            ordinal=ordinal,
                            cell_id=cell.cell_id,
                            reason=deferred.reason,
                            attempt=deferred_counts[ordinal],
                        )
                        pending.append(ordinal)
                        continue
                    except Exception as error:
                        result = self._executor_error(cell, error)
                    if result.status != "completed":
                        first_invalid = (
                            ordinal
                            if first_invalid is None
                            else min(first_invalid, ordinal)
                        )
                    is_post_stop = (
                        first_invalid is not None and ordinal > first_invalid
                    )
                    if is_post_stop:
                        post_stop.add(ordinal)
                    results[ordinal] = result
                    self._journal.append(
                        "cell_sealed",
                        ordinal=ordinal,
                        cell_id=cell.cell_id,
                        status=result.status,
                        result_hash=content_id(result),
                        post_stop_inflight=is_post_stop,
                    )
                    self._sealed[ordinal] = self._journal.events[-1]

                while (
                    first_invalid is None
                    and next_pending < len(pending)
                    and len(active) < self.workers
                ):
                    submit(executor, active, pending[next_pending])
                    next_pending += 1

        ordered = tuple(results[ordinal] for ordinal in sorted(results))
        if first_invalid is not None:
            post_stop.update(
                ordinal for ordinal in results if ordinal > first_invalid
            )
            self._journal.append(
                "run_interrupted",
                first_invalid_ordinal=first_invalid,
                sealed_ordinals=tuple(sorted(results)),
                post_stop_ordinals=tuple(sorted(post_stop)),
            )
            raise RunInterrupted(
                first_invalid,
                ordered,
                tuple(sorted(post_stop)),
            )
        if len(ordered) != len(cells):
            raise RuntimeError("parallel schedule ended without all cells")
        return ordered
