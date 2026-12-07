from dataclasses import dataclass
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import threading
import time
from types import SimpleNamespace
import unittest

from epoch.infrastructure.parallel import (
    CellDeferred,
    ParallelCellScheduler,
    RunInterrupted,
)
from epoch.control.runner import PublicCellResult

@dataclass(frozen=True)
class FakeCell:
    cell_id: str
    task_id: str
    family: str
    method: str
    seed: int

def _schedule(count):
    cells = tuple(
        FakeCell(
            f"{ordinal:064x}",
            f"task-{ordinal}",
            "family",
            "epoch",
            0,
        )
        for ordinal in range(1, count + 1)
    )
    return SimpleNamespace(cells=cells, schedule_hash="a" * 64)

def _result(cell, status="completed"):
    return PublicCellResult(
        cell.cell_id,
        cell.task_id,
        cell.family,
        cell.method,
        cell.seed,
        status,
        "c" * 64 if status == "completed" else None,
        "d" * 64 if status == "completed" else None,
        None if status == "completed" else "FixtureFailure",
        1,
        1 if status == "completed" else 0,
    )

class AutoResearchParallelTest(unittest.TestCase):
    def test_retryable_infrastructure_is_deferred_without_seal_or_run_stop(self):
        with TemporaryDirectory() as temporary:
            schedule = _schedule(2)
            journal_path = Path(temporary) / "run-journal.jsonl"
            scheduler = ParallelCellScheduler(
                schedule, workers=1, run_journal=journal_path
            )
            attempts = {1: 0, 2: 0}

            def execute(ordinal, cell):
                attempts[ordinal] += 1
                if ordinal == 1 and attempts[ordinal] <= 2:
                    raise CellDeferred("TransientRetryExhausted")
                return _result(cell)

            results = scheduler.run(execute)

            self.assertEqual({1: 3, 2: 1}, attempts)
            self.assertEqual(2, len(results))
            events = [
                json.loads(line) for line in journal_path.read_text().splitlines()
            ]
            self.assertEqual(2, sum(e["kind"] == "cell_deferred" for e in events))
            self.assertEqual(2, sum(e["kind"] == "cell_sealed" for e in events))
            self.assertFalse(any(e["kind"] == "run_interrupted" for e in events))
            self.assertEqual(
                1,
                sum(
                    e["kind"] == "cell_sealed" and e["ordinal"] == 1
                    for e in events
                ),
            )

    def test_resume_reuses_reserved_cell_and_keeps_one_run_journal(self):
        class SimulatedParentDeath(BaseException):
            pass

        with TemporaryDirectory() as temporary:
            schedule = _schedule(2)
            journal_path = Path(temporary) / "run-journal.jsonl"
            first = ParallelCellScheduler(schedule, workers=1, run_journal=journal_path)

            with self.assertRaises(SimulatedParentDeath):
                first.run(
                    lambda ordinal, cell: (_ for _ in ()).throw(
                        SimulatedParentDeath()
                    )
                )

            resumed_ordinals = []
            second = ParallelCellScheduler(schedule, workers=1, run_journal=journal_path)
            results = second.run(
                lambda ordinal, cell: (
                    resumed_ordinals.append(ordinal) or _result(cell)
                )
            )

            self.assertEqual([1, 2], resumed_ordinals)
            self.assertEqual(2, len(results))
            events = [json.loads(line) for line in journal_path.read_text().splitlines()]
            self.assertEqual(
                [
                    "cell_reserved",
                    "cell_resumed",
                    "cell_sealed",
                    "cell_reserved",
                    "cell_sealed",
                ],
                [event["kind"] for event in events],
            )

    def test_resume_reconciles_public_result_sealed_before_run_journal(self):
        class SimulatedParentDeath(BaseException):
            pass

        with TemporaryDirectory() as temporary:
            schedule = _schedule(2)
            journal_path = Path(temporary) / "run-journal.jsonl"
            completed = {}

            def seal_then_die(ordinal, cell):
                completed[ordinal] = _result(cell)
                raise SimulatedParentDeath()

            with self.assertRaises(SimulatedParentDeath):
                ParallelCellScheduler(
                    schedule, workers=1, run_journal=journal_path
                ).run(seal_then_die)

            resumed = ParallelCellScheduler(
                schedule, workers=1, run_journal=journal_path
            ).run(
                lambda ordinal, cell: _result(cell),
                existing_results=completed,
            )

            self.assertEqual(2, len(resumed))
            events = [json.loads(line) for line in journal_path.read_text().splitlines()]
            reconciled = next(
                event
                for event in events
                if event["kind"] == "cell_sealed" and event["ordinal"] == 1
            )
            self.assertTrue(reconciled["recovered_after_crash"])

    def test_out_of_order_completion_returns_schedule_order_and_caps_workers(self):
        with TemporaryDirectory() as temporary:
            schedule = _schedule(4)
            scheduler = ParallelCellScheduler(
                schedule,
                workers=2,
                run_journal=Path(temporary) / "run-journal.jsonl",
            )
            release = {ordinal: threading.Event() for ordinal in range(1, 5)}
            finish_order = []
            active = 0
            peak = 0
            lock = threading.Lock()

            def execute(ordinal, cell):
                nonlocal active, peak
                with lock:
                    active += 1
                    peak = max(peak, active)
                self.assertTrue(release[ordinal].wait(timeout=2))
                with lock:
                    finish_order.append(ordinal)
                    active -= 1
                return _result(cell)

            def release_in_order():
                for ordinal in (2, 1, 4, 3):
                    time.sleep(0.03)
                    release[ordinal].set()

            releaser = threading.Thread(target=release_in_order)
            releaser.start()
            try:
                results = scheduler.run(execute)
            finally:
                releaser.join()

            self.assertEqual([2, 1, 4, 3], finish_order)
            self.assertEqual(2, peak)
            self.assertEqual(
                [cell.cell_id for cell in schedule.cells],
                [result.cell_id for result in results],
            )
            events = [
                json.loads(line)
                for line in (Path(temporary) / "run-journal.jsonl")
                .read_text(encoding="utf-8")
                .splitlines()
            ]
            self.assertEqual(4, sum(e["kind"] == "cell_reserved" for e in events))
            self.assertEqual(4, sum(e["kind"] == "cell_sealed" for e in events))
            self.assertEqual(list(range(1, 9)), [e["sequence"] for e in events])

    def test_first_invalid_stops_submission_and_labels_inflight_successor(self):
        with TemporaryDirectory() as temporary:
            schedule = _schedule(5)
            journal_path = Path(temporary) / "run-journal.jsonl"
            scheduler = ParallelCellScheduler(schedule, workers=2, run_journal=journal_path)
            third_started = threading.Event()
            release_third = threading.Event()
            submitted = []
            lock = threading.Lock()

            def execute(ordinal, cell):
                with lock:
                    submitted.append(ordinal)
                if ordinal == 1:
                    return _result(cell)
                if ordinal == 2:
                    self.assertTrue(third_started.wait(timeout=2))
                    return _result(cell, "infrastructure_invalid")
                if ordinal == 3:
                    third_started.set()
                    self.assertTrue(release_third.wait(timeout=2))
                    return _result(cell)
                self.fail(f"ordinal {ordinal} must not be submitted")

            def release_after_invalid_can_arrive():
                self.assertTrue(third_started.wait(timeout=2))
                time.sleep(0.1)
                release_third.set()

            releaser = threading.Thread(target=release_after_invalid_can_arrive)
            releaser.start()
            try:
                with self.assertRaises(RunInterrupted) as captured:
                    scheduler.run(execute)
            finally:
                releaser.join()

            self.assertEqual(2, captured.exception.first_invalid_ordinal)
            self.assertEqual((3,), captured.exception.post_stop_ordinals)
            self.assertEqual([1, 2, 3], sorted(submitted))
            self.assertEqual(3, len(captured.exception.results))
            events = [json.loads(line) for line in journal_path.read_text().splitlines()]
            third = next(
                event
                for event in events
                if event["kind"] == "cell_sealed" and event["ordinal"] == 3
            )
            self.assertTrue(third["post_stop_inflight"])

if __name__ == "__main__":
    unittest.main()





