import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from epoch.infrastructure.journal import (
    JournalCorruption,
    ReplayDivergence,
    TransportJournal,
)
from epoch.infrastructure.upstream import ProxyTransportResponse

class SimulatedProcessDeath(BaseException):
    pass

class AutoResearchJournalTest(unittest.TestCase):
    def setUp(self):
        self.temporary = TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.path = self.root / "transport-journal.jsonl"
        self.responses = self.root / "responses"
        self.kwargs = {
            "request_ordinal": 1,
            "attempt_ordinal": 1,
            "request": {"model": "DeepSeek-V4-Flash", "messages": []},
            "credential_slot": 1,
            "model": "DeepSeek-V4-Flash",
            "max_output_tokens": 8,
        }

    def journal(self):
        return TransportJournal(
            self.path,
            self.responses,
            schedule_hash="a" * 64,
            cell_id="b" * 64,
        )

    def test_unfinished_reservations_are_disk_backed_and_clear_on_completion(self):
        journal = self.journal()

        def die_after_reservation():
            raise SimulatedProcessDeath()

        with self.assertRaises(SimulatedProcessDeath):
            journal.dispatch(**self.kwargs, upstream=die_after_reservation)

        unfinished = journal.unfinished_reservations()
        self.assertEqual(1, len(unfinished))
        self.assertEqual("attempt_reserved", unfinished[0]["kind"])
        self.assertEqual(unfinished, self.journal().unfinished_reservations())

        recovered = self.journal()
        recovered.dispatch(
            **self.kwargs,
            upstream=lambda: self.fail("reserved attempt must not call upstream"),
        )
        self.assertEqual((), recovered.unfinished_reservations())
        self.assertEqual((), self.journal().unfinished_reservations())

    def test_pre_recovery_terminalizes_every_orphan_in_reservation_order(self):
        journal = self.journal()
        upstream_calls = 0

        def die_after_reservation():
            nonlocal upstream_calls
            upstream_calls += 1
            raise SimulatedProcessDeath()

        first = dict(self.kwargs)
        second = dict(self.kwargs)
        second["request_ordinal"] = 2
        second["request"] = {
            "model": "DeepSeek-V4-Flash",
            "messages": [{"role": "user", "content": "second"}],
        }
        for values in (first, second):
            with self.assertRaises(SimulatedProcessDeath):
                journal.dispatch(**values, upstream=die_after_reservation)

        unfinished = journal.unfinished_reservations()
        created = journal.terminalize_interrupted()

        self.assertEqual(2, upstream_calls)
        self.assertEqual(
            [item["sequence"] for item in unfinished],
            [item["reservation_sequence"] for item in created],
        )
        self.assertTrue(all(item["status"] == 503 for item in created))
        self.assertTrue(
            all(
                item["synthetic_reason"] == "interrupted_before_response"
                for item in created
            )
        )
        self.assertEqual((), journal.unfinished_reservations())
        self.assertEqual((), self.journal().unfinished_reservations())

    def test_pre_recovery_terminalization_is_idempotent_and_accounted(self):
        journal = self.journal()

        with self.assertRaises(SimulatedProcessDeath):
            journal.dispatch(
                **self.kwargs,
                upstream=lambda: (_ for _ in ()).throw(SimulatedProcessDeath()),
            )

        first = journal.terminalize_interrupted()
        events_after_first = journal.validate()
        second = self.journal().terminalize_interrupted()

        self.assertEqual(1, len(first))
        self.assertEqual((), second)
        self.assertEqual(events_after_first, self.journal().validate())
        self.assertEqual(
            {
                "reservations": 1,
                "completions": 1,
                "synthetic_completions": 1,
                "unfinished": 0,
            },
            self.journal().accounting_summary(),
        )

    def test_unfinished_reservation_is_charged_as_one_synthetic_503(self):
        journal = self.journal()

        def die_after_reservation():
            raise SimulatedProcessDeath()

        with self.assertRaises(SimulatedProcessDeath):
            journal.dispatch(**self.kwargs, upstream=die_after_reservation)

        recovered = self.journal()
        response = recovered.dispatch(
            **self.kwargs,
            upstream=lambda: self.fail("reserved attempt must not call upstream"),
        )

        self.assertEqual(ProxyTransportResponse(503, b""), response)
        events = recovered.validate()
        self.assertEqual(["attempt_reserved", "attempt_completed"], [e["kind"] for e in events])
        self.assertEqual("interrupted_before_response", events[1]["synthetic_reason"])

    def test_completed_response_replays_bytes_without_upstream(self):
        expected = ProxyTransportResponse(200, b'{"ok":true}')
        first = self.journal().dispatch(**self.kwargs, upstream=lambda: expected)
        recovered = self.journal()

        replayed = recovered.dispatch(
            **self.kwargs,
            upstream=lambda: self.fail("completed attempt must replay"),
        )

        self.assertEqual(expected, first)
        self.assertEqual(expected, replayed)
        self.assertEqual(2, len(recovered.validate()))

    def test_retry_epoch_retries_prior_failure_without_losing_accounting(self):
        journal = self.journal()
        first = journal.dispatch(
            **self.kwargs,
            upstream=lambda: ProxyTransportResponse(503, b"private"),
        )

        epoch = journal.begin_retry_epoch(
            recovery_attempt=1,
            reason="TransientRetryExhausted",
        )
        upstream_calls = 0

        def recover():
            nonlocal upstream_calls
            upstream_calls += 1
            return ProxyTransportResponse(200, b'{"ok":true}')

        second = journal.dispatch(**self.kwargs, upstream=recover)

        self.assertEqual(ProxyTransportResponse(503, b""), first)
        self.assertEqual(2, epoch)
        self.assertEqual(1, upstream_calls)
        self.assertEqual(ProxyTransportResponse(200, b'{"ok":true}'), second)
        self.assertEqual(
            {
                "reservations": 2,
                "completions": 2,
                "synthetic_completions": 0,
                "unfinished": 0,
            },
            journal.accounting_summary(),
        )
        self.assertEqual(
            {
                "retry_epoch": 2,
                "reservations": 1,
                "completions": 1,
                "unfinished": 0,
            },
            journal.epoch_accounting_summary(),
        )

    def test_retry_epoch_start_is_idempotent_for_one_recovery_attempt(self):
        journal = self.journal()
        journal.dispatch(
            **self.kwargs,
            upstream=lambda: ProxyTransportResponse(503, b""),
        )

        first = journal.begin_retry_epoch(
            recovery_attempt=1,
            reason="TransientRetryExhausted",
        )
        events = journal.validate()
        second = self.journal().begin_retry_epoch(
            recovery_attempt=1,
            reason="RecoveredCell",
        )

        self.assertEqual(2, first)
        self.assertEqual(first, second)
        self.assertEqual(events, self.journal().validate())

    def test_empty_open_retry_epoch_is_reused_after_parent_restart(self):
        journal = self.journal()
        journal.dispatch(
            **self.kwargs,
            upstream=lambda: ProxyTransportResponse(503, b""),
        )
        first = journal.begin_retry_epoch(
            recovery_attempt=1,
            reason="TransientRetryExhausted",
        )
        events = journal.validate()

        second = self.journal().begin_retry_epoch(
            recovery_attempt=2,
            reason="RecoveredCell",
        )

        self.assertEqual(2, first)
        self.assertEqual(first, second)
        self.assertEqual(events, self.journal().validate())

    def test_successful_response_replays_across_retry_epochs(self):
        expected = ProxyTransportResponse(200, b'{"ok":true}')
        journal = self.journal()
        journal.dispatch(**self.kwargs, upstream=lambda: expected)
        journal.begin_retry_epoch(
            recovery_attempt=1,
            reason="RecoveredCell",
        )

        replayed = journal.dispatch(
            **self.kwargs,
            upstream=lambda: self.fail("successful request must replay across epochs"),
        )

        self.assertEqual(expected, replayed)
        self.assertEqual(1, journal.accounting_summary()["reservations"])
        self.assertEqual(0, journal.epoch_accounting_summary()["reservations"])

    def test_request_identity_divergence_remains_terminal_across_retry_epochs(self):
        journal = self.journal()
        journal.dispatch(
            **self.kwargs,
            upstream=lambda: ProxyTransportResponse(503, b""),
        )
        journal.begin_retry_epoch(
            recovery_attempt=1,
            reason="TransientRetryExhausted",
        )
        changed = dict(self.kwargs)
        changed["request"] = {
            "model": "DeepSeek-V4-Flash",
            "messages": [{"role": "user", "content": "changed"}],
        }

        with self.assertRaises(ReplayDivergence):
            journal.dispatch(
                **changed,
                upstream=lambda: self.fail("divergence must not call upstream"),
            )

    def test_non_200_response_body_is_never_persisted(self):
        private = b"private upstream error"
        result = self.journal().dispatch(
            **self.kwargs,
            upstream=lambda: ProxyTransportResponse(503, private),
        )

        self.assertEqual(ProxyTransportResponse(503, b""), result)
        self.assertNotIn(private, self.path.read_bytes())
        self.assertTrue(all(private not in path.read_bytes() for path in self.responses.iterdir()))

    def test_replay_request_hash_divergence_is_terminal(self):
        self.journal().dispatch(
            **self.kwargs,
            upstream=lambda: ProxyTransportResponse(200, b"{}"),
        )
        changed = dict(self.kwargs)
        changed["request"] = {"model": "DeepSeek-V4-Flash", "messages": [{"role": "user", "content": "changed"}]}

        with self.assertRaises(ReplayDivergence):
            self.journal().dispatch(
                **changed,
                upstream=lambda: self.fail("divergent replay must not call upstream"),
            )

    def test_invalid_sequence_is_rejected(self):
        self.path.write_text(
            json.dumps(
                {
                    "kind": "attempt_reserved",
                    "sequence": 2,
                    "request_ordinal": 1,
                    "attempt_ordinal": 1,
                    "request_hash": "c" * 64,
                    "credential_slot": 1,
                    "model": "DeepSeek-V4-Flash",
                    "max_output_tokens": 8,
                    "schedule_hash": "a" * 64,
                    "cell_id": "b" * 64,
                }
            )
            + "\n",
            encoding="utf-8",
        )

        with self.assertRaises(JournalCorruption):
            self.journal()

if __name__ == "__main__":
    unittest.main()




