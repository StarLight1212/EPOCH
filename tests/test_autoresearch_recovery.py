import json
from pathlib import Path
from types import SimpleNamespace
from tempfile import TemporaryDirectory
import unittest

from epoch.infrastructure.journal import TransportJournal
from epoch.infrastructure.recovery import (
    PRE_RECOVERY_TERMINALIZATION_POLICY,
    archive_partial_workspace,
    begin_recoverable_retry_epoch,
    classify_cell,
    terminalize_recoverable_transport,
)
from epoch.infrastructure.upstream import ProxyTransportResponse

class AutoResearchRecoveryTest(unittest.TestCase):
    def setUp(self):
        self.temporary = TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.cell = SimpleNamespace(cell_id="b" * 64)

    def test_partial_workspace_is_moved_and_sealed_not_deleted(self):
        workspace = self.root / "workspace"
        workspace.mkdir()
        (workspace / "experiment.py").write_text("print(1)\n", encoding="utf-8")
        (workspace / "nested").mkdir()
        (workspace / "nested/data.json").write_text('{"x":1}\n', encoding="utf-8")

        seal = archive_partial_workspace(self.root, attempt=1)

        self.assertFalse(workspace.exists())
        archived = self.root / "attempts/1"
        self.assertTrue((archived / "workspace/experiment.py").is_file())
        self.assertTrue((archived / "workspace/nested/data.json").is_file())
        stored = json.loads((archived / "partial-workspace-seal.json").read_text())
        self.assertEqual(seal, stored)
        self.assertEqual(1, seal["attempt"])
        self.assertEqual(
            ["experiment.py", "nested/data.json"],
            [item["path"] for item in seal["files"]],
        )

    def test_partial_workspace_symlink_is_rejected_before_move(self):
        workspace = self.root / "workspace"
        workspace.mkdir()
        target = self.root / "outside.txt"
        target.write_text("outside\n", encoding="utf-8")
        (workspace / "link").symlink_to(target)

        with self.assertRaises(ValueError):
            archive_partial_workspace(self.root, attempt=1)

        self.assertTrue(workspace.is_dir())
        self.assertFalse((self.root / "attempts/1").exists())

    def test_unsealed_workspace_without_journal_is_invalid(self):
        (self.root / "workspace").mkdir()

        state = classify_cell(self.root, self.cell)

        self.assertEqual("invalid", state.kind)
        self.assertEqual("MissingTransportJournal", state.reason)

    def test_workspace_with_bound_journal_is_recoverable(self):
        (self.root / "workspace").mkdir()
        journal = TransportJournal(
            self.root / "transport-journal.jsonl",
            self.root / "transport-responses",
            schedule_hash="a" * 64,
            cell_id=self.cell.cell_id,
        )
        journal.dispatch(
            request_ordinal=1,
            attempt_ordinal=1,
            request={"model": "DeepSeek-V4-Flash", "messages": []},
            credential_slot=1,
            model="DeepSeek-V4-Flash",
            max_output_tokens=8,
            upstream=lambda: ProxyTransportResponse(200, b"{}"),
        )

        state = classify_cell(self.root, self.cell)

        self.assertEqual("recoverable", state.kind)
        self.assertEqual(1, state.attempt)
        self.assertIsNone(state.reason)

    def test_recoverable_transport_is_terminalized_before_workspace_archive(self):
        workspace = self.root / "workspace"
        workspace.mkdir()
        (workspace / "experiment.py").write_text("print(1)\n", encoding="utf-8")
        journal = TransportJournal(
            self.root / "transport-journal.jsonl",
            self.root / "transport-responses",
            schedule_hash="a" * 64,
            cell_id=self.cell.cell_id,
        )

        class ParentDeath(BaseException):
            pass

        with self.assertRaises(ParentDeath):
            journal.dispatch(
                request_ordinal=1,
                attempt_ordinal=1,
                request={"model": "DeepSeek-V4-Flash", "messages": []},
                credential_slot=1,
                model="DeepSeek-V4-Flash",
                max_output_tokens=8,
                upstream=lambda: (_ for _ in ()).throw(ParentDeath()),
            )

        evidence = terminalize_recoverable_transport(self.root, self.cell.cell_id)

        self.assertTrue(workspace.is_dir())
        self.assertEqual(PRE_RECOVERY_TERMINALIZATION_POLICY.policy_hash, evidence["policy_hash"])
        self.assertEqual(1, evidence["created_completions"])
        self.assertEqual(0, evidence["accounting"]["unfinished"])
        archive_partial_workspace(self.root, attempt=1)
        self.assertTrue((self.root / "attempts/1/workspace/experiment.py").is_file())

    def test_recoverable_transport_terminalization_is_idempotent(self):
        (self.root / "workspace").mkdir()
        journal = TransportJournal(
            self.root / "transport-journal.jsonl",
            self.root / "transport-responses",
            schedule_hash="a" * 64,
            cell_id=self.cell.cell_id,
        )

        class ParentDeath(BaseException):
            pass

        with self.assertRaises(ParentDeath):
            journal.dispatch(
                request_ordinal=1,
                attempt_ordinal=1,
                request={"model": "DeepSeek-V4-Flash", "messages": []},
                credential_slot=1,
                model="DeepSeek-V4-Flash",
                max_output_tokens=8,
                upstream=lambda: (_ for _ in ()).throw(ParentDeath()),
            )

        first = terminalize_recoverable_transport(self.root, self.cell.cell_id)
        second = terminalize_recoverable_transport(self.root, self.cell.cell_id)

        self.assertEqual(1, first["created_completions"])
        self.assertEqual(0, second["created_completions"])
        self.assertEqual(first["journal_sha256"], second["journal_sha256"])
        self.assertEqual(first["accounting"], second["accounting"])

    def test_recovery_cap_is_per_epoch_while_cumulative_cost_is_preserved(self):
        (self.root / "workspace").mkdir()
        journal = TransportJournal(
            self.root / "transport-journal.jsonl",
            self.root / "transport-responses",
            schedule_hash="a" * 64,
            cell_id=self.cell.cell_id,
        )
        request = {
            "request_ordinal": 1,
            "request": {"model": "DeepSeek-V4-Flash", "messages": []},
            "credential_slot": 1,
            "model": "DeepSeek-V4-Flash",
            "max_output_tokens": 8,
        }
        for attempt in range(1, 5):
            journal.dispatch(
                **request,
                attempt_ordinal=attempt,
                upstream=lambda: ProxyTransportResponse(503, b""),
            )
        opened = begin_recoverable_retry_epoch(
            self.root,
            self.cell.cell_id,
            recovery_attempt=1,
            reason="TransientRetryExhausted",
        )
        journal = TransportJournal(
            self.root / "transport-journal.jsonl",
            self.root / "transport-responses",
            schedule_hash="a" * 64,
            cell_id=self.cell.cell_id,
        )
        for attempt in range(1, 5):
            journal.dispatch(
                **request,
                attempt_ordinal=attempt,
                upstream=lambda: ProxyTransportResponse(503, b""),
            )

        evidence = terminalize_recoverable_transport(
            self.root,
            self.cell.cell_id,
            transport_cap=4,
        )

        self.assertEqual(2, opened["retry_epoch"])
        self.assertEqual(8, evidence["accounting"]["reservations"])
        self.assertEqual(4, evidence["epoch_accounting"]["reservations"])

    def test_empty_or_missing_cell_is_fresh(self):
        self.assertEqual("fresh", classify_cell(self.root / "missing", self.cell).kind)
        empty = self.root / "empty"
        empty.mkdir()
        self.assertEqual("fresh", classify_cell(empty, self.cell).kind)

if __name__ == "__main__":
    unittest.main()




