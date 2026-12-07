import unittest

from epoch.infrastructure.budget import (
    BudgetEvent,
    BudgetExceeded,
    ResearchBudget,
    ResearchBudgetLedger,
)
from epoch.core.canonical import canonical_json

def budget(**changes):
    values = {
        "transport_attempts": 6,
        "semantic_calls": 4,
        "prompt_tokens": 1000,
        "completion_tokens": 500,
        "candidates": 4,
        "public_executions": 8,
        "verifier_executions": 3,
        "cpu_ms": 10000,
        "accelerator_ms": 0,
        "peak_memory_mb": 1024,
        "wall_ms": 20000,
    }
    values.update(changes)
    return ResearchBudget(**values)

class AutoResearchBudgetTest(unittest.TestCase):
    def test_transport_and_semantic_usage_are_distinct(self):
        ledger = ResearchBudgetLedger(budget())
        ledger.append(BudgetEvent("transport_attempt", status="timeout"))
        ledger.append(BudgetEvent("transport_attempt", status="ok"))
        ledger.append(BudgetEvent("semantic_call"))
        ledger.append(BudgetEvent("prompt_tokens", amount=120))
        ledger.append(BudgetEvent("completion_tokens", amount=30))

        snapshot = ledger.snapshot()
        self.assertEqual(2, snapshot["usage"]["transport_attempts"])
        self.assertEqual(1, snapshot["usage"]["semantic_calls"])
        self.assertEqual(120, snapshot["usage"]["prompt_tokens"])
        self.assertEqual(30, snapshot["usage"]["completion_tokens"])
        self.assertEqual({"ok": 4, "timeout": 1}, snapshot["statuses"])

    def test_all_resources_are_accounted_with_peak_and_elapsed_semantics(self):
        ledger = ResearchBudgetLedger(budget(accelerator_ms=5000))
        events = (
            BudgetEvent("candidate"),
            BudgetEvent("public_execution", amount=2),
            BudgetEvent("verifier_execution"),
            BudgetEvent("cpu_ms", amount=100),
            BudgetEvent("accelerator_ms", amount=200),
            BudgetEvent("peak_memory_mb", amount=300),
            BudgetEvent("peak_memory_mb", amount=250),
            BudgetEvent("wall_ms", amount=900),
        )
        for event in events:
            ledger.append(event)

        usage = ledger.snapshot()["usage"]
        self.assertEqual(1, usage["candidates"])
        self.assertEqual(2, usage["public_executions"])
        self.assertEqual(1, usage["verifier_executions"])
        self.assertEqual(100, usage["cpu_ms"])
        self.assertEqual(200, usage["accelerator_ms"])
        self.assertEqual(300, usage["peak_memory_mb"])
        self.assertEqual(900, usage["wall_ms"])

    def test_cap_is_checked_before_state_mutation(self):
        ledger = ResearchBudgetLedger(budget(candidates=1))
        ledger.append(BudgetEvent("candidate"))
        before = canonical_json(ledger.snapshot())

        with self.assertRaisesRegex(BudgetExceeded, "candidates"):
            ledger.append(BudgetEvent("candidate"))

        self.assertEqual(before, canonical_json(ledger.snapshot()))
        self.assertEqual(1, len(ledger.events))

    def test_rejects_unknown_negative_zero_count_and_invalid_budget(self):
        with self.assertRaisesRegex(ValueError, "unknown budget event"):
            BudgetEvent("magic")
        with self.assertRaisesRegex(ValueError, "positive"):
            BudgetEvent("candidate", amount=0)
        with self.assertRaisesRegex(ValueError, "positive"):
            BudgetEvent("cpu_ms", amount=-1)
        with self.assertRaisesRegex(ValueError, "semantic_calls"):
            budget(semantic_calls=0)
        with self.assertRaisesRegex(ValueError, "accelerator_ms"):
            budget(accelerator_ms=-1)

    def test_event_replay_is_byte_identical_and_tamper_evident(self):
        events = (
            BudgetEvent("transport_attempt"),
            BudgetEvent("semantic_call"),
            BudgetEvent("prompt_tokens", amount=111),
            BudgetEvent("completion_tokens", amount=22),
            BudgetEvent("candidate", metadata={"candidate_id": "c1"}),
            BudgetEvent("public_execution"),
            BudgetEvent("wall_ms", amount=1234),
        )
        first = ResearchBudgetLedger.replay(budget(), events)
        second = ResearchBudgetLedger.replay(budget(), first.events)

        self.assertEqual(canonical_json(first.snapshot()), canonical_json(second.snapshot()))
        self.assertEqual(first.snapshot_hash, second.snapshot_hash)

if __name__ == "__main__":
    unittest.main()





