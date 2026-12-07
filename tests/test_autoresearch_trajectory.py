import unittest

from epoch.control.trajectory import validate_public_trajectory

def _event(ordinal: int, *, calls: int, elapsed: int, candidate: str = "a" * 64):
    return {
        "ordinal": ordinal,
        "phase": "search",
        "candidate_sha256": candidate,
        "observation_sha256": "b" * 64,
        "correct": True,
        "score": 0.5,
        "semantic_calls": calls,
        "transport_attempts": calls,
        "prompt_tokens": calls * 10,
        "completion_tokens": calls * 2,
        "elapsed_ms": elapsed,
        "usage_complete": True,
    }

class AutoResearchTrajectoryTest(unittest.TestCase):
    def test_accepts_complete_monotone_parent_trajectory(self):
        report = validate_public_trajectory(
            (_event(1, calls=1, elapsed=10), _event(2, calls=2, elapsed=20)),
            final_candidate_sha256="a" * 64,
        )
        self.assertEqual(2, report["event_count"])
        self.assertEqual(20, report["final_resources"]["elapsed_ms"])

    def test_rejects_missing_usage_decrease_and_unbound_final(self):
        incomplete = _event(1, calls=1, elapsed=10)
        incomplete["usage_complete"] = False
        with self.assertRaisesRegex(ValueError, "incomplete"):
            validate_public_trajectory((incomplete,), final_candidate_sha256="a" * 64)

        with self.assertRaisesRegex(ValueError, "decreased"):
            validate_public_trajectory(
                (_event(1, calls=2, elapsed=10), _event(2, calls=1, elapsed=20)),
                final_candidate_sha256="a" * 64,
            )

        with self.assertRaisesRegex(ValueError, "lacks"):
            validate_public_trajectory(
                (_event(1, calls=1, elapsed=10),),
                final_candidate_sha256="c" * 64,
            )

if __name__ == "__main__":
    unittest.main()





