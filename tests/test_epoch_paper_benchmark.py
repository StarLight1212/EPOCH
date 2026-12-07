import unittest
from dataclasses import replace

from epoch.benchmarks.paper_benchmark import (
    MANUSCRIPT_PROTOCOL,
    validate_manuscript_protocol,
)


class ManuscriptProtocolTests(unittest.TestCase):
    def test_frozen_protocol_matches_paper(self):
        validate_manuscript_protocol(MANUSCRIPT_PROTOCOL)

    def test_unreported_experiment_drift_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "differs"):
            validate_manuscript_protocol(
                replace(
                    MANUSCRIPT_PROTOCOL,
                    algotune_tasks=(*MANUSCRIPT_PROTOCOL.algotune_tasks, "unreported"),
                )
            )


if __name__ == "__main__":
    unittest.main()
