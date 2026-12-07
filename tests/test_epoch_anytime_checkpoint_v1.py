import json
from pathlib import Path
import tempfile
import unittest

from epoch.runtime.anytime_checkpoint_v1 import AnytimeCheckpointStore

class AnytimeCheckpointTests(unittest.TestCase):
    def test_atomic_best_checkpoint_and_restore(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            first = root / "first.py"
            better = root / "better.py"
            later_tie = root / "tie.py"
            first.write_text("def solve(x): return 1\n")
            better.write_text("def solve(x): return 2\n")
            later_tie.write_text("def solve(x): return 3\n")
            store = AnytimeCheckpointStore(root)
            self.assertTrue(store.retain(first, score=0.5, phase="search", evaluation_ordinal=1))
            self.assertTrue(store.retain(better, score=0.6, phase="search", evaluation_ordinal=2))
            self.assertFalse(store.retain(later_tie, score=0.6, phase="search", evaluation_ordinal=3))
            target = root / "experiment.py"
            record_path = root / "research-record.json"
            record = store.restore(target, record_path=record_path, method="fixture")
            self.assertEqual(target.read_text(), better.read_text())
            self.assertEqual(record["selected_public_score"], 0.6)
            self.assertEqual(json.loads(record_path.read_text()), record)

if __name__ == "__main__":
    unittest.main()





