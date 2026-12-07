import tempfile
import unittest
from pathlib import Path

from epoch.core.evidence_bundle import build_evidence_index, verify_evidence_index

class EvidenceBundleTests(unittest.TestCase):
    def test_index_replays_and_detects_content_corruption(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            first = root / "first.txt"
            second = root / "second.bin"
            first.write_text("proof\n", encoding="utf-8")
            second.write_bytes(b"\x00\x01")
            index = build_evidence_index(
                [second, first], workspace=root, metadata={"claim": "calibration"}
            )
            self.assertEqual(verify_evidence_index(index), index)
            first.write_text("corrupt\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                verify_evidence_index(index)

    def test_index_hash_detects_descriptor_corruption(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            artifact = root / "artifact"
            artifact.write_bytes(b"x")
            index = build_evidence_index([artifact], workspace=root, metadata={})
            index["artifact_count"] = 2
            with self.assertRaises(ValueError):
                verify_evidence_index(index)

if __name__ == "__main__":
    unittest.main()





