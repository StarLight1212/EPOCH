import json
import tempfile
import unittest
from dataclasses import replace
from hashlib import sha256
from pathlib import Path

from epoch.runtime.runtime_admission import (
    load_runtime_stress_inputs,
    replay_runtime_stress,
)
from epoch.control.task import (
    ArtifactContract,
    HoldoutCommitment,
    ResearchTaskPackage,
    ResourceLimits,
)
from epoch.core.canonical import canonical_json

def _fixture(root: Path, instances: list) -> tuple[ResearchTaskPackage, Path, Path]:
    relative = "private/runtime-stress/task.json"
    payload = {
        "format": "epoch-runtime-stress-inputs",
        "version": 1,
        "task_id": "task",
        "instances": instances,
    }
    path = root / relative
    path.parent.mkdir(parents=True)
    path.write_text(canonical_json(payload) + "\n", encoding="utf-8")
    task = ResearchTaskPackage(
        "epoch-research-task",
        1,
        "task",
        "family",
        "development",
        "question",
        "a" * 64,
        ("experiment.py",),
        ("python3", "experiment.py"),
        "private/holdouts/task.json",
        ArtifactContract("experiment.py", ("experiment.py",), (), ("experiment.py",)),
        ResourceLimits(1, 1, 1, 1, 1, 1, 0, 1, 1),
        HoldoutCommitment("sha256", "b" * 64, 1),
        {
            "runtime_stress": {
                "algorithm": "sha256",
                "digest": sha256(path.read_bytes()).hexdigest(),
                "item_count": len(instances),
                "relative_path": relative,
            }
        },
    )
    candidate = root / "experiment.py"
    candidate.write_text("def solve(value):\n    return value + 1\n", encoding="utf-8")
    api = root / "epoch_task_api.py"
    api.write_text("", encoding="utf-8")
    return task, candidate, api

class RuntimeAdmissionTest(unittest.TestCase):
    def test_double_replay_uses_only_committed_unlabeled_inputs(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            task, candidate, api = _fixture(root, [1, 2, 3])

            result = replay_runtime_stress(task, candidate, api, root)

            self.assertEqual(3, result.item_count)
            self.assertEqual(result.replay_hashes[0], result.replay_hashes[1])
            self.assertTrue(result.replayed)

    def test_rejects_labels_and_commitment_mismatch(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            task, _, _ = _fixture(root, [{"expected": 1}])
            with self.assertRaisesRegex(ValueError, "labels"):
                load_runtime_stress_inputs(task, root)

            task, _, _ = _fixture(root / "other", [1])
            bad = replace(
                task,
                metadata={
                    "runtime_stress": {
                        **task.metadata["runtime_stress"],
                        "digest": "0" * 64,
                    }
                },
            )
            with self.assertRaisesRegex(ValueError, "commitment mismatch"):
                load_runtime_stress_inputs(bad, root / "other")

if __name__ == "__main__":
    unittest.main()





