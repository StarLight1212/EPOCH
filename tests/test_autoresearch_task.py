import json
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path

from epoch.control.task import (
    ArtifactContract,
    HoldoutCommitment,
    ResearchTaskPackage,
    ResourceLimits,
    load_research_task,
    seal_research_task,
)

def sample_task(**changes):
    task = ResearchTaskPackage(
        format="epoch-research-task",
        version=1,
        task_id="algo-dev-001",
        family="algorithm-engineering",
        split="development",
        question="Improve the objective without changing observable behavior.",
        workspace_hash="a" * 64,
        public_files=("README.md", "evaluate.py", "program.py"),
        public_evaluator=("python", "evaluate.py"),
        hidden_evaluator="hidden/evaluate.py",
        artifact_contract=ArtifactContract(
            candidate_path="program.py",
            editable_paths=("program.py",),
            immutable_paths=("README.md", "evaluate.py"),
            required_outputs=("program.py", "research-record.json"),
        ),
        limits=ResourceLimits(
            semantic_calls=8,
            tokens=32000,
            candidates=8,
            public_executions=16,
            verifier_executions=4,
            cpu_ms=120000,
            accelerator_ms=0,
            peak_memory_mb=2048,
            wall_ms=300000,
        ),
        holdout=HoldoutCommitment(
            algorithm="sha256", digest="b" * 64, item_count=32
        ),
        metadata={"license": "MIT", "source": "fresh-generated"},
    )
    return replace(task, **changes) if changes else task

class AutoResearchTaskTest(unittest.TestCase):
    def test_agent_view_exposes_one_public_boundary_and_only_holdout_commitment(self):
        view = sample_task().agent_view()

        self.assertEqual("algo-dev-001", view["task_id"])
        self.assertEqual(["python", "evaluate.py"], view["public_evaluator"])
        self.assertEqual("b" * 64, view["holdout_commitment"]["digest"])
        encoded = json.dumps(view, sort_keys=True)
        self.assertNotIn("hidden_evaluator", encoded)
        self.assertNotIn("hidden/evaluate.py", encoded)
        self.assertNotIn("holdout_items", encoded)

    def test_rejects_overlapping_or_unsafe_workspace_paths(self):
        with self.assertRaisesRegex(ValueError, "editable and immutable"):
            sample_task(
                artifact_contract=ArtifactContract(
                    candidate_path="src/program.py",
                    editable_paths=("src",),
                    immutable_paths=("src/evaluate.py",),
                    required_outputs=("src/program.py",),
                )
            )

        with self.assertRaisesRegex(ValueError, "safe relative POSIX"):
            sample_task(public_files=("../secret", "program.py"))

        with self.assertRaisesRegex(ValueError, "safe relative POSIX"):
            sample_task(hidden_evaluator="/tmp/hidden.py")

    def test_rejects_invalid_identifiers_commands_hashes_and_limits(self):
        with self.assertRaisesRegex(ValueError, "task_id"):
            sample_task(task_id="Algo Task")
        with self.assertRaisesRegex(ValueError, "public evaluator"):
            sample_task(public_evaluator=())
        with self.assertRaisesRegex(ValueError, "workspace_hash"):
            sample_task(workspace_hash="not-a-hash")
        with self.assertRaisesRegex(ValueError, "semantic_calls"):
            sample_task(limits=replace(sample_task().limits, semantic_calls=0))
        with self.assertRaisesRegex(ValueError, "accelerator_ms"):
            sample_task(limits=replace(sample_task().limits, accelerator_ms=-1))

    def test_candidate_must_be_public_editable_and_declared_as_output(self):
        with self.assertRaisesRegex(ValueError, "candidate path"):
            sample_task(
                artifact_contract=replace(
                    sample_task().artifact_contract,
                    candidate_path="other.py",
                )
            )

    def test_round_trip_preserves_canonical_task_hash(self):
        task = sample_task()
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "task.json"
            path.write_text(task.canonical_json() + "\n", encoding="utf-8")
            loaded = load_research_task(path)

        self.assertEqual(task, loaded)
        self.assertEqual(seal_research_task(task), seal_research_task(loaded))
        self.assertEqual(64, len(seal_research_task(task)))

    def test_rejects_unknown_format_version_and_extra_fields(self):
        payload = json.loads(sample_task().canonical_json())
        for key, value, message in (
            ("format", "other", "epoch-research-task"),
            ("version", 2, "version 1"),
        ):
            broken = dict(payload)
            broken[key] = value
            with tempfile.TemporaryDirectory() as directory:
                path = Path(directory) / "task.json"
                path.write_text(json.dumps(broken), encoding="utf-8")
                with self.assertRaisesRegex(ValueError, message):
                    load_research_task(path)

        payload["unexpected"] = True
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "task.json"
            path.write_text(json.dumps(payload), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "unknown fields"):
                load_research_task(path)

if __name__ == "__main__":
    unittest.main()





