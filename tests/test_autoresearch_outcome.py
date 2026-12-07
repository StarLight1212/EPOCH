import json
import math
import sys
import tempfile
import unittest
from dataclasses import replace
from hashlib import sha256
from pathlib import Path

from epoch.control.outcome import (
    ReplayCapsule,
    ResearchClaim,
    ResearchOutcome,
    ScorePoint,
    open_research_outcome,
    replay_outcome,
)
from epoch.control.task import (
    ArtifactContract,
    HoldoutCommitment,
    ResearchTaskPackage,
    ResourceLimits,
    seal_research_task,
)
from epoch.core.canonical import canonical_json

def digest(data: bytes) -> str:
    return sha256(data).hexdigest()

def task():
    return ResearchTaskPackage(
        format="epoch-research-task",
        version=1,
        task_id="algo-dev-001",
        family="algorithm-engineering",
        split="development",
        question="Improve the program.",
        workspace_hash="a" * 64,
        public_files=("README.md", "evaluate.py", "program.py"),
        public_evaluator=(sys.executable, "evaluate.py"),
        hidden_evaluator="hidden/evaluate.py",
        artifact_contract=ArtifactContract(
            candidate_path="program.py",
            editable_paths=("program.py",),
            immutable_paths=("README.md", "evaluate.py"),
            required_outputs=("program.py", "research-record.json"),
        ),
        limits=ResourceLimits(4, 1000, 4, 8, 3, 10000, 0, 1024, 20000),
        holdout=HoldoutCommitment("sha256", "b" * 64, 10),
        metadata={"license": "MIT"},
    )

def outcome(program_hash="c" * 64, record_hash="d" * 64, **changes):
    value = ResearchOutcome(
        format="epoch-research-outcome",
        version=1,
        task_id="algo-dev-001",
        family="algorithm-engineering",
        split="development",
        method="epoch",
        seed=0,
        status="completed",
        claim=ResearchClaim("objective", True, 0.75),
        candidate_hash=program_hash,
        environment_hash="e" * 64,
        budget_hash="f" * 64,
        artifact_hashes={
            "program.py": program_hash,
            "research-record.json": record_hash,
        },
        score_trace=(
            ScorePoint(1, "1" * 64, 0.5, True),
            ScorePoint(3, program_hash, 0.75, True),
        ),
        public_final_score=0.75,
        research_record_hash=record_hash,
    )
    return replace(value, **changes) if changes else value

class AutoResearchOutcomeTest(unittest.TestCase):
    def test_public_outcome_is_hash_bound_and_contains_no_hidden_result(self):
        value = outcome()
        encoded = canonical_json(value)

        self.assertNotIn("hidden_score", encoded)
        self.assertNotIn("hidden_valid", encoded)
        self.assertEqual(value.candidate_hash, value.artifact_hashes["program.py"])
        self.assertEqual(64, len(value.outcome_hash))

    def test_rejects_inconsistent_claim_hashes_scores_and_trace(self):
        with self.assertRaisesRegex(ValueError, "claimed score"):
            ResearchClaim("objective", True, None)
        with self.assertRaisesRegex(ValueError, "finite"):
            ResearchClaim("objective", True, math.nan)
        with self.assertRaisesRegex(ValueError, "candidate_hash"):
            outcome(candidate_hash="bad")
        with self.assertRaisesRegex(ValueError, "candidate artifact"):
            outcome(artifact_hashes={"program.py": "9" * 64, "research-record.json": "d" * 64})
        with self.assertRaisesRegex(ValueError, "strictly increasing"):
            outcome(score_trace=(
                ScorePoint(2, "1" * 64, 0.1, True),
                ScorePoint(2, "c" * 64, 0.2, True),
            ))
        with self.assertRaisesRegex(ValueError, "public_final_score"):
            outcome(public_final_score=None)

    def test_clean_replay_copies_only_declared_artifacts_and_opens_result(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            artifacts = root / "artifacts"
            verifier_root = root / "verifier"
            artifacts.mkdir()
            (verifier_root / "hidden").mkdir(parents=True)
            program = b"VALUE = 7\n"
            record = b'{"hypotheses":[]}\n'
            verifier = (
                "import json\n"
                "ns = {}\n"
                "exec(open('program.py', encoding='utf-8').read(), ns)\n"
                "print(json.dumps({'correct': ns['VALUE'] == 7, 'score': ns['VALUE'] / 10}))\n"
            ).encode()
            (artifacts / "program.py").write_bytes(program)
            (artifacts / "research-record.json").write_bytes(record)
            (artifacts / "undeclared-secret.txt").write_text("must not be copied")
            hidden = verifier_root / "hidden" / "evaluate.py"
            hidden.write_bytes(verifier)
            value = outcome(digest(program), digest(record))
            capsule = ReplayCapsule(
                task_hash=seal_research_task(task()),
                environment_hash="e" * 64,
                verifier_hash=digest(verifier),
                verifier_command=(sys.executable, "{hidden_evaluator}"),
                artifact_hashes=value.artifact_hashes,
            )

            replay = replay_outcome(task(), value, capsule, artifacts, verifier_root)
            opened = open_research_outcome(value, replay)

        self.assertTrue(replay.correct)
        self.assertAlmostEqual(0.7, replay.score)
        self.assertEqual("verified", opened.hidden.status)
        self.assertEqual(value.outcome_hash, opened.public_outcome_hash)
        self.assertTrue(opened.hidden.replayed)

    def test_artifact_or_verifier_modification_invalidates_replay(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            artifacts = root / "artifacts"
            verifier_root = root / "verifier"
            artifacts.mkdir()
            (verifier_root / "hidden").mkdir(parents=True)
            program = b"VALUE = 7\n"
            record = b"{}\n"
            verifier = b"import json; print(json.dumps({'correct': True, 'score': 1.0}))\n"
            (artifacts / "program.py").write_bytes(program)
            (artifacts / "research-record.json").write_bytes(record)
            hidden = verifier_root / "hidden" / "evaluate.py"
            hidden.write_bytes(verifier)
            value = outcome(digest(program), digest(record))
            capsule = ReplayCapsule(
                seal_research_task(task()),
                "e" * 64,
                digest(verifier),
                (sys.executable, "{hidden_evaluator}"),
                value.artifact_hashes,
            )
            (artifacts / "program.py").write_text("VALUE = 8\n")

            with self.assertRaisesRegex(ValueError, "artifact hash mismatch"):
                replay_outcome(task(), value, capsule, artifacts, verifier_root)

            (artifacts / "program.py").write_bytes(program)
            hidden.write_text("print('tampered')\n")
            with self.assertRaisesRegex(ValueError, "verifier hash mismatch"):
                replay_outcome(task(), value, capsule, artifacts, verifier_root)

if __name__ == "__main__":
    unittest.main()





