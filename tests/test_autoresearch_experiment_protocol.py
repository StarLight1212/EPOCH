import json
import os
import subprocess
import sys
import tempfile
import unittest
from hashlib import sha256
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import ProxyHandler, Request, build_opener

from epoch.runtime.experiment_protocol import (
    CandidatePolicyError,
    CandidateReplayError,
    ExperimentSupervisor,
    PublicObservation,
    replay_candidate,
    replay_candidate_measured,
    task_api_source,
)
import epoch.runtime.experiment_api_template as autoresearch_experiment_api_template
def _workspace(root: Path, source: str | None = None) -> Path:
    (root / "epoch_task_api.py").write_text(task_api_source(), encoding="utf-8")
    (root / "experiment.py").write_text(
        source
        or (
            "from epoch_task_api import run_public\n\n"
            "def solve(value):\n"
            "    return value\n\n"
            "if __name__ == '__main__':\n"
            "    run_public(solve)\n"
        ),
        encoding="utf-8",
    )
    return root

def _identity_score(outputs: tuple[object, ...]) -> PublicObservation:
    expected = (0, 1, 2)
    hits = sum(observed == target for observed, target in zip(outputs, expected))
    return PublicObservation(True, hits / len(expected))

class CommonExperimentProtocolTest(unittest.TestCase):
    def test_public_api_timeout_can_follow_the_cell_deadline(self):
        previous = os.environ.get("EPOCH_PUBLIC_EVAL_TIMEOUT_SECONDS")
        try:
            os.environ["EPOCH_PUBLIC_EVAL_TIMEOUT_SECONDS"] = "5860"
            self.assertEqual(
                5860.0,
                autoresearch_experiment_api_template._public_eval_timeout(),
            )
        finally:
            if previous is None:
                os.environ.pop("EPOCH_PUBLIC_EVAL_TIMEOUT_SECONDS", None)
            else:
                os.environ["EPOCH_PUBLIC_EVAL_TIMEOUT_SECONDS"] = previous

    def test_supervisor_replays_candidate_and_owns_phase_and_hash(self):
        with tempfile.TemporaryDirectory() as directory:
            workspace = _workspace(Path(directory))
            supervisor = ExperimentSupervisor(
                workspace,
                instances=(0, 1, 2),
                scorer=_identity_score,
                cap=2,
            )

            with supervisor.serve() as endpoint:
                environment = {**os.environ, **endpoint.child_environment()}
                first = subprocess.run(
                    [sys.executable, "experiment.py"],
                    cwd=workspace,
                    env=environment,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                supervisor.mark_search()
                second = subprocess.run(
                    [sys.executable, "experiment.py"],
                    cwd=workspace,
                    env=environment,
                    capture_output=True,
                    text=True,
                    check=False,
                )

            self.assertEqual(0, first.returncode, first.stderr)
            self.assertEqual(0, second.returncode, second.stderr)
            self.assertEqual(["initial", "search"], [event.phase for event in supervisor.events])
            digest = sha256((workspace / "experiment.py").read_bytes()).hexdigest()
            self.assertEqual([digest, digest], [event.candidate_sha256 for event in supervisor.events])
            self.assertTrue(all(event.correct for event in supervisor.events))
            self.assertEqual([1.0, 1.0], [event.score for event in supervisor.events])
            self.assertFalse((workspace / "public-executions.jsonl").exists())

    def test_supervisor_owns_monotone_resource_checkpoints(self):
        with tempfile.TemporaryDirectory() as directory:
            workspace = _workspace(Path(directory))
            checkpoints = iter(
                (
                    {
                        "semantic_calls": 1,
                        "transport_attempts": 1,
                        "prompt_tokens": 10,
                        "completion_tokens": 5,
                        "elapsed_ms": 20,
                        "usage_complete": True,
                    },
                    {
                        "semantic_calls": 2,
                        "transport_attempts": 3,
                        "prompt_tokens": 30,
                        "completion_tokens": 9,
                        "elapsed_ms": 50,
                        "usage_complete": True,
                    },
                )
            )
            supervisor = ExperimentSupervisor(
                workspace,
                instances=(0, 1, 2),
                scorer=_identity_score,
                cap=2,
                checkpoint=lambda: next(checkpoints),
            )

            supervisor.evaluate(workspace / "experiment.py")
            supervisor.evaluate(workspace / "experiment.py")

            self.assertEqual([1, 2], [event.semantic_calls for event in supervisor.events])
            self.assertEqual([15, 39], [event.prompt_tokens + event.completion_tokens for event in supervisor.events])
            self.assertEqual([20, 50], [event.elapsed_ms for event in supervisor.events])
            self.assertTrue(all(event.usage_complete for event in supervisor.events))

    def test_supervisor_rejects_decreasing_resource_checkpoints(self):
        with tempfile.TemporaryDirectory() as directory:
            workspace = _workspace(Path(directory))
            checkpoints = iter(
                (
                    {"semantic_calls": 1, "elapsed_ms": 20},
                    {"semantic_calls": 0, "elapsed_ms": 21},
                )
            )
            supervisor = ExperimentSupervisor(
                workspace,
                instances=(0, 1, 2),
                scorer=_identity_score,
                cap=2,
                checkpoint=lambda: next(checkpoints),
            )

            supervisor.evaluate(workspace / "experiment.py")
            with self.assertRaisesRegex(ValueError, "resources decreased"):
                supervisor.evaluate(workspace / "experiment.py")

    def test_candidate_cannot_submit_a_score_or_epoch_search_phase(self):
        with tempfile.TemporaryDirectory() as directory:
            workspace = _workspace(Path(directory))
            supervisor = ExperimentSupervisor(
                workspace,
                instances=(0, 1, 2),
                scorer=_identity_score,
                cap=2,
            )
            with supervisor.serve() as endpoint:
                environment = endpoint.child_environment()
                request = Request(
                    endpoint.url,
                    data=json.dumps(
                        {
                            "candidate": str(workspace / "experiment.py"),
                            "score": 1.0,
                            "phase": "search",
                        }
                    ).encode("utf-8"),
                    headers={
                        "Authorization": f"Bearer {environment['EPOCH_PUBLIC_EVAL_TOKEN']}",
                        "Content-Type": "application/json",
                    },
                    method="POST",
                )
                with self.assertRaises(HTTPError) as raised:
                    build_opener(ProxyHandler({})).open(request, timeout=2)

            self.assertEqual(400, raised.exception.code)
            self.assertEqual((), supervisor.events)

    def test_import_guard_has_no_data_or_metric_side_effect(self):
        with tempfile.TemporaryDirectory() as directory:
            workspace = _workspace(Path(directory))
            environment = {
                **os.environ,
                "EPOCH_REPLAY_IMPORT": "1",
                "PYTHONPATH": str(workspace),
            }

            completed = subprocess.run(
                [sys.executable, "-c", "import experiment"],
                cwd=workspace,
                env=environment,
                capture_output=True,
                text=True,
                check=False,
            )

            self.assertEqual(0, completed.returncode, completed.stderr)
            self.assertEqual("", completed.stdout)
            self.assertFalse((workspace / "working").exists())
            self.assertFalse((workspace / "final_info.json").exists())

    def test_replay_runs_each_instance_in_a_clean_process_and_rejects_forbidden_imports(self):
        with tempfile.TemporaryDirectory() as directory:
            workspace = _workspace(
                Path(directory),
                "def solve(value):\n    return value + 1\n",
            )
            self.assertEqual(
                (2, 3),
                replay_candidate(workspace / "experiment.py", (1, 2)),
            )

            (workspace / "experiment.py").write_text(
                "import subprocess\n\ndef solve(value):\n    return value\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(CandidatePolicyError, "subprocess"):
                replay_candidate(workspace / "experiment.py", (1,))

    def test_replay_rejects_process_and_file_capability_modules(self):
        cases = (
            ("import os\n\ndef solve(value):\n    return os.getcwd()\n", "os"),
            (
                "from pathlib import Path\n\ndef solve(value):\n    return Path('x').read_text()\n",
                "pathlib",
            ),
        )
        for source, module in cases:
            with self.subTest(module=module), tempfile.TemporaryDirectory() as directory:
                workspace = _workspace(Path(directory), source)
                with self.assertRaisesRegex(CandidatePolicyError, module):
                    replay_candidate(workspace / "experiment.py", (1,))

    def test_replay_timeout_is_a_candidate_error(self):
        with tempfile.TemporaryDirectory() as directory:
            workspace = _workspace(
                Path(directory),
                "def solve(value):\n    while True:\n        pass\n",
            )
            with self.assertRaisesRegex(CandidateReplayError, "timed out"):
                replay_candidate(
                    workspace / "experiment.py", (1,), timeout_seconds=0.01
                )

    def test_measured_replay_owns_clock_and_returns_repeat_timings(self):
        with tempfile.TemporaryDirectory() as directory:
            workspace = _workspace(
                Path(directory),
                "def solve(value):\n    return {'value': value + 1}\n",
            )
            replay = replay_candidate_measured(
                workspace / "experiment.py",
                (1, 2),
                warmups=1,
                repetitions=3,
            )
            self.assertEqual(({"value": 2}, {"value": 3}), tuple(row["result"] for row in replay))
            self.assertTrue(all(len(row["elapsed_ns"]) == 3 for row in replay))
            self.assertTrue(all(value > 0 for row in replay for value in row["elapsed_ns"]))

    def test_measured_replay_resolves_each_instance_lazily(self):
        with tempfile.TemporaryDirectory() as directory:
            workspace = _workspace(
                Path(directory),
                "def solve(value):\n    return {'value': value['resolved'] + 1}\n",
            )
            seen = []

            def resolve(value):
                seen.append(value)
                return {"resolved": value * 10}

            replay = replay_candidate_measured(
                workspace / "experiment.py",
                (2, 3),
                warmups=0,
                repetitions=1,
                instance_resolver=resolve,
            )
            self.assertEqual([2, 3], seen)
            self.assertEqual(
                ({"value": 21}, {"value": 31}),
                tuple(row["result"] for row in replay),
            )

    def test_measured_replay_binds_immutable_support_root_for_native_copies(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            support = root / "workspace"
            support.mkdir()
            (support / "official_helper.py").write_text(
                "def transform(value):\n    return value * 3\n",
                encoding="utf-8",
            )
            native = root / "native-copy"
            native.mkdir()
            candidate = native / "experiment.py"
            candidate.write_text(
                "from official_helper import transform\n\n"
                "def solve(value):\n    return transform(value)\n",
                encoding="utf-8",
            )
            replay = replay_candidate_measured(
                candidate,
                (7,),
                warmups=0,
                repetitions=1,
                support_root=support,
            )
            self.assertEqual(21, replay[0]["result"])

    def test_measured_replay_isolates_module_cache_across_warmup_and_timings(self):
        with tempfile.TemporaryDirectory() as directory:
            workspace = _workspace(
                Path(directory),
                "cache = {}\n\ndef solve(value):\n"
                "    if value in cache:\n        return {'value': value, 'cache_hit': True}\n"
                "    cache[value] = value\n"
                "    return {'value': value, 'cache_hit': False}\n",
            )
            replay = replay_candidate_measured(
                workspace / "experiment.py",
                (1,),
                warmups=1,
                repetitions=2,
            )
            self.assertEqual(
                {"value": 1, "cache_hit": False},
                replay[0]["result"],
            )

if __name__ == "__main__":
    unittest.main()




