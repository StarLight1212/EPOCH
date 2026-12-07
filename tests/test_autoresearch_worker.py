import json
import os
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
import subprocess

from epoch.runtime.worker import (
    EvaluationContractError,
    PublicObservation,
    _evaluate_candidate,
    _prompt,
    extract_fenced_python_program,
    openai_http_transport,
    parse_research_proposal,
    run_epoch_research,
)

def workspace(root: Path, *, calls: int = 3, executions: int = 4) -> dict:
    (root / "README.md").write_text("Improve value().\n")
    (root / "program.py").write_text("def value():\n    return 1\n")
    (root / "evaluate.py").write_text(
        "import json\nfrom program import value\n"
        "v=value()\nprint(json.dumps({'correct': type(v) is int and 0 <= v <= 10, 'score': v/10}))\n"
    )
    payload = {
        "format": "epoch-research-task-public-view",
        "version": 1,
        "task_id": "worker-fixture",
        "family": "algorithm-engineering",
        "split": "development",
        "question": "Improve value() using only the supplied public evidence.",
        "workspace_hash": "a" * 64,
        "public_files": ["README.md", "evaluate.py", "program.py"],
        "public_evaluator": ["python3", "evaluate.py"],
        "artifact_contract": {
            "candidate_path": "program.py",
            "editable_paths": ["program.py"],
            "immutable_paths": ["README.md", "evaluate.py"],
            "required_outputs": ["program.py", "research-record.json"],
        },
        "limits": {
            "semantic_calls": calls,
            "tokens": 12000,
            "candidates": calls,
            "public_executions": executions,
            "verifier_executions": 2,
            "cpu_ms": 30000,
            "accelerator_ms": 0,
            "peak_memory_mb": 512,
            "wall_ms": 60000,
        },
        "holdout_commitment": {"algorithm": "sha256", "digest": "b" * 64, "item_count": 8},
        "metadata": {"objective_direction": "maximize", "normalizer": 1.0},
    }
    (root / "task.json").write_text(json.dumps(payload), encoding="utf-8")
    return payload

class ScriptedTransport:
    def __init__(self, responses):
        self.responses = list(responses)
        self.messages = []

    def __call__(self, messages):
        self.messages.append(messages)
        return self.responses.pop(0)

class AutoResearchWorkerTest(unittest.TestCase):
    def test_declared_900_second_timeout_is_dispatched_unchanged(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            task = workspace(root)
            task["metadata"]["replay_timeout_seconds"] = 900
            task["limits"]["wall_ms"] = 6_420_000
            with patch(
                "epoch.runtime.worker.subprocess.run",
                return_value=subprocess.CompletedProcess(
                    [], 0, '{"correct":true,"score":0.5}\n', ""
                ),
            ) as run:
                observation = _evaluate_candidate(
                    root, task, (root / "program.py").read_text()
                )
            self.assertTrue(observation.correct)
            self.assertEqual(900.0, run.call_args.kwargs["timeout"])
            self.assertEqual(6_420_000, task["limits"]["wall_ms"])

    def test_invalid_timeout_is_infrastructure_error_before_model_call(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            task = workspace(root)
            task["metadata"]["replay_timeout_seconds"] = 900
            task["limits"]["wall_ms"] = 60_000
            transport = ScriptedTransport([])
            with self.assertRaises(EvaluationContractError):
                run_epoch_research(root, task, transport, seed=0)
            self.assertEqual([], transport.messages)

    def test_missing_public_support_is_not_scored_as_candidate_failure(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            task = workspace(root)
            (root / "README.md").unlink()
            with self.assertRaises(EvaluationContractError):
                _evaluate_candidate(root, task, (root / "program.py").read_text())

    def test_http_transport_uses_explicit_proxy_lease_or_legacy_default(self):
        calls = []

        class Response:
            def __enter__(self):
                return self

            def __exit__(self, *_args):
                return False

            def read(self):
                return json.dumps(
                    {"choices": [{"message": {"content": "response"}}]}
                ).encode("utf-8")

        def fake_urlopen(_request, *, timeout):
            calls.append(timeout)
            return Response()

        base = {
            "OPENAI_BASE_URL": "http://127.0.0.1:1/v1",
            "OPENAI_API_KEY": "dummy",
        }
        with patch.dict(
            os.environ,
            {**base, "EPOCH_PROXY_REQUEST_TIMEOUT_SECONDS": "600"},
            clear=True,
        ), patch("epoch.runtime.worker.urlopen", side_effect=fake_urlopen):
            self.assertEqual("response", openai_http_transport()([]))
        with patch.dict(os.environ, base, clear=True), patch(
            "epoch.runtime.worker.urlopen",
            side_effect=fake_urlopen,
        ):
            self.assertEqual("response", openai_http_transport()([]))

        self.assertEqual([600.0, 130.0], calls)

    def test_prompt_is_budget_aware_and_retains_recent_causal_evidence(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            task = workspace(root, calls=8, executions=16)
            task["limits"]["tokens"] = 32000
            (root / "README.md").write_text("public-evidence-" * 4000)
            history = [
                {
                    "iteration": index,
                    "analysis": f"analysis-{index}-" + "x" * 1000,
                    "hypothesis": f"hypothesis-{index}-" + "y" * 1000,
                    "expected_effect": "gain",
                    "failure_risk": "regression",
                    "candidate_sha256": f"{index:064x}",
                    "correct": index % 2 == 0,
                    "score": index / 10,
                    "decision": "accepted" if index == 7 else "rejected",
                    "observed_attribution": "objective_gain" if index == 7 else "objective_regression",
                }
                for index in range(1, 8)
            ]

            messages = _prompt(
                root,
                task,
                "def value():\n    return 9\n" + "# candidate\n" * 2000,
                PublicObservation(True, 0.9),
                history,
                seed=0,
                iteration=8,
            )

            user = messages[-1]["content"]
            self.assertLessEqual(len(user), 11200)
            payload = json.loads(user)
            self.assertGreaterEqual(len(payload["public_materials"]["README.md"]["content"]), 4000)
            self.assertEqual(7, payload["prior_experiment_summary"]["total"])
            self.assertEqual([6, 7], [item["iteration"] for item in payload["recent_experiments"]])
            self.assertIn("objective_gain", user)
            self.assertIn("sha256", user)

    def test_proposal_parser_accepts_json_or_fenced_json_and_rejects_missing_code(self):
        direct = parse_research_proposal(
            json.dumps(
                {
                    "analysis": "The public score rewards larger valid values.",
                    "hypothesis": "Return the largest valid value.",
                    "expected_effect": "Raise score.",
                    "failure_risk": "May violate range.",
                    "code": "def value():\n    return 10\n",
                }
            )
        )
        fenced = parse_research_proposal(
            "reasoning\n```json\n"
            + json.dumps(
                {
                    "analysis": "a",
                    "hypothesis": "h",
                    "expected_effect": "e",
                    "failure_risk": "r",
                    "code": "def value():\n    return 2\n",
                }
            )
            + "\n```"
        )
        self.assertIn("return 10", direct.code)
        self.assertIn("return 2", fenced.code)
        with self.assertRaisesRegex(ValueError, "proposal fields"):
            parse_research_proposal('{"hypothesis":"missing code"}')

    def test_fenced_python_fallback_accepts_only_complete_solve_program(self):
        recovered = extract_fenced_python_program(
            "analysis before code\n```python\n"
            "def solve(instance):\n    return instance\n"
            "```\nanalysis after code"
        )
        self.assertEqual("def solve(instance):\n    return instance\n", recovered)
        for invalid in (
            "```python\nx = 1\n```",
            "```python\ndef solve(:\n```",
            '```json\n{"code":"def solve(x): return x"}\n```',
        ):
            with self.assertRaises(ValueError):
                extract_fenced_python_program(invalid)

    def test_research_loop_executes_and_attributes_fenced_python_fallback(self):
        response = "analysis outside the contract\n```python\ndef solve(instance):\n    return instance\n```"
        transport = ScriptedTransport([response])
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            task = workspace(root, calls=1, executions=2)
            task["artifact_contract"]["candidate_path"] = "program.py"
            fenced = "```python\ndef value():\n    return 6\n\ndef solve(instance):\n    return instance\n```"
            transport = ScriptedTransport([fenced])
            result = run_epoch_research(root, task, transport, seed=0)
            self.assertEqual(0.6, result.best_score)
            record = json.loads((root / "research-record.json").read_text())
            self.assertEqual(
                "fenced_python_fallback",
                record["experiments"][0]["proposal_format"],
            )
            self.assertEqual("accepted", record["experiments"][0]["decision"])

    def test_unrecoverable_response_remains_invalid_without_execution(self):
        transport = ScriptedTransport(["```python\nx = 1\n```"])
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            task = workspace(root, calls=1, executions=2)
            result = run_epoch_research(root, task, transport, seed=0)
            self.assertEqual(1, result.public_executions)
            record = json.loads((root / "research-record.json").read_text())
            self.assertEqual("unrecoverable", record["experiments"][0]["proposal_format"])
            self.assertEqual("invalid", record["experiments"][0]["decision"])

    def test_research_loop_accepts_improvements_rejects_failures_and_exports_best(self):
        responses = [
            {
                "analysis": "The initial constant leaves objective headroom.",
                "hypothesis": "Increase the valid return value to five.",
                "expected_effect": "Score should rise to 0.5.",
                "failure_risk": "The type contract must remain integer.",
                "code": "def value():\n    return 5\n",
            },
            {
                "analysis": "The first change helped, but an aggressive type change may expose the boundary.",
                "hypothesis": "Try a string to test whether value alone matters.",
                "expected_effect": "Could reveal a permissive contract.",
                "failure_risk": "Likely invalid.",
                "code": "def value():\n    return '10'\n",
            },
            {
                "analysis": "The failed string confirms correctness is a hard prerequisite.",
                "hypothesis": "Use the largest valid integer.",
                "expected_effect": "Reach the public optimum.",
                "failure_risk": "A stricter unseen range could disagree.",
                "code": "def value():\n    return 10\n",
            },
        ]
        transport = ScriptedTransport([json.dumps(item) for item in responses])
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            task = workspace(root)

            result = run_epoch_research(root, task, transport, seed=7)

            self.assertEqual(1.0, result.best_score)
            self.assertTrue(result.best_correct)
            self.assertEqual(3, result.semantic_calls)
            self.assertEqual(4, result.public_executions)
            self.assertIn("return 10", (root / "program.py").read_text())
            record = json.loads((root / "research-record.json").read_text())
            self.assertEqual("epoch-evidence-loop-v1", record["method_architecture"])
            self.assertEqual(["accepted", "rejected", "accepted"], [item["decision"] for item in record["experiments"]])
            self.assertEqual("correctness_failure", record["experiments"][1]["observed_attribution"])
            self.assertNotIn("code", json.dumps(record))
            all_messages = json.dumps(transport.messages)
            self.assertIn("correctness_failure", all_messages)
            self.assertNotIn("hidden", all_messages.lower())

    def test_duplicate_or_invalid_proposals_consume_calls_but_not_execution_budget(self):
        responses = [
            json.dumps({
                "analysis": "no change", "hypothesis": "same", "expected_effect": "none", "failure_risk": "stagnation",
                "code": "def value():\n    return 1\n",
            }),
            json.dumps({
                "analysis": "syntax probe", "hypothesis": "invalid", "expected_effect": "none", "failure_risk": "syntax",
                "code": "def value(:\n    return 9\n",
            }),
        ]
        transport = ScriptedTransport(responses)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            task = workspace(root, calls=2, executions=2)

            result = run_epoch_research(root, task, transport, seed=0)

            self.assertEqual(2, result.semantic_calls)
            self.assertEqual(1, result.public_executions)
            record = json.loads((root / "research-record.json").read_text())
            self.assertEqual(["duplicate", "invalid"], [item["decision"] for item in record["experiments"]])

    def test_loop_stops_before_public_execution_cap_without_overcharging(self):
        response = json.dumps({
            "analysis": "improve", "hypothesis": "raise", "expected_effect": "up", "failure_risk": "range",
            "code": "def value():\n    return 2\n",
        })
        transport = ScriptedTransport([response, response, response])
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            task = workspace(root, calls=3, executions=1)

            result = run_epoch_research(root, task, transport, seed=0)

            self.assertEqual(0, result.semantic_calls)
            self.assertEqual(1, result.public_executions)
            self.assertEqual("public_execution_budget_exhausted", result.stop_reason)

if __name__ == "__main__":
    unittest.main()





