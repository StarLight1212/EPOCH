import unittest
from dataclasses import replace

from epoch.control.manifest import (
    BenchmarkManifest,
    GateBinding,
    GateThresholds,
    MethodBinding,
    TaskAssignment,
    archive_opened_confirmation,
    seal_manifest,
    transition_manifest,
    verify_manifest,
)

METHODS = (
    "epoch",
    "ai-scientist-v1",
    "ai-scientist-v2",
    "openevolve",
    "adaevolve",
)

def task_assignment(family, split, index, offset=0):
    digit = (index + offset) % 10
    return TaskAssignment(
        task_id=f"{family}-{split}-{index}",
        task_hash=str(digit) * 64,
        family=family,
        split=split,
        source_fingerprint=str((digit + 1) % 10) * 64,
        solution_fingerprint=str((digit + 2) % 10) * 64,
    )

def manifest(**changes):
    tasks = (
        task_assignment("algorithm", "development", 1),
        task_assignment("algorithm", "confirmation", 4),
        task_assignment("ml", "development", 7),
        task_assignment("ml", "confirmation", 10),
    )
    value = BenchmarkManifest(
        format="epoch-autoresearch-manifest",
        version=1,
        benchmark_id="epoch-rdb-v1",
        phase="BENCHMARK_CONFIRMATION",
        tasks=tasks,
        methods=tuple(MethodBinding(name, str(index + 3) * 40, str(index + 4) * 64) for index, name in enumerate(METHODS)),
        thresholds=GateThresholds(
            confidence_level=0.95,
            min_strict_family_wins=2,
            family_noninferiority_margin=0.05,
            required_replay_rate=1.0,
            max_false_discovery_delta=0.0,
        ),
        baseline_lock_hash="a" * 64,
        opened_confirmation_task_ids=(),
        gate=None,
        parent_manifest_hash=None,
    )
    return replace(value, **changes) if changes else value

class AutoResearchManifestTest(unittest.TestCase):
    def test_manifest_seal_detects_any_threshold_or_task_change(self):
        value = manifest()
        seal = seal_manifest(value)

        self.assertTrue(verify_manifest(value, seal))
        changed = replace(
            value,
            thresholds=replace(value.thresholds, family_noninferiority_margin=0.1),
        )
        self.assertFalse(verify_manifest(changed, seal))
        self.assertNotEqual(seal_manifest(changed).manifest_hash, seal.manifest_hash)

    def test_rejects_duplicates_cross_split_leakage_and_missing_methods(self):
        value = manifest()
        duplicate = replace(value.tasks[1], task_id=value.tasks[0].task_id)
        with self.assertRaisesRegex(ValueError, "duplicate task_id"):
            replace(value, tasks=(value.tasks[0], duplicate, *value.tasks[2:]))

        leaked = replace(value.tasks[1], source_fingerprint=value.tasks[0].source_fingerprint)
        with self.assertRaisesRegex(ValueError, "source_fingerprint"):
            replace(value, tasks=(value.tasks[0], leaked, *value.tasks[2:]))

        with self.assertRaisesRegex(ValueError, "five reported methods"):
            replace(value, methods=value.methods[:-1])

    def test_cases_cannot_unlock_without_bound_passing_five_method_gate(self):
        value = manifest()
        failed = GateBinding(
            report_hash="b" * 64,
            matrix_hash="c" * 64,
            passed=False,
            methods=METHODS,
            families=("algorithm", "ml"),
        )
        with self.assertRaisesRegex(ValueError, "passing method gate"):
            transition_manifest(value, "CASES_UNLOCKED", gate=failed)

        missing_baseline = replace(failed, passed=True, methods=METHODS[:-1])
        with self.assertRaisesRegex(ValueError, "five-method"):
            transition_manifest(value, "CASES_UNLOCKED", gate=missing_baseline)

        passed = replace(failed, passed=True)
        unlocked = transition_manifest(value, "CASES_UNLOCKED", gate=passed)
        self.assertEqual("CASES_UNLOCKED", unlocked.phase)
        self.assertTrue(unlocked.gate.passed)
        self.assertEqual(seal_manifest(value).manifest_hash, unlocked.parent_manifest_hash)

    def test_opened_confirmation_can_never_be_reclassified_as_development(self):
        value = manifest()
        task_id = value.tasks[1].task_id
        opened = archive_opened_confirmation(value, task_id)
        self.assertEqual((task_id,), opened.opened_confirmation_task_ids)

        reclassified = tuple(
            replace(item, split="development") if item.task_id == task_id else item
            for item in opened.tasks
        )
        with self.assertRaisesRegex(ValueError, "opened confirmation"):
            replace(opened, tasks=reclassified)

        with self.assertRaisesRegex(ValueError, "confirmation task"):
            archive_opened_confirmation(value, value.tasks[0].task_id)

    def test_every_family_requires_development_and_confirmation_assignments(self):
        value = manifest()
        only_development = tuple(item for item in value.tasks if not (item.family == "ml" and item.split == "confirmation"))
        with self.assertRaisesRegex(ValueError, "both development and confirmation"):
            replace(value, tasks=only_development)

        calibration = replace(
            value,
            phase="BENCHMARK_CALIBRATION",
            tasks=tuple(item for item in value.tasks if item.split == "development"),
        )
        self.assertEqual({"development"}, {item.split for item in calibration.tasks})

if __name__ == "__main__":
    unittest.main()



