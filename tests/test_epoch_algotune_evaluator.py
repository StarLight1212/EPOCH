import base64
import unittest

from epoch.adapters.algotune.evaluator import (
    _prepare_result,
    candidate_algotune_instance,
    score_measured_algotune,
)

class EpochAlgoTuneEvaluatorTest(unittest.TestCase):
    def records(self):
        return [
            {"task_id": "svm", "instance": {"task_id": "svm", "problem": {"x": 1}}, "reference_ns": [90, 100, 110]},
            {"task_id": "svm", "instance": {"task_id": "svm", "problem": {"x": 2}}, "reference_ns": [180, 200, 220]},
        ]

    def outputs(self):
        return (
            {"result": {"ok": 1}, "elapsed_ns": [45, 50, 55]},
            {"result": {"ok": 2}, "elapsed_ns": [90, 100, 110]},
        )

    def test_two_x_speedup_is_correct_and_above_baseline(self):
        observation = score_measured_algotune(
            self.records(), self.outputs(), validator=lambda task, cases: [True, True]
        )
        self.assertTrue(observation.correct)
        self.assertAlmostEqual(0.625, observation.score)

    def test_any_invalid_solution_fails_closed(self):
        observation = score_measured_algotune(
            self.records(), self.outputs(), validator=lambda task, cases: [True, False]
        )
        self.assertFalse(observation.correct)
        self.assertEqual(0.0, observation.score)

    def test_candidate_cannot_supply_its_own_reference_timing(self):
        outputs = list(self.outputs())
        outputs[0] = dict(outputs[0], reference_ns=[1])
        observation = score_measured_algotune(
            self.records(), tuple(outputs), validator=lambda task, cases: [True, True]
        )
        self.assertFalse(observation.correct)

    def test_bytes_candidate_view_and_aes_result_contract_are_json_safe(self):
        instance = candidate_algotune_instance(
            {
                "task_id": "aes_gcm_encryption",
                "problem": {
                    "key": b"0123456789abcdef",
                    "nonce": b"0123456789ab",
                    "plaintext": b"payload",
                    "associated_data": b"",
                },
            }
        )
        self.assertEqual(
            base64.b64encode(b"payload").decode("ascii"),
            instance["problem"]["plaintext"]["__epoch_bytes_b64__"],
        )
        result = _prepare_result(
            "aes_gcm_encryption",
            {
                "ciphertext_b64": base64.b64encode(b"ciphertext").decode("ascii"),
                "tag_b64": base64.b64encode(b"tag").decode("ascii"),
            },
        )
        self.assertEqual({"ciphertext": b"ciphertext", "tag": b"tag"}, result)

    def test_aes_validation_is_streamed_one_case_at_a_time(self):
        records = [
            {
                "task_id": "aes_gcm_encryption",
                "instance": {"task_id": "aes_gcm_encryption", "problem": {"row": index}},
                "reference_ns": [100],
            }
            for index in range(3)
        ]
        outputs = tuple(
            {"result": {"ciphertext_b64": "", "tag_b64": ""}, "elapsed_ns": [100]}
            for _ in records
        )
        batch_sizes = []

        def validator(task_id, cases):
            self.assertEqual("aes_gcm_encryption", task_id)
            batch_sizes.append(len(cases))
            return [True] * len(cases)

        observation = score_measured_algotune(records, outputs, validator=validator)
        self.assertTrue(observation.correct)
        self.assertEqual([1, 1, 1], batch_sizes)

    def test_communicability_json_keys_are_restored_for_official_verifier(self):
        result = _prepare_result(
            "communicability",
            {
                "communicability": {
                    "0": {"0": 1.0, "1": 0.25},
                    "1": {"0": 0.25, "1": 1.0},
                }
            },
        )
        self.assertEqual(
            {
                "communicability": {
                    0: {0: 1.0, 1: 0.25},
                    1: {0: 0.25, 1: 1.0},
                }
            },
            result,
        )

if __name__ == "__main__":
    unittest.main()





