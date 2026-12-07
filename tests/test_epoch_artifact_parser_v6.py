import json,unittest
from epoch.runtime.artifact_parser_v6 import parse_artifact

class ArtifactParserTests(unittest.TestCase):
    def test_numeric_risk_metadata_does_not_discard_valid_code(self):
        code,form=parse_artifact(json.dumps({'code':'def solve(x): return x','failure_risk':0.2}))
        self.assertEqual(form,'json_code');self.assertIn('def solve',code)

    def test_native_python_fence_is_a_valid_artifact(self):
        code,form=parse_artifact('Proposal:\n```python\ndef solve(x):\n return x\n```')
        self.assertEqual(form,'python_fence')

    def test_ambiguous_or_invalid_artifacts_are_not_guessed(self):
        for text in ['```python\nx=1\n```\n```python\nx=2\n```','This is prose, not Python.',json.dumps({'code':3})]:
            with self.assertRaises(ValueError):parse_artifact(text)

    def test_plain_python_remains_subject_to_later_execution_and_source_audit(self):
        code,form=parse_artifact('def solve(x):\n raise ValueError()')
        self.assertEqual(form,'python_program')
        self.assertIn('raise ValueError',code)

if __name__=='__main__':
    unittest.main()





