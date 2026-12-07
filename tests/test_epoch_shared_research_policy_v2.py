import unittest
from dataclasses import replace
from epoch.core.research_policy_v2 import Budget, Observation, ProposalBudgetExhausted, artifact_hash, run_policy

class Adapter:
    # Engineering-only deterministic fixture. These observations are not paper data.
    def __init__(self, proposals, *, bad_challenge=(), bad_proof=(), scope='public'):
        self.proposals = iter(proposals)
        self.views = []
        self.calls = []
        self.bad_challenge, self.bad_proof, self.scope = bad_challenge, bad_proof, scope

    def propose(self, view):
        self.views.append(view)
        return next(self.proposals)

    def outcome(self, kind, artifact, bad):
        self.calls.append((kind, artifact))
        return Observation(artifact_hash(artifact), 'a'*64, 'b'*64, self.scope,
                           'method_failure' if artifact in bad else 'valid', float(artifact),
                           'engineering_fixture_only', 'executed fixture predicate')

    def evaluate(self, artifact): return self.outcome('evaluate', artifact, ())
    def challenge(self, artifact): return self.outcome('challenge', artifact, self.bad_challenge)
    def verify(self, artifact): return self.outcome('verify', artifact, self.bad_proof)

class SharedPolicyTests(unittest.TestCase):
    def test_early_exit_refunds_actual_cost_without_changing_endpoint(self):
        class EarlyExit(Adapter):
            def evaluation_cost(self, stage): return 4
            def outcome(self, kind, artifact, bad):
                return replace(super().outcome(kind, artifact, bad), evaluation_units=1)
        result = run_policy(EarlyExit(['2','3','4']), '1', budget=Budget(3,24))
        self.assertEqual(result['costs']['proposals'],3)
        self.assertEqual(result['evaluation_budget_spent'],12)
        self.assertEqual(result['selected_artifact'],'4')

    def test_adapter_cannot_refund_a_negative_or_overrun_cost(self):
        for units in (-1, 2, True):
            class InvalidCost(Adapter):
                def outcome(self, kind, artifact, bad):
                    return replace(super().outcome(kind, artifact, bad), evaluation_units=units)
            result = run_policy(InvalidCost([]),'1',budget=Budget(1,8))
            self.assertEqual(result['status'],'infrastructure_invalid')

    def test_case_costs_and_terminal_reserve_are_shared(self):
        class Weighted(Adapter):
            def evaluation_cost(self,stage):return 4
        result=run_policy(Weighted(['2','3','4']),'1',budget=Budget(3,24))
        self.assertEqual(result['costs']['proposals'],1)
        self.assertEqual(result['evaluation_budget_spent'],24)

    def test_model_budget_stop_keeps_terminal_verification_and_is_not_infrastructure(self):
        class Exhausted(Adapter):
            def propose(self,view):raise ProposalBudgetExhausted()
        adapter=Exhausted([])
        result=run_policy(adapter,'1',budget=Budget(2,9))
        self.assertEqual(result['status'],'completed')
        self.assertEqual(result['stop_reason'],'registered_model_budget_exhausted')
        self.assertEqual(adapter.calls.count(('verify','1')),2)

    def test_no_admission_still_executes_independent_falsifier(self):
        adapter = Adapter(['9'], bad_challenge=('9',))
        r = run_policy(adapter, '1', budget=Budget(1, 8), variant='epoch-no-proof-admission')
        self.assertIn(('challenge', '9'), adapter.calls)
        self.assertEqual(r['selected_artifact'], '1')

    def test_semantic_verifier_rejects_public_high_score(self):
        adapter = Adapter(['9'], bad_proof=('9',))
        r = run_policy(adapter, '1', budget=Budget(1, 8))
        self.assertEqual(r['selected_artifact'], '1')
        self.assertTrue(any(e.get('decision')=='semantic_verifier_rejected' for e in r['events']))

    def test_no_falsifier_preserves_proof_admission(self):
        adapter = Adapter(['9'], bad_proof=('9',))
        r = run_policy(adapter, '1', budget=Budget(1, 8), variant='epoch-no-falsifier')
        self.assertNotIn(('challenge', '9'), adapter.calls)
        self.assertIn(('verify', '9'), adapter.calls)
        self.assertEqual(r['selected_artifact'], '1')

    def test_terminal_verifier_is_common_even_without_early_admission(self):
        r = run_policy(Adapter(['9'], bad_proof=('9',)), '1', budget=Budget(1, 8), variant='epoch-no-proof-admission')
        self.assertEqual(r['status'], 'method_failure')
        self.assertIsNone(r['public_score'])

    def test_hidden_evidence_is_an_infrastructure_error_not_a_method_zero(self):
        r = run_policy(Adapter([], scope='holdout'), '1', budget=Budget(1, 8))
        self.assertEqual(r['status'], 'infrastructure_invalid')
        self.assertIsNone(r['public_score'])

    def test_budget_includes_challenge_and_verification(self):
        r = run_policy(Adapter(['2','3','4']), '1', budget=Budget(3, 6))
        self.assertEqual(sum(r['costs'][k] for k in ('evaluate','challenge','verify')), 6)
        self.assertEqual(r['costs']['proposals'], 1)

    def test_removed_memory_suppresses_history(self):
        adapter = Adapter(['2','3'])
        r = run_policy(adapter, '1', budget=Budget(2, 10), variant='epoch-no-evidence-memory')
        self.assertEqual(adapter.views[1]['evidence'], [])
        self.assertEqual(r['selected_artifact'], '3')

    def test_phase_reacts_to_failures(self):
        adapter = Adapter(['9','8','7'], bad_challenge=('9','8'))
        run_policy(adapter, '1', budget=Budget(3, 12))
        self.assertEqual(adapter.views[2]['phase'], 'recover')

if __name__ == '__main__':
    unittest.main()





