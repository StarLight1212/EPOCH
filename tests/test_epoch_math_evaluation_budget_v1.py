import unittest
from epoch.adapters.math.evaluation_budget_v1 import EvaluationBudget,EvaluationBudgetExhausted

class EvaluationBudgetTests(unittest.TestCase):
    def test_failed_dispatch_consumes_slot_and_preserves_terminal_reserve(self):
        budget=EvaluationBudget(4,2);calls=[]
        def bad():calls.append(1);raise ValueError('invalid construction')
        for _ in range(2):
            with self.assertRaises(ValueError):budget.execute(bad)
        with self.assertRaises(EvaluationBudgetExhausted):budget.execute(bad)
        self.assertEqual(len(calls),2)
        self.assertEqual(budget.execute(lambda:0,terminal=True),0)
        self.assertEqual(budget.execute(lambda:0,terminal=True),0)
        with self.assertRaises(EvaluationBudgetExhausted):budget.execute(bad,terminal=True)
        snapshot=budget.snapshot();self.assertEqual(snapshot['dispatched'],4)
        self.assertEqual([r['status'] for r in snapshot['records']],['failed','failed','returned','returned'])

    def test_inflight_evaluation_visible_before_callback_returns(self):
        budget=EvaluationBudget(3,1)
        def observe():
            snapshot=budget.snapshot();self.assertEqual(snapshot['dispatched'],1)
            self.assertFalse(snapshot['all_dispatched_evaluations_closed'])
        budget.execute(observe)
        self.assertTrue(budget.snapshot()['all_dispatched_evaluations_closed'])

    def test_invalid_budget_rejected(self):
        for total,reserve in [(True,1),(2,2),(0,1),(4,0)]:
            with self.assertRaises(ValueError):EvaluationBudget(total,reserve)

if __name__=='__main__':unittest.main()





