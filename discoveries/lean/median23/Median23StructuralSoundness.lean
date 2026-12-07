/- Structural consequences of successful serialized Median-of-23 checks.

   These lemmas expose budget descent, array coverage, and the hard-class
   comparison cap.  They are deliberately separate from the total-order
   semantics in `Median23CheckerSoundness`.
-/
import Median23Dispatcher

namespace Epoch.Median23

theorem edgeCheck_budget_descent
    (states : List PolicyState) (current : PolicyState)
    (lower higher : Nat) (edge : EdgeCert)
    (h : edgeCheck states current lower higher edge = true) :
    current.budget > 0 ∧
    edge.child < states.length ∧
    (stateAt states edge.child).budget + 1 = current.budget := by
  simp only [edgeCheck, Bool.and_eq_true] at h
  aesop

theorem prefixEdgeCheck_budget_descent
    (states : List PolicyState) (current : PolicyState)
    (lower higher : Nat) (edge : PrefixEdgeCert)
    (h : prefixEdgeCheck states current lower higher edge = true) :
    current.budget > 0 ∧
    edge.child < states.length ∧
    (stateAt states edge.child).budget + 1 = current.budget := by
  simp only [prefixEdgeCheck, Bool.and_eq_true] at h
  aesop

theorem policyCheck_root_and_nodes
    (states : List PolicyState) (nodes : List PolicyNode) (root : Nat)
    (h : policyCheck states nodes root = true) :
    states.length = nodes.length ∧
    root < states.length ∧
    ∀ index, index < states.length → nodeCheck states nodes index = true := by
  simp only [policyCheck, Bool.and_eq_true] at h
  refine ⟨?_, ?_, ?_⟩
  · exact of_decide_eq_true h.1.1
  · exact of_decide_eq_true h.1.2
  · intro index hindex
    have hm : index ∈ List.range states.length := List.mem_range.mpr hindex
    exact List.all_eq_true.mp h.2 index hm

theorem prefixPolicyCheck_root_and_nodes
    (states : List PolicyState) (nodes : List PrefixNode)
    (root desiredBelow : Nat)
    (h : prefixPolicyCheck states nodes root desiredBelow = true) :
    states.length = nodes.length ∧
    root < states.length ∧
    ∀ index, index < states.length →
      prefixNodeCheck states nodes desiredBelow index = true := by
  simp only [prefixPolicyCheck, Bool.and_eq_true] at h
  refine ⟨?_, ?_, ?_⟩
  · exact of_decide_eq_true h.1.1
  · exact of_decide_eq_true h.1.2
  · intro index hindex
    have hm : index ∈ List.range states.length := List.mem_range.mpr hindex
    exact List.all_eq_true.mp h.2 index hm

theorem hardClassListCheck_every
    (prefixStates : List PolicyState) (prefixNodes : List PrefixNode)
    (residualStates : List PolicyState) (policyBudget : Nat)
    (certs : List HardClassCert)
    (h : hardClassListCheck prefixStates prefixNodes residualStates
      policyBudget certs = true) :
    ∀ cert, cert ∈ certs →
      hardClassCheck prefixStates prefixNodes residualStates
        policyBudget cert = true := by
  exact List.all_eq_true.mp h

theorem hardClassCheck_budget_and_terminal_coverage
    (prefixStates : List PolicyState) (prefixNodes : List PrefixNode)
    (residualStates : List PolicyState) (policyBudget : Nat)
    (cert : HardClassCert)
    (h : hardClassCheck prefixStates prefixNodes residualStates
      policyBudget cert = true) :
    cert.oldRows.length = 17 ∧
    cert.selected < 17 ∧
    cert.baseDepth + policyBudget ≤ 54 ∧
    cert.transfers.map TerminalTransferCert.prefixIndex =
      residualTerminalIndices prefixNodes := by
  simp only [hardClassCheck, Bool.and_eq_true] at h
  aesop

#print axioms edgeCheck_budget_descent
#print axioms prefixEdgeCheck_budget_descent
#print axioms policyCheck_root_and_nodes
#print axioms prefixPolicyCheck_root_and_nodes
#print axioms hardClassListCheck_every
#print axioms hardClassCheck_budget_and_terminal_coverage

end Epoch.Median23
