/- Semantic bridge from an unreduced residual side to the registered policy. -/
import Median23DispatcherSoundness

namespace Epoch.Median23

def rawResidualFor (oldRows : List Nat) (selected : Nat)
    (prefixRows : List Nat) (below : Nat) : List Nat × Nat :=
  let oldItems := selectedOldItemsFor oldRows selected below
  let newItems := selectedNewItems prefixRows below
  let rows := disjointUnionRows (inducedRows oldRows oldItems)
    (inducedRows prefixRows newItems)
  let targetRank := if below < 3 then 2 - below else 11
  (rows, targetRank)

theorem makeResidualFor_eq_reduce (oldRows : List Nat) (selected : Nat)
    (prefixRows : List Nat) (below : Nat) :
    makeResidualFor oldRows selected prefixRows below =
      reduceProblem (rawResidualFor oldRows selected prefixRows below).1
        (rawResidualFor oldRows selected prefixRows below).2 := by
  rfl

theorem makeResidualFor_preserves_targetModel
    (oldRows : List Nat) (selected : Nat) (prefixRows : List Nat) (below : Nat)
    (rank : Nat → Nat) (answer : Nat)
    (model : TargetModel (rawResidualFor oldRows selected prefixRows below).1
      (rawResidualFor oldRows selected prefixRows below).2 rank answer) :
    ∃ reducedRank reducedAnswer,
      TargetModel (makeResidualFor oldRows selected prefixRows below).1
        (makeResidualFor oldRows selected prefixRows below).2
        reducedRank reducedAnswer := by
  rw [makeResidualFor_eq_reduce]
  exact reduceProblem_preserves_targetModel
    (rawResidualFor oldRows selected prefixRows below).1
    (rawResidualFor oldRows selected prefixRows below).2 rank answer model

theorem terminalTransfer_and_policy_semantic_run
    (prefixStates : List PolicyState) (prefixNodes : List PrefixNode)
    (residualStates : List PolicyState) (residualNodes : List PolicyNode)
    (residualRoot : Nat) (cert : HardClassCert)
    (transfer : TerminalTransferCert) (below : Nat) (target : EdgeCert)
    (node : prefixNodes.getD transfer.prefixIndex defaultPrefixNode =
      .residual below target)
    (transferChecked : terminalTransferCheck prefixStates prefixNodes residualStates
      cert transfer = true)
    (policyChecked : policyCheck residualStates residualNodes residualRoot = true)
    (root_match : transfer.residualIndex = residualRoot)
    (rank : Nat → Nat) (answer : Nat)
    (model : TargetModel
      (makeResidualFor cert.oldRows cert.selected
        (stateAt prefixStates transfer.prefixIndex).rows below).1
      (makeResidualFor cert.oldRows cert.selected
        (stateAt prefixStates transfer.prefixIndex).rows below).2 rank answer) :
    ∃ cost, cost ≤ (stateAt residualStates residualRoot).budget ∧
      SemanticPolicyRun residualStates residualNodes residualRoot cost := by
  obtain ⟨childRank, childAnswer, childModel⟩ :=
    terminalTransferCheck_preserves_targetModel prefixStates prefixNodes residualStates
      cert transfer below target node transferChecked rank answer model
  rw [root_match] at childModel
  exact policyCheck_semantic_run residualStates residualNodes residualRoot policyChecked
    childRank childAnswer childModel

#print axioms makeResidualFor_eq_reduce
#print axioms makeResidualFor_preserves_targetModel
#print axioms terminalTransfer_and_policy_semantic_run

end Epoch.Median23
