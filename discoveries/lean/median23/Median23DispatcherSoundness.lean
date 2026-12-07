/- Semantic consequences of hard-class and terminal-transfer certificates. -/
import Median23PrefixSoundness

namespace Epoch.Median23

theorem hardClassCheck_selected_rank
    (cert : HardClassCert)
    (checked : hardClassSemanticCheck cert = true)
    (rank : Nat → Nat) (model : RankModel cert.oldRows rank) :
    rank cert.selected = 8 := by
  simp only [hardClassSemanticCheck, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at checked
  have length_eq : cert.oldRows.length = 17 := by aesop
  have solved : solvedOutput? cert.oldRows 8 = some cert.selected := by aesop
  exact solvedOutput_has_target_rank cert.oldRows rank cert.selected 8 model
    (by omega) solved

theorem terminalTransferCheck_preserves_targetModel
    (prefixStates : List PolicyState) (prefixNodes : List PrefixNode)
    (residualStates : List PolicyState) (cert : HardClassCert)
    (transfer : TerminalTransferCert) (below : Nat) (target : EdgeCert)
    (node : prefixNodes.getD transfer.prefixIndex defaultPrefixNode =
      .residual below target)
    (checked : terminalTransferCheck prefixStates prefixNodes residualStates
      cert transfer = true)
    (rank : Nat → Nat) (answer : Nat)
    (model : TargetModel
      (makeResidualFor cert.oldRows cert.selected
        (stateAt prefixStates transfer.prefixIndex).rows below).1
      (makeResidualFor cert.oldRows cert.selected
        (stateAt prefixStates transfer.prefixIndex).rows below).2 rank answer) :
    ∃ childRank childAnswer,
      TargetModel (stateAt residualStates transfer.residualIndex).rows
        (stateAt residualStates transfer.residualIndex).targetRank
        childRank childAnswer := by
  simp only [terminalTransferCheck, node, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at checked
  have valid_order : validOrder
      (makeResidualFor cert.oldRows cert.selected
        (stateAt prefixStates transfer.prefixIndex).rows below).1.length
      transfer.order = true := by aesop
  have rows_equal : relabelRows
      (makeResidualFor cert.oldRows cert.selected
        (stateAt prefixStates transfer.prefixIndex).rows below).1 transfer.order =
      (stateAt residualStates transfer.residualIndex).rows := by aesop
  have rank_equal :
      (makeResidualFor cert.oldRows cert.selected
        (stateAt prefixStates transfer.prefixIndex).rows below).2 =
      (stateAt residualStates transfer.residualIndex).targetRank := by aesop
  obtain ⟨childRank, childAnswer, childModel⟩ :=
    relabelRows_preserves_targetModel
      (makeResidualFor cert.oldRows cert.selected
        (stateAt prefixStates transfer.prefixIndex).rows below).1
      transfer.order
      (makeResidualFor cert.oldRows cert.selected
        (stateAt prefixStates transfer.prefixIndex).rows below).2
      rank answer model valid_order
  exact ⟨childRank, childAnswer, by simpa [rows_equal, rank_equal] using childModel⟩

#print axioms hardClassCheck_selected_rank
#print axioms terminalTransferCheck_preserves_targetModel

end Epoch.Median23
