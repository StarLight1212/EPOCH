/- Semantic transfer lemmas for serialized residual-policy edges. -/
import Median23RelabelSoundness
import Median23StructuralSoundness

namespace Epoch.Median23

theorem addRelation_preserves_targetModel (rows : List Nat) (rank : Nat → Nat)
    (answer targetRank lower higher : Nat)
    (model : TargetModel rows targetRank rank answer)
    (lower_lt : lower < rows.length) (higher_lt : higher < rows.length)
    (branch : rank lower < rank higher) :
    TargetModel (addRelation rows lower higher) targetRank rank answer := by
  rcases model with ⟨rank_model, answer_lt, answer_rank⟩
  refine ⟨addRelation_preserves_rankModel rows rank lower higher rank_model
    lower_lt higher_lt branch, ?_, answer_rank⟩
  simpa [addRelation_length] using answer_lt

theorem edgeCheck_preserves_targetModel
    (states : List PolicyState) (current : PolicyState)
    (lower higher : Nat) (edge : EdgeCert)
    (checked : edgeCheck states current lower higher edge = true)
    (rank : Nat → Nat) (answer : Nat)
    (model : TargetModel current.rows current.targetRank rank answer)
    (lower_lt : lower < current.rows.length)
    (higher_lt : higher < current.rows.length)
    (branch : rank lower < rank higher) :
    ∃ childRank childAnswer,
      TargetModel (stateAt states edge.child).rows
        (stateAt states edge.child).targetRank childRank childAnswer := by
  simp only [edgeCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checked
  rcases checked with ⟨⟨⟨⟨⟨positive_budget, child_lt⟩, valid_order⟩,
    rows_equal⟩, rank_equal⟩, budget_equal⟩
  have added := addRelation_preserves_targetModel current.rows rank answer
    current.targetRank lower higher model lower_lt higher_lt branch
  obtain ⟨reducedRank, reducedAnswer, reducedModel⟩ :=
    reduceProblem_preserves_targetModel
      (addRelation current.rows lower higher) current.targetRank rank answer added
  obtain ⟨childRank, childAnswer, childModel⟩ :=
    relabelRows_preserves_targetModel
      (reduceProblem (addRelation current.rows lower higher) current.targetRank).1
      edge.order
      (reduceProblem (addRelation current.rows lower higher) current.targetRank).2
      reducedRank reducedAnswer reducedModel valid_order
  exact ⟨childRank, childAnswer, by simpa [rows_equal, rank_equal] using childModel⟩

inductive SemanticPolicyRun (states : List PolicyState) (nodes : List PolicyNode) :
    Nat → Nat → Prop where
  | solved (index output : Nat) (rank : Nat → Nat) (answer : Nat)
      (node : nodeAt nodes index = .solved output)
      (model : TargetModel (stateAt states index).rows
        (stateAt states index).targetRank rank answer)
      (correct : output = answer) : SemanticPolicyRun states nodes index 0
  | less (index left right : Nat) (less greater : EdgeCert)
      (rank : Nat → Nat) (answer childAnswer cost : Nat)
      (childRank : Nat → Nat)
      (node : nodeAt nodes index = .compare left right less greater)
      (model : TargetModel (stateAt states index).rows
        (stateAt states index).targetRank rank answer)
      (branch : rank left < rank right)
      (childModel : TargetModel (stateAt states less.child).rows
        (stateAt states less.child).targetRank childRank childAnswer)
      (tail : SemanticPolicyRun states nodes less.child cost) :
      SemanticPolicyRun states nodes index (cost + 1)
  | greater (index left right : Nat) (less greater : EdgeCert)
      (rank : Nat → Nat) (answer childAnswer cost : Nat)
      (childRank : Nat → Nat)
      (node : nodeAt nodes index = .compare left right less greater)
      (model : TargetModel (stateAt states index).rows
        (stateAt states index).targetRank rank answer)
      (branch : rank right < rank left)
      (childModel : TargetModel (stateAt states greater.child).rows
        (stateAt states greater.child).targetRank childRank childAnswer)
      (tail : SemanticPolicyRun states nodes greater.child cost) :
      SemanticPolicyRun states nodes index (cost + 1)

theorem policyCheck_semantic_run_from
    (states : List PolicyState) (nodes : List PolicyNode) (root index : Nat)
    (checked : policyCheck states nodes root = true)
    (index_lt : index < states.length)
    (rank : Nat → Nat) (answer : Nat)
    (model : TargetModel (stateAt states index).rows
      (stateAt states index).targetRank rank answer) :
    ∃ cost, cost ≤ (stateAt states index).budget ∧
      SemanticPolicyRun states nodes index cost := by
  have every_node := (policyCheck_root_and_nodes states nodes root checked).2.2
  have node_checked := every_node index index_lt
  cases node_eq : nodeAt nodes index with
  | solved output =>
      simp only [nodeCheck, node_eq, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at node_checked
      have solved : solvedOutput? (stateAt states index).rows
          (stateAt states index).targetRank = some output := by aesop
      have correct := solvedOutput_eq_true_target
        (stateAt states index).rows rank answer output
        (stateAt states index).targetRank model.1 model.2.1 model.2.2 solved
      exact ⟨0, Nat.zero_le _, .solved index output rank answer node_eq model correct⟩
  | compare left right less greater =>
      simp only [nodeCheck, node_eq, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at node_checked
      have left_lt : left < (stateAt states index).rows.length := by aesop
      have right_lt : right < (stateAt states index).rows.length := by aesop
      have different : left ≠ right := by aesop
      have less_checked :
          edgeCheck states (stateAt states index) left right less = true := by aesop
      have greater_checked :
          edgeCheck states (stateAt states index) right left greater = true := by aesop
      by_cases branch : rank left < rank right
      · obtain ⟨childRank, childAnswer, childModel⟩ :=
          edgeCheck_preserves_targetModel states (stateAt states index)
            left right less less_checked rank answer model left_lt right_lt branch
        have descent := edgeCheck_budget_descent states (stateAt states index)
          left right less less_checked
        obtain ⟨tailCost, tailBound, tailRun⟩ :=
          policyCheck_semantic_run_from states nodes root less.child checked
            descent.2.1 childRank childAnswer childModel
        exact ⟨tailCost + 1, by omega,
          .less index left right less greater rank answer childAnswer tailCost
            childRank node_eq model branch childModel tailRun⟩
      · have rank_different : rank left ≠ rank right := by
          intro equal
          exact different (model.1.2.1 left_lt right_lt equal)
        have reverse_branch : rank right < rank left := by omega
        obtain ⟨childRank, childAnswer, childModel⟩ :=
          edgeCheck_preserves_targetModel states (stateAt states index)
            right left greater greater_checked rank answer model right_lt left_lt
            reverse_branch
        have descent := edgeCheck_budget_descent states (stateAt states index)
          right left greater greater_checked
        obtain ⟨tailCost, tailBound, tailRun⟩ :=
          policyCheck_semantic_run_from states nodes root greater.child checked
            descent.2.1 childRank childAnswer childModel
        exact ⟨tailCost + 1, by omega,
          .greater index left right less greater rank answer childAnswer tailCost
            childRank node_eq model reverse_branch childModel tailRun⟩
termination_by (stateAt states index).budget
decreasing_by all_goals omega

theorem policyCheck_semantic_run
    (states : List PolicyState) (nodes : List PolicyNode) (root : Nat)
    (checked : policyCheck states nodes root = true)
    (rank : Nat → Nat) (answer : Nat)
    (model : TargetModel (stateAt states root).rows
      (stateAt states root).targetRank rank answer) :
    ∃ cost, cost ≤ (stateAt states root).budget ∧
      SemanticPolicyRun states nodes root cost := by
  exact policyCheck_semantic_run_from states nodes root root checked
    (policyCheck_root_and_nodes states nodes root checked).2.1 rank answer model

#print axioms addRelation_preserves_targetModel
#print axioms edgeCheck_preserves_targetModel
#print axioms policyCheck_semantic_run_from
#print axioms policyCheck_semantic_run

end Epoch.Median23
