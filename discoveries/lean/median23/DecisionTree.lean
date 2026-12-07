/- Generic comparison-tree semantics for the median-of-23 formalization. -/
import Init.Data.List.FinRange
import Init.Data.List.Count

namespace Epoch.Median23

inductive DecisionTree (n : Nat) where
  | answer : Fin n → DecisionTree n
  | compare : Fin n → Fin n → DecisionTree n → DecisionTree n → DecisionTree n
deriving DecidableEq

namespace DecisionTree

def height {n : Nat} : DecisionTree n → Nat
  | answer _ => 0
  | compare _ _ left right => 1 + max (height left) (height right)

def run {n : Nat} (lt : Fin n → Fin n → Prop) [DecidableRel lt] :
    DecisionTree n → Fin n × Nat
  | answer output => (output, 0)
  | compare first second left right =>
      let result := if lt first second then run lt left else run lt right
      (result.1, result.2 + 1)

theorem run_cost_le_height {n : Nat} (lt : Fin n → Fin n → Prop) [DecidableRel lt]
    (tree : DecisionTree n) : (run lt tree).2 ≤ height tree := by
  induction tree with
  | answer output => simp [run, height]
  | compare first second left right left_ih right_ih =>
      simp only [run, height]
      split
      · simpa [Nat.succ_eq_add_one, Nat.add_comm] using
          Nat.succ_le_succ (Nat.le_trans left_ih (Nat.le_max_left _ _))
      · simpa [Nat.succ_eq_add_one, Nat.add_comm] using
          Nat.succ_le_succ (Nat.le_trans right_ih (Nat.le_max_right _ _))

end DecisionTree

def StrictTotalOrderOn {n : Nat} (lt : Fin n → Fin n → Prop) : Prop :=
  (∀ x, ¬lt x x) ∧
  (∀ x y z, lt x y → lt y z → lt x z) ∧
  (∀ x y, x ≠ y → lt x y ∨ lt y x)

def lowerCount {n : Nat} (lt : Fin n → Fin n → Prop) [DecidableRel lt]
    (x : Fin n) : Nat :=
  (List.finRange n).countP fun y => decide (lt y x)

def ReturnsRank12 (lt : Fin 23 → Fin 23 → Prop) [DecidableRel lt]
    (tree : DecisionTree 23) : Prop :=
  lowerCount lt (DecisionTree.run lt tree).1 = 11

def CorrectMedian23 (tree : DecisionTree 23) : Prop :=
  ∀ (lt : Fin 23 → Fin 23 → Prop) (_ : DecidableRel lt),
    StrictTotalOrderOn lt → ReturnsRank12 lt tree

theorem certified_tree_gives_bound_54 (tree : DecisionTree 23)
    (height_bound : tree.height ≤ 54) (correct : CorrectMedian23 tree) :
    ∀ (lt : Fin 23 → Fin 23 → Prop) (dec : DecidableRel lt),
      StrictTotalOrderOn lt →
      ReturnsRank12 lt tree ∧ (DecisionTree.run lt tree).2 ≤ 54 := by
  intro lt dec horder
  letI : DecidableRel lt := dec
  exact ⟨correct lt dec horder,
    Nat.le_trans (tree.run_cost_le_height lt) height_bound⟩

#print axioms DecisionTree.run_cost_le_height
#print axioms certified_tree_gives_bound_54

end Epoch.Median23
