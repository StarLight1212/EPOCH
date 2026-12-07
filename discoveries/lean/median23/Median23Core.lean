/- Generic comparison-tree semantics for the Median-of-23 formalization.

   This is the semantic layer only.  The 1,454-class dispatcher and serialized
   policies are not yet imported, so this file does not prove V_12(23) <= 54.
-/
import Mathlib.Data.Fin.Basic

namespace Epoch.Median23

inductive DecisionTree (n : Nat) where
  | leaf (answer : Fin n)
  | compare (left right : Fin n) (less greater : DecisionTree n)

namespace DecisionTree

def depth {n : Nat} : DecisionTree n → Nat
  | leaf _ => 0
  | compare _ _ less greater => 1 + max (depth less) (depth greater)

def run {n : Nat} (rank : Fin n → Nat) : DecisionTree n → Fin n × Nat
  | leaf answer => (answer, 0)
  | compare left right less greater =>
      let result := if rank left < rank right then run rank less else run rank greater
      (result.1, result.2 + 1)

theorem run_cost_le_depth {n : Nat} (rank : Fin n → Nat) (tree : DecisionTree n) :
    (run rank tree).2 ≤ depth tree := by
  induction tree with
  | leaf answer => simp [run, depth]
  | compare left right less greater ihLess ihGreater =>
      simp only [run, depth]
      split
      · simpa [Nat.succ_eq_add_one, Nat.add_comm] using
          Nat.succ_le_succ (ihLess.trans (Nat.le_max_left _ _))
      · simpa [Nat.succ_eq_add_one, Nat.add_comm] using
          Nat.succ_le_succ (ihGreater.trans (Nat.le_max_right _ _))

def returnsRank {n : Nat} (rank : Fin n → Nat) (target : Nat)
    (tree : DecisionTree n) : Prop :=
  rank (run rank tree).1 = target

theorem certified_tree_sound {n : Nat} (rank : Fin n → Nat) (target budget : Nat)
    (tree : DecisionTree n) (hcorrect : returnsRank rank target tree)
    (hdepth : depth tree ≤ budget) :
    rank (run rank tree).1 = target ∧ (run rank tree).2 ≤ budget := by
  exact ⟨hcorrect, (run_cost_le_depth rank tree).trans hdepth⟩

#print axioms run_cost_le_depth
#print axioms certified_tree_sound

abbrev Item23 := Fin 23
abbrev Median23Tree := DecisionTree 23

def medianRank : Nat := 11

end DecisionTree
end Epoch.Median23
