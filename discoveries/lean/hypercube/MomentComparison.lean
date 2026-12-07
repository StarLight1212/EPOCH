/-
Partial dependency of the Hypercube proof: finite real weighted comparison
of absolute integer determinants and their squares. Not the full theorem.
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

namespace Epoch.Hypercube

lemma integer_abs_le_square (z : ℤ) : |z| ≤ z ^ 2 := by
  by_cases hz : 0 ≤ z
  · rw [abs_of_nonneg hz]
    by_cases hzero : z = 0
    · simp [hzero]
    · have hone : 1 ≤ z := by omega
      nlinarith
  · have hneg : z < 0 := by omega
    rw [abs_of_neg hneg]
    have hone : z ≤ -1 := by omega
    nlinarith

theorem weighted_integer_comparison {α : Type*} (s : Finset α)
    (w : α → ℝ) (D : α → ℤ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * |(D i : ℝ)|) ≤
      ∑ i ∈ s, w i * (D i : ℝ) ^ 2 := by
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  exact_mod_cast integer_abs_le_square (D i)

theorem weighted_determinant_comparison {α n : Type*}
    [Fintype n] [DecidableEq n] (s : Finset α)
    (w : α → ℝ) (A : α → Matrix n n ℤ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * |((A i).det : ℝ)|) ≤
      ∑ i ∈ s, w i * ((A i).det : ℝ) ^ 2 := by
  exact weighted_integer_comparison s w (fun i => (A i).det) hw

#print axioms weighted_determinant_comparison

end Epoch.Hypercube
