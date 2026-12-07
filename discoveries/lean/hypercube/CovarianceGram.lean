/- Gram positivity of the directly defined finite covariance; partial proof. -/
import CovarianceMoment
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Positivity

namespace Epoch.Hypercube

open scoped BigOperators ComplexOrder

variable {α n : Type*} [Fintype α] [DecidableEq α] [Fintype n] [DecidableEq n]

def centeredData (w : α → ℝ) (x : α → n → ℝ) : Matrix α n ℝ :=
  fun a i => x a i - weightedMean w x i

theorem covariance_weighted_gram (w : α → ℝ) (x : α → n → ℝ) :
    centeredCovariance w x =
      (centeredData w x).conjTranspose * Matrix.diagonal w * centeredData w x := by
  classical
  ext i j
  change (∑ a, w a * (x a i - weightedMean w x i) * (x a j - weightedMean w x j)) =
    ∑ a, (((centeredData w x).conjTranspose * Matrix.diagonal w) i a) * centeredData w x a j
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial]
  apply Finset.sum_congr rfl
  intro a _
  unfold centeredData
  ring

theorem covariance_posSemidef (w : α → ℝ) (x : α → n → ℝ)
    (hw : ∀ a, 0 ≤ w a) : (centeredCovariance w x).PosSemidef := by
  rw [covariance_weighted_gram]
  exact (Matrix.PosSemidef.diagonal hw).conjTranspose_mul_mul_same _

omit [DecidableEq α] [Fintype n] [DecidableEq n] in
theorem covariance_diagonal_nonnegative (w : α → ℝ) (x : α → n → ℝ)
    (hw : ∀ a, 0 ≤ w a) (i : n) : 0 ≤ centeredCovariance w x i i := by
  unfold centeredCovariance
  apply Finset.sum_nonneg
  intro a _
  rw [mul_assoc]
  exact mul_nonneg (hw a) (mul_self_nonneg _)

#print axioms covariance_weighted_gram
#print axioms covariance_posSemidef
#print axioms covariance_diagonal_nonnegative

end Epoch.Hypercube
