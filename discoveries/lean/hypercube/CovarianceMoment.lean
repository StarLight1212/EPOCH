/- Covariance bridge only; the full Hypercube inequality remains incomplete. -/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring

namespace Epoch.Hypercube

open scoped BigOperators

variable {α n R : Type*} [Fintype α] [Fintype n] [DecidableEq n] [CommRing R]

def weightedMean (w : α → R) (x : α → n → R) (i : n) : R :=
  ∑ a, w a * x a i

def rawMoment (w : α → R) (x : α → n → R) : Matrix n n R :=
  fun i j => ∑ a, w a * x a i * x a j

def centeredCovariance (w : α → R) (x : α → n → R) : Matrix n n R :=
  fun i j => ∑ a, w a * (x a i - weightedMean w x i) * (x a j - weightedMean w x j)

omit [Fintype n] [DecidableEq n] in
theorem centered_covariance_entry (w : α → R) (x : α → n → R)
    (hw : ∑ a, w a = 1) (i j : n) :
    centeredCovariance w x i j =
      rawMoment w x i j - weightedMean w x i * weightedMean w x j := by
  classical
  unfold centeredCovariance rawMoment
  calc
    _ = ∑ a, (w a * x a i * x a j - (w a * x a i) * weightedMean w x j -
        weightedMean w x i * (w a * x a j) +
        (weightedMean w x i * weightedMean w x j) * w a) := by
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, hw, mul_one]
      unfold weightedMean
      ring

def augmentedVector (x : α → n → R) (a : α) : Unit ⊕ n → R :=
  Sum.elim (fun _ => 1) (x a)

omit [Fintype n] [DecidableEq n] in
theorem augmented_moment_blocks (w : α → R) (x : α → n → R)
    (hw : ∑ a, w a = 1) :
    rawMoment w (augmentedVector x) = Matrix.fromBlocks
      (1 : Matrix Unit Unit R) (fun _ j => weightedMean w x j)
      (fun i _ => weightedMean w x i) (rawMoment w x) := by
  classical
  ext i j
  cases i <;> cases j <;>
    simp [rawMoment, augmentedVector, weightedMean, Matrix.fromBlocks, hw]

theorem augmented_moment_det_eq_covariance (w : α → R) (x : α → n → R)
    (hw : ∑ a, w a = 1) :
    (rawMoment w (augmentedVector x)).det = (centeredCovariance w x).det := by
  classical
  rw [augmented_moment_blocks w x hw, Matrix.det_fromBlocks_one₁₁]
  congr 1
  ext i j
  rw [centered_covariance_entry w x hw]
  simp [Matrix.sub_apply, Matrix.mul_apply]

#print axioms centered_covariance_entry
#print axioms augmented_moment_det_eq_covariance

end Epoch.Hypercube
