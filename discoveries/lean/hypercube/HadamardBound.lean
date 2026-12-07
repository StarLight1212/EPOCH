/- Classical Hadamard bridge for the Hypercube proof, including singular PSD matrices. -/
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Positivity

namespace Epoch.Hypercube

open scoped BigOperators

theorem determinant_le_column_norms {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    |B.det| ≤ ∏ i, Real.sqrt (∑ j, B j i ^ 2) := by
  classical
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let v : Fin d → EuclideanSpace ℝ (Fin d) :=
    fun i => (WithLp.equiv 2 _).symm (fun j => B j i)
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d) := ⟨by simp⟩
  have hm : b.toBasis.toMatrix v = B := by
    ext i j
    rfl
  have h := b.toBasis.orientation.abs_volumeForm_apply_le v
  rw [Orientation.volumeForm_robust' _ b, Basis.det_apply, hm] at h
  simpa [v, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] using h

theorem psd_determinant_le_diagonal_product {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosSemidef) :
    A.det ≤ ∏ i, A i i := by
  classical
  obtain ⟨B, rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hA
  have h := determinant_le_column_norms B
  have hs := pow_le_pow_left₀ (abs_nonneg B.det) h 2
  have hp : (∏ i, Real.sqrt (∑ j, B j i ^ 2)) ^ 2 = ∏ i, ∑ j, B j i ^ 2 := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    exact Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg _))
  rw [sq_abs, hp] at hs
  calc
    (B.conjTranspose * B).det = B.det ^ 2 := by
      rw [Matrix.det_mul, Matrix.det_conjTranspose]
      simp [star_trivial, pow_two]
    _ ≤ ∏ i, ∑ j, B j i ^ 2 := hs
    _ = ∏ i, (B.conjTranspose * B) i i := by
      apply Finset.prod_congr rfl
      intro i _
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, pow_two]

#print axioms determinant_le_column_norms
#print axioms psd_determinant_le_diagonal_product

end Epoch.Hypercube
