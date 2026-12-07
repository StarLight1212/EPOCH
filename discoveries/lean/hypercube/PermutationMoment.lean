/- Arbitrary-dimensional algebra dependency; not the full Hypercube theorem. -/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

namespace Epoch.Hypercube

open scoped BigOperators

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

local notation "eps " σ:arg => ((Equiv.Perm.sign σ : ℤ) : R)

lemma row_leibniz (M : Matrix n n R) :
    M.det = ∑ σ : Equiv.Perm n, eps σ * ∏ i, M i (σ i) := by
  simpa only [Matrix.det_transpose, Matrix.transpose_apply] using
    Matrix.det_apply' M.transpose

theorem double_permutation_moment (M : Matrix n n R) :
    (∑ σ : Equiv.Perm n, ∑ τ : Equiv.Perm n,
      eps σ * eps τ * ∏ i, M (σ i) (τ i)) =
        (Nat.factorial (Fintype.card n) : R) * M.det := by
  have inner (σ : Equiv.Perm n) :
      (∑ τ : Equiv.Perm n, eps σ * eps τ * ∏ i, M (σ i) (τ i)) = M.det := by
    calc
      _ = eps σ * (M.submatrix σ id).det := by
        rw [row_leibniz, Finset.mul_sum]
        simp only [Matrix.submatrix_apply, id_eq, mul_assoc]
      _ = eps σ * (eps σ * M.det) := by rw [Matrix.det_permute]
      _ = M.det := by
        rw [← mul_assoc]
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
        simp
  calc
    _ = ∑ _σ : Equiv.Perm n, M.det := by
      apply Finset.sum_congr rfl
      intro σ _
      exact inner σ
    _ = (Nat.factorial (Fintype.card n) : R) * M.det := by
      simp [Fintype.card_perm, nsmul_eq_mul]

#print axioms double_permutation_moment

theorem finite_determinant_second_moment {α : Type*} [Fintype α]
    (w : α → R) (v : α → n → R) :
    (∑ f : n → α, (∏ i, w (f i)) * (Matrix.det (fun i j => v (f i) j)) ^ 2) =
      (Nat.factorial (Fintype.card n) : R) *
        Matrix.det (fun j k => ∑ a, w a * v a j * v a k) := by
  classical
  have expand (f : n → α) :
      (∏ i, w (f i)) * (Matrix.det (fun i j => v (f i) j)) ^ 2 =
        ∑ σ : Equiv.Perm n, ∑ τ : Equiv.Perm n,
          eps σ * eps τ * ∏ i, (w (f i) * v (f i) (σ i) * v (f i) (τ i)) := by
    simp_rw [pow_two, row_leibniz, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  calc
    _ = ∑ f : n → α, ∑ σ : Equiv.Perm n, ∑ τ : Equiv.Perm n,
        eps σ * eps τ * ∏ i, (w (f i) * v (f i) (σ i) * v (f i) (τ i)) := by
      apply Finset.sum_congr rfl
      intro f _
      exact expand f
    _ = ∑ σ : Equiv.Perm n, ∑ τ : Equiv.Perm n, ∑ f : n → α,
        eps σ * eps τ * ∏ i, (w (f i) * v (f i) (σ i) * v (f i) (τ i)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.sum_comm]
    _ = ∑ σ : Equiv.Perm n, ∑ τ : Equiv.Perm n,
        eps σ * eps τ * ∏ i, (∑ a, w a * v a (σ i) * v a (τ i)) := by
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro τ _
      rw [← Finset.mul_sum]
      congr 1
      simp only [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = _ := double_permutation_moment (n := n) (R := R)
      (fun j k => ∑ a, w a * v a j * v a k)

#print axioms finite_determinant_second_moment

end Epoch.Hypercube
