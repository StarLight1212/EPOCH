/- An explicit determinant-two simplex forces a missing positive-support cube vertex for d>=3. -/
import EqualityChain
import Mathlib.LinearAlgebra.Matrix.Block

namespace Epoch.Hypercube

def determinantTwoCore : Matrix (Fin 3) (Fin 3) ℤ :=
  !![(1:ℤ),1,0; 1,0,1; 0,1,1]

def determinantTwoMatrix (k : ℕ) : Matrix (Fin (3+k)) (Fin (3+k)) ℤ :=
  fun i j => match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
    | Sum.inl a, Sum.inl b => determinantTwoCore a b
    | Sum.inr a, Sum.inr b => if a=b then 1 else 0
    | _, _ => 0

theorem determinantTwoMatrix_det (k : ℕ) : (determinantTwoMatrix k).det = -2 := by
  classical
  have hb : (determinantTwoMatrix k).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks determinantTwoCore 0 0 (1 : Matrix (Fin k) (Fin k) ℤ) := by
    ext i j
    cases i <;> cases j
    · simp [determinantTwoMatrix, determinantTwoCore, Matrix.fromBlocks]
    · simp [determinantTwoMatrix, determinantTwoCore, Matrix.fromBlocks]
    · simp [determinantTwoMatrix, determinantTwoCore, Matrix.fromBlocks]
    · simp [determinantTwoMatrix, determinantTwoCore, Matrix.fromBlocks, Matrix.one_apply]
  calc
    _ = ((determinantTwoMatrix k).submatrix finSumFinEquiv finSumFinEquiv).det :=
      (Matrix.det_submatrix_equiv_self finSumFinEquiv _).symm
    _ = determinantTwoCore.det * (1 : Matrix (Fin k) (Fin k) ℤ).det := by
      rw [hb, Matrix.det_fromBlocks_zero₂₁]
    _ = determinantTwoCore.det := by simp
    _ = -2 := by
      norm_num [determinantTwoCore, Matrix.det_fin_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

def determinantTwoVertex (k : ℕ) (i : Fin (3+k)) : Cube (3+k) :=
  fun j => (determinantTwoMatrix k i j) = 1

def determinantTwoSample (k : ℕ) : (Unit ⊕ Fin (3+k)) → Cube (3+k) :=
  Sum.elim (fun _ _ => false) (determinantTwoVertex k)

theorem determinantTwoSample_affine_matrix (k : ℕ) :
    affineSampleMatrix (determinantTwoSample k) = determinantTwoMatrix k := by
  classical
  ext i j
  simp [affineSampleMatrix, determinantTwoSample, determinantTwoVertex, cubeInteger]
  change (if determinantTwoMatrix k i j = 1 then 1 else 0) = determinantTwoMatrix k i j
  generalize hr : finSumFinEquiv.symm i = r
  generalize hc : finSumFinEquiv.symm j = c
  cases r with
  | inl a =>
    cases c with
    | inl b =>
      simp [determinantTwoMatrix, hr, hc]
      fin_cases a <;> fin_cases b <;> norm_num [determinantTwoCore]
    | inr b => simp [determinantTwoMatrix, hr, hc]
  | inr a =>
    cases c with
    | inl b => simp [determinantTwoMatrix, hr, hc]
    | inr b => simp [determinantTwoMatrix, hr, hc]

theorem determinant_two_missing_vertex (k : ℕ) (p : Cube (3+k) → ℝ)
    (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v, p v = 1)
    (heq : simplexPolynomial p = facetProduct p) :
    ∃ z : Cube (3+k), p z = 0 := by
  classical
  by_contra h
  push_neg at h
  have hall : ∀ i, 0 < p (determinantTwoSample k i) := by
    intro i
    exact lt_of_le_of_ne (hp _) (Ne.symm (h _))
  have hc := cube_equality_integer_support p hp hsum heq (determinantTwoSample k) hall
  have hm : (integerSampleMatrix (determinantTwoSample k)).det = -2 := by
    rw [augmented_det_eq_affine_det, determinantTwoSample_affine_matrix,
      determinantTwoMatrix_det]
  rw [hm] at hc
  norm_num at hc

#print axioms determinantTwoMatrix_det
#print axioms determinant_two_missing_vertex
end Epoch.Hypercube
