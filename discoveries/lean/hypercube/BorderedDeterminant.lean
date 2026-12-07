/- Bordered determinant formula connecting a tight functional to simplex determinants. -/
import IntegerClearing
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace Epoch.Hypercube
open scoped BigOperators

def borderedMatrix {d : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin d) (Fin d) R) (r : Fin d → R) :
    Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) R :=
  Matrix.fromBlocks A (fun _ _ => 1) (fun _ j => r j) (1 : Matrix Unit Unit R)

theorem bordered_det_field {d : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin d) (Fin d) K) (r : Fin d → K) (hA : IsUnit A.det) :
    (borderedMatrix A r).det =
      A.det * (1 - ∑ j, r j * Matrix.mulVec A⁻¹ (fun _ => 1) j) := by
  classical
  letI := Matrix.invertibleOfIsUnitDet A hA
  rw [borderedMatrix, Matrix.det_fromBlocks₁₁]
  congr 1
  rw [Matrix.det_unique]
  simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.mulVec,
    dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem bordered_det_tight_functional {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℚ) (r : Fin d → ℚ)
    (a : (Fin d → ℚ) →ₗ[ℚ] ℚ)
    (htight : ∀ i, a (A.row i) = 1) (hunit : IsUnit A) :
    (borderedMatrix A r).det = A.det * (1 - a r) := by
  classical
  have havec : Matrix.mulVec A (functionalVector a) = fun _ => 1 := by
    ext i
    change (∑ j, A i j * functionalVector a j) = 1
    rw [← functional_eq_dotProduct]
    exact htight i
  have hinj : Function.Injective A.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  have hinverse : Matrix.mulVec A⁻¹ (fun _ => 1) = functionalVector a := by
    apply hinj
    rw [havec]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv]
    · simp
    · exact (Matrix.isUnit_iff_isUnit_det A).mp hunit
  rw [bordered_det_field A r ((Matrix.isUnit_iff_isUnit_det A).mp hunit), hinverse]
  congr 2
  exact (functional_eq_dotProduct a r).symm

theorem cast_bordered_det {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (r : Fin d → ℤ) :
    ((borderedMatrix A r).det : ℚ) =
      (borderedMatrix (castIntMatrix A) (fun j => (r j : ℚ))).det := by
  classical
  change (Int.castRingHom ℚ) ((borderedMatrix A r).det) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  cases i <;> cases j <;> simp [borderedMatrix,castIntMatrix,Matrix.fromBlocks]

#print axioms bordered_det_field
#print axioms bordered_det_tight_functional
#print axioms cast_bordered_det
end Epoch.Hypercube
