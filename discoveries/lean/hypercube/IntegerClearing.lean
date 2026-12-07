/- Cramer clearing of a rational tight functional against an integer row basis. -/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi

namespace Epoch.Hypercube
open scoped BigOperators

def castIntMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℚ :=
  (Int.castRingHom ℚ).mapMatrix A

def functionalVector {d : ℕ} (a : (Fin d → ℚ) →ₗ[ℚ] ℚ) : Fin d → ℚ :=
  fun j => a (Pi.single j 1)

theorem functional_eq_dotProduct {d : ℕ} (a : (Fin d → ℚ) →ₗ[ℚ] ℚ) (x : Fin d → ℚ) :
    a x = ∑ j, x j * functionalVector a j := by
  rw [LinearMap.pi_apply_eq_sum_univ]
  apply Finset.sum_congr rfl
  intro j _
  simp only [smul_eq_mul, functionalVector]
  congr 1
  apply congrArg a
  funext k
  simp [Pi.single_apply, eq_comm]

theorem cast_matrix_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (x : Fin d → ℤ) :
    Matrix.mulVec (castIntMatrix A) (fun j => (x j : ℚ)) =
      (fun i : Fin d => ((Matrix.mulVec A x i : ℤ) : ℚ)) := by
  ext i
  simp [castIntMatrix, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]

theorem cramer_integer_clearing {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (a : (Fin d → ℚ) →ₗ[ℚ] ℚ)
    (htight : ∀ i, a (fun j => (A i j : ℚ)) = 1)
    (hli : LinearIndependent ℚ (fun i j => (A i j : ℚ))) :
    A.det ≠ 0 ∧ ∃ c : Fin d → ℤ,
      (∀ i, Matrix.mulVec A c i = A.det) ∧
      (∀ j, (c j : ℚ) = (A.det : ℚ) * functionalVector a j) := by
  classical
  let AQ := castIntMatrix A
  have hrow : AQ.row = fun i j => (A i j : ℚ) := by rfl
  have hunit : IsUnit AQ := Matrix.linearIndependent_rows_iff_isUnit.mp (hrow ▸ hli)
  have hdetQ : AQ.det ≠ 0 := by
    exact ((Matrix.isUnit_iff_isUnit_det AQ).mp hunit).ne_zero
  have hmap : AQ.det = (A.det : ℚ) := by
    symm
    exact RingHom.map_det (Int.castRingHom ℚ) A
  have hdet : A.det ≠ 0 := by
    intro h
    rw [h,Int.cast_zero] at hmap
    exact hdetQ hmap
  let c : Fin d → ℤ := Matrix.cramer A (fun _ => 1)
  have hcA : ∀ i, Matrix.mulVec A c i = A.det := by
    intro i
    have h := Matrix.mulVec_cramer A (fun _ => (1 : ℤ))
    change Matrix.mulVec A (Matrix.cramer A (fun _ => (1 : ℤ))) i = A.det
    simpa using congrFun h i
  have havec : Matrix.mulVec AQ (functionalVector a) = fun _ => 1 := by
    ext i
    rw [show Matrix.mulVec AQ (functionalVector a) i = ∑ j, (A i j : ℚ) * functionalVector a j by rfl]
    rw [← functional_eq_dotProduct]
    exact htight i
  have hcastc : Matrix.mulVec AQ (fun j => (c j : ℚ)) = fun _ => (A.det : ℚ) := by
    rw [cast_matrix_mulVec]
    funext i
    rw [hcA]
  have hscaled : Matrix.mulVec AQ (fun j => (A.det : ℚ) * functionalVector a j) =
      fun _ => (A.det : ℚ) := by
    rw [show (fun j => (A.det : ℚ) * functionalVector a j) =
      (A.det : ℚ) • functionalVector a by rfl, Matrix.mulVec_smul, havec]
    ext i
    simp
  have hinj : Function.Injective AQ.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  have heq := hinj (hcastc.trans hscaled.symm)
  exact ⟨hdet,c,hcA,fun j => congrFun heq j⟩

#print axioms functional_eq_dotProduct
#print axioms cramer_integer_clearing
end Epoch.Hypercube
