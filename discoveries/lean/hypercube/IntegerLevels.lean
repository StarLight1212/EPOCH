/- Cramer-oriented support levels are 0 or 1 under bordered determinant restrictions. -/
import BorderedDeterminant
import Mathlib.Tactic.Linarith

namespace Epoch.Hypercube
open scoped BigOperators

def integerDot {d : ℕ} (c r : Fin d → ℤ) : ℤ := ∑ j, r j * c j

def orientedLevel {d : ℕ} (D : ℤ) (c r : Fin d → ℤ) : ℤ :=
  if 0 < D then integerDot c r - D else D - integerDot c r

theorem cast_integer_dot {d : ℕ} (c r : Fin d → ℤ) :
    ((integerDot c r : ℤ) : ℚ) = ∑ j, (r j : ℚ) * (c j : ℚ) := by
  simp [integerDot, Int.cast_sum, Int.cast_mul]

theorem cramer_dot_eq_det_mul_functional {d : ℕ}
    (a : (Fin d → ℚ) →ₗ[ℚ] ℚ) (A : Matrix (Fin d) (Fin d) ℤ)
    (c r : Fin d → ℤ)
    (hc : ∀ j, (c j : ℚ) = (A.det : ℚ) * functionalVector a j) :
    ((integerDot c r : ℤ) : ℚ) = (A.det : ℚ) * a (fun j => (r j : ℚ)) := by
  rw [cast_integer_dot]
  calc
    _ = ∑ j, (r j : ℚ) * ((A.det : ℚ) * functionalVector a j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hc]
    _ = (A.det : ℚ) * ∑ j, (r j : ℚ) * functionalVector a j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [← functional_eq_dotProduct]

theorem oriented_level_zero_or_one {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℤ) (a : (Fin d → ℚ) →ₗ[ℚ] ℚ)
    (c r : Fin d → ℤ) (hD : A.det ≠ 0)
    (htight : ∀ i, a (fun j => (A i j : ℚ)) = 1)
    (hli : LinearIndependent ℚ (fun i j => (A i j : ℚ)))
    (hc : ∀ j, (c j : ℚ) = (A.det : ℚ) * functionalVector a j)
    (hfeas : 1 ≤ a (fun j => (r j : ℚ)))
    (hclass : (borderedMatrix A r).det = 0 ∨ (borderedMatrix A r).det = 1 ∨
      (borderedMatrix A r).det = -1) :
    orientedLevel A.det c r = 0 ∨ orientedLevel A.det c r = 1 := by
  have hdot := cramer_dot_eq_det_mul_functional a A c r hc
  let AQ := castIntMatrix A
  have hrow : AQ.row = fun i j => (A i j : ℚ) := by rfl
  have hunit : IsUnit AQ := Matrix.linearIndependent_rows_iff_isUnit.mp (hrow ▸ hli)
  have hmap : AQ.det = (A.det : ℚ) := by
    symm
    exact RingHom.map_det (Int.castRingHom ℚ) A
  have htightQ : ∀ i, a (AQ.row i) = 1 := by
    intro i
    exact htight i
  have hborder : ((borderedMatrix A r).det : ℚ) =
      (A.det : ℚ) * (1 - a (fun j => (r j : ℚ))) := by
    calc
      _ = (borderedMatrix AQ (fun j => (r j : ℚ))).det := cast_bordered_det A r
      _ = AQ.det * (1 - a (fun j => (r j : ℚ))) :=
        bordered_det_tight_functional AQ (fun j => (r j : ℚ)) a htightQ hunit
      _ = _ := by rw [hmap]
  have hbint : (borderedMatrix A r).det = A.det - integerDot c r := by
    have hq : (((borderedMatrix A r).det : ℤ) : ℚ) =
        (((A.det - integerDot c r : ℤ) : ℚ)) := by
      calc
        _ = (A.det : ℚ) * (1 - a (fun j => (r j : ℚ))) := hborder
        _ = (A.det : ℚ) - (integerDot c r : ℚ) := by rw [hdot]; ring
        _ = _ := by push_cast; rfl
    exact_mod_cast hq
  rcases lt_or_gt_of_ne hD with hneg | hpos
  · have hnonneg : 0 ≤ A.det - integerDot c r := by
      have hq : (0 : ℚ) ≤ (A.det : ℚ) - (integerDot c r : ℚ) := by
        rw [hdot]
        have hdq : (A.det : ℚ) < 0 := by exact_mod_cast hneg
        nlinarith
      exact_mod_cast hq
    simp [orientedLevel, not_lt.mpr hneg.le]
    rcases hclass with he | he | he <;> rw [hbint] at he <;> omega
  · have hnonneg : 0 ≤ integerDot c r - A.det := by
      have hq : (0 : ℚ) ≤ (integerDot c r : ℚ) - (A.det : ℚ) := by
        rw [hdot]
        have hdq : (0 : ℚ) < (A.det : ℚ) := by exact_mod_cast hpos
        nlinarith
      exact_mod_cast hq
    simp [orientedLevel,hpos]
    rcases hclass with he | he | he <;> rw [hbint] at he <;> omega

#print axioms cramer_dot_eq_det_mul_functional
#print axioms oriented_level_zero_or_one

end Epoch.Hypercube
