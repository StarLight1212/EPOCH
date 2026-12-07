/- Assemble the actual integer two-level separator for nondegenerate equality. -/
import NondegeneratePivot
import TightBasis
import IntegerLevels

namespace Epoch.Hypercube
open scoped BigOperators

theorem bordered_det_eq_row_translate {d : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin d) (Fin d) R) (r : Fin d → R) :
    (borderedMatrix A r).det = Matrix.det (fun i j => A i j - r j) := by
  classical
  rw [borderedMatrix, Matrix.det_fromBlocks_one₂₂]
  congr 1
  ext i j
  simp [Matrix.sub_apply, Matrix.mul_apply]

def supportBasisMatrix {d : ℕ} {p : Cube d → ℝ} (z : Cube d)
    (b : Fin d → {v : Cube d // 0 < p v}) : Matrix (Fin d) (Fin d) ℤ :=
  fun i j => cubeInteger (b i).val j - cubeInteger z j

def supportDisplacement {d : ℕ} (z s : Cube d) : Fin d → ℤ :=
  fun j => cubeInteger s j - cubeInteger z j

def supportSample {d : ℕ} {p : Cube d → ℝ}
    (b : Fin d → {v : Cube d // 0 < p v}) (s : Cube d) :
    (Unit ⊕ Fin d) → Cube d := Sum.elim (fun _ => s) (fun i => (b i).val)

theorem support_bordered_det_eq_sample {d : ℕ} {p : Cube d → ℝ}
    (z : Cube d) (b : Fin d → {v : Cube d // 0 < p v}) (s : Cube d) :
    (borderedMatrix (supportBasisMatrix z b) (supportDisplacement z s)).det =
      (integerSampleMatrix (supportSample b s)).det := by
  rw [bordered_det_eq_row_translate, augmented_det_eq_affine_det]
  congr 1
  ext i j
  simp [supportBasisMatrix, supportDisplacement, affineSampleMatrix, supportSample]

theorem nondegenerate_two_level_separator (k : ℕ) (p : Cube (3+k) → ℝ)
    (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v, p v = 1)
    (heq : simplexPolynomial p = facetProduct p)
    (hfacets : ∀ i, 0 < facetZero p i ∧ 0 < facetOne p i) :
    ∃ z : Cube (3+k), p z = 0 ∧
      ∃ D : ℤ, ∃ c : Fin (3+k) → ℤ, D ≠ 0 ∧
        (∀ s, 0 < p s → orientedLevel D c (supportDisplacement z s) = 0 ∨
          orientedLevel D c (supportDisplacement z s) = 1) ∧
        orientedLevel D c (supportDisplacement z z) < 0 := by
  classical
  obtain ⟨z,hz,a,ha,htop⟩ := nondegenerate_equality_full_tight_span k p hp hsum heq hfacets
  let α := {v : Cube (3+k) // 0 < p v}
  let r : α → (Fin (3+k) → ℚ) := positiveTranslatedRows p z
  obtain ⟨b,hbtight,hbli,_⟩ := full_tight_indexed_basis (3+k) (by simp) r a htop
  let A : Matrix (Fin (3+k)) (Fin (3+k)) ℤ := supportBasisMatrix z b
  have hcastrow : (fun i j => (A i j : ℚ)) = fun i => r (b i) := by
    funext i j
    simp [A,r,positiveTranslatedRows,supportBasisMatrix,supportDisplacement,
      cubeInteger,cubeRational]
  have htightA : ∀ i, a (fun j => (A i j : ℚ)) = 1 := by
    intro i
    have hi := congrFun hcastrow i
    rw [hi]
    exact hbtight i
  have hliA : LinearIndependent ℚ (fun i j => (A i j : ℚ)) := by
    rw [hcastrow]
    exact hbli
  obtain ⟨hD,c,_,hc⟩ := cramer_integer_clearing A a htightA hliA
  refine ⟨z,hz,A.det,c,hD,?_,?_⟩
  · intro s hs
    let sv : α := ⟨s,hs⟩
    have hfeas : 1 ≤ a (fun j => (supportDisplacement z s j : ℚ)) := by
      have hr : (fun j => (supportDisplacement z s j : ℚ)) = r sv := by
        funext j
        simp [r,sv,positiveTranslatedRows,supportDisplacement,cubeInteger,cubeRational]
      rw [hr]
      exact ha sv
    have hclass :
        (borderedMatrix A (supportDisplacement z s)).det = 0 ∨
        (borderedMatrix A (supportDisplacement z s)).det = 1 ∨
        (borderedMatrix A (supportDisplacement z s)).det = -1 := by
      rw [support_bordered_det_eq_sample]
      apply cube_equality_integer_support p hp hsum heq
      intro i
      cases i with
      | inl u => exact hs
      | inr i => exact (b i).property
    exact oriented_level_zero_or_one A a c (supportDisplacement z s) hD
      htightA hliA hc hfeas hclass
  · have hzdisp : supportDisplacement z z = fun _ => 0 := by
      funext j
      simp [supportDisplacement]
    rw [hzdisp]
    rcases lt_or_gt_of_ne hD with hneg | hpos
    · simp [orientedLevel,integerDot,not_lt.mpr hneg.le,hneg]
    · simp [orientedLevel,integerDot,hpos]

#print axioms bordered_det_eq_row_translate
#print axioms support_bordered_det_eq_sample
#print axioms nondegenerate_two_level_separator
end Epoch.Hypercube
