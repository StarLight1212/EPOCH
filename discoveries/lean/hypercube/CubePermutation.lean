/- Counting prerequisites only; not the factorial orbit count. -/
import CubeHomogeneity

namespace Epoch.Hypercube
open scoped BigOperators

def orderedCubeTerm {d : ℕ} (w : Cube d → ℝ) (f : (Unit ⊕ Fin d) → Cube d) : ℝ :=
  (∏ i, w (f i)) * |((integerSampleMatrix f).det : ℝ)|

theorem repeated_sample_determinant_zero {d : ℕ}
    (f : (Unit ⊕ Fin d) → Cube d) {i j : Unit ⊕ Fin d}
    (hne : i ≠ j) (heq : f i = f j) : (integerSampleMatrix f).det = 0 := by
  apply Matrix.det_zero_of_row_eq hne
  funext k
  simp only [integerSampleMatrix, heq]

theorem repeated_sample_term_zero {d : ℕ} (w : Cube d → ℝ)
    (f : (Unit ⊕ Fin d) → Cube d) {i j : Unit ⊕ Fin d}
    (hne : i ≠ j) (heq : f i = f j) : orderedCubeTerm w f = 0 := by
  simp [orderedCubeTerm, repeated_sample_determinant_zero f hne heq]

theorem ordered_cube_term_permutation {d : ℕ} (w : Cube d → ℝ)
    (f : (Unit ⊕ Fin d) → Cube d) (σ : Equiv.Perm (Unit ⊕ Fin d)) :
    orderedCubeTerm w (f ∘ σ) = orderedCubeTerm w f := by
  classical
  have hp : (∏ i, w (f (σ i))) = ∏ i, w (f i) := by
    exact Equiv.prod_comp σ (fun i => w (f i))
  have hd : |(integerSampleMatrix (f ∘ σ)).det| = |(integerSampleMatrix f).det| := by
    change |((integerSampleMatrix f).submatrix σ (Equiv.refl _)).det| = _
    exact Matrix.abs_det_submatrix_equiv_equiv σ (Equiv.refl _) _
  have hr : |((integerSampleMatrix (f ∘ σ)).det : ℝ)| =
      |((integerSampleMatrix f).det : ℝ)| := by
    exact_mod_cast hd
  unfold orderedCubeTerm
  simp only [Function.comp_apply, hp, hr]

#print axioms repeated_sample_term_zero
#print axioms ordered_cube_term_permutation
end Epoch.Hypercube
