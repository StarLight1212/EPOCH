/- Actual nondegenerate cube equality supplies the rational pivot hypotheses. -/
import UnimodularWitness
import CubeRational
import TranslatedSpan
import PivotTermination

namespace Epoch.Hypercube
open scoped BigOperators

def positiveTranslatedRows {d : ℕ} (p : Cube d → ℝ) (z : Cube d)
    (v : {v : Cube d // 0 < p v}) : Fin d → ℚ := cubeRational v.val - cubeRational z

theorem affine_sample_rational_cast {d : ℕ} (f : (Unit ⊕ Fin d) → Cube d) :
    Matrix.det (fun i j => cubeRational (f (Sum.inr i)) j - cubeRational (f (Sum.inl ())) j) =
      ((affineSampleMatrix f).det : ℚ) := by
  classical
  symm
  change (Int.castRingHom ℚ) ((affineSampleMatrix f).det) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change (((cubeInteger (f (Sum.inr i)) j - cubeInteger (f (Sum.inl ())) j : ℤ) : ℚ)) = _
  simp [cubeInteger, cubeRational]

theorem cube_support_full_tight_span {d : ℕ} (p : Cube d → ℝ)
    (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v, p v = 1)
    (heq : simplexPolynomial p = facetProduct p)
    (hfacets : ∀ i, 0 < facetZero p i ∧ 0 < facetOne p i)
    (z : Cube d) (hz : p z = 0) :
    ∃ a : (Fin d → ℚ) →ₗ[ℚ] ℚ,
      (∀ v : {v : Cube d // 0 < p v}, 1 ≤ a (positiveTranslatedRows p z v)) ∧
      tightSpan (positiveTranslatedRows p z) a = ⊤ := by
  classical
  obtain ⟨f,hpoints,hclass⟩ := equality_unimodular_support_witness p hp hsum heq hfacets
  have hi : (affineSampleMatrix f).det ≠ 0 := by
    rw [← augmented_det_eq_affine_det]
    rcases hclass with h | h <;> rw [h] <;> norm_num
  have hq : Matrix.det (fun i j => cubeRational (f (Sum.inr i)) j - cubeRational (f (Sum.inl ())) j) ≠ 0 := by
    rw [affine_sample_rational_cast]
    exact_mod_cast hi
  let g : (Unit ⊕ Fin d) → {v : Cube d // 0 < p v} := fun i => ⟨f i,hpoints i⟩
  have hspan : Submodule.span ℚ (Set.range (positiveTranslatedRows p z)) = ⊤ :=
    translated_support_spans (fun v : {v : Cube d // 0 < p v} => cubeRational v.val)
      (cubeRational z) g hq
  have hfeasible : ∀ v : {v : Cube d // 0 < p v},
      1 ≤ missingVertexFunctional z (positiveTranslatedRows p z v) := by
    intro v
    apply missing_vertex_feasible
    intro h
    have hpos := v.property
    rw [h,hz] at hpos
    exact (lt_irrefl 0) hpos
  exact exists_full_tight_span (positiveTranslatedRows p z) hspan (missingVertexFunctional z) hfeasible

#print axioms affine_sample_rational_cast
#print axioms cube_support_full_tight_span
end Epoch.Hypercube
