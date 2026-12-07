/- Nondegenerate equality in every d>=3 supplies the full-tight-span pivot object. -/
import MissingVertex
import CubePivotBridge

namespace Epoch.Hypercube
open scoped BigOperators

theorem nondegenerate_equality_full_tight_span (k : ℕ) (p : Cube (3+k) → ℝ)
    (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v, p v = 1)
    (heq : simplexPolynomial p = facetProduct p)
    (hfacets : ∀ i, 0 < facetZero p i ∧ 0 < facetOne p i) :
    ∃ z : Cube (3+k), p z = 0 ∧
      ∃ a : (Fin (3+k) → ℚ) →ₗ[ℚ] ℚ,
        (∀ v : {v : Cube (3+k) // 0 < p v},
          1 ≤ a (positiveTranslatedRows p z v)) ∧
        tightSpan (positiveTranslatedRows p z) a = ⊤ := by
  obtain ⟨z,hz⟩ := determinant_two_missing_vertex k p hp hsum heq
  obtain ⟨a,ha,htop⟩ := cube_support_full_tight_span p hp hsum heq hfacets z hz
  exact ⟨z,hz,a,ha,htop⟩

#print axioms nondegenerate_equality_full_tight_span
end Epoch.Hypercube
