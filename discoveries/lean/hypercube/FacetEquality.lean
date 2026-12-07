/- Facet-zero sufficiency only; the converse geometric classification remains. -/
import HypercubeInequality

namespace Epoch.Hypercube
open scoped BigOperators

theorem simplex_polynomial_nonnegative {d : ℕ} (w : Cube d → ℝ)
    (hw : ∀ v, 0 ≤ w v) : 0 ≤ simplexPolynomial w := by
  classical
  unfold simplexPolynomial
  apply Finset.sum_nonneg
  intro S _
  apply mul_nonneg (abs_nonneg _)
  exact Finset.prod_nonneg (fun v _ => hw v)

theorem facet_product_zero {d : ℕ} (w : Cube d → ℝ) (i : Fin d)
    (h : facetZero w i = 0 ∨ facetOne w i = 0) : facetProduct w = 0 := by
  classical
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases h with h | h <;> simp [h]

theorem facet_zero_gives_equality {d : ℕ} (hd : 1 ≤ d)
    (w : Cube d → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hfacet : ∃ i, facetZero w i = 0 ∨ facetOne w i = 0) :
    simplexPolynomial w * (∑ v, w v)^(d-1) = facetProduct w := by
  classical
  obtain ⟨i,hi⟩ := hfacet
  have hz := facet_product_zero w i hi
  have hu := hypercube_polynomial_inequality hd w hw
  change simplexPolynomial w * (∑ v, w v)^(d-1) ≤ facetProduct w at hu
  apply le_antisymm hu
  rw [hz]
  exact mul_nonneg (simplex_polynomial_nonnegative w hw)
    (pow_nonneg (Finset.sum_nonneg (fun v _ => hw v)) _)

#print axioms simplex_polynomial_nonnegative
#print axioms facet_zero_gives_equality
end Epoch.Hypercube
