/- Full d>=3 equality classification for the determinant-polynomial inequality. -/
import EqualityContradiction
import FacetEquality

namespace Epoch.Hypercube
open scoped BigOperators

theorem simplex_polynomial_scale {d : ℕ} (c : ℝ) (w : Cube d → ℝ) :
    simplexPolynomial (fun v => c*w v) = c^(d+1)*simplexPolynomial w := by
  classical
  unfold simplexPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [show (∏ v ∈ S.val, c*w v) = c^(d+1)*(∏ v ∈ S.val, w v) by
    rw [Finset.prod_mul_distrib, Finset.prod_const, S.property]]
  ring

theorem facet_mass_nonnegative {d : ℕ} (w : Cube d → ℝ)
    (hw : ∀ v, 0 ≤ w v) (i : Fin d) :
    0 ≤ facetZero w i ∧ 0 ≤ facetOne w i := by
  constructor
  · unfold facetZero
    apply Finset.sum_nonneg
    intro v _
    split <;> simp_all
  · unfold facetOne
    apply Finset.sum_nonneg
    intro v _
    split <;> simp_all

theorem hypercube_equality_iff_zero_facet (k : ℕ) (w : Cube (3+k) → ℝ)
    (hw : ∀ v, 0 ≤ w v) :
    simplexPolynomial w * (∑ v, w v)^(3+k-1) = facetProduct w ↔
      ∃ i, facetZero w i = 0 ∨ facetOne w i = 0 := by
  classical
  constructor
  · intro heq
    by_contra hn
    push_neg at hn
    have hfacets : ∀ i, 0 < facetZero w i ∧ 0 < facetOne w i := by
      intro i
      obtain ⟨hz,ho⟩ := facet_mass_nonnegative w hw i
      exact ⟨lt_of_le_of_ne hz (Ne.symm (hn i).1),
        lt_of_le_of_ne ho (Ne.symm (hn i).2)⟩
    let T := ∑ v, w v
    have hT : 0 < T := by
      have hm := facet_mass_sum w (0 : Fin (3+k))
      change facetZero w 0 + facetOne w 0 = T at hm
      nlinarith [(hfacets 0).1,(hfacets 0).2]
    let p : Cube (3+k) → ℝ := fun v => T⁻¹*w v
    have hp : ∀ v, 0 ≤ p v := fun v => mul_nonneg (inv_nonneg.mpr hT.le) (hw v)
    have hsum : ∑ v, p v = 1 := by
      dsimp [p]
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ (ne_of_gt hT)
    have hpower : T⁻¹^(2*(3+k))*T^(3+k-1) = T⁻¹^((3+k)+1) := by
      have hexp : ((3+k)+1)+(3+k-1) = 2*(3+k) := by omega
      rw [← hexp,pow_add,mul_assoc,← mul_pow]
      rw [inv_mul_cancel₀ (ne_of_gt hT),one_pow,mul_one]
    have hpeq : simplexPolynomial p = facetProduct p := by
      rw [show p = fun v => T⁻¹*w v by rfl, simplex_polynomial_scale,
        facet_product_scale,← heq,← hpower]
      ring
    have hpfacets : ∀ i, 0 < facetZero p i ∧ 0 < facetOne p i := by
      intro i
      rw [show p = fun v => T⁻¹*w v by rfl,facet_zero_scale,facet_one_scale]
      exact ⟨mul_pos (inv_pos.mpr hT) (hfacets i).1,
        mul_pos (inv_pos.mpr hT) (hfacets i).2⟩
    exact no_normalized_nondegenerate_equality k p hp hsum hpfacets hpeq
  · exact facet_zero_gives_equality (by omega) w hw

#print axioms simplex_polynomial_scale
#print axioms hypercube_equality_iff_zero_facet
end Epoch.Hypercube
