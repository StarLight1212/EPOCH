/- Necessary full-dimensional support witness under nondegenerate equality. -/
import EqualityChain

namespace Epoch.Hypercube
open scoped BigOperators

theorem equality_unimodular_support_witness {d : ℕ} (p : Cube d → ℝ)
    (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v, p v = 1)
    (heq : simplexPolynomial p = facetProduct p)
    (hfacets : ∀ i, 0 < facetZero p i ∧ 0 < facetOne p i) :
    ∃ f : (Unit ⊕ Fin d) → Cube d, (∀ i, 0 < p (f i)) ∧
      ((integerSampleMatrix f).det = 1 ∨ (integerSampleMatrix f).det = -1) := by
  classical
  have hF : 0 < facetProduct p :=
    Finset.prod_pos (fun i _ => mul_pos (hfacets i).1 (hfacets i).2)
  have hO : 0 < orderedCubeSum p := by
    rw [ordered_sum_eq_factorial_unordered, unordered_sum_eq_simplex_polynomial, heq]
    exact mul_pos (by exact_mod_cast Nat.factorial_pos (d+1)) hF
  obtain ⟨f,hf⟩ : ∃ f : (Unit ⊕ Fin d) → Cube d,
      0 < (∏ i, p (f i)) * |((integerSampleMatrix f).det : ℝ)| := by
    by_contra h
    push_neg at h
    have hs : orderedCubeSum p ≤ 0 := Finset.sum_nonpos (fun f _ => h f)
    exact (not_lt_of_ge hs) hO
  have hprod : (∏ i, p (f i)) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hf
    exact (lt_irrefl 0) hf
  have hpoints : ∀ i, 0 < p (f i) := by
    intro i
    have hn := Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
    exact lt_of_le_of_ne (hp (f i)) (Ne.symm hn)
  have hdet : (integerSampleMatrix f).det ≠ 0 := by
    intro hz
    simp [hz] at hf
  have hclass := cube_equality_integer_support p hp hsum heq f hpoints
  exact ⟨f, hpoints, hclass.resolve_left hdet⟩

#print axioms equality_unimodular_support_witness
end Epoch.Hypercube
