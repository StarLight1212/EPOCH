/- Integer equality prerequisite, not the full geometric equality classification. -/
import MomentComparison

namespace Epoch.Hypercube

theorem integer_abs_square_equality (z : ℤ) :
    |z| = z^2 ↔ z = 0 ∨ z = 1 ∨ z = -1 := by
  constructor
  · intro h
    by_cases hz : 0 ≤ z
    · rw [abs_of_nonneg hz] at h
      by_cases hzero : z = 0
      · exact Or.inl hzero
      · have hone : 1 ≤ z := by omega
        have he : z = 1 := by nlinarith
        exact Or.inr (Or.inl he)
    · have hneg : z < 0 := by omega
      rw [abs_of_neg hneg] at h
      have hone : z ≤ -1 := by omega
      have he : z = -1 := by nlinarith
      exact Or.inr (Or.inr he)
  · rintro (rfl | rfl | rfl) <;> norm_num

theorem positive_weight_integer_equality (a : ℝ) (ha : 0 < a) (z : ℤ)
    (h : a * |(z : ℝ)| = a * (z : ℝ)^2) : z = 0 ∨ z = 1 ∨ z = -1 := by
  have hz : |(z : ℝ)| = (z : ℝ)^2 := (mul_left_cancel₀ (ne_of_gt ha)) h
  apply (integer_abs_square_equality z).mp
  exact_mod_cast hz

#print axioms integer_abs_square_equality
#print axioms positive_weight_integer_equality

theorem weighted_integer_equality_support {α : Type*} (s : Finset α)
    (w : α → ℝ) (D : α → ℤ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (heq : (∑ i ∈ s, w i * |(D i : ℝ)|) = ∑ i ∈ s, w i * (D i : ℝ)^2) :
    ∀ i ∈ s, 0 < w i → D i = 0 ∨ D i = 1 ∨ D i = -1 := by
  classical
  have hn : ∀ i ∈ s, 0 ≤ w i * ((D i : ℝ)^2 - |(D i : ℝ)|) := by
    intro i hi
    apply mul_nonneg (hw i hi)
    apply sub_nonneg.mpr
    exact_mod_cast integer_abs_le_square (D i)
  have hz : (∑ i ∈ s, w i * ((D i : ℝ)^2 - |(D i : ℝ)|)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [heq, sub_self]
  have each := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz
  intro i hi hpos
  apply positive_weight_integer_equality (w i) hpos (D i)
  have h := each i hi
  rw [mul_sub] at h
  exact (sub_eq_zero.mp h).symm

#print axioms weighted_integer_equality_support
end Epoch.Hypercube
