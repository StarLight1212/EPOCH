/- Convexity of an arbitrary nonnegative weighted sum of absolute minors. -/
import DeterminantConvexity

namespace Epoch.Hypercube

open scoped BigOperators

theorem weighted_abs_det_sum_updateRow_le
    {n β γ : Type*} [Fintype n] [DecidableEq n]
    [DecidableEq β] [DecidableEq γ]
    (mat : γ → Matrix n n ℝ) (i : n) (t : Finset γ)
    (weight : γ → ℝ) (hweight : ∀ g ∈ t, 0 ≤ weight g)
    (s : Finset β) (c : β → ℝ) (hc : ∀ b ∈ s, 0 ≤ c b)
    (r : β → n → ℝ) :
    ∑ g ∈ t, weight g *
        |((mat g).updateRow i (∑ b ∈ s, c b • r b)).det| ≤
      ∑ b ∈ s, c b *
        (∑ g ∈ t, weight g * |((mat g).updateRow i (r b)).det|) := by
  calc
    _ ≤ ∑ g ∈ t, weight g *
        (∑ b ∈ s, c b * |((mat g).updateRow i (r b)).det|) := by
      apply Finset.sum_le_sum
      intro g hg
      exact mul_le_mul_of_nonneg_left
        (abs_det_updateRow_finset_le (mat g) i s c hc r) (hweight g hg)
    _ = ∑ g ∈ t, ∑ b ∈ s,
        weight g * (c b * |((mat g).updateRow i (r b)).det|) := by
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.mul_sum]
    _ = ∑ b ∈ s, ∑ g ∈ t,
        weight g * (c b * |((mat g).updateRow i (r b)).det|) := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      ring

#print axioms weighted_abs_det_sum_updateRow_le

end Epoch.Hypercube
