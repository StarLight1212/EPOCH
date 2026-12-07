/- Absolute pair differences are affine on a fixed braid cone. -/
import MultiRowMinorSum

namespace Epoch.Hypercube

open scoped BigOperators

theorem abs_sub_finite_affine
    {β : Type*} [Fintype β]
    (c z₀ z₁ : β → ℝ) (hc : ∀ b, 0 ≤ c b) (hz : ∀ b, z₀ b ≤ z₁ b)
    (y₀ y₁ : ℝ) (hy₀ : y₀ = ∑ b, c b * z₀ b)
    (hy₁ : y₁ = ∑ b, c b * z₁ b) :
    |y₀ - y₁| = ∑ b, c b * |z₀ b - z₁ b| := by
  have hy : y₀ ≤ y₁ := by
    rw [hy₀, hy₁]
    apply Finset.sum_le_sum
    intro b _
    exact mul_le_mul_of_nonneg_left (hz b) (hc b)
  rw [abs_of_nonpos (sub_nonpos.mpr hy)]
  simp_rw [abs_of_nonpos (sub_nonpos.mpr (hz _))]
  rw [hy₀, hy₁, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem weighted_pair_abs_sum_affine
    {β γ : Type*} [Fintype β] [Fintype γ]
    (c : β → ℝ) (hc : ∀ b, 0 ≤ c b)
    (weight y₀ y₁ : γ → ℝ) (z₀ z₁ : β → γ → ℝ)
    (hz : ∀ b g, z₀ b g ≤ z₁ b g)
    (hy₀ : ∀ g, y₀ g = ∑ b, c b * z₀ b g)
    (hy₁ : ∀ g, y₁ g = ∑ b, c b * z₁ b g) :
    ∑ g, weight g * |y₀ g - y₁ g| =
      ∑ b, c b * (∑ g, weight g * |z₀ b g - z₁ b g|) := by
  calc
    _ = ∑ g, weight g * (∑ b, c b * |z₀ b g - z₁ b g|) := by
      apply Finset.sum_congr rfl
      intro g _
      rw [abs_sub_finite_affine c (fun b => z₀ b g) (fun b => z₁ b g)
        hc (fun b => hz b g) (y₀ g) (y₁ g) (hy₀ g) (hy₁ g)]
    _ = ∑ g, ∑ b, weight g * (c b * |z₀ b g - z₁ b g|) := by
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.mul_sum]
    _ = ∑ b, ∑ g, weight g * (c b * |z₀ b g - z₁ b g|) := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      ring

#print axioms abs_sub_finite_affine
#print axioms weighted_pair_abs_sum_affine

end Epoch.Hypercube
