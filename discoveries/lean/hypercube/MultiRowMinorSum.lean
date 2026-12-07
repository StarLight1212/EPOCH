/- Multi-row convexity for weighted minor families and product-layer reduction. -/
import MultiRowExpansion

namespace Epoch.Hypercube

open scoped BigOperators

theorem weighted_abs_det_sum_rowMixture_le
    {n β γ : Type*} [Fintype n] [DecidableEq n]
    [Fintype β] [Fintype γ]
    (weight : γ → ℝ) (hweight : ∀ g, 0 ≤ weight g)
    (c : n → β → ℝ) (hc : ∀ i b, 0 ≤ c i b)
    (r : γ → n → β → n → ℝ) :
    ∑ g, weight g * |(rowMixture c (r g)).det| ≤
      ∑ choice : n → β, (∏ i, c i (choice i)) *
        (∑ g, weight g * |(selectedRows (r g) choice).det|) := by
  calc
    _ ≤ ∑ g, weight g *
        (∑ choice : n → β, (∏ i, c i (choice i)) *
          |(selectedRows (r g) choice).det|) := by
      apply Finset.sum_le_sum
      intro g _
      exact mul_le_mul_of_nonneg_left (abs_det_rowMixture_le c hc (r g)) (hweight g)
    _ = ∑ g, ∑ choice : n → β,
        weight g * ((∏ i, c i (choice i)) *
          |(selectedRows (r g) choice).det|) := by
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.mul_sum]
    _ = ∑ choice : n → β, ∑ g,
        weight g * ((∏ i, c i (choice i)) *
          |(selectedRows (r g) choice).det|) := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro choice _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      ring

theorem product_layer_expansion {n β : Type*} [Fintype n] [DecidableEq n] [Fintype β]
    (c g : n → β → ℝ) :
    ∏ i, (∑ b, c i b * g i b) =
      ∑ choice : n → β, (∏ i, c i (choice i)) * ∏ i, g i (choice i) := by
  classical
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro choice _
  rw [Finset.prod_mul_distrib]

theorem finite_multiconvex_product_reduction
    {n β : Type*} [Fintype n] [DecidableEq n] [Fintype β]
    (c g : n → β → ℝ) (hc : ∀ i b, 0 ≤ c i b)
    (F0 : ℝ) (Fchoice : (n → β) → ℝ)
    (hconvex : F0 ≤ ∑ choice : n → β,
      (∏ i, c i (choice i)) * Fchoice choice)
    (hvertex : ∀ choice, Fchoice choice ≤ ∏ i, g i (choice i)) :
    F0 ≤ ∏ i, ∑ b, c i b * g i b := by
  classical
  calc
    F0 ≤ ∑ choice : n → β,
        (∏ i, c i (choice i)) * Fchoice choice := hconvex
    _ ≤ ∑ choice : n → β,
        (∏ i, c i (choice i)) * ∏ i, g i (choice i) := by
      apply Finset.sum_le_sum
      intro choice _
      exact mul_le_mul_of_nonneg_left (hvertex choice)
        (Finset.prod_nonneg (fun i _ => hc i (choice i)))
    _ = _ := (product_layer_expansion c g).symm

#print axioms weighted_abs_det_sum_rowMixture_le
#print axioms product_layer_expansion
#print axioms finite_multiconvex_product_reduction

end Epoch.Hypercube
