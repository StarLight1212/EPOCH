/- Lightweight finite-product proof, usable for determinant Leibniz sums. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs

namespace Epoch.Hypercube
open scoped BigOperators
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

theorem signed_product_mixture_expansion
    {n β γ : Type*} [Fintype n] [Fintype β] [Fintype γ]
    (a : γ → R) (c : n → β → R) (r : γ → n → β → R) :
    (∑ g, a g * ∏ i, ∑ b, c i b * r g i b) =
      ∑ f : n → β, (∏ i, c i (f i)) * (∑ g, a g * ∏ i, r g i (f i)) := by
  classical
  simp_rw [Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  simp_rw [Finset.prod_mul_distrib]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  simp only [mul_comm, mul_left_comm, mul_assoc]

theorem abs_signed_product_mixture_le
    {n β γ : Type*} [Fintype n] [Fintype β] [Fintype γ]
    (a : γ → R) (c : n → β → R) (hc : ∀ i b, 0 ≤ c i b)
    (r : γ → n → β → R) :
    |∑ g, a g * ∏ i, ∑ b, c i b * r g i b| ≤
      ∑ f : n → β, (∏ i, c i (f i)) * |∑ g, a g * ∏ i, r g i (f i)| := by
  rw [signed_product_mixture_expansion]
  calc
    _ ≤ ∑ f : n → β, |(∏ i, c i (f i)) * (∑ g, a g * ∏ i, r g i (f i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => hc i (f i))]

#print axioms signed_product_mixture_expansion
#print axioms abs_signed_product_mixture_le
end Epoch.Hypercube
