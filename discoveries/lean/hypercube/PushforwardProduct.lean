/- Arbitrary-arity finite pushforward for the repeated-column determinant polynomial. -/
import PushforwardAggregation

namespace Epoch.Hypercube

open scoped BigOperators

theorem pushforward_product_kernel
    {α β I : Type*} [Fintype α] [Fintype β] [Fintype I]
    [DecidableEq β] [DecidableEq I]
    (v : α → β) (w : α → ℝ) (K : (I → β) → ℝ) :
    ∑ f : I → β, (∏ i, pushforwardWeight v w (f i)) * K f =
      ∑ g : I → α, (∏ i, w (g i)) * K (fun i => v (g i)) := by
  classical
  calc
    _ = ∑ f : I → β,
        (∑ g : I → α,
          ∏ i, if v (g i) = f i then w (g i) else 0) * K f := by
      unfold pushforwardWeight
      apply Finset.sum_congr rfl
      intro f _
      rw [Fintype.prod_sum]
    _ = ∑ f : I → β, ∑ g : I → α,
        (∏ i, if v (g i) = f i then w (g i) else 0) * K f := by
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.sum_mul]
    _ = ∑ g : I → α, ∑ f : I → β,
        (∏ i, if v (g i) = f i then w (g i) else 0) * K f := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.sum_eq_single (fun i => v (g i))]
      · simp
      · intro f _ hne
        have hex : ∃ i, v (g i) ≠ f i := by
          by_contra hnone
          apply hne
          funext i
          by_contra hi
          exact hnone ⟨i, Ne.symm hi⟩
        obtain ⟨i, hi⟩ := hex
        have hfactor : (if v (g i) = f i then w (g i) else 0) = 0 := if_neg hi
        have hprod : (∏ j, if v (g j) = f j then w (g j) else 0) = 0 := by
          exact Finset.prod_eq_zero (Finset.mem_univ i) hfactor
        rw [hprod, zero_mul]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim

theorem pushforward_augmented_determinant_sum
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {d : ℕ} (v : α → β) (w : α → ℝ)
    (K : ((Unit ⊕ Fin d) → β) → ℝ) :
    ∑ f : (Unit ⊕ Fin d) → β,
        (∏ i, pushforwardWeight v w (f i)) * K f =
      ∑ g : (Unit ⊕ Fin d) → α,
        (∏ i, w (g i)) * K (fun i => v (g i)) := by
  exact pushforward_product_kernel v w K

#print axioms pushforward_product_kernel
#print axioms pushforward_augmented_determinant_sum

end Epoch.Hypercube
