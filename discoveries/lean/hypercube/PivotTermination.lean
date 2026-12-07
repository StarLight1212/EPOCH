/- Full-tight-span feasible point by well-founded rank deficit. -/
import PivotRank
import Lean.Elab.Tactic.Omega

namespace Epoch.Hypercube

theorem exists_full_tight_span {α E : Type*} [Fintype α]
    [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    (r : α → E) (hspan : Submodule.span ℚ (Set.range r) = ⊤)
    (a₀ : E →ₗ[ℚ] ℚ) (ha₀ : ∀ i, 1 ≤ a₀ (r i)) :
    ∃ a : E →ₗ[ℚ] ℚ, (∀ i, 1 ≤ a (r i)) ∧ tightSpan r a = ⊤ := by
  classical
  have aux : ∀ k : ℕ, ∀ a : E →ₗ[ℚ] ℚ,
      (∀ i, 1 ≤ a (r i)) →
      Module.finrank ℚ E - Module.finrank ℚ (tightSpan r a) = k →
      ∃ b : E →ₗ[ℚ] ℚ, (∀ i, 1 ≤ b (r i)) ∧ tightSpan r b = ⊤ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a ha hk
      by_cases ht : tightSpan r a = ⊤
      · exact ⟨a,ha,ht⟩
      · obtain ⟨b,hb,hinc⟩ := feasible_pivot_rank_growth r a hspan ha ht
        have hle := Submodule.finrank_le (tightSpan r b)
        have hless : Module.finrank ℚ E - Module.finrank ℚ (tightSpan r b) < k := by omega
        exact ih _ hless b hb rfl
  exact aux _ a₀ ha₀ rfl

#print axioms exists_full_tight_span
end Epoch.Hypercube
