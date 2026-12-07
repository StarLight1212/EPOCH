/- Rational direction existence and strict tight-span growth. -/
import PivotStep
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Epoch.Hypercube

variable {α E : Type*} [Fintype α] [AddCommGroup E] [Module ℚ E]

def tightSpan (r : α → E) (a : E →ₗ[ℚ] ℚ) : Submodule ℚ E :=
  Submodule.span ℚ (r '' {i | a (r i) = 1})

theorem pivot_direction_exists (r : α → E) (a : E →ₗ[ℚ] ℚ)
    (hspan : Submodule.span ℚ (Set.range r) = ⊤) (hproper : tightSpan r a ≠ ⊤) :
    ∃ h : E →ₗ[ℚ] ℚ, (∀ i, a (r i) = 1 → h (r i) = 0) ∧ ∃ i, h (r i) < 0 := by
  classical
  obtain ⟨h,hn,hker⟩ := (tightSpan r a).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hproper)
  have ht : ∀ i, a (r i) = 1 → h (r i) = 0 := by
    intro i hi
    exact hker (Submodule.subset_span ⟨i,hi,rfl⟩)
  have hex : ∃ i, h (r i) ≠ 0 := by
    by_contra hnone
    push_neg at hnone
    have hk : Submodule.span ℚ (Set.range r) ≤ LinearMap.ker h := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hnone i
    rw [hspan] at hk
    exact hn (LinearMap.ker_eq_top.mp (top_unique hk))
  obtain ⟨i,hi⟩ := hex
  by_cases hneg : h (r i) < 0
  · exact ⟨h,ht,i,hneg⟩
  · refine ⟨-h,?_,i,?_⟩
    · intro j hj
      simp [ht j hj]
    · change -h (r i) < 0
      exact neg_neg_of_pos (lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm hi))

theorem feasible_pivot_strict_span (r : α → E) (a : E →ₗ[ℚ] ℚ)
    (hspan : Submodule.span ℚ (Set.range r) = ⊤)
    (ha : ∀ i, 1 ≤ a (r i)) (hproper : tightSpan r a ≠ ⊤) :
    ∃ a' : E →ₗ[ℚ] ℚ, (∀ i, 1 ≤ a' (r i)) ∧ tightSpan r a < tightSpan r a' := by
  classical
  obtain ⟨h,ht,hnegative⟩ := pivot_direction_exists r a hspan hproper
  obtain ⟨δ,k,hδ,hk,hfeas,hold,hnew⟩ := rational_feasible_pivot
    (fun i => a (r i)) (fun i => h (r i)) ha ht hnegative
  let a' : E →ₗ[ℚ] ℚ := a + δ • h
  have happ : ∀ x, a' x = a x + δ*h x := by intro x; rfl
  have hle : tightSpan r a ≤ tightSpan r a' := by
    apply Submodule.span_mono
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨i, by change a' (r i) = 1; rw [happ]; exact hold i hi, rfl⟩
  have hker : tightSpan r a ≤ LinearMap.ker h := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact ht i hi
  have hmem : r k ∈ tightSpan r a' :=
    Submodule.subset_span ⟨k, by change a' (r k) = 1; rw [happ]; exact hnew, rfl⟩
  refine ⟨a',fun i => by rw [happ]; exact hfeas i, lt_of_le_of_ne hle ?_⟩
  intro heq
  have hz : h (r k) = 0 := hker (heq.symm ▸ hmem)
  rw [hz] at hk
  exact (lt_irrefl 0) hk

theorem feasible_pivot_rank_growth [FiniteDimensional ℚ E]
    (r : α → E) (a : E →ₗ[ℚ] ℚ) (hspan : Submodule.span ℚ (Set.range r) = ⊤)
    (ha : ∀ i, 1 ≤ a (r i)) (hproper : tightSpan r a ≠ ⊤) :
    ∃ a' : E →ₗ[ℚ] ℚ, (∀ i, 1 ≤ a' (r i)) ∧
      Module.finrank ℚ (tightSpan r a) < Module.finrank ℚ (tightSpan r a') := by
  obtain ⟨a',ha',hlt⟩ := feasible_pivot_strict_span r a hspan ha hproper
  exact ⟨a',ha',Submodule.finrank_lt_finrank_of_lt hlt⟩

#print axioms pivot_direction_exists
#print axioms feasible_pivot_strict_span
#print axioms feasible_pivot_rank_growth
end Epoch.Hypercube
