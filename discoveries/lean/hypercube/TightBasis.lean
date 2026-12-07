/- Select a dimension-sized basis from full tight rows. -/
import PivotTermination
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

namespace Epoch.Hypercube

theorem full_tight_vector_basis {α E : Type*} [Fintype α]
    [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    (d : ℕ) (hdim : Module.finrank ℚ E = d)
    (r : α → E) (a : E →ₗ[ℚ] ℚ) (htop : tightSpan r a = ⊤) :
    ∃ q : Fin d → E, (∀ i, q i ∈ r '' {j | a (r j) = 1}) ∧
      LinearIndependent ℚ q ∧ Submodule.span ℚ (Set.range q) = ⊤ := by
  classical
  let s : Set E := r '' {j | a (r j) = 1}
  have hs : Submodule.span ℚ s = ⊤ := htop
  obtain ⟨q,hmem,hspan,hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ s
  have hcard : Module.finrank ℚ (Submodule.span ℚ s) = d := by rw [hs]; simpa using hdim
  let e : Fin d ≃ Fin (Module.finrank ℚ (Submodule.span ℚ s)) := finCongr hcard.symm
  refine ⟨q ∘ e,fun i => hmem (e i),hli.comp _ e.injective,?_⟩
  rw [Set.range_comp]
  have herange : Set.range e = Set.univ := e.surjective.range_eq
  rw [herange, Set.image_univ, hspan, hs]

theorem full_tight_indexed_basis {α E : Type*} [Fintype α]
    [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    (d : ℕ) (hdim : Module.finrank ℚ E = d)
    (r : α → E) (a : E →ₗ[ℚ] ℚ) (htop : tightSpan r a = ⊤) :
    ∃ b : Fin d → α, (∀ i, a (r (b i)) = 1) ∧
      LinearIndependent ℚ (fun i => r (b i)) ∧
      Submodule.span ℚ (Set.range (fun i => r (b i))) = ⊤ := by
  classical
  obtain ⟨q,hq,hli,hspan⟩ := full_tight_vector_basis d hdim r a htop
  have hex : ∀ i, ∃ j : α, a (r j) = 1 ∧ q i = r j := by
    intro i
    obtain ⟨j,hj,heq⟩ := hq i
    exact ⟨j,hj,heq.symm⟩
  let b : Fin d → α := fun i => Classical.choose (hex i)
  have hb : ∀ i, q i = r (b i) := fun i => (Classical.choose_spec (hex i)).2
  refine ⟨b,fun i => (Classical.choose_spec (hex i)).1,?_,?_⟩
  · simpa only [← hb] using hli
  · simpa only [← hb] using hspan

#print axioms full_tight_vector_basis
#print axioms full_tight_indexed_basis
end Epoch.Hypercube
