/- Nonzero affine determinant supplies spanning after any translation, over Q. -/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

namespace Epoch.Hypercube

theorem translated_support_spans {α : Type*} {d : ℕ}
    (x : α → Fin d → ℚ) (z : Fin d → ℚ) (f : (Unit ⊕ Fin d) → α)
    (hdet : Matrix.det (fun i j => x (f (Sum.inr i)) j - x (f (Sum.inl ())) j) ≠ 0) :
    Submodule.span ℚ (Set.range (fun a => x a - z)) = ⊤ := by
  classical
  let A : Matrix (Fin d) (Fin d) ℚ := fun i j => x (f (Sum.inr i)) j - x (f (Sum.inl ())) j
  have hspan : Submodule.span ℚ (Set.range A.row) = ⊤ :=
    (Matrix.linearIndependent_rows_of_det_ne_zero hdet).span_eq_top_of_card_eq_finrank' (by simp)
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hi : x (f (Sum.inr i)) - z ∈ Submodule.span ℚ (Set.range (fun a => x a-z)) :=
    Submodule.subset_span (Set.mem_range_self _)
  have hzero : x (f (Sum.inl ())) - z ∈ Submodule.span ℚ (Set.range (fun a => x a-z)) :=
    Submodule.subset_span (Set.mem_range_self _)
  have heq : A.row i = (x (f (Sum.inr i))-z) - (x (f (Sum.inl ()))-z) := by
    funext j
    simp only [A, Matrix.row_apply, Pi.sub_apply]
    ring
  rw [heq]
  exact Submodule.sub_mem _ hi hzero

#print axioms translated_support_spans
end Epoch.Hypercube
