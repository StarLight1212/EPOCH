/- Sorting witness for arbitrary finite real rows, including repeated values. -/
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Real.Basic

namespace Epoch.Hypercube

theorem exists_finite_row_sorting {m d : ℕ}
    (y : Fin d → Fin (m + 1) → ℝ) :
    ∃ sigma : Fin d → Equiv.Perm (Fin (m + 1)),
      ∀ q i j, i ≤ j → y q (sigma q i) ≤ y q (sigma q j) := by
  classical
  refine ⟨fun q => Tuple.sort (y q), ?_⟩
  intro q i j hij
  exact Tuple.monotone_sort (y q) hij

#print axioms exists_finite_row_sorting

end Epoch.Hypercube
