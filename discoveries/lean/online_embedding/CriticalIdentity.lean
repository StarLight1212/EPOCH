/- Exact critical-point identity for the alternating online-embedding constant. -/
import Mathlib.Data.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Epoch.OnlineEmbedding

noncomputable def variationalObjective (u : ℝ) : ℝ :=
  (1 + 2 * u) * Real.cosh u / (8 * Real.sinh u)

theorem critical_equation_rewrite (u : ℝ)
    (critical : Real.sinh (2 * u) - 2 * u = 1) :
    1 + 2 * u = 2 * Real.sinh u * Real.cosh u := by
  rw [Real.sinh_two_mul] at critical
  linarith

theorem critical_value_identity (u : ℝ)
    (sinh_nonzero : Real.sinh u ≠ 0)
    (critical : Real.sinh (2 * u) - 2 * u = 1) :
    variationalObjective u = Real.cosh u ^ 2 / 4 := by
  rw [variationalObjective, critical_equation_rewrite u critical]
  field_simp [sinh_nonzero]
  ring

theorem log_coefficient_identity (u : ℝ) :
    (Real.sinh u ^ 2 / 6) / Real.cosh u =
      Real.sinh u ^ 2 / (6 * Real.cosh u) := by
  ring

#print axioms critical_equation_rewrite
#print axioms critical_value_identity
#print axioms log_coefficient_identity

end Epoch.OnlineEmbedding
