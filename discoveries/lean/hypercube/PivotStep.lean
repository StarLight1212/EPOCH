/- Rational finite-constraint pivot step; rank/termination not yet proved. -/
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Epoch.Hypercube

theorem rational_feasible_pivot {α : Type*} [Fintype α]
    (v b : α → ℚ) (hv : ∀ i, 1 ≤ v i)
    (htight : ∀ i, v i = 1 → b i = 0) (hnegative : ∃ i, b i < 0) :
    ∃ δ : ℚ, ∃ k : α, 0 < δ ∧ b k < 0 ∧
      (∀ i, 1 ≤ v i + δ*b i) ∧
      (∀ i, v i = 1 → v i + δ*b i = 1) ∧ v k + δ*b k = 1 := by
  classical
  let s := Finset.univ.filter (fun i => b i < 0)
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := hnegative
    exact ⟨i, by simp [s,hi]⟩
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image s (fun i => (v i-1)/(-b i)) hs
  have hb : b k < 0 := by simpa [s] using hk
  have hvk : 1 < v k := by
    have hn : v k ≠ 1 := by
      intro h
      have hz := htight k h
      rw [hz] at hb
      exact (lt_irrefl 0) hb
    exact lt_of_le_of_ne (hv k) (Ne.symm hn)
  let δ := (v k-1)/(-b k)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hvk) (neg_pos.mpr hb)
  refine ⟨δ,k,hδ,hb,?_,?_,?_⟩
  · intro i
    by_cases hi : b i < 0
    · have hm : δ ≤ (v i-1)/(-b i) := hmin i (by simp [s,hi])
      have hp := (le_div_iff₀ (neg_pos.mpr hi)).mp hm
      nlinarith
    · have hp := mul_nonneg hδ.le (le_of_not_gt hi)
      linarith [hv i]
  · intro i hi
    rw [htight i hi, mul_zero, add_zero, hi]
  · have hm : δ * (-b k) = v k-1 := div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hb))
    nlinarith

#print axioms rational_feasible_pivot
end Epoch.Hypercube
