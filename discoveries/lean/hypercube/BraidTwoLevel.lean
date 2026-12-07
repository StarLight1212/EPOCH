/- Explicit two-level convex decomposition inside a closed braid cone. -/
import BoxToCube

namespace Epoch.Hypercube

open scoped BigOperators

/-- The `l`-th two-level layer used to reconstruct a monotone sequence. -/
def twoLevelLayer (a : ℕ → ℝ) (m l j : ℕ) : ℝ :=
  a 0 + (m : ℝ) * (a (l + 1) - a l) * if l < j then 1 else 0

theorem twoLevelLayer_two_values (a : ℕ → ℝ) (m l j : ℕ) :
    twoLevelLayer a m l j = a 0 ∨
      twoLevelLayer a m l j = a 0 + (m : ℝ) * (a (l + 1) - a l) := by
  by_cases h : l < j <;> simp [twoLevelLayer, h]

theorem twoLevelLayer_monotone (a : ℕ → ℝ) (ha : Monotone a) (m l : ℕ) :
    Monotone (twoLevelLayer a m l) := by
  intro i j hij
  by_cases hi : l < i
  · have hj : l < j := lt_of_lt_of_le hi hij
    simp [twoLevelLayer, hi, hj]
  · by_cases hj : l < j
    · simp [twoLevelLayer, hi, hj]
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (ha (Nat.le_succ l)))
    · simp [twoLevelLayer, hi, hj]

theorem selected_gap_sum (a : ℕ → ℝ) (m j : ℕ) (hj : j ≤ m) :
    ∑ l ∈ Finset.range m,
        ((a (l + 1) - a l) * if l < j then (1 : ℝ) else 0) = a j - a 0 := by
  calc
    _ = ∑ l ∈ (Finset.range m).filter (fun l => l < j),
        (a (l + 1) - a l) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro l hl
          by_cases h : l < j <;> simp [h]
    _ = ∑ l ∈ Finset.range j, (a (l + 1) - a l) := by
          congr 1
          ext l
          simp
          omega
    _ = a j - a 0 := Finset.sum_range_sub a j

/-- A monotone vector of length `m+1` is the equal-weight convex average of
`m` two-level monotone vectors.  This is the explicit generator step used in
the source paper's braid-arrangement reduction. -/
theorem average_twoLevelLayer (a : ℕ → ℝ) (m j : ℕ)
    (hm : 0 < m) (hj : j ≤ m) :
    ∑ l ∈ Finset.range m, (m : ℝ)⁻¹ * twoLevelLayer a m l j = a j := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hgap := selected_gap_sum a m j hj
  rw [← Finset.mul_sum]
  simp_rw [twoLevelLayer, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  rw [hgap]
  field_simp
  ring

#print axioms twoLevelLayer_two_values
#print axioms twoLevelLayer_monotone
#print axioms selected_gap_sum
#print axioms average_twoLevelLayer

end Epoch.Hypercube
