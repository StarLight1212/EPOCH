/- The d-power binary tangent block used in the Full Perazzo upper bound. -/
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Epoch.Perazzo

open scoped BigOperators

variable {R : Type*} [Field R] [CharZero R]
variable {ι : Type*} [Fintype ι]

def moment (weight node : ι → R) (k : Nat) : R :=
  ∑ i, weight i * node i ^ k

theorem binary_tangent_block (degree : Nat) (positive : 0 < degree)
    (weight node : ι → R)
    (moments : ∀ k ∈ Finset.range (degree + 1),
      moment weight node k = if k = 1 then (degree : R)⁻¹ else 0)
    (W L : R) :
    (∑ i, weight i * (L + node i * W) ^ degree) = W * L ^ (degree - 1) := by
  classical
  simp_rw [add_comm L, add_pow]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have rearrange :
      (∑ x ∈ Finset.range (degree + 1),
        ∑ i, weight i * ((node i * W) ^ x * L ^ (degree - x) * degree.choose x)) =
      ∑ x ∈ Finset.range (degree + 1),
        moment weight node x * W ^ x * L ^ (degree - x) * degree.choose x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [moment]
    calc
      (∑ i, weight i * ((node i * W) ^ x * L ^ (degree - x) * degree.choose x)) =
          ∑ i, (weight i * node i ^ x) *
            (W ^ x * L ^ (degree - x) * degree.choose x) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [mul_pow]
              ring
      _ = (∑ i, weight i * node i ^ x) *
          (W ^ x * L ^ (degree - x) * degree.choose x) := by
            rw [Finset.sum_mul]
      _ = (∑ i, weight i * node i ^ x) * W ^ x *
          L ^ (degree - x) * degree.choose x := by ring
  rw [rearrange]
  calc
    (∑ x ∈ Finset.range (degree + 1),
      moment weight node x * W ^ x * L ^ (degree - x) * degree.choose x) =
        moment weight node 1 * W ^ 1 * L ^ (degree - 1) * degree.choose 1 := by
          apply Finset.sum_eq_single 1
          · intro k hk different
            rw [moments k hk, if_neg different]
            simp
          · intro one_not_mem
            exfalso
            apply one_not_mem
            simp [positive]
    _ = W * L ^ (degree - 1) := by
      rw [moments 1 (by simp [positive])]
      simp [positive]
      have degree_ne : (degree : R) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt positive)
      field_simp [degree_ne]

#print axioms binary_tangent_block

end Epoch.Perazzo
