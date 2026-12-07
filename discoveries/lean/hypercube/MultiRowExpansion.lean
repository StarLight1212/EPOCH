/- Exact expansion of a determinant whose rows are finite linear mixtures. -/
import MinorSumConvexity

namespace Epoch.Hypercube

open scoped BigOperators

def rowMixture {n β : Type*} [Fintype β]
    (c : n → β → ℝ) (r : n → β → n → ℝ) : Matrix n n ℝ :=
  fun i j => ∑ b, c i b * r i b j

def selectedRows {n β : Type*} (r : n → β → n → ℝ)
    (choice : n → β) : Matrix n n ℝ :=
  fun i j => r i (choice i) j

theorem det_rowMixture_expansion {n β : Type*}
    [Fintype n] [DecidableEq n] [Fintype β]
    (c : n → β → ℝ) (r : n → β → n → ℝ) :
    (rowMixture c r).det =
      ∑ choice : n → β, (∏ i, c i (choice i)) * (selectedRows r choice).det := by
  rw [← Matrix.det_transpose (rowMixture c r)]
  have hselected (choice : n → β) :
      (selectedRows r choice).det = (selectedRows r choice).transpose.det := by
    rw [Matrix.det_transpose]
  simp_rw [hselected]
  simp only [Matrix.det_apply', Matrix.transpose_apply, rowMixture]
  simp_rw [Fintype.prod_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro choice _
  apply Finset.sum_congr rfl
  intro sigma _
  rw [Finset.prod_mul_distrib]
  simp [selectedRows]
  ring

theorem abs_det_rowMixture_le {n β : Type*}
    [Fintype n] [DecidableEq n] [Fintype β]
    (c : n → β → ℝ) (hc : ∀ i b, 0 ≤ c i b)
    (r : n → β → n → ℝ) :
    |(rowMixture c r).det| ≤
      ∑ choice : n → β, (∏ i, c i (choice i)) * |(selectedRows r choice).det| := by
  rw [det_rowMixture_expansion]
  calc
    |∑ choice : n → β, (∏ i, c i (choice i)) * (selectedRows r choice).det| ≤
        ∑ choice : n → β,
          |(∏ i, c i (choice i)) * (selectedRows r choice).det| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ choice : n → β,
        (∏ i, c i (choice i)) * |(selectedRows r choice).det| := by
      apply Finset.sum_congr rfl
      intro choice _
      rw [abs_mul, abs_of_nonneg]
      exact Finset.prod_nonneg (fun i _ => hc i (choice i))

#print axioms det_rowMixture_expansion
#print axioms abs_det_rowMixture_le

end Epoch.Hypercube
