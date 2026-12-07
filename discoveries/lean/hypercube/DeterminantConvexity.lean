/- Finite convexity of the absolute determinant in one varying row. -/
import BraidPermutation

namespace Epoch.Hypercube

open scoped BigOperators

theorem det_updateRow_finset_linear {n β : Type*} [Fintype n] [DecidableEq n]
    [DecidableEq β] (A : Matrix n n ℝ) (i : n) (s : Finset β)
    (c : β → ℝ) (r : β → n → ℝ) :
    (A.updateRow i (∑ b ∈ s, c b • r b)).det =
      ∑ b ∈ s, c b * (A.updateRow i (r b)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hzero := Matrix.det_updateRow_smul A i (0 : ℝ) (fun _ => 0)
      simpa using hzero
  | @insert b s hb ih =>
      simp only [Finset.sum_insert hb]
      rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, ih]

theorem abs_det_updateRow_finset_le {n β : Type*} [Fintype n] [DecidableEq n]
    [DecidableEq β] (A : Matrix n n ℝ) (i : n) (s : Finset β)
    (c : β → ℝ) (hc : ∀ b ∈ s, 0 ≤ c b) (r : β → n → ℝ) :
    |(A.updateRow i (∑ b ∈ s, c b • r b)).det| ≤
      ∑ b ∈ s, c b * |(A.updateRow i (r b)).det| := by
  rw [det_updateRow_finset_linear]
  calc
    |∑ b ∈ s, c b * (A.updateRow i (r b)).det| ≤
        ∑ b ∈ s, |c b * (A.updateRow i (r b)).det| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b ∈ s, c b * |(A.updateRow i (r b)).det| := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [abs_mul, abs_of_nonneg (hc b hb)]

#print axioms det_updateRow_finset_linear
#print axioms abs_det_updateRow_finset_le

end Epoch.Hypercube
