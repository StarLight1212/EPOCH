/- Hypercube inequality pulled back to arbitrary finite cube-labelled generators. -/
import SourcePushforward

namespace Epoch.Hypercube

open scoped BigOperators

theorem pushforwardWeight_nonnegative {α β : Type*}
    [Fintype α] [DecidableEq β]
    (v : α → β) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (b : β) :
    0 ≤ pushforwardWeight v w b := by
  unfold pushforwardWeight
  apply Finset.sum_nonneg
  intro a _
  by_cases h : v a = b <;> simp [h, hw a]

/-- The complete ordered determinant inequality for any finite multiset of
cube vertices. Repeated vertices are aggregated by `pushforwardWeight`. -/
theorem source_cube_ordered_inequality {α : Type*} [Fintype α]
    {d : ℕ} (hd : 1 ≤ d) (v : α → Cube d) (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) :
    sourceOrderedDetSum v w * (∑ a, w a) ^ (d - 1) ≤
      (Nat.factorial (d + 1) : ℝ) *
        ∏ i, sourceFacetZero v w i * sourceFacetOne v w i := by
  classical
  have h := homogeneous_ordered_cube_bound hd (pushforwardWeight v w)
    (pushforwardWeight_nonnegative v w hw)
  rw [orderedCubeSum_pushforward, sum_pushforwardWeight,
    facetProduct_pushforward] at h
  exact h

#print axioms pushforwardWeight_nonnegative
#print axioms source_cube_ordered_inequality

end Epoch.Hypercube
