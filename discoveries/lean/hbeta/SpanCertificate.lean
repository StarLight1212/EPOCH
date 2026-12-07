/- Generic exact span-dimension certificate used by the H-beta radial layer. -/
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace Epoch.HBeta

open Fintype Set Submodule
open scoped BigOperators

variable {K V I J : Type*}
variable [Field K] [AddCommGroup V] [Module K V]
variable [Fintype I] [Fintype J] [DecidableEq J]

/-- Coordinate functionals evaluating as the identity matrix certify linear independence. -/
theorem linearIndependent_of_left_inverse
    (b : J → V) (ell : J → V →ₗ[K] K)
    (hleft : ∀ j k, ell j (b k) = if j = k then 1 else 0) :
    LinearIndependent K b := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have mapped := congrArg (ell j) hg
  simpa [map_sum, hleft] using mapped

/-- Explicit coordinates and inclusion witnesses certify equality of the generated spans. -/
theorem span_eq_of_coordinates
    (c : I → V) (b : J → V) (coeff : I → J → K) (pivot : J → I)
    (hcoord : ∀ i, c i = ∑ j, coeff i j • b j)
    (hpivot : ∀ j, b j = c (pivot j)) :
    span K (range c) = span K (range b) := by
  apply span_eq_span
  · rintro _ ⟨i, rfl⟩
    rw [hcoord i]
    exact sum_mem fun j _ => smul_mem _ _ (subset_span (mem_range_self j))
  · rintro _ ⟨j, rfl⟩
    rw [hpivot j]
    exact subset_span (mem_range_self (pivot j))

/-- A left-inverse plus spanning-coordinate certificate fixes the exact span dimension. -/
theorem finrank_span_eq_card_of_certificate
    (c : I → V) (b : J → V) (ell : J → V →ₗ[K] K)
    (coeff : I → J → K) (pivot : J → I)
    (hleft : ∀ j k, ell j (b k) = if j = k then 1 else 0)
    (hcoord : ∀ i, c i = ∑ j, coeff i j • b j)
    (hpivot : ∀ j, b j = c (pivot j)) :
    Module.finrank K (span K (range c)) = Fintype.card J := by
  rw [span_eq_of_coordinates c b coeff pivot hcoord hpivot]
  exact finrank_span_eq_card (linearIndependent_of_left_inverse b ell hleft)

#print axioms linearIndependent_of_left_inverse
#print axioms span_eq_of_coordinates
#print axioms finrank_span_eq_card_of_certificate

end Epoch.HBeta
