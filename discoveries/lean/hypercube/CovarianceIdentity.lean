/- Full finite covariance moment identity; not the Hypercube inequality. -/
import PermutationMoment
import CovarianceMoment

namespace Epoch.Hypercube

open scoped BigOperators

theorem finite_augmented_covariance_identity
    {α n R : Type*} [Fintype α] [Fintype n] [DecidableEq n] [CommRing R]
    (w : α → R) (x : α → n → R) (hw : ∑ a, w a = 1) :
    (∑ f : (Unit ⊕ n) → α, (∏ i, w (f i)) *
      (Matrix.det (fun i j => augmentedVector x (f i) j)) ^ 2) =
        (Nat.factorial (Fintype.card n + 1) : R) * (centeredCovariance w x).det := by
  classical
  have h := finite_determinant_second_moment (n := Unit ⊕ n) (R := R)
    w (augmentedVector x)
  change _ = (Nat.factorial (Fintype.card (Unit ⊕ n)) : R) *
    (rawMoment w (augmentedVector x)).det at h
  rw [augmented_moment_det_eq_covariance w x hw] at h
  simpa [Fintype.card_sum, Nat.add_comm] using h

#print axioms finite_augmented_covariance_identity

end Epoch.Hypercube
