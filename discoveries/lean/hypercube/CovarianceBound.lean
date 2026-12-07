/- Combined finite second-moment bound; cube combinatorics remain to be connected. -/
import CovarianceIdentity
import CovarianceGram
import HadamardBound

namespace Epoch.Hypercube

open scoped BigOperators

theorem covariance_hadamard {α : Type*} [Fintype α] {d : ℕ}
    (w : α → ℝ) (x : α → Fin d → ℝ) (hw : ∀ a, 0 ≤ w a) :
    (centeredCovariance w x).det ≤ ∏ i, centeredCovariance w x i i := by
  classical
  exact psd_determinant_le_diagonal_product _ (covariance_posSemidef w x hw)

theorem normalized_second_moment_bound {α : Type*} [Fintype α] {d : ℕ}
    (w : α → ℝ) (x : α → Fin d → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a = 1) :
    (∑ f : (Unit ⊕ Fin d) → α, (∏ i, w (f i)) *
      (Matrix.det (fun i j => augmentedVector x (f i) j)) ^ 2) ≤
        (Nat.factorial (d + 1) : ℝ) * ∏ i, centeredCovariance w x i i := by
  classical
  rw [finite_augmented_covariance_identity w x hsum]
  simpa only [Fintype.card_fin] using
    mul_le_mul_of_nonneg_left (covariance_hadamard w x hw)
      (show (0 : ℝ) ≤ (Nat.factorial (d + 1) : ℝ) from Nat.cast_nonneg _)

#print axioms covariance_hadamard
#print axioms normalized_second_moment_bound

end Epoch.Hypercube
