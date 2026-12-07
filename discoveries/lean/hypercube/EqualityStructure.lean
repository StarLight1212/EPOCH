/- Necessary covariance/moment structure; not the full support/facet classification. -/
import EqualityChain
import HadamardEquality

namespace Epoch.Hypercube
open scoped BigOperators

theorem equality_covariance_diagonal {d : ℕ} (p : Cube d → ℝ)
    (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v, p v = 1)
    (heq : simplexPolynomial p = facetProduct p)
    (hfacets : ∀ i, 0 < facetZero p i ∧ 0 < facetOne p i) :
    ∀ i j, i ≠ j → centeredCovariance p cubeReal i j = 0 := by
  classical
  apply psd_hadamard_equality_diagonal _ (covariance_posSemidef p cubeReal hp)
  · intro i
    rw [cube_variance p hsum]
    exact mul_pos (hfacets i).1 (hfacets i).2
  · exact (cube_equality_chain p hp hsum heq).2

theorem equality_cross_moments_factorize {d : ℕ} (p : Cube d → ℝ)
    (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v, p v = 1)
    (heq : simplexPolynomial p = facetProduct p)
    (hfacets : ∀ i, 0 < facetZero p i ∧ 0 < facetOne p i)
    (i j : Fin d) (hij : i ≠ j) :
    rawMoment p cubeReal i j = weightedMean p cubeReal i * weightedMean p cubeReal j := by
  have h := centered_covariance_entry p cubeReal hsum i j
  rw [equality_covariance_diagonal p hp hsum heq hfacets i j hij] at h
  exact sub_eq_zero.mp h.symm

#print axioms equality_covariance_diagonal
#print axioms equality_cross_moments_factorize
end Epoch.Hypercube
