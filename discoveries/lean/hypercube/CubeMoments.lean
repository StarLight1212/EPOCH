/- Cube-specific finite moment bound. Unordered counting and homogeneity remain. -/
import MomentComparison
import CovarianceBound
import Mathlib.Tactic.Linarith

namespace Epoch.Hypercube

open scoped BigOperators

abbrev Cube (d : ℕ) := Fin d → Bool

def cubeReal {d : ℕ} (v : Cube d) (i : Fin d) : ℝ := if v i then 1 else 0
def cubeInteger {d : ℕ} (v : Cube d) (i : Fin d) : ℤ := if v i then 1 else 0

def facetZero {d : ℕ} (p : Cube d → ℝ) (i : Fin d) : ℝ :=
  ∑ v, if v i then 0 else p v
def facetOne {d : ℕ} (p : Cube d → ℝ) (i : Fin d) : ℝ :=
  ∑ v, if v i then p v else 0

theorem facet_mass_sum {d : ℕ} (p : Cube d → ℝ) (i : Fin d) :
    facetZero p i + facetOne p i = ∑ v, p v := by
  classical
  unfold facetZero facetOne
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  cases h : v i <;> simp [h]

theorem cube_mean {d : ℕ} (p : Cube d → ℝ) (i : Fin d) :
    weightedMean p cubeReal i = facetOne p i := by
  simp [weightedMean, cubeReal, facetOne, mul_ite]

theorem cube_variance {d : ℕ} (p : Cube d → ℝ)
    (hsum : ∑ v, p v = 1) (i : Fin d) :
    centeredCovariance p cubeReal i i = facetZero p i * facetOne p i := by
  classical
  have hm : rawMoment p cubeReal i i = weightedMean p cubeReal i := by
    unfold rawMoment weightedMean
    apply Finset.sum_congr rfl
    intro v _
    cases h : v i <;> simp [cubeReal, h]
  rw [centered_covariance_entry p cubeReal hsum, hm, cube_mean]
  have h := facet_mass_sum p i
  rw [hsum] at h
  have hz : facetZero p i = 1 - facetOne p i := by linarith
  rw [hz]
  ring

def integerAugmented {d : ℕ} (v : Cube d) : Unit ⊕ Fin d → ℤ :=
  Sum.elim (fun _ => 1) (cubeInteger v)

def integerSampleMatrix {d : ℕ} (f : (Unit ⊕ Fin d) → Cube d) :
    Matrix (Unit ⊕ Fin d) (Unit ⊕ Fin d) ℤ := fun i j => integerAugmented (f i) j

theorem cast_cube_determinant {d : ℕ} (f : (Unit ⊕ Fin d) → Cube d) :
    ((integerSampleMatrix f).det : ℝ) =
      Matrix.det (fun i j => augmentedVector cubeReal (f i) j) := by
  classical
  change (Int.castRingHom ℝ) ((integerSampleMatrix f).det) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change ((integerAugmented (f i) j : ℤ) : ℝ) = augmentedVector cubeReal (f i) j
  cases j <;> simp [integerAugmented, augmentedVector, cubeInteger, cubeReal]

theorem normalized_ordered_cube_bound {d : ℕ} (p : Cube d → ℝ)
    (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v, p v = 1) :
    (∑ f : (Unit ⊕ Fin d) → Cube d, (∏ i, p (f i)) *
      |((integerSampleMatrix f).det : ℝ)|) ≤
        (Nat.factorial (d + 1) : ℝ) * ∏ i, facetZero p i * facetOne p i := by
  classical
  calc
    _ ≤ ∑ f : (Unit ⊕ Fin d) → Cube d, (∏ i, p (f i)) *
        ((integerSampleMatrix f).det : ℝ) ^ 2 := by
      apply weighted_integer_comparison
      intro f _
      exact Finset.prod_nonneg (fun i _ => hp (f i))
    _ = ∑ f : (Unit ⊕ Fin d) → Cube d, (∏ i, p (f i)) *
        (Matrix.det (fun i j => augmentedVector cubeReal (f i) j)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro f _
      rw [cast_cube_determinant]
    _ ≤ (Nat.factorial (d + 1) : ℝ) * ∏ i, centeredCovariance p cubeReal i i :=
      normalized_second_moment_bound p cubeReal hp hsum
    _ = _ := by
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      exact cube_variance p hsum i

#print axioms cube_variance
#print axioms cast_cube_determinant
#print axioms normalized_ordered_cube_bound

end Epoch.Hypercube
