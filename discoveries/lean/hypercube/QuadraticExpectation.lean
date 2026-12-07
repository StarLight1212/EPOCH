/- An affine quadratic expectation depends only on moments through degree two. -/
import CubeMoments
import Mathlib.Tactic.Ring

namespace Epoch.Hypercube
open scoped BigOperators

def affineValue {d : ℕ} (b : ℝ) (c : Fin d → ℝ) (v : Cube d) : ℝ :=
  b + ∑ i, c i * cubeReal v i

def affineQuadratic {d : ℕ} (b : ℝ) (c : Fin d → ℝ) (v : Cube d) : ℝ :=
  affineValue b c v * (affineValue b c v - 1)

theorem affine_quadratic_expand {d : ℕ} (b : ℝ) (c : Fin d → ℝ) (v : Cube d) :
    affineQuadratic b c v = b*(b-1) + (2*b-1) * (∑ i, c i * cubeReal v i) +
      ∑ i, ∑ j, (c i*c j) * (cubeReal v i * cubeReal v j) := by
  unfold affineQuadratic affineValue
  calc
    _ = b*(b-1) + (2*b-1) * (∑ i, c i * cubeReal v i) +
        (∑ i, c i * cubeReal v i) * (∑ j, c j * cubeReal v j) := by ring
    _ = _ := by
      rw [Fintype.sum_mul_sum]
      apply congrArg (fun x => b*(b-1) + (2*b-1) * (∑ i, c i * cubeReal v i) + x)
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem affine_quadratic_expectation_formula {d : ℕ}
    (w : Cube d → ℝ) (b : ℝ) (c : Fin d → ℝ) :
    (∑ v, w v * affineQuadratic b c v) =
      b*(b-1) * (∑ v, w v) +
      (2*b-1) * (∑ i, c i * (∑ v, w v * cubeReal v i)) +
      ∑ i, ∑ j, (c i*c j) *
        (∑ v, w v * cubeReal v i * cubeReal v j) := by
  have hconst : (∑ v, w v * (b*(b-1))) = b*(b-1)*(∑ v, w v) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hlinear : (∑ v, w v * ((2*b-1)*(∑ i, c i*cubeReal v i))) =
      (2*b-1)*(∑ i, c i*(∑ v, w v*cubeReal v i)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hquadratic :
      (∑ v, w v * (∑ i, ∑ j, (c i*c j)*(cubeReal v i*cubeReal v j))) =
        ∑ i, ∑ j, (c i*c j)*(∑ v, w v*cubeReal v i*cubeReal v j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro v _
    ring
  simp_rw [affine_quadratic_expand, mul_add, Finset.sum_add_distrib]
  rw [hconst,hlinear,hquadratic]

theorem affine_quadratic_expectation_eq_of_moments {d : ℕ}
    (p q : Cube d → ℝ) (b : ℝ) (c : Fin d → ℝ)
    (htotal : (∑ v, p v) = ∑ v, q v)
    (hfirst : ∀ i, (∑ v, p v * cubeReal v i) = ∑ v, q v * cubeReal v i)
    (hsecond : ∀ i j, (∑ v, p v * cubeReal v i * cubeReal v j) =
      ∑ v, q v * cubeReal v i * cubeReal v j) :
    (∑ v, p v * affineQuadratic b c v) = ∑ v, q v * affineQuadratic b c v := by
  rw [affine_quadratic_expectation_formula, affine_quadratic_expectation_formula, htotal]
  simp_rw [hfirst,hsecond]

#print axioms affine_quadratic_expectation_formula
#print axioms affine_quadratic_expectation_eq_of_moments
end Epoch.Hypercube
