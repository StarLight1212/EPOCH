/- Hypercube polynomial inequality with explicit normalized determinant coefficients. -/
import SimplexCounting

namespace Epoch.Hypercube
open scoped BigOperators

def affineSampleMatrix {d : ℕ} (f : (Unit ⊕ Fin d) → Cube d) : Matrix (Fin d) (Fin d) ℤ :=
  fun i j => cubeInteger (f (Sum.inr i)) j - cubeInteger (f (Sum.inl ())) j

theorem augmented_det_eq_affine_det {d : ℕ} (f : (Unit ⊕ Fin d) → Cube d) :
    (integerSampleMatrix f).det = (affineSampleMatrix f).det := by
  classical
  have hb : integerSampleMatrix f = Matrix.fromBlocks
      (1 : Matrix Unit Unit ℤ) (fun _ j => cubeInteger (f (Sum.inl ())) j)
      (fun _ _ => 1) (fun i j => cubeInteger (f (Sum.inr i)) j) := by
    ext i j
    cases i <;> cases j <;> simp [integerSampleMatrix, integerAugmented, Matrix.fromBlocks]
  rw [hb, Matrix.det_fromBlocks_one₁₁]
  congr 1
  ext i j
  simp [Matrix.sub_apply, Matrix.mul_apply, affineSampleMatrix]

noncomputable def normalizedSimplexCoefficient {d : ℕ} (S : CubeSimplex d) : ℝ :=
  |((affineSampleMatrix (fun i => (simplexEnumeration S i).val)).det : ℝ)|

noncomputable def simplexPolynomial {d : ℕ} (w : Cube d → ℝ) : ℝ :=
  ∑ S : CubeSimplex d, normalizedSimplexCoefficient S * ∏ v ∈ S.val, w v

theorem simplex_contribution_polynomial_term {d : ℕ} (w : Cube d → ℝ) (S : CubeSimplex d) :
    simplexContribution w S = normalizedSimplexCoefficient S * ∏ v ∈ S.val, w v := by
  classical
  have hp : (∏ i, w (simplexEnumeration S i).val) = ∏ v ∈ S.val, w v := by
    calc
      _ = ∏ v : S.val, w v.val := Fintype.prod_equiv (simplexEnumeration S) _ _ (by intro i; rfl)
      _ = _ := Finset.prod_coe_sort S.val w
  unfold simplexContribution orderedCubeTerm normalizedSimplexCoefficient
  rw [augmented_det_eq_affine_det, hp]
  exact mul_comm _ _

theorem unordered_sum_eq_simplex_polynomial {d : ℕ} (w : Cube d → ℝ) :
    unorderedCubeSum w = simplexPolynomial w := by
  classical
  unfold unorderedCubeSum simplexPolynomial
  apply Finset.sum_congr rfl
  intro S _
  exact simplex_contribution_polynomial_term w S

theorem hypercube_polynomial_inequality {d : ℕ} (hd : 1 ≤ d)
    (w : Cube d → ℝ) (hw : ∀ v, 0 ≤ w v) :
    simplexPolynomial w * (∑ v, w v)^(d-1) ≤
      ∏ i, facetZero w i * facetOne w i := by
  have h := homogeneous_unordered_cube_bound hd w hw
  rw [unordered_sum_eq_simplex_polynomial] at h
  exact h

#print axioms augmented_det_eq_affine_det
#print axioms simplex_contribution_polynomial_term
#print axioms hypercube_polynomial_inequality
end Epoch.Hypercube
