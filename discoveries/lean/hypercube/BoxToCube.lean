/- The source paper's box-to-cube determinant scaling, in arbitrary dimension. -/
import HypercubeInequality

namespace Epoch.Hypercube

open scoped BigOperators

def boxCoordinate {d : ℕ} (lo hi : Fin d → ℝ) (v : Cube d) (i : Fin d) : ℝ :=
  lo i + cubeReal v i * (hi i - lo i)

def boxAffineSampleMatrix {d : ℕ} (lo hi : Fin d → ℝ)
    (f : (Unit ⊕ Fin d) → Cube d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => boxCoordinate lo hi (f (Sum.inr i)) j -
    boxCoordinate lo hi (f (Sum.inl ())) j

theorem box_affine_sample_matrix_eq {d : ℕ} (lo hi : Fin d → ℝ)
    (f : (Unit ⊕ Fin d) → Cube d) :
    boxAffineSampleMatrix lo hi f =
      (affineSampleMatrix f).map (Int.castRingHom ℝ) *
        Matrix.diagonal (fun i => hi i - lo i) := by
  classical
  ext i j
  simp [boxAffineSampleMatrix, boxCoordinate, Matrix.mul_apply,
    Matrix.diagonal_apply, affineSampleMatrix, cubeReal, cubeInteger]
  cases h₁ : f (Sum.inr i) j <;> cases h₀ : f (Sum.inl ()) j <;>
    simp [h₁, h₀]

theorem box_affine_det_scale {d : ℕ} (lo hi : Fin d → ℝ)
    (f : (Unit ⊕ Fin d) → Cube d) :
    (boxAffineSampleMatrix lo hi f).det =
      ((affineSampleMatrix f).det : ℝ) * ∏ i, (hi i - lo i) := by
  classical
  rw [box_affine_sample_matrix_eq, Matrix.det_mul, Matrix.det_diagonal]
  have hcast : ((affineSampleMatrix f).det : ℝ) =
      ((affineSampleMatrix f).map (Int.castRingHom ℝ)).det := by
    change (Int.castRingHom ℝ) ((affineSampleMatrix f).det) = _
    rw [RingHom.map_det]
    congr 1
  rw [hcast]

theorem abs_box_affine_det_scale {d : ℕ} (lo hi : Fin d → ℝ)
    (f : (Unit ⊕ Fin d) → Cube d) :
    |(boxAffineSampleMatrix lo hi f).det| =
      |((affineSampleMatrix f).det : ℝ)| * ∏ i, |hi i - lo i| := by
  rw [box_affine_det_scale, abs_mul, Finset.abs_prod]

#print axioms box_affine_sample_matrix_eq
#print axioms box_affine_det_scale
#print axioms abs_box_affine_det_scale

end Epoch.Hypercube
