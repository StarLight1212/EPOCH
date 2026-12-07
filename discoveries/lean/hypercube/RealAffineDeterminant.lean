/- Real augmented determinant and box scaling for source maximal minors. -/
import SourceCubeInequality

namespace Epoch.Hypercube

def realAffineSampleMatrix {α : Type*} {d : ℕ}
    (x : α → Fin d → ℝ) (f : (Unit ⊕ Fin d) → α) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => x (f (Sum.inr i)) j - x (f (Sum.inl ())) j

theorem real_augmented_det_eq_affine {α : Type*} {d : ℕ}
    (x : α → Fin d → ℝ) (f : (Unit ⊕ Fin d) → α) :
    Matrix.det (fun i j => augmentedVector x (f i) j) =
      (realAffineSampleMatrix x f).det := by
  classical
  have hb : (fun i j => augmentedVector x (f i) j) = Matrix.fromBlocks
      (1 : Matrix Unit Unit ℝ) (fun _ j => x (f (Sum.inl ())) j)
      (fun _ _ => 1) (fun i j => x (f (Sum.inr i)) j) := by
    ext i j
    cases i <;> cases j <;> simp [augmentedVector, Matrix.fromBlocks]
  rw [hb, Matrix.det_fromBlocks_one₁₁]
  congr 1
  ext i j
  simp [Matrix.sub_apply, Matrix.mul_apply, realAffineSampleMatrix]

theorem box_augmented_abs_det_scale {d : ℕ} (lo hi : Fin d → ℝ)
    (f : (Unit ⊕ Fin d) → Cube d) :
    |Matrix.det (fun i j =>
        augmentedVector (fun v k => boxCoordinate lo hi v k) (f i) j)| =
      |((affineSampleMatrix f).det : ℝ)| * ∏ i, |hi i - lo i| := by
  rw [real_augmented_det_eq_affine]
  change |(boxAffineSampleMatrix lo hi f).det| = _
  exact abs_box_affine_det_scale lo hi f

#print axioms real_augmented_det_eq_affine
#print axioms box_augmented_abs_det_scale

end Epoch.Hypercube
