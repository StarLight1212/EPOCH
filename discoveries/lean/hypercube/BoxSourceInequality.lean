/- Complete source inequality for arbitrary real two-level box-labelled generators. -/
import RealAffineDeterminant

namespace Epoch.Hypercube

open scoped BigOperators

def realSourceOrderedDetSum {M d : ℕ}
    (point : Fin M → Fin d → ℝ) (w : Fin M → ℝ) : ℝ :=
  ∑ g : (Unit ⊕ Fin d) → Fin M, (∏ i, w (g i)) *
    |Matrix.det (fun i j => augmentedVector point (g i) j)|

theorem realSourceOrderedDetSum_box_scale {M d : ℕ}
    (v : Fin M → Cube d) (w : Fin M → ℝ) (lo hi : Fin d → ℝ) :
    realSourceOrderedDetSum (fun a q => boxCoordinate lo hi (v a) q) w =
      (∏ q, |hi q - lo q|) * sourceOrderedDetSum v w := by
  classical
  unfold realSourceOrderedDetSum sourceOrderedDetSum
  calc
    _ = ∑ g : (Unit ⊕ Fin d) → Fin M, (∏ i, w (g i)) *
        (|((integerSampleMatrix (fun i => v (g i))).det : ℝ)| *
          ∏ q, |hi q - lo q|) := by
      apply Finset.sum_congr rfl
      intro g _
      change (∏ i, w (g i)) *
        |Matrix.det (fun i j => augmentedVector
          (fun z k => boxCoordinate lo hi z k) (v (g i)) j)| = _
      rw [box_augmented_abs_det_scale lo hi (fun i => v (g i))]
      rw [← augmented_det_eq_affine_det]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      ring

theorem cube_orderedPairEnergy {M d : ℕ}
    (v : Fin M → Cube d) (w : Fin M → ℝ) (q : Fin d) :
    orderedPairEnergy w (fun a => cubeReal (v a) q) =
      2 * sourceFacetZero v w q * sourceFacetOne v w q := by
  classical
  have inner (a : Fin M) :
      (∑ b, w a * w b * |cubeReal (v a) q - cubeReal (v b) q|) =
        if v a q then w a * sourceFacetZero v w q
        else w a * sourceFacetOne v w q := by
    by_cases ha : v a q
    · simp only [ha, if_true]
      unfold sourceFacetZero
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : v b q <;> simp [cubeReal, ha, hb]
    · simp only [ha, if_false]
      unfold sourceFacetOne
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : v b q <;> simp [cubeReal, ha, hb]
  unfold orderedPairEnergy
  simp_rw [inner]
  calc
    _ = ∑ a,
        ((if v a q then w a else 0) * sourceFacetZero v w q +
         (if v a q then 0 else w a) * sourceFacetOne v w q) := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : v a q <;> simp [ha]
    _ = sourceFacetOne v w q * sourceFacetZero v w q +
        sourceFacetZero v w q * sourceFacetOne v w q := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      rfl
    _ = _ := by ring

theorem cube_unorderedPairEnergy {M d : ℕ}
    (v : Fin M → Cube d) (w : Fin M → ℝ) (q : Fin d) :
    unorderedPairEnergy w (fun a => cubeReal (v a) q) =
      sourceFacetZero v w q * sourceFacetOne v w q := by
  have hnorm := orderedPairEnergy_eq_two_mul_unordered w
    (fun a => cubeReal (v a) q)
  rw [cube_orderedPairEnergy] at hnorm
  linarith

theorem abs_boxCoordinate_sub {d : ℕ} (lo hi : Fin d → ℝ)
    (u z : Cube d) (q : Fin d) :
    |boxCoordinate lo hi u q - boxCoordinate lo hi z q| =
      |hi q - lo q| * |cubeReal u q - cubeReal z q| := by
  cases hu : u q <;> cases hz : z q <;>
    simp [boxCoordinate, cubeReal, hu, hz, abs_sub_comm]

theorem unorderedPairEnergy_box_scale {M d : ℕ}
    (v : Fin M → Cube d) (w : Fin M → ℝ)
    (lo hi : Fin d → ℝ) (q : Fin d) :
    unorderedPairEnergy w (fun a => boxCoordinate lo hi (v a) q) =
      |hi q - lo q| *
        (sourceFacetZero v w q * sourceFacetOne v w q) := by
  unfold unorderedPairEnergy pairTerm
  calc
    _ = |hi q - lo q| *
        (∑ i, ∑ j, if i < j then
          w i * w j * |cubeReal (v i) q - cubeReal (v j) q| else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i < j
      · simp only [hij, if_true]
        rw [abs_boxCoordinate_sub]
        ring
      · simp [hij]
    _ = _ := by
      congr 1
      exact cube_unorderedPairEnergy v w q

theorem box_pair_product_scale {M d : ℕ}
    (v : Fin M → Cube d) (w : Fin M → ℝ) (lo hi : Fin d → ℝ) :
    (∏ q, unorderedPairEnergy w (fun a => boxCoordinate lo hi (v a) q)) =
      (∏ q, |hi q - lo q|) *
        ∏ q, sourceFacetZero v w q * sourceFacetOne v w q := by
  simp_rw [unorderedPairEnergy_box_scale]
  rw [Finset.prod_mul_distrib]

theorem box_source_ordered_inequality {M d : ℕ} (hd : 1 ≤ d)
    (v : Fin M → Cube d) (w : Fin M → ℝ) (hw : ∀ a, 0 ≤ w a)
    (lo hi : Fin d → ℝ) :
    realSourceOrderedDetSum (fun a q => boxCoordinate lo hi (v a) q) w *
        (∑ a, w a) ^ (d - 1) ≤
      (Nat.factorial (d + 1) : ℝ) *
        ∏ q, unorderedPairEnergy w (fun a => boxCoordinate lo hi (v a) q) := by
  have hcube := source_cube_ordered_inequality hd v w hw
  have hscale : 0 ≤ ∏ q, |hi q - lo q| := Finset.prod_nonneg fun _ _ => abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hcube hscale
  rw [realSourceOrderedDetSum_box_scale, box_pair_product_scale]
  nlinarith

#print axioms realSourceOrderedDetSum_box_scale
#print axioms cube_orderedPairEnergy
#print axioms cube_unorderedPairEnergy
#print axioms unorderedPairEnergy_box_scale
#print axioms box_pair_product_scale
#print axioms box_source_ordered_inequality

end Epoch.Hypercube
