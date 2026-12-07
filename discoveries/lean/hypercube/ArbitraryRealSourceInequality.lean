/- Final finite algebraic wrapper from arbitrary real rows to the Hypercube inequality. -/
import BraidLayerBox
import FiniteRowSorting

namespace Epoch.Hypercube

open scoped BigOperators

def braidDifferenceRow {m d : ℕ}
    (y : Fin d → Fin (m + 1) → ℝ)
    (sigma : Fin d → Equiv.Perm (Fin (m + 1)))
    (g : (Unit ⊕ Fin d) → Fin (m + 1))
    (q : Fin d) (l : Fin m) (k : Fin d) : ℝ :=
  permutedTwoLevelLayer (y q) (sigma q) l.val (g (Sum.inr k)) -
    permutedTwoLevelLayer (y q) (sigma q) l.val (g (Sum.inl ()))

theorem braid_rowMixture_eq_affine_transpose {m d : ℕ} (hm : 0 < m)
    (y : Fin d → Fin (m + 1) → ℝ)
    (sigma : Fin d → Equiv.Perm (Fin (m + 1)))
    (g : (Unit ⊕ Fin d) → Fin (m + 1)) :
    rowMixture (fun _ _ => (m : ℝ)⁻¹) (braidDifferenceRow y sigma g) =
      (realAffineSampleMatrix (fun a q => y q a) g).transpose := by
  ext q k
  unfold rowMixture braidDifferenceRow realAffineSampleMatrix
  calc
    _ = (∑ l : Fin m, (m : ℝ)⁻¹ *
          permutedTwoLevelLayer (y q) (sigma q) l.val (g (Sum.inr k))) -
        (∑ l : Fin m, (m : ℝ)⁻¹ *
          permutedTwoLevelLayer (y q) (sigma q) l.val (g (Sum.inl ()))) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = y q (g (Sum.inr k)) - y q (g (Sum.inl ())) := by
      rw [permuted_average_twoLevelLayer_fin (y q) (sigma q) hm,
        permuted_average_twoLevelLayer_fin (y q) (sigma q) hm]
    _ = _ := rfl

def sourceSampleWeight {m d : ℕ} (w : Fin (m + 1) → ℝ)
    (g : (Unit ⊕ Fin d) → Fin (m + 1)) : ℝ := ∏ i, w (g i)

theorem sourceSampleWeight_nonnegative {m d : ℕ}
    (w : Fin (m + 1) → ℝ) (hw : ∀ a, 0 ≤ w a)
    (g : (Unit ⊕ Fin d) → Fin (m + 1)) :
    0 ≤ sourceSampleWeight w g :=
  Finset.prod_nonneg fun i _ => hw (g i)

theorem braidLayerPoint_function_eq_box {m d : ℕ}
    (y : Fin d → Fin (m + 1) → ℝ)
    (sigma : Fin d → Equiv.Perm (Fin (m + 1)))
    (choice : Fin d → Fin m) :
    (fun a q => braidLayerPoint y sigma choice a q) =
      (fun a q => boxCoordinate (braidLayerLo y sigma)
        (braidLayerHi y sigma choice) (braidLayerVertex sigma choice a) q) := by
  funext a q
  exact braidLayerPoint_eq_boxCoordinate y sigma choice a q

theorem realSourceOrderedDetSum_braid_le {m d : ℕ} (hm : 0 < m)
    (y : Fin d → Fin (m + 1) → ℝ)
    (sigma : Fin d → Equiv.Perm (Fin (m + 1)))
    (w : Fin (m + 1) → ℝ) (hw : ∀ a, 0 ≤ w a) :
    realSourceOrderedDetSum (fun a q => y q a) w ≤
      ∑ choice : Fin d → Fin m, (∏ _q : Fin d, (m : ℝ)⁻¹) *
        realSourceOrderedDetSum (braidLayerPoint y sigma choice) w := by
  classical
  have hc : ∀ (_q : Fin d) (_l : Fin m), 0 ≤ (m : ℝ)⁻¹ := by
    intro q l
    exact inv_nonneg.mpr (Nat.cast_nonneg m)
  have h := weighted_abs_det_sum_rowMixture_le
    (fun g : (Unit ⊕ Fin d) → Fin (m + 1) => sourceSampleWeight w g)
    (sourceSampleWeight_nonnegative w hw)
    (fun _q : Fin d => fun _l : Fin m => (m : ℝ)⁻¹) hc
    (fun g q l k => braidDifferenceRow y sigma g q l k)
  unfold realSourceOrderedDetSum sourceSampleWeight at ⊢ h
  -- Convert every mixed affine matrix and every selected layer matrix back to
  -- the corresponding augmented determinant.
  simpa only [braid_rowMixture_eq_affine_transpose hm y sigma,
    Matrix.det_transpose, real_augmented_det_eq_affine,
    selectedRows, braidDifferenceRow, braidLayerPoint] using h

theorem arbitrary_real_source_ordered_inequality_of_sorted {m d : ℕ}
    (hm : 0 < m) (hd : 1 ≤ d)
    (y : Fin d → Fin (m + 1) → ℝ)
    (sigma : Fin d → Equiv.Perm (Fin (m + 1)))
    (hmono : ∀ q i j, i ≤ j → y q (sigma q i) ≤ y q (sigma q j))
    (w : Fin (m + 1) → ℝ) (hw : ∀ a, 0 ≤ w a) :
    realSourceOrderedDetSum (fun a q => y q a) w *
        (∑ a, w a) ^ (d - 1) ≤
      (Nat.factorial (d + 1) : ℝ) * ∏ q, unorderedPairEnergy w (y q) := by
  classical
  let c : Fin d → Fin m → ℝ := fun _ _ => (m : ℝ)⁻¹
  let layer : (Fin d → Fin m) → Fin (m + 1) → Fin d → ℝ :=
    fun choice => braidLayerPoint y sigma choice
  let Fchoice : (Fin d → Fin m) → ℝ := fun choice =>
    realSourceOrderedDetSum (layer choice) w * (∑ a, w a) ^ (d - 1)
  let G : Fin d → Fin m → ℝ := fun q l =>
    unorderedPairEnergy w (fun a => permutedTwoLevelLayer (y q) (sigma q) l.val a)
  have hc : ∀ q l, 0 ≤ c q l := by
    intro q l
    exact inv_nonneg.mpr (Nat.cast_nonneg m)
  have hT : 0 ≤ (∑ a, w a) ^ (d - 1) :=
    pow_nonneg (Finset.sum_nonneg fun a _ => hw a) _
  have hdet := mul_le_mul_of_nonneg_right
    (realSourceOrderedDetSum_braid_le hm y sigma w hw) hT
  have hconvex :
      realSourceOrderedDetSum (fun a q => y q a) w * (∑ a, w a) ^ (d - 1) ≤
        ∑ choice : Fin d → Fin m, (∏ q, c q (choice q)) * Fchoice choice := by
    dsimp [c, Fchoice, layer]
    rw [Finset.sum_mul]
    simpa [mul_assoc] using hdet
  have hvertex : ∀ choice, Fchoice choice ≤
      (Nat.factorial (d + 1) : ℝ) * ∏ q, G q (choice q) := by
    intro choice
    have hbox := box_source_ordered_inequality hd (braidLayerVertex sigma choice)
      w hw (braidLayerLo y sigma) (braidLayerHi y sigma choice)
    dsimp [Fchoice, layer, G]
    rw [braidLayerPoint_function_eq_box y sigma choice]
    exact hbox
  have hscaledVertex : ∀ choice,
      Fchoice choice / (Nat.factorial (d + 1) : ℝ) ≤ ∏ q, G q (choice q) := by
    intro choice
    have hfac : (0 : ℝ) < Nat.factorial (d + 1) := by positivity
    exact (div_le_iff₀ hfac).mpr (hvertex choice)
  have hmain := finite_multiconvex_product_reduction c G hc
    (realSourceOrderedDetSum (fun a q => y q a) w * (∑ a, w a) ^ (d - 1) /
      (Nat.factorial (d + 1) : ℝ))
    (fun choice => Fchoice choice / (Nat.factorial (d + 1) : ℝ))
    (by
      have hfac : (0 : ℝ) < Nat.factorial (d + 1) := by positivity
      apply (div_le_div_iff_of_pos_right hfac).mpr
      simpa [Finset.sum_div] using hconvex)
    hscaledVertex
  have havg (q : Fin d) : ∑ l, c q l * G q l = unorderedPairEnergy w (y q) := by
    dsimp [c, G]
    exact (unorderedPairEnergy_braid_affine w (y q) (sigma q)
      (hmono q) hm).symm
  simp_rw [havg] at hmain
  have hfac : (0 : ℝ) < Nat.factorial (d + 1) := by positivity
  exact (div_le_iff₀ hfac).mp hmain

theorem arbitrary_real_source_ordered_inequality {m d : ℕ}
    (hm : 0 < m) (hd : 1 ≤ d)
    (y : Fin d → Fin (m + 1) → ℝ)
    (w : Fin (m + 1) → ℝ) (hw : ∀ a, 0 ≤ w a) :
    realSourceOrderedDetSum (fun a q => y q a) w *
        (∑ a, w a) ^ (d - 1) ≤
      (Nat.factorial (d + 1) : ℝ) * ∏ q, unorderedPairEnergy w (y q) := by
  obtain ⟨sigma, hmono⟩ := exists_finite_row_sorting y
  exact arbitrary_real_source_ordered_inequality_of_sorted hm hd y sigma hmono w hw

#print axioms arbitrary_real_source_ordered_inequality
#print axioms braid_rowMixture_eq_affine_transpose
#print axioms braidLayerPoint_function_eq_box
#print axioms realSourceOrderedDetSum_braid_le
#print axioms arbitrary_real_source_ordered_inequality_of_sorted

end Epoch.Hypercube
