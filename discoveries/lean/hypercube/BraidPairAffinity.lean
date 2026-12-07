/- Source-shaped pair-difference energy is affine on every braid cone. -/
import AbsoluteDifferenceAffinity

namespace Epoch.Hypercube

open scoped BigOperators

def orderedPairEnergy {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * x j * |y i - y j|

theorem permuted_average_twoLevelLayer_fin {m : ℕ}
    (y : Fin (m + 1) → ℝ) (sigma : Equiv.Perm (Fin (m + 1)))
    (hm : 0 < m) (j : Fin (m + 1)) :
    ∑ l : Fin m, (m : ℝ)⁻¹ * permutedTwoLevelLayer y sigma l.val j = y j := by
  simpa only [Finset.sum_range] using permuted_average_twoLevelLayer y sigma hm j

theorem abs_sub_permuted_layers {m : ℕ}
    (y : Fin (m + 1) → ℝ) (sigma : Equiv.Perm (Fin (m + 1)))
    (hmono : ∀ i j, i ≤ j → y (sigma i) ≤ y (sigma j))
    (hm : 0 < m) (i j : Fin (m + 1)) :
    |y i - y j| = ∑ l : Fin m, (m : ℝ)⁻¹ *
      |permutedTwoLevelLayer y sigma l.val i -
        permutedTwoLevelLayer y sigma l.val j| := by
  have hc : ∀ _l : Fin m, 0 ≤ (m : ℝ)⁻¹ := by
    intro l
    exact inv_nonneg.mpr (Nat.cast_nonneg m)
  by_cases hij : sigma.symm i ≤ sigma.symm j
  · apply abs_sub_finite_affine
      (fun _l : Fin m => (m : ℝ)⁻¹)
      (fun l => permutedTwoLevelLayer y sigma l.val i)
      (fun l => permutedTwoLevelLayer y sigma l.val j) hc
    · intro l
      have h := permutedTwoLevelLayer_in_braid y sigma hmono l.val
        (sigma.symm i) (sigma.symm j) hij
      simpa using h
    · exact (permuted_average_twoLevelLayer_fin y sigma hm i).symm
    · exact (permuted_average_twoLevelLayer_fin y sigma hm j).symm
  · have hji : sigma.symm j ≤ sigma.symm i := le_of_not_ge hij
    have h := abs_sub_finite_affine
      (fun _l : Fin m => (m : ℝ)⁻¹)
      (fun l => permutedTwoLevelLayer y sigma l.val j)
      (fun l => permutedTwoLevelLayer y sigma l.val i) hc
      (fun l => by
        have h' := permutedTwoLevelLayer_in_braid y sigma hmono l.val
          (sigma.symm j) (sigma.symm i) hji
        simpa using h')
      (y j) (y i)
      (permuted_average_twoLevelLayer_fin y sigma hm j).symm
      (permuted_average_twoLevelLayer_fin y sigma hm i).symm
    simpa [abs_sub_comm] using h

theorem orderedPairEnergy_braid_affine {m : ℕ}
    (x y : Fin (m + 1) → ℝ) (sigma : Equiv.Perm (Fin (m + 1)))
    (hmono : ∀ i j, i ≤ j → y (sigma i) ≤ y (sigma j))
    (hm : 0 < m) :
    orderedPairEnergy x y = ∑ l : Fin m, (m : ℝ)⁻¹ *
      orderedPairEnergy x (fun j => permutedTwoLevelLayer y sigma l.val j) := by
  unfold orderedPairEnergy
  calc
    _ = ∑ i, ∑ j, ∑ l : Fin m, (m : ℝ)⁻¹ *
        (x i * x j * |permutedTwoLevelLayer y sigma l.val i -
          permutedTwoLevelLayer y sigma l.val j|) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_sub_permuted_layers y sigma hmono hm i j, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = ∑ i, ∑ l : Fin m, ∑ j, (m : ℝ)⁻¹ *
        (x i * x j * |permutedTwoLevelLayer y sigma l.val i -
          permutedTwoLevelLayer y sigma l.val j|) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ l : Fin m, ∑ i, ∑ j, (m : ℝ)⁻¹ *
        (x i * x j * |permutedTwoLevelLayer y sigma l.val i -
          permutedTwoLevelLayer y sigma l.val j|) := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]

#print axioms permuted_average_twoLevelLayer_fin
#print axioms abs_sub_permuted_layers
#print axioms orderedPairEnergy_braid_affine

end Epoch.Hypercube
