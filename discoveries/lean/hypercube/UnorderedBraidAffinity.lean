/- The source unordered two-row minor sum is affine on every braid cone. -/
import BraidPairAffinity
import PairNormalization

namespace Epoch.Hypercube

open scoped BigOperators

theorem unorderedPairEnergy_braid_affine {m : ℕ}
    (x y : Fin (m + 1) → ℝ) (sigma : Equiv.Perm (Fin (m + 1)))
    (hmono : ∀ i j, i ≤ j → y (sigma i) ≤ y (sigma j))
    (hm : 0 < m) :
    unorderedPairEnergy x y = ∑ l : Fin m, (m : ℝ)⁻¹ *
      unorderedPairEnergy x (fun j => permutedTwoLevelLayer y sigma l.val j) := by
  have hy := orderedPairEnergy_eq_two_mul_unordered x y
  have hlayer := orderedPairEnergy_braid_affine x y sigma hmono hm
  have heach (l : Fin m) := orderedPairEnergy_eq_two_mul_unordered x
    (fun j => permutedTwoLevelLayer y sigma l.val j)
  have hsum :
      (∑ l : Fin m, (m : ℝ)⁻¹ *
        orderedPairEnergy x (fun j => permutedTwoLevelLayer y sigma l.val j)) =
      2 * (∑ l : Fin m, (m : ℝ)⁻¹ *
        unorderedPairEnergy x (fun j => permutedTwoLevelLayer y sigma l.val j)) := by
    calc
      _ = ∑ l : Fin m, (m : ℝ)⁻¹ *
          (2 * unorderedPairEnergy x
            (fun j => permutedTwoLevelLayer y sigma l.val j)) := by
        apply Finset.sum_congr rfl
        intro l _
        rw [heach l]
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ring
  rw [hy] at hlayer
  rw [hsum] at hlayer
  linarith

#print axioms unorderedPairEnergy_braid_affine

end Epoch.Hypercube
