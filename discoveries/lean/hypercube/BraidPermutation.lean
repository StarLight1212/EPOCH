/- Transport the explicit two-level decomposition to every braid cone. -/
import BraidTwoLevel

namespace Epoch.Hypercube

open scoped BigOperators

/-- Extend a finite vector, read in the order `sigma`, constantly after its
last coordinate. -/
def braidSequence {m : ℕ} (y : Fin (m + 1) → ℝ)
    (sigma : Equiv.Perm (Fin (m + 1))) (k : ℕ) : ℝ :=
  y (sigma ⟨min k m, Nat.lt_succ_iff.mpr (min_le_right k m)⟩)

theorem braidSequence_at {m : ℕ} (y : Fin (m + 1) → ℝ)
    (sigma : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1)) :
    braidSequence y sigma j.val = y (sigma j) := by
  simp [braidSequence, Nat.min_eq_left (Nat.le_of_lt_succ j.isLt)]

theorem braidSequence_monotone {m : ℕ} (y : Fin (m + 1) → ℝ)
    (sigma : Equiv.Perm (Fin (m + 1)))
    (hmono : ∀ i j, i ≤ j → y (sigma i) ≤ y (sigma j)) :
    Monotone (braidSequence y sigma) := by
  intro i j hij
  apply hmono
  exact Fin.mk_le_mk.mpr (min_le_min_right m hij)

def permutedTwoLevelLayer {m : ℕ} (y : Fin (m + 1) → ℝ)
    (sigma : Equiv.Perm (Fin (m + 1))) (l : ℕ) (j : Fin (m + 1)) : ℝ :=
  twoLevelLayer (braidSequence y sigma) m l (sigma.symm j).val

theorem permutedTwoLevelLayer_two_values {m : ℕ} (y : Fin (m + 1) → ℝ)
    (sigma : Equiv.Perm (Fin (m + 1))) (l : ℕ) (j : Fin (m + 1)) :
    permutedTwoLevelLayer y sigma l j = braidSequence y sigma 0 ∨
      permutedTwoLevelLayer y sigma l j = braidSequence y sigma 0 +
        (m : ℝ) * (braidSequence y sigma (l + 1) - braidSequence y sigma l) := by
  exact twoLevelLayer_two_values (braidSequence y sigma) m l (sigma.symm j).val

theorem permutedTwoLevelLayer_in_braid {m : ℕ} (y : Fin (m + 1) → ℝ)
    (sigma : Equiv.Perm (Fin (m + 1)))
    (hmono : ∀ i j, i ≤ j → y (sigma i) ≤ y (sigma j)) (l : ℕ) :
    ∀ i j, i ≤ j →
      permutedTwoLevelLayer y sigma l (sigma i) ≤
        permutedTwoLevelLayer y sigma l (sigma j) := by
  intro i j hij
  have hlayer := twoLevelLayer_monotone (braidSequence y sigma)
    (braidSequence_monotone y sigma hmono) m l hij
  simpa [permutedTwoLevelLayer] using hlayer

/-- Every vector in an arbitrary closed braid cone is reconstructed as the
equal-weight convex average of two-level vectors in that same cone. -/
theorem permuted_average_twoLevelLayer {m : ℕ} (y : Fin (m + 1) → ℝ)
    (sigma : Equiv.Perm (Fin (m + 1))) (hm : 0 < m) (j : Fin (m + 1)) :
    ∑ l ∈ Finset.range m, (m : ℝ)⁻¹ * permutedTwoLevelLayer y sigma l j = y j := by
  have hj : (sigma.symm j).val ≤ m := Nat.le_of_lt_succ (sigma.symm j).isLt
  simp only [permutedTwoLevelLayer]
  rw [average_twoLevelLayer (braidSequence y sigma) m (sigma.symm j).val hm hj]
  simpa using braidSequence_at y sigma (sigma.symm j)

#print axioms braidSequence_at
#print axioms braidSequence_monotone
#print axioms permutedTwoLevelLayer_two_values
#print axioms permutedTwoLevelLayer_in_braid
#print axioms permuted_average_twoLevelLayer

end Epoch.Hypercube
