/- Ordered versus unordered normalization for the source two-row minor sum. -/
import BraidPairAffinity

namespace Epoch.Hypercube

open scoped BigOperators

def pairTerm {N : ℕ} (x y : Fin N → ℝ) (i j : Fin N) : ℝ :=
  x i * x j * |y i - y j|

def unorderedPairEnergy {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then pairTerm x y i j else 0

theorem pairTerm_swap {N : ℕ} (x y : Fin N → ℝ) (i j : Fin N) :
    pairTerm x y i j = pairTerm x y j i := by
  unfold pairTerm
  rw [abs_sub_comm]
  ring

theorem pairTerm_self {N : ℕ} (x y : Fin N → ℝ) (i : Fin N) :
    pairTerm x y i i = 0 := by
  simp [pairTerm]

theorem pairTerm_triangle_split {N : ℕ}
    (x y : Fin N → ℝ) (i j : Fin N) :
    pairTerm x y i j =
      (if i < j then pairTerm x y i j else 0) +
      (if j < i then pairTerm x y i j else 0) := by
  rcases lt_trichotomy i j with hij | hij | hij
  · have hji : ¬ j < i := not_lt_of_ge (le_of_lt hij)
    simp [hij, hji]
  · subst j
    simp [pairTerm_self]
  · have hij' : ¬ i < j := not_lt_of_ge (le_of_lt hij)
    simp [hij, hij']

theorem lowerPairEnergy_eq_unordered {N : ℕ} (x y : Fin N → ℝ) :
    (∑ i, ∑ j, if j < i then pairTerm x y i j else 0) =
      unorderedPairEnergy x y := by
  unfold unorderedPairEnergy
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j
  · simp [hij, pairTerm_swap]
  · simp [hij]

theorem orderedPairEnergy_eq_two_mul_unordered {N : ℕ}
    (x y : Fin N → ℝ) :
    orderedPairEnergy x y = 2 * unorderedPairEnergy x y := by
  unfold orderedPairEnergy unorderedPairEnergy
  calc
    ∑ i, ∑ j, pairTerm x y i j =
        ∑ i, ∑ j,
          ((if i < j then pairTerm x y i j else 0) +
           (if j < i then pairTerm x y i j else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact pairTerm_triangle_split x y i j
    _ = (∑ i, ∑ j, if i < j then pairTerm x y i j else 0) +
        (∑ i, ∑ j, if j < i then pairTerm x y i j else 0) := by
      simp_rw [Finset.sum_add_distrib]
    _ = (∑ i, ∑ j, if i < j then pairTerm x y i j else 0) +
        (∑ i, ∑ j, if i < j then pairTerm x y i j else 0) := by
      rw [lowerPairEnergy_eq_unordered]
      rfl
    _ = _ := by ring

#print axioms pairTerm_swap
#print axioms pairTerm_triangle_split
#print axioms lowerPairEnergy_eq_unordered
#print axioms orderedPairEnergy_eq_two_mul_unordered

end Epoch.Hypercube
