/- Equality extraction from the actual normalized cube polynomial hypothesis. -/
import HypercubeInequality
import IntegerEquality

namespace Epoch.Hypercube
open scoped BigOperators

def orderedCubeSquareSum {d : ℕ} (p : Cube d → ℝ) : ℝ :=
  ∑ f : (Unit ⊕ Fin d) → Cube d, (∏ i, p (f i)) * ((integerSampleMatrix f).det : ℝ)^2

theorem cube_absolute_le_square {d : ℕ} (p : Cube d → ℝ) (hp : ∀ v, 0 ≤ p v) :
    orderedCubeSum p ≤ orderedCubeSquareSum p := by
  classical
  apply weighted_integer_comparison
  intro f _
  exact Finset.prod_nonneg (fun i _ => hp (f i))

theorem cube_square_sum_covariance {d : ℕ} (p : Cube d → ℝ) (hsum : ∑ v, p v = 1) :
    orderedCubeSquareSum p = (Nat.factorial (d+1) : ℝ) * (centeredCovariance p cubeReal).det := by
  classical
  unfold orderedCubeSquareSum
  simp_rw [cast_cube_determinant]
  simpa only [Fintype.card_fin] using finite_augmented_covariance_identity p cubeReal hsum

theorem cube_equality_chain {d : ℕ} (p : Cube d → ℝ)
    (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v, p v = 1)
    (heq : simplexPolynomial p = facetProduct p) :
    orderedCubeSum p = orderedCubeSquareSum p ∧
      (centeredCovariance p cubeReal).det = ∏ i, centeredCovariance p cubeReal i i := by
  classical
  have hl : orderedCubeSum p = (Nat.factorial (d+1) : ℝ) * facetProduct p := by
    rw [ordered_sum_eq_factorial_unordered, unordered_sum_eq_simplex_polynomial, heq]
  have hv : (∏ i, centeredCovariance p cubeReal i i) = facetProduct p := by
    apply Finset.prod_congr rfl
    intro i _
    exact cube_variance p hsum i
  have hupper : orderedCubeSquareSum p ≤ (Nat.factorial (d+1) : ℝ) * facetProduct p := by
    rw [cube_square_sum_covariance p hsum, ← hv]
    exact mul_le_mul_of_nonneg_left (covariance_hadamard p cubeReal hp) (Nat.cast_nonneg _)
  have hsame : orderedCubeSum p = orderedCubeSquareSum p :=
    le_antisymm (cube_absolute_le_square p hp) (hupper.trans_eq hl.symm)
  refine ⟨hsame, ?_⟩
  have hfactor : (Nat.factorial (d+1) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (d+1)
  apply mul_left_cancel₀ hfactor
  rw [hv, ← cube_square_sum_covariance p hsum, ← hsame, hl]

theorem cube_equality_integer_support {d : ℕ} (p : Cube d → ℝ)
    (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v, p v = 1)
    (heq : simplexPolynomial p = facetProduct p)
    (f : (Unit ⊕ Fin d) → Cube d) (hf : ∀ i, 0 < p (f i)) :
    (integerSampleMatrix f).det = 0 ∨ (integerSampleMatrix f).det = 1 ∨
      (integerSampleMatrix f).det = -1 := by
  classical
  have h := (cube_equality_chain p hp hsum heq).1
  exact weighted_integer_equality_support Finset.univ
    (fun g : (Unit ⊕ Fin d) → Cube d => ∏ i, p (g i))
    (fun g => (integerSampleMatrix g).det)
    (fun g _ => Finset.prod_nonneg (fun i _ => hp (g i))) h f (Finset.mem_univ f)
    (Finset.prod_pos (fun i _ => hf i))

#print axioms cube_equality_chain
#print axioms cube_equality_integer_support
end Epoch.Hypercube
