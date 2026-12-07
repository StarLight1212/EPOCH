/- Fixed-subset enumeration fibers; global tuple/subset sum conversion remains. -/
import CubePermutation

namespace Epoch.Hypercube
open scoped BigOperators

abbrev CubeSimplex (d : ℕ) := {S : Finset (Cube d) // S.card = d+1}

noncomputable def simplexEnumeration {d : ℕ} (S : CubeSimplex d) :
    (Unit ⊕ Fin d) ≃ S.val :=
  Fintype.equivOfCardEq (by simpa [Nat.add_comm] using S.property.symm)

noncomputable def simplexContribution {d : ℕ} (w : Cube d → ℝ) (S : CubeSimplex d) : ℝ :=
  orderedCubeTerm w (fun i => (simplexEnumeration S i).val)

theorem simplex_enumeration_card {d : ℕ} (S : CubeSimplex d) :
    Fintype.card ((Unit ⊕ Fin d) ≃ S.val) = Nat.factorial (d+1) := by
  classical
  simpa [Nat.add_comm] using Fintype.card_equiv (simplexEnumeration S)

theorem simplex_enumeration_contribution {d : ℕ} (w : Cube d → ℝ)
    (S : CubeSimplex d) (e : (Unit ⊕ Fin d) ≃ S.val) :
    orderedCubeTerm w (fun i => (e i).val) = simplexContribution w S := by
  classical
  let e₀ := simplexEnumeration S
  let σ := e.trans e₀.symm
  have hf : (fun i => (e i).val) = (fun i => (e₀ i).val) ∘ σ := by
    funext i
    simp [σ]
  rw [hf]
  exact ordered_cube_term_permutation w (fun i => (e₀ i).val) σ

theorem simplex_enumeration_sum {d : ℕ} (w : Cube d → ℝ) (S : CubeSimplex d) :
    (∑ e : (Unit ⊕ Fin d) ≃ S.val, orderedCubeTerm w (fun i => (e i).val)) =
      (Nat.factorial (d+1) : ℝ) * simplexContribution w S := by
  classical
  simp_rw [simplex_enumeration_contribution]
  simp [simplex_enumeration_card, nsmul_eq_mul]

#print axioms simplex_enumeration_card
#print axioms simplex_enumeration_contribution
#print axioms simplex_enumeration_sum
end Epoch.Hypercube
