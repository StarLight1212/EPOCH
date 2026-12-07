/- Rational cube coordinates and a feasible functional based at a missing vertex. -/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Epoch.Hypercube
open scoped BigOperators

def cubeRational {d : ℕ} (v : Fin d → Bool) (i : Fin d) : ℚ := if v i then 1 else 0

def missingVertexFunctional {d : ℕ} (z : Fin d → Bool) : (Fin d → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ∑ i, (if z i then -1 else 1) * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_left_comm, mul_assoc]

theorem missing_vertex_feasible {d : ℕ} (z v : Fin d → Bool) (hne : v ≠ z) :
    1 ≤ missingVertexFunctional z (cubeRational v - cubeRational z) := by
  classical
  have hcoord : ∀ i, (if z i then (-1 : ℚ) else 1) * (cubeRational v i - cubeRational z i) =
      if v i = z i then 0 else 1 := by
    intro i
    cases hz : z i <;> cases hv : v i <;> simp [cubeRational,hz,hv]
  have hex : ∃ i, v i ≠ z i := by
    by_contra h
    push_neg at h
    exact hne (funext h)
  obtain ⟨i,hi⟩ := hex
  change 1 ≤ ∑ j, (if z j then (-1 : ℚ) else 1) * (cubeRational v j - cubeRational z j)
  simp_rw [hcoord]
  have h := Finset.single_le_sum (f := fun j => if v j = z j then (0 : ℚ) else 1)
    (fun j _ => by dsimp; split_ifs <;> norm_num) (Finset.mem_univ i)
  simpa [hi] using h

#print axioms missing_vertex_feasible
end Epoch.Hypercube
