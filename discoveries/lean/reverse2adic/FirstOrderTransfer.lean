/- The algebraic kernel of the reverse 2-adic / tangent transfer.

   This proves the dual-number expansion used by every retained transfer.
   Portfolio coverage and individual tensor coordinates remain separate finite
   certificates.
-/
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace Epoch.ReverseTwoAdic

abbrev Dual1 (R : Type*) := R × R

namespace Dual1

variable {R : Type*} [CommRing R]

def mul (x y : Dual1 R) : Dual1 R :=
  (x.1 * y.1, x.1 * y.2 + x.2 * y.1)

def path (base derivative : R) : Dual1 R := (base, derivative)

def triplePath (a da b db c dc : R) : Dual1 R :=
  mul (mul (path a da) (path b db)) (path c dc)

theorem triple_path_expansion (a da b db c dc : R) :
    triplePath a da b db c dc =
      (a * b * c, da * b * c + a * db * c + a * b * dc) := by
  apply Prod.ext <;> simp [triplePath, mul, path]
  ring

end Dual1

open scoped BigOperators

variable {R : Type*} [CommRing R]
variable {ι : Type*} [Fintype ι]

def constantSum (a b c : ι → R) : R :=
  ∑ q, a q * b q * c q

def tangentSum (a da b db c dc : ι → R) : R :=
  ∑ q, (da q * b q * c q + a q * db q * c q + a q * b q * dc q)

def pathSum (a da b db c dc : ι → R) : Dual1 R :=
  (∑ q, (Dual1.triplePath (a q) (da q) (b q) (db q) (c q) (dc q)).1,
   ∑ q, (Dual1.triplePath (a q) (da q) (b q) (db q) (c q) (dc q)).2)

theorem pathSum_components (a da b db c dc : ι → R) :
    (pathSum a da b db c dc).1 = constantSum a b c ∧
    (pathSum a da b db c dc).2 = tangentSum a da b db c dc := by
  constructor <;>
    simp [pathSum, constantSum, tangentSum, Dual1.triple_path_expansion]

theorem first_order_transfer (a da b db c dc : ι → R) (target : R)
    (base_zero : constantSum a b c = 0)
    (tangent_target : tangentSum a da b db c dc = target) :
    pathSum a da b db c dc = (0, target) := by
  apply Prod.ext
  · simpa [pathSum_components] using base_zero
  · simpa [pathSum_components] using tangent_target

theorem obstruction_vanishes_iff (a da b db c dc : ι → R) (target : R) :
    pathSum a da b db c dc = (0, target) ↔
      constantSum a b c = 0 ∧ tangentSum a da b db c dc = target := by
  constructor
  · intro equality
    have components := pathSum_components a da b db c dc
    constructor
    · simpa [equality] using components.1.symm
    · simpa [equality] using components.2.symm
  · rintro ⟨base_zero, tangent_target⟩
    exact first_order_transfer a da b db c dc target base_zero tangent_target

#print axioms Dual1.triple_path_expansion
#print axioms pathSum_components
#print axioms first_order_transfer
#print axioms obstruction_vanishes_iff

end Epoch.ReverseTwoAdic
