/- First-order algebra behind the symmetric Big-centroid degeneration. -/
import FirstOrderTransfer
import Mathlib.Tactic.Ring

namespace Epoch.BigCentroid

open Epoch.ReverseTwoAdic

variable {R : Type*} [CommRing R]

def powerPath (base derivative : R) : Nat → Dual1 R
  | 0 => (1, 0)
  | degree + 1 => Dual1.mul (powerPath base derivative degree)
      (Dual1.path base derivative)

theorem powerPath_succ (base derivative : R) (degree : Nat) :
    powerPath base derivative (degree + 1) =
      (base ^ (degree + 1),
        (degree + 1 : Nat) • (base ^ degree * derivative)) := by
  induction degree with
  | zero => simp [powerPath, Dual1.mul, Dual1.path]
  | succ degree ih =>
      rw [powerPath, ih]
      apply Prod.ext
      · simp [Dual1.mul, Dual1.path, pow_succ]
      · simp [Dual1.mul, Dual1.path, pow_succ, add_mul, mul_add]
        ring

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def weightedPowerPath (degree : Nat) (weight base derivative : ι → R) : Dual1 R :=
  (∑ i, weight i * (powerPath (base i) (derivative i) degree).1,
   ∑ i, weight i * (powerPath (base i) (derivative i) degree).2)

theorem weightedPowerPath_components (degree : Nat)
    (weight base derivative : ι → R) :
    (weightedPowerPath (degree + 1) weight base derivative).1 =
        ∑ i, weight i * base i ^ (degree + 1) ∧
    (weightedPowerPath (degree + 1) weight base derivative).2 =
        ∑ i, weight i * ((degree + 1 : Nat) •
          (base i ^ degree * derivative i)) := by
  constructor <;> simp [weightedPowerPath, powerPath_succ]

theorem first_order_waring_degeneration (degree : Nat)
    (weight base derivative : ι → R) (correction target : R)
    (constant_identity : (∑ i, weight i * base i ^ (degree + 1)) = correction)
    (tangent_identity :
      (∑ i, weight i * ((degree + 1 : Nat) •
        (base i ^ degree * derivative i))) = target) :
    let expansion := weightedPowerPath (degree + 1) weight base derivative
    (expansion.1 - correction, expansion.2) = (0, target) := by
  dsimp
  rw [(weightedPowerPath_components degree weight base derivative).1,
    (weightedPowerPath_components degree weight base derivative).2,
    constant_identity, tangent_identity]
  simp

#print axioms powerPath_succ
#print axioms weightedPowerPath_components
#print axioms first_order_waring_degeneration

end Epoch.BigCentroid





