/- Phase-1 formalization of the concrete H_beta counterexample carrier.

   This file reconstructs the rank function of M195313 from eight ranked
   cyclic flats and exhaustively checks the finite matroid/rank/flat data.
   It deliberately does not yet formalize the radial Hilbert operators.
-/
import Mathlib.Data.Nat.Bitwise
import Init.Tactics

namespace Epoch.HBeta

def groundMask : Nat := 511

def popcount9 (x : Nat) : Nat :=
  (List.range 9).countP (fun i => x.testBit i)

def differenceCount (x z : Nat) : Nat :=
  (List.range 9).countP (fun i => x.testBit i && !(z.testBit i))

def rankedCyclicFlats : List (Nat × Nat) :=
  [(0, 0), (38, 2), (273, 2), (218, 3),
   (254, 4), (311, 4), (475, 4), (511, 5)]

def rankM (x : Nat) : Nat :=
  rankedCyclicFlats.foldl
    (fun current zr => Nat.min current (zr.2 + differenceCount x zr.1)) 9

def isSubset (x y : Nat) : Bool := decide ((x &&& y) = x)

def isFlat (x : Nat) : Bool :=
  (List.range 9).all fun i =>
    if x.testBit i then true
    else decide (rankM x < rankM (x ||| (2 ^ i)))

def rankAxiomsCheck : Bool :=
  rankM 0 == 0 && rankM groundMask == 5 &&
  (List.range 512).all (fun x => decide (rankM x ≤ popcount9 x)) &&
  (List.range 512).all (fun x =>
    (List.range 512).all (fun y =>
      if isSubset x y then decide (rankM x ≤ rankM y) else true)) &&
  (List.range 512).all (fun x =>
    (List.range 512).all (fun y =>
      decide (rankM (x ||| y) + rankM (x &&& y) ≤ rankM x + rankM y)))

def simplicityCheck : Bool :=
  (List.range 9).all (fun i => rankM (2 ^ i) == 1) &&
  (List.range 9).all (fun i =>
    (List.range 9).all (fun j =>
      if i < j then rankM ((2 ^ i) ||| (2 ^ j)) == 2 else true))

def bases : List Nat :=
  (List.range 512).filter (fun x => popcount9 x == 5 && rankM x == 5)

def flatLayerCount (r : Nat) : Nat :=
  (List.range 512).countP (fun x => isFlat x && rankM x == r)

def flatLayerCounts : List Nat := (List.range 6).map flatLayerCount

theorem rank_axioms_verified : rankAxiomsCheck = true := by native_decide

theorem simple_rank_five_verified :
    simplicityCheck = true ∧ rankM groundMask = 5 := by native_decide

theorem basis_count_verified : bases.length = 67 := by native_decide

theorem flat_layers_verified : flatLayerCounts = [1, 9, 32, 49, 27, 1] := by
  native_decide

#print axioms rank_axioms_verified
#print axioms simple_rank_five_verified
#print axioms basis_count_verified
#print axioms flat_layers_verified

end Epoch.HBeta

