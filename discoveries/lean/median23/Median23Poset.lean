/- Executable transitive-closure poset primitives for Median-of-23.

   A row bitmask stores all strict successors of one item.  The actual policy
   DAGs use the same representation.  This layer validates relation updates
   and candidate-output semantics before importing serialized policies.
-/
import Median23Core
import Mathlib.Data.Nat.Bitwise
import Init.Tactics

namespace Epoch.Median23

def rowAt (rows : List Nat) (i : Nat) : Nat := rows.getD i 0

def popcountN (n value : Nat) : Nat :=
  (List.range n).countP (fun i => value.testBit i)

def belowCount (rows : List Nat) (item : Nat) : Nat :=
  (List.range rows.length).countP (fun other => (rowAt rows other).testBit item)

def aboveCount (rows : List Nat) (item : Nat) : Nat :=
  popcountN rows.length (rowAt rows item)

def validRelation (rows : List Nat) : Bool :=
  (List.range rows.length).all fun source =>
    !(rowAt rows source).testBit source &&
    (List.range rows.length).all (fun target =>
      if (rowAt rows source).testBit target then
        !(rowAt rows target).testBit source &&
        ((rowAt rows source ||| rowAt rows target) == rowAt rows source)
      else true)

def addRelation (rows : List Nat) (lower higher : Nat) : List Nat :=
  let successors := rowAt rows higher ||| (2 ^ higher)
  (List.range rows.length).map fun predecessor =>
    if predecessor == lower || (rowAt rows predecessor).testBit lower then
      rowAt rows predecessor ||| successors
    else rowAt rows predecessor

def candidateOutputs (rows : List Nat) (targetRank : Nat) : List Nat :=
  (List.range rows.length).filter fun pivot =>
    decide (belowCount rows pivot ≤ targetRank) &&
    decide (aboveCount rows pivot ≤ rows.length - targetRank - 1)

def solvedOutput? (rows : List Nat) (targetRank : Nat) : Option Nat :=
  match candidateOutputs rows targetRank with
  | [answer] => some answer
  | _ => none

def empty3 : List Nat := [0, 0, 0]
def chain3 : List Nat := addRelation (addRelation empty3 0 1) 1 2

theorem chain3_rows : chain3 = [6, 4, 0] := by native_decide
theorem chain3_valid : validRelation chain3 = true := by native_decide
theorem chain3_median : solvedOutput? chain3 1 = some 1 := by native_decide
theorem chain3_minimum : solvedOutput? chain3 0 = some 0 := by native_decide
theorem chain3_maximum : solvedOutput? chain3 2 = some 2 := by native_decide

#print axioms chain3_rows
#print axioms chain3_valid
#print axioms chain3_median

end Epoch.Median23

