/- Executable finite-poset primitives for reflected Median-of-23 policy certificates. -/
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.List.Count
import Mathlib.Data.Finset.Card

namespace Epoch.Median23

abbrev Rows := List Nat

def rowAt (rows : Rows) (i : Nat) : Nat := rows.getD i 0
def related (rows : Rows) (i j : Nat) : Bool := (rowAt rows i).testBit j

def popcountN (n value : Nat) : Nat :=
  (List.range n).countP fun i => value.testBit i

def validRelation (rows : Rows) : Bool :=
  let n := rows.length
  (List.range n).all (fun i => !(related rows i i)) &&
  (List.range n).all (fun i =>
    (List.range n).all (fun j => !(related rows i j && related rows j i))) &&
  (List.range n).all (fun i =>
    (List.range n).all (fun j =>
      if related rows i j then decide ((rowAt rows i ||| rowAt rows j) = rowAt rows i)
      else true))

def addRelation (rows : Rows) (lower higher : Nat) : Option Rows :=
  if lower = higher || related rows higher lower || related rows lower higher then none
  else
    let successors := rowAt rows higher ||| (1 <<< higher)
    some <| (List.range rows.length).map fun predecessor =>
      if predecessor = lower || related rows predecessor lower
      then rowAt rows predecessor ||| successors
      else rowAt rows predecessor

def belowCount (rows : Rows) (pivot : Nat) : Nat :=
  ((Finset.range rows.length).filter fun other => related rows other pivot).card

def aboveCount (rows : Rows) (pivot : Nat) : Nat :=
  ((Finset.range rows.length).filter fun other => related rows pivot other).card

def candidateOutputs (rows : Rows) (rank : Nat) : List Nat :=
  (List.range rows.length).filter fun pivot =>
    decide (belowCount rows pivot ≤ rank ∧ aboveCount rows pivot ≤ rows.length - rank - 1)

def keptItems (n removed : Nat) : List Nat :=
  (List.range n).filter fun item => decide (item ≠ removed)

def removeItem (rows : Rows) (rank removed : Nat) (knownBelow : Bool) : Rows × Nat :=
  let kept := keptItems rows.length removed
  let output := kept.map fun source =>
    (List.range kept.length).foldl (fun result targetIndex =>
      let target := kept.getD targetIndex rows.length
      if related rows source target then result ||| (1 <<< targetIndex) else result) 0
  (output, rank - if knownBelow then 1 else 0)

def firstReducible (rows : Rows) (rank : Nat) : Option (Nat × Bool) :=
  (List.range rows.length).findSome? fun item =>
    if rows.length - rank - 1 < aboveCount rows item then some (item, true)
    else if rank < belowCount rows item then some (item, false)
    else none

def reduceProblemFuel : Nat → Rows → Nat → Rows × Nat
  | 0, rows, rank => (rows, rank)
  | fuel + 1, rows, rank =>
      match firstReducible rows rank with
      | none => (rows, rank)
      | some (item, knownBelow) =>
          let reduced := removeItem rows rank item knownBelow
          reduceProblemFuel fuel reduced.1 reduced.2

def reduceProblem (rows : Rows) (rank : Nat) : Rows × Nat :=
  reduceProblemFuel rows.length rows rank

def inducedRows (rows : Rows) (items : List Nat) : Rows :=
  items.map fun source =>
    (List.range items.length).foldl (fun result targetIndex =>
      let target := items.getD targetIndex rows.length
      if related rows source target then result ||| (1 <<< targetIndex) else result) 0

def disjointRows (left right : Rows) : Rows :=
  left ++ right.map fun row => row <<< left.length

def makeResidual (old : Rows) (selected : Nat) (prefixRows : Rows) (below : Nat) : Rows × Nat :=
  let oldItems := if below < 3 then
      (List.range old.length).filter fun item => related old selected item
    else
      (List.range old.length).filter fun item => related old item selected
  let newItems := if below < 3 then
      (List.range prefixRows.length).filter fun item => decide (item ≠ 0) && related prefixRows 0 item
    else
      (List.range prefixRows.length).filter fun item => decide (item ≠ 0) && related prefixRows item 0
  let rank := if below < 3 then 2 - below else 11
  reduceProblem (disjointRows (inducedRows old oldItems) (inducedRows prefixRows newItems)) rank

def isPermutationWitness (n : Nat) (permutation : List Nat) : Bool :=
  permutation.length == n &&
  (permutation.all fun value => decide (value < n)) &&
  (List.range n).all fun value => permutation.count value == 1

def isomorphismWitness (left right : Rows) (permutation : List Nat) : Bool :=
  let n := left.length
  left.length == right.length && isPermutationWitness n permutation &&
  (List.range n).all fun i =>
    (List.range n).all fun j =>
      related left i j == related right (permutation.getD i n) (permutation.getD j n)

def chain3 : Rows := [6, 4, 0]

theorem chain3_valid : validRelation chain3 = true := by native_decide
theorem chain3_middle_unique : candidateOutputs chain3 1 = [1] := by native_decide
theorem chain3_identity_iso : isomorphismWitness chain3 chain3 [0, 1, 2] = true := by
  native_decide
theorem chain3_add_existing_rejected : addRelation chain3 0 1 = none := by native_decide
theorem chain3_reduced : reduceProblem chain3 1 = ([0], 0) := by native_decide

def chain4WithLowOutlier : Rows := [14, 12, 8, 0]
theorem chain4_outlier_reduces :
    reduceProblem chain4WithLowOutlier 2 = ([0], 0) := by native_decide

#print axioms chain3_valid
#print axioms chain3_middle_unique
#print axioms chain3_identity_iso

end Epoch.Median23
