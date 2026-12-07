/- Rank-preserving reduction/removal primitives for Median-of-23 policies. -/
import Median23Poset
import Init.Tactics

namespace Epoch.Median23

def oldIndex (removed newIndex : Nat) : Nat :=
  if newIndex < removed then newIndex else newIndex + 1

def removeItem (rows : List Nat) (targetRank removed : Nat)
    (knownBelow : Bool) : List Nat × Nat :=
  let newLength := rows.length - 1
  let output := (List.range newLength).map fun newSource =>
    (List.range newLength).foldl (fun mask newTarget =>
      if (rowAt rows (oldIndex removed newSource)).testBit (oldIndex removed newTarget) then
        mask ||| (2 ^ newTarget)
      else mask) 0
  (output, targetRank - (if knownBelow then 1 else 0))

def removableAt? (rows : List Nat) (targetRank item : Nat) : Option Bool :=
  if aboveCount rows item > rows.length - targetRank - 1 then some true
  else if belowCount rows item > targetRank then some false
  else none

def firstRemovableFrom (rows : List Nat) (targetRank : Nat) :
    List Nat → Option (Nat × Bool)
  | [] => none
  | item :: rest =>
      match removableAt? rows targetRank item with
      | some knownBelow => some (item, knownBelow)
      | none => firstRemovableFrom rows targetRank rest

def firstRemovable? (rows : List Nat) (targetRank : Nat) : Option (Nat × Bool) :=
  firstRemovableFrom rows targetRank (List.range rows.length)

def reduceProblemAux : Nat → List Nat → Nat → List Nat × Nat
  | 0, rows, targetRank => (rows, targetRank)
  | fuel+1, rows, targetRank =>
      match firstRemovable? rows targetRank with
      | none => (rows, targetRank)
      | some (removed, knownBelow) =>
          let next := removeItem rows targetRank removed knownBelow
          reduceProblemAux fuel next.1 next.2

def reduceProblem (rows : List Nat) (targetRank : Nat) : List Nat × Nat :=
  reduceProblemAux rows.length rows targetRank

def reducedChainMinimum : List Nat × Nat := reduceProblem chain3 0
def reducedChainMedian : List Nat × Nat := reduceProblem chain3 1
def reducedChainMaximum : List Nat × Nat := reduceProblem chain3 2

theorem chain_minimum_reduces : reducedChainMinimum = ([0], 0) := by native_decide
theorem chain_median_reduces : reducedChainMedian = ([0], 0) := by native_decide
theorem chain_maximum_reduces : reducedChainMaximum = ([0], 0) := by native_decide
theorem reduced_chain_relations_valid :
    validRelation reducedChainMinimum.1 = true ∧
    validRelation reducedChainMedian.1 = true ∧
    validRelation reducedChainMaximum.1 = true := by native_decide

#print axioms chain_minimum_reduces
#print axioms chain_median_reduces
#print axioms chain_maximum_reduces

end Epoch.Median23
