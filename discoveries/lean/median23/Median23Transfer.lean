/- Prefix-to-residual construction for the frozen median-17 plus six items scheme. -/
import Median23Prefix
import Init.Tactics

namespace Epoch.Median23

def old17Rows : List Nat :=
  [126606, 126604, 126600, 0, 130798, 130766, 126606, 0, 126606,
   0, 26624, 0, 126670, 0, 0, 0, 61064]

def oldSelected : Nat := 16

def selectedOldItemsFor (oldRows : List Nat) (selected below : Nat) : List Nat :=
  if below < 3 then
    (List.range oldRows.length).filter (fun item => (rowAt oldRows selected).testBit item)
  else
    (List.range oldRows.length).filter (fun item => (rowAt oldRows item).testBit selected)

def selectedOldItems (below : Nat) : List Nat :=
  selectedOldItemsFor old17Rows oldSelected below

def selectedNewItems (prefixRows : List Nat) (below : Nat) : List Nat :=
  if below < 3 then
    (List.range 6).map (fun i => i+1) |>.filter
      (fun item => (rowAt prefixRows 0).testBit item)
  else
    (List.range 6).map (fun i => i+1) |>.filter
      (fun item => (rowAt prefixRows item).testBit 0)

def inducedRows (sourceRows sourceItems : List Nat) : List Nat :=
  sourceItems.map fun oldSource =>
    (List.range sourceItems.length).foldl (fun mask newTarget =>
      let oldTarget := sourceItems.getD newTarget sourceRows.length
      if (rowAt sourceRows oldSource).testBit oldTarget then mask ||| (2 ^ newTarget)
      else mask) 0

def disjointUnionRows (left right : List Nat) : List Nat :=
  left ++ right.map (fun row => row <<< left.length)

def makeResidualFor (oldRows : List Nat) (selected : Nat)
    (prefixRows : List Nat) (below : Nat) : List Nat × Nat :=
  let oldItems := selectedOldItemsFor oldRows selected below
  let newItems := selectedNewItems prefixRows below
  let rows := disjointUnionRows (inducedRows oldRows oldItems)
    (inducedRows prefixRows newItems)
  let targetRank := if below < 3 then 2 - below else 11
  reduceProblem rows targetRank

def makeResidual (prefixRows : List Nat) (below : Nat) : List Nat × Nat :=
  makeResidualFor old17Rows oldSelected prefixRows below

def residualTransferCheck (prefixStates : List PolicyState) (prefixNodes : List PrefixNode)
    (residualStates : List PolicyState) : Bool :=
  prefixStates.length == prefixNodes.length &&
  (List.range prefixStates.length).all fun index =>
    match prefixNodes.getD index defaultPrefixNode with
    | .residual below target =>
        let current := stateAt prefixStates index
        let source := makeResidual current.rows below
        let destination := stateAt residualStates target.child
        target.child < residualStates.length &&
        validOrder source.1.length target.order &&
        relabelRows source.1 target.order == destination.rows &&
        source.2 == destination.targetRank &&
        current.budget == destination.budget
    | _ => true

def splitPrefix : List Nat :=
  [120, 112, 96, 64, 0, 0, 0]

theorem old_side_sizes_verified :
    (selectedOldItems 2).length = 8 ∧ (selectedOldItems 4).length = 8 := by
  native_decide

theorem split_prefix_valid : validRelation splitPrefix = true := by native_decide

#print axioms old_side_sizes_verified
#print axioms split_prefix_valid

end Epoch.Median23
