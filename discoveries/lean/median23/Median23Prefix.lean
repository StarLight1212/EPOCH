/- Executable checker for serialized six-item prefix policy DAGs. -/
import Median23Policy
import Init.Tactics

namespace Epoch.Median23

structure PrefixEdgeCert where
  child : Nat
  order : List Nat
  deriving Repr, BEq

inductive PrefixNode where
  | solved (below : Nat)
  | residual (below : Nat) (target : EdgeCert)
  | compare (left right : Nat) (less greater : PrefixEdgeCert)
  deriving Repr, BEq

def defaultPrefixNode : PrefixNode := .solved 0

def allPrefixItemsRelated (rows : List Nat) : Bool :=
  rows.length == 7 &&
  (List.range 6).all (fun offset =>
    let item := offset + 1
    (rowAt rows 0).testBit item || (rowAt rows item).testBit 0)

def prefixEdgeCheck (states : List PolicyState) (current : PolicyState)
    (lower higher : Nat) (edge : PrefixEdgeCert) : Bool :=
  let nextRows := addRelation current.rows lower higher
  let child := stateAt states edge.child
  current.budget > 0 &&
  edge.child < states.length &&
  validOrder nextRows.length edge.order &&
  edge.order.getD 0 nextRows.length == 0 &&
  relabelRows nextRows edge.order == child.rows &&
  child.budget + 1 == current.budget

def prefixNodeCheck (states : List PolicyState) (nodes : List PrefixNode)
    (desiredBelow index : Nat) : Bool :=
  let current := stateAt states index
  validRelation current.rows && current.rows.length == 7 &&
  match nodes.getD index defaultPrefixNode with
  | .solved below =>
      allPrefixItemsRelated current.rows && belowCount current.rows 0 == below &&
      below == desiredBelow
  | .residual below _ =>
      allPrefixItemsRelated current.rows && belowCount current.rows 0 == below &&
      below != desiredBelow
  | .compare left right less greater =>
      left < current.rows.length && right < current.rows.length && left != right &&
      !(rowAt current.rows left).testBit right &&
      !(rowAt current.rows right).testBit left &&
      prefixEdgeCheck states current left right less &&
      prefixEdgeCheck states current right left greater

def prefixPolicyCheck (states : List PolicyState) (nodes : List PrefixNode)
    (root desiredBelow : Nat) : Bool :=
  states.length == nodes.length && root < states.length &&
  (List.range states.length).all (prefixNodeCheck states nodes desiredBelow)

def solvedPrefixRows : List Nat := [112, 113, 113, 113, 0, 0, 0]
def solvedPrefixStates : List PolicyState := [⟨solvedPrefixRows, 0, 0⟩]
def solvedPrefixNodes : List PrefixNode := [.solved 3]

theorem solved_prefix_policy_verified :
    prefixPolicyCheck solvedPrefixStates solvedPrefixNodes 0 3 = true := by
  native_decide

#print axioms solved_prefix_policy_verified

end Epoch.Median23
