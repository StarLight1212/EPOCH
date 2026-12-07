/- Executable checker for serialized residual selection-policy DAGs. -/
import Median23Reduction
import Init.Tactics

namespace Epoch.Median23

structure PolicyState where
  rows : List Nat
  targetRank : Nat
  budget : Nat
  deriving Repr, BEq

structure EdgeCert where
  child : Nat
  order : List Nat
  deriving Repr, BEq

inductive PolicyNode where
  | solved (answer : Nat)
  | compare (left right : Nat) (less greater : EdgeCert)
  deriving Repr, BEq

def defaultState : PolicyState := ⟨[], 0, 0⟩
def defaultNode : PolicyNode := .solved 0

def stateAt (states : List PolicyState) (index : Nat) : PolicyState :=
  states.getD index defaultState

def nodeAt (nodes : List PolicyNode) (index : Nat) : PolicyNode :=
  nodes.getD index defaultNode

def validOrder (n : Nat) (order : List Nat) : Bool :=
  order.length == n &&
  order.all (fun value => decide (value < n)) &&
  (List.range n).all (fun i =>
    (List.range n).all (fun j =>
      if i < j then decide (order.getD i n ≠ order.getD j n) else true))

def relabelRows (rows order : List Nat) : List Nat :=
  order.map fun oldSource =>
    (List.range order.length).foldl (fun mask newTarget =>
      let oldTarget := order.getD newTarget rows.length
      if (rowAt rows oldSource).testBit oldTarget then mask ||| (2 ^ newTarget)
      else mask) 0

def edgeCheck (states : List PolicyState) (current : PolicyState)
    (lower higher : Nat) (edge : EdgeCert) : Bool :=
  let next := reduceProblem (addRelation current.rows lower higher) current.targetRank
  let child := stateAt states edge.child
  current.budget > 0 &&
  edge.child < states.length &&
  validOrder next.1.length edge.order &&
  relabelRows next.1 edge.order == child.rows &&
  next.2 == child.targetRank &&
  child.budget + 1 == current.budget

def nodeCheck (states : List PolicyState) (nodes : List PolicyNode) (index : Nat) : Bool :=
  let current := stateAt states index
  validRelation current.rows &&
  current.targetRank < current.rows.length &&
  match nodeAt nodes index with
  | .solved answer => solvedOutput? current.rows current.targetRank == some answer
  | .compare left right less greater =>
      left < current.rows.length && right < current.rows.length && left != right &&
      !(rowAt current.rows left).testBit right &&
      !(rowAt current.rows right).testBit left &&
      edgeCheck states current left right less &&
      edgeCheck states current right left greater

def policyCheck (states : List PolicyState) (nodes : List PolicyNode) (root : Nat) : Bool :=
  states.length == nodes.length && root < states.length &&
  (List.range states.length).all (nodeCheck states nodes)

def twoItemStates : List PolicyState :=
  [⟨[0, 0], 0, 1⟩, ⟨[0], 0, 0⟩]

def twoItemNodes : List PolicyNode :=
  [.compare 0 1 ⟨1, [0]⟩ ⟨1, [0]⟩, .solved 0]

theorem two_item_policy_verified : policyCheck twoItemStates twoItemNodes 0 = true := by
  native_decide

#print axioms two_item_policy_verified

end Epoch.Median23

