/- Reflected local-transition checker for frozen Median-of-23 policy DAGs. -/
import RelationChecker

namespace Epoch.Median23

structure EdgeWitness where
  lower : Nat
  higher : Nat
  child : Nat
  permutation : List Nat
deriving DecidableEq, Inhabited

structure ResidualTransition where
  rootIndex : Nat
  target : Nat
  permutation : List Nat
deriving DecidableEq, Inhabited

structure PrefixNode where
  rows : Rows
  budget : Nat
  kind : Nat -- 0 compare, 1 solved, 2 residual
  selectedPosition : Nat
  edges : List EdgeWitness
  residuals : List ResidualTransition
deriving DecidableEq, Inhabited

structure ResidualNode where
  rows : Rows
  rank : Nat
  budget : Nat
  kind : Nat -- 0 compare, 1 solved
  selected : Nat
  edges : List EdgeWitness
deriving DecidableEq, Inhabited

def edgeValid (source : Rows) (sourceBudget : Nat)
    (targets : List (Rows × Nat)) (edge : EdgeWitness) : Bool :=
  if h : edge.child < targets.length then
    let target := targets.get ⟨edge.child, h⟩
    match addRelation source edge.lower edge.higher with
    | none => false
    | some childRows =>
        target.2 + 1 == sourceBudget &&
        isomorphismWitness childRows target.1 edge.permutation
  else false

def prefixNodeValid (prefixNodes : List PrefixNode) (residualNodes : List ResidualNode)
    (roots : List (Rows × Nat)) (node : PrefixNode) : Bool :=
  validRelation node.rows &&
  if node.kind = 0 then
    node.budget > 0 && node.edges.length == 2 &&
    node.edges.all (edgeValid node.rows node.budget (prefixNodes.map fun n => (n.rows, n.budget)))
  else if node.kind = 1 then
    node.edges.isEmpty && node.residuals.isEmpty &&
    node.selectedPosition == belowCount node.rows 0 && node.selectedPosition == 3
  else if node.kind = 2 then
    node.edges.isEmpty && node.residuals.length == roots.length &&
    node.selectedPosition == belowCount node.rows 0 && !(node.selectedPosition == 3) &&
    node.residuals.all fun transition =>
      if ht : transition.target < residualNodes.length then
        let target := residualNodes.get ⟨transition.target, ht⟩
        if hr : transition.rootIndex < roots.length then
        let root := roots.get ⟨transition.rootIndex, hr⟩
        let source := makeResidual root.1 root.2 node.rows node.selectedPosition
        validRelation source.1 && reduceProblem source.1 source.2 = source &&
        target.budget == node.budget && target.rank == source.2 &&
        isomorphismWitness source.1 target.rows transition.permutation
        else false
      else false
  else false

def residualEdgeValid (nodes : List ResidualNode) (source : Rows) (sourceRank sourceBudget : Nat)
    (edge : EdgeWitness) : Bool :=
  if h : edge.child < nodes.length then
    let target := nodes.get ⟨edge.child, h⟩
    match addRelation source edge.lower edge.higher with
    | none => false
    | some relatedRows =>
        let reduced := reduceProblem relatedRows sourceRank
        target.budget + 1 == sourceBudget && target.rank == reduced.2 &&
        isomorphismWitness reduced.1 target.rows edge.permutation
  else false

def residualNodeValid (nodes : List ResidualNode) (node : ResidualNode) : Bool :=
  validRelation node.rows && reduceProblem node.rows node.rank = (node.rows, node.rank) &&
  if node.kind = 0 then
    node.budget > 0 && node.edges.length == 2 &&
    decide (1 < (candidateOutputs node.rows node.rank).length) &&
    node.edges.all (residualEdgeValid nodes node.rows node.rank node.budget)
  else if node.kind = 1 then
    node.edges.isEmpty && candidateOutputs node.rows node.rank = [node.selected]
  else false

def localPolicyValid (prefixNodes : List PrefixNode) (residualNodes : List ResidualNode)
    (roots : List (Rows × Nat)) : Bool :=
  prefixNodes.all (prefixNodeValid prefixNodes residualNodes roots) &&
  residualNodes.all (residualNodeValid residualNodes)

def insertUnique (value : Nat) (values : List Nat) : List Nat :=
  if values.contains value then values else value :: values

def insertMany (newValues values : List Nat) : List Nat :=
  newValues.foldl (fun result value => insertUnique value result) values

def prefixReachStep (nodes : List PrefixNode) (reached : List Nat) : List Nat :=
  (List.range nodes.length).foldl (fun result index =>
    if reached.contains index then
      let node := nodes.getD index default
      insertMany (node.edges.map (·.child)) result
    else result) reached

def iterateReach (steps : Nat) (step : List Nat → List Nat) (initial : List Nat) : List Nat :=
  (List.range steps).foldl (fun reached _ => step reached) initial

def prefixReachable (nodes : List PrefixNode) (root : Nat) : List Nat :=
  iterateReach nodes.length (prefixReachStep nodes) [root]

def residualSeeds (prefixNodes : List PrefixNode) (prefixReached : List Nat) : List Nat :=
  (List.range prefixNodes.length).foldl (fun result index =>
    if prefixReached.contains index then
      insertMany ((prefixNodes.getD index default).residuals.map (·.target)) result
    else result) []

def residualReachStep (nodes : List ResidualNode) (reached : List Nat) : List Nat :=
  (List.range nodes.length).foldl (fun result index =>
    if reached.contains index then
      let node := nodes.getD index default
      insertMany (node.edges.map (·.child)) result
    else result) reached

def residualReachable (nodes : List ResidualNode) (seeds : List Nat) : List Nat :=
  iterateReach nodes.length (residualReachStep nodes) seeds

def allNodesReachable (prefixNodes : List PrefixNode) (residualNodes : List ResidualNode)
    (root : Nat) : Bool :=
  let prefixReached := prefixReachable prefixNodes root
  let residualReached := residualReachable residualNodes (residualSeeds prefixNodes prefixReached)
  prefixReached.length == prefixNodes.length && residualReached.length == residualNodes.length

def policyBundleValid (prefixNodes : List PrefixNode) (residualNodes : List ResidualNode)
    (roots : List (Rows × Nat)) (root : Nat) : Bool :=
  localPolicyValid prefixNodes residualNodes roots &&
  decide (root < prefixNodes.length) && allNodesReachable prefixNodes residualNodes root

def tinyResidualSolved : ResidualNode where
  rows := [0]
  rank := 0
  budget := 0
  kind := 1
  selected := 0
  edges := []

theorem tiny_residual_valid : residualNodeValid [tinyResidualSolved] tinyResidualSolved = true := by
  native_decide

#print axioms tiny_residual_valid

end Epoch.Median23
