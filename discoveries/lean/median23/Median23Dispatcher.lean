/- Class-specific transfer certificates for the final Median-of-23 dispatcher. -/
import Median23Transfer
import Init.Tactics

namespace Epoch.Median23

structure TerminalTransferCert where
  prefixIndex : Nat
  residualIndex : Nat
  order : List Nat
  deriving Repr, BEq

structure HardClassCert where
  oldRows : List Nat
  selected : Nat
  baseDepth : Nat
  occurrences : Nat
  transfers : List TerminalTransferCert
  deriving Repr, BEq

def residualTerminalIndices (nodes : List PrefixNode) : List Nat :=
  (List.range nodes.length).filter fun index =>
    match nodes.getD index defaultPrefixNode with
    | .residual _ _ => true
    | _ => false

def terminalTransferCheck (prefixStates : List PolicyState) (prefixNodes : List PrefixNode)
    (residualStates : List PolicyState) (cert : HardClassCert)
    (transfer : TerminalTransferCert) : Bool :=
  transfer.prefixIndex < prefixNodes.length &&
  match prefixNodes.getD transfer.prefixIndex defaultPrefixNode with
  | .residual below _ =>
      let prefixState := stateAt prefixStates transfer.prefixIndex
      let source := makeResidualFor cert.oldRows cert.selected prefixState.rows below
      let target := stateAt residualStates transfer.residualIndex
      transfer.residualIndex < residualStates.length &&
      validOrder source.1.length transfer.order &&
      relabelRows source.1 transfer.order == target.rows &&
      source.2 == target.targetRank &&
      prefixState.budget == target.budget
  | _ => false

def hardClassSemanticCheck (cert : HardClassCert) : Bool :=
  cert.oldRows.length == 17 && cert.selected < 17 &&
  validRelation cert.oldRows && solvedOutput? cert.oldRows 8 == some cert.selected &&
  (selectedOldItemsFor cert.oldRows cert.selected 2).length == 8 &&
  (selectedOldItemsFor cert.oldRows cert.selected 4).length == 8

def hardClassCheck (prefixStates : List PolicyState) (prefixNodes : List PrefixNode)
    (residualStates : List PolicyState) (policyBudget : Nat) (cert : HardClassCert) : Bool :=
  cert.oldRows.length == 17 && cert.selected < 17 &&
  decide (cert.baseDepth + policyBudget ≤ 54) &&
  cert.transfers.map TerminalTransferCert.prefixIndex == residualTerminalIndices prefixNodes &&
  cert.transfers.all (terminalTransferCheck prefixStates prefixNodes residualStates cert)

def hardClassListCheck (prefixStates : List PolicyState) (prefixNodes : List PrefixNode)
    (residualStates : List PolicyState) (policyBudget : Nat)
    (certs : List HardClassCert) : Bool :=
  certs.all (hardClassCheck prefixStates prefixNodes residualStates policyBudget)

def hardClassSemanticListCheck (certs : List HardClassCert) : Bool :=
  certs.all hardClassSemanticCheck

def hardClassOccurrenceSum (certs : List HardClassCert) : Nat :=
  certs.foldl (fun total cert => total + cert.occurrences) 0

def sameHardClassIdentity (left right : HardClassCert) : Bool :=
  left.selected == right.selected && left.oldRows == right.oldRows

def hardClassIdentitiesDistinct (certs : List HardClassCert) : Bool :=
  (List.range certs.length).all fun i =>
    (List.range certs.length).all fun j =>
      if i < j then
        !(sameHardClassIdentity (certs.getD i ⟨[],0,0,0,[]⟩)
          (certs.getD j ⟨[],0,0,0,[]⟩))
      else true

end Epoch.Median23
