/- Phase-2 exact radial Hilbert computation for M195313.

   The flat layers come from HBetaM195313.  This file builds the atom and
   radial-derivative cover matrices over Q, propagates exact column spaces by
   rational Gaussian elimination, and computes H0 and Hbeta.
-/
import HBetaM195313
import Mathlib.Data.Rat.Defs
import Init.Tactics

namespace Epoch.HBeta

abbrev VecQ := List ℚ
abbrev EchelonQ := List (Nat × VecQ)

def layer (r : Nat) : List Nat :=
  (List.range 512).filter (fun x => isFlat x && rankM x == r)

def qget (v : VecQ) (i : Nat) : ℚ := v.getD i 0

def subScaled (v b : VecQ) (c : ℚ) : VecQ :=
  (List.range v.length).map (fun i => qget v i - c * qget b i)

def reduceVector (basis : EchelonQ) (v : VecQ) : VecQ :=
  basis.foldl (fun current pb => subScaled current pb.2 (qget current pb.1)) v

def firstNonzero (v : VecQ) : Option Nat :=
  (List.range v.length).find? (fun i => qget v i != 0)

def normalizeAt (pivot : Nat) (v : VecQ) : VecQ :=
  let c := qget v pivot
  v.map (fun x => x / c)

def insertVector (basis : EchelonQ) (v : VecQ) : EchelonQ :=
  let reduced := reduceVector basis v
  match firstNonzero reduced with
  | none => basis
  | some pivot => basis ++ [(pivot, normalizeAt pivot reduced)]

def columnBasis (columns : List VecQ) : List VecQ :=
  (columns.foldl insertVector []).map Prod.snd

def generatorEntry (includeD : Bool) (j generator lower upper : Nat) : ℚ :=
  if !isSubset lower upper then 0
  else
    let diffCount := differenceCount upper lower
    if generator < 9 then
      if upper.testBit generator && !(lower.testBit generator) then 1 else 0
    else if includeD && generator == 9 then
      ((j * diffCount : Nat) : ℚ) / ((9 - popcount9 lower : Nat) : ℚ)
    else 0

def applyGenerator (includeD : Bool) (j generator : Nat)
    (upperLayer : List Nat) (basisVector : VecQ) : VecQ :=
  (layer (j-1)).map fun lower =>
    (List.zip upperLayer basisVector).foldl
      (fun total ub => total + generatorEntry includeD j generator lower ub.1 * ub.2) 0

def nextBasis (includeD : Bool) (j : Nat) (basis : List VecQ) : List VecQ :=
  let upperLayer := layer j
  let generatorCount := if includeD then 10 else 9
  columnBasis <| (List.range generatorCount).flatMap fun generator =>
    basis.map (applyGenerator includeD j generator upperLayer)

def hilbertAux (includeD : Bool) : Nat → List VecQ → List Nat → List Nat
  | 0, _, dimensions => dimensions
  | j+1, basis, dimensions =>
      let next := nextBasis includeD (j+1) basis
      hilbertAux includeD j next (dimensions ++ [next.length])

def hilbertVector (includeD : Bool) : List Nat :=
  hilbertAux includeD 5 [[1]] [1]

def H0 : List Nat := hilbertVector false
def Hbeta : List Nat := hilbertVector true
def delta : List Nat := List.zipWith (fun a b => b-a) H0 Hbeta

theorem classical_hilbert_verified : H0 = [1, 9, 27, 27, 9, 1] := by
  native_decide

theorem radial_hilbert_verified : Hbeta = [1, 9, 31, 32, 9, 1] := by
  native_decide

theorem front_loading_fails : Hbeta[2]! < Hbeta[3]! := by
  native_decide

theorem delta_verified : delta = [0, 0, 4, 5, 0, 0] := by
  native_decide

#print axioms classical_hilbert_verified
#print axioms radial_hilbert_verified
#print axioms front_loading_fails
#print axioms delta_verified

end Epoch.HBeta
