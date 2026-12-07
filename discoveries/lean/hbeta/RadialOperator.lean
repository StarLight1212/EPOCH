/- Executable source semantics for the M195313 flat-cover operators. -/
import HBetaM195313
import Mathlib.Algebra.BigOperators.Field

namespace Epoch.HBeta.Radial

open Fintype
open scoped BigOperators

def computedLayerMasks (r : Nat) : Array Nat :=
  ((List.range 512).filter fun m => isFlat m && decide (rankM m = r)).toArray

def layer0 : Array Nat := #[0]
def layer1 : Array Nat := #[1, 2, 4, 8, 16, 32, 64, 128, 256]
def layer2 : Array Nat := #[3, 5, 9, 10, 12, 18, 20, 24, 33, 38, 40, 48, 65, 66, 68, 72,
  80, 96, 129, 130, 132, 136, 144, 160, 192, 258, 260, 264, 273, 288, 320, 384]
def layer3 : Array Nat := #[11, 13, 28, 39, 41, 46, 54, 56, 67, 69, 73, 76, 84, 97,
  102, 104, 112, 131, 133, 137, 140, 148, 161, 166, 168, 176, 193, 196, 218, 224,
  266, 268, 275, 277, 281, 294, 296, 305, 322, 324, 328, 337, 352, 386, 388, 392,
  401, 416, 448]
def layer4 : Array Nat := #[47, 77, 103, 105, 141, 167, 169, 197, 225, 254, 285, 302,
  311, 313, 332, 341, 358, 360, 369, 396, 405, 422, 424, 433, 452, 475, 480]
def layer5 : Array Nat := #[511]

def layerMasks (r : Nat) : Array Nat :=
  match r with
  | 0 => layer0
  | 1 => layer1
  | 2 => layer2
  | 3 => layer3
  | 4 => layer4
  | 5 => layer5
  | _ => #[]

def layerMask (r index : Nat) : Nat := (layerMasks r)[index]!

def coverEntry (level row col : Nat) : Bool :=
  isSubset (layerMask (level - 1) row) (layerMask level col)

def coverDiff (level row col : Nat) : Nat :=
  layerMask level col ^^^ layerMask (level - 1) row

def atomEntry (level atom row col : Nat) : ℚ :=
  if coverEntry level row col && (coverDiff level row col).testBit atom then 1 else 0

def radialEntry (level row col : Nat) : ℚ :=
  if coverEntry level row col then
    ((level * popcount9 (coverDiff level row col) : Nat) : ℚ) /
      ((9 - popcount9 (layerMask (level - 1) row) : Nat) : ℚ)
  else 0

def generatorEntry (includeD : Bool) (level generator row col : Nat) : ℚ :=
  if generator < 9 then atomEntry level generator row col
  else if includeD && generator = 9 then radialEntry level row col
  else 0

def sourceCandidate {previousRank middle rows cols : Nat}
    (includeD : Bool) (level : Nat) (hprevious : 0 < previousRank)
    (previousBasis : Fin previousRank → Fin middle → ℚ)
    (column : Fin cols) (row : Fin rows) : ℚ :=
  let generator := column.val / previousRank
  let basisIndex : Fin previousRank :=
    ⟨column.val % previousRank, Nat.mod_lt _ hprevious⟩
  ∑ middleIndex : Fin middle,
    generatorEntry includeD level generator row.val middleIndex.val *
      previousBasis basisIndex middleIndex

theorem layer_sizes :
    (layerMasks 0).size = 1 ∧ (layerMasks 1).size = 9 ∧
    (layerMasks 2).size = 32 ∧ (layerMasks 3).size = 49 ∧
    (layerMasks 4).size = 27 ∧ (layerMasks 5).size = 1 := by
  native_decide

theorem layer_masks_source_binding :
    layer0 = computedLayerMasks 0 ∧ layer1 = computedLayerMasks 1 ∧
    layer2 = computedLayerMasks 2 ∧ layer3 = computedLayerMasks 3 ∧
    layer4 = computedLayerMasks 4 ∧ layer5 = computedLayerMasks 5 := by
  native_decide

#print axioms layer_sizes
#print axioms layer_masks_source_binding

end Epoch.HBeta.Radial
