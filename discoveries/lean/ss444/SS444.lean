/- Generated exact coordinate replay of the frozen ss444 rank-30 Hasse paths. -/
import Mathlib.Data.Nat.Bitwise
import Init.Tactics

namespace Epoch.SS444

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

abbrev JetPath := List (List Nat)

def paths : List JetPath := [[[0, 420, 256], [384, 98, 0], [65280, 1280, 0]], [[0, 114, 50], [80, 50, 0], [61680, 112, 0]], [[0, 114, 34], [48, 0, 0], [61680, 80, 0]], [[0, 0, 840], [520, 0, 0], [32768, 0, 0]], [[0, 0, 64], [586, 0, 0], [32896, 0, 0]], [[0, 9, 14], [269, 5, 0], [36873, 24583, 0]], [[0, 114, 0], [96, 0, 0], [61680, 0, 0]], [[2, 13, 7], [326, 105, 114], [8194, 53261, 53338]], [[0, 0, 416], [132, 0, 0], [65024, 0, 0]], [[2, 0, 0], [326, 0, 0], [8194, 0, 0]], [[0, 420, 0], [96, 0, 0], [65280, 512, 0]], [[0, 9, 0], [269, 0, 0], [36873, 0, 0]], [[0, 0, 739], [320, 0, 0], [53248, 0, 0]], [[0, 32, 4], [166, 0, 0], [8704, 272, 0]], [[0, 0, 256], [780, 0, 0], [34816, 0, 0]], [[32, 420, 256], [480, 166, 48], [8704, 56576, 55376]], [[0, 0, 112], [34, 0, 0], [61664, 0, 0]], [[0, 0, 4], [393, 0, 0], [16644, 0, 0]], [[0, 0, 98], [368, 0, 0], [53456, 0, 0]], [[0, 388, 0], [480, 6, 0], [56576, 0, 0]], [[0, 0, 66], [298, 0, 0], [37008, 0, 0]], [[0, 0, 839], [264, 0, 0], [36864, 0, 0]], [[0, 0, 8], [513, 0, 0], [32776, 0, 0]], [[0, 15, 5], [260, 98, 0], [61455, 8197, 0]], [[0, 13, 0], [326, 45, 0], [53261, 2, 0]], [[32, 0, 0], [480, 0, 0], [8704, 0, 0]], [[0, 0, 657], [64, 0, 0], [61440, 0, 0]], [[0, 15, 0], [66, 0, 0], [61455, 0, 0]], [[0, 2, 4], [303, 0, 0], [8194, 16404, 0]], [[0, 0, 260], [396, 0, 0], [39168, 0, 0]]]

def targetPositions : List Nat := [0, 17, 34, 51, 164, 176, 181, 198, 215, 225, 242, 259, 328, 345, 352, 362, 379, 401, 434, 451, 492, 509, 526, 528, 543, 577, 610, 627, 660, 709, 726, 743, 824, 836, 873, 885, 890, 907, 918, 935, 988, 1012, 1037, 1054, 1061, 1071, 1094, 1111, 1160, 1209, 1242, 1259, 1324, 1336, 1373, 1385, 1406, 1418, 1423, 1435, 1500, 1549, 1582, 1599]

def factorBit (term : JetPath) (mode jet coordinate : Nat) : Bool :=
  ((term.getD mode []).getD jet 0).testBit coordinate

def termCoefficient (term : JetPath) (degree position : Nat) : Bool :=
  let ai := position / 160
  let bj := (position % 160) / 16
  let ck := position % 16
  (List.range 3).foldl (fun total i =>
    (List.range 3).foldl (fun total j =>
      (List.range 3).foldl (fun total k =>
        if i + j + k == degree then
          xor total (factorBit term 0 i ai && factorBit term 1 j bj &&
            factorBit term 2 k ck)
        else total) total) total) false

def coefficientAt (degree position : Nat) : Bool :=
  paths.foldl (fun total term => xor total (termCoefficient term degree position)) false

def coefficient (degree : Nat) : List Bool :=
  (List.range 1600).map (coefficientAt degree)

def target : List Bool :=
  (List.range 1600).map (fun position => targetPositions.contains position)

theorem path_count : paths.length = 30 := by native_decide
theorem target_weight : target.count true = 64 := by native_decide
theorem coefficient_zero_vanishes : coefficient 0 = List.replicate 1600 false := by native_decide
theorem coefficient_one_vanishes : coefficient 1 = List.replicate 1600 false := by native_decide
theorem coefficient_two_is_ss444 : coefficient 2 = target := by native_decide

#print axioms path_count
#print axioms target_weight
#print axioms coefficient_zero_vanishes
#print axioms coefficient_one_vanishes
#print axioms coefficient_two_is_ss444

end Epoch.SS444
