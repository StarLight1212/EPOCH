/- Each explicit braid layer is exactly a coordinatewise real box image of cube labels. -/
import UnorderedBraidAffinity

namespace Epoch.Hypercube

def braidLayerLo {m d : ℕ} (y : Fin d → Fin (m + 1) → ℝ)
    (sigma : Fin d → Equiv.Perm (Fin (m + 1))) (q : Fin d) : ℝ :=
  braidSequence (y q) (sigma q) 0

def braidLayerHi {m d : ℕ} (y : Fin d → Fin (m + 1) → ℝ)
    (sigma : Fin d → Equiv.Perm (Fin (m + 1)))
    (choice : Fin d → Fin m) (q : Fin d) : ℝ :=
  braidLayerLo y sigma q + (m : ℝ) *
    (braidSequence (y q) (sigma q) ((choice q).val + 1) -
      braidSequence (y q) (sigma q) (choice q).val)

def braidLayerVertex {m d : ℕ}
    (sigma : Fin d → Equiv.Perm (Fin (m + 1)))
    (choice : Fin d → Fin m) (a : Fin (m + 1)) : Cube d :=
  fun q => decide ((choice q).val < ((sigma q).symm a).val)

def braidLayerPoint {m d : ℕ} (y : Fin d → Fin (m + 1) → ℝ)
    (sigma : Fin d → Equiv.Perm (Fin (m + 1)))
    (choice : Fin d → Fin m) (a : Fin (m + 1)) (q : Fin d) : ℝ :=
  permutedTwoLevelLayer (y q) (sigma q) (choice q).val a

theorem braidLayerPoint_eq_boxCoordinate {m d : ℕ}
    (y : Fin d → Fin (m + 1) → ℝ)
    (sigma : Fin d → Equiv.Perm (Fin (m + 1)))
    (choice : Fin d → Fin m) (a : Fin (m + 1)) (q : Fin d) :
    braidLayerPoint y sigma choice a q =
      boxCoordinate (braidLayerLo y sigma) (braidLayerHi y sigma choice)
        (braidLayerVertex sigma choice a) q := by
  by_cases h : (choice q).val < ((sigma q).symm a).val
  · simp [braidLayerPoint, permutedTwoLevelLayer, twoLevelLayer,
      braidLayerLo, braidLayerHi, boxCoordinate, braidLayerVertex, cubeReal, h]
  · simp [braidLayerPoint, permutedTwoLevelLayer, twoLevelLayer,
      braidLayerLo, braidLayerHi, boxCoordinate, braidLayerVertex, cubeReal, h]

#print axioms braidLayerPoint_eq_boxCoordinate

end Epoch.Hypercube
