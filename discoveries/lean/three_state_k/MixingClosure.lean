/- The constant-kernel mixing closure used by the complete three-state K theorem. -/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Epoch.ThreeStateK

def mixedK (lambda boundaryK trace8 trace4sq trace6 : ℝ) : ℝ :=
  lambda ^ 9 * boundaryK +
  (1 - lambda) * lambda ^ 8 * (15 * trace8 + 16 * trace4sq) +
  252 * (lambda ^ 6 - lambda ^ 9) * trace6

theorem lambda_six_sub_nine_nonnegative (lambda : ℝ)
    (lower : 0 ≤ lambda) (upper : lambda ≤ 1) :
    0 ≤ lambda ^ 6 - lambda ^ 9 := by
  have cube_le : lambda ^ 3 ≤ 1 := pow_le_one₀ lower upper
  have sixth_nonnegative : 0 ≤ lambda ^ 6 := by positivity
  rw [show lambda ^ 9 = lambda ^ 6 * lambda ^ 3 by ring]
  nlinarith

theorem mixedK_nonnegative (lambda boundaryK trace8 trace4sq trace6 : ℝ)
    (lambda_lower : 0 ≤ lambda) (lambda_upper : lambda ≤ 1)
    (boundary_nonnegative : 0 ≤ boundaryK)
    (trace8_nonnegative : 0 ≤ trace8)
    (trace4sq_nonnegative : 0 ≤ trace4sq)
    (trace6_nonnegative : 0 ≤ trace6) :
    0 ≤ mixedK lambda boundaryK trace8 trace4sq trace6 := by
  have one_minus : 0 ≤ 1 - lambda := by linarith
  have lambda8 : 0 ≤ lambda ^ 8 := by positivity
  have lambda9 : 0 ≤ lambda ^ 9 := by positivity
  have bracket : 0 ≤ 15 * trace8 + 16 * trace4sq := by positivity
  have tail := lambda_six_sub_nine_nonnegative lambda lambda_lower lambda_upper
  unfold mixedK
  positivity

theorem constant_endpoint (boundaryK trace8 trace4sq trace6 : ℝ) :
    mixedK 0 boundaryK trace8 trace4sq trace6 = 0 := by
  norm_num [mixedK]

theorem boundary_endpoint (boundaryK trace8 trace4sq trace6 : ℝ) :
    mixedK 1 boundaryK trace8 trace4sq trace6 = boundaryK := by
  norm_num [mixedK]

#print axioms lambda_six_sub_nine_nonnegative
#print axioms mixedK_nonnegative
#print axioms constant_endpoint
#print axioms boundary_endpoint

end Epoch.ThreeStateK
