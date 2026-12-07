/- Algebraic kernel and frozen arithmetic for Hyperfactor/AES sharing. -/
import Mathlib.Data.Bool.Basic

namespace Epoch.Hyperfactor

theorem xor_and_right (a b h : Bool) :
    xor (a && h) (b && h) = ((xor a b) && h) := by
  cases a <;> cases b <;> cases h <;> decide

theorem xor_and_left (h a b : Bool) :
    xor (h && a) (h && b) = (h && xor a b) := by
  cases h <;> cases a <;> cases b <;> decide

theorem shared_factor_multioutput (h : Bool) (left right : Fin n → Bool) :
    (fun i => xor (left i && h) (right i && h)) =
      (fun i => (xor (left i) (right i)) && h) := by
  funext i
  exact xor_and_right (left i) (right i) h

theorem frozen_aggregate_improvement : 66045 < 71673 := by decide
theorem frozen_aes_improvement : 10696 < 25886 := by decide
theorem frozen_matched_pyzx_improvement : 9234 < 10746 := by decide
theorem frozen_aes_savings : 25886 - 10696 = 15190 := by decide
theorem frozen_matched_pyzx_savings : 10746 - 9234 = 1512 := by decide

#print axioms xor_and_right
#print axioms xor_and_left
#print axioms shared_factor_multioutput
#print axioms frozen_aes_savings

end Epoch.Hyperfactor
