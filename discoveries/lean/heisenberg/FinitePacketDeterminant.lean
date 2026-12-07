/- Finite matrix kernel used by the Heisenberg packet determinant formula. -/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Ring

namespace Epoch.Heisenberg

open Matrix Polynomial

variable {R : Type*} [CommRing R]
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem eval_charpolyRev_eq_det_one_sub (M : Matrix n n R) (t : R) :
    Polynomial.eval t M.charpolyRev = Matrix.det (1 - t • M) := by
  rw [Matrix.charpolyRev, Matrix.eval_det]
  congr 1
  ext i j
  simp [Matrix.one_apply, Matrix.smul_apply, mul_comm]

theorem finite_packet_determinant (M : Matrix n n R) (t c : R) (degree : Nat)
    (packet_charpoly : M.charpolyRev = 1 - C c * X ^ degree) :
    Matrix.det (1 - t • M) = 1 - c * t ^ degree := by
  rw [← eval_charpolyRev_eq_det_one_sub M t, packet_charpoly]
  simp

#print axioms eval_charpolyRev_eq_det_one_sub
#print axioms finite_packet_determinant

end Epoch.Heisenberg
