/- Finite pushforward identities for grouping repeated generator columns. -/
import PairNormalization

namespace Epoch.Hypercube

open scoped BigOperators

def pushforwardWeight {α β : Type*} [Fintype α] [DecidableEq β]
    (v : α → β) (w : α → ℝ) (b : β) : ℝ :=
  ∑ a, if v a = b then w a else 0

theorem sum_pushforwardWeight {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    (v : α → β) (w : α → ℝ) :
    ∑ b, pushforwardWeight v w b = ∑ a, w a := by
  classical
  unfold pushforwardWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp

theorem pushforward_bilinear_kernel {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    (v : α → β) (w : α → ℝ) (K : β → β → ℝ) :
    ∑ i, ∑ j, pushforwardWeight v w i * pushforwardWeight v w j * K i j =
      ∑ a, ∑ b, w a * w b * K (v a) (v b) := by
  classical
  let F : β → β → α → α → ℝ := fun i j a b =>
    (if v a = i then w a else 0) * (if v b = j then w b else 0) * K i j
  calc
    _ = ∑ i, ∑ j, ∑ a, ∑ b, F i j a b := by
      unfold pushforwardWeight F
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i, ∑ a, ∑ j, ∑ b, F i j a b := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ a, ∑ i, ∑ j, ∑ b, F i j a b := by
      rw [Finset.sum_comm]
    _ = ∑ a, ∑ i, ∑ b, ∑ j, F i j a b := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ a, ∑ b, ∑ i, ∑ j, F i j a b := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp [F]

theorem orderedPairEnergy_pushforward {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    (v : α → β) (w : α → ℝ) (y : β → ℝ) :
    (∑ i, ∑ j, pushforwardWeight v w i * pushforwardWeight v w j * |y i - y j|) =
      ∑ a, ∑ b, w a * w b * |y (v a) - y (v b)| := by
  exact pushforward_bilinear_kernel v w (fun i j => |y i - y j|)

#print axioms sum_pushforwardWeight
#print axioms pushforward_bilinear_kernel
#print axioms orderedPairEnergy_pushforward

end Epoch.Hypercube
