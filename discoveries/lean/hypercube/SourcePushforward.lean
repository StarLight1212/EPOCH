/- Concrete repeated-column pushforward for the Hypercube determinant and facets. -/
import PushforwardProduct

namespace Epoch.Hypercube

open scoped BigOperators

def sourceOrderedDetSum {α : Type*} [Fintype α] {d : ℕ}
    (v : α → Cube d) (w : α → ℝ) : ℝ :=
  ∑ g : (Unit ⊕ Fin d) → α, (∏ i, w (g i)) *
    |((integerSampleMatrix (fun i => v (g i))).det : ℝ)|

def sourceFacetZero {α : Type*} [Fintype α] {d : ℕ}
    (v : α → Cube d) (w : α → ℝ) (i : Fin d) : ℝ :=
  ∑ a, if v a i then 0 else w a

def sourceFacetOne {α : Type*} [Fintype α] {d : ℕ}
    (v : α → Cube d) (w : α → ℝ) (i : Fin d) : ℝ :=
  ∑ a, if v a i then w a else 0

theorem pushforward_linear_kernel {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    (v : α → β) (w : α → ℝ) (K : β → ℝ) :
    ∑ b, pushforwardWeight v w b * K b = ∑ a, w a * K (v a) := by
  classical
  unfold pushforwardWeight
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp

theorem orderedCubeSum_pushforward {α : Type*} [Fintype α] {d : ℕ}
    (v : α → Cube d) (w : α → ℝ) :
    orderedCubeSum (pushforwardWeight v w) = sourceOrderedDetSum v w := by
  classical
  unfold orderedCubeSum sourceOrderedDetSum
  exact pushforward_augmented_determinant_sum v w
    (fun f => |((integerSampleMatrix f).det : ℝ)|)

theorem facetZero_pushforward {α : Type*} [Fintype α] {d : ℕ}
    (v : α → Cube d) (w : α → ℝ) (i : Fin d) :
    facetZero (pushforwardWeight v w) i = sourceFacetZero v w i := by
  have h := pushforward_linear_kernel v w (fun b => if b i then 0 else 1)
  simpa [facetZero, sourceFacetZero, mul_ite] using h

theorem facetOne_pushforward {α : Type*} [Fintype α] {d : ℕ}
    (v : α → Cube d) (w : α → ℝ) (i : Fin d) :
    facetOne (pushforwardWeight v w) i = sourceFacetOne v w i := by
  have h := pushforward_linear_kernel v w (fun b => if b i then 1 else 0)
  simpa [facetOne, sourceFacetOne, mul_ite] using h

theorem facetProduct_pushforward {α : Type*} [Fintype α] {d : ℕ}
    (v : α → Cube d) (w : α → ℝ) :
    facetProduct (pushforwardWeight v w) =
      ∏ i, sourceFacetZero v w i * sourceFacetOne v w i := by
  unfold facetProduct
  apply Finset.prod_congr rfl
  intro i _
  rw [facetZero_pushforward, facetOne_pushforward]

#print axioms orderedCubeSum_pushforward
#print axioms pushforward_linear_kernel
#print axioms facetZero_pushforward
#print axioms facetOne_pushforward
#print axioms facetProduct_pushforward

end Epoch.Hypercube
