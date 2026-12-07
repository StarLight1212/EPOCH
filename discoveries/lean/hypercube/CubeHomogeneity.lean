/- Homogeneous ordered inequality. The source's unordered polynomial remains separate. -/
import CubeMoments

namespace Epoch.Hypercube

open scoped BigOperators

def orderedCubeSum {d : ℕ} (w : Cube d → ℝ) : ℝ :=
  ∑ f : (Unit ⊕ Fin d) → Cube d, (∏ i, w (f i)) * |((integerSampleMatrix f).det : ℝ)|

def facetProduct {d : ℕ} (w : Cube d → ℝ) : ℝ :=
  ∏ i, facetZero w i * facetOne w i

theorem ordered_cube_scale {d : ℕ} (c : ℝ) (w : Cube d → ℝ) :
    orderedCubeSum (fun v => c * w v) = c ^ (d+1) * orderedCubeSum w := by
  classical
  unfold orderedCubeSum
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Nat.add_comm 1 d]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  ring

theorem facet_zero_scale {d : ℕ} (c : ℝ) (w : Cube d → ℝ) (i : Fin d) :
    facetZero (fun v => c * w v) i = c * facetZero w i := by
  classical
  unfold facetZero
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  cases h : v i <;> simp [h]

theorem facet_one_scale {d : ℕ} (c : ℝ) (w : Cube d → ℝ) (i : Fin d) :
    facetOne (fun v => c * w v) i = c * facetOne w i := by
  classical
  unfold facetOne
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  cases h : v i <;> simp [h]

theorem facet_product_scale {d : ℕ} (c : ℝ) (w : Cube d → ℝ) :
    facetProduct (fun v => c * w v) = c ^ (2*d) * facetProduct w := by
  classical
  unfold facetProduct
  simp_rw [facet_zero_scale, facet_one_scale]
  calc
    _ = ∏ i, c^2 * (facetZero w i * facetOne w i) := by
      apply Finset.prod_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp [pow_mul]

theorem homogeneous_ordered_cube_bound {d : ℕ} (hd : 1 ≤ d)
    (w : Cube d → ℝ) (hw : ∀ v, 0 ≤ w v) :
    orderedCubeSum w * (∑ v, w v) ^ (d - 1) ≤
      (Nat.factorial (d+1) : ℝ) * facetProduct w := by
  classical
  let T := ∑ v, w v
  have hTnonneg : 0 ≤ T := Finset.sum_nonneg (fun v _ => hw v)
  by_cases hzero : T = 0
  · have hweights : w = fun _ => 0 := by
      funext v
      have hle : w v ≤ T := Finset.single_le_sum (fun u _ => hw u) (Finset.mem_univ v)
      apply le_antisymm
      · simpa [hzero] using hle
      · exact hw v
    rw [hweights]
    simp [orderedCubeSum, facetProduct, facetZero, facetOne]
    positivity
  · have hT : 0 < T := lt_of_le_of_ne hTnonneg (Ne.symm hzero)
    let p : Cube d → ℝ := fun v => w v / T
    have hp : ∀ v, 0 ≤ p v := fun v => div_nonneg (hw v) hTnonneg
    have hsum : ∑ v, p v = 1 := by
      dsimp [p]
      rw [← Finset.sum_div]
      exact div_self hzero
    have hreconstruct : w = fun v => T * p v := by
      funext v
      dsimp [p]
      field_simp
    have hL : orderedCubeSum w = T^(d+1) * orderedCubeSum p := by
      rw [hreconstruct, ordered_cube_scale]
    have hF : facetProduct w = T^(2*d) * facetProduct p := by
      rw [hreconstruct, facet_product_scale]
    have hbound : orderedCubeSum p ≤ (Nat.factorial (d+1) : ℝ) * facetProduct p :=
      normalized_ordered_cube_bound p hp hsum
    have hscaled := mul_le_mul_of_nonneg_left hbound (pow_nonneg hTnonneg (2*d))
    have hpow : T^(d+1) * T^(d-1) = T^(2*d) := by
      rw [← pow_add]
      congr 1
      omega
    change orderedCubeSum w * T^(d-1) ≤ (Nat.factorial (d+1) : ℝ) * facetProduct w
    rw [hL, hF]
    calc
      _ = (T^(d+1) * T^(d-1)) * orderedCubeSum p := by ring
      _ = T^(2*d) * orderedCubeSum p := by rw [hpow]
      _ ≤ T^(2*d) * ((Nat.factorial (d+1) : ℝ) * facetProduct p) := hscaled
      _ = _ := by ring

#print axioms ordered_cube_scale
#print axioms facet_product_scale
#print axioms homogeneous_ordered_cube_bound

end Epoch.Hypercube
