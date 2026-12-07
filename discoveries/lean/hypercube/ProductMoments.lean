/- Product distribution on the cube and its first two moments. -/
import CubeMoments

namespace Epoch.Hypercube
open scoped BigOperators

def productCubeWeight {d : ℕ} (m0 m1 : Fin d → ℝ) (v : Cube d) : ℝ :=
  ∏ i, if v i then m1 i else m0 i

theorem product_cube_total {d : ℕ} (m0 m1 : Fin d → ℝ) :
    (∑ v : Cube d, productCubeWeight m0 m1 v) = ∏ i, (m0 i + m1 i) := by
  classical
  calc
    _ = ∏ i, ∑ b : Bool, (if b then m1 i else m0 i) :=
      (Fintype.prod_sum (fun i (b : Bool) => if b then m1 i else m0 i)).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Fintype.sum_bool]
      simp [add_comm]

theorem product_cube_nonnegative {d : ℕ} (m0 m1 : Fin d → ℝ)
    (h0 : ∀ i, 0 ≤ m0 i) (h1 : ∀ i, 0 ≤ m1 i) (v : Cube d) :
    0 ≤ productCubeWeight m0 m1 v := by
  unfold productCubeWeight
  exact Finset.prod_nonneg (fun i _ => by split <;> simp_all)

theorem product_cube_positive {d : ℕ} (m0 m1 : Fin d → ℝ)
    (h0 : ∀ i, 0 < m0 i) (h1 : ∀ i, 0 < m1 i) (v : Cube d) :
    0 < productCubeWeight m0 m1 v := by
  unfold productCubeWeight
  exact Finset.prod_pos (fun i _ => by split <;> simp_all)

theorem product_cube_mean {d : ℕ} (m0 m1 : Fin d → ℝ)
    (hunit : ∀ i, m0 i + m1 i = 1) (i : Fin d) :
    (∑ v : Cube d, productCubeWeight m0 m1 v * cubeReal v i) = m1 i := by
  classical
  have hrewrite : ∀ v : Cube d,
      productCubeWeight m0 m1 v * cubeReal v i =
        ∏ j, (if v j then m1 j else m0 j) *
          (if j=i then (if v j then 1 else 0) else 1) := by
    intro v
    rw [Finset.prod_mul_distrib]
    cases h : v i <;> simp [productCubeWeight,cubeReal,h]
  simp_rw [hrewrite]
  calc
    _ = ∏ j, ∑ b : Bool, (if b then m1 j else m0 j) *
        (if j=i then (if b then 1 else 0) else 1) :=
      (Fintype.prod_sum (fun j (b : Bool) => (if b then m1 j else m0 j) *
        (if j=i then (if b then 1 else 0) else 1))).symm
    _ = _ := by
      rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i)]
      simp only [Fintype.sum_bool]
      have hrest : ∏ x ∈ Finset.univ \ {i},
          (m1 x + if x=i then 0 else m0 x) = 1 := by
        apply Finset.prod_eq_one
        intro x hx
        have hxi : x ≠ i := by simpa using hx
        simpa [hxi,add_comm] using hunit x
      simp only [if_true, if_false, mul_one, mul_zero,
        add_zero]
      simpa [hrest]

theorem product_cube_cross {d : ℕ} (m0 m1 : Fin d → ℝ)
    (hunit : ∀ i, m0 i + m1 i = 1) (i j : Fin d) (hij : i ≠ j) :
    (∑ v : Cube d, productCubeWeight m0 m1 v * cubeReal v i * cubeReal v j) =
      m1 i * m1 j := by
  classical
  have hrewrite : ∀ v : Cube d,
      productCubeWeight m0 m1 v * cubeReal v i * cubeReal v j =
        ∏ k, (if v k then m1 k else m0 k) *
          (if k=i then (if v k then 1 else 0) else 1) *
          (if k=j then (if v k then 1 else 0) else 1) := by
    intro v
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    cases hi : v i <;> cases hj : v j <;>
      simp [productCubeWeight,cubeReal,hi,hj,hij,hij.symm]
  simp_rw [hrewrite]
  calc
    _ = ∏ k, ∑ b : Bool, (if b then m1 k else m0 k) *
        (if k=i then (if b then 1 else 0) else 1) *
        (if k=j then (if b then 1 else 0) else 1) :=
      (Fintype.prod_sum (fun k (b : Bool) => (if b then m1 k else m0 k) *
        (if k=i then (if b then 1 else 0) else 1) *
        (if k=j then (if b then 1 else 0) else 1))).symm
    _ = _ := by
      rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i)]
      simp only [Fintype.sum_bool]
      rw [Finset.prod_eq_mul_prod_diff_singleton
        (show j ∈ Finset.univ \ {i} by simp [hij.symm])]
      have hrest : ∏ x ∈ (Finset.univ \ {i}) \ {j},
          (m1 x + if x=j then 0 else if x=i then 0 else m0 x) = 1 := by
        apply Finset.prod_eq_one
        intro x hx
        have hxi : x ≠ i := by simp_all
        have hxj : x ≠ j := by simp_all
        simpa [hxi,hxj,add_comm] using hunit x
      simp only [if_true, if_false, mul_one, mul_zero,
        add_zero]
      simpa [hij,hij.symm,hrest]

#print axioms product_cube_total
#print axioms product_cube_mean
#print axioms product_cube_cross
end Epoch.Hypercube
