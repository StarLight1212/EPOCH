/- Final normalized d>=3 contradiction from the integer two-level separator. -/
import TwoLevelSeparator
import EqualityStructure
import ProductMoments
import QuadraticExpectation

namespace Epoch.Hypercube
open scoped BigOperators

def separatorConstant {d : ℕ} (D : ℤ) (c : Fin d → ℤ) (z : Cube d) : ℝ :=
  if 0 < D then -(integerDot c (fun j => cubeInteger z j) : ℤ) - D
  else D + integerDot c (fun j => cubeInteger z j)

def separatorCoefficients {d : ℕ} (D : ℤ) (c : Fin d → ℤ) : Fin d → ℝ :=
  if 0 < D then fun j => (c j : ℝ) else fun j => -(c j : ℝ)

theorem separator_affine_eq_level {d : ℕ} (D : ℤ) (c : Fin d → ℤ)
    (z v : Cube d) :
    affineValue (separatorConstant D c z) (separatorCoefficients D c) v =
      (orientedLevel D c (supportDisplacement z v) : ℤ) := by
  classical
  have hdot (u : Cube d) :
      ((integerDot c (fun j => cubeInteger u j) : ℤ) : ℝ) =
        ∑ j, (c j : ℝ)*cubeReal u j := by
    simp [integerDot,cubeInteger,cubeReal,Int.cast_sum,Int.cast_mul,mul_comm]
  have hdisp : ((integerDot c (supportDisplacement z v) : ℤ) : ℝ) =
      (∑ j, (c j : ℝ)*cubeReal v j) - ∑ j, (c j : ℝ)*cubeReal z j := by
    unfold integerDot supportDisplacement
    push_cast
    calc
      _ = ∑ j, ((cubeInteger v j : ℝ) * (c j : ℝ) -
          (cubeInteger z j : ℝ) * (c j : ℝ)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = (∑ j, (cubeInteger v j : ℝ)*(c j : ℝ)) -
          ∑ j, (cubeInteger z j : ℝ)*(c j : ℝ) := Finset.sum_sub_distrib
      _ = _ := by
        congr 1
        · apply Finset.sum_congr rfl
          intro j _
          cases h : v j <;> simp [cubeInteger,cubeReal,h,mul_comm]
        · apply Finset.sum_congr rfl
          intro j _
          cases h : z j <;> simp [cubeInteger,cubeReal,h,mul_comm]
  by_cases hD : 0 < D
  · simp only [separatorConstant,separatorCoefficients,hD,if_pos,affineValue,orientedLevel,
      Int.cast_sub,Int.cast_neg]
    rw [hdot,hdisp]
    ring
  · simp only [separatorConstant,separatorCoefficients,hD,if_false,affineValue,orientedLevel,
      Int.cast_sub,Int.cast_add,Int.cast_neg,Finset.sum_neg_distrib]
    rw [hdot,hdisp]
    have hs : (∑ x, -(c x : ℝ) * cubeReal v x) =
        -(∑ x, (c x : ℝ)*cubeReal v x) := by
      calc
        _ = ∑ x, -((c x : ℝ)*cubeReal v x) := by
          apply Finset.sum_congr rfl
          intro x _
          ring
        _ = _ := Finset.sum_neg_distrib
    rw [hs]
    ring

theorem integer_consecutive_nonnegative (n : ℤ) : 0 ≤ n*(n-1) := by
  by_cases h : n ≤ 0
  · nlinarith
  · have : 1 ≤ n := by omega
    nlinarith

theorem integer_negative_consecutive_positive (n : ℤ) (h : n < 0) : 0 < n*(n-1) := by
  nlinarith

theorem no_normalized_nondegenerate_equality (k : ℕ) (p : Cube (3+k) → ℝ)
    (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v, p v = 1)
    (hfacets : ∀ i, 0 < facetZero p i ∧ 0 < facetOne p i) :
    simplexPolynomial p ≠ facetProduct p := by
  classical
  intro heq
  obtain ⟨z,hz,D,c,hD,hlevels,hzlevel⟩ :=
    nondegenerate_two_level_separator k p hp hsum heq hfacets
  let b := separatorConstant D c z
  let coeff := separatorCoefficients D c
  let q := productCubeWeight (fun i => facetZero p i) (fun i => facetOne p i)
  have hunit : ∀ i, facetZero p i + facetOne p i = 1 := by
    intro i
    rw [facet_mass_sum,hsum]
  have hqtotal : (∑ v, q v) = 1 := by
    unfold q
    rw [product_cube_total]
    simp [hunit]
  have hqpos : ∀ v, 0 < q v := by
    intro v
    exact product_cube_positive _ _ (fun i => (hfacets i).1)
      (fun i => (hfacets i).2) v
  have hfirst : ∀ i, (∑ v, p v*cubeReal v i) = ∑ v, q v*cubeReal v i := by
    intro i
    have hq := product_cube_mean (fun i => facetZero p i) (fun i => facetOne p i) hunit i
    change weightedMean p cubeReal i = ∑ v, q v*cubeReal v i
    exact (cube_mean p i).trans hq.symm
  have hsecond : ∀ i j, (∑ v, p v*cubeReal v i*cubeReal v j) =
      ∑ v, q v*cubeReal v i*cubeReal v j := by
    intro i j
    by_cases hij : i=j
    · subst j
      calc
        _ = ∑ v, p v*cubeReal v i := by
          apply Finset.sum_congr rfl
          intro v _
          cases h : v i <;> simp [cubeReal,h]
        _ = ∑ v, q v*cubeReal v i := hfirst i
        _ = _ := by
          apply Finset.sum_congr rfl
          intro v _
          cases h : v i <;> simp [cubeReal,h]
    · have hpij := equality_cross_moments_factorize p hp hsum heq hfacets i j hij
      change (∑ v, p v*cubeReal v i*cubeReal v j) = _ at hpij
      rw [hpij,cube_mean,cube_mean,product_cube_cross _ _ hunit i j hij]
  have hexpect := affine_quadratic_expectation_eq_of_moments p q b coeff
    (hsum.trans hqtotal.symm) hfirst hsecond
  have hpzero : (∑ v, p v*affineQuadratic b coeff v) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : p v = 0
    · simp [hv]
    · have hvpos : 0 < p v := lt_of_le_of_ne (hp v) (Ne.symm hv)
      have hlevel := hlevels v hvpos
      have hcast := separator_affine_eq_level D c z v
      change affineValue b coeff v = (orientedLevel D c (supportDisplacement z v) : ℤ) at hcast
      unfold affineQuadratic
      rw [hcast]
      rcases hlevel with hlevel | hlevel <;> rw [hlevel] <;> norm_num
  have hqnonneg : ∀ v, 0 ≤ q v*affineQuadratic b coeff v := by
    intro v
    apply mul_nonneg (le_of_lt (hqpos v))
    have hcast := separator_affine_eq_level D c z v
    change affineValue b coeff v = (orientedLevel D c (supportDisplacement z v) : ℤ) at hcast
    unfold affineQuadratic
    rw [hcast]
    exact_mod_cast integer_consecutive_nonnegative (orientedLevel D c (supportDisplacement z v))
  have hqz : 0 < q z*affineQuadratic b coeff z := by
    apply mul_pos (hqpos z)
    have hcast := separator_affine_eq_level D c z z
    change affineValue b coeff z = (orientedLevel D c (supportDisplacement z z) : ℤ) at hcast
    unfold affineQuadratic
    rw [hcast]
    exact_mod_cast integer_negative_consecutive_positive
      (orientedLevel D c (supportDisplacement z z)) hzlevel
  have hqsum : 0 < ∑ v, q v*affineQuadratic b coeff v := by
    have hle : q z*affineQuadratic b coeff z ≤ ∑ v, q v*affineQuadratic b coeff v :=
      Finset.single_le_sum (fun v _ => hqnonneg v) (Finset.mem_univ z)
    exact lt_of_lt_of_le hqz hle
  rw [hpzero] at hexpect
  exact (ne_of_gt hqsum) hexpect.symm

#print axioms separator_affine_eq_level
#print axioms no_normalized_nondegenerate_equality
end Epoch.Hypercube
