/- Reverse equality implication with explicit nonzero-vector hypotheses. -/
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace Epoch.Hypercube
open scoped BigOperators RealInnerProductSpace

theorem volume_equality_forces_orthogonal {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fact (Module.finrank ℝ E = d)]
    (o : Orientation ℝ E (Fin d)) (v : Fin d → E) (hv : ∀ i, v i ≠ 0)
    (heq : |o.volumeForm v| = ∏ i, ‖v i‖) :
    Pairwise (fun i j => ⟪v i, v j⟫ = 0) := by
  classical
  have hdim : Module.finrank ℝ E = Fintype.card (Fin d) := by simpa using (Fact.out : Module.finrank ℝ E = d)
  let b := gramSchmidtOrthonormalBasis hdim v
  have hd : b.toBasis.det v = ∏ i, ⟪b i, v i⟫ := gramSchmidtOrthonormalBasis_det hdim v
  have hprod : (∏ i, |⟪b i, v i⟫|) = ∏ i, ‖v i‖ := by
    rw [← Finset.abs_prod, ← hd, ← o.volumeForm_robust' b]
    exact heq
  have hle : ∀ i, |⟪b i, v i⟫| ≤ ‖v i‖ := by
    intro i
    simpa [b.orthonormal.1 i] using abs_real_inner_le_norm (b i) (v i)
  have hpositive : 0 < ∏ i, |⟪b i, v i⟫| := by
    rw [hprod]
    exact Finset.prod_pos (fun i _ => norm_pos_iff.mpr (hv i))
  have hfpos : ∀ i, 0 < |⟪b i, v i⟫| := by
    intro i
    have hn := Finset.prod_ne_zero_iff.mp (ne_of_gt hpositive) i (Finset.mem_univ i)
    exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm hn)
  have each : ∀ i, |⟪b i, v i⟫| = ‖v i‖ := by
    intro i
    by_contra hne
    have hlt := Finset.prod_lt_prod (fun j _ => hfpos j) (fun j _ => hle j)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hne⟩
    exact (ne_of_lt hlt) hprod
  have hmultiple : ∀ i, ∃ r : ℝ, v i = r • b i := by
    intro i
    have hb : b i ≠ 0 := by
      intro hz
      have hn := b.orthonormal.1 i
      simp [hz] at hn
    have hc : ‖⟪b i, v i⟫‖ = ‖b i‖ * ‖v i‖ := by
      simpa [Real.norm_eq_abs, b.orthonormal.1 i] using each i
    obtain ⟨r, _, hr⟩ := (norm_inner_eq_norm_iff hb (hv i)).mp hc
    exact ⟨r,hr⟩
  intro i j hij
  obtain ⟨a,ha⟩ := hmultiple i
  obtain ⟨c,hc⟩ := hmultiple j
  simp [ha, hc, inner_smul_left, inner_smul_right, b.orthonormal.2 hij]

#print axioms volume_equality_forces_orthogonal

theorem psd_hadamard_equality_diagonal {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosSemidef)
    (hdiag : ∀ i, 0 < A i i) (heq : A.det = ∏ i, A i i) :
    ∀ i j, i ≠ j → A i j = 0 := by
  classical
  obtain ⟨B,rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hA
  let v : Fin d → EuclideanSpace ℝ (Fin d) :=
    fun i => (WithLp.equiv 2 _).symm (fun j => B j i)
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d) := ⟨by simp⟩
  have hnorm (i : Fin d) : ‖v i‖^2 = (B.conjTranspose * B) i i := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg _))]
    simp [v, Matrix.mul_apply, Matrix.conjTranspose_apply, Real.norm_eq_abs, sq_abs, pow_two]
  have hv : ∀ i, v i ≠ 0 := by
    intro i hz
    have h : 0 < ‖v i‖^2 := by rw [hnorm]; exact hdiag i
    simp [hz] at h
  have hs : B.det^2 = (∏ i, ‖v i‖)^2 := by
    calc
      _ = (B.conjTranspose * B).det := by
        rw [Matrix.det_mul, Matrix.det_conjTranspose]
        simp [star_trivial, pow_two]
      _ = ∏ i, (B.conjTranspose * B) i i := heq
      _ = ∏ i, ‖v i‖^2 := by
        apply Finset.prod_congr rfl
        intro i _
        exact (hnorm i).symm
      _ = _ := by rw [Finset.prod_pow]
  have habs : |B.det| = ∏ i, ‖v i‖ := by
    have hn : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg (fun i _ => norm_nonneg _)
    nlinarith [sq_abs B.det, abs_nonneg B.det]
  have hm : b.toBasis.toMatrix v = B := by ext i j; rfl
  have hvol : |b.toBasis.orientation.volumeForm v| = ∏ i, ‖v i‖ := by
    rw [Orientation.volumeForm_robust' _ b, Basis.det_apply, hm]
    exact habs
  have horth := volume_equality_forces_orthogonal b.toBasis.orientation v hv hvol
  intro i j hij
  have h := horth hij
  simpa [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply,
    Matrix.conjTranspose_apply, mul_comm] using h

#print axioms psd_hadamard_equality_diagonal
end Epoch.Hypercube
