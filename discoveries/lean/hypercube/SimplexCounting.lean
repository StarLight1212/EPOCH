/- Global counting; affine-volume convention remains. -/
import SimplexEnumeration
namespace Epoch.Hypercube
open scoped BigOperators

abbrev EnumeratedCubeSimplex (d : ℕ) := Σ S : CubeSimplex d, (Unit ⊕ Fin d) ≃ S.val
abbrev InjectiveCubeSample (d : ℕ) := {f : (Unit ⊕ Fin d) → Cube d // Function.Injective f}

def enumerationToSample {d : ℕ} (a : EnumeratedCubeSimplex d) : InjectiveCubeSample d :=
  ⟨fun i => (a.2 i).val, Subtype.val_injective.comp a.2.injective⟩

theorem enumerationToSample_injective {d : ℕ} : Function.Injective (enumerationToSample (d := d)) := by
  classical
  rintro ⟨S,e⟩ ⟨T,f⟩ h
  have hfun : ∀ i, (e i).val = (f i).val := fun i => congrArg (fun a => a.val i) h
  have hST : S = T := by
    apply Subtype.ext
    ext v
    constructor
    · intro hv
      obtain ⟨i, hi⟩ := e.surjective ⟨v,hv⟩
      have he : (e i).val = v := congrArg Subtype.val hi
      have hf : (f i).val = v := (hfun i).symm.trans he
      exact hf ▸ (f i).property
    · intro hv
      obtain ⟨i, hi⟩ := f.surjective ⟨v,hv⟩
      have hf : (f i).val = v := congrArg Subtype.val hi
      have he : (e i).val = v := (hfun i).trans hf
      exact he ▸ (e i).property
  subst T
  congr 1
  apply Equiv.ext
  intro i
  exact Subtype.ext (hfun i)

theorem enumerationToSample_surjective {d : ℕ} : Function.Surjective (enumerationToSample (d := d)) := by
  classical
  intro f
  let S : CubeSimplex d := ⟨Finset.univ.image f.val, by
    rw [Finset.card_image_of_injective _ f.property]
    simp [Nat.add_comm]⟩
  let g : (Unit ⊕ Fin d) → S.val := fun i => ⟨f.val i, by simp [S]⟩
  have hg : Function.Bijective g := by
    constructor
    · intro i j h
      exact f.property (congrArg Subtype.val h)
    · intro v
      have hv : v.val ∈ Finset.univ.image f.val := v.property
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
      exact ⟨i, Subtype.ext hi⟩
  let e := Equiv.ofBijective g hg
  refine ⟨⟨S,e⟩, ?_⟩
  apply Subtype.ext
  rfl

noncomputable def enumerationSampleEquiv (d : ℕ) : EnumeratedCubeSimplex d ≃ InjectiveCubeSample d :=
  Equiv.ofBijective enumerationToSample ⟨enumerationToSample_injective, enumerationToSample_surjective⟩

noncomputable def unorderedCubeSum {d : ℕ} (w : Cube d → ℝ) : ℝ :=
  ∑ S : CubeSimplex d, simplexContribution w S

theorem ordered_sum_eq_factorial_unordered {d : ℕ} (w : Cube d → ℝ) :
    orderedCubeSum w = (Nat.factorial (d+1) : ℝ) * unorderedCubeSum w := by
  classical
  have hz : (∑ f : {f : (Unit ⊕ Fin d) → Cube d // ¬Function.Injective f}, orderedCubeTerm w f.val) = 0 := by
    apply Finset.sum_eq_zero
    intro f _
    have hf := f.property
    unfold Function.Injective at hf
    push_neg at hf
    obtain ⟨i,j,heq,hne⟩ := hf
    exact repeated_sample_term_zero w f.val hne heq
  have hi : orderedCubeSum w = ∑ f : InjectiveCubeSample d, orderedCubeTerm w f.val := by
    have h := Fintype.sum_subtype_add_sum_subtype
      (fun f : (Unit ⊕ Fin d) → Cube d => Function.Injective f) (orderedCubeTerm w)
    rw [hz, add_zero] at h
    exact h.symm
  rw [hi]
  have he := Fintype.sum_equiv (enumerationSampleEquiv d)
    (fun a => orderedCubeTerm w (fun i => (a.2 i).val))
    (fun f => orderedCubeTerm w f.val) (by intro a; rfl)
  rw [← he, Fintype.sum_sigma]
  simp_rw [simplex_enumeration_sum]
  rw [← Finset.mul_sum]
  rfl

theorem homogeneous_unordered_cube_bound {d : ℕ} (hd : 1 ≤ d)
    (w : Cube d → ℝ) (hw : ∀ v, 0 ≤ w v) :
    unorderedCubeSum w * (∑ v, w v)^(d-1) ≤ facetProduct w := by
  classical
  have h := homogeneous_ordered_cube_bound hd w hw
  rw [ordered_sum_eq_factorial_unordered] at h
  have hf : (0 : ℝ) < (Nat.factorial (d+1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (d+1)
  apply (mul_le_mul_left hf).mp
  simpa only [mul_assoc] using h

#print axioms enumerationToSample_injective
#print axioms enumerationToSample_surjective
#print axioms ordered_sum_eq_factorial_unordered
#print axioms homogeneous_unordered_cube_bound
end Epoch.Hypercube
