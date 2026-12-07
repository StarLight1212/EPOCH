/- Semantic soundness lemmas for the canonical reflected Median-of-23 checker. -/
import Median23Transfer
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Card

namespace Epoch.Median23

open Set

theorem filter_range_length_eq_card (predicate : Nat → Bool) (n : Nat) :
    (List.range n |>.filter predicate).length =
      (Finset.range n |>.filter fun value => predicate value = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, Finset.range_succ]
      by_cases h : predicate n = true
      · simp [Finset.filter_insert, h, Finset.not_mem_range_self, ih]
      · have hf : predicate n = false := Bool.eq_false_of_not_eq_true h
        simp [Finset.filter_insert, hf, Finset.not_mem_range_self, ih]

theorem belowCount_eq_finset (rows : List Nat) (item : Nat) :
    belowCount rows item =
      ((Finset.range rows.length).filter fun other => (rowAt rows other).testBit item).card := by
  simp [belowCount, List.countP_eq_length_filter, filter_range_length_eq_card]

theorem aboveCount_eq_finset (rows : List Nat) (item : Nat) :
    aboveCount rows item =
      ((Finset.range rows.length).filter fun other => (rowAt rows item).testBit other).card := by
  simp [aboveCount, popcountN, List.countP_eq_length_filter, filter_range_length_eq_card]

theorem upper_rank_count (n target : Nat) :
    ((Finset.range n).filter fun value => target < value).card = n - target - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.range_succ]
      by_cases h : target < n
      · simp [Finset.filter_insert, Finset.not_mem_range_self, h, ih]
        omega
      · have hn : ¬target < n := h
        have hz : ((Finset.range n).filter fun value => target < value) = ∅ := by
          ext value
          simp only [Finset.mem_filter, Finset.mem_range, Finset.not_mem_empty, iff_false,
            not_and]
          intro value_lt_n
          exact fun target_lt_value => h (Nat.lt_trans target_lt_value value_lt_n)
        by_cases heq : target = n
        · subst target
          simp [Finset.filter_insert, Finset.not_mem_range_self, hz]
        · have hgt : n < target := Nat.lt_of_le_of_ne (Nat.le_of_not_gt h) (Ne.symm heq)
          simp [Finset.filter_insert, Finset.not_mem_range_self, hz,
            Nat.not_lt_of_ge (Nat.le_of_lt hgt)]
          omega

def RankModel (rows : List Nat) (rank : Nat → Nat) : Prop :=
  (∀ i, i < rows.length → rank i < rows.length) ∧
  Set.InjOn rank {i | i < rows.length} ∧
  (∀ i j, i < rows.length → j < rows.length →
    (rowAt rows i).testBit j → rank i < rank j)

theorem true_target_below_le (rows : List Nat) (rank : Nat → Nat)
    (answer targetRank : Nat) (model : RankModel rows rank)
    (answer_lt : answer < rows.length) (answer_rank : rank answer = targetRank) :
    belowCount rows answer ≤ targetRank := by
  rcases model with ⟨rank_bound, rank_injective, relation_sound⟩
  let below := (Finset.range rows.length).filter fun other => (rowAt rows other).testBit answer
  have map_to_lower : ∀ i ∈ below, rank i ∈ Finset.range targetRank := by
    intro i hi
    simp only [below, Finset.mem_filter, Finset.mem_range] at hi
    simp only [Finset.mem_range]
    simpa [answer_rank] using relation_sound i answer hi.1 answer_lt hi.2
  have injective : (below : Set Nat).InjOn rank := by
    intro a ha b hb equal
    apply rank_injective
    · exact Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    · exact Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    · exact equal
  have bound := Finset.card_le_card_of_injOn rank map_to_lower injective
  simpa [belowCount_eq_finset] using bound

theorem true_target_above_le (rows : List Nat) (rank : Nat → Nat)
    (answer targetRank : Nat) (model : RankModel rows rank)
    (answer_lt : answer < rows.length) (answer_rank : rank answer = targetRank) :
    aboveCount rows answer ≤ rows.length - targetRank - 1 := by
  rcases model with ⟨rank_bound, rank_injective, relation_sound⟩
  let above := (Finset.range rows.length).filter fun other => (rowAt rows answer).testBit other
  let upper := (Finset.range rows.length).filter fun value => targetRank < value
  have map_to_upper : ∀ i ∈ above, rank i ∈ upper := by
    intro i hi
    simp only [above, Finset.mem_filter, Finset.mem_range] at hi
    simp only [upper, Finset.mem_filter, Finset.mem_range]
    exact ⟨rank_bound i hi.1,
      by simpa [answer_rank] using relation_sound answer i answer_lt hi.1 hi.2⟩
  have injective : (above : Set Nat).InjOn rank := by
    intro a ha b hb equal
    apply rank_injective
    · exact Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    · exact Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    · exact equal
  have bound := Finset.card_le_card_of_injOn rank map_to_upper injective
  simpa [aboveCount_eq_finset, upper, upper_rank_count] using bound

theorem true_target_mem_candidates (rows : List Nat) (rank : Nat → Nat)
    (answer targetRank : Nat) (model : RankModel rows rank)
    (answer_lt : answer < rows.length) (answer_rank : rank answer = targetRank) :
    answer ∈ candidateOutputs rows targetRank := by
  rw [candidateOutputs, List.mem_filter]
  constructor
  · exact List.mem_range.mpr answer_lt
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨true_target_below_le rows rank answer targetRank model answer_lt answer_rank,
      true_target_above_le rows rank answer targetRank model answer_lt answer_rank⟩

theorem addRelation_length (rows : List Nat) (lower higher : Nat) :
    (addRelation rows lower higher).length = rows.length := by
  simp [addRelation]

theorem validRelation_irrefl (rows : List Nat) (index : Nat)
    (valid : validRelation rows = true) (index_lt : index < rows.length) :
    (rowAt rows index).testBit index = false := by
  simp only [validRelation, List.all_eq_true] at valid
  have row_valid := valid index (List.mem_range.mpr index_lt)
  simp only [Bool.and_eq_true, Bool.not_eq_true] at row_valid
  simpa using row_valid.1

theorem validRelation_asymm (rows : List Nat) (lower higher : Nat)
    (valid : validRelation rows = true)
    (lower_lt : lower < rows.length) (higher_lt : higher < rows.length)
    (forward : (rowAt rows lower).testBit higher = true) :
    (rowAt rows higher).testBit lower = false := by
  simp only [validRelation, List.all_eq_true] at valid
  have row_valid := valid lower (List.mem_range.mpr lower_lt)
  simp only [Bool.and_eq_true, Bool.not_eq_true] at row_valid
  have target_valid := List.all_eq_true.mp row_valid.2 higher
    (List.mem_range.mpr higher_lt)
  simp [forward] at target_valid
  simpa using target_valid.1

theorem solvedOutput_eq_true_target (rows : List Nat) (rank : Nat → Nat)
    (answer output targetRank : Nat) (model : RankModel rows rank)
    (answer_lt : answer < rows.length) (answer_rank : rank answer = targetRank)
    (solved : solvedOutput? rows targetRank = some output) :
    output = answer := by
  have target_mem := true_target_mem_candidates rows rank answer targetRank
    model answer_lt answer_rank
  have singleton : candidateOutputs rows targetRank = [output] := by
    unfold solvedOutput? at solved
    split at solved <;> simp_all
  rw [singleton] at target_mem
  have equal : answer = output := by simpa using target_mem
  exact equal.symm

theorem rankModel_surjective (rows : List Nat) (rank : Nat → Nat)
    (model : RankModel rows rank) (target : Nat) (target_lt : target < rows.length) :
    ∃ answer, answer < rows.length ∧ rank answer = target := by
  let f : Fin rows.length → Fin rows.length := fun index =>
    ⟨rank index.1, model.1 index.1 index.2⟩
  have injective : Function.Injective f := by
    intro first second equal
    apply Fin.ext
    exact model.2.1 first.2 second.2 (congrArg Fin.val equal)
  have bijective : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨injective, rfl⟩
  obtain ⟨answer, maps⟩ := bijective.2 ⟨target, target_lt⟩
  exact ⟨answer.1, answer.2, congrArg Fin.val maps⟩

theorem solvedOutput_has_target_rank (rows : List Nat) (rank : Nat → Nat)
    (output targetRank : Nat) (model : RankModel rows rank)
    (target_lt : targetRank < rows.length)
    (solved : solvedOutput? rows targetRank = some output) :
    rank output = targetRank := by
  obtain ⟨answer, answer_lt, answer_rank⟩ :=
    rankModel_surjective rows rank model targetRank target_lt
  have output_eq := solvedOutput_eq_true_target rows rank answer output targetRank
    model answer_lt answer_rank solved
  simpa [output_eq] using answer_rank

theorem addRelation_rowAt (rows : List Nat) (lower higher index : Nat)
    (index_lt : index < rows.length) :
    rowAt (addRelation rows lower higher) index =
      if index = lower ∨ (rowAt rows index).testBit lower then
        rowAt rows index ||| (rowAt rows higher ||| 2 ^ higher)
      else rowAt rows index := by
  simp [addRelation, rowAt, List.getD_eq_getElem, index_lt]

theorem addRelation_preserves_rankModel (rows : List Nat) (rank : Nat → Nat)
    (lower higher : Nat) (model : RankModel rows rank)
    (lower_lt : lower < rows.length) (higher_lt : higher < rows.length)
    (branch : rank lower < rank higher) :
    RankModel (addRelation rows lower higher) rank := by
  rcases model with ⟨rank_bound, rank_injective, relation_sound⟩
  have length_eq := addRelation_length rows lower higher
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [length_eq]
    apply rank_bound i
    rw [← length_eq]
    exact hi
  · intro a ha b hb equal
    apply rank_injective
    · simpa [length_eq] using ha
    · simpa [length_eq] using hb
    · exact equal
  · intro i j i_lt j_lt new_relation
    have i_old_lt : i < rows.length := by simpa [length_eq] using i_lt
    have j_old_lt : j < rows.length := by simpa [length_eq] using j_lt
    rw [addRelation_rowAt rows lower higher i i_old_lt] at new_relation
    by_cases predecessor : i = lower ∨ (rowAt rows i).testBit lower
    · simp only [if_pos predecessor, Nat.testBit_or, Bool.or_eq_true,
        Nat.testBit_two_pow] at new_relation
      rcases new_relation with old_relation | successor_relation
      · exact relation_sound i j i_old_lt j_old_lt old_relation
      · have i_le_lower : rank i ≤ rank lower := by
          rcases predecessor with rfl | to_lower
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (relation_sound i lower i_old_lt lower_lt to_lower)
        have higher_le_j : rank higher ≤ rank j := by
          rcases successor_relation with from_higher | equal_higher
          · exact Nat.le_of_lt (relation_sound higher j higher_lt j_old_lt from_higher)
          · have hj : higher = j := of_decide_eq_true equal_higher
            subst j
            exact Nat.le_refl _
        exact Nat.lt_of_le_of_lt i_le_lower (Nat.lt_of_lt_of_le branch higher_le_j)
    · simp only [if_neg predecessor] at new_relation
      exact relation_sound i j i_old_lt j_old_lt new_relation

theorem validOrder_length (n : Nat) (order : List Nat)
    (valid : validOrder n order = true) : order.length = n := by
  simp only [validOrder, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at valid
  exact valid.1.1

theorem validOrder_values_lt (n : Nat) (order : List Nat)
    (valid : validOrder n order = true) : ∀ value ∈ order, value < n := by
  simp only [validOrder, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at valid
  exact valid.1.2

theorem validOrder_nodup (n : Nat) (order : List Nat)
    (valid : validOrder n order = true) : order.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro first second equal
  apply Fin.ext
  by_contra different
  rcases Nat.lt_or_gt_of_ne different with first_second | second_first
  · have expanded := valid
    simp only [validOrder, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.all_eq_true] at expanded
    have first_mem : first.val ∈ List.range n := by
      rw [← expanded.1.1]
      exact List.mem_range.mpr first.isLt
    have second_mem : second.val ∈ List.range n := by
      rw [← expanded.1.1]
      exact List.mem_range.mpr second.isLt
    have unequal := expanded.2 first.val first_mem second.val second_mem
    simp [first_second] at unequal
    apply unequal
    simpa [List.getD_eq_getElem, first.isLt, second.isLt] using equal
  · have expanded := valid
    simp only [validOrder, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.all_eq_true] at expanded
    have first_mem : first.val ∈ List.range n := by
      rw [← expanded.1.1]
      exact List.mem_range.mpr first.isLt
    have second_mem : second.val ∈ List.range n := by
      rw [← expanded.1.1]
      exact List.mem_range.mpr second.isLt
    have unequal := expanded.2 second.val second_mem first.val first_mem
    simp [second_first] at unequal
    apply unequal
    simpa [List.getD_eq_getElem, first.isLt, second.isLt] using equal.symm

theorem validOrder_toFinset (n : Nat) (order : List Nat)
    (valid : validOrder n order = true) : order.toFinset = Finset.range n := by
  apply Finset.eq_of_subset_of_card_le
  · intro value membership
    exact Finset.mem_range.mpr (validOrder_values_lt n order valid value (by simpa using membership))
  · rw [Finset.card_range, List.toFinset_card_of_nodup (validOrder_nodup n order valid),
      validOrder_length n order valid]

theorem validOrder_surjective (n : Nat) (order : List Nat)
    (valid : validOrder n order = true) (value : Nat) (value_lt : value < n) :
    ∃ index, index < order.length ∧ order.getD index n = value := by
  have membership : value ∈ order := by
    have : value ∈ order.toFinset := by
      rw [validOrder_toFinset n order valid]
      exact Finset.mem_range.mpr value_lt
    simpa using this
  rcases List.mem_iff_getElem.mp membership with ⟨index, index_lt, equality⟩
  exact ⟨index, index_lt, by simpa [List.getD_eq_getElem, index_lt] using equality⟩

#print axioms belowCount_eq_finset
#print axioms aboveCount_eq_finset
#print axioms true_target_mem_candidates
#print axioms solvedOutput_eq_true_target
#print axioms rankModel_surjective
#print axioms solvedOutput_has_target_rank
#print axioms validRelation_irrefl
#print axioms validRelation_asymm
#print axioms addRelation_rowAt
#print axioms addRelation_preserves_rankModel
#print axioms validOrder_length
#print axioms validOrder_surjective

end Epoch.Median23
