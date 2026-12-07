/- Semantic soundness of the explicit relabeling certificates. -/
import Median23ReductionSoundness
import Mathlib.Data.Fintype.EquivFin

namespace Epoch.Median23

theorem validOrder_fields (n : Nat) (order : List Nat)
    (valid : validOrder n order = true) :
    order.length = n ∧
    (∀ i, i < order.length → order.getD i n < n) ∧
    (∀ i j, i < j → j < order.length → order.getD i n ≠ order.getD j n) := by
  simp only [validOrder, Bool.and_eq_true] at valid
  have length_eq : order.length = n := of_decide_eq_true valid.1.1
  refine ⟨length_eq, ?_, ?_⟩
  · intro i i_lt
    have member : order[i] ∈ order := List.getElem_mem i_lt
    have bounded := List.all_eq_true.mp valid.1.2 order[i] member
    rw [List.getD_eq_getElem _ _ i_lt]
    exact of_decide_eq_true bounded
  · intro i j i_lt_j j_lt
    have i_lt_n : i < n := by omega
    have j_lt_n : j < n := by simpa [length_eq] using j_lt
    have outer := List.all_eq_true.mp valid.2 i (List.mem_range.mpr i_lt_n)
    have inner := List.all_eq_true.mp outer j (List.mem_range.mpr j_lt_n)
    simp [i_lt_j] at inner
    exact inner

theorem relabelRows_length (rows order : List Nat) :
    (relabelRows rows order).length = order.length := by
  simp [relabelRows]

theorem relabelRows_relation (rows order : List Nat) (source target : Nat)
    (source_lt : source < order.length) (target_lt : target < order.length) :
    (rowAt (relabelRows rows order) source).testBit target =
      (rowAt rows (order.getD source rows.length)).testBit
        (order.getD target rows.length) := by
  unfold relabelRows
  simp only [rowAt]
  have mapped_lt : source <
      (order.map fun oldSource =>
        (List.range order.length).foldl (fun mask newTarget =>
          let oldTarget := order.getD newTarget rows.length
          if (rows.getD oldSource 0).testBit oldTarget then mask ||| 2 ^ newTarget
          else mask) 0).length := by
    simpa using source_lt
  rw [List.getD_eq_getElem _ _ mapped_lt]
  simp only [List.getElem_map]
  change (encodeBits
    (fun newTarget => (rows.getD order[source] 0).testBit
      (order.getD newTarget rows.length)) order.length).testBit target = _
  rw [encodeBits_testBit]
  simp [target_lt, List.getD_eq_getElem, source_lt]

def relabeledRank (rank : Nat → Nat) (order : List Nat) (default : Nat) : Nat → Nat :=
  fun index => rank (order.getD index default)

theorem relabelRows_preserves_rankModel (rows order : List Nat) (rank : Nat → Nat)
    (model : RankModel rows rank) (valid : validOrder rows.length order = true) :
    RankModel (relabelRows rows order) (relabeledRank rank order rows.length) := by
  rcases model with ⟨rank_bound, rank_injective, relation_sound⟩
  have fields := validOrder_fields rows.length order valid
  refine ⟨?_, ?_, ?_⟩
  · intro index index_lt
    rw [relabelRows_length] at index_lt ⊢
    simpa [fields.1] using rank_bound _ (fields.2.1 index index_lt)
  · intro first first_lt second second_lt equal
    rw [relabelRows_length] at first_lt second_lt
    have source_equal : order.getD first rows.length = order.getD second rows.length := by
      apply rank_injective (fields.2.1 first first_lt) (fields.2.1 second second_lt)
      exact equal
    rcases lt_trichotomy first second with first_second | same | second_first
    · exact (fields.2.2 first second first_second second_lt source_equal).elim
    · exact same
    · exact (fields.2.2 second first second_first first_lt source_equal.symm).elim
  · intro first second first_lt second_lt relation
    rw [relabelRows_length] at first_lt second_lt
    rw [relabelRows_relation rows order first second first_lt second_lt] at relation
    exact relation_sound _ _ (fields.2.1 first first_lt) (fields.2.1 second second_lt) relation

theorem relabelRows_preserves_targetModel (rows order : List Nat) (targetRank : Nat)
    (rank : Nat → Nat) (answer : Nat)
    (model : TargetModel rows targetRank rank answer)
    (valid : validOrder rows.length order = true) :
    ∃ newRank newAnswer,
      TargetModel (relabelRows rows order) targetRank newRank newAnswer := by
  rcases model with ⟨rank_model, answer_lt, answer_rank⟩
  obtain ⟨newAnswer, newAnswer_lt, maps_to_answer⟩ :=
    validOrder_surjective rows.length order valid answer answer_lt
  let newRank := relabeledRank rank order rows.length
  refine ⟨newRank, newAnswer,
    relabelRows_preserves_rankModel rows order rank rank_model valid, ?_, ?_⟩
  · rw [relabelRows_length]
    exact newAnswer_lt
  · rw [show newRank newAnswer = rank (order.getD newAnswer rows.length) by rfl,
      maps_to_answer, answer_rank]

#print axioms validOrder_fields
#print axioms validOrder_nodup
#print axioms validOrder_surjective
#print axioms relabelRows_length
#print axioms relabelRows_relation
#print axioms relabelRows_preserves_rankModel
#print axioms relabelRows_preserves_targetModel

end Epoch.Median23
