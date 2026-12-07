/- Rank reindexing facts needed for semantic soundness of item removal.

   This file proves the order-rank part of `removeItem`.  The remaining gate is
   the bitmask theorem identifying the generated rows with the induced
   subrelation; until that theorem is present, `reduceProblem` is not claimed
   semantically sound.
-/
import Median23CheckerSoundness

namespace Epoch.Median23

def newIndex (removed old : Nat) : Nat :=
  if old < removed then old else old - 1

def rankAfterRemoval (rank : Nat → Nat) (removed new : Nat) : Nat :=
  let old := oldIndex removed new
  if rank old < rank removed then rank old else rank old - 1

def encodeBits (predicate : Nat → Bool) (n : Nat) : Nat :=
  (List.range n).foldl (fun mask index =>
    if predicate index then mask ||| (2 ^ index) else mask) 0

theorem encodeBits_testBit (predicate : Nat → Bool) (n target : Nat) :
    (encodeBits predicate n).testBit target =
      (decide (target < n) && predicate target) := by
  induction n with
  | zero => simp [encodeBits]
  | succ n ih =>
      rw [encodeBits, List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [show (List.range n).foldl
        (fun mask index => if predicate index then mask ||| 2 ^ index else mask) 0 =
          encodeBits predicate n by rfl]
      by_cases hn : predicate n = true
      · by_cases ht : target = n
        · subst target
          simp [hn, Nat.testBit_or, Nat.testBit_two_pow, ih]
        · have hiff : target < n + 1 ↔ target < n := by omega
          simp [hn, Nat.testBit_or, Nat.testBit_two_pow, ih, ht, Ne.symm ht, hiff]
      · have hf : predicate n = false := Bool.eq_false_of_not_eq_true hn
        by_cases ht : target = n
        · subst target
          simp [hf, ih]
        · have hiff : target < n + 1 ↔ target < n := by omega
          simp [hf, ih, ht, hiff]

theorem oldIndex_lt (n removed new : Nat)
    (removed_lt : removed < n) (new_lt : new < n - 1) :
    oldIndex removed new < n := by
  simp only [oldIndex]
  split <;> omega

theorem oldIndex_ne_removed (removed new : Nat) :
    oldIndex removed new ≠ removed := by
  simp only [oldIndex]
  split <;> omega

theorem oldIndex_injective (removed a b : Nat)
    (equal : oldIndex removed a = oldIndex removed b) : a = b := by
  simp only [oldIndex] at equal
  split at equal <;> split at equal <;> omega

theorem newIndex_lt (n removed old : Nat)
    (removed_lt : removed < n) (old_lt : old < n) (different : old ≠ removed) :
    newIndex removed old < n - 1 := by
  simp only [newIndex]
  split <;> omega

theorem oldIndex_newIndex (removed old : Nat) (different : old ≠ removed) :
    oldIndex removed (newIndex removed old) = old := by
  by_cases h : old < removed
  · simp [newIndex, oldIndex, h]
  · have hgt : removed < old := Nat.lt_of_le_of_ne (Nat.le_of_not_gt h) (Ne.symm different)
    rw [newIndex, if_neg h, oldIndex]
    split <;> omega

theorem rankAfterRemoval_lt (rows : List Nat) (rank : Nat → Nat)
    (removed new : Nat) (model : RankModel rows rank)
    (removed_lt : removed < rows.length) (new_lt : new < rows.length - 1) :
    rankAfterRemoval rank removed new < rows.length - 1 := by
  rcases model with ⟨rank_bound, rank_injective, _⟩
  have old_lt := oldIndex_lt rows.length removed new removed_lt new_lt
  have old_ne := oldIndex_ne_removed removed new
  have rank_old_lt := rank_bound (oldIndex removed new) old_lt
  have rank_removed_lt := rank_bound removed removed_lt
  have ranks_ne : rank (oldIndex removed new) ≠ rank removed := by
    intro equal
    exact old_ne (rank_injective old_lt removed_lt equal)
  simp only [rankAfterRemoval]
  split <;> omega

theorem rankAfterRemoval_injective (rows : List Nat) (rank : Nat → Nat)
    (removed : Nat) (model : RankModel rows rank)
    (removed_lt : removed < rows.length) :
    Set.InjOn (rankAfterRemoval rank removed) {i | i < rows.length - 1} := by
  rcases model with ⟨rank_bound, rank_injective, _⟩
  intro a ha b hb equal
  have old_a_lt := oldIndex_lt rows.length removed a removed_lt ha
  have old_b_lt := oldIndex_lt rows.length removed b removed_lt hb
  have old_a_ne := oldIndex_ne_removed removed a
  have old_b_ne := oldIndex_ne_removed removed b
  have rank_a_ne : rank (oldIndex removed a) ≠ rank removed := by
    intro h
    exact old_a_ne (rank_injective old_a_lt removed_lt h)
  have rank_b_ne : rank (oldIndex removed b) ≠ rank removed := by
    intro h
    exact old_b_ne (rank_injective old_b_lt removed_lt h)
  have rank_a_lt := rank_bound (oldIndex removed a) old_a_lt
  have rank_b_lt := rank_bound (oldIndex removed b) old_b_lt
  simp only [rankAfterRemoval] at equal
  split at equal <;> split at equal
  · apply oldIndex_injective removed
    apply rank_injective old_a_lt old_b_lt
    exact equal
  · omega
  · omega
  · apply oldIndex_injective removed
    apply rank_injective old_a_lt old_b_lt
    omega

theorem rankAfterRemoval_target (rank : Nat → Nat)
    (removed answer targetRank : Nat) (different : answer ≠ removed)
    (answer_rank : rank answer = targetRank)
    (ranks_different : rank answer ≠ rank removed) :
    rankAfterRemoval rank removed (newIndex removed answer) =
      targetRank - (if rank removed < targetRank then 1 else 0) := by
  rw [rankAfterRemoval, oldIndex_newIndex removed answer different, answer_rank]
  by_cases h : rank removed < targetRank
  · have hnot : ¬targetRank < rank removed := Nat.not_lt_of_ge (Nat.le_of_lt h)
    simp [h, hnot]
  · have hgt : targetRank < rank removed := by
      have hne : targetRank ≠ rank removed := by
        intro equal
        apply ranks_different
        simpa [answer_rank] using equal
      exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt h) hne
    simp [h, hgt]

theorem removeItem_shape (rows : List Nat) (targetRank removed : Nat)
    (knownBelow : Bool) :
    (removeItem rows targetRank removed knownBelow).1.length = rows.length - 1 ∧
    (removeItem rows targetRank removed knownBelow).2 =
      targetRank - (if knownBelow then 1 else 0) := by
  simp [removeItem]

theorem removeItem_relation (rows : List Nat) (targetRank removed : Nat)
    (knownBelow : Bool) (newSource newTarget : Nat)
    (source_lt : newSource < rows.length - 1)
    (target_lt : newTarget < rows.length - 1) :
    (rowAt (removeItem rows targetRank removed knownBelow).1 newSource).testBit newTarget =
      (rowAt rows (oldIndex removed newSource)).testBit (oldIndex removed newTarget) := by
  unfold removeItem
  simp only [rowAt, Prod.fst]
  have mapped_lt : newSource <
      (List.map
        (fun newSource =>
          List.foldl
            (fun mask newTarget =>
              if (rows.getD (oldIndex removed newSource) 0).testBit
                (oldIndex removed newTarget) then
                mask ||| 2 ^ newTarget
              else mask)
            0 (List.range (rows.length - 1)))
        (List.range (rows.length - 1))).length := by
    simpa using source_lt
  rw [List.getD_eq_getElem _ _ mapped_lt]
  simp only [List.getElem_map, List.getElem_range]
  change (encodeBits
    (fun candidateTarget =>
      (rows.getD (oldIndex removed newSource) 0).testBit
        (oldIndex removed candidateTarget))
    (rows.length - 1)).testBit newTarget = _
  rw [encodeBits_testBit]
  simp [target_lt]

theorem removeItem_preserves_rankModel (rows : List Nat) (rank : Nat → Nat)
    (targetRank removed : Nat) (knownBelow : Bool) (model : RankModel rows rank)
    (removed_lt : removed < rows.length) :
    RankModel (removeItem rows targetRank removed knownBelow).1
      (rankAfterRemoval rank removed) := by
  rcases model with ⟨rank_bound, rank_injective, relation_sound⟩
  have shape := removeItem_shape rows targetRank removed knownBelow
  refine ⟨?_, ?_, ?_⟩
  · intro new new_lt
    rw [shape.1] at new_lt ⊢
    exact rankAfterRemoval_lt rows rank removed new
      ⟨rank_bound, rank_injective, relation_sound⟩ removed_lt new_lt
  · rw [shape.1]
    exact rankAfterRemoval_injective rows rank removed
      ⟨rank_bound, rank_injective, relation_sound⟩ removed_lt
  · intro newSource newTarget source_lt target_lt relation
    rw [shape.1] at source_lt target_lt
    have oldSource_lt := oldIndex_lt rows.length removed newSource removed_lt source_lt
    have oldTarget_lt := oldIndex_lt rows.length removed newTarget removed_lt target_lt
    have oldRelation := removeItem_relation rows targetRank removed knownBelow
      newSource newTarget source_lt target_lt ▸ relation
    have oldRankLt := relation_sound _ _ oldSource_lt oldTarget_lt oldRelation
    have source_ne_removed := oldIndex_ne_removed removed newSource
    have target_ne_removed := oldIndex_ne_removed removed newTarget
    have source_rank_ne : rank (oldIndex removed newSource) ≠ rank removed := by
      intro equal
      exact source_ne_removed (rank_injective oldSource_lt removed_lt equal)
    have target_rank_ne : rank (oldIndex removed newTarget) ≠ rank removed := by
      intro equal
      exact target_ne_removed (rank_injective oldTarget_lt removed_lt equal)
    simp only [rankAfterRemoval]
    split <;> split <;> omega

theorem removableAt_sound (rows : List Nat) (rank : Nat → Nat)
    (answer targetRank item : Nat) (knownBelow : Bool)
    (model : RankModel rows rank)
    (answer_rank : rank answer = targetRank)
    (item_lt : item < rows.length)
    (removable : removableAt? rows targetRank item = some knownBelow) :
    item ≠ answer ∧ knownBelow = decide (rank item < targetRank) := by
  unfold removableAt? at removable
  split at removable
  · rename_i too_many_above
    have above_le := true_target_above_le rows rank item (rank item)
      model item_lt rfl
    have rank_lt : rank item < targetRank := by omega
    have item_ne : item ≠ answer := by
      intro equal
      subst item
      omega
    simp_all
  · rename_i not_too_many_above
    split at removable
    · rename_i too_many_below
      have below_le := true_target_below_le rows rank item (rank item)
        model item_lt rfl
      have rank_gt : targetRank < rank item := by omega
      have item_ne : item ≠ answer := by
        intro equal
        subst item
        omega
      have known_false : knownBelow = false := (Option.some.inj removable).symm
      refine ⟨item_ne, ?_⟩
      simp [known_false, Nat.not_lt_of_ge (Nat.le_of_lt rank_gt)]
    · simp_all

def TargetModel (rows : List Nat) (targetRank : Nat)
    (rank : Nat → Nat) (answer : Nat) : Prop :=
  RankModel rows rank ∧ answer < rows.length ∧ rank answer = targetRank

theorem removeItem_preserves_targetModel (rows : List Nat) (targetRank : Nat)
    (rank : Nat → Nat) (answer item : Nat) (knownBelow : Bool)
    (model : TargetModel rows targetRank rank answer)
    (item_lt : item < rows.length)
    (removable : removableAt? rows targetRank item = some knownBelow) :
    ∃ newRank newAnswer,
      TargetModel (removeItem rows targetRank item knownBelow).1
        (removeItem rows targetRank item knownBelow).2 newRank newAnswer := by
  rcases model with ⟨rank_model, answer_lt, answer_rank⟩
  have sound := removableAt_sound rows rank answer targetRank item knownBelow
    rank_model answer_rank item_lt removable
  let newRank := rankAfterRemoval rank item
  let newAnswer := newIndex item answer
  refine ⟨newRank, newAnswer, ?_, ?_, ?_⟩
  · exact removeItem_preserves_rankModel rows rank targetRank item knownBelow
      rank_model item_lt
  · rw [(removeItem_shape rows targetRank item knownBelow).1]
    exact newIndex_lt rows.length item answer item_lt answer_lt (Ne.symm sound.1)
  · rw [(removeItem_shape rows targetRank item knownBelow).2]
    have ranks_different : rank answer ≠ rank item := by
      intro equal
      exact sound.1 (rank_model.2.1 answer_lt item_lt equal).symm
    rw [show newRank newAnswer = rankAfterRemoval rank item (newIndex item answer) by rfl,
      rankAfterRemoval_target rank item answer targetRank (Ne.symm sound.1)
        answer_rank ranks_different,
      sound.2]
    simp

theorem firstRemovableFrom_sound (rows : List Nat) (targetRank : Nat)
    (items : List Nat) (item : Nat) (knownBelow : Bool)
    (found : firstRemovableFrom rows targetRank items = some (item, knownBelow)) :
    item ∈ items ∧ removableAt? rows targetRank item = some knownBelow := by
  induction items with
  | nil => simp [firstRemovableFrom] at found
  | cons head tail ih =>
      rw [firstRemovableFrom] at found
      cases removable : removableAt? rows targetRank head with
      | none =>
          simp only [removable] at found
          have result := ih found
          exact ⟨List.mem_cons_of_mem head result.1, result.2⟩
      | some value =>
          simp only [removable, Option.some.injEq, Prod.mk.injEq] at found
          rcases found with ⟨rfl, rfl⟩
          exact ⟨List.mem_cons_self, removable⟩

theorem firstRemovable_sound (rows : List Nat) (targetRank item : Nat)
    (knownBelow : Bool)
    (found : firstRemovable? rows targetRank = some (item, knownBelow)) :
    item < rows.length ∧ removableAt? rows targetRank item = some knownBelow := by
  have result := firstRemovableFrom_sound rows targetRank (List.range rows.length)
    item knownBelow found
  exact ⟨List.mem_range.mp result.1, result.2⟩

theorem reduceProblemAux_preserves_targetModel (fuel : Nat) (rows : List Nat)
    (targetRank : Nat) (rank : Nat → Nat) (answer : Nat)
    (model : TargetModel rows targetRank rank answer) :
    ∃ newRank newAnswer,
      TargetModel (reduceProblemAux fuel rows targetRank).1
        (reduceProblemAux fuel rows targetRank).2 newRank newAnswer := by
  induction fuel generalizing rows targetRank rank answer with
  | zero => exact ⟨rank, answer, model⟩
  | succ fuel ih =>
      rw [reduceProblemAux]
      cases found : firstRemovable? rows targetRank with
      | none => exact ⟨rank, answer, model⟩
      | some removal =>
          rcases removal with ⟨item, knownBelow⟩
          have sound := firstRemovable_sound rows targetRank item knownBelow found
          obtain ⟨nextRank, nextAnswer, nextModel⟩ :=
            removeItem_preserves_targetModel rows targetRank rank answer item knownBelow
              model sound.1 sound.2
          exact ih (removeItem rows targetRank item knownBelow).1
            (removeItem rows targetRank item knownBelow).2 nextRank nextAnswer nextModel

theorem reduceProblem_preserves_targetModel (rows : List Nat) (targetRank : Nat)
    (rank : Nat → Nat) (answer : Nat)
    (model : TargetModel rows targetRank rank answer) :
    ∃ newRank newAnswer,
      TargetModel (reduceProblem rows targetRank).1
        (reduceProblem rows targetRank).2 newRank newAnswer := by
  exact reduceProblemAux_preserves_targetModel rows.length rows targetRank rank answer model

#print axioms oldIndex_lt
#print axioms oldIndex_ne_removed
#print axioms oldIndex_injective
#print axioms newIndex_lt
#print axioms oldIndex_newIndex
#print axioms rankAfterRemoval_lt
#print axioms rankAfterRemoval_injective
#print axioms rankAfterRemoval_target
#print axioms removeItem_shape
#print axioms removeItem_relation
#print axioms removableAt_sound
#print axioms removeItem_preserves_rankModel
#print axioms removeItem_preserves_targetModel
#print axioms firstRemovableFrom_sound
#print axioms firstRemovable_sound
#print axioms reduceProblemAux_preserves_targetModel
#print axioms reduceProblem_preserves_targetModel

end Epoch.Median23
