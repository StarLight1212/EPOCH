/- Semantic link from transitive-row states to the true rank-12 candidate. -/
import RelationChecker

namespace Epoch.Median23

open Set

def RankModel23 (rows : Rows) (rank : Nat → Nat) : Prop :=
  rows.length = 23 ∧
  (∀ i, i < 23 → rank i < 23) ∧
  Set.InjOn rank {i | i < 23} ∧
  (∀ i j, i < 23 → j < 23 → related rows i j → rank i < rank j)

def lowerRanks : Finset Nat := Finset.range 11
def upperRanks : Finset Nat := (Finset.range 23).filter fun value => 11 < value

theorem lowerRanks_card : lowerRanks.card = 11 := by native_decide
theorem upperRanks_card : upperRanks.card = 11 := by native_decide

theorem true_median_below_le (rows : Rows) (rank : Nat → Nat) (answer : Nat)
    (model : RankModel23 rows rank) (answer_lt : answer < 23)
    (answer_rank : rank answer = 11) : belowCount rows answer ≤ 11 := by
  rcases model with ⟨rows_length, rank_bound, rank_injective, relation_sound⟩
  let below := (Finset.range rows.length).filter fun other => related rows other answer
  have map_to_lower : ∀ i ∈ below, rank i ∈ lowerRanks := by
    intro i hi
    simp only [below, Finset.mem_filter, Finset.mem_range] at hi
    simp only [lowerRanks, Finset.mem_range]
    simpa [answer_rank] using relation_sound i answer (by simpa [rows_length] using hi.1)
      answer_lt hi.2
  have injective : (below : Set Nat).InjOn rank := by
    intro a ha b hb equal
    apply rank_injective
    · simpa [below, rows_length] using (Finset.mem_filter.mp ha).1
    · simpa [below, rows_length] using (Finset.mem_filter.mp hb).1
    · exact equal
  have bound := Finset.card_le_card_of_injOn rank map_to_lower injective
  simpa [belowCount, below, rows_length, lowerRanks_card] using bound

theorem true_median_above_le (rows : Rows) (rank : Nat → Nat) (answer : Nat)
    (model : RankModel23 rows rank) (answer_lt : answer < 23)
    (answer_rank : rank answer = 11) : aboveCount rows answer ≤ 11 := by
  rcases model with ⟨rows_length, rank_bound, rank_injective, relation_sound⟩
  let above := (Finset.range rows.length).filter fun other => related rows answer other
  have map_to_upper : ∀ i ∈ above, rank i ∈ upperRanks := by
    intro i hi
    simp only [above, Finset.mem_filter, Finset.mem_range] at hi
    simp only [upperRanks, Finset.mem_filter, Finset.mem_range]
    have index_lt : i < 23 := by simpa [rows_length] using hi.1
    have order_lt := relation_sound answer i answer_lt index_lt hi.2
    exact ⟨rank_bound i index_lt, by simpa [answer_rank] using order_lt⟩
  have injective : (above : Set Nat).InjOn rank := by
    intro a ha b hb equal
    apply rank_injective
    · simpa [above, rows_length] using (Finset.mem_filter.mp ha).1
    · simpa [above, rows_length] using (Finset.mem_filter.mp hb).1
    · exact equal
  have bound := Finset.card_le_card_of_injOn rank map_to_upper injective
  simpa [aboveCount, above, rows_length, upperRanks_card] using bound

theorem true_median_mem_candidates (rows : Rows) (rank : Nat → Nat) (answer : Nat)
    (model : RankModel23 rows rank) (answer_lt : answer < 23)
    (answer_rank : rank answer = 11) : answer ∈ candidateOutputs rows 11 := by
  have rows_length := model.1
  rw [candidateOutputs, List.mem_filter]
  constructor
  · simpa [rows_length] using answer_lt
  · simp only [decide_eq_true_eq]
    exact ⟨true_median_below_le rows rank answer model answer_lt answer_rank,
      by simpa [rows_length] using true_median_above_le rows rank answer model answer_lt answer_rank⟩

#print axioms true_median_mem_candidates

end Epoch.Median23
