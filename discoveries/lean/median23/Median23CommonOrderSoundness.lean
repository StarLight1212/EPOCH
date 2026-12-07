/- Common-order criterion that produces the raw residual target model. -/
import Median23TransferSoundness

namespace Epoch.Median23

structure CommonResidualData where
  rawRows : List Nat
  items : List Nat
  below : Nat
  globalRank : Nat → Nat
  items_length : items.length = if below < 3 then 14 - below else 8 + below
  below_le_six : below ≤ 6
  noncentral : below ≠ 3
  item_bound : ∀ i, i < items.length → items.getD i 23 < 23
  item_injective : ∀ i j, i < items.length → j < items.length →
    items.getD i 23 = items.getD j 23 → i = j
  global_injective : Set.InjOn globalRank {i | i < 23}
  side : ∀ i, i < items.length →
    if below < 3 then 8 + below < globalRank (items.getD i 23)
    else globalRank (items.getD i 23) < 8 + below
  global_bound : ∀ item, item < 23 → globalRank item < 23
  relation_sound : ∀ i j, i < rawRows.length → j < rawRows.length →
    (rowAt rawRows i).testBit j →
    globalRank (items.getD i 23) < globalRank (items.getD j 23)
  rows_length : rawRows.length = items.length

def residualRank (data : CommonResidualData) (index : Nat) : Nat :=
  let value := data.globalRank (data.items.getD index 23)
  if data.below < 3 then value - (9 + data.below) else value

theorem commonResidual_rankModel (data : CommonResidualData) :
    RankModel data.rawRows (residualRank data) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i i_lt
    have item_lt : i < data.items.length := by simpa [data.rows_length] using i_lt
    have global_item_lt := data.item_bound i item_lt
    have global_value_lt := data.global_bound _ global_item_lt
    have side := data.side i item_lt
    rw [data.rows_length]
    simp only [residualRank]
    split
    · rw [data.items_length]
      split at side <;> split <;> omega
    · rw [data.items_length]
      split at side <;> split <;> omega
  · intro i i_lt j j_lt equal
    have ii : i < data.items.length := by simpa [data.rows_length] using i_lt
    have jj : j < data.items.length := by simpa [data.rows_length] using j_lt
    have ib := data.item_bound i ii
    have jb := data.item_bound j jj
    have si := data.side i ii
    have sj := data.side j jj
    have global_equal :
        data.globalRank (data.items.getD i 23) =
          data.globalRank (data.items.getD j 23) := by
      simp only [residualRank] at equal
      split at equal <;> split at si <;> split at sj <;> omega
    have item_equal := data.global_injective ib jb global_equal
    exact data.item_injective i j ii jj item_equal
  · intro i j i_lt j_lt relation
    have global_order := data.relation_sound i j i_lt j_lt relation
    have ii : i < data.items.length := by simpa [data.rows_length] using i_lt
    have jj : j < data.items.length := by simpa [data.rows_length] using j_lt
    have si := data.side i ii
    have sj := data.side j jj
    simp only [residualRank]
    split <;> split at si <;> split at sj <;> omega

theorem commonResidual_targetModel (data : CommonResidualData) :
    ∃ rank answer,
      TargetModel data.rawRows (if data.below < 3 then 2 - data.below else 11)
        rank answer := by
  have model := commonResidual_rankModel data
  have target_lt : (if data.below < 3 then 2 - data.below else 11) <
      data.rawRows.length := by
    have below_le := data.below_le_six
    have noncentral := data.noncentral
    rw [data.rows_length, data.items_length]
    split <;> omega
  obtain ⟨answer, answer_lt, answer_rank⟩ := rankModel_surjective data.rawRows
    (residualRank data) model
    (if data.below < 3 then 2 - data.below else 11) target_lt
  exact ⟨residualRank data, answer, model, answer_lt, answer_rank⟩

#print axioms commonResidual_rankModel
#print axioms commonResidual_targetModel

end Epoch.Median23
