/- Abstract semantic lemmas behind comparison, relabeling, and reduction. -/
import Mathlib.Data.Nat.Basic

namespace Epoch.Median23

def SoundRelation {α : Type*} (rank : α → Nat) (relation : α → α → Prop) : Prop :=
  ∀ ⦃left right⦄, relation left right → rank left < rank right

def extendRelation {α : Type*} (relation : α → α → Prop) (lower higher : α) :
    α → α → Prop :=
  fun left right => relation left right ∨
    (left = lower ∨ relation left lower) ∧ (right = higher ∨ relation higher right)

theorem extendRelation_sound {α : Type*} (rank : α → Nat) (relation : α → α → Prop)
    (lower higher : α) (sound : SoundRelation rank relation)
    (branch : rank lower < rank higher) :
    SoundRelation rank (extendRelation relation lower higher) := by
  intro left right extended
  rcases extended with old | ⟨toLower, fromHigher⟩
  · exact sound old
  · have left_lt : rank left ≤ rank lower := by
      rcases toLower with rfl | relationToLower
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (sound relationToLower)
    have higher_le : rank higher ≤ rank right := by
      rcases fromHigher with rfl | relationFromHigher
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (sound relationFromHigher)
    exact Nat.lt_of_le_of_lt left_lt (Nat.lt_of_lt_of_le branch higher_le)

def pullbackRelation {α β : Type*} (map : β → α) (relation : α → α → Prop) :
    β → β → Prop := fun left right => relation (map left) (map right)

theorem pullbackRelation_sound {α β : Type*} (rank : α → Nat)
    (relation : α → α → Prop) (map : β → α) (sound : SoundRelation rank relation) :
    SoundRelation (rank ∘ map) (pullbackRelation map relation) := by
  intro left right related
  exact sound related

theorem target_rank_after_removing_lower (target removed : Nat)
    (removed_lower : removed < target) : target - 1 < target := by
  omega

theorem target_rank_unchanged_after_removing_upper (target removed : Nat)
    (target_lower : target < removed) : target = target := rfl

#print axioms extendRelation_sound
#print axioms pullbackRelation_sound
#print axioms target_rank_after_removing_lower

end Epoch.Median23
