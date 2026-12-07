/- Semantic soundness for the seven-item prefix stage. -/
import Median23PolicySoundness

namespace Epoch.Median23

def prefixBelowSet (rows : List Nat) : Finset Nat :=
  (Finset.range rows.length).filter fun item => (rowAt rows item).testBit 0

def prefixAboveSet (rows : List Nat) : Finset Nat :=
  (Finset.range rows.length).filter fun item => (rowAt rows 0).testBit item

theorem allPrefixItemsRelated_length (rows : List Nat)
    (related : allPrefixItemsRelated rows = true) : rows.length = 7 := by
  simp only [allPrefixItemsRelated, Bool.and_eq_true, beq_iff_eq] at related
  exact related.1

theorem allPrefixItemsRelated_pair (rows : List Nat) (item : Nat)
    (related : allPrefixItemsRelated rows = true)
    (positive : 0 < item) (item_lt : item < 7) :
    (rowAt rows item).testBit 0 = true ∨
      (rowAt rows 0).testBit item = true := by
  simp only [allPrefixItemsRelated, Bool.and_eq_true, beq_iff_eq] at related
  let offset := item - 1
  have offset_lt : offset < 6 := by dsimp [offset]; omega
  have pair := List.all_eq_true.mp related.2 offset (List.mem_range.mpr offset_lt)
  have item_eq : offset + 1 = item := by dsimp [offset]; omega
  simp [item_eq, Bool.or_eq_true] at pair
  rcases pair with above | below
  · exact Or.inr above
  · exact Or.inl (by simpa using below)

theorem prefix_sets_disjoint (rows : List Nat)
    (valid : validRelation rows = true) :
    Disjoint (prefixBelowSet rows) (prefixAboveSet rows) := by
  rw [Finset.disjoint_left]
  intro item below above
  simp only [prefixBelowSet, Finset.mem_filter, Finset.mem_range] at below
  simp only [prefixAboveSet, Finset.mem_filter, Finset.mem_range] at above
  have reverse := validRelation_asymm rows item 0 valid below.1
    (by omega) below.2
  simp [above.2] at reverse

theorem prefix_sets_union (rows : List Nat)
    (valid : validRelation rows = true)
    (related : allPrefixItemsRelated rows = true) :
    prefixBelowSet rows ∪ prefixAboveSet rows = (Finset.range 7).erase 0 := by
  have length_eq := allPrefixItemsRelated_length rows related
  ext item
  constructor
  · intro membership
    simp only [Finset.mem_union, prefixBelowSet, prefixAboveSet,
      Finset.mem_filter, Finset.mem_range] at membership
    have item_lt : item < 7 := by rcases membership with left | right <;> omega
    have item_ne : item ≠ 0 := by
      intro equal
      subst item
      rcases membership with left | right
      · have irrefl := validRelation_irrefl rows 0 valid (by omega)
        simp [left.2] at irrefl
      · have irrefl := validRelation_irrefl rows 0 valid (by omega)
        simp [right.2] at irrefl
    simp [item_lt, item_ne]
  · intro membership
    have raw : item ≠ 0 ∧ item < 7 := by simpa using membership
    have data : item < 7 ∧ item ≠ 0 := ⟨raw.2, raw.1⟩
    have pair := allPrefixItemsRelated_pair rows item related
      (Nat.pos_of_ne_zero data.2) data.1
    simp only [Finset.mem_union, prefixBelowSet, prefixAboveSet,
      Finset.mem_filter, Finset.mem_range]
    rw [length_eq]
    rcases pair with below | above
    · exact Or.inl ⟨data.1, below⟩
    · exact Or.inr ⟨data.1, above⟩

theorem prefix_below_plus_above (rows : List Nat)
    (valid : validRelation rows = true)
    (related : allPrefixItemsRelated rows = true) :
    belowCount rows 0 + aboveCount rows 0 = 6 := by
  have disjoint := prefix_sets_disjoint rows valid
  have union := prefix_sets_union rows valid related
  have card := Finset.card_union_of_disjoint disjoint
  rw [union] at card
  have length_eq := allPrefixItemsRelated_length rows related
  symm
  simpa [belowCount_eq_finset, aboveCount_eq_finset, prefixBelowSet,
    prefixAboveSet, length_eq] using card

theorem prefix_selected_rank_eq_below (rows : List Nat) (rank : Nat → Nat)
    (model : RankModel rows rank)
    (valid : validRelation rows = true)
    (related : allPrefixItemsRelated rows = true) :
    rank 0 = belowCount rows 0 := by
  have length_eq := allPrefixItemsRelated_length rows related
  have zero_lt : 0 < rows.length := by omega
  have below_le := true_target_below_le rows rank 0 (rank 0) model zero_lt rfl
  have above_le := true_target_above_le rows rank 0 (rank 0) model zero_lt rfl
  have rank_lt := model.1 0 zero_lt
  have partition := prefix_below_plus_above rows valid related
  omega

def SelectedModel (rows : List Nat) (rank : Nat → Nat)
    (selectedRank : Nat) : Prop :=
  RankModel rows rank ∧ 0 < rows.length ∧ rank 0 = selectedRank

theorem prefixEdgeCheck_preserves_selectedModel
    (states : List PolicyState) (current : PolicyState)
    (lower higher : Nat) (edge : PrefixEdgeCert)
    (checked : prefixEdgeCheck states current lower higher edge = true)
    (rank : Nat → Nat) (selectedRank : Nat)
    (model : SelectedModel current.rows rank selectedRank)
    (lower_lt : lower < current.rows.length)
    (higher_lt : higher < current.rows.length)
    (branch : rank lower < rank higher) :
    ∃ childRank,
      SelectedModel (stateAt states edge.child).rows childRank selectedRank := by
  simp only [prefixEdgeCheck, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at checked
  rcases checked with ⟨⟨⟨⟨⟨positive_budget, child_lt⟩, valid_order⟩,
    selected_fixed⟩, rows_equal⟩, budget_equal⟩
  have added_rank := addRelation_preserves_rankModel current.rows rank lower higher
    model.1 lower_lt higher_lt branch
  let childRank := relabeledRank rank edge.order
    (addRelation current.rows lower higher).length
  have relabeled := relabelRows_preserves_rankModel
    (addRelation current.rows lower higher) edge.order rank added_rank valid_order
  refine ⟨childRank, ?_, ?_, ?_⟩
  · simpa [childRank, rows_equal] using relabeled
  · have order_length := validOrder_length
      (addRelation current.rows lower higher).length edge.order valid_order
    rw [← rows_equal, relabelRows_length, order_length, addRelation_length]
    exact model.2.1
  · dsimp [childRank, relabeledRank]
    rw [selected_fixed]
    exact model.2.2

inductive PrefixTerminal where
  | solved (index below : Nat)
  | residual (index below : Nat) (target : EdgeCert)
  deriving Repr

inductive SemanticPrefixRun (states : List PolicyState) (nodes : List PrefixNode)
    (desiredBelow selectedRank : Nat) : Nat → Nat → PrefixTerminal → Prop where
  | solved (index below : Nat) (rank : Nat → Nat)
      (node : nodes.getD index defaultPrefixNode = .solved below)
      (model : SelectedModel (stateAt states index).rows rank selectedRank)
      (selected_eq : selectedRank = below) (central : below = desiredBelow) :
      SemanticPrefixRun states nodes desiredBelow selectedRank index 0
        (.solved index below)
  | residual (index below : Nat) (target : EdgeCert) (rank : Nat → Nat)
      (node : nodes.getD index defaultPrefixNode = .residual below target)
      (model : SelectedModel (stateAt states index).rows rank selectedRank)
      (selected_eq : selectedRank = below) (noncentral : below ≠ desiredBelow) :
      SemanticPrefixRun states nodes desiredBelow selectedRank index 0
        (.residual index below target)
  | less (index left right : Nat) (less greater : PrefixEdgeCert)
      (rank childRank : Nat → Nat) (cost : Nat) (terminal : PrefixTerminal)
      (node : nodes.getD index defaultPrefixNode = .compare left right less greater)
      (model : SelectedModel (stateAt states index).rows rank selectedRank)
      (branch : rank left < rank right)
      (childModel : SelectedModel (stateAt states less.child).rows childRank selectedRank)
      (tail : SemanticPrefixRun states nodes desiredBelow selectedRank
        less.child cost terminal) :
      SemanticPrefixRun states nodes desiredBelow selectedRank index (cost + 1) terminal
  | greater (index left right : Nat) (less greater : PrefixEdgeCert)
      (rank childRank : Nat → Nat) (cost : Nat) (terminal : PrefixTerminal)
      (node : nodes.getD index defaultPrefixNode = .compare left right less greater)
      (model : SelectedModel (stateAt states index).rows rank selectedRank)
      (branch : rank right < rank left)
      (childModel : SelectedModel (stateAt states greater.child).rows childRank selectedRank)
      (tail : SemanticPrefixRun states nodes desiredBelow selectedRank
        greater.child cost terminal) :
      SemanticPrefixRun states nodes desiredBelow selectedRank index (cost + 1) terminal

theorem prefixPolicyCheck_semantic_run_from
    (states : List PolicyState) (nodes : List PrefixNode)
    (root desiredBelow index : Nat)
    (checked : prefixPolicyCheck states nodes root desiredBelow = true)
    (index_lt : index < states.length)
    (rank : Nat → Nat) (selectedRank : Nat)
    (model : SelectedModel (stateAt states index).rows rank selectedRank) :
    ∃ cost terminal, cost ≤ (stateAt states index).budget ∧
      SemanticPrefixRun states nodes desiredBelow selectedRank index cost terminal := by
  have every_node :=
    (prefixPolicyCheck_root_and_nodes states nodes root desiredBelow checked).2.2
  have node_checked := every_node index index_lt
  cases node_eq : nodes.getD index defaultPrefixNode with
  | solved below =>
      simp only [prefixNodeCheck, node_eq, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at node_checked
      have valid : validRelation (stateAt states index).rows = true := by aesop
      have related : allPrefixItemsRelated (stateAt states index).rows = true := by aesop
      have below_eq : belowCount (stateAt states index).rows 0 = below := by aesop
      have central : below = desiredBelow := by aesop
      have rank_eq := prefix_selected_rank_eq_below
        (stateAt states index).rows rank model.1 valid related
      have selected_eq : selectedRank = below :=
        model.2.2.symm.trans (rank_eq.trans below_eq)
      exact ⟨0, .solved index below, Nat.zero_le _,
        .solved index below rank node_eq model selected_eq central⟩
  | residual below target =>
      simp only [prefixNodeCheck, node_eq, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at node_checked
      have valid : validRelation (stateAt states index).rows = true := by aesop
      have related : allPrefixItemsRelated (stateAt states index).rows = true := by aesop
      have below_eq : belowCount (stateAt states index).rows 0 = below := by aesop
      have noncentral : below ≠ desiredBelow := by aesop
      have rank_eq := prefix_selected_rank_eq_below
        (stateAt states index).rows rank model.1 valid related
      have selected_eq : selectedRank = below :=
        model.2.2.symm.trans (rank_eq.trans below_eq)
      exact ⟨0, .residual index below target, Nat.zero_le _,
        .residual index below target rank node_eq model selected_eq noncentral⟩
  | compare left right less greater =>
      simp only [prefixNodeCheck, node_eq, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at node_checked
      have left_lt : left < (stateAt states index).rows.length := by aesop
      have right_lt : right < (stateAt states index).rows.length := by aesop
      have different : left ≠ right := by aesop
      have less_checked : prefixEdgeCheck states (stateAt states index)
          left right less = true := by aesop
      have greater_checked : prefixEdgeCheck states (stateAt states index)
          right left greater = true := by aesop
      by_cases branch : rank left < rank right
      · obtain ⟨childRank, childModel⟩ :=
          prefixEdgeCheck_preserves_selectedModel states (stateAt states index)
            left right less less_checked rank selectedRank model left_lt right_lt branch
        have descent := prefixEdgeCheck_budget_descent states (stateAt states index)
          left right less less_checked
        obtain ⟨tailCost, terminal, tailBound, tailRun⟩ :=
          prefixPolicyCheck_semantic_run_from states nodes root desiredBelow less.child
            checked descent.2.1 childRank selectedRank childModel
        exact ⟨tailCost + 1, terminal, by omega,
          .less index left right less greater rank childRank tailCost terminal
            node_eq model branch childModel tailRun⟩
      · have rank_different : rank left ≠ rank right := by
          intro equal
          exact different (model.1.2.1 left_lt right_lt equal)
        have reverse_branch : rank right < rank left := by omega
        obtain ⟨childRank, childModel⟩ :=
          prefixEdgeCheck_preserves_selectedModel states (stateAt states index)
            right left greater greater_checked rank selectedRank model right_lt left_lt
            reverse_branch
        have descent := prefixEdgeCheck_budget_descent states (stateAt states index)
          right left greater greater_checked
        obtain ⟨tailCost, terminal, tailBound, tailRun⟩ :=
          prefixPolicyCheck_semantic_run_from states nodes root desiredBelow greater.child
            checked descent.2.1 childRank selectedRank childModel
        exact ⟨tailCost + 1, terminal, by omega,
          .greater index left right less greater rank childRank tailCost terminal
            node_eq model reverse_branch childModel tailRun⟩
termination_by (stateAt states index).budget
decreasing_by all_goals omega

theorem prefixPolicyCheck_semantic_run
    (states : List PolicyState) (nodes : List PrefixNode)
    (root desiredBelow : Nat)
    (checked : prefixPolicyCheck states nodes root desiredBelow = true)
    (rank : Nat → Nat) (selectedRank : Nat)
    (model : SelectedModel (stateAt states root).rows rank selectedRank) :
    ∃ cost terminal, cost ≤ (stateAt states root).budget ∧
      SemanticPrefixRun states nodes desiredBelow selectedRank root cost terminal := by
  exact prefixPolicyCheck_semantic_run_from states nodes root desiredBelow root checked
    (prefixPolicyCheck_root_and_nodes states nodes root desiredBelow checked).2.1
    rank selectedRank model

#print axioms allPrefixItemsRelated_pair
#print axioms prefix_sets_disjoint
#print axioms prefix_sets_union
#print axioms prefix_below_plus_above
#print axioms prefix_selected_rank_eq_below
#print axioms prefixEdgeCheck_preserves_selectedModel
#print axioms prefixPolicyCheck_semantic_run_from
#print axioms prefixPolicyCheck_semantic_run

end Epoch.Median23
