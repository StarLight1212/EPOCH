/- Global coverage accounting for the final V819 hard-class dispatcher. -/
import Median23V791Dispatch
import Median23V794Dispatch
import Median23V801Dispatch
import Median23V805Dispatch
import Median23V807Dispatch
import Median23V811Dispatch
import Median23V813Dispatch
import Median23V815Dispatch
import Median23V816Dispatch
import Median23V817u1Dispatch
import Median23V817u2Dispatch
import Median23V817u3Dispatch
import Median23V817u4Dispatch
import Median23V817u5Dispatch
import Median23V817u6Dispatch
import Median23V818Dispatch
import Init.Tactics

namespace Epoch.Median23

set_option maxHeartbeats 4000000

def finalHardClasses : List HardClassCert :=
  v791HardClasses ++ v794HardClasses ++ v801HardClasses ++ v805HardClasses ++
  v807HardClasses ++ v811HardClasses ++ v813HardClasses ++ v815HardClasses ++
  v816HardClasses ++ v817u1HardClasses ++ v817u2HardClasses ++
  v817u3HardClasses ++ v817u4HardClasses ++ v817u5HardClasses ++
  v817u6HardClasses ++ v818HardClasses

theorem all_policy_transfers_verified :
    hardClassListCheck v791PrefixStates v791PrefixNodes v791ResidualStates 20 v791HardClasses = true ∧
    hardClassListCheck v794PrefixStates v794PrefixNodes v794ResidualStates 20 v794HardClasses = true ∧
    hardClassListCheck v801PrefixStates v801PrefixNodes v801ResidualStates 20 v801HardClasses = true ∧
    hardClassListCheck v805PrefixStates v805PrefixNodes v805ResidualStates 20 v805HardClasses = true ∧
    hardClassListCheck v807PrefixStates v807PrefixNodes v807ResidualStates 20 v807HardClasses = true ∧
    hardClassListCheck v811PrefixStates v811PrefixNodes v811ResidualStates 22 v811HardClasses = true ∧
    hardClassListCheck v813PrefixStates v813PrefixNodes v813ResidualStates 21 v813HardClasses = true ∧
    hardClassListCheck v815PrefixStates v815PrefixNodes v815ResidualStates 21 v815HardClasses = true ∧
    hardClassListCheck v816PrefixStates v816PrefixNodes v816ResidualStates 21 v816HardClasses = true ∧
    hardClassListCheck v817u1PrefixStates v817u1PrefixNodes v817u1ResidualStates 20 v817u1HardClasses = true ∧
    hardClassListCheck v817u2PrefixStates v817u2PrefixNodes v817u2ResidualStates 20 v817u2HardClasses = true ∧
    hardClassListCheck v817u3PrefixStates v817u3PrefixNodes v817u3ResidualStates 20 v817u3HardClasses = true ∧
    hardClassListCheck v817u4PrefixStates v817u4PrefixNodes v817u4ResidualStates 20 v817u4HardClasses = true ∧
    hardClassListCheck v817u5PrefixStates v817u5PrefixNodes v817u5ResidualStates 20 v817u5HardClasses = true ∧
    hardClassListCheck v817u6PrefixStates v817u6PrefixNodes v817u6ResidualStates 20 v817u6HardClasses = true ∧
    hardClassListCheck v818PrefixStates v818PrefixNodes v818ResidualStates 20 v818HardClasses = true := by
  exact ⟨v791_hard_classes_verified, v794_hard_classes_verified,
    v801_hard_classes_verified, v805_hard_classes_verified,
    v807_hard_classes_verified, v811_hard_classes_verified,
    v813_hard_classes_verified, v815_hard_classes_verified,
    v816_hard_classes_verified, v817u1_hard_classes_verified,
    v817u2_hard_classes_verified, v817u3_hard_classes_verified,
    v817u4_hard_classes_verified, v817u5_hard_classes_verified,
    v817u6_hard_classes_verified, v818_hard_classes_verified⟩

theorem final_class_count_verified : finalHardClasses.length = 1454 := by native_decide

theorem final_occurrence_count_verified :
    hardClassOccurrenceSum finalHardClasses = 11208192 := by native_decide

theorem final_class_identities_distinct :
    hardClassIdentitiesDistinct finalHardClasses = true := by native_decide

theorem final_semantic_guards_verified :
    hardClassSemanticListCheck finalHardClasses = true := by native_decide

theorem global_path_accounting_verified :
    1427981824 + hardClassOccurrenceSum finalHardClasses = 1439190016 := by
  native_decide

#print axioms all_policy_transfers_verified
#print axioms final_class_count_verified
#print axioms final_occurrence_count_verified
#print axioms final_class_identities_distinct
#print axioms final_semantic_guards_verified
#print axioms global_path_accounting_verified

end Epoch.Median23
