import StrataAgenda.Spec

namespace StrataAgenda

theorem agenda_partition : Partition agenda := by
  sorry

theorem agenda_section_rules : SectionRules agenda := by
  sorry

theorem agenda_sorted : Sorted agenda := by
  sorry

theorem agenda_perm_invariant : PermInvariant agenda := by
  sorry

theorem agenda_forward_monotone : ForwardMonotone agenda := by
  sorry

theorem agenda_moves_only_across_boundary : MovesOnlyAcrossBoundary agenda := by
  sorry

theorem index_correct : IndexCorrect {} := by
  sorry

theorem refusal_exact : RefusalExact {} := by
  sorry

theorem success_view : SuccessView {} := by
  sorry

theorem success_reparse : SuccessReparse {} := by
  sorry

theorem fail_revert_exact : FailRevertExact {} := by
  sorry

theorem fail_revert_after_date : FailRevertAfterDate {} := by
  sorry

theorem defer_one_day : DeferOneDay (applyAction true true) := by
  sorry

theorem token_removal : TokenRemoval (applyAction true true) := by
  sorry

end StrataAgenda
