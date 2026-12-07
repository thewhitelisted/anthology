import StrataWriteback.Spec

set_option warn.sorry false

namespace StrataWriteback

theorem offset_wins : OffsetWins locate := sorry
theorem chosen_has_line : ChosenHasLine locate := sorry
theorem follows_locate_rule : FollowsLocateRule locate := sorry
theorem ignores_scan_order : IgnoresScanOrder locate := sorry
theorem unique_line_found_at_any_offset : UniqueLineFoundAtAnyOffset locate := sorry
theorem changes_only_an_open_task_line : ChangesOnlyAnOpenTaskLine writeBack := sorry
theorem only_chosen_line_changes : OnlyChosenLineChanges writeBack := sorry
theorem touches_only_checkbox_and_tokens : TouchesOnlyCheckboxAndTokens writeBack := sorry
theorem reparse_gives_acted_task : ReparseGivesActedTask writeBack := sorry
theorem edit_is_exact : EditIsExact writeBack := sorry
theorem pending_actions_survive : PendingActionsSurvive writeBack := sorry
theorem queued_writes_still_found : QueuedWritesStillFound writeBack := sorry
theorem unchanged_unless_written : UnchangedUnlessWritten writeBack := sorry
theorem verdict_is_exact : VerdictIsExact writeBack := sorry
theorem bom_is_transparent : BomIsTransparent writeBack := sorry
theorem writes_when_parser_sees_only_the_edit : WritesWhenParserSeesOnlyTheEdit writeBack := sorry
theorem dates_round_trip : DatesRoundTrip parseDate formatDate := sorry

end StrataWriteback
