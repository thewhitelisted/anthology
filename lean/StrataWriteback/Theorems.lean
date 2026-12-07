import StrataWriteback.Spec

set_option warn.sorry false

namespace StrataWriteback

theorem follows_locate_rule : FollowsLocateRule locate := sorry
theorem entry_is_its_whole_line : EntryIsItsWholeLine entriesOf := sorry
theorem first_valid_token_counts : FirstValidTokenCounts entriesOf := sorry
theorem repeat_flag_is_one_step_past_max : RepeatFlagIsOneStepPastMax entriesOf := sorry
theorem title_is_the_visible_words : TitleIsTheVisibleWords entriesOf := sorry
theorem never_lands_on_another_copy : NeverLandsOnAnotherCopy run := sorry
theorem only_the_target_line_changes : OnlyTheTargetLineChanges run := sorry
theorem touches_only_checkbox_and_tokens : TouchesOnlyCheckboxAndTokens run := sorry
theorem reparse_gives_the_acted_task : ReparseGivesTheActedTask run := sorry
theorem everything_else_survives : EverythingElseSurvives run := sorry
theorem edit_is_exact : EditIsExact run := sorry
theorem unchanged_unless_written : UnchangedUnlessWritten run := sorry
theorem act_verdict_is_exact : ActVerdictIsExact run := sorry
theorem writes_when_the_parser_sees_only_the_edit : WritesWhenTheParserSeesOnlyTheEdit run := sorry
theorem bom_is_transparent : BomIsTransparent run := sorry
theorem pending_actions_follow_their_task : PendingActionsFollowTheirTask run := sorry
theorem queued_writes_follow_their_task : QueuedWritesFollowTheirTask run follow := sorry
theorem failure_drops_only_the_same_task : FailureDropsOnlyTheSameTask keep := sorry
theorem actions_edit_only_the_clicked_task : ActionsEditOnlyTheClickedTask session := sorry
theorem strata_alone_cancels_nothing : StrataAloneCancelsNothing session := sorry
theorem every_action_gets_one_result : EveryActionGetsOneResult session := sorry
theorem agenda_follows_the_file : AgendaFollowsTheFile run feed := sorry
theorem every_result_is_reported_once : EveryResultIsReportedOnce run feed := sorry
theorem undo_restores_the_file : UndoRestoresTheFile run := sorry
theorem undo_restores_only_its_own_line : UndoRestoresOnlyItsOwnLine run := sorry
theorem undo_gives_back_the_task : UndoGivesBackTheTask run := sorry
theorem undo_verdict_is_exact : UndoVerdictIsExact run := sorry
theorem dates_round_trip : DatesRoundTrip parseDate formatDate := sorry

end StrataWriteback
