import AnthologyWriteback.Spec
import AnthologyWriteback.IndexComposition
import AnthologyWriteback.BasicProofs
import AnthologyWriteback.RunProofs
import AnthologyWriteback.UndoProofs
import AnthologyWriteback.CompositionProofs
import AnthologyWriteback.WriteProofs
import AnthologyWriteback.HelperFacts
import AnthologyWriteback.SessionWriteProofs
import AnthologyWriteback.SetOutside

namespace AnthologyWriteback

theorem follows_locate_rule : FollowsLocateRule locate := follows_locate_rule_proof
theorem entry_is_its_whole_line : EntryIsItsWholeLine entriesOf := entry_is_its_whole_line_proof
theorem first_valid_token_counts : FirstValidTokenCounts entriesOf := first_valid_token_counts_proof
theorem repeat_flag_is_one_step_past_max : RepeatFlagIsOneStepPastMax entriesOf :=
  repeat_flag_is_one_step_past_max_proof
theorem title_is_the_visible_words : TitleIsTheVisibleWords entriesOf :=
  title_is_the_visible_words_proof
theorem never_lands_on_another_copy : NeverLandsOnAnotherCopy run :=
  never_lands_on_another_copy_proof
theorem only_the_target_line_changes : OnlyTheTargetLineChanges run :=
  only_the_target_line_changes_proof
theorem touches_only_checkbox_and_tokens : TouchesOnlyCheckboxAndTokens run :=
  touches_only_checkbox_and_tokens_proof
theorem reparse_gives_the_acted_task : ReparseGivesTheActedTask run :=
  reparse_gives_the_acted_task_proof
theorem everything_else_survives : EverythingElseSurvives run := everything_else_survives_proof
theorem edit_is_exact : EditIsExact run := edit_is_exact_proof
theorem unchanged_unless_written : UnchangedUnlessWritten run := unchanged_unless_written_proof
theorem act_verdict_is_exact : ActVerdictIsExact run := act_verdict_is_exact_proof
theorem writes_when_the_parser_sees_only_the_edit : WritesWhenTheParserSeesOnlyTheEdit run :=
  writes_when_the_parser_sees_only_the_edit_proof
theorem bom_is_transparent : BomIsTransparent run := bom_is_transparent_proof
theorem pending_actions_follow_their_task : PendingActionsFollowTheirTask run :=
  pending_actions_follow_their_task_proof
theorem queued_writes_follow_their_task : QueuedWritesFollowTheirTask run follow :=
  queued_writes_follow_their_task_proof
theorem does_exactly_what_was_clicked : DoesExactlyWhatWasClicked session :=
  does_exactly_what_was_clicked_proof
theorem shows_the_file_and_what_waits : ShowsTheFileAndWhatWaits session :=
  shows_the_file_and_what_waits_proof
theorem agenda_follows_the_file : AgendaFollowsTheFile run feed := agenda_follows_the_file_proof
theorem every_result_is_reported_once : EveryResultIsReportedOnce run feed :=
  every_result_is_reported_once_proof
theorem composes_with_index_pending : ComposesWithIndexPending run wroteOf :=
  composes_with_index_pending_proof
theorem undo_restores_the_file : UndoRestoresTheFile run := undo_restores_the_file_proof
theorem undo_restores_only_its_own_line : UndoRestoresOnlyItsOwnLine run :=
  undo_restores_only_its_own_line_proof
theorem undo_gives_back_the_task : UndoGivesBackTheTask run := undo_gives_back_the_task_proof
theorem undo_verdict_is_exact : UndoVerdictIsExact run := undo_verdict_is_exact_proof
theorem dates_round_trip : DatesRoundTrip parseDate formatDate := dates_round_trip_proof
theorem the_new_value_counts : TheNewValueCounts run := the_new_value_counts_proof
theorem adds_no_second_token : AddsNoSecondToken run := adds_no_second_token_proof
theorem leaves_the_rest_of_the_task : LeavesTheRestOfTheTask run :=
  leaves_the_rest_of_the_task_proof
theorem only_the_tokens_change : OnlyTheTokensChange run := only_the_tokens_change_proof
theorem refusal_changes_nothing : RefusalChangesNothing run := refusal_changes_nothing_proof
theorem never_writes_an_impossible_value : NeverWritesAnImpossibleValue run :=
  never_writes_an_impossible_value_proof
theorem intervals_round_trip : IntervalsRoundTrip parseInterval formatInterval :=
  intervals_round_trip_proof

end AnthologyWriteback
