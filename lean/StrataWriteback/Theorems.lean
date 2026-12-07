import StrataWriteback.Spec

set_option warn.sorry false

namespace StrataWriteback

theorem follows_locate_rule : FollowsLocateRule locate := sorry
theorem chosen_stays_under_heading : ChosenStaysUnderHeading locate := sorry
theorem ignores_other_sections : IgnoresOtherSections locate := sorry
theorem offset_wins : OffsetWins locate := sorry
theorem ignores_scan_order : IgnoresScanOrder locate := sorry
theorem unique_line_found_at_any_offset : UniqueLineFoundAtAnyOffset locate := sorry
theorem heading_is_nearest_above : HeadingIsNearestAbove noteOf := sorry
theorem entry_is_its_whole_line : EntryIsItsWholeLine noteOf := sorry
theorem first_valid_token_counts : FirstValidTokenCounts noteOf := sorry
theorem title_is_the_visible_words : TitleIsTheVisibleWords noteOf := sorry
theorem only_the_target_line_changes : OnlyTheTargetLineChanges run := sorry
theorem stays_under_the_stored_heading : StaysUnderTheStoredHeading run := sorry
theorem touches_only_checkbox_and_tokens : TouchesOnlyCheckboxAndTokens run := sorry
theorem reparse_gives_the_acted_task : ReparseGivesTheActedTask run := sorry
theorem everything_else_survives : EverythingElseSurvives run := sorry
theorem edit_is_exact : EditIsExact run := sorry
theorem pending_actions_follow_their_task : PendingActionsFollowTheirTask run := sorry
theorem queued_writes_still_found : QueuedWritesStillFound run := sorry
theorem agenda_follows_the_file : AgendaFollowsTheFile feed := sorry
theorem unchanged_unless_written : UnchangedUnlessWritten run := sorry
theorem act_verdict_is_exact : ActVerdictIsExact run := sorry
theorem writes_when_the_parser_sees_only_the_edit : WritesWhenTheParserSeesOnlyTheEdit run := sorry
theorem undo_restores_the_file : UndoRestoresTheFile run := sorry
theorem undo_restores_only_its_own_line : UndoRestoresOnlyItsOwnLine run := sorry
theorem undo_gives_back_the_task : UndoGivesBackTheTask run := sorry
theorem undo_verdict_is_exact : UndoVerdictIsExact run := sorry
theorem bom_is_transparent : BomIsTransparent run := sorry
theorem dates_round_trip : DatesRoundTrip parseDate formatDate := sorry

end StrataWriteback
