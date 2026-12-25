import AnthologyWriteback.Spec
import AnthologyWriteback.IndexComposition

namespace AnthologyWriteback

def follows_locate_rule : Prop := FollowsLocateRule locate
def entry_is_its_whole_line : Prop := EntryIsItsWholeLine entriesOf
def first_valid_token_counts : Prop := FirstValidTokenCounts entriesOf
def repeat_flag_is_one_step_past_max : Prop := RepeatFlagIsOneStepPastMax entriesOf
def title_is_the_visible_words : Prop := TitleIsTheVisibleWords entriesOf
def never_lands_on_another_copy : Prop := NeverLandsOnAnotherCopy run
def only_the_target_line_changes : Prop := OnlyTheTargetLineChanges run
def touches_only_checkbox_and_tokens : Prop := TouchesOnlyCheckboxAndTokens run
def reparse_gives_the_acted_task : Prop := ReparseGivesTheActedTask run
def everything_else_survives : Prop := EverythingElseSurvives run
def edit_is_exact : Prop := EditIsExact run
def unchanged_unless_written : Prop := UnchangedUnlessWritten run
def act_verdict_is_exact : Prop := ActVerdictIsExact run
def writes_when_the_parser_sees_only_the_edit : Prop := WritesWhenTheParserSeesOnlyTheEdit run
def bom_is_transparent : Prop := BomIsTransparent run
def pending_actions_follow_their_task : Prop := PendingActionsFollowTheirTask run
def queued_writes_follow_their_task : Prop := QueuedWritesFollowTheirTask run follow
def does_exactly_what_was_clicked : Prop := DoesExactlyWhatWasClicked session
def shows_the_file_and_what_waits : Prop := ShowsTheFileAndWhatWaits session
def agenda_follows_the_file : Prop := AgendaFollowsTheFile run feed
def every_result_is_reported_once : Prop := EveryResultIsReportedOnce run feed
def composes_with_index_pending : Prop := ComposesWithIndexPending run wroteOf
def undo_restores_the_file : Prop := UndoRestoresTheFile run
def undo_restores_only_its_own_line : Prop := UndoRestoresOnlyItsOwnLine run
def undo_gives_back_the_task : Prop := UndoGivesBackTheTask run
def undo_verdict_is_exact : Prop := UndoVerdictIsExact run
def dates_round_trip : Prop := DatesRoundTrip parseDate formatDate

end AnthologyWriteback
