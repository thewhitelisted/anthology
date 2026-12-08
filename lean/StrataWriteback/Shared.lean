import StrataAgenda.Shared
import StrataWriteback.WrongFacts
import StrataWriteback.Theorems

namespace StrataWriteback

def sharedDefinitions : List SharedDefinitions.Row := [
  ⟨[`StrataWriteback.bom], `StrataWriteback.bom_is_the_byte_order_mark,
    [`StrataWriteback.Examples.wrong_half_a_mark_fails_byte_order_mark], []⟩,
  ⟨[`StrataWriteback.bomOf, `StrataWriteback.bodyOf], `StrataWriteback.splits_off_the_bom,
    [`StrataWriteback.Examples.wrong_loses_the_bom_fails_splits,
      `StrataWriteback.Examples.wrong_keeps_the_bom_fails_splits], []⟩,
  ⟨[`StrataWriteback.isUtf8], `StrataWriteback.utf8_is_encoded_text,
    [`StrataWriteback.Examples.wrong_accepts_every_byte_fails_encoded], []⟩,
  ⟨[`StrataWriteback.isEol], `StrataWriteback.isEol_is_a_line_ending,
    [`StrataWriteback.Examples.wrong_only_newlines_fails_line_ending], []⟩,
  ⟨[`StrataWriteback.isBlank], `StrataWriteback.isBlank_is_a_space_or_a_tab,
    [`StrataWriteback.Examples.wrong_question_marks_are_blank_fails_space_or_tab], []⟩,
  ⟨[`StrataWriteback.slice], `StrataWriteback.slice_reads_the_bytes_of_the_span,
    [`StrataWriteback.Examples.wrong_one_byte_more_fails_bytes_of_the_span], []⟩,
  ⟨[`StrataWriteback.linesOf], `StrataWriteback.lines_end_at_line_endings,
    [`StrataWriteback.Examples.wrong_lines_at_newlines_fails_lines], []⟩,
  ⟨[`StrataWriteback.copies], `StrataWriteback.copies_counts_whole_lines,
    [`StrataWriteback.Examples.wrong_counts_one_copy_fails_counts], []⟩,
  ⟨[`StrataWriteback.lineStart, `StrataWriteback.lineAt], `StrataWriteback.line_is_the_whole_line,
    [`StrataWriteback.Examples.wrong_start_past_the_end_fails_whole_line,
      `StrataWriteback.Examples.wrong_line_to_the_end_fails_whole_line], []⟩,
  ⟨[`StrataWriteback.lineStop], `StrataWriteback.lineStop_stops_after_the_line,
    [`StrataWriteback.Examples.wrong_stops_at_the_end_fails_stops_after_the_line], []⟩,
  ⟨[`StrataWriteback.lineNumber], `StrataWriteback.numbers_lines_from_the_top,
    [`StrataWriteback.Examples.wrong_every_line_is_first_fails_numbers], []⟩,
  ⟨[`StrataWriteback.storedAt], `StrataWriteback.stores_what_was_seen,
    [`StrataWriteback.Examples.wrong_stores_no_lines_fails_stores], []⟩,
  ⟨[`StrataWriteback.splice], `StrataWriteback.splice_applies_the_last_edit_first,
    [`StrataWriteback.Examples.wrong_splice_in_order_fails_last_first], [`StrataWriteback.spliceFrom]⟩,
  ⟨[`StrataWriteback.isDigit], `StrataWriteback.isDigit_is_a_decimal_digit,
    [`StrataWriteback.Examples.wrong_nine_is_no_digit_fails_decimal_digit], []⟩,
  ⟨[`StrataWriteback.number], `StrataWriteback.number_reads_the_decimal_value,
    [`StrataWriteback.Examples.wrong_reads_backwards_fails_decimal_value], []⟩,
  ⟨[`StrataWriteback.formatDate], `StrataWriteback.writes_year_month_day,
    [`StrataWriteback.Examples.wrong_month_before_year_fails_format], [`StrataWriteback.digit]⟩,
  ⟨[`StrataWriteback.parseDate], `StrataWriteback.reads_year_month_day,
    [`StrataWriteback.Examples.wrong_reads_day_before_month_fails_read_date], []⟩,
  ⟨[`StrataWriteback.parseInterval], `StrataWriteback.reads_count_and_unit,
    [`StrataWriteback.Examples.wrong_no_years_fails_interval],
    [`StrataWriteback.maxCount, `StrataWriteback.parseUnit]⟩,
  ⟨[`StrataWriteback.schedName], `StrataWriteback.schedName_is_the_word_sched,
    [`StrataWriteback.Examples.wrong_the_word_due_fails_word_sched], []⟩,
  ⟨[`StrataWriteback.meaning], `StrataWriteback.tokens_mean_what_they_say,
    [`StrataWriteback.Examples.wrong_forgets_after_fails_meaning],
    [`StrataWriteback.dueName, `StrataWriteback.everyName, `StrataWriteback.afterName]⟩,
  ⟨[`StrataWriteback.ruleInterval], `StrataWriteback.ruleInterval_returns_the_written_interval,
    [`StrataWriteback.Examples.wrong_after_is_100000_years_fails_written_interval], []⟩,
  ⟨[`StrataWriteback.reflag], `StrataWriteback.reflag_changes_only_the_flag,
    [`StrataWriteback.Examples.wrong_flag_drops_the_rule_fails_flag], [`StrataWriteback.stepPastMax]⟩,
  ⟨[`StrataWriteback.TaskSyntax.lineStop, `StrataWriteback.TaskSyntax.lineTokens,
      `StrataWriteback.TaskSyntax.linePriorities], `StrataWriteback.keeps_what_is_on_the_line,
    [`StrataWriteback.Examples.wrong_the_line_stops_at_the_end_fails_on_the_line,
      `StrataWriteback.Examples.wrong_wrapped_lines_count_fails_on_the_line,
      `StrataWriteback.Examples.wrong_wrapped_priorities_count_fails_on_the_line],
    [`StrataWriteback.TaskSyntax.holds]⟩,
  ⟨[`StrataWriteback.schedTokens], `StrataWriteback.schedTokens_lists_the_sched_tokens,
    [`StrataWriteback.Examples.wrong_only_the_first_sched_fails_tokens_that_say], []⟩,
  ⟨[`StrataWriteback.dueTokens], `StrataWriteback.dueTokens_lists_the_due_tokens,
    [`StrataWriteback.Examples.wrong_only_the_first_due_fails_tokens_that_say], []⟩,
  ⟨[`StrataWriteback.repeatTokens], `StrataWriteback.repeatTokens_lists_the_repeat_tokens,
    [`StrataWriteback.Examples.wrong_only_the_first_repeat_fails_tokens_that_say], []⟩,
  ⟨[`StrataWriteback.invalidTokens], `StrataWriteback.invalidTokens_lists_the_invalid_tokens,
    [`StrataWriteback.Examples.wrong_only_the_first_invalid_fails_invalid_tokens], []⟩,
  ⟨[`StrataWriteback.title], `StrataWriteback.title_shows_the_visible_words,
    [`StrataWriteback.Examples.wrong_shows_the_tokens_fails_visible_words], [`StrataWriteback.tidy]⟩,
  ⟨[`StrataWriteback.textKey], `StrataWriteback.textKey_tells_titles_apart,
    [`StrataWriteback.Examples.wrong_length_fails_titles_apart], []⟩,
  ⟨[`StrataWriteback.Facts.offset], `StrataWriteback.offset_is_where_the_task_is,
    [`StrataWriteback.Examples.wrong_the_note_is_the_offset_fails_where_the_task_is], []⟩,
  ⟨[`StrataWriteback.entriesOf], `StrataWriteback.reads_every_task,
    [`StrataWriteback.Examples.wrong_drops_dates_fails_reads_every_task],
    [`StrataWriteback.entryOf, `StrataWriteback.taskOf, `StrataWriteback.TaskSyntax.line,
      `StrataWriteback.TaskSyntax.lineStart]⟩,
  ⟨[`StrataWriteback.tasksOf], `StrataWriteback.lists_the_tasks_of_valid_notes,
    [`StrataWriteback.Examples.wrong_lists_no_dates_fails_lists_tasks], []⟩,
  ⟨[`StrataWriteback.marksIn], `StrataWriteback.marksIn_lists_every_mark,
    [`StrataWriteback.Examples.wrong_forgets_images_fails_lists_marks], []⟩,
  ⟨[`StrataWriteback.reported], `StrataWriteback.reports_every_resolve,
    [`StrataWriteback.Examples.wrong_reports_only_success_fails_reports], []⟩,
  ⟨[`StrataWriteback.aboutOther], `StrataWriteback.aboutOther_is_about_another_note,
    [`StrataWriteback.Examples.wrong_nothing_is_elsewhere_fails_about], []⟩,
  ⟨[`StrataWriteback.Verdict.isWritten], `StrataWriteback.tells_what_was_written,
    [`StrataWriteback.Examples.wrong_refusals_are_written_fails_tells], []⟩,
  ⟨[`StrataWriteback.locate], `StrataWriteback.locate_finds_the_only_match,
    [`StrataWriteback.Examples.wrong_takes_the_first_match_fails_only_match],
    [`StrataWriteback.toLocated]⟩,
  ⟨[`StrataWriteback.tokenOk], `StrataWriteback.checks_the_token_text,
    [`StrataWriteback.Examples.wrong_refuses_tokens_fails_token_text], [`StrataWriteback.lowercase]⟩,
  ⟨[`StrataWriteback.lineOk], `StrataWriteback.checks_an_open_task_line,
    [`StrataWriteback.Examples.wrong_refuses_lines_fails_open_task_line], []⟩,
  ⟨[`StrataWriteback.markAs], `StrataWriteback.marks_the_box,
    [`StrataWriteback.Examples.wrong_marks_the_bracket_fails_marks], []⟩,
  ⟨[`StrataWriteback.schedText], `StrataWriteback.adds_a_sched_token,
    [`StrataWriteback.Examples.wrong_adds_due_fails_sched_token], []⟩,
  ⟨[`StrataWriteback.plans], `StrataWriteback.plans_the_permitted_edits,
    [`StrataWriteback.Examples.wrong_checkbox_first_fails_permitted],
    [`StrataWriteback.setSched, `StrataWriteback.setDue, `StrataWriteback.inOrder,
      `StrataWriteback.lineEnd, `StrataWriteback.cutToken]⟩,
  ⟨[`StrataWriteback.insideLine], `StrataWriteback.insideLine_stays_inside_the_line,
    [`StrataWriteback.Examples.wrong_anywhere_fails_inside], []⟩,
  ⟨[`StrataWriteback.hull], `StrataWriteback.hull_covers_every_edit,
    [`StrataWriteback.Examples.wrong_only_the_first_edit_fails_covers], []⟩,
  ⟨[`StrataWriteback.invert], `StrataWriteback.invert_puts_back,
    [`StrataWriteback.Examples.wrong_old_positions_fails_puts_back], []⟩,
  ⟨[`StrataWriteback.Receipt.place], `StrataWriteback.place_finds_where_the_line_stands,
    [`StrataWriteback.Examples.wrong_same_offset_fails_where_the_line_stands], []⟩,
  ⟨[`StrataWriteback.slide], `StrataWriteback.slide_moves_the_edit,
    [`StrataWriteback.Examples.wrong_stays_put_fails_moves], []⟩,
  ⟨[`StrataWriteback.stopped], `StrataWriteback.stopped_leaves_the_file_as_it_is,
    [`StrataWriteback.Examples.wrong_an_abort_empties_the_file_fails_as_it_is], []⟩,
  ⟨[`StrataWriteback.run], `StrataWriteback.run_carries_out_the_request,
    [`StrataWriteback.Examples.wrong_writes_unsafe_edits_fails_carries_out],
    [`StrataWriteback.runWith, `StrataWriteback.actWith, `StrataWriteback.undoWith,
      `StrataWriteback.commit, `StrataWriteback.safeEdit, `StrataWriteback.sameEncoding,
      `StrataWriteback.expected, `StrataWriteback.movedBy]⟩]

def suite : SharedDefinitions.Suite where
  theorems := `StrataWriteback.Theorems
  buildsOn := StrataAgenda.sharedDefinitions

run_cmd SharedDefinitions.check suite sharedDefinitions

def without (definition : Lean.Name) : List SharedDefinitions.Row :=
  sharedDefinitions.filter (fun row => !row.definitions.contains definition)

def describedBy (definition fact : Lean.Name) : List SharedDefinitions.Row :=
  sharedDefinitions.map (fun row =>
    if row.definitions.contains definition then { row with describedBy := fact } else row)

def coveredByTheFlag : List SharedDefinitions.Row :=
  (without `StrataWriteback.ruleInterval).map (fun row =>
    if row.definitions.contains `StrataWriteback.reflag then
      { row with covers := `StrataWriteback.ruleInterval :: row.covers }
    else row)

run_cmd
  let refuses := SharedDefinitions.refuses suite
  refuses (without `StrataWriteback.isBlank)
    "StrataWriteback.isBlank is shared by the statements and the model, but has no entry"
  refuses (describedBy `StrataWriteback.isBlank `StrataWriteback.no_such_fact)
    "StrataWriteback.no_such_fact does not exist"
  refuses (describedBy `StrataWriteback.isBlank `StrataWriteback.isEol_is_a_line_ending)
    "StrataWriteback.isEol_is_a_line_ending does not describe StrataWriteback.isBlank"
  refuses (describedBy `StrataWriteback.locate `StrataWriteback.follows_locate_rule)
    "StrataWriteback.follows_locate_rule is not proved: it uses [sorryAx]"
  refuses [⟨[`StrataWriteback.bodyOf], `StrataWriteback.splits_off_the_bom,
      [`StrataWriteback.Examples.wrong_keeps_the_bom_fails_splits], [`StrataWriteback.isEol]⟩]
    "StrataWriteback.isEol is not used by [StrataWriteback.bodyOf], so StrataWriteback.splits_off_the_bom cannot cover it"
  refuses coveredByTheFlag
    "StrataWriteback.reflag_changes_only_the_flag describes [StrataWriteback.reflag] with StrataWriteback.ruleInterval, which no earlier entry describes"

end StrataWriteback
