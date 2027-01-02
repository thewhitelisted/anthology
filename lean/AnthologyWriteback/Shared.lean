import AnthologyAgenda.Shared
import AnthologyIndex.Shared
import AnthologyWriteback.WrongFacts
import AnthologyWriteback.Theorems

namespace AnthologyWriteback

def sharedDefinitions : List SharedDefinitions.Row := [
  ⟨[`AnthologyWriteback.bom], `AnthologyWriteback.bom_is_the_byte_order_mark,
    [`AnthologyWriteback.Examples.wrong_half_a_mark_fails_byte_order_mark], []⟩,
  ⟨[`AnthologyWriteback.bomOf, `AnthologyWriteback.bodyOf], `AnthologyWriteback.splits_off_the_bom,
    [`AnthologyWriteback.Examples.wrong_loses_the_bom_fails_splits,
      `AnthologyWriteback.Examples.wrong_keeps_the_bom_fails_splits], []⟩,
  ⟨[`AnthologyWriteback.isUtf8], `AnthologyWriteback.utf8_is_encoded_text,
    [`AnthologyWriteback.Examples.wrong_accepts_every_byte_fails_encoded], []⟩,
  ⟨[`AnthologyWriteback.isEol], `AnthologyWriteback.isEol_is_a_line_ending,
    [`AnthologyWriteback.Examples.wrong_only_newlines_fails_line_ending], []⟩,
  ⟨[`AnthologyWriteback.isBlank], `AnthologyWriteback.isBlank_is_a_space_or_a_tab,
    [`AnthologyWriteback.Examples.wrong_question_marks_are_blank_fails_space_or_tab], []⟩,
  ⟨[`AnthologyWriteback.slice], `AnthologyWriteback.slice_reads_the_bytes_of_the_span,
    [`AnthologyWriteback.Examples.wrong_one_byte_more_fails_bytes_of_the_span], []⟩,
  ⟨[`AnthologyWriteback.linesOf], `AnthologyWriteback.lines_end_at_line_endings,
    [`AnthologyWriteback.Examples.wrong_lines_at_newlines_fails_lines], []⟩,
  ⟨[`AnthologyWriteback.copies], `AnthologyWriteback.copies_counts_whole_lines,
    [`AnthologyWriteback.Examples.wrong_counts_one_copy_fails_counts], []⟩,
  ⟨[`AnthologyWriteback.lineStart, `AnthologyWriteback.lineAt], `AnthologyWriteback.line_is_the_whole_line,
    [`AnthologyWriteback.Examples.wrong_start_past_the_end_fails_whole_line,
      `AnthologyWriteback.Examples.wrong_line_to_the_end_fails_whole_line], []⟩,
  ⟨[`AnthologyWriteback.lineStop], `AnthologyWriteback.lineStop_stops_after_the_line,
    [`AnthologyWriteback.Examples.wrong_stops_at_the_end_fails_stops_after_the_line], []⟩,
  ⟨[`AnthologyWriteback.lineNumber], `AnthologyWriteback.numbers_lines_from_the_top,
    [`AnthologyWriteback.Examples.wrong_every_line_is_first_fails_numbers], []⟩,
  ⟨[`AnthologyWriteback.storedAt], `AnthologyWriteback.stores_what_was_seen,
    [`AnthologyWriteback.Examples.wrong_stores_no_lines_fails_stores], []⟩,
  ⟨[`AnthologyWriteback.splice], `AnthologyWriteback.splice_applies_the_last_edit_first,
    [`AnthologyWriteback.Examples.wrong_splice_in_order_fails_last_first], [`AnthologyWriteback.spliceFrom]⟩,
  ⟨[`AnthologyWriteback.isDigit], `AnthologyWriteback.isDigit_is_a_decimal_digit,
    [`AnthologyWriteback.Examples.wrong_nine_is_no_digit_fails_decimal_digit], []⟩,
  ⟨[`AnthologyWriteback.number], `AnthologyWriteback.number_reads_the_decimal_value,
    [`AnthologyWriteback.Examples.wrong_reads_backwards_fails_decimal_value], []⟩,
  ⟨[`AnthologyWriteback.formatDate], `AnthologyWriteback.writes_year_month_day,
    [`AnthologyWriteback.Examples.wrong_month_before_year_fails_format], [`AnthologyWriteback.digit]⟩,
  ⟨[`AnthologyWriteback.parseDate], `AnthologyWriteback.reads_year_month_day,
    [`AnthologyWriteback.Examples.wrong_reads_day_before_month_fails_read_date], []⟩,
  ⟨[`AnthologyWriteback.maxCount], `AnthologyWriteback.maxCount_fits_in_thirty_two_bits,
    [`AnthologyWriteback.Examples.wrong_sixteen_bits_fails_thirty_two], []⟩,
  ⟨[`AnthologyWriteback.parseInterval], `AnthologyWriteback.reads_count_and_unit,
    [`AnthologyWriteback.Examples.wrong_no_years_fails_interval],
    [`AnthologyWriteback.parseUnit]⟩,
  ⟨[`AnthologyWriteback.formatInterval], `AnthologyWriteback.writes_count_and_unit,
    [`AnthologyWriteback.Examples.wrong_unit_first_fails_count_and_unit], [`AnthologyWriteback.unitByte]⟩,
  ⟨[`AnthologyWriteback.schedName], `AnthologyWriteback.schedName_is_the_word_sched,
    [`AnthologyWriteback.Examples.wrong_the_word_due_fails_word_sched], []⟩,
  ⟨[`AnthologyWriteback.dueName], `AnthologyWriteback.dueName_is_the_word_due,
    [`AnthologyWriteback.Examples.wrong_the_word_sched_fails_word_due], []⟩,
  ⟨[`AnthologyWriteback.everyName], `AnthologyWriteback.everyName_is_the_word_every,
    [`AnthologyWriteback.Examples.wrong_the_word_after_fails_word_every], []⟩,
  ⟨[`AnthologyWriteback.afterName], `AnthologyWriteback.afterName_is_the_word_after,
    [`AnthologyWriteback.Examples.wrong_the_word_every_fails_word_after], []⟩,
  ⟨[`AnthologyWriteback.meaning], `AnthologyWriteback.tokens_mean_what_they_say,
    [`AnthologyWriteback.Examples.wrong_forgets_after_fails_meaning], []⟩,
  ⟨[`AnthologyWriteback.ruleInterval], `AnthologyWriteback.ruleInterval_returns_the_written_interval,
    [`AnthologyWriteback.Examples.wrong_after_is_100000_years_fails_written_interval], []⟩,
  ⟨[`AnthologyWriteback.reflag], `AnthologyWriteback.reflag_changes_only_the_flag,
    [`AnthologyWriteback.Examples.wrong_flag_drops_the_rule_fails_flag], [`AnthologyWriteback.stepPastMax]⟩,
  ⟨[`AnthologyWriteback.TaskSyntax.lineStop, `AnthologyWriteback.TaskSyntax.lineTokens,
      `AnthologyWriteback.TaskSyntax.linePriorities], `AnthologyWriteback.keeps_what_is_on_the_line,
    [`AnthologyWriteback.Examples.wrong_the_line_stops_at_the_end_fails_on_the_line,
      `AnthologyWriteback.Examples.wrong_wrapped_lines_count_fails_on_the_line,
      `AnthologyWriteback.Examples.wrong_wrapped_priorities_count_fails_on_the_line],
    [`AnthologyWriteback.TaskSyntax.holds]⟩,
  ⟨[`AnthologyWriteback.schedTokens], `AnthologyWriteback.schedTokens_lists_the_sched_tokens,
    [`AnthologyWriteback.Examples.wrong_only_the_first_sched_fails_tokens_that_say], []⟩,
  ⟨[`AnthologyWriteback.dueTokens], `AnthologyWriteback.dueTokens_lists_the_due_tokens,
    [`AnthologyWriteback.Examples.wrong_only_the_first_due_fails_tokens_that_say], []⟩,
  ⟨[`AnthologyWriteback.repeatTokens], `AnthologyWriteback.repeatTokens_lists_the_repeat_tokens,
    [`AnthologyWriteback.Examples.wrong_only_the_first_repeat_fails_tokens_that_say], []⟩,
  ⟨[`AnthologyWriteback.invalidTokens], `AnthologyWriteback.invalidTokens_lists_the_invalid_tokens,
    [`AnthologyWriteback.Examples.wrong_only_the_first_invalid_fails_invalid_tokens], []⟩,
  ⟨[`AnthologyWriteback.title], `AnthologyWriteback.title_shows_the_visible_words,
    [`AnthologyWriteback.Examples.wrong_shows_the_tokens_fails_visible_words], [`AnthologyWriteback.tidy]⟩,
  ⟨[`AnthologyWriteback.textKey], `AnthologyWriteback.textKey_tells_titles_apart,
    [`AnthologyWriteback.Examples.wrong_length_fails_titles_apart], []⟩,
  ⟨[`AnthologyWriteback.Facts.offset], `AnthologyWriteback.offset_is_where_the_task_is,
    [`AnthologyWriteback.Examples.wrong_the_note_is_the_offset_fails_where_the_task_is], []⟩,
  ⟨[`AnthologyWriteback.entriesOf], `AnthologyWriteback.reads_every_task,
    [`AnthologyWriteback.Examples.wrong_drops_dates_fails_reads_every_task],
    [`AnthologyWriteback.entryOf, `AnthologyWriteback.taskOf, `AnthologyWriteback.TaskSyntax.line,
      `AnthologyWriteback.TaskSyntax.lineStart]⟩,
  ⟨[`AnthologyWriteback.tasksOf], `AnthologyWriteback.lists_the_tasks_of_valid_notes,
    [`AnthologyWriteback.Examples.wrong_lists_no_dates_fails_lists_tasks], []⟩,
  ⟨[`AnthologyWriteback.marksIn], `AnthologyWriteback.marksIn_lists_every_mark,
    [`AnthologyWriteback.Examples.wrong_forgets_images_fails_lists_marks], []⟩,
  ⟨[`AnthologyWriteback.reported], `AnthologyWriteback.reports_every_resolve,
    [`AnthologyWriteback.Examples.wrong_reports_only_success_fails_reports], []⟩,
  ⟨[`AnthologyWriteback.aboutOther], `AnthologyWriteback.aboutOther_is_about_another_note,
    [`AnthologyWriteback.Examples.wrong_nothing_is_elsewhere_fails_about], []⟩,
  ⟨[`AnthologyWriteback.Verdict.isWritten], `AnthologyWriteback.tells_what_was_written,
    [`AnthologyWriteback.Examples.wrong_refusals_are_written_fails_tells], []⟩,
  ⟨[`AnthologyWriteback.locate], `AnthologyWriteback.locate_finds_the_only_match,
    [`AnthologyWriteback.Examples.wrong_takes_the_first_match_fails_only_match],
    [`AnthologyWriteback.toLocated]⟩,
  ⟨[`AnthologyWriteback.lowercase], `AnthologyWriteback.lowercase_is_a_small_letter,
    [`AnthologyWriteback.Examples.wrong_no_z_fails_small_letter], []⟩,
  ⟨[`AnthologyWriteback.tokenOk], `AnthologyWriteback.checks_the_token_text,
    [`AnthologyWriteback.Examples.wrong_refuses_tokens_fails_token_text], []⟩,
  ⟨[`AnthologyWriteback.lineOk], `AnthologyWriteback.checks_an_open_task_line,
    [`AnthologyWriteback.Examples.wrong_refuses_lines_fails_open_task_line], []⟩,
  ⟨[`AnthologyWriteback.markAs], `AnthologyWriteback.marks_the_box,
    [`AnthologyWriteback.Examples.wrong_marks_the_bracket_fails_marks], []⟩,
  ⟨[`AnthologyWriteback.schedText], `AnthologyWriteback.adds_a_sched_token,
    [`AnthologyWriteback.Examples.wrong_adds_due_fails_sched_token], []⟩,
  ⟨[`AnthologyWriteback.plans], `AnthologyWriteback.plans_the_permitted_edits,
    [`AnthologyWriteback.Examples.wrong_checkbox_first_fails_permitted],
    [`AnthologyWriteback.setSched, `AnthologyWriteback.setDue, `AnthologyWriteback.inOrder,
      `AnthologyWriteback.lineEnd, `AnthologyWriteback.cutToken,
      `AnthologyWriteback.insertToken, `AnthologyWriteback.putRule, `AnthologyWriteback.putRepeat,
      `AnthologyWriteback.repeatFirst,
      `AnthologyWriteback.putDue, `AnthologyWriteback.ruleName, `AnthologyWriteback.ruleText,
      `AnthologyWriteback.dueText]⟩,
  ⟨[`AnthologyWriteback.insideLine], `AnthologyWriteback.insideLine_stays_inside_the_line,
    [`AnthologyWriteback.Examples.wrong_anywhere_fails_inside], []⟩,
  ⟨[`AnthologyWriteback.hull], `AnthologyWriteback.hull_covers_every_edit,
    [`AnthologyWriteback.Examples.wrong_only_the_first_edit_fails_covers], []⟩,
  ⟨[`AnthologyWriteback.invert], `AnthologyWriteback.invert_puts_back,
    [`AnthologyWriteback.Examples.wrong_old_positions_fails_puts_back], []⟩,
  ⟨[`AnthologyWriteback.Receipt.place], `AnthologyWriteback.place_finds_where_the_line_stands,
    [`AnthologyWriteback.Examples.wrong_same_offset_fails_where_the_line_stands], []⟩,
  ⟨[`AnthologyWriteback.slide], `AnthologyWriteback.slide_moves_the_edit,
    [`AnthologyWriteback.Examples.wrong_stays_put_fails_moves], []⟩,
  ⟨[`AnthologyWriteback.stopped], `AnthologyWriteback.stopped_leaves_the_file_as_it_is,
    [`AnthologyWriteback.Examples.wrong_an_abort_empties_the_file_fails_as_it_is], []⟩,
  ⟨[`AnthologyWriteback.run], `AnthologyWriteback.run_carries_out_the_request,
    [`AnthologyWriteback.Examples.wrong_writes_unsafe_edits_fails_carries_out],
    [`AnthologyWriteback.runWith, `AnthologyWriteback.actWith, `AnthologyWriteback.undoWith,
      `AnthologyWriteback.commit, `AnthologyWriteback.safeEdit, `AnthologyWriteback.sameEncoding,
      `AnthologyWriteback.expected, `AnthologyWriteback.movedBy]⟩]

def suite : SharedDefinitions.Suite where
  theorems := `AnthologyWriteback.Theorems
  model := [`AnthologyIndex.stepWith]
  buildsOn := AnthologyAgenda.sharedDefinitions ++ AnthologyIndex.sharedDefinitions

run_cmd SharedDefinitions.check suite sharedDefinitions

def without (definition : Lean.Name) : List SharedDefinitions.Row :=
  sharedDefinitions.filter (fun row => !row.definitions.contains definition)

def describedBy (definition fact : Lean.Name) : List SharedDefinitions.Row :=
  sharedDefinitions.map (fun row =>
    if row.definitions.contains definition then { row with describedBy := fact } else row)

def coveredByTheFlag : List SharedDefinitions.Row :=
  (without `AnthologyWriteback.ruleInterval).map (fun row =>
    if row.definitions.contains `AnthologyWriteback.reflag then
      { row with covers := `AnthologyWriteback.ruleInterval :: row.covers }
    else row)

run_cmd
  let refuses := SharedDefinitions.refuses suite
  refuses (without `AnthologyWriteback.isBlank)
    "AnthologyWriteback.isBlank is shared by the statements and the model, but has no entry"
  refuses (describedBy `AnthologyWriteback.isBlank `AnthologyWriteback.no_such_fact)
    "AnthologyWriteback.no_such_fact does not exist"
  refuses (describedBy `AnthologyWriteback.isBlank `AnthologyWriteback.isEol_is_a_line_ending)
    "AnthologyWriteback.isEol_is_a_line_ending does not describe AnthologyWriteback.isBlank"
  refuses (describedBy `AnthologyWriteback.locate `AnthologyWriteback.FollowsLocateRule)
    "AnthologyWriteback.FollowsLocateRule is not a theorem"
  refuses [⟨[`AnthologyWriteback.bodyOf], `AnthologyWriteback.splits_off_the_bom,
      [`AnthologyWriteback.Examples.wrong_keeps_the_bom_fails_splits], [`AnthologyWriteback.isEol]⟩]
    "AnthologyWriteback.isEol is not used by [AnthologyWriteback.bodyOf], so AnthologyWriteback.splits_off_the_bom cannot cover it"
  refuses coveredByTheFlag
    "AnthologyWriteback.reflag_changes_only_the_flag describes [AnthologyWriteback.reflag] with AnthologyWriteback.ruleInterval, which no earlier entry describes"

end AnthologyWriteback
