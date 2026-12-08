import SharedDefinitions.Refusals
import StrataWriteback.WrongFacts
import StrataWriteback.Theorems

namespace StrataWriteback

def sharedDefinitions : List SharedDefinitions.Row := [
  ⟨[`Strata.isLeap], `StrataWriteback.isLeap_is_a_leap_year,
    [`StrataWriteback.Examples.wrong_2000_is_no_leap_year_fails_leap_year], []⟩,
  ⟨[`Strata.monthIndex], `StrataWriteback.monthIndex_numbers_the_months,
    [`StrataWriteback.Examples.wrong_months_from_one_fails_numbers_months], []⟩,
  ⟨[`Strata.daysInMonth], `StrataWriteback.daysInMonth_gives_the_length,
    [`StrataWriteback.Examples.wrong_september_has_31_days_fails_length], []⟩,
  ⟨[`Strata.Date.Valid], `StrataWriteback.valid_is_a_real_date,
    [`StrataWriteback.Examples.wrong_thirty_one_days_fails_real_date], []⟩,
  ⟨[`Strata.before], `StrataWriteback.before_compares_year_month_day,
    [`StrataWriteback.Examples.wrong_a_date_before_itself_fails_compares], []⟩,
  ⟨[`Strata.maxDate], `StrataWriteback.maxDate_is_the_last_date,
    [`StrataWriteback.Examples.wrong_a_day_early_fails_last_date], []⟩,
  ⟨[`Strata.nextDay], `StrataWriteback.nextDay_is_the_day_after,
    [`StrataWriteback.Examples.wrong_skips_a_day_fails_day_after], []⟩,
  ⟨[`Strata.toDays], `StrataWriteback.toDays_counts_days,
    [`StrataWriteback.Examples.wrong_thirty_day_months_fails_counts_days], []⟩,
  ⟨[`Strata.ofDays], `StrataWriteback.ofDays_reads_the_day_number_back,
    [`StrataWriteback.Examples.wrong_a_day_late_fails_day_number_back], []⟩,
  ⟨[`Strata.addDays], `StrataWriteback.addDays_adds_days,
    [`StrataWriteback.Examples.wrong_runs_past_the_month_fails_adds_days], []⟩,
  ⟨[`Strata.jump], `StrataWriteback.jump_steps_by_the_unit,
    [`StrataWriteback.Examples.wrong_eight_day_week_fails_steps_by_the_unit],
    [`Strata.daysPerUnit, `Strata.monthsPerUnit, `Strata.clampCap, `Strata.capScan,
      `Strata.clampPeriodMonths]⟩,
  ⟨[`Strata.stepsToReach], `StrataWriteback.stepsToReach_counts_steps,
    [`StrataWriteback.Examples.wrong_one_step_too_many_fails_counts_steps],
    [`Strata.atLeastOneCeil]⟩,
  ⟨[`Strata.advance], `StrataWriteback.advance_advances_by_the_rule,
    [`StrataWriteback.Examples.wrong_due_stays_fails_advances_by_the_rule],
    [`Strata.newPlacement, `Strata.TaskDates.placement, `Strata.place]⟩,
  ⟨[`StrataAgenda.applyAction], `StrataWriteback.acts_as_named,
    [`StrataWriteback.Examples.wrong_cancel_completes_fails_acts],
    [`StrataAgenda.overflows, `StrataAgenda.deferBase]⟩,
  ⟨[`StrataAgenda.actOn], `StrataWriteback.acts_on_the_open_row,
    [`StrataWriteback.Examples.wrong_acts_on_closed_rows_fails_open_row], []⟩,
  ⟨[`StrataAgenda.Edit.remap], `StrataWriteback.remap_moves_positions,
    [`StrataWriteback.Examples.wrong_legacy_remap_fails_moves_positions], []⟩,
  ⟨[`StrataAgenda.remapPending], `StrataWriteback.remapPending_finds_the_same_task,
    [`StrataWriteback.Examples.wrong_any_title_fails_same_task], [`StrataAgenda.remapPendingWith]⟩,
  ⟨[`StrataAgenda.dropFrom], `StrataWriteback.dropFrom_drops_the_action,
    [`StrataWriteback.Examples.wrong_drops_only_itself_fails_drops_later], []⟩,
  ⟨[`StrataAgenda.ticketPathOk], `StrataWriteback.ticket_fits_unless_clicked_elsewhere,
    [`StrataWriteback.Examples.wrong_any_path_fits_fails_clicked_elsewhere], []⟩,
  ⟨[`StrataAgenda.fileWF, `StrataAgenda.opWF], `StrataWriteback.rows_of_a_note_are_checked,
    [`StrataWriteback.Examples.wrong_two_rows_on_a_line_fails_checks_rows,
      `StrataWriteback.Examples.wrong_a_written_note_is_not_checked_fails_checks_rows],
    [`StrataAgenda.nodupLocs]⟩,
  ⟨[`StrataAgenda.State.display], `StrataWriteback.display_shows_every_waiting_action,
    [`StrataWriteback.Examples.wrong_shows_the_disk_fails_waiting_action],
    [`StrataAgenda.replayAt, `StrataAgenda.replayOne]⟩,
  ⟨[`StrataAgenda.specStep], `StrataWriteback.specStep_steps_the_agenda,
    [`StrataWriteback.Examples.wrong_a_refresh_keeps_actions_fails_steps_the_agenda],
    [`StrataAgenda.State.applyFile, `StrataAgenda.State.applyOwn]⟩,
  ⟨[`StrataWriteback.bomOf, `StrataWriteback.bodyOf], `StrataWriteback.splits_off_the_bom,
    [`StrataWriteback.Examples.wrong_loses_the_bom_fails_splits,
      `StrataWriteback.Examples.wrong_keeps_the_bom_fails_splits], [`StrataWriteback.bom]⟩,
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
    [`StrataWriteback.Examples.wrong_splice_in_order_fails_last_first],
    [`StrataWriteback.spliceFrom]⟩,
  ⟨[`StrataWriteback.formatDate], `StrataWriteback.writes_year_month_day,
    [`StrataWriteback.Examples.wrong_month_before_year_fails_format], [`StrataWriteback.digit]⟩,
  ⟨[`StrataWriteback.parseDate], `StrataWriteback.reads_year_month_day,
    [`StrataWriteback.Examples.wrong_reads_day_before_month_fails_read_date], []⟩,
  ⟨[`StrataWriteback.parseInterval], `StrataWriteback.reads_count_and_unit,
    [`StrataWriteback.Examples.wrong_no_years_fails_interval],
    [`StrataWriteback.isDigit, `StrataWriteback.number, `StrataWriteback.maxCount,
      `StrataWriteback.parseUnit]⟩,
  ⟨[`StrataWriteback.meaning], `StrataWriteback.tokens_mean_what_they_say,
    [`StrataWriteback.Examples.wrong_forgets_after_fails_meaning],
    [`StrataWriteback.schedName, `StrataWriteback.dueName, `StrataWriteback.everyName,
      `StrataWriteback.afterName]⟩,
  ⟨[`StrataWriteback.ruleInterval], `StrataWriteback.ruleInterval_returns_the_written_interval,
    [`StrataWriteback.Examples.wrong_after_is_100000_years_fails_written_interval], []⟩,
  ⟨[`StrataWriteback.reflag], `StrataWriteback.reflag_changes_only_the_flag,
    [`StrataWriteback.Examples.wrong_flag_drops_the_rule_fails_flag],
    [`StrataWriteback.stepPastMax, `StrataAgenda.Task.placement]⟩,
  ⟨[`StrataWriteback.TaskSyntax.lineStop, `StrataWriteback.TaskSyntax.lineTokens,
      `StrataWriteback.TaskSyntax.linePriorities], `StrataWriteback.keeps_what_is_on_the_line,
    [`StrataWriteback.Examples.wrong_the_line_stops_at_the_end_fails_on_the_line,
      `StrataWriteback.Examples.wrong_wrapped_lines_count_fails_on_the_line,
      `StrataWriteback.Examples.wrong_wrapped_priorities_count_fails_on_the_line],
    [`StrataWriteback.TaskSyntax.holds]⟩,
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
      `StrataWriteback.lineEnd, `StrataWriteback.cutToken, `StrataWriteback.schedTokens,
      `StrataWriteback.dueTokens, `StrataWriteback.repeatTokens, `StrataWriteback.invalidTokens]⟩,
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
  ⟨[`StrataWriteback.run], `StrataWriteback.run_carries_out_the_request,
    [`StrataWriteback.Examples.wrong_writes_unsafe_edits_fails_carries_out],
    [`StrataWriteback.runWith, `StrataWriteback.actWith, `StrataWriteback.undoWith,
      `StrataWriteback.commit, `StrataWriteback.stopped, `StrataWriteback.safeEdit,
      `StrataWriteback.sameEncoding, `StrataWriteback.expected, `StrataWriteback.movedBy]⟩]

run_cmd SharedDefinitions.check `StrataWriteback.Theorems sharedDefinitions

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
  let refuses := SharedDefinitions.refuses `StrataWriteback.Theorems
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
