import SharedDefinitions
import StrataWriteback.RunFacts
import StrataWriteback.Theorems

namespace StrataWriteback

def sharedDefinitions : List SharedDefinitions.Row := [
  ⟨[`Strata.isLeap], `Strata.isLeap_iff, []⟩,
  ⟨[`Strata.monthIndex], `Strata.monthIndex_mk, []⟩,
  ⟨[`Strata.daysInMonth], `Strata.daysInMonth_monthIndex, []⟩,
  ⟨[`Strata.Date.Valid], `StrataWriteback.valid_is_a_real_date, []⟩,
  ⟨[`Strata.before], `Strata.before_iff, []⟩,
  ⟨[`Strata.maxDate], `StrataWriteback.maxDate_is_the_last_date, []⟩,
  ⟨[`Strata.nextDay], `StrataWriteback.nextDay_is_the_day_after, []⟩,
  ⟨[`Strata.toDays], `StrataWriteback.toDays_counts_days, []⟩,
  ⟨[`Strata.ofDays], `Strata.ofDays_toDays, []⟩,
  ⟨[`Strata.addDays], `StrataWriteback.addDays_adds_days, []⟩,
  ⟨[`Strata.jump], `StrataWriteback.jump_steps_by_the_unit,
    [`Strata.daysPerUnit, `Strata.monthsPerUnit, `Strata.clampCap, `Strata.capScan,
      `Strata.clampPeriodMonths]⟩,
  ⟨[`Strata.stepsToReach], `StrataWriteback.stepsToReach_counts_steps, [`Strata.atLeastOneCeil]⟩,
  ⟨[`Strata.advance], `StrataWriteback.advance_advances_by_the_rule,
    [`Strata.newPlacement, `Strata.TaskDates.placement, `Strata.place]⟩,
  ⟨[`StrataAgenda.applyAction], `StrataWriteback.acts_as_named,
    [`StrataAgenda.overflows, `StrataAgenda.deferBase]⟩,
  ⟨[`StrataAgenda.actOn], `StrataWriteback.acts_on_the_open_row, []⟩,
  ⟨[`StrataAgenda.Edit.remap], `StrataWriteback.remap_moves_positions, []⟩,
  ⟨[`StrataAgenda.remapPending], `StrataWriteback.remapPending_finds_the_same_task,
    [`StrataAgenda.remapPendingWith]⟩,
  ⟨[`StrataAgenda.dropFrom], `StrataWriteback.dropFrom_drops_the_action, []⟩,
  ⟨[`StrataAgenda.ticketPathOk], `StrataWriteback.ticket_fits_unless_clicked_elsewhere, []⟩,
  ⟨[`StrataAgenda.fileWF, `StrataAgenda.opWF], `StrataWriteback.rows_of_a_note_are_checked,
    [`StrataAgenda.nodupLocs]⟩,
  ⟨[`StrataAgenda.State.display], `StrataWriteback.display_shows_every_waiting_action,
    [`StrataAgenda.replayAt, `StrataAgenda.replayOne]⟩,
  ⟨[`StrataAgenda.specStep], `StrataWriteback.specStep_steps_the_agenda,
    [`StrataAgenda.State.applyFile, `StrataAgenda.State.applyOwn]⟩,
  ⟨[`StrataWriteback.bomOf, `StrataWriteback.bodyOf], `StrataWriteback.splits_off_the_bom,
    [`StrataWriteback.bom]⟩,
  ⟨[`StrataWriteback.isUtf8], `StrataWriteback.utf8_is_encoded_text, []⟩,
  ⟨[`StrataWriteback.isEol], `StrataWriteback.isEol_is_a_line_ending, []⟩,
  ⟨[`StrataWriteback.isBlank], `StrataWriteback.isBlank_is_a_space_or_a_tab, []⟩,
  ⟨[`StrataWriteback.slice], `StrataWriteback.slice_reads_the_bytes_of_the_span, []⟩,
  ⟨[`StrataWriteback.linesOf], `StrataWriteback.lines_end_at_line_endings, []⟩,
  ⟨[`StrataWriteback.copies], `StrataWriteback.copies_counts_whole_lines, []⟩,
  ⟨[`StrataWriteback.lineStart, `StrataWriteback.lineAt], `StrataWriteback.line_is_the_whole_line, []⟩,
  ⟨[`StrataWriteback.lineStop], `StrataWriteback.lineStop_stops_after_the_line, []⟩,
  ⟨[`StrataWriteback.lineNumber], `StrataWriteback.numbers_lines_from_the_top, []⟩,
  ⟨[`StrataWriteback.storedAt], `StrataWriteback.stores_what_was_seen, []⟩,
  ⟨[`StrataWriteback.splice], `StrataWriteback.splice_applies_the_last_edit_first,
    [`StrataWriteback.spliceFrom]⟩,
  ⟨[`StrataWriteback.formatDate], `StrataWriteback.writes_year_month_day, [`StrataWriteback.digit]⟩,
  ⟨[`StrataWriteback.parseDate], `StrataWriteback.reads_year_month_day, []⟩,
  ⟨[`StrataWriteback.parseInterval], `StrataWriteback.reads_count_and_unit,
    [`StrataWriteback.isDigit, `StrataWriteback.number, `StrataWriteback.maxCount,
      `StrataWriteback.parseUnit]⟩,
  ⟨[`StrataWriteback.meaning], `StrataWriteback.tokens_mean_what_they_say,
    [`StrataWriteback.schedName, `StrataWriteback.dueName, `StrataWriteback.everyName,
      `StrataWriteback.afterName]⟩,
  ⟨[`StrataWriteback.ruleInterval], `StrataWriteback.ruleInterval_returns_the_written_interval, []⟩,
  ⟨[`StrataWriteback.reflag], `StrataWriteback.reflag_changes_only_the_flag,
    [`StrataWriteback.stepPastMax, `StrataAgenda.Task.placement]⟩,
  ⟨[`StrataWriteback.TaskSyntax.lineStop, `StrataWriteback.TaskSyntax.lineTokens,
      `StrataWriteback.TaskSyntax.linePriorities], `StrataWriteback.keeps_what_is_on_the_line,
    [`StrataWriteback.TaskSyntax.holds]⟩,
  ⟨[`StrataWriteback.title], `StrataWriteback.title_shows_the_visible_words, [`StrataWriteback.tidy]⟩,
  ⟨[`StrataWriteback.textKey], `StrataWriteback.textKey_tells_titles_apart, []⟩,
  ⟨[`StrataWriteback.Facts.offset], `StrataWriteback.offset_is_where_the_task_is, []⟩,
  ⟨[`StrataWriteback.entriesOf], `StrataWriteback.reads_every_task,
    [`StrataWriteback.entryOf, `StrataWriteback.taskOf, `StrataWriteback.TaskSyntax.line,
      `StrataWriteback.TaskSyntax.lineStart]⟩,
  ⟨[`StrataWriteback.tasksOf], `StrataWriteback.lists_the_tasks_of_valid_notes, []⟩,
  ⟨[`StrataWriteback.marksIn], `StrataWriteback.marksIn_lists_every_mark, []⟩,
  ⟨[`StrataWriteback.reported], `StrataWriteback.reports_every_resolve, []⟩,
  ⟨[`StrataWriteback.aboutOther], `StrataWriteback.aboutOther_is_about_another_note, []⟩,
  ⟨[`StrataWriteback.Verdict.isWritten], `StrataWriteback.tells_what_was_written, []⟩,
  ⟨[`StrataWriteback.locate], `StrataWriteback.locate_finds_the_only_match,
    [`StrataWriteback.toLocated]⟩,
  ⟨[`StrataWriteback.tokenOk], `StrataWriteback.checks_the_token_text, [`StrataWriteback.lowercase]⟩,
  ⟨[`StrataWriteback.lineOk], `StrataWriteback.checks_an_open_task_line, []⟩,
  ⟨[`StrataWriteback.markAs], `StrataWriteback.marks_the_box, []⟩,
  ⟨[`StrataWriteback.schedText], `StrataWriteback.adds_a_sched_token, []⟩,
  ⟨[`StrataWriteback.plans], `StrataWriteback.plans_the_permitted_edits,
    [`StrataWriteback.setSched, `StrataWriteback.setDue, `StrataWriteback.inOrder,
      `StrataWriteback.lineEnd, `StrataWriteback.cutToken, `StrataWriteback.schedTokens,
      `StrataWriteback.dueTokens, `StrataWriteback.repeatTokens, `StrataWriteback.invalidTokens]⟩,
  ⟨[`StrataWriteback.insideLine], `StrataWriteback.insideLine_stays_inside_the_line, []⟩,
  ⟨[`StrataWriteback.hull], `StrataWriteback.hull_covers_every_edit, []⟩,
  ⟨[`StrataWriteback.invert], `StrataWriteback.invert_puts_back, []⟩,
  ⟨[`StrataWriteback.Receipt.place], `StrataWriteback.place_finds_where_the_line_stands, []⟩,
  ⟨[`StrataWriteback.slide], `StrataWriteback.slide_moves_the_edit, []⟩,
  ⟨[`StrataWriteback.run], `StrataWriteback.run_carries_out_the_request,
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
    "StrataWriteback.isEol_is_a_line_ending does not mention StrataWriteback.isBlank"
  refuses (describedBy `StrataWriteback.locate `StrataWriteback.follows_locate_rule)
    "StrataWriteback.follows_locate_rule is not proved: it uses [sorryAx]"
  refuses [⟨[`StrataWriteback.bodyOf], `StrataWriteback.splits_off_the_bom, [`StrataWriteback.isEol]⟩]
    "StrataWriteback.isEol is not used by [StrataWriteback.bodyOf], so StrataWriteback.splits_off_the_bom cannot cover it"
  refuses coveredByTheFlag
    "StrataWriteback.reflag_changes_only_the_flag describes [StrataWriteback.reflag] with StrataWriteback.ruleInterval, which no earlier entry describes"

end StrataWriteback
