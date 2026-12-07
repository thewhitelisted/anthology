import StrataWriteback.Examples

namespace StrataWriteback.Examples

open Strata StrataAgenda StrataWriteback
open StrataParse (Span)

def offsetFound : Located → Option Nat
  | .found e => some e.offset
  | _ => none

theorem sat_locate_every_branch :
    (note twice).entries.Nodup ∧ OneTaskPerLine (note twice).entries ∧
      offsetFound (locate (note twice) (gym 16 "Mon")) = some 16 ∧
      offsetFound (locate (note twice) (gym 12 "Mon")) = some 16 ∧
      offsetFound (locate (note twice) (gym 10 "Mon")) = some 6 ∧
      locate (note twice) (gym 11 "Mon") = .ambiguous ∧
      locate (note twice) ⟨6, b "- [ ] Swim", some (b "Mon")⟩ = .notFound := by
  decide +kernel

theorem sat_offset_wins :
    OneTaskPerLine (note week).entries ∧
      ∃ e ∈ (note week).entries, Counts (note week) (gym 22 "Tue") e ∧
        e.offset = (gym 22 "Tue").offset := by
  decide +kernel

theorem sat_deleted_monday_keeps_tuesday :
    Stands (note weekWithoutMonday) (gym 22 "Tue") ∧
      (storedAt weekWithoutMonday 22).heading = some (b "Wed") ∧
      offsetFound (locate (note weekWithoutMonday) (gym 22 "Tue")) = some 6 ∧
      storedAt weekWithoutMonday 6 = gym 6 "Tue" := by
  decide +kernel

theorem sat_checked_off_elsewhere_aborts :
    storedAt week 22 = gym 22 "Tue" ∧ Stands (note tuesdayDone) (gym 22 "Tue") ∧
      locate (note tuesdayDone) (gym 22 "Tue") = .notFound := by
  decide +kernel

theorem sat_renamed_heading_searches_everywhere :
    ¬ Stands (note tuesdayRenamed) (gym 22 "Tue") ∧
      offsetFound (locate (note tuesdayRenamed) (gym 22 "Tue")) = some 27 ∧
      (storedAt tuesdayRenamed 27).heading = some (b "Tuesday") := by
  decide +kernel

theorem sat_deleted_section_falls_back_to_another_heading :
    ¬ Stands (note weekWithoutTuesday) (gym 22 "Tue") ∧
      offsetFound (locate (note weekWithoutTuesday) (gym 22 "Tue")) = some 22 ∧
      (storedAt weekWithoutTuesday 22).heading = some (b "Wed") := by
  decide +kernel

theorem sat_task_above_every_heading :
    storedAt above 0 = ⟨0, b "- [ ] Gym", none⟩ ∧ Stands (note above) (storedAt above 0) ∧
      offsetFound (locate (note above) (storedAt above 0)) = some 0 ∧
      offsetFound (locate (note above) ⟨16, b "- [ ] Gym", none⟩) = some 0 ∧
      locate (note week) ⟨0, b "- [ ] Gym", none⟩ = .notFound := by
  decide +kernel

theorem sat_two_headings_with_the_same_text :
    (storedAt sameHeadings 16).heading = some (b "Mon") ∧
      (storedAt sameHeadings 42).heading = some (b "Mon") ∧
      offsetFound (locate (note sameHeadings) (gym 16 "Mon")) = some 16 ∧
      offsetFound (locate (note sameHeadings) (gym 40 "Mon")) = some 42 := by
  decide +kernel

theorem sat_other_sections :
    Stands (note week) (gym 22 "Tue") ∧ Stands (note weekWithExtraWork) (gym 22 "Tue") ∧
      note week ≠ note weekWithExtraWork ∧
      (note week).entries.filter (fun e => e.line == b "- [ ] Gym" && e.heading == some (b "Tue")) =
        (note weekWithExtraWork).entries.filter (fun e =>
          e.line == b "- [ ] Gym" && e.heading == some (b "Tue")) := by
  decide +kernel

theorem sat_scan_order :
    (note week).entries.Perm (note week).entries.reverse ∧
      (note week).entries ≠ (note week).entries.reverse :=
  ⟨(List.reverse_perm _).symm, by decide +kernel⟩

theorem sat_unique_line :
    (note rent).entries.Nodup ∧ ∃ e ∈ (note rent).entries,
      Counts (note rent) (storedAt rent 8) e ∧
        ∀ o ∈ (note rent).entries, Counts (note rent) (storedAt rent 8) o → o = e := by
  decide +kernel

theorem offsets_past_the_end_and_inside_a_character :
    (bodyOf rent).length = 86 ∧ (bodyOf rent)[85]? = some 169 ∧
      ([0, 11, 85, 86, 100000].all (fun o =>
        offsetFound (locate (note rent) { storedAt rent 8 with offset := o }) == some 8)) = true := by
  decide +kernel

theorem sat_headings_and_lines :
    (note week).headings = [b "Mon", b "Tue", b "Wed"] ∧
      (note week).entries.map (fun e => (e.offset, e.heading)) =
        [(6, some (b "Mon")), (22, some (b "Tue")), (38, some (b "Wed"))] ∧
      (note above).entries.map (·.heading) = [none, some (b "Mon")] ∧
      (note rent).entries.map (·.line) =
        [b "- [ ] Rent @sched(2026-12-01) @due(2026-12-03) @every(1m) !high", b "- [x] Call é"] := by
  decide +kernel

theorem sat_first_of_two_valid_tokens :
    (note twoDates).entries.map (fun e => (e.task.sched, e.task.due, e.task.rule, e.task.invalid)) =
        [(some (d 2026 12 1), some (d 2026 12 3), some (.after ⟨1, .week⟩), 1)] ∧
      (note twoRepeats).entries.map (fun e => (e.task.rule, e.task.pastMax)) =
        [(some (.every ⟨10, .year⟩), true)] ∧
      (note wrapped).entries.map (·.task.sched) = [none] ∧
      (note twoDates).entries.all (fun e =>
        decide (e.source.tokens.Pairwise (fun x y => x.span.start < y.span.start))) = true := by
  decide +kernel

theorem sat_titles :
    (note rent).entries.map (·.task.text) = [textKey (b "Rent"), textKey (b "Call é")] ∧
      (note twoInvalid).entries.map (·.task.text) = [textKey (b "Tax now"), textKey (b "Next")] ∧
      (note twoRepeats).entries.map (·.task.text) = [textKey (b "Audit #tax")] := by
  decide +kernel

def rentLine (line : String) : Bytes := bom ++ b "# Home\r\n" ++ b line ++ b "\r\n- [x] Call é"

theorem sat_complete_repeating :
    (act rent (storedAt rent 8) .done).file =
        rentLine "- [ ] Rent @sched(2027-01-01) @due(2027-01-03) @every(1m) !high" ∧
      (act rent (storedAt rent 8) .done).verdict.isWritten = true ∧
      (writtenOf (act rent (storedAt rent 8) .done).verdict).edit = ⟨26, 27, 27⟩ := by
  decide +kernel

theorem sat_complete_with_duplicate_dates :
    (act twoDates (storedAt twoDates 0) .done).file =
        b "- [ ] Pay @sched(soon) @sched(2026-12-14) @due(2026-12-16) @sched(2026-12-09) @due(2026-12-20) @after(1w)\n" ∧
      (act twoDates (storedAt twoDates 0) .done).verdict.isWritten = true := by
  decide +kernel

theorem sat_complete_once :
    (act three (storedAt three 0) .done).file = b "- [x] Plan\n- [ ] Gym\n- [ ] Gym\n" ∧
      (act three (storedAt three 0) .done).verdict.isWritten = true ∧
      (writtenOf (act three (storedAt three 0) .done).verdict).edit = ⟨3, 1, 1⟩ := by
  decide +kernel

theorem sat_cancel :
    (act rent (storedAt rent 8) .cancel).file =
        rentLine "- [-] Rent @sched(2026-12-01) @due(2026-12-03) @every(1m) !high" ∧
      (act rent (storedAt rent 8) .cancel).verdict.isWritten = true := by
  decide +kernel

theorem sat_defer_never_moves_due :
    (act rent (storedAt rent 8) .deferDay).file =
        rentLine "- [ ] Rent @sched(2026-12-08) @due(2026-12-03) @every(1m) !high" ∧
      (act rent (storedAt rent 8) .deferDay).verdict.isWritten = true := by
  decide +kernel

theorem sat_defer_adds_sched_at_the_end :
    (act three (storedAt three 0) (.defer (d 2026 12 20))).file =
        b "- [ ] Plan @sched(2026-12-20)\n- [ ] Gym\n- [ ] Gym\n" ∧
      (act three (storedAt three 0) (.defer (d 2026 12 20))).verdict.isWritten = true ∧
      (writtenOf (act three (storedAt three 0) (.defer (d 2026 12 20))).verdict).edit = ⟨10, 0, 19⟩ ∧
      (act hardBreak (storedAt hardBreak 0) .deferDay).file =
        b "- [ ] Water @sched(2026-12-08)  \n  the plants\n" := by
  decide +kernel

theorem sat_defer_adds_sched_after_the_checkbox :
    (act unclosed (storedAt unclosed 0) .deferDay).file =
        b "- [ ] @sched(2026-12-08) Trip @due(2026-12-1\n- [ ] Next\n" ∧
      (act unclosed (storedAt unclosed 0) .deferDay).verdict.isWritten = true ∧
      (act splitLink (storedAt splitLink 0) .deferDay).file =
        b "- [ ] @sched(2026-12-08) see [doc](url\n  \"title\") end\n" ∧
      (act splitLink (storedAt splitLink 0) .deferDay).verdict.isWritten = true ∧
      (parse splitLink).marks = [⟨.link, [⟨10, 30⟩, ⟨11, 14⟩, ⟨16, 19⟩, ⟨23, 28⟩]⟩] := by
  decide +kernel

theorem sat_remove_tokens :
    (act twoInvalid (storedAt twoInvalid 0) .removeInvalid).file =
        b "- [ ] Tax @sched(fri) now\n- [ ] Next" ∧
      (act twoInvalid (storedAt twoInvalid 0) .removeInvalid).verdict.isWritten = true ∧
      (act twoRepeats (storedAt twoRepeats 0) .removeRepeat).file =
        b "- [ ] Audit @sched(9990-01-01) #tax\n" ∧
      (act twoRepeats (storedAt twoRepeats 0) .removeRepeat).verdict.isWritten = true ∧
      (act adjacentRepeats (storedAt adjacentRepeats 0) .removeRepeat).file =
        b "- [ ] Audit @sched(9990-01-01)\n" := by
  decide +kernel

theorem sat_removing_a_glued_token_would_make_a_tag :
    (parse gluedTag).marks = [] ∧ (parse (b "- [ ] Tax #work\n")).marks.length = 1 ∧
      (act gluedTag (storedAt gluedTag 0) .removeInvalid) =
        ⟨gluedTag, gluedTag, .aborted .unsafeEdit⟩ := by
  decide +kernel

theorem sat_fenced_line_is_passed_over :
    (act fencedThenTask ⟨4, b "- [ ] Water", none⟩ .done).file =
      b "```\n- [ ] Water\n```\n- [x] Water\n" := by
  decide +kernel

def table (known : List (Bytes × Parsed)) : Parser := fun text =>
  (known.lookup text).getD ⟨[], [], []⟩

def dueAt23 : Token := ⟨⟨23, 39⟩, ⟨24, 27⟩, ⟨28, 38⟩⟩

def lazyParse : Parser := table
  [(lazyCheckbox, lazyParsed 42 .open_ .open_ [dueAt23]),
    (b "- [foo]: /url\n[ ] task @due(2026-01-01)\n- [x] other\n",
      lazyParsed 42 .open_ .done [dueAt23]),
    (b "- [foo]: /url\n[ ] task @due(2026-01-01) @sched(2026-12-08)\n- [ ] other\n",
      lazyParsed 61 .open_ .open_ [dueAt23, ⟨⟨40, 58⟩, ⟨41, 46⟩, ⟨47, 57⟩⟩])]

theorem sat_checkbox_in_column_zero :
    (noteOf lazyParse 1 lazyCheckbox).entries.map (·.offset) = [14, 40] ∧
      (run lazyParse 1 lazyCheckbox (.act ⟨40, b "- [ ] other", none⟩ today .done)).file =
        b "- [foo]: /url\n[ ] task @due(2026-01-01)\n- [x] other\n" ∧
      (run lazyParse 1 lazyCheckbox
        (.act ⟨14, b "[ ] task @due(2026-01-01)", none⟩ today .deferDay)).file =
        b "- [foo]: /url\n[ ] task @due(2026-01-01) @sched(2026-12-08)\n- [ ] other\n" := by
  decide +kernel

def blindParse : Parser := fun text =>
  { parse text with tasks := (parse text).tasks.map (fun r => { r with tokens := [] }) }

theorem sat_every_act_verdict :
    (act three (storedAt three 0) .done).verdict.isWritten = true ∧
      (act notUtf8 (storedAt notUtf8 0) .done).verdict = .aborted .notUtf8 ∧
      (act fenced ⟨4, b "- [ ] Water", none⟩ .done).verdict = .aborted .notFound ∧
      (act twice (gym 11 "Mon") .done).verdict = .aborted .ambiguous ∧
      (act gluedTag (storedAt gluedTag 0) .removeInvalid).verdict = .aborted .unsafeEdit ∧
      (run blindParse 1 three (.act (storedAt three 0) today .deferDay)).verdict =
        .aborted .unsafeEdit ∧
      (act rent (storedAt rent 73) .done).verdict = .refused .notOnAgenda ∧
      (act dueOverflow (storedAt dueOverflow 0) .done).verdict = .refused .repeatPastMax ∧
      (act (b "- [ ] Audit @sched(9999-12-31)\n") ⟨0, b "- [ ] Audit @sched(9999-12-31)", none⟩
        .deferDay).verdict = .refused .deferPastMax ∧
      (act three (storedAt three 0) .removeInvalid).verdict = .refused .noSuchToken := by
  decide +kernel

theorem sat_bom : bomOf (bodyOf rent) = [] ∧ bomOf rent = bom := by
  decide +kernel

def pendingOn (e : Entry) : Pending := ⟨7, e.task.loc, .done, today, e.task.text⟩

theorem sat_pending_on_every_task :
    (note three).entries.length = 3 ∧
      (note three).entries.all (fun e => decide (AloneOnItsLine (note three).entries e) &&
        (remapPending 1 (writtenOf (act three (storedAt three 0) .deferDay).verdict).edit
          ((note (act three (storedAt three 0) .deferDay).file).entries.map (·.task))
          (pendingOn e)).isSome) = true := by
  decide +kernel

def agendaState (held : Bytes) (pending : List Pending) : State :=
  ⟨tasksIn parse 1 (bodyOf held), today, pending, [(0, 1), (7, 1)], 8⟩

def ownPending (file : Bytes) : List Pending :=
  (note file).entries.take 1 |>.map (fun e => ⟨0, e.task.loc, .deferDay, today, e.task.text⟩)

def stateOf (held : Bytes) : State :=
  agendaState held (ownPending held ++ ((note held).entries.drop 1).map pendingOn)

theorem sat_agenda_follows_the_file :
    isUtf8 three = true ∧ ticketPathOk (stateOf three).tickets 0 1 = true ∧
      (stateOf three).disk.filter (fun t => t.loc.path == 1) = tasksIn parse 1 (bodyOf three) ∧
      ((feed parse 1 three 0 (act three (storedAt three 0) .deferDay)).foldl specStep
        (stateOf three)).pending.map (·.loc.offset) = [30, 40] ∧
      threeWithLess ≠ three ∧
      ((feed parse 1 threeWithLess 0 (act three (storedAt three 0) .deferDay)).foldl specStep
        (stateOf threeWithLess)).pending = [] := by
  decide +kernel

def rentDone : Result := act rent (storedAt rent 8) .done

theorem sat_undo_with_nothing_changed :
    rentDone.verdict.isWritten = true ∧ (undo rentDone.file rentDone).verdict.isWritten = true ∧
      (undo rentDone.file rentDone).file = rent ∧
      (writtenOf (undo rentDone.file rentDone).verdict).edit = ⟨26, 27, 27⟩ := by
  decide +kernel

theorem sat_undo_every_action :
    ([(three, Action.cancel), (three, .deferDay), (unclosed, .deferDay), (splitLink, .deferDay),
      (hardBreak, .deferDay), (twoDates, .done), (twoInvalid, .removeInvalid),
      (twoRepeats, .removeRepeat), (pastMax, .removeRepeat), (lastYears, .done)].all (fun x =>
        let first := act x.1 (storedAt x.1 0) x.2
        first.file != x.1 && (undo first.file first).file == x.1)) = true := by
  decide +kernel

def gymLater : Bytes := b "- [x] Gym\n- [ ] Run\n- [ ] Gym\n"

def gymDone : Result := act gymLater ⟨20, b "- [ ] Gym", none⟩ .done

theorem sat_undo_with_changes_elsewhere :
    gymDone.file = b "- [x] Gym\n- [ ] Run\n- [x] Gym\n" ∧
      (undo (b "- [x] Gym\n- [ ] Run 5k\n- [x] Gym\n") gymDone).file =
        b "- [x] Gym\n- [ ] Run 5k\n- [ ] Gym\n" ∧
      (undo (b "- [x] Gym\n- [ ] Run\n- [x] Gym\n# New\n") gymDone).file =
        b "- [x] Gym\n- [ ] Run\n- [ ] Gym\n# New\n" ∧
      (undo (bom ++ gymDone.file) gymDone).file = bom ++ gymLater := by
  decide +kernel

theorem sat_every_undo_verdict :
    (undo gymDone.file gymDone).verdict.isWritten = true ∧
      (undo (gymDone.file ++ [255]) gymDone).verdict = .aborted .notUtf8 ∧
      (undo (b "- [x] Gym\n- [ ] Run\n- [x] Gym 5\n") gymDone).verdict = .aborted .notFound ∧
      (undo (b "- [x] Gym\n- [ ] Run\n- [ ] Gym\n") gymDone).verdict = .aborted .notFound ∧
      (undo (b "# A\n- [x] Gym\n- [ ] Run\n- [x] Gym\n# B\n") gymDone).verdict =
        .aborted .notFound ∧
      (undo (b "```\n- [x] Gym\n- [ ] Run\n- [x] Gym\n") gymDone).verdict = .aborted .notFound ∧
      (undo (b "- [x] Gym\n") gymDone).verdict = .aborted .notFound ∧
      (undo (b "- [x] Gym\n- [ ] Run\n- [x] Gym\n- [x] Gym\n") gymDone).verdict =
        .aborted .notFound ∧
      (undo (b "- [ ] a `\n  b `\n")
        (act (b "- [ ] a ` @due(bad)\n  b\n") ⟨0, b "- [ ] a ` @due(bad)", none⟩
          .removeInvalid)).verdict = .aborted .unsafeEdit := by
  decide +kernel

theorem sat_undo_after_a_later_action_aborts :
    (act three (storedAt three 0) .deferDay).verdict.isWritten = true ∧
      (let first := act three (storedAt three 0) .deferDay
        let second := act first.file (storedAt first.file 0) .done
        second.verdict.isWritten = true ∧
          (undo second.file first).verdict = .aborted .notFound ∧
          (undo second.file second).file = first.file) := by
  decide +kernel

theorem sat_later_action_elsewhere_keeps_undo :
    (let first := act three (storedAt three 11) .done
      let second := act first.file (storedAt first.file 0) .deferDay
      first.verdict.isWritten = true ∧ second.verdict.isWritten = true ∧
        (undo second.file first).file = b "- [ ] Plan @sched(2026-12-08)\n- [ ] Gym\n- [ ] Gym\n") := by
  decide +kernel

def livenessHolds (parser : Parser) (file : Bytes) (offset : Nat) (a : Action) : Bool :=
  let text := bodyOf file
  let n := noteOf parser 1 text
  n.entries.any (fun e =>
    isUtf8 file && e.offset == offset &&
      locate n ⟨e.offset, e.line, e.heading⟩ == .found e && taskOk text e.source &&
      decide (InRange today) && decide (deferInRange a) && (outcomes e today a).any (fun new =>
        (permitted text e.source e.task new a).any (fun edits =>
          editStandsAlone text (parser text) e.source edits &&
            decide (SeesOnlyTheEdit parser text e.source e.task a edits))))

theorem sat_parser_sees_only_the_edit :
    ([(three, 0, Action.done), (rent, 8, .done), (rent, 8, .cancel), (rent, 8, .deferDay),
      (three, 0, .defer (d 2026 12 20)), (unclosed, 0, .deferDay), (splitLink, 0, .deferDay),
      (twoInvalid, 0, .removeInvalid), (twoRepeats, 0, .removeRepeat), (twoDates, 0, .done),
      (lastYears, 0, .done)].all (fun x => livenessHolds parse x.1 x.2.1 x.2.2)) = true ∧
      livenessHolds lazyParse lazyCheckbox 40 .done = true ∧
      livenessHolds lazyParse lazyCheckbox 14 .deferDay = true ∧
      livenessHolds parse gluedTag 0 .removeInvalid = false := by
  decide +kernel

def borrowed : Bytes := b "- [ ] A\n- [ ] @due(!highxxxxxxxx)\n"

def borrowedA : TaskSyntax := ⟨⟨2, 5⟩, .open_, [], [(⟨19, 24⟩, .high)]⟩

def borrowedB : TaskSyntax := ⟨⟨10, 13⟩, .open_, [⟨⟨14, 33⟩, ⟨15, 18⟩, ⟨19, 32⟩⟩], []⟩

theorem sat_borrowed_priority_is_excluded :
    taskOk borrowed borrowedB = true ∧
      editStandsAlone borrowed ⟨[borrowedA, borrowedB], [], []⟩ borrowedB
        [⟨⟨13, 33⟩, []⟩] = false := by
  decide +kernel

theorem sat_dates :
    InRange (d 2026 12 7) ∧ formatDate (d 2026 12 7) = b "2026-12-07" ∧
      parseDate (b "2026-12-07") = some (d 2026 12 7) ∧ parseDate (b "0000-02-29") = some (d 0 2 29) ∧
      parseDate (b "2026-02-30") = none ∧ parseDate (b "2026-2-03") = none ∧
      parseDate (b "fri") = none ∧ parseInterval (b "2w") = some ⟨2, .week⟩ ∧
      parseInterval (b "4294967295d") = some ⟨4294967295, .day⟩ ∧
      parseInterval (b "4294967296d") = none ∧ parseInterval (b "0w") = none ∧
      parseInterval (b "02w") = none ∧ parseInterval (b "1W") = none ∧
      parseInterval (b "w") = none ∧ parseInterval (b "1w2d") = none := by
  decide +kernel

end StrataWriteback.Examples
