import AnthologyWriteback.Examples

namespace AnthologyWriteback.Examples

open Anthology AnthologyAgenda AnthologyWriteback
open AnthologyParse (Span)

def offsetFound : Located → Option Nat
  | .found e => some e.offset
  | _ => none

def found (held file : Bytes) (offset : Nat) : Located :=
  locate file (entries file) (storedAt held offset)

theorem sat_unchanged_file_uses_the_offset :
    (entries three).map (·.line) = [b "- [ ] Plan", b "- [ ] Gym", b "- [ ] Gym"] ∧
      offsetFound (found three three 0) = some 0 ∧ offsetFound (found three three 11) = some 11 ∧
      offsetFound (found three three 21) = some 21 ∧
      found three three 5 = .notFound ∧ found three three 100000 = .notFound := by
  decide +kernel

theorem sat_changed_file_uses_the_only_copy :
    offsetFound (found three threeMoved 0) = some 37 ∧ offsetFound (found three oneGymLeft 0) = some 0 ∧
      offsetFound (found three threeGyms 0) = some 0 ∧
      offsetFound (found three (bom ++ three) 0) = some 0 := by
  decide +kernel

theorem sat_changed_file_with_several_copies_aborts :
    found three threeMoved 11 = .ambiguous ∧ found three threeMoved 21 = .ambiguous ∧
      found three oneGymLeft 11 = .ambiguous ∧ found three oneGymLeft 21 = .ambiguous ∧
      found three threeGyms 21 = .ambiguous ∧ found three planTwice 0 = .ambiguous ∧
      found three planCopied 0 = .ambiguous ∧
      found three (bom ++ three) 11 = .ambiguous ∧ found three planDone 0 = .notFound ∧
      found three twoTasks 11 = .notFound := by
  decide +kernel

theorem sat_lands_on_the_clicked_copy :
    (act three (storedAt three 21) .done).file = b "- [ ] Plan\n- [ ] Gym\n- [x] Gym\n" ∧
      (act three (storedAt three 21) .done).verdict.isWritten = true ∧
      (act threeMoved (storedAt three 0) .done).file =
        b "# Week\n- [ ] Gym\n- [ ] Gym\n- [ ] Run\n- [x] Plan\n" ∧
      (act threeMoved (storedAt three 0) .done).verdict.isWritten = true := by
  decide +kernel

theorem sat_a_copy_in_a_code_block_counts :
    (act taskThenFenced (storedAt taskThenFenced 0) .done).file =
        b "- [x] Water\n```\n- [ ] Water\n```\n" ∧
      (entries (b "```\n" ++ taskThenFenced)).map (·.line) = [b "- [ ] Water"] ∧
      (act (b "```\n" ++ taskThenFenced) (storedAt taskThenFenced 0) .done).verdict =
        .aborted .ambiguous := by
  decide +kernel

theorem sat_lines :
    (entries three).map (·.offset) = [0, 11, 21] ∧ (entries rent).map (·.offset) = [8, 73] ∧
      (entries rent).map (·.line) =
        [b "- [ ] Rent @sched(2026-12-01) @due(2026-12-03) @every(1m) !high", b "- [x] Call é"] := by
  decide +kernel

theorem sat_first_of_two_valid_tokens :
    (entries twoDates).map (fun e => (e.task.sched, e.task.due, e.task.rule, e.task.invalid)) =
        [(some (d 2026 12 1), some (d 2026 12 3), some (.after ⟨1, .week⟩), 1)] ∧
      (entries wrapped).map (·.task.sched) = [none] ∧
      (entries twoDates).all (fun e =>
        decide (e.source.tokens.Pairwise (fun x y => x.span.start < y.span.start))) = true := by
  decide +kernel

theorem sat_priorities :
    (entries priorities).map (·.task.prio) = [.low, .none_] ∧
      (entries rent).map (·.task.prio) = [.high, .none_] ∧
      (entries priorities).all (fun e => decide (e.source.priorities.Pairwise
        (fun x y => x.1.start < y.1.start))) = true := by
  decide +kernel

theorem sat_repeat_flag :
    (entries twoRepeats).map (fun e => (e.task.rule, e.task.pastMax)) =
        [(some (.every ⟨10, .year⟩), true)] ∧
      (entries lastYears).map (·.task.pastMax) = [false] ∧
      (entries dueOverflow).map (·.task.pastMax) = [false] ∧
      (entries (b "- [ ] a @every(100000y)\n- [ ] b @due(9999-12-31) @after(1d)\n")).map
        (·.task.pastMax) = [false, true] := by
  decide +kernel

theorem sat_titles :
    (entries rent).map (·.task.text) = [textKey (b "Rent"), textKey (b "Call é")] ∧
      (entries twoInvalid).map (·.task.text) = [textKey (b "Tax now"), textKey (b "Next")] ∧
      (entries twoRepeats).map (·.task.text) = [textKey (b "Audit #tax")] := by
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

theorem sat_date_in_a_link_label_aborts :
    (entries linkedDate).map (·.task.sched) = [some (d 2026 12 3)] ∧
      (act linkedDate (storedAt linkedDate 0) .deferDay) =
        ⟨linkedDate, linkedDate, .aborted .unsafeEdit⟩ ∧
      (act linkedDate (storedAt linkedDate 0) .done).file =
        b "- [x] [Call @sched(2026-12-03)](call.md) Ann\n" := by
  decide +kernel

theorem sat_removing_a_token_would_make_an_element :
    (parse brokenHtml).marks = [] ∧ (parse (b "- [ ] Fix <a > tag\n")).marks = [⟨.html, [⟨10, 14⟩]⟩] ∧
      (act brokenHtml (storedAt brokenHtml 0) .removeInvalid).verdict = .aborted .unsafeEdit := by
  decide +kernel

def deferred (file : Bytes) : Result := act file (storedAt file 0) .deferDay

def codeClosed : Bytes := (deferred openCode).file ++ b "  b` now\n"

def mathClosed : Bytes := (deferred openMath).file ++ b "  b$ now\n"

theorem sat_undo_inside_code_or_math_aborts :
    (deferred openCode).file = b "- [ ] run `a @sched(2026-12-08)\n" ∧
      (parse openCode).marks = [] ∧ (parse codeClosed).marks = [⟨.code, [⟨10, 36⟩, ⟨11, 35⟩]⟩] ∧
      (undo codeClosed (deferred openCode)).verdict = .aborted .unsafeEdit ∧
      (parse mathClosed).marks = [⟨.math, [⟨11, 37⟩, ⟨12, 36⟩]⟩] ∧
      (undo mathClosed (deferred openMath)).verdict = .aborted .unsafeEdit := by
  decide +kernel

theorem sat_fenced_line_is_passed_over :
    (act fencedThenTask (storedAt fencedThenTask 20) .done).file =
      b "```\n- [ ] Water\n```\n- [x] Water\n" := by
  decide +kernel

def table (known : List (Bytes × Parsed)) : Parser := fun text =>
  (known.lookup text).getD ⟨[], []⟩

def dueAt23 : Token := ⟨⟨23, 39⟩, ⟨24, 27⟩, ⟨28, 38⟩⟩

def lazyParse : Parser := table
  [(lazyCheckbox, lazyParsed 42 .open_ .open_ [dueAt23]),
    (b "- [foo]: /url\n[ ] task @due(2026-01-01)\n- [x] other\n",
      lazyParsed 42 .open_ .done [dueAt23]),
    (b "- [foo]: /url\n[ ] task @due(2026-01-01) @sched(2026-12-08)\n- [ ] other\n",
      lazyParsed 61 .open_ .open_ [dueAt23, ⟨⟨40, 58⟩, ⟨41, 46⟩, ⟨47, 57⟩⟩])]

theorem sat_checkbox_in_column_zero :
    (entriesOf lazyParse 1 lazyCheckbox).map (·.offset) = [14, 40] ∧
      (run lazyParse 1 lazyCheckbox (.act (storedAt lazyCheckbox 40) today .done)).file =
        b "- [foo]: /url\n[ ] task @due(2026-01-01)\n- [x] other\n" ∧
      (run lazyParse 1 lazyCheckbox (.act (storedAt lazyCheckbox 14) today .deferDay)).file =
        b "- [foo]: /url\n[ ] task @due(2026-01-01) @sched(2026-12-08)\n- [ ] other\n" := by
  decide +kernel

def blindParse : Parser := fun text =>
  { parse text with tasks := (parse text).tasks.map (fun r => { r with tokens := [] }) }

def lastDay : Bytes := b "- [ ] Audit @sched(9999-12-31)\n"

theorem sat_every_act_verdict :
    (act three (storedAt three 0) .done).verdict.isWritten = true ∧
      (act twoTasksNotUtf8 (storedAt twoTasks 0) .done).verdict = .aborted .notUtf8 ∧
      (act fenced (storedAt fenced 4) .done).verdict = .aborted .notFound ∧
      (act planDone (storedAt three 0) .done).verdict = .aborted .notFound ∧
      (act oneGymLeft (storedAt three 11) .done).verdict = .aborted .ambiguous ∧
      (act gluedTag (storedAt gluedTag 0) .removeInvalid).verdict = .aborted .unsafeEdit ∧
      (run blindParse 1 three (.act (storedAt three 0) today .deferDay)).verdict =
        .aborted .unsafeEdit ∧
      (act rent (storedAt rent 73) .done).verdict = .refused .notOnAgenda ∧
      (act dueOverflow (storedAt dueOverflow 0) .done).verdict = .refused .repeatPastMax ∧
      (act lastDay (storedAt lastDay 0) .deferDay).verdict = .refused .deferPastMax ∧
      (act three (storedAt three 0) .removeInvalid).verdict = .refused .noSuchToken := by
  decide +kernel

theorem sat_bom :
    bomOf (bodyOf rent) = [] ∧ bomOf rent = bom ∧
      (run parse 1 rent (underBom (.act (storedAt (bodyOf rent) 8) today .cancel))).verdict.isWritten =
        true := by
  decide +kernel

def pendingOn (e : Entry) : Pending := ⟨7, e.task.loc, .done, today, e.task.text⟩

theorem sat_pending_on_every_task :
    (entries three).length = 3 ∧
      (entries three).all (fun e => decide (AloneOnItsLine (entries three) e) &&
        (remapPending 1 (writtenOf (act three (storedAt three 0) .deferDay).verdict).edit
          ((entries (act three (storedAt three 0) .deferDay).file).map (·.task))
          (pendingOn e)).isSome) = true := by
  decide +kernel

def queued (first : Result) (s : Stored) (a : Action) : Option Result :=
  (follow parse 1 s first).map (fun moved => act first.file moved a)

theorem sat_queued_writes :
    (let first := act three (storedAt three 0) .deferDay;
      first.verdict.isWritten = true ∧
        follow parse 1 (storedAt three 21) first = some (storedAt first.file 40) ∧
        (queued first (storedAt three 21) .done).map (·.file) =
          some (b "- [ ] Plan @sched(2026-12-08)\n- [ ] Gym\n- [x] Gym\n") ∧
        (queued first (storedAt three 0) .done).map (·.file) =
          some (b "- [x] Plan @sched(2026-12-08)\n- [ ] Gym\n- [ ] Gym\n")) ∧
      (let elsewhere := act threeMoved (storedAt three 0) .deferDay;
        elsewhere.verdict.isWritten = true ∧
          follow parse 1 (storedAt three 21) elsewhere = none ∧
          follow parse 1 (storedAt three 0) elsewhere = some (storedAt elsewhere.file 37)) := by
  decide +kernel

def alone (file : Bytes) : State := onlyNote parse 1 file today

def givesFrom (start : State) (file : Bytes) (events : List Event) (disk : Bytes)
    (told : List (Nat × Bool)) : Prop :=
  let s := session parse 1 file start events
  let h := history parse 1 file start events
  StartsFrom parse 1 file start ∧ s.path = h.path ∧ s.disk = disk ∧ h.disk = disk ∧
    s.saves = h.saves ∧ s.told = told ∧ h.told = told ∧
    SameAgenda s.agenda (h.agenda parse)

instance (start : State) (file : Bytes) (events : List Event) (disk : Bytes)
    (told : List (Nat × Bool)) : Decidable (givesFrom start file events disk told) := by
  unfold givesFrom
  infer_instance

def gives (file : Bytes) : List Event → Bytes → List (Nat × Bool) → Prop :=
  givesFrom (alone file) file

instance (file : Bytes) (events : List Event) (disk : Bytes) (told : List (Nat × Bool)) :
    Decidable (gives file events disk told) := by
  unfold gives
  infer_instance

def shownAfter (file : Bytes) (events : List Event) : List Status :=
  (session parse 1 file (alone file) events).agenda.display.map (·.status)

def deferBoth : List Event := [.click 0 .deferDay, .click 8 .deferDay, .write, .write]

def dateChanges : List Event :=
  [.click 0 .deferDay, .click 8 .deferDay, .date (d 2026 12 20), .write, .write, .click 0 .deferDay,
    .date (d 2026 12 7), .write]

def lineAppended : List Event := [.click 0 .done, .outside (twoTasks ++ b "note\n"), .write]

def headingOnTop : List Event :=
  [.click 0 .done, .click 8 .done, .outside (b "# T\n" ++ twoTasks), .write, .write]

def doneElsewhere : List Event :=
  [.click 0 .deferDay, .click 8 .done, .outside (b "- [ ] A\n- [x] B\n"), .write]

theorem sat_each_write_is_its_own_click :
    gives twoTasks deferBoth (b "- [ ] A @sched(2026-12-08)\n- [ ] B @sched(2026-12-08)\n")
        [(0, true), (1, true)] ∧
      gives twoTasks dateChanges (b "- [ ] A @sched(2026-12-21)\n- [ ] B @sched(2026-12-08)\n")
        [(0, true), (1, true), (2, true)] ∧
      gives twoTasks lineAppended (b "- [x] A\n- [ ] B\nnote\n") [(0, true)] ∧
      gives twoTasks headingOnTop (b "# T\n- [x] A\n- [x] B\n") [(0, true), (1, true)] := by
  decide +kernel

theorem sat_a_cancelled_action_leaves_the_rows :
    gives twoTasks doneElsewhere (b "- [ ] A @sched(2026-12-08)\n- [x] B\n")
        [(0, true), (1, false)] ∧
      shownAfter twoTasks (doneElsewhere.take 3) = [.open_, .done] ∧
      shownAfter twoTasks doneElsewhere = [.open_, .done] := by
  decide +kernel

def deferBeforeDone : List Event :=
  [.click 31 (.defer (d 2026 12 10)), .click 0 (.defer (d 2026 12 7)), .click 31 .done,
    .outside (waterTwice ++ b "note\n"), .write, .write, .write]

def completedElsewhere : List Event :=
  [.click 0 .deferDay, .click 31 .done,
    .outside (b "- [ ] Water @sched(2026-12-07)\n- [x] Water @sched(2026-12-08)\n"), .write, .write]

theorem sat_each_queued_action_keeps_its_own_task :
    gives waterTwice deferBeforeDone
        (b "- [ ] Water @sched(2026-12-07)\n- [x] Water @sched(2026-12-10)\nnote\n")
        [(0, true), (1, true), (2, true)] ∧
      gives waterNext completedElsewhere
        (b "- [ ] Water @sched(2026-12-08)\n- [x] Water @sched(2026-12-08)\n")
        [(0, true), (1, false)] := by
  decide +kernel

def payRent : Bytes := b "- [ ] Pay rent\n"

def paid : Bytes := b "- [x] Pay rent\n"

def undoOfNoWrite : List Event := [.click 0 .done, .undo 0, .outside paid, .write, .write]

def deferUndoDone : List Event := [.click 0 .deferDay, .undo 0, .click 0 .done, .write, .write, .write]

def undoAgain : List Event :=
  [.click 0 .done, .undo 0, .undo 0, .write, .write, .undo 0, .undo 1, .undo 7, .click 0 .done, .write,
    .undo 0, .write]

def undoneThenDoneAgain : List Event :=
  [.click 0 .done, .undo 0, .write, .write, .click 0 .done, .write, .undo 0, .write]

def doneThenUndoDefer : List Event :=
  [.click 0 .deferDay, .write, .click 0 .done, .undo 0, .write, .write]

theorem sat_undo_belongs_to_its_write :
    gives payRent undoOfNoWrite paid [(0, false), (1, false)] ∧
      gives payRent deferUndoDone paid [(0, true), (1, true), (2, true)] ∧
      gives payRent (deferUndoDone.take 5) payRent [(0, true), (1, true)] ∧
      shownAfter payRent (deferUndoDone.take 5) = [.done] ∧
      gives payRent undoAgain paid [(0, true), (1, true), (2, true)] ∧
      (session parse 1 payRent (alone payRent) undoAgain).agenda.nextId = 3 ∧
      gives payRent undoneThenDoneAgain paid [(0, true), (1, true), (2, true)] ∧
      gives payRent doneThenUndoDefer (b "- [x] Pay rent @sched(2026-12-08)\n")
        [(0, true), (1, true), (2, false)] := by
  decide +kernel

def weekly : Bytes := b "- [ ] Pay rent @sched(2026-12-01) @every(1w)\n"

def undoFailsThenDone : List Event :=
  [.click 0 .done, .write, .undo 0, .click 0 .done, .writeError, .write]

def undoFailsOnTheRefreshedRow : List Event :=
  [.click 0 .done, .write, .outside (b "# T\n- [ ] Pay rent @sched(2026-12-08) @every(1w)\n"), .noticed,
    .undo 0, .click 4 .done, .writeError, .write]

def undoOfNoWriteOnTheRefreshedRow : List Event :=
  [.click 0 .deferDay, .outside (payRent ++ b "note\n"), .noticed, .undo 0, .click 0 .done, .writeError,
    .write, .write]

def undoOfNoWriteInTurn : List Event :=
  [.click 0 .deferDay, .outside paid, .noticed, .outside payRent, .noticed, .undo 0, .click 0 .done,
    .writeError, .write, .write]

def undoFindsNothing : List Event :=
  [.click 0 .done, .write, .outside (b "# A\n- [ ] Pay rent @sched(2026-12-08) @every(1w)\n# B\n"),
    .undo 0, .click 0 .done, .write, .write]

theorem sat_a_failed_undo_drops_later_clicks_on_its_row :
    gives weekly undoFailsThenDone (b "- [ ] Pay rent @sched(2026-12-08) @every(1w)\n")
        [(0, true), (1, false), (2, false)] ∧
      gives weekly undoFailsOnTheRefreshedRow
        (b "# T\n- [ ] Pay rent @sched(2026-12-08) @every(1w)\n")
        [(0, true), (1, false), (2, false)] ∧
      gives weekly undoFindsNothing (b "# A\n- [ ] Pay rent @sched(2026-12-08) @every(1w)\n# B\n")
        [(0, true), (1, false), (2, false)] := by
  decide +kernel

theorem sat_an_undo_of_no_write_drops_nothing :
    gives payRent undoOfNoWriteOnTheRefreshedRow (b "- [x] Pay rent\nnote\n")
        [(0, false), (1, false), (2, true)] ∧
      gives payRent undoOfNoWriteInTurn paid [(0, false), (1, false), (2, true)] := by
  decide +kernel

def undoTriedAgain : List Event :=
  [.click 0 .done, .write, .undo 0, .undo 0, .writeError, .undo 0, .undo 0, .write, .undo 0]

def undoWaitsForTheFile : List Event :=
  [.click 0 .done, .write, .outside (b "- [x] Pay rent now\n"), .undo 0, .write, .outside paid, .undo 0,
    .write]

def undoFailsTwiceThenDone : List Event :=
  [.click 0 .done, .write, .undo 0, .writeError, .undo 0, .click 0 .done, .writeError, .write, .undo 0,
    .write]

def noUndoAfterAFailure : List Event :=
  [.click 0 .done, .undo 0, .writeError, .write, .undo 0, .undo 1, .write]

theorem sat_a_failed_undo_can_be_tried_again :
    gives payRent undoTriedAgain payRent [(0, true), (1, false), (2, true)] ∧
      (session parse 1 payRent (alone payRent) undoTriedAgain).agenda.nextId = 3 ∧
      gives payRent undoWaitsForTheFile payRent [(0, true), (1, false), (2, true)] ∧
      gives weekly undoFailsTwiceThenDone weekly
        [(0, true), (1, false), (2, false), (3, false), (4, true)] ∧
      gives payRent noUndoAfterAFailure payRent [(0, false), (1, false)] ∧
      (session parse 1 payRent (alone payRent) noUndoAfterAFailure).agenda.nextId = 2 := by
  decide +kernel

def doneTwiceAcrossARefresh : List Event :=
  [.click 0 .done, .outside (weekly ++ b "note\n"), .noticed, .click 0 .done, .write, .write]

theorem sat_known_limit_a_repeat_advances_twice :
    gives weekly doneTwiceAcrossARefresh
      (b "- [ ] Pay rent @sched(2026-12-15) @every(1w)\nnote\n") [(0, true), (1, true)] := by
  decide +kernel

def failureSameRow : List Event := [.click 0 .deferDay, .click 8 .done, .click 0 .done, .writeError, .write]

def failureAfterRefresh : List Event :=
  [.click 0 .deferDay, .outside (twoTasks ++ b "note\n"), .noticed, .click 0 .done, .writeError, .write]

def failureAfterRefreshAndWrite : List Event :=
  [.click 8 .done, .click 0 .deferDay, .outside (twoTasks ++ b "note\n"), .noticed, .click 0 .done,
    .write, .writeError, .write]

def failureAfterWriteRefreshes : List Event :=
  [.click 8 .done, .click 0 .deferDay, .outside (twoTasks ++ b "note\n"), .write, .click 0 .done,
    .writeError, .write]

def failureRefreshes : List Event :=
  [.click 0 .deferDay, .click 8 .done, .outside (twoTasks ++ b "note\n"), .writeError]

theorem sat_a_failed_write_refreshes_a_changed_note :
    gives twoTasks failureRefreshes (twoTasks ++ b "note\n") [(0, false)] ∧
      shownAfter twoTasks failureRefreshes = [.open_, .open_] := by
  decide +kernel

theorem sat_a_failure_drops_what_was_clicked_before_the_refresh :
    gives twoTasks failureSameRow (b "- [ ] A\n- [x] B\n") [(0, false), (2, false), (1, true)] ∧
      shownAfter twoTasks (failureSameRow.take 3) = [.done, .done] ∧
      shownAfter twoTasks (failureSameRow.take 4) = [.open_, .done] ∧
      gives twoTasks failureAfterRefresh (b "- [x] A\n- [ ] B\nnote\n") [(0, false), (1, true)] ∧
      shownAfter twoTasks (failureAfterRefresh.take 5) = [.done, .open_] ∧
      gives twoTasks failureAfterRefreshAndWrite (b "- [x] A\n- [x] B\nnote\n")
        [(0, true), (1, false), (2, true)] ∧
      shownAfter twoTasks (failureAfterRefreshAndWrite.take 7) = [.done, .done] ∧
      gives twoTasks failureAfterWriteRefreshes (b "- [x] A\n- [x] B\nnote\n")
        [(0, true), (1, false), (2, true)] := by
  decide +kernel

def clickOnRefreshedRow : List Event :=
  [.click 0 .deferDay, .outside (b "- [ ] A 2\n- [ ] B\n"), .noticed, .click 0 .done, .write, .write]

theorem sat_a_click_on_the_refreshed_row_survives_an_earlier_failure :
    gives twoTasks clickOnRefreshedRow (b "- [x] A 2\n- [ ] B\n") [(0, false), (1, true)] ∧
      shownAfter twoTasks (clickOnRefreshedRow.take 5) = [.done, .open_] := by
  decide +kernel

def invalidForAWhile : List Event :=
  [.click 0 .done, .click 8 .deferDay, .outside twoTasksNotUtf8, .noticed, .write, .outside twoTasks, .write]

theorem sat_a_note_that_stops_being_utf8 :
    gives twoTasks invalidForAWhile (b "- [ ] A\n- [ ] B @sched(2026-12-08)\n") [(0, false), (1, true)] ∧
      shownAfter twoTasks (invalidForAWhile.take 4) = [] ∧
      gives twoTasks (invalidForAWhile.take 5) twoTasksNotUtf8 [(0, false)] := by
  decide +kernel

def anthologyAlone : List Event :=
  [.click 0 .deferDay, .click 11 .done, .click 21 .deferDay, .click 21 .done, .write, .undo 0,
    .click 0 .cancel, .write, .writeError, .write, .write]

theorem sat_anthology_alone_cancels_nothing :
    gives three anthologyAlone (b "- [-] Plan\n- [x] Gym\n- [ ] Gym\n")
      [(0, true), (1, true), (2, false), (3, false), (4, true), (5, true)] := by
  decide +kernel

def otherPending (st : State) : List (Nat × Loc) :=
  (st.pending.filter (fun p => p.loc.path != 1)).map (fun p => (p.id, p.loc))

def otherRows (st : State) : List (Loc × Status × Option Date) :=
  (st.display.filter (fun t => t.loc.path != 1)).map (fun t => (t.loc, t.status, t.sched))

def vault (file : Bytes) : State :=
  let rows := tasksOf parse 2 waterTwice ++ tasksOf parse 1 file ++ tasksOf parse 0 rent
  [Op.act ⟨2, 31⟩ .done, .act ⟨0, 8⟩ .deferDay].foldl specStep
    ⟨rows, today, [], [(0, 1), (3, 2)], 5⟩

theorem sat_vault :
    StartsFrom parse 1 twoTasks (vault twoTasks) ∧ (vault twoTasks).nextId = 7 ∧
      (vault twoTasks).tickets = [(0, 1), (3, 2), (5, 2), (6, 0)] ∧
      otherPending (vault twoTasks) = [(5, ⟨2, 31⟩), (6, ⟨0, 8⟩)] ∧
      (vault twoTasks).disk.map (·.loc) = [⟨2, 0⟩, ⟨2, 31⟩, ⟨1, 0⟩, ⟨1, 8⟩, ⟨0, 8⟩, ⟨0, 73⟩] := by
  decide +kernel

def everyEvent : List Event :=
  [.click 0 .done, .click 8 .deferDay, .write, .undo 7, .undo 5, .click 8 .cancel, .date (d 2026 12 8),
    .writeError, .writeError, .undo 7, .write, .outside (twoTasks ++ b "note\n"), .noticed, .click 0 .done,
    .click 8 .done, .outside (b "- [ ] A\n"), .write]

theorem sat_other_notes_stay_as_they_are :
    givesFrom (vault twoTasks) twoTasks everyEvent (b "- [x] A\n")
        [(7, true), (8, false), (10, false), (9, false), (11, true), (12, true), (13, false)] ∧
      (session parse 1 twoTasks (vault twoTasks) everyEvent).agenda.nextId = 14 ∧
      otherPending (session parse 1 twoTasks (vault twoTasks) everyEvent).agenda =
        [(5, ⟨2, 31⟩), (6, ⟨0, 8⟩)] ∧
      otherRows (session parse 1 twoTasks (vault twoTasks) everyEvent).agenda =
        [(⟨2, 0⟩, .open_, some (d 2026 12 6)), (⟨2, 31⟩, .done, some (d 2026 12 7)),
          (⟨0, 8⟩, .open_, some (d 2026 12 8)), (⟨0, 73⟩, .done, none)] := by
  decide +kernel

def rentNext : Bytes :=
  rentLine "- [ ] Rent @sched(2027-01-01) @due(2027-01-03) @every(1m) !high"

def clicksElsewhere : List Event :=
  [.click 0 .done, .elsewhere (.act ⟨2, 0⟩ .cancel), .click 8 .done, .elsewhere (.resolve 5 .fail),
    .elsewhere (.resolve 7 .fail), .write,
    .elsewhere (.resolve 6 (.ok 0 (tasksOf parse 0 rentNext) ⟨26, 27, 27⟩)),
    .elsewhere (.file 2 (tasksOf parse 2 waterNext)), .elsewhere (.file 1 []),
    .elsewhere (.act ⟨1, 8⟩ .cancel), .elsewhere (.act ⟨2, 0⟩ .done), .undo 7, .writeError, .write]

theorem sat_other_notes_change_only_by_themselves :
    givesFrom (vault twoTasks) twoTasks clicksElsewhere twoTasks [(7, true), (9, false), (11, true)] ∧
      otherPending (session parse 1 twoTasks (vault twoTasks) (clicksElsewhere.take 5)).agenda =
        [(6, ⟨0, 8⟩), (8, ⟨2, 0⟩)] ∧
      otherPending (session parse 1 twoTasks (vault twoTasks) clicksElsewhere).agenda =
        [(10, ⟨2, 0⟩)] ∧
      (session parse 1 twoTasks (vault twoTasks) clicksElsewhere).agenda.tickets =
        [(0, 1), (3, 2), (5, 2), (6, 0), (7, 1), (8, 2), (9, 1), (10, 2)] ∧
      otherRows (session parse 1 twoTasks (vault twoTasks) clicksElsewhere).agenda =
        [(⟨0, 8⟩, .open_, some (d 2027 1 1)), (⟨0, 73⟩, .done, none),
          (⟨2, 0⟩, .done, some (d 2026 12 7)), (⟨2, 31⟩, .open_, some (d 2026 12 8))] := by
  decide +kernel

def after (file : Bytes) (events : List Event) : Session := session parse 1 file (alone file) events

def datesShown (file : Bytes) (events : List Event) : List (Option Date) :=
  (after file events).agenda.display.map (·.sched)

def failedRead : List Event := [.click 0 .deferDay, .click 8 .done, .click 0 .done, .readError, .write]

def failedReadThenClick : List Event :=
  [.click 8 .deferDay, .click 0 .deferDay, .outside (twoTasks ++ b "note\n"), .readError, .click 0 .done,
    .writeError, .write]

def failedReadThenUndo : List Event :=
  [.click 0 .done, .write, .undo 0, .readError, .undo 0, .write]

def failedReadOfAnUndo : List Event :=
  [.click 0 .done, .write, .undo 0, .click 0 .done, .readError, .write]

def failedReadOfNoWrite : List Event :=
  [.click 0 .deferDay, .outside (payRent ++ b "note\n"), .noticed, .undo 0, .click 0 .done, .readError,
    .readError, .write]

def failedReadsBeforeAnotherTask : List Event :=
  [.click 0 .deferDay, .undo 0, .click 8 .done, .outside (twoTasks ++ b "note\n"), .readError, .readError]

theorem sat_a_failed_read_is_a_failed_write_without_a_refresh :
    gives twoTasks failedRead (b "- [ ] A\n- [x] B\n") [(0, false), (2, false), (1, true)] ∧
      shownAfter twoTasks (failedRead.take 4) = [.open_, .done] ∧
      (after twoTasks failedRead).saves = [(1, b "- [ ] A\n- [x] B\n")] ∧
      gives twoTasks failedReadThenClick (twoTasks ++ b "note\n")
        [(0, false), (1, false), (2, false)] ∧
      datesShown twoTasks (failedReadThenClick.take 4) = [some (d 2026 12 8), none] ∧
      gives payRent failedReadThenUndo payRent [(0, true), (1, false), (2, true)] ∧
      gives weekly failedReadOfAnUndo (b "- [ ] Pay rent @sched(2026-12-08) @every(1w)\n")
        [(0, true), (1, false), (2, false)] ∧
      gives payRent failedReadOfNoWrite (b "- [x] Pay rent\nnote\n")
        [(0, false), (1, false), (2, true)] ∧
      gives twoTasks failedReadsBeforeAnotherTask (twoTasks ++ b "note\n") [(0, false), (1, false)] ∧
      shownAfter twoTasks failedReadsBeforeAnotherTask = [.open_, .done] := by
  decide +kernel

def aDone : Bytes := b "- [x] A\n- [ ] B\n"

def deletedWithAQueue : List Event :=
  [.click 0 .done, .write, .click 8 .deferDay, .undo 0, .deleted, .write, .readError, .undo 0, .undo 1,
    .undo 0, .click 0 .done, .outside three, .noticed, .renamed 4, .deleted]

def recreated : List Event :=
  [.click 0 .done, .write, .click 8 .done, .deleted, .elsewhere (.file 1 (tasksOf parse 1 twoTasks)),
    .elsewhere (.act ⟨1, 0⟩ .cancel), .undo 7]

def allPending (st : State) : List (Nat × Loc) := st.pending.map (fun p => (p.id, p.loc))

def allRows (st : State) : List (Loc × Status) := st.display.map (fun t => (t.loc, t.status))

def inVault (events : List Event) : Session := session parse 1 twoTasks (vault twoTasks) events

theorem sat_a_deletion_fails_everything_once :
    gives twoTasks deletedWithAQueue aDone
        [(0, true), (1, false), (2, false), (3, false), (4, false)] ∧
      shownAfter twoTasks (deletedWithAQueue.take 4) = [.done, .open_] ∧
      shownAfter twoTasks (deletedWithAQueue.take 5) = [] ∧
      (after twoTasks deletedWithAQueue).path = none ∧
      (after twoTasks deletedWithAQueue).agenda.nextId = 5 ∧
      (after twoTasks deletedWithAQueue).saves = [(1, aDone)] := by
  decide +kernel

theorem sat_a_new_file_at_the_old_path_is_another_note :
    givesFrom (vault twoTasks) twoTasks recreated aDone [(7, true), (8, false), (10, false)] ∧
      (inVault recreated).saves = [(1, aDone)] ∧
      allPending (inVault recreated).agenda = [(5, ⟨2, 31⟩), (6, ⟨0, 8⟩), (9, ⟨1, 0⟩)] ∧
      allRows (inVault recreated).agenda = [(⟨2, 0⟩, .open_), (⟨2, 31⟩, .done), (⟨0, 8⟩, .open_),
        (⟨0, 73⟩, .done), (⟨1, 0⟩, .cancelled), (⟨1, 8⟩, .open_)] := by
  decide +kernel

def renamedThenWritten : List Event := [.click 0 .done, .renamed 4, .write]

def renamedAndBack : List Event := [.click 0 .done, .renamed 4, .renamed 1, .write]

def renamedTwice : List Event := [.click 0 .done, .renamed 4, .renamed 5, .write]

theorem sat_a_queued_write_follows_a_rename :
    gives twoTasks renamedThenWritten aDone [(0, true)] ∧
      (after twoTasks renamedThenWritten).path = some 4 ∧
      (after twoTasks renamedThenWritten).saves = [(4, aDone)] ∧
      (after twoTasks renamedThenWritten).agenda.tickets = [(0, 1)] ∧
      (after twoTasks renamedThenWritten).agenda.nextId = 2 ∧
      allRows (after twoTasks (renamedThenWritten.take 1)).agenda =
        [(⟨1, 0⟩, .done), (⟨1, 8⟩, .open_)] ∧
      allRows (after twoTasks (renamedThenWritten.take 2)).agenda =
        [(⟨4, 0⟩, .open_), (⟨4, 8⟩, .open_)] ∧
      allRows (after twoTasks renamedThenWritten).agenda = [(⟨4, 0⟩, .done), (⟨4, 8⟩, .open_)] ∧
      gives twoTasks renamedAndBack aDone [(0, true)] ∧
      (after twoTasks renamedAndBack).saves = [(1, aDone)] ∧
      (after twoTasks renamedAndBack).agenda.nextId = 2 ∧
      gives twoTasks renamedTwice aDone [(0, true)] ∧
      (after twoTasks renamedTwice).saves = [(5, aDone)] ∧
      (after twoTasks renamedTwice).agenda.nextId = 2 := by
  decide +kernel

def clickAfterRename : List Event :=
  [.click 0 .done, .renamed 4, .click 8 .done, .write, .write, .undo 0]

def failedAfterRename : List Event :=
  [.click 0 .deferDay, .renamed 4, .click 0 .done, .writeError, .write]

def editedAndRenamed : List Event :=
  [.click 0 .done, .outside (b "# T\n" ++ twoTasks), .renamed 4, .write]

def invalidAndRenamed : List Event :=
  [.click 0 .done, .click 8 .done, .outside twoTasksNotUtf8, .noticed, .renamed 4, .write,
    .outside twoTasks, .write]

theorem sat_a_rename_counts_as_a_refresh :
    gives twoTasks clickAfterRename (b "- [x] A\n- [x] B\n") [(0, true), (1, true)] ∧
      shownAfter twoTasks (clickAfterRename.take 4) = [.done, .done] ∧
      allPending (after twoTasks (clickAfterRename.take 4)).agenda = [(1, ⟨4, 8⟩)] ∧
      (after twoTasks clickAfterRename).agenda.nextId = 4 ∧
      gives twoTasks failedAfterRename aDone [(0, false), (1, true)] ∧
      gives twoTasks editedAndRenamed (b "# T\n" ++ aDone) [(0, true)] ∧
      gives twoTasks (editedAndRenamed.take 3) (b "# T\n" ++ twoTasks) [] ∧
      allRows (after twoTasks (editedAndRenamed.take 3)).agenda =
        [(⟨4, 0⟩, .open_), (⟨4, 8⟩, .open_)] ∧
      allRows (after twoTasks (editedAndRenamed.take 3 ++ [.noticed])).agenda =
        [(⟨4, 4⟩, .open_), (⟨4, 12⟩, .open_)] ∧
      gives twoTasks invalidAndRenamed (b "- [ ] A\n- [x] B\n") [(0, false), (1, true)] ∧
      (after twoTasks invalidAndRenamed).agenda.nextId = 3 ∧
      gives twoTasks [.click 0 .done, .renamed 1 (some three), .write] aDone [(0, true)] ∧
      allRows (after twoTasks [.click 0 .done, .renamed 1 (some three)]).agenda =
        [(⟨1, 0⟩, .open_), (⟨1, 8⟩, .open_)] := by
  decide +kernel

def renamedBeforeItsUndo : List Event := [.click 0 .done, .write, .renamed 4, .undo 0, .write]

def renamedWhileUndoWaits : List Event := [.click 0 .done, .write, .undo 0, .renamed 4, .write]

theorem sat_an_undo_follows_a_rename :
    gives twoTasks renamedBeforeItsUndo twoTasks [(0, true), (1, true)] ∧
      (after twoTasks renamedBeforeItsUndo).saves = [(1, aDone), (4, twoTasks)] ∧
      (after twoTasks renamedBeforeItsUndo).agenda.nextId = 2 ∧
      gives twoTasks renamedWhileUndoWaits twoTasks [(0, true), (1, true)] ∧
      (after twoTasks renamedWhileUndoWaits).saves = [(1, aDone), (4, twoTasks)] ∧
      (after twoTasks renamedWhileUndoWaits).agenda.nextId = 3 ∧
      allRows (after twoTasks renamedWhileUndoWaits).agenda =
        [(⟨4, 0⟩, .open_), (⟨4, 8⟩, .open_)] := by
  decide +kernel

def doneTwiceAcrossARename : List Event := [.click 0 .done, .renamed 4, .click 0 .done, .write, .write]

theorem sat_known_limit_a_repeat_advances_twice_across_a_rename :
    gives weekly doneTwiceAcrossARename (b "- [ ] Pay rent @sched(2026-12-15) @every(1w)\n")
      [(0, true), (1, true)] := by
  decide +kernel

def renamedOntoAnotherNote : List Event := [.click 0 .done, .renamed 2, .write]

def otherNoteMovesAway : List Event :=
  [.click 0 .done, .elsewhere (.file 2 []), .elsewhere (.file 3 (tasksOf parse 3 waterTwice)),
    .renamed 2, .write]

def waterDone : Bytes := b "- [ ] Water @sched(2026-12-06)\n- [x] Water @sched(2026-12-07)\n"

def swappedWithAnotherNote : List Event :=
  [.click 0 .done, .renamed 2, .elsewhere (.file 1 (tasksOf parse 1 waterTwice)),
    .elsewhere (.act ⟨1, 0⟩ .cancel), .write, .countedElsewhere,
    .elsewhere (.resolve 10 (.ok 1 (tasksOf parse 1 waterDone) ⟨34, 1, 1⟩)), .click 8 .done, .write]

theorem sat_a_rename_among_other_notes :
    givesFrom (vault twoTasks) twoTasks renamedOntoAnotherNote aDone [(7, true)] ∧
      (inVault renamedOntoAnotherNote).saves = [(2, aDone)] ∧
      (inVault renamedOntoAnotherNote).agenda.tickets = [(0, 1), (3, 2), (5, 2), (6, 0), (7, 1)] ∧
      (inVault renamedOntoAnotherNote).agenda.nextId = 9 ∧
      allPending (inVault renamedOntoAnotherNote).agenda = [(6, ⟨0, 8⟩)] ∧
      allRows (inVault renamedOntoAnotherNote).agenda =
        [(⟨0, 8⟩, .open_), (⟨0, 73⟩, .done), (⟨2, 0⟩, .done), (⟨2, 8⟩, .open_)] ∧
      givesFrom (vault twoTasks) twoTasks otherNoteMovesAway aDone [(7, true)] ∧
      allRows (inVault otherNoteMovesAway).agenda = [(⟨0, 8⟩, .open_), (⟨0, 73⟩, .done),
        (⟨3, 0⟩, .open_), (⟨3, 31⟩, .open_), (⟨2, 0⟩, .done), (⟨2, 8⟩, .open_)] ∧
      givesFrom (vault twoTasks) twoTasks swappedWithAnotherNote (b "- [x] A\n- [x] B\n")
        [(7, true), (11, true)] ∧
      (inVault swappedWithAnotherNote).saves = [(2, aDone), (2, b "- [x] A\n- [x] B\n")] ∧
      (inVault swappedWithAnotherNote).agenda.nextId = 12 ∧
      allPending (inVault swappedWithAnotherNote).agenda = [(6, ⟨0, 8⟩), (8, ⟨1, 0⟩)] ∧
      allRows (inVault swappedWithAnotherNote).agenda = [(⟨0, 8⟩, .open_), (⟨0, 73⟩, .done),
        (⟨1, 0⟩, .cancelled), (⟨1, 31⟩, .done), (⟨2, 0⟩, .done), (⟨2, 8⟩, .done)] := by
  decide +kernel

def identicalFileLeft : List Event :=
  [.click 0 .done, .renamed 4 (some twoTasks), .elsewhere (.act ⟨1, 0⟩ .cancel), .write]

def otherFileLeft : List Event := [.click 0 .done, .renamed 4 (some payRent), .write]

def twins : State :=
  specStep ⟨tasksOf parse 1 twoTasks ++ tasksOf parse 2 twoTasks, today, [], [], 0⟩ (.act ⟨2, 0⟩ .done)

def amongTwins (events : List Event) : Session := session parse 1 twoTasks twins events

def twinsSwap : List Event := [.click 8 .done, .renamed 2 (some twoTasks), .write]

theorem sat_an_identical_file_at_the_old_path_shows_no_change :
    gives twoTasks identicalFileLeft aDone [(0, true)] ∧
      allPending (after twoTasks (identicalFileLeft.take 2)).agenda = [] ∧
      allRows (after twoTasks (identicalFileLeft.take 2)).agenda =
        [(⟨1, 0⟩, .open_), (⟨1, 8⟩, .open_), (⟨4, 0⟩, .open_), (⟨4, 8⟩, .open_)] ∧
      allPending (after twoTasks identicalFileLeft).agenda = [(1, ⟨1, 0⟩)] ∧
      allRows (after twoTasks identicalFileLeft).agenda =
        [(⟨1, 0⟩, .cancelled), (⟨1, 8⟩, .open_), (⟨4, 0⟩, .done), (⟨4, 8⟩, .open_)] ∧
      gives twoTasks otherFileLeft aDone [(0, true)] ∧
      allRows (after twoTasks otherFileLeft).agenda =
        [(⟨1, 0⟩, .open_), (⟨4, 0⟩, .done), (⟨4, 8⟩, .open_)] ∧
      gives twoTasks [.click 0 .done, .deleted (some twoTasks)] twoTasks [(0, false)] ∧
      allRows (after twoTasks [.click 0 .done, .deleted (some twoTasks)]).agenda =
        [(⟨1, 0⟩, .open_), (⟨1, 8⟩, .open_)] := by
  decide +kernel

theorem sat_identical_notes_trade_places :
    allRows twins = [(⟨1, 0⟩, .open_), (⟨1, 8⟩, .open_), (⟨2, 0⟩, .done), (⟨2, 8⟩, .open_)] ∧
      givesFrom twins twoTasks [.renamed 2] twoTasks [] ∧
      allRows (amongTwins [.renamed 2]).agenda = [(⟨2, 0⟩, .open_), (⟨2, 8⟩, .open_)] ∧
      givesFrom twins twoTasks twinsSwap (b "- [ ] A\n- [x] B\n") [(1, true)] ∧
      allRows (amongTwins (twinsSwap.take 2)).agenda =
        [(⟨1, 0⟩, .open_), (⟨1, 8⟩, .open_), (⟨2, 0⟩, .open_), (⟨2, 8⟩, .open_)] ∧
      allRows (amongTwins twinsSwap).agenda =
        [(⟨1, 0⟩, .open_), (⟨1, 8⟩, .open_), (⟨2, 0⟩, .open_), (⟨2, 8⟩, .done)] := by
  decide +kernel

def otherNote : Task := ⟨⟨2, 0⟩, .open_, .none_, none, none, none, 0, false, textKey (b "Other")⟩

def onOtherNote : Pending := ⟨1, ⟨2, 0⟩, .done, today, textKey (b "Other")⟩

def agendaState (held : Bytes) (pending : List Pending) : State :=
  ⟨tasksOf parse 1 held ++ [otherNote], today, pending ++ [onOtherNote], [(0, 1), (1, 2), (7, 1)], 8⟩

def ownPending (a : Action) (file : Bytes) : List Pending :=
  (entries file).take 1 |>.map (fun e => ⟨0, e.task.loc, a, today, e.task.text⟩)

def stateOf (a : Action) (held : Bytes) : State :=
  agendaState held (ownPending a held ++ ((entries held).drop 1).map pendingOn)

def stateOk (st : State) (id : Nat) (held : Bytes) : Prop :=
  ticketPathOk st.tickets id 1 = true ∧ (∀ p ∈ st.pending, p.id = id → p.loc.path = 1) ∧
    st.disk.filter (fun t => t.loc.path == 1) = tasksOf parse 1 held

instance (st : State) (id : Nat) (held : Bytes) : Decidable (stateOk st id held) := by
  unfold stateOk
  infer_instance

def fed (held : Bytes) (r : Result) (st : State) : State := (feed parse 1 held 0 r).foldl specStep st

theorem sat_agenda_after_own_write :
    stateOk (stateOf .deferDay three) 0 three ∧
      (fed three (act three (storedAt three 0) .deferDay) (stateOf .deferDay three)).pending.map
        (·.loc) = [⟨1, 30⟩, ⟨1, 40⟩, ⟨2, 0⟩] := by
  decide +kernel

theorem sat_agenda_after_outside_change :
    stateOk (stateOf .deferDay three) 0 three ∧
      (fed three (act threeMoved (storedAt three 0) .deferDay) (stateOf .deferDay three)).pending =
        [onOtherNote] ∧
      (fed three (act oneGymLeft (storedAt three 11) .done) (stateOf .done three)).pending =
        [onOtherNote] ∧
      (fed three (act oneGymLeft (storedAt three 11) .done) (stateOf .done three)).display.map
        (·.status) = [.done, .open_, .open_] := by
  decide +kernel

theorem sat_agenda_after_a_failed_write :
    stateOk (stateOf .removeInvalid gluedTag) 0 gluedTag ∧
      (stateOf .removeInvalid gluedTag).display.map (·.invalid) = [0, 0] ∧
      (fed gluedTag (act gluedTag (storedAt gluedTag 0) .removeInvalid)
        (stateOf .removeInvalid gluedTag)).display.map (·.invalid) = [1, 0] := by
  decide +kernel

theorem sat_agenda_when_the_file_is_no_longer_utf8 :
    stateOk (stateOf .done twoTasks) 0 twoTasks ∧
      (stateOf .done twoTasks).display.map (·.status) = [.done, .done, .done] ∧
      (act twoTasksNotUtf8 (storedAt twoTasks 0) .done).verdict = .aborted .notUtf8 ∧
      (fed twoTasks (act twoTasksNotUtf8 (storedAt twoTasks 0) .done) (stateOf .done twoTasks)).pending =
        [onOtherNote] ∧
      OneTaskPerLine (entries twoTasksNotUtf8) := by
  decide +kernel

theorem sat_undo_reverts_the_row :
    (let first := act three (storedAt three 0) .deferDay
      let acted := specStep (initState (tasksOf parse 1 three) today) (.act ⟨1, 0⟩ .deferDay)
      let done := fed three first acted
      let undone := fed first.file (undo first.file first) done
      acted.display.map (·.sched) = [some (d 2026 12 8), none, none] ∧
        done.display.map (·.sched) = [some (d 2026 12 8), none, none] ∧ done.pending = [] ∧
        (feed parse 1 first.file 0 (undo first.file first)).filterMap reported = [(0, true)] ∧
        undone.display = tasksOf parse 1 three ∧ undone.pending = []) := by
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

def gymDone : Result := act gymLater (storedAt gymLater 20) .done

theorem sat_undo_with_changes_elsewhere :
    gymDone.file = b "- [x] Gym\n- [ ] Run\n- [x] Gym\n" ∧
      (undo (b "- [x] Gym\n- [ ] Run 5k\n- [x] Gym\n") gymDone).file =
        b "- [x] Gym\n- [ ] Run 5k\n- [ ] Gym\n" ∧
      (undo (b "- [x] Gym\n- [ ] Run\n- [x] Gym\n# New\n") gymDone).file =
        b "- [x] Gym\n- [ ] Run\n- [ ] Gym\n# New\n" ∧
      (undo (bom ++ gymDone.file) gymDone).file = bom ++ gymLater := by
  decide +kernel

def loneTick : Bytes := b "- [ ] a ` @due(bad)\n  b\n"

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
        (act loneTick (storedAt loneTick 0) .removeInvalid)).verdict = .aborted .unsafeEdit := by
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

theorem sat_undo_known_limit :
    (let first := act (b "- [ ] Gym\n- [ ] Gym\n") (storedAt (b "- [ ] Gym\n- [ ] Gym\n") 0) .done;
      first.file = b "- [x] Gym\n- [ ] Gym\n" ∧
        (undo (b "- [x] Gym\n") first).file = b "- [ ] Gym\n") := by
  decide +kernel

theorem corrupt_receipt_cannot_make_a_bom :
    (entriesOf alwaysOneTask 1 almostBom).map (·.task) = [bomReceipt.task] ∧
      splice almostBom bomReceipt.back = bom ++ b "[ ] x\n" ∧ isUtf8 almostBom = true ∧
      run alwaysOneTask 1 almostBom (.undo bomReceipt) =
        ⟨almostBom, almostBom, .aborted .unsafeEdit⟩ ∧
      run alwaysOneTask 1 (bom ++ almostBom) (.undo bomReceipt) =
        ⟨bom ++ almostBom, bom ++ almostBom, .aborted .unsafeEdit⟩ := by
  decide +kernel

def livenessHolds (parser : Parser) (held file : Bytes) (offset : Nat) (a : Action) : Bool :=
  let text := bodyOf file
  let now := entriesOf parser 1 text
  (entriesOf parser 1 (bodyOf held)).any (fun clicked => clicked.offset == offset &&
    now.any (fun e => isUtf8 file &&
      decide (IsStoredTask file now (storedAt held clicked.offset) e) && taskOk text e.source &&
      decide (InRange today) && decide (actionInRange a) && (outcomes e today a).any (fun new =>
        (permitted text e.source e.task new a).any (fun edits =>
          editStandsAlone text (parser text) e.source a edits &&
            decide (SeesOnlyTheEdit parser text e.source e.task a edits)))))

theorem sat_parser_sees_only_the_edit :
    ([(three, 0, Action.done), (rent, 8, .done), (rent, 8, .cancel), (rent, 8, .deferDay),
      (three, 0, .defer (d 2026 12 20)), (unclosed, 0, .deferDay), (splitLink, 0, .deferDay),
      (twoInvalid, 0, .removeInvalid), (twoRepeats, 0, .removeRepeat), (twoDates, 0, .done),
      (lastYears, 0, .done), (three, 21, .done), (linkedDate, 0, .done)].all (fun x =>
        livenessHolds parse x.1 x.1 x.2.1 x.2.2)) = true ∧
      livenessHolds parse three threeMoved 0 .deferDay = true ∧
      livenessHolds lazyParse lazyCheckbox lazyCheckbox 40 .done = true ∧
      livenessHolds lazyParse lazyCheckbox lazyCheckbox 14 .deferDay = true ∧
      livenessHolds parse gluedTag gluedTag 0 .removeInvalid = false ∧
      livenessHolds parse linkedDate linkedDate 0 .deferDay = false := by
  decide +kernel

def borrowed : Bytes := b "- [ ] A\n- [ ] @due(!highxxxxxxxx)\n"

def borrowedA : TaskSyntax := ⟨⟨2, 5⟩, .open_, [], [(⟨19, 24⟩, .high)]⟩

def borrowedB : TaskSyntax := ⟨⟨10, 13⟩, .open_, [⟨⟨14, 33⟩, ⟨15, 18⟩, ⟨19, 32⟩⟩], []⟩

theorem sat_borrowed_priority_is_excluded :
    taskOk borrowed borrowedB = true ∧
      editStandsAlone borrowed ⟨[borrowedA, borrowedB], []⟩ borrowedB .removeInvalid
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

end AnthologyWriteback.Examples
