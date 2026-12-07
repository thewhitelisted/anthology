import StrataWriteback.Examples

namespace StrataWriteback.Examples

open Strata StrataAgenda StrataWriteback

def offsetFound : Located → Option Nat
  | .found e => some e.offset
  | _ => none

theorem sat_offset_wins :
    OneTaskPerLine (entries week) ∧
      ∃ e ∈ entries week, e.offset = (gym 22 "Tue").offset ∧ e.line = (gym 22 "Tue").line := by
  decide +kernel

theorem sat_chosen_has_line : offsetFound (locate (entries week) (gym 22 "Tue")) = some 22 := by
  decide +kernel

theorem sat_locate_every_branch :
    OneTaskPerLine (entries twoGyms) ∧
      offsetFound (locate (entries twoGyms) (gym 22 "Tue")) = some 22 ∧
      offsetFound (locate (entries twoGyms) (gym 13 "Tue")) = some 6 ∧
      offsetFound (locate (entries twoGyms) (gym 14 "Tue")) = some 22 ∧
      offsetFound (locate (entries twoGyms) (gym 14 "Mon")) = some 6 ∧
      locate (entries twoGyms) (gym 14 "Fri") = .ambiguous ∧
      locate (entries twoGyms) ⟨6, b "- [ ] Swim", some (b "Mon")⟩ = .notFound := by
  decide +kernel

theorem locate_prefers_offset_to_heading :
    offsetFound (locate (entries week) (gym 22 "Tue")) = some 22 ∧
      (storedAt week 22).heading = some (b "Tue") ∧
      offsetFound (locate (entries weekWithoutMonday) (gym 22 "Tue")) = some 22 ∧
      (storedAt weekWithoutMonday 22).heading = some (b "Wed") ∧
      (storedAt weekWithoutMonday 6) = gym 6 "Tue" := by
  decide +kernel

theorem sat_scan_order :
    OneTaskPerLine (entries twoGyms) ∧ (entries twoGyms).Perm (entries twoGyms).reverse ∧
      entries twoGyms ≠ (entries twoGyms).reverse :=
  ⟨by decide +kernel, (List.reverse_perm _).symm, by decide +kernel⟩

theorem sat_unique_line :
    OneTaskPerLine (entries rent) ∧
      ∃ e ∈ entries rent, e.line = (storedAt rent 8).line ∧
        ∀ o ∈ entries rent, o.line = (storedAt rent 8).line → o = e := by
  decide +kernel

theorem offsets_past_the_end_and_inside_a_character :
    (bodyOf rent).length = 86 ∧ (bodyOf rent)[85]? = some 169 ∧
      ([0, 11, 85, 86, 100000].all (fun o =>
        offsetFound (locate (entries rent) { storedAt rent 8 with offset := o }) == some 8)) = true := by
  decide +kernel

theorem sat_parses_well :
    ParsesWell parse week ∧ ParsesWell parse (bodyOf rent) ∧ ParsesWell parse fencedThenTask ∧
      ParsesWell parse wrapped ∧ ParsesWell parse unclosed ∧ ParsesWell parse twoInvalid ∧
      ParsesWell parse lastYears ∧ ParsesWell parse pastMax ∧ ParsesWell parse dueOverflow ∧
      ParsesWell parse three ∧ ParsesWell parse hardBreak ∧ ParsesWell parse (bodyOf notUtf8) := by
  decide +kernel

def rentLine (line : String) : Bytes := bom ++ b "# Home\r\n" ++ b line ++ b "\r\n- [x] Call é"

theorem sat_complete_repeating :
    write rent (storedAt rent 8) .done =
        ⟨rentLine "- [ ] Rent @sched(2027-01-01) @due(2027-01-03) @every(1m) !high",
          (write rent (storedAt rent 8) .done).verdict⟩ ∧
      (write rent (storedAt rent 8) .done).verdict.isWritten = true ∧
      editOf (write rent (storedAt rent 8) .done).verdict = ⟨26, 27, 27⟩ := by
  decide +kernel

theorem sat_complete_once :
    (write three (storedAt three 0) .done).file = b "- [x] Plan\n- [ ] Gym\n- [ ] Gym\n" ∧
      (write three (storedAt three 0) .done).verdict.isWritten = true ∧
      editOf (write three (storedAt three 0) .done).verdict = ⟨3, 1, 1⟩ := by
  decide +kernel

theorem sat_cancel :
    (write rent (storedAt rent 8) .cancel).file =
        rentLine "- [-] Rent @sched(2026-12-01) @due(2026-12-03) @every(1m) !high" ∧
      (write rent (storedAt rent 8) .cancel).verdict.isWritten = true := by
  decide +kernel

theorem sat_defer_never_moves_due :
    (write rent (storedAt rent 8) .deferDay).file =
        rentLine "- [ ] Rent @sched(2026-12-08) @due(2026-12-03) @every(1m) !high" ∧
      (write rent (storedAt rent 8) .deferDay).verdict.isWritten = true := by
  decide +kernel

theorem sat_defer_adds_sched :
    (write three (storedAt three 0) (.defer (d 2026 12 20))).file =
        b "- [ ] Plan @sched(2026-12-20)\n- [ ] Gym\n- [ ] Gym\n" ∧
      (write three (storedAt three 0) (.defer (d 2026 12 20))).verdict.isWritten = true ∧
      editOf (write three (storedAt three 0) (.defer (d 2026 12 20))).verdict = ⟨10, 0, 19⟩ ∧
      (writeBack { insertAfterCheckbox := true } parse 1 three (storedAt three 0) today
        (.defer (d 2026 12 20))).file = b "- [ ] @sched(2026-12-20) Plan\n- [ ] Gym\n- [ ] Gym\n" := by
  decide +kernel

theorem sat_defer_keeps_trailing_blanks :
    (write hardBreak (storedAt hardBreak 0) .deferDay).file =
        b "- [ ] Water @sched(2026-12-08)  \n  the plants\n" ∧
      (write hardBreak (storedAt hardBreak 0) .deferDay).verdict.isWritten = true := by
  decide +kernel

theorem sat_remove_tokens :
    (write twoInvalid (storedAt twoInvalid 0) .removeInvalid).file =
        b "- [ ] Tax @sched(fri) now\n- [ ] Next" ∧
      (write twoInvalid (storedAt twoInvalid 0) .removeInvalid).verdict.isWritten = true ∧
      (write pastMax (storedAt pastMax 0) .removeRepeat).file = b "- [ ] Audit @sched(9990-01-01)\n" ∧
      (write pastMax (storedAt pastMax 0) .removeRepeat).verdict.isWritten = true := by
  decide +kernel

theorem sat_pending_on_every_task :
    (entries three).length = 3 ∧
      (entries three).all (fun e =>
        (remapPending 1 (editOf (write three (storedAt three 0) .deferDay).verdict)
          ((entries (write three (storedAt three 0) .deferDay).file).map (·.task))
          ⟨0, e.task.loc, .done, today, e.task.text⟩).isSome) = true := by
  decide +kernel

theorem sat_every_verdict :
    (write three (storedAt three 0) .done).verdict.isWritten = true ∧
      (write notUtf8 (storedAt notUtf8 0) .done).verdict = .aborted .notUtf8 ∧
      (write fenced ⟨4, b "- [ ] Water", none⟩ .done).verdict = .aborted .notFound ∧
      (write twoGyms (gym 14 "Fri") .done).verdict = .aborted .ambiguous ∧
      (write unclosed (storedAt unclosed 0) .deferDay).verdict = .aborted .unsafeEdit ∧
      (write rent (storedAt rent 73) .done).verdict = .refused .notOnAgenda ∧
      (write dueOverflow (storedAt dueOverflow 0) .done).verdict = .refused .repeatPastMax ∧
      (write (b "- [ ] Audit @sched(9999-12-31)\n") ⟨0, b "- [ ] Audit @sched(9999-12-31)", none⟩
        .deferDay).verdict = .refused .deferPastMax ∧
      (write three (storedAt three 0) .removeInvalid).verdict = .refused .noSuchToken := by
  decide +kernel

theorem sat_fenced_line_is_passed_over :
    (write fencedThenTask ⟨4, b "- [ ] Water", none⟩ .done).file =
      b "```\n- [ ] Water\n```\n- [x] Water\n" := by
  decide +kernel

theorem sat_bom : bomOf (bodyOf rent) = [] ∧ bomOf rent = bom := by
  decide +kernel

def seesOnlyTheEdit (rules : Rules) (file : Bytes) (offset : Nat) (a : Action) : Bool :=
  (parse (bodyOf file)).any (fun r =>
    let text := bodyOf file
    let old := taskOf rules 1 text r
    let all := entriesOf rules parse 1 text
    isUtf8 file && decide (ParsesWell parse text) && decide (r.lineStart text = offset) &&
      locate all (storedAt file offset) == .found (entryOf rules 1 text r) &&
      decide (InRange today) && decide (deferInRange a) &&
      (a != .removeRepeat || (meaningTokens text r Meaning.isRepeat).length == 1) &&
      (accepted (actOn true true (all.map (·.task)) today old.loc a)).any (fun new =>
        decide (ParserSeesOnlyTheEdit parse text r old a (plan rules text r old new a))))

theorem sat_parser_sees_only_the_edit :
    seesOnlyTheEdit {} three 0 .done = true ∧ seesOnlyTheEdit {} rent 8 .done = true ∧
      seesOnlyTheEdit {} rent 8 .cancel = true ∧ seesOnlyTheEdit {} rent 8 .deferDay = true ∧
      seesOnlyTheEdit {} three 0 (.defer (d 2026 12 20)) = true ∧
      seesOnlyTheEdit ⟨true, true⟩ three 0 (.defer (d 2026 12 20)) = true ∧
      seesOnlyTheEdit {} twoInvalid 0 .removeInvalid = true ∧
      seesOnlyTheEdit {} pastMax 0 .removeRepeat = true ∧
      seesOnlyTheEdit {} lastYears 0 .done = true ∧
      seesOnlyTheEdit {} unclosed 0 .deferDay = false ∧
      seesOnlyTheEdit ⟨false, true⟩ unclosed 0 .deferDay = true := by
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
