import AnthologyWriteback.WrongModels

namespace AnthologyWriteback.Examples

open Anthology AnthologyAgenda AnthologyWriteback
open AnthologyParse (Span)

def setsAt (file : Bytes) (offset : Nat) (a : Action) (next : Bytes) : Prop :=
  let before := entryAt file offset
  let after := entryAt next offset
  (act file (storedAt file offset) a).file = next ∧
    WritesTheTask run parse 1 file (storedAt file offset) today a before after ∧
    taskOk (bodyOf file) before.source = true ∧ actionInRange a ∧
    ReadsTheEditAlone parse 1 (bodyOf file) before today a ∧
    (outcomes before today a).any (fun new =>
      (permitted (bodyOf file) before.source before.task new a).any (fun edits =>
        faithful parse 1 (bodyOf file) before (reflag new) edits)) = true ∧
    livenessHolds parse file file offset a = true

instance (file : Bytes) (offset : Nat) (a : Action) (next : Bytes) :
    Decidable (setsAt file offset a next) := by
  unfold setsAt
  infer_instance

theorem sat_repeat_inserted :
    setsAt three 0 (.setRepeat (.every ⟨1, .week⟩) none)
      (b "- [ ] Plan @every(1w)\n- [ ] Gym\n- [ ] Gym\n") := by
  decide +kernel

theorem sat_repeat_and_date_inserted :
    setsAt three 11 (.setRepeat (.after ⟨2, .day⟩) (some (d 2026 12 20)))
      (b "- [ ] Plan\n- [ ] Gym @after(2d) @sched(2026-12-20)\n- [ ] Gym\n") := by
  decide +kernel

theorem sat_due_inserted :
    setsAt three 0 (.setDue (d 2026 12 20))
      (b "- [ ] Plan @due(2026-12-20)\n- [ ] Gym\n- [ ] Gym\n") := by
  decide +kernel

theorem sat_repeat_replaced :
    setsAt rent 8 (.setRepeat (.after ⟨2, .day⟩) none)
      (bom ++
        b "# Home\r\n- [ ] Rent @sched(2026-12-01) @due(2026-12-03) @after(2d) !high\r\n- [x] Call é") := by
  decide +kernel

theorem sat_repeat_and_date_replaced :
    setsAt rent 8 (.setRepeat (.every ⟨1, .week⟩) (some (d 2026 12 20)))
      (bom ++
        b "# Home\r\n- [ ] Rent @sched(2026-12-20) @due(2026-12-03) @every(1w) !high\r\n- [x] Call é") := by
  decide +kernel

theorem sat_due_replaced :
    setsAt rent 8 (.setDue (d 2026 12 20))
      (bom ++
        b "# Home\r\n- [ ] Rent @sched(2026-12-01) @due(2026-12-20) @every(1m) !high\r\n- [x] Call é") := by
  decide +kernel

theorem sat_first_of_two_repeats_replaced :
    setsAt twoRepeats 0 (.setRepeat (.after ⟨2, .day⟩) none)
      (b "- [ ] Audit @sched(9990-01-01) @after(2d) #tax @every(1w)\n") := by
  decide +kernel

theorem sat_first_valid_dates_replaced :
    setsAt twoDates 0 (.setRepeat (.after ⟨2, .day⟩) (some (d 2026 12 20)))
      (b ("- [ ] Pay @sched(soon) @sched(2026-12-20) @due(2026-12-03) " ++
          "@sched(2026-12-09) @due(2026-12-20) @after(2d)\n")) := by
  decide +kernel

theorem sat_due_before_trailing_blanks :
    setsAt hardBreak 0 (.setDue (d 2026 12 20))
      (b "- [ ] Water @due(2026-12-20)  \n  the plants\n") := by
  decide +kernel

theorem sat_due_after_the_checkbox :
    setsAt unclosed 0 (.setDue (d 2026 12 20))
      (b "- [ ] @due(2026-12-20) Trip @due(2026-12-1\n- [ ] Next\n") := by
  decide +kernel

theorem sat_repeat_after_the_checkbox :
    setsAt splitLink 0 (.setRepeat (.after ⟨2, .day⟩) (some (d 2026 12 20)))
      (b "- [ ] @after(2d) @sched(2026-12-20) see [doc](url\n  \"title\") end\n") := by
  decide +kernel

theorem sat_set_keeps_what_was_there :
    (entryAt (bodyOf rent) 8).task.due = some (d 2026 12 3) ∧
      (entryAt (bodyOf rent) 8).task.sched = some (d 2026 12 1) ∧
      (entryAt (bodyOf rent) 8).task.rule = some (.every ⟨1, .month⟩) ∧
      (validTokens twoRepeats (entryAt twoRepeats 0).source (.repeats (.after ⟨2, .day⟩))).length = 2 ∧
      (validTokens twoDates (entryAt twoDates 0).source (.sched today)).length = 2 ∧
      (validTokens twoDates (entryAt twoDates 0).source (.due today)).length = 2 ∧
      (validTokens three (entryAt three 0).source (.due today)).length = 0 := by
  decide +kernel

theorem sat_set_is_refused_on_a_closed_task :
    [Action.setRepeat (.every ⟨1, .week⟩) none, .setDue (d 2026 12 20)].all (fun a =>
      act planDone (storedAt planDone 0) a == ⟨planDone, planDone, .refused .notOnAgenda⟩) = true := by
  decide +kernel

theorem sat_set_out_of_range_is_not_written :
    [Action.setRepeat (.every ⟨0, .week⟩) none, .setRepeat (.after ⟨maxCount + 1, .day⟩) none,
      .setRepeat (.every ⟨1, .week⟩) (some (d 2026 2 30)), .setDue (d 2026 2 30)].all (fun a =>
      !decide (actionInRange a) &&
        act three (storedAt three 0) a == ⟨three, three, .aborted .unsafeEdit⟩) = true := by
  decide +kernel

theorem sat_set_on_changed_notes :
    act planTwice (storedAt three 0) (.setDue (d 2026 12 20)) =
        ⟨planTwice, planTwice, .aborted .ambiguous⟩ ∧
      act planDone (storedAt three 0) (.setDue (d 2026 12 20)) =
        ⟨planDone, planDone, .aborted .notFound⟩ ∧
      livenessHolds parse three threeMoved 0 (.setDue (d 2026 12 20)) = true ∧
      livenessHolds parse three threeMoved 0 (.setRepeat (.every ⟨1, .week⟩) none) = true := by
  decide +kernel

theorem sat_intervals :
    intervalInRange ⟨1, .day⟩ ∧ intervalInRange ⟨maxCount, .year⟩ ∧ ¬ intervalInRange ⟨0, .day⟩ ∧
      ¬ intervalInRange ⟨maxCount + 1, .day⟩ ∧ formatInterval ⟨1, .day⟩ = b "1d" ∧
      formatInterval ⟨2, .week⟩ = b "2w" ∧ formatInterval ⟨10, .month⟩ = b "10m" ∧
      formatInterval ⟨maxCount, .year⟩ = b "4294967295y" ∧
      parseInterval (b "4294967295y") = some ⟨maxCount, .year⟩ := by
  decide +kernel

end AnthologyWriteback.Examples
