import AnthologyAgenda.Examples

namespace AnthologyAgenda.Examples

open Anthology AnthologyAgenda

theorem sat_vault_nodup : nodupLocs vault = true := by decide +kernel

theorem sat_partition_both_sides :
    nodupLocs vault = true ∧ overMed ∈ vault ∧ overMed.status = .open_ ∧
      doneTask ∈ vault ∧ doneTask.status ≠ .open_ ∧ cancelledTask ∈ vault ∧
      cancelledTask.status ≠ .open_ := by
  decide +kernel

theorem sat_section_rules_every_section :
    sectionOf (agenda vault dec5) overMed = some .overdue ∧
      sectionOf (agenda vault dec5) rolled = some .today ∧
      sectionOf (agenda vault dec5) dueToday = some .today ∧
      sectionOf (agenda vault dec5) upHigh = some .upcoming ∧
      sectionOf (agenda vault dec5) upDeferredPastDue = some .upcoming ∧
      sectionOf (agenda vault dec5) inboxFlagged = some .inbox ∧
      sectionOf (agenda vault dec5) doneTask = none := by
  decide +kernel

theorem sat_due_wins_over_future_sched :
    sectionOf (agenda vault dec5) dueTodaySchedLater = some .today ∧
      dueTodaySchedLater.sched = some (d 2026 12 6) ∧ dueTodaySchedLater.due = some dec5 ∧
      sectionOf (agenda vault dec5) schedLaterDueSoon = some .upcoming ∧
      sectionOf (agenda vault (d 2026 12 6)) schedLaterDueSoon = some .today ∧
      sectionOf (agenda vault (d 2026 12 7)) schedLaterDueSoon = some .overdue := by
  decide +kernel

theorem sat_due_only_tomorrow_is_upcoming :
    dueTomorrowOnly.sched = none ∧ dueTomorrowOnly.due = some (d 2026 12 6) ∧
      sectionOf (agenda vault dec5) dueTomorrowOnly = some .upcoming ∧
      (sections (agenda vault dec5)).count dueTomorrowOnly = 1 := by
  decide +kernel

theorem sat_flag_counts_every_section :
    (agenda vault dec5).overdueFlagged = 1 ∧ (agenda vault dec5).todayFlagged = 2 ∧
      (agenda vault dec5).upcomingFlagged = 2 ∧ (agenda vault dec5).inboxFlagged = 1 ∧
      pastMaxFlagged.invalid = 0 ∧ pastMaxFlagged.flagged = true ∧
      todayFlagged.invalid = 0 ∧ todayFlagged.flagged = true := by
  decide +kernel

theorem sat_ties :
    overHighB.due = overHighC.due ∧ overHighB.prio = overHighC.prio ∧
      overHighB.loc ≠ overHighC.loc ∧
      schedToday.placement = schedTodayTie.placement ∧ schedToday.prio = schedTodayTie.prio ∧
      schedToday.loc ≠ schedTodayTie.loc ∧
      inboxFlagged.prio = inboxPlain.prio ∧ inboxFlagged.loc ≠ inboxPlain.loc ∧
      overHighB ∈ vault ∧ overHighC ∈ vault ∧ schedToday ∈ vault ∧ schedTodayTie ∈ vault ∧
      inboxFlagged ∈ vault ∧ inboxPlain ∈ vault := by
  decide +kernel

theorem sat_perm : nodupLocs vault = true ∧ vault.Perm vault.reverse ∧ vault ≠ vault.reverse :=
  ⟨by decide +kernel, (List.reverse_perm vault).symm, by decide +kernel⟩

theorem sat_forward_moves :
    before (d 2026 12 8) dec5 = false ∧
      sectionOf (agenda vault dec5) upHigh = some .upcoming ∧
      sectionOf (agenda vault (d 2026 12 8)) upHigh = some .today ∧
      before (d 2026 12 6) dec5 = false ∧
      sectionOf (agenda vault dec5) dueToday = some .today ∧
      sectionOf (agenda vault (d 2026 12 6)) dueToday = some .overdue ∧
      sectionOf (agenda vault dec5) upDeferredPastDue = some .upcoming ∧
      sectionOf (agenda vault (d 2026 12 8)) upDeferredPastDue = some .overdue := by
  decide +kernel

theorem sat_backward_moves :
    before (d 2026 12 3) dec5 = true ∧
      sectionOf (agenda vault dec5) overMed = some .overdue ∧
      sectionOf (agenda vault (d 2026 12 3)) overMed = some .today ∧
      sectionOf (agenda vault (d 2026 12 2)) overMed = some .upcoming ∧
      sectionOf (agenda vault dec5) schedToday = some .today ∧
      sectionOf (agenda vault (d 2026 12 4)) schedToday = some .upcoming := by
  decide +kernel

theorem sat_moves_by_due_alone :
    dueBetween (d 2026 12 5) (d 2026 12 6) schedLaterDueSoon = true ∧
      placedBetween (d 2026 12 5) (d 2026 12 6) schedLaterDueSoon = false ∧
      sectionOf (agenda vault dec5) schedLaterDueSoon ≠
        sectionOf (agenda vault (d 2026 12 6)) schedLaterDueSoon := by
  decide +kernel

theorem sat_scenario_wf : wf vault scenario = true := by decide +kernel

theorem sat_scenario_has_backward_date_change :
    before (d 2026 12 3) dec5 = true ∧ before (d 2026 11 30) (d 2026 12 12) = true := by
  decide

theorem sat_repeat_crosses_date_boundary :
    sectionOf (run {} vault dec5 []).view weekly = some .today ∧
      sectionOf (run {} vault dec5 [.act weekly.loc .done]).view weeklyDone = some .upcoming ∧
      sectionOf (run {} vault dec5 [.act weekly.loc .done, .date (d 2026 12 12)]).view
        weeklyDone = some .today ∧
      sectionOf (run {} vault dec5 [.act weekly.loc .done, .date (d 2026 12 11)]).view
        weeklyDone = some .upcoming := by
  decide +kernel

theorem sat_refusal_both_sides :
    ((run {} vault dec5 []).optimistic {} nearMax.loc .done).refusal = some .repeatPastMax ∧
      ((run {} vault dec5 []).optimistic {} weekly.loc .done).refusal = none ∧
      overflows (advance ⟨nearMax.sched, nearMax.due⟩ (.every ⟨1, .day⟩) dec5).sched = false ∧
      overflows (advance ⟨nearMax.sched, nearMax.due⟩ (.every ⟨1, .day⟩) dec5).due = true ∧
      ((run {} vault dec5 []).optimistic {} maxSched.loc .deferDay).refusal = some .deferPastMax ∧
      ((run {} vault dec5 []).optimistic {} upHigh.loc .deferDay).refusal = none := by
  decide +kernel

def small : List Task := [schedToday, weekly, overMed, inboxFlagged, dueToday]

def smallEdited : List Task :=
  [{ schedToday with prio := .high }, weekly, overMed, inboxFlagged, dueToday]

theorem sat_small_wf :
    wf small [.date (d 2026 12 3), .file 1 smallEdited, .file 1 [dueTodayShifted]] = true := by
  decide +kernel

theorem sat_applied :
    actOn true true (specRun small dec5 [.date (d 2026 12 3)]).display (d 2026 12 3) weekly.loc
        .done = .updated weeklyDone ∧
      actOn true true (specRun small dec5 []).display dec5 schedToday.loc (.defer (d 2026 12 8)) =
        .updated { schedToday with sched := some (d 2026 12 8) } := by
  decide +kernel

theorem sat_mid_is_file_or_date :
    [Op.file 1 smallEdited, .date (d 2026 12 1)].all Op.isFileOrDate = true := by decide

theorem sat_interleaved_failure_sees_edit :
    (run {} small dec5 [.act schedToday.loc .done, .file 1 smallEdited, .resolve 0 .fail]).store =
      smallEdited := by
  decide +kernel

theorem sat_success_shifts_later_offset :
    (run {} small dec5
        [.act schedToday.loc .done,
         .resolve 0 (.ok 1 [{ schedToday with status := .done }, weekly, overMed, inboxFlagged,
           dueTodayShifted] ⟨20, 5, 6⟩)]).store =
      [{ schedToday with status := .done }, weekly, overMed, inboxFlagged, dueTodayShifted] ∧
      dueTodayShifted.loc ≠ dueToday.loc := by
  decide +kernel

theorem sat_stacked_writes :
    (run {} small dec5 [.act schedToday.loc .deferDay, .act schedToday.loc .deferDay]).store =
      replaceLoc small { schedToday with sched := some (d 2026 12 7) } ∧
    (run {} small dec5
        [.act schedToday.loc .deferDay, .act schedToday.loc .deferDay, .resolve 0 .fail]).store =
      small ∧
    (run {} small dec5
        [.act schedToday.loc .deferDay, .act schedToday.loc .deferDay, .resolve 0 .fail,
         .resolve 1 .fail]).store = small ∧
    (run {} small dec5
        [.act schedToday.loc .deferDay, .act schedToday.loc .deferDay, .resolve 1 .fail]).store =
      replaceLoc small { schedToday with sched := some (d 2026 12 6) } ∧
    (run {} small dec5
        [.act schedToday.loc .deferDay, .act schedToday.loc .deferDay, .act schedToday.loc .deferDay,
         .resolve 1 .fail]).store =
      replaceLoc small { schedToday with sched := some (d 2026 12 6) } := by
  decide +kernel

theorem sat_stacked_fail_hypotheses :
    wf small [] = true ∧ ([] : List Op).all Op.isFileOrDate = true ∧
      actOn true true (specRun small dec5 []).display dec5 schedToday.loc .deferDay =
        .updated { schedToday with sched := some (d 2026 12 6) } ∧
      ((run {} small dec5 [.act schedToday.loc .deferDay]).optimistic {} schedToday.loc
        .deferDay).isApplied = true := by
  decide +kernel

theorem sat_success_keeps_other_write :
    (run {} [rowA, rowB] dec5
        [.act rowA.loc .done, .act rowB.loc .done]).store = [rowADone, rowBDone] ∧
    (run {} [rowA, rowB] dec5
        [.act rowA.loc .done, .act rowB.loc .done,
         .resolve 0 (.ok 3 [rowADone, rowB] (sameSize 0))]).store = [rowADone, rowBDone] ∧
    (run {} [rowA, rowB] dec5
        [.act rowA.loc .done, .act rowB.loc .done,
         .resolve 0 (.ok 3 [rowADone, rowB] (sameSize 0)), .resolve 1 .fail]).store =
      [rowADone, rowB] := by
  decide +kernel

theorem sat_success_keeps_stacked_write :
    (run {} [rowA, rowB] dec5
        [.act rowA.loc .deferDay, .act rowA.loc .deferDay,
         .resolve 0 (.ok 3 [{ rowA with sched := some (d 2026 12 6) }, rowB] (sameSize 0))]).store =
      [{ rowA with sched := some (d 2026 12 7) }, rowB] := by
  decide +kernel

theorem sat_success_shifts_pending_offset :
    (run {} [inboxA, rowB] dec5
        [.act inboxA.loc (.defer (d 2026 12 8)), .act rowB.loc .done,
         .resolve 0 (.ok 3 [inboxADeferred, rowBShifted] insertSched)]).store =
      [inboxADeferred, { rowBShifted with status := .done }] ∧
    (run {} [inboxA, rowB] dec5
        [.act inboxA.loc (.defer (d 2026 12 8)), .act rowB.loc .done,
         .resolve 0 (.ok 3 [inboxADeferred, rowBShifted] insertSched), .resolve 1 .fail]).store =
      [inboxADeferred, rowBShifted] ∧
    (run {} [inboxA, rowB] dec5
        [.act inboxA.loc (.defer (d 2026 12 8)), .act rowB.loc .done,
         .resolve 0 (.ok 3 [inboxADeferred, rowBShifted] insertSched),
         .resolve 1 (.ok 3 [inboxADeferred, { rowBShifted with status := .done }] (sameSize 37))]).store =
      [inboxADeferred, { rowBShifted with status := .done }] ∧
    insertSched.remap rowB.loc.offset = some 37 := by
  decide +kernel

theorem sat_vanished_target_dropped :
    (run {} [rowA, rowB] dec5
        [.act rowA.loc .cancel, .act rowB.loc .done,
         .resolve 0 (.ok 3 [{ rowA with status := .cancelled }] (sameSize 0))]).store =
      [{ rowA with status := .cancelled }] ∧
    (run {} [rowA, rowB] dec5
        [.act rowA.loc .cancel, .act rowB.loc .done,
         .resolve 0 (.ok 3 [{ rowA with status := .cancelled }, rowB] ⟨0, 30, 30⟩)]).store =
      [{ rowA with status := .cancelled }, rowB] ∧
    (run {} [rowA, rowB] dec5
        [.act rowA.loc .cancel, .act rowB.loc .done,
         .resolve 0 (.ok 3 [{ rowA with status := .cancelled }] (sameSize 0)),
         .resolve 1 .fail]).store = [{ rowA with status := .cancelled }] := by
  decide +kernel

theorem sat_external_drops_pending :
    (run {} [rowA, rowB, overMed] dec5
        [.act rowA.loc .done, .act rowB.loc .deferDay, .act overMed.loc .cancel,
         .file 3 [{ rowA with prio := .high }, rowB]]).store =
      [{ overMed with status := .cancelled }, { rowA with prio := .high }, rowB] ∧
    (run {} [rowA, rowB, overMed] dec5
        [.act rowA.loc .done, .act rowB.loc .deferDay, .act overMed.loc .cancel,
         .file 3 [{ rowA with prio := .high }, rowB], .resolve 1 .fail,
         .resolve 2 .fail]).store = [overMed, { rowA with prio := .high }, rowB] := by
  decide +kernel

theorem sat_replay_refusal_not_shown :
    (run {} [flaggedA] dec5
        [.act flaggedA.loc .deferDay, .act flaggedA.loc .removeInvalid]).store =
      [{ flaggedA with sched := some (d 2026 12 6), invalid := 0 }] ∧
    (run {} [flaggedA] dec5
        [.act flaggedA.loc .deferDay, .act flaggedA.loc .removeInvalid,
         .resolve 0 (.ok 3 [{ flaggedA with sched := some (d 2026 12 6), invalid := 0 }]
           (sameSize 0))]).store =
      [{ flaggedA with sched := some (d 2026 12 6), invalid := 0 }] ∧
    (specRun [flaggedA] dec5
        [.act flaggedA.loc .deferDay, .act flaggedA.loc .removeInvalid,
         .resolve 0 (.ok 3 [{ flaggedA with sched := some (d 2026 12 6), invalid := 0 }]
           (sameSize 0))]).pending.length = 1 := by
  decide +kernel

theorem sat_success_hypotheses_with_other_pending :
    wf [inboxA, rowB] [.act rowB.loc .done, .file 3 [inboxADeferred, rowBShifted]] = true ∧
      actOn true true (specRun [inboxA, rowB] dec5 [.act rowB.loc .done]).display dec5 inboxA.loc
        (.defer (d 2026 12 8)) = .updated inboxADeferred ∧
      (specRun [inboxA, rowB] dec5 [.act rowB.loc .done]).pending.length = 1 := by
  decide +kernel

theorem sat_defer_day_both_sides :
    applyAction true true dec5 rolled .deferDay = .updated { rolled with sched := some (d 2026 12 6) } ∧
      applyAction true true dec5 upHigh .deferDay =
        .updated { upHigh with sched := some (d 2026 12 9) } ∧
      applyAction true true dec5 dueToday .deferDay =
        .updated { dueToday with sched := some (d 2026 12 6) } ∧
      applyAction true true dec5 maxSched .deferDay = .refused .deferPastMax := by
  decide +kernel

theorem sat_token_removal_both_sides :
    applyAction true true dec5 twoInvalid .removeInvalid =
        .updated { twoInvalid with invalid := 1 } ∧
      applyAction true true dec5 upHigh .removeInvalid = .refused .noSuchToken ∧
      applyAction true true dec5 pastMaxFlagged .removeRepeat =
        .updated { pastMaxFlagged with rule := none, pastMax := false } ∧
      applyAction true true dec5 weekly .removeRepeat = .refused .noSuchToken := by
  decide +kernel

theorem sat_remap_text_mismatch_dropped :
    (run {} [inboxAText, rowBText] dec5
        [.act inboxAText.loc (.defer (d 2026 12 8)), .act rowBText.loc .done,
         .resolve 0 (.ok 3 [inboxATextDeferred, otherTextAt37] insertSched)]).store =
      [inboxATextDeferred, otherTextAt37] ∧
    (run {} [inboxAText, rowBText] dec5
        [.act inboxAText.loc (.defer (d 2026 12 8)), .act rowBText.loc .done,
         .resolve 0 (.ok 3 [inboxATextDeferred, otherTextAt37] insertSched),
         .resolve 1 .fail]).store =
      [inboxATextDeferred, otherTextAt37] ∧
    (specRun [inboxAText, rowBText] dec5
        [.act inboxAText.loc (.defer (d 2026 12 8)), .act rowBText.loc .done,
         .resolve 0 (.ok 3 [inboxATextDeferred, otherTextAt37] insertSched)]).pending = [] := by
  decide +kernel

theorem sat_remap_text_match_kept :
    (run {} [inboxAText, rowBText] dec5
        [.act inboxAText.loc (.defer (d 2026 12 8)), .act rowBText.loc .done,
         .resolve 0 (.ok 3 [inboxATextDeferred, rowBTextShifted] insertSched)]).store =
      [inboxATextDeferred, { rowBTextShifted with status := .done }] := by
  decide +kernel

theorem sat_remap_text_guard_hypotheses :
    fileWF 3 [inboxATextDeferred, otherTextAt37] = true ∧
      wf [inboxAText, rowBText] [.file 3 [inboxATextDeferred, otherTextAt37]] = true ∧
      inboxAText.loc.path = rowBText.loc.path ∧ inboxAText.loc ≠ rowBText.loc ∧
      actOn true true (specRun [inboxAText, rowBText] dec5 []).display dec5 inboxAText.loc
        (.defer (d 2026 12 8)) = .updated inboxATextDeferred ∧
      actOn true true (specRun [inboxAText, rowBText] dec5
          [.act inboxAText.loc (.defer (d 2026 12 8))]).display dec5 rowBText.loc .done =
        .updated { rowBText with status := .done } ∧
      insertSched.remap rowBText.loc.offset = some 37 ∧
      otherTextAt37 ∈ [inboxATextDeferred, otherTextAt37] ∧
      otherTextAt37.loc = ⟨3, 37⟩ ∧
      otherTextAt37.text ≠ rowBText.text := by
  decide +kernel

theorem sat_succeed_wrong_path_no_op :
    (run {} [rowA, overMed] dec5
        [.act rowA.loc .done, .resolve 0 (.ok 1 [] (sameSize 0))]).store =
      (run {} [rowA, overMed] dec5 [.act rowA.loc .done]).store ∧
    (run {} [rowA, overMed] dec5
        [.act rowA.loc .done, .resolve 0 (.ok 1 [] (sameSize 0))]).view =
      (run {} [rowA, overMed] dec5 [.act rowA.loc .done]).view ∧
    (run {} [rowA, overMed] dec5
        [.act rowA.loc .done, .file 3 [rowA], .resolve 0 (.ok 1 [] (sameSize 0))]).store =
      (run {} [rowA, overMed] dec5 [.act rowA.loc .done, .file 3 [rowA]]).store := by
  decide +kernel

theorem sat_succeed_wrong_path_hypotheses :
    wf [rowA, overMed] [.file 1 []] = true ∧ ([] : List Op).all Op.isFileOrDate = true ∧
      actOn true true (specRun [rowA, overMed] dec5 []).display dec5 rowA.loc .done =
        .updated rowADone ∧
      (1 : Nat) ≠ rowA.loc.path := by
  decide +kernel

theorem sat_edit_remap_zero_new_len :
    (⟨10, 20, 0⟩ : Edit).remap 5 = some 5 ∧
      (⟨10, 20, 0⟩ : Edit).remap 10 = none ∧
      (⟨10, 20, 0⟩ : Edit).remap 15 = none ∧
      (⟨10, 20, 0⟩ : Edit).remap 30 = some 10 ∧
      (⟨10, 20, 0⟩ : Edit).remap 40 = some 20 ∧
      (⟨10, 0, 0⟩ : Edit).remap 10 = some 10 ∧
      (⟨10, 20, 5⟩ : Edit).remap 10 = some 10 ∧
      (⟨10, 20, 5⟩ : Edit).remap 30 = some 15 := by
  decide +kernel

theorem sat_delete_span_drops_pending_at_start :
    (run {} [rowA, rowB] dec5
        [.act rowA.loc .done, .act rowB.loc .cancel,
         .resolve 1 (.ok 3 [rowBAt0] deleteRowA)]).store = [rowBAt0] ∧
    (specRun [rowA, rowB] dec5
        [.act rowA.loc .done, .act rowB.loc .cancel,
         .resolve 1 (.ok 3 [rowBAt0] deleteRowA)]).pending = [] := by
  decide +kernel

end AnthologyAgenda.Examples
