import AnthologyAgenda.Witnesses

namespace AnthologyAgenda.Examples

open Anthology AnthologyAgenda

def agendaWith (cls : Date → Task → Option Section) (tasks : List Task) (today : Date) : Agenda :=
  let pk (s : Section) := tasks.filter (fun t => cls today t == some s)
  let fl (s : Section) := ((pk s).filter (·.flagged)).length
  { overdue := sortBy overdueKey (pk .overdue)
    today := sortBy todayFullKey (pk .today)
    upcoming := sortBy upcomingKey (pk .upcoming)
    inbox := sortBy inboxKey (pk .inbox)
    overdueFlagged := fl .overdue
    todayFlagged := fl .today
    upcomingFlagged := fl .upcoming
    inboxFlagged := fl .inbox }

def openPlacedByToday (today : Date) (t : Task) : Bool :=
  t.status == .open_ && match t.placement with
    | some p => !before today p
    | none => false

def agendaOverlap (tasks : List Task) (today : Date) : Agenda :=
  { agenda tasks today with
    today := sortBy todayFullKey (tasks.filter (openPlacedByToday today)) }

def classifyDueTodayOverdue (today : Date) (t : Task) : Option Section :=
  if t.status ≠ .open_ then none
  else if (match t.due with | some d => !before today d | none => false) then some .overdue
  else match t.placement with
    | none => some .inbox
    | some p => if before today p then some .upcoming else some .today

def agendaDueTodayOverdue : AgendaFn := agendaWith classifyDueTodayOverdue

def classifyLiteral (today : Date) (t : Task) : Option Section :=
  if t.status ≠ .open_ then none
  else if pastDue today t then some .overdue
  else match t.placement with
    | none => some .inbox
    | some p => if before today p then some .upcoming else some .today

def agendaLiteral : AgendaFn := agendaWith classifyLiteral

def agendaTodayDateFirst (tasks : List Task) (today : Date) : Agenda :=
  { agenda tasks today with
    today := sortBy upcomingKey (pick tasks today .today) }

def agendaInboxDiscovery (tasks : List Task) (today : Date) : Agenda :=
  { agenda tasks today with
    inbox := rankOrder.flatMap (fun p => (pick tasks today .inbox).filter (fun t => t.prio == p)) }

def classifyDropsMissed (today : Date) (t : Task) : Option Section :=
  match classify today t, t.placement with
  | some .today, some p => if p == today then some .today else none
  | s, _ => s

def agendaDropsMissed : AgendaFn := agendaWith classifyDropsMissed

def classifyHorizon (today : Date) (t : Task) : Option Section :=
  match classify today t, t.placement with
  | some .upcoming, some p => if before (addDays today 7) p then none else some .upcoming
  | s, _ => s

def agendaHorizon : AgendaFn := agendaWith classifyHorizon

def farUp : Task := mk 3 0 .none_ (some (d 2026 12 20)) none

def agendaFlagsAll (tasks : List Task) (today : Date) : Agenda :=
  let all := (tasks.filter (fun t => t.status == .open_ && t.flagged)).length
  { agenda tasks today with
    overdueFlagged := all, todayFlagged := all, upcomingFlagged := all, inboxFlagged := all }

def cfgForwardOnly : Config := { backward := false }
def cfgKeepRemoved : Config := { eraseRemoved := false }
def cfgUpcomingRankFirst : Config := { upcomingOrder := .rankFirst }
def cfgDueOpenClosed : Config := { dueRange := .openClosed }
def cfgDueClosedOpen : Config := { dueRange := .closedOpen }
def cfgMoversDup : Config := { dedupeMovers := false }
def cfgRevertKeep : Config := { revert := .keep }
def cfgRevertStoreOnly : Config := { revert := .storeOnly }
def cfgExternalKeeps : Config := { externalKeeps := true }
def cfgFailLaterOverlay : Config := { revert := .laterOverlay }
def cfgFailDropOnly : Config := { revert := .dropOnly }
def cfgSuccessDropsAll : Config := { success := .dropAll }
def cfgSuccessStale : Config := { success := .stale }
def cfgSuccessNoTextCheck : Config := { success := .remapNoText }
def cfgRemapAliasZero : Config := { success := .remapAliasZero }
def cfgNoSucceedPathCheck : Config := { checkSucceedPath := false }
def cfgNoDueCheck : Config := { checkDue := false }
def cfgNoDeferCheck : Config := { checkDefer := false }
def cfgRowKeepsOld : Config := { rowErasesOld := false }
def cfgPatchOnly : Config := { reparse := false }

def deferFromSched (today : Date) (t : Task) : Action → Local
  | .deferDay =>
    let next := nextDay (t.sched.getD today)
    if overflows (some next) then .refused .deferPastMax else .updated { t with sched := some next }
  | a => applyAction true true today t a

def removeAllInvalid (today : Date) (t : Task) : Action → Local
  | .removeInvalid => if t.invalid = 0 then .refused .noSuchToken else .updated { t with invalid := 0 }
  | a => applyAction true true today t a

theorem wrong_overlap_fails_partition : ¬ Partition agendaOverlap := by
  intro h
  have := h [overMed] dec5 overMed (by decide)
  revert this
  decide +kernel

theorem wrong_drops_missed_fails_partition : ¬ Partition agendaDropsMissed := by
  intro h
  have := h [rolled] dec5 rolled (by decide)
  revert this
  decide +kernel

theorem wrong_due_today_overdue_fails_section_rules : ¬ SectionRules agendaDueTodayOverdue := by
  intro h
  have hin : dueToday ∈ (agendaDueTodayOverdue [dueToday] dec5).overdue := by decide +kernel
  obtain ⟨_, _, due, hd, hb⟩ := ((h [dueToday] dec5 dueToday (by decide)).1).1 hin
  cases hd
  revert hb
  decide +kernel

theorem wrong_literal_fails_section_rules : ¬ SectionRules agendaLiteral := by
  intro h
  have := ((h [dueTodaySchedLater] dec5 dueTodaySchedLater (by decide)).2.1).2
    ⟨List.mem_singleton_self _, rfl, fun _ h => by cases h; decide, Or.inl rfl⟩
  revert this
  decide +kernel

theorem wrong_flags_all_fails_section_rules : ¬ SectionRules agendaFlagsAll := by
  intro h
  have := (h [flaggedUp] dec5 flaggedUp (by decide)).2.2.2.2.1
  revert this
  decide +kernel

theorem wrong_today_date_first_fails_sorted : ¬ Sorted agendaTodayDateFirst := by
  intro h
  have := (h [rolled, highToday] dec5 (by decide)).2.1
  revert this
  decide +kernel

theorem wrong_inbox_discovery_fails_perm_invariant : ¬ PermInvariant agendaInboxDiscovery := by
  intro h
  have := h [inboxFlagged, inboxPlain] [inboxPlain, inboxFlagged] dec5 (by decide)
    (List.Perm.swap _ _ _)
  revert this
  decide +kernel

theorem wrong_drops_missed_fails_forward_monotone : ¬ ForwardMonotone agendaDropsMissed := by
  intro h
  have := h [schedToday] dec5 (d 2026 12 6) schedToday (by decide) (by decide) rfl (by decide)
  revert this
  decide +kernel

theorem wrong_horizon_fails_moves_only_across_boundary :
    ¬ MovesOnlyAcrossBoundary agendaHorizon := by
  intro h
  have := h [farUp] dec5 (d 2026 12 14) farUp (by decide) (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_forward_only_fails_index_correct : ¬ IndexCorrect cfgForwardOnly := by
  intro h
  have := (h [overMed] dec5 [.date (d 2026 12 2)] (by decide)).1
  revert this
  decide +kernel

theorem forward_only_counterexample_is_backward : before (d 2026 12 2) dec5 = true := by decide

theorem wrong_keep_removed_fails_index_correct : ¬ IndexCorrect cfgKeepRemoved := by
  intro h
  have := (h [inboxFlagged] dec5 [.file 1 []] (by decide)).1
  revert this
  decide +kernel

theorem wrong_upcoming_rank_first_fails_index_correct : ¬ IndexCorrect cfgUpcomingRankFirst := by
  intro h
  have := (h [upHigh, dueTomorrowOnly] dec5 [] (by decide)).1
  revert this
  decide +kernel

theorem wrong_due_open_closed_fails_index_correct : ¬ IndexCorrect cfgDueOpenClosed := by
  intro h
  have := (h [dueToday] dec5 [.date (d 2026 12 6)] (by decide)).1
  revert this
  decide +kernel

theorem wrong_due_closed_open_fails_index_correct : ¬ IndexCorrect cfgDueClosedOpen := by
  intro h
  have := (h [schedLaterDueSoon] dec5 [.date (d 2026 12 6)] (by decide)).1
  revert this
  decide +kernel

theorem wrong_movers_dup_fails_index_correct : ¬ IndexCorrect cfgMoversDup := by
  intro h
  have := (h [bothCross] dec5 [.date (d 2026 12 6)] (by decide)).1
  revert this
  decide +kernel

theorem wrong_revert_keep_fails_index_correct : ¬ IndexCorrect cfgRevertKeep := by
  intro h
  have := (h [schedToday] dec5 [.act schedToday.loc .done, .resolve 0 .fail] (by decide)).1
  revert this
  decide +kernel

theorem wrong_revert_store_only_fails_index_correct : ¬ IndexCorrect cfgRevertStoreOnly := by
  intro h
  have := (h [schedToday] dec5 [.act schedToday.loc .done, .resolve 0 .fail] (by decide)).1
  revert this
  decide +kernel

theorem wrong_external_keeps_fails_index_correct : ¬ IndexCorrect cfgExternalKeeps := by
  intro h
  have := (h small dec5 [.act schedToday.loc .done, .file 1 smallEdited] (by decide +kernel)).2.1
  revert this
  decide +kernel

theorem wrong_external_keeps_matches_without_interleaving :
    (run cfgExternalKeeps small dec5 [.act schedToday.loc .done, .resolve 0 .fail]).store =
      (run {} small dec5 [.act schedToday.loc .done, .resolve 0 .fail]).store := by
  decide +kernel

theorem wrong_external_keeps_fails_fail_revert_exact : ¬ FailRevertExact cfgExternalKeeps := by
  intro h
  have := (h small dec5 [] [.file 1 smallEdited] [] schedToday.loc .done
    { schedToday with status := .done } (by decide +kernel) (by decide) (by decide +kernel)).2
  revert this
  decide +kernel

theorem wrong_external_keeps_shows_prior_row :
    (run cfgExternalKeeps small dec5
        [.act schedToday.loc .done, .file 1 smallEdited, .resolve 0 .fail]).store = small := by
  decide +kernel

theorem wrong_fail_later_overlay_fails_index_correct : ¬ IndexCorrect cfgFailLaterOverlay := by
  intro h
  have := (h small dec5
    [.act schedToday.loc .deferDay, .act schedToday.loc .deferDay, .resolve 0 .fail]
    (by decide +kernel)).2.1
  revert this
  decide +kernel

theorem wrong_fail_later_overlay_fails_fail_revert_exact : ¬ FailRevertExact cfgFailLaterOverlay := by
  intro h
  have := (h small dec5 [] [] [.deferDay] schedToday.loc .deferDay
    { schedToday with sched := some (d 2026 12 6) } (by decide +kernel) (by decide)
    (by decide +kernel)).2
  revert this
  decide +kernel

theorem wrong_fail_drop_only_fails_index_correct : ¬ IndexCorrect cfgFailDropOnly := by
  intro h
  have := (h small dec5
    [.act schedToday.loc .deferDay, .act schedToday.loc .deferDay, .resolve 0 .fail]
    (by decide +kernel)).2.1
  revert this
  decide +kernel

theorem wrong_fail_drop_only_fails_fail_revert_exact : ¬ FailRevertExact cfgFailDropOnly := by
  intro h
  have := (h small dec5 [] [] [.deferDay] schedToday.loc .deferDay
    { schedToday with sched := some (d 2026 12 6) } (by decide +kernel) (by decide)
    (by decide +kernel)).2
  revert this
  decide +kernel

theorem wrong_fail_drop_only_shows_next_day :
    (run cfgFailDropOnly small dec5
        [.act schedToday.loc .deferDay, .act schedToday.loc .deferDay, .resolve 0 .fail]).store =
      replaceLoc small { schedToday with sched := some (d 2026 12 6) } := by
  decide +kernel

theorem wrong_success_drops_all_fails_index_correct : ¬ IndexCorrect cfgSuccessDropsAll := by
  intro h
  have := (h [rowA, rowB] dec5
    [.act rowA.loc .done, .act rowB.loc .done, .resolve 0 (.ok 3 [rowADone, rowB] (sameSize 0))]
    (by decide +kernel)).2.1
  revert this
  decide +kernel

theorem wrong_success_drops_all_fails_success_reparse : ¬ SuccessReparse cfgSuccessDropsAll := by
  intro h
  have := (h [rowA, rowB] dec5 [.act rowB.loc .done] [] rowA.loc .done rowADone 3
    [rowADone, rowB] (sameSize 0) (by decide +kernel) (by decide) (by decide +kernel) rfl).2
  revert this
  decide +kernel

theorem wrong_success_stale_fails_index_correct : ¬ IndexCorrect cfgSuccessStale := by
  intro h
  have := (h [inboxA, rowB] dec5
    [.act inboxA.loc (.defer (d 2026 12 8)), .act rowB.loc .done,
     .resolve 0 (.ok 3 [inboxADeferred, rowBShifted] insertSched)] (by decide +kernel)).2.1
  revert this
  decide +kernel

theorem wrong_success_stale_fails_success_reparse : ¬ SuccessReparse cfgSuccessStale := by
  intro h
  have := (h [inboxA, rowB] dec5 [.act rowB.loc .done] [] inboxA.loc (.defer (d 2026 12 8))
    inboxADeferred 3 [inboxADeferred, rowBShifted] insertSched (by decide +kernel) (by decide)
    (by decide +kernel) rfl).2
  revert this
  decide +kernel

theorem wrong_success_stale_lands_on_wrong_row :
    (run cfgSuccessStale [inboxA, rowB] dec5
        [.act rowB.loc .done,
         .resolve 7 (.ok 3 [{ inboxA with loc := ⟨3, 20⟩ }, rowBShifted] insertSched)]).store =
      [{ inboxA with loc := ⟨3, 20⟩, status := .done }, rowBShifted] ∧
    (run {} [inboxA, rowB] dec5
        [.act rowB.loc .done,
         .resolve 7 (.ok 3 [{ inboxA with loc := ⟨3, 20⟩ }, rowBShifted] insertSched)]).store =
      [{ inboxA with loc := ⟨3, 20⟩ }, { rowBShifted with status := .done }] := by
  decide +kernel

theorem wrong_row_keeps_old_fails_index_correct : ¬ IndexCorrect cfgRowKeepsOld := by
  intro h
  have := (h [schedToday] dec5 [.act schedToday.loc (.defer (d 2026 12 8))] (by decide)).1
  revert this
  decide +kernel

theorem wrong_row_keeps_old_fails_success_view : ¬ SuccessView cfgRowKeepsOld := by
  intro h
  have := (h [schedToday] dec5 [] schedToday.loc (.defer (d 2026 12 8))
    { schedToday with sched := some (d 2026 12 8) } (by decide) (by decide +kernel)).2.2
  revert this
  decide +kernel

theorem wrong_patch_only_fails_index_correct : ¬ IndexCorrect cfgPatchOnly := by
  intro h
  have := (h small dec5
    [.act schedToday.loc .done,
     .resolve 0 (.ok 1 [{ schedToday with status := .done }, weekly, overMed, inboxFlagged,
       dueTodayShifted] ⟨20, 5, 6⟩)] (by decide +kernel)).2.1
  revert this
  decide +kernel

theorem wrong_patch_only_fails_success_reparse : ¬ SuccessReparse cfgPatchOnly := by
  intro h
  have := (h small dec5 [] [] schedToday.loc .done { schedToday with status := .done } 1
    [{ schedToday with status := .done }, weekly, overMed, inboxFlagged, dueTodayShifted] ⟨20, 5, 6⟩
    (by decide +kernel) (by decide) (by decide +kernel) rfl).2
  revert this
  decide +kernel

theorem wrong_no_due_check_fails_refusal_exact : ¬ RefusalExact cfgNoDueCheck := by
  intro h
  have := ((h [nearMax] dec5 [] nearMax.loc .done (by decide)).1).2
    ⟨nearMax, by decide, rfl, rfl, rfl, _, rfl, Or.inr (by decide +kernel)⟩
  revert this
  decide +kernel

theorem wrong_no_defer_check_fails_refusal_exact : ¬ RefusalExact cfgNoDeferCheck := by
  intro h
  have := ((h [maxSched] dec5 [] maxSched.loc .deferDay (by decide)).2).2
    ⟨maxSched, by decide, rfl, rfl, rfl, by decide +kernel⟩
  revert this
  decide +kernel

theorem wrong_defer_from_sched_fails_defer_one_day : ¬ DeferOneDay deferFromSched := by
  intro h
  have := (h dec5 rolled).2 (by decide)
  revert this
  decide +kernel

theorem wrong_remove_all_fails_token_removal : ¬ TokenRemoval removeAllInvalid := by
  intro h
  have := (h dec5 twoInvalid).2.1 (by decide)
  revert this
  decide +kernel

theorem wrong_remap_no_text_fails_text_guard :
    ¬ RemapTextGuard (remapPendingWith Edit.remap false) := by
  intro h
  have := h 3 insertSched [inboxATextDeferred, otherTextAt37]
    ⟨1, rowBText.loc, .done, dec5, rowBText.text⟩ 37 otherTextAt37
    (by decide +kernel) rfl (by decide) (by decide) rfl (by decide)
  revert this
  decide +kernel

theorem wrong_success_no_text_fails_index_correct : ¬ IndexCorrect cfgSuccessNoTextCheck := by
  intro h
  have := (h [inboxAText, rowBText] dec5
    [.act inboxAText.loc (.defer (d 2026 12 8)), .act rowBText.loc .done,
     .resolve 0 (.ok 3 [inboxATextDeferred, otherTextAt37] insertSched)]
    (by decide +kernel)).2.1
  revert this
  decide +kernel

theorem wrong_success_no_text_fails_success_reparse : ¬ SuccessReparse cfgSuccessNoTextCheck := by
  intro h
  have := (h [inboxAText, rowBText] dec5 [.act rowBText.loc .done] [] inboxAText.loc
    (.defer (d 2026 12 8)) inboxATextDeferred 3 [inboxATextDeferred, otherTextAt37] insertSched
    (by decide +kernel) (by decide) (by decide +kernel) rfl).2
  revert this
  decide +kernel

theorem wrong_success_no_text_fails_drops_text_mismatch :
    ¬ SuccessDropsTextMismatch cfgSuccessNoTextCheck := by
  intro h
  have := h [inboxAText, rowBText] dec5 inboxAText.loc rowBText.loc (.defer (d 2026 12 8)) .done
    inboxATextDeferred { rowBText with status := .done } otherTextAt37
    [inboxATextDeferred, otherTextAt37] insertSched 37
    (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) rfl (by decide)
  revert this
  decide +kernel

theorem wrong_no_succeed_path_check_fails_index_correct : ¬ IndexCorrect cfgNoSucceedPathCheck := by
  intro h
  have := (h [rowA, overMed] dec5
    [.act rowA.loc .done, .resolve 0 (.ok 1 [] (sameSize 0))] (by decide +kernel)).2.1
  revert this
  decide +kernel

theorem wrong_no_succeed_path_check_fails_wrong_path_no_op :
    ¬ SucceedWrongPathNoOp cfgNoSucceedPathCheck := by
  intro h
  have := (h [rowA, overMed] dec5 [] [] rowA.loc .done rowADone 1 [] (sameSize 0)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide)).2.1
  revert this
  decide +kernel

theorem wrong_remap_alias_zero_fails_injective : ¬ RemapInjective Edit.remapLegacy := by
  intro h
  have := h ⟨10, 20, 0⟩ 10 30 10 (by decide) (by decide)
  revert this
  decide

theorem wrong_remap_alias_zero_fails_strict_mono : ¬ RemapStrictMono Edit.remapLegacy := by
  intro h
  have := h ⟨10, 20, 0⟩ 10 30 10 10 (by decide) (by decide) (by decide)
  revert this
  decide

theorem wrong_remap_alias_zero_fails_deleted_span : ¬ RemapDeletedSpan Edit.remapLegacy := by
  intro h
  have := h ⟨10, 20, 0⟩ 10 rfl (by decide) (by decide)
  revert this
  decide

theorem wrong_remap_alias_zero_fails_index_correct : ¬ IndexCorrect cfgRemapAliasZero := by
  intro h
  have := (h [rowA, rowB] dec5
    [.act rowA.loc .done, .act rowB.loc .cancel, .resolve 1 (.ok 3 [rowBAt0] deleteRowA)]
    (by decide +kernel)).2.1
  revert this
  decide +kernel

theorem wrong_remap_alias_zero_fails_success_reparse : ¬ SuccessReparse cfgRemapAliasZero := by
  intro h
  have := (h [rowA, rowB] dec5 [.act rowA.loc .done] [] rowB.loc .cancel
    { rowB with status := .cancelled } 3 [rowBAt0] deleteRowA
    (by decide +kernel) (by decide) (by decide +kernel) rfl).2
  revert this
  decide +kernel

end AnthologyAgenda.Examples
