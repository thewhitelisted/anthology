import StrataAgenda.Witnesses

namespace StrataAgenda.Examples

open Strata StrataAgenda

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

def agendaDueTodayOverdue (tasks : List Task) (today : Date) : Agenda :=
  let pick (s : Section) := tasks.filter (fun t => classifyDueTodayOverdue today t == some s)
  { overdue := sortBy overdueKey (pick .overdue)
    today := sortBy todayFullKey (pick .today)
    upcoming := sortBy upcomingKey (pick .upcoming)
    inbox := sortBy inboxKey (pick .inbox)
    inboxFlagged := ((pick .inbox).filter (·.flagged)).length }

def agendaTodayDateFirst (tasks : List Task) (today : Date) : Agenda :=
  { agenda tasks today with
    today := sortBy upcomingKey (tasks.filter (inSection today .today)) }

def agendaInboxDiscovery (tasks : List Task) (today : Date) : Agenda :=
  { agenda tasks today with
    inbox := rankOrder.flatMap (fun p =>
      (tasks.filter (inSection today .inbox)).filter (fun t => t.prio == p)) }

def classifyDropsMissed (today : Date) (t : Task) : Option Section :=
  match classify today t, t.placement with
  | some .today, some p => if p == today then some .today else none
  | s, _ => s

def agendaDropsMissed (tasks : List Task) (today : Date) : Agenda :=
  { agenda tasks today with
    today := sortBy todayFullKey (tasks.filter (fun t => classifyDropsMissed today t == some .today)) }

def agendaFlagsAll (tasks : List Task) (today : Date) : Agenda :=
  { agenda tasks today with
    inboxFlagged := (tasks.filter (fun t => t.status == .open_ && t.flagged)).length }

def cfgForwardOnly : Config := { backward := false }
def cfgKeepRemoved : Config := { eraseRemoved := false }
def cfgUpcomingRankFirst : Config := { upcomingOrder := .rankFirst }
def cfgDueOpenClosed : Config := { dueRange := .openClosed }
def cfgRevertKeep : Config := { revert := .keep }
def cfgRevertStoreOnly : Config := { revert := .storeOnly }
def cfgNoDueCheck : Config := { checkDue := false }
def cfgRowKeepsOld : Config := { rowErasesOld := false }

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

theorem wrong_flags_all_fails_section_rules : ¬ SectionRules agendaFlagsAll := by
  intro h
  have := (h [flaggedUp] dec5 flaggedUp (by decide)).2.2.2.2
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

theorem wrong_due_today_overdue_fails_moves_only_across_boundary :
    ¬ MovesOnlyAcrossBoundary agendaDueTodayOverdue := by
  intro h
  have := h [schedEarlyDueLater] (d 2026 12 4) dec5 schedEarlyDueLater (by decide) (by decide)
    (by decide +kernel)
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
  have := (h [upHigh, upDeferredPastDue] dec5 [] (by decide)).1
  revert this
  decide +kernel

theorem wrong_due_open_closed_fails_index_correct : ¬ IndexCorrect cfgDueOpenClosed := by
  intro h
  have := (h [dueToday] dec5 [.date (d 2026 12 6)] (by decide)).1
  revert this
  decide +kernel

theorem wrong_revert_keep_fails_index_correct : ¬ IndexCorrect cfgRevertKeep := by
  intro h
  have := (h [schedToday] dec5 [.act schedToday.loc .done false] (by decide)).1
  revert this
  decide +kernel

theorem wrong_revert_store_only_fails_index_correct : ¬ IndexCorrect cfgRevertStoreOnly := by
  intro h
  have := (h [schedToday] dec5 [.act schedToday.loc .done false] (by decide)).1
  revert this
  decide +kernel

theorem wrong_row_keeps_old_fails_index_correct : ¬ IndexCorrect cfgRowKeepsOld := by
  intro h
  have := (h [schedToday] dec5 [.act schedToday.loc (.defer (d 2026 12 8)) true] (by decide)).1
  revert this
  decide +kernel

theorem wrong_no_due_check_fails_refusal_exact : ¬ RefusalExact cfgNoDueCheck := by
  intro h
  have := (h [nearMax] dec5 [] nearMax.loc .done (by decide)).2
    ⟨nearMax, by decide, rfl, rfl, rfl, _, rfl, Or.inr (by decide +kernel)⟩
  revert this
  decide +kernel

theorem wrong_row_keeps_old_fails_success_view : ¬ SuccessView cfgRowKeepsOld := by
  intro h
  have := (h [schedToday] dec5 [] schedToday.loc (.defer (d 2026 12 8)) _ _ (by decide) rfl).2.2.2
  revert this
  decide +kernel

theorem wrong_revert_keep_fails_fail_revert_exact : ¬ FailRevertExact cfgRevertKeep := by
  intro h
  have := (h [schedToday] dec5 [] schedToday.loc .done _ _ (by decide) rfl).1
  revert this
  decide +kernel

theorem wrong_revert_store_only_fails_fail_revert_exact : ¬ FailRevertExact cfgRevertStoreOnly := by
  intro h
  have := (h [schedToday] dec5 [] schedToday.loc .done _ _ (by decide) rfl).2
  revert this
  decide +kernel

theorem wrong_revert_keep_fails_fail_revert_after_date : ¬ FailRevertAfterDate cfgRevertKeep := by
  intro h
  have := (h [schedToday] dec5 [] schedToday.loc .done _ _ (d 2026 12 1) (by decide) rfl).2
  revert this
  decide +kernel

end StrataAgenda.Examples
