import StrataAgenda.Examples

namespace StrataAgenda.Examples

open Strata StrataAgenda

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
      sectionOf (agenda vault (d 2026 12 6)) upDeferredPastDue = some .overdue := by
  decide +kernel

theorem sat_backward_moves :
    before (d 2026 12 3) dec5 = true ∧
      sectionOf (agenda vault dec5) overMed = some .overdue ∧
      sectionOf (agenda vault (d 2026 12 3)) overMed = some .today ∧
      sectionOf (agenda vault (d 2026 12 2)) overMed = some .upcoming ∧
      sectionOf (agenda vault dec5) schedToday = some .today ∧
      sectionOf (agenda vault (d 2026 12 4)) schedToday = some .upcoming := by
  decide +kernel

theorem sat_scenario_wf : wf vault scenario = true := by decide +kernel

theorem sat_scenario_has_backward_date_change :
    before (d 2026 12 3) dec5 = true ∧ before (d 2026 11 30) (d 2026 12 20) = true := by
  decide

def weeklyMoved : Task := { weekly with sched := some (d 2026 12 12) }

theorem sat_repeat_crosses_date_boundary :
    sectionOf (run {} vault dec5 []).view weekly = some .today ∧
      sectionOf (run {} vault dec5 [.act weekly.loc .done true]).view weeklyMoved =
        some .upcoming ∧
      sectionOf (run {} vault dec5 [.act weekly.loc .done true, .date (d 2026 12 12)]).view
        weeklyMoved = some .today ∧
      sectionOf (run {} vault dec5 [.act weekly.loc .done true, .date (d 2026 12 11)]).view
        weeklyMoved = some .upcoming := by
  decide +kernel

theorem sat_refusal_both_sides :
    ((run {} vault dec5 []).optimistic {} nearMax.loc .done).refusal = some .repeatPastMax ∧
      ((run {} vault dec5 []).optimistic {} weekly.loc .done).refusal = none ∧
      overflows (advance ⟨nearMax.sched, nearMax.due⟩ (.every ⟨1, .day⟩) dec5).sched = false ∧
      overflows (advance ⟨nearMax.sched, nearMax.due⟩ (.every ⟨1, .day⟩) dec5).due = true := by
  decide +kernel

def small : List Task := [schedToday, weekly, overMed, inboxFlagged]

theorem sat_small_wf : wf small [.date (d 2026 12 3)] = true := by decide +kernel

theorem sat_applied :
    ∃ i' prior, (run {} small dec5 [.date (d 2026 12 3)]).optimistic {} weekly.loc .done =
      .applied i' prior :=
  ⟨_, _, rfl⟩

theorem sat_applied_defer :
    ∃ i' prior, (run {} small dec5 []).optimistic {} schedToday.loc (.defer (d 2026 12 8)) =
      .applied i' prior :=
  ⟨_, _, rfl⟩

end StrataAgenda.Examples
