import AnthologyWatch.LockWitnesses

namespace AnthologyWatch.Examples

def clearsEachPass : Locking := { keepsSet := false }
def neverLearns : Locking := { learns := false }
def sendsTheDelta : Locking := { reportsWhole := false }
def deletesOnUnlock : Locking := { revives := false }
def refreshesOnDelete : Locking := { dropsGone := false }
def stickyTimer : Locking := { disarms := false }
def ticksWhenIdle : Locking := { idleTicksQuiet := false }
def armedTickIgnored : Locking := { ticksRecheck := false }
def recordsOwnLate : Locking := { recordsOwn := false }

theorem wrong_clearing_each_pass_breaks_set_survives : ¬ SetSurvivesUnrelatedBatches clearsEachPass := by
  intro h
  obtain ⟨hw, hv, hu, hl⟩ := sat_set_survives_unrelated_batches
  have := (h holding [(lockedEdited, editB)] hw hv hu hl).1
  revert this
  decide

theorem wrong_never_learning_breaks_set_learns : ¬ SetLearnsReached neverLearns := by
  intro h
  obtain ⟨hw, hv, hu⟩ := sat_set_learns_reached
  have := ((h idle lockedVault editInside hw hv hu).2.1 [d]).2 (Or.inr ⟨by decide, by decide⟩)
  revert this
  decide

theorem wrong_sending_the_delta_breaks_every_batch_sends_the_set : ¬ EveryBatchSendsTheSet sendsTheDelta := by
  intro h
  have := (h holding lockedEdited editB).1
  revert this
  decide

theorem wrong_deleting_on_unlock_breaks_recheck_revives : ¬ RecheckRevives deletesOnUnlock := by
  intro h
  obtain ⟨hw, hv, hu, hn, hp, hr, hl, ha⟩ := sat_recheck_revives
  have := (h holding unlockedVault [d] [] hw hv hu hn hp hr hl ha).2.1
  revert this
  decide

theorem wrong_refreshing_on_delete_breaks_recheck_drops_gone : ¬ RecheckDropsGone refreshesOnDelete := by
  intro h
  obtain ⟨hw, hv, hu, hg, hr, hl, ha⟩ := sat_recheck_drops_gone
  have := (h holding goneVault [d] [] hw hv hu hg hr hl ha).2.1
  revert this
  decide

theorem wrong_sticky_timer_breaks_timer_follows_set : ¬ TimerFollowsSet stickyTimer := by
  intro h
  have := h holding unlockedVault .tick sat_timer_follows_set.1
  revert this
  decide

theorem wrong_ticking_when_idle_breaks_idle_tick_is_silent : ¬ IdleTickIsSilent ticksWhenIdle := by
  intro h
  have := congrArg (fun r => r.2.2.isNone) (h idle openVault sat_idle_tick_is_silent)
  revert this
  decide

theorem wrong_ignoring_an_armed_tick_breaks_armed_tick_rechecks : ¬ ArmedTickRechecks armedTickIgnored := by
  intro h
  have := congrArg (fun r => r.2.2.isSome) (h holding unlockedVault sat_armed_tick_rechecks)
  revert this
  decide

theorem wrong_recording_own_writes_late_breaks_own_then_recheck : ¬ OwnThenRecheck recordsOwnLate := by
  intro h
  obtain ⟨hw, hv, hd, ha, hf, hs, ho, ht⟩ := sat_own_then_recheck
  have := ((h holding lockedVault overwriteB overwriteStamp overwritten hw hv hd ha hf hs ho ht).2.2.2.2.2
    (.changed [b] .file)).1
  revert this
  decide

end AnthologyWatch.Examples
