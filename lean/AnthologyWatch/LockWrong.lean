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
def keepsDuplicates : Locking := { dedups := false }
def recheckHeadOnly : Locking := { rechecksAll := false }
def findsFromRawBatch : Locking := { learnsWidened := false }
def forgetsLocked : Locking := { freezesLocked := false }
def keepsGoneNotes : Locking := { touchesGone := false }
def settlesRawDisk : Locking := { settlesSeen := false }
def batchesNeverProbe : Locking := { batchesProbe := false }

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

theorem wrong_keeping_duplicates_breaks_recheck_frees : ¬ RecheckFrees keepsDuplicates := by
  intro h
  obtain ⟨hw, hv, ha, ho⟩ := sat_recheck_frees_a_nested_set
  have := (h nested mixedVault hw hv ha ho).1
  revert this
  decide

theorem wrong_rechecking_only_the_head_breaks_recheck_frees : ¬ RecheckFrees recheckHeadOnly := by
  intro h
  obtain ⟨hw, hv, ha, ho⟩ := sat_recheck_frees
  have := ((h mixed mixedVault hw hv ha ho).2.1 [d]).1
  revert this
  decide

theorem wrong_finding_from_the_raw_batch_breaks_recheck_frees : ¬ RecheckFrees findsFromRawBatch := by
  intro h
  obtain ⟨hw, hv, ha, ho⟩ := sat_recheck_frees
  have := ((h mixed mixedVault hw hv ha ho).2.1 [d, e]).2 (Or.inr ⟨by decide, [d], by decide, by decide⟩)
  revert this
  decide

theorem wrong_refreshing_on_delete_breaks_recheck_frees : ¬ RecheckFrees refreshesOnDelete := by
  intro h
  obtain ⟨hw, hv, ha, ho⟩ := sat_recheck_frees
  have := (h mixed mixedVault hw hv ha ho).2.2.1
  revert this
  decide

theorem wrong_settling_the_raw_disk_breaks_recheck_frees : ¬ RecheckFrees settlesRawDisk := by
  intro h
  obtain ⟨hw, hv, ha, ho⟩ := sat_recheck_frees
  have := (h mixed mixedVault hw hv ha ho).2.2.2.1 [d, e, x]
  revert this
  decide

theorem wrong_deleting_on_unlock_breaks_recheck_frees : ¬ RecheckFrees deletesOnUnlock := by
  intro h
  obtain ⟨hw, hv, ha, ho⟩ := sat_recheck_frees
  have := ((h mixed mixedVault hw hv ha ho).2.2.2.2 [d, a]).2 (by decide)
  revert this
  decide

theorem wrong_forgetting_locked_paths_breaks_recheck_events : ¬ RecheckEvents forgetsLocked := by
  intro h
  obtain ⟨hw, hv, ha, ho, hi⟩ := sat_recheck_events
  have := (h mixed mixedVault hw hv ha ho hi).1 (.removed [d, e, c] .file) (by decide) [d, e, c] (by decide)
  revert this
  decide

theorem wrong_settling_the_raw_disk_breaks_recheck_events : ¬ RecheckEvents settlesRawDisk := by
  intro h
  obtain ⟨hw, hv, ha, ho, hi⟩ := sat_recheck_events
  obtain ⟨t, ht, hk⟩ := (h mixed mixedVault hw hv ha ho hi).2.1
  have hr : (replay (kinds mixed.state.table) (recheckWith settlesRawDisk mixed mixedVault).2.events).map
      (findK · [d, e, x]) = some none := by
    decide
  rw [ht, Option.map_some, Option.some.injEq, hk] at hr
  revert hr
  decide

theorem wrong_keeping_gone_notes_breaks_recheck_events : ¬ RecheckEvents keepsGoneNotes := by
  intro h
  obtain ⟨hw, hv, ha, ho, hi⟩ := sat_recheck_events
  have := ((h mixed mixedVault hw hv ha ho hi).2.2 (.removed [b] .file)).2 ⟨[b], file 11 1, rfl, by decide, rfl⟩
  revert this
  decide

theorem wrong_batches_never_probing_breaks_batch_frees_like_recheck :
    ¬ BatchFreesLikeRecheck batchesNeverProbe := by
  intro h
  obtain ⟨hw, hv, ha, ho, hr, ht⟩ := sat_batch_frees_like_recheck
  have := (h mixed mixedVault editFreed hw hv ha ho hr ht).1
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
