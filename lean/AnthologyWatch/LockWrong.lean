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
def silentWhenNothingFreed : Locking := { plainWhenNothingFreed := false }
def reportsRawDisk : Locking := { eventsSeen := false }
def dropsRereadChanges : Locking := { reportsReread := false }
def flagsUnchanged : Locking := { quietUnchanged := false }
def splitsIdentity : Locking := { keepsIdentity := false }
def dropsOutsideEdits : Locking := { keepsOutsideEdits := false }
def removesOnRename : Locking := { movesLocked := false }
def keepsMovedSource : Locking := { dropsMovedSource := false }
def recreatesOnUnlock : Locking := { keepsRevivedShadow := false }
def movesOnlyTheSet : Locking := { movesReadable := false }
def movesOnlyQuietBatches : Locking := { movesInBusyBatches := false }
def showsUnreachedMoves : Locking := { hidesUnreached := false }
def removesAtFirstRecheck : Locking := { defersGone := false }
def neverRemovesGone : Locking := { removesPending := false }
def removesDespiteAMove : Locking := { movesPending := false }
def dropsPendingFromTheSet : Locking := { holdsInSet := false }
def holdsEachNestedPath : Locking := { holdsTopmost := false }
def leavesNestedPathsBehind : Locking := { dropsNestedMoved := false }
def batchRemovesAtOnce : Locking := { defersGoneInBatches := false }
def movesPendingOnlyInQuietBatches : Locking := { movesPendingInBusyBatches := false }
def waitsForUnseenMoves : Locking := { removesUnseenMatch := false }

theorem wrong_clearing_each_pass_breaks_set_survives : ¬ SetSurvivesUnrelatedBatches clearsEachPass := by
  intro h
  obtain ⟨hw, hv, hu, hl⟩ := sat_set_survives_unrelated_batches
  have := (h holding [(lockedEdited, editB)] hw hv hu hl).1
  revert this
  decide

theorem wrong_never_learning_breaks_set_learns : ¬ SetLearnsReached neverLearns := by
  intro h
  obtain ⟨hw, hv, hn, hu⟩ := sat_set_learns_reached
  have := ((h idle lockedVault editInside hw hv hn hu).2.1 [d]).2 (Or.inr ⟨by decide, by decide⟩)
  revert this
  decide

theorem wrong_sending_the_delta_breaks_every_batch_sends_the_set : ¬ EveryBatchSendsTheSet sendsTheDelta := by
  intro h
  have := (h holding lockedEdited editB).1
  revert this
  decide

theorem wrong_keeping_duplicates_breaks_recheck_frees : ¬ RecheckFrees keepsDuplicates := by
  intro h
  obtain ⟨hw, hv, ha, hn, ho⟩ := sat_recheck_frees_a_nested_set
  have := (h nested mixedVault hw hv ha hn ho).1
  revert this
  decide

theorem wrong_rechecking_only_the_head_breaks_recheck_frees : ¬ RecheckFrees recheckHeadOnly := by
  intro h
  obtain ⟨hw, hv, ha, hn, ho⟩ := sat_recheck_frees
  have := ((h mixed mixedVault hw hv ha hn ho).2.1 [d]).1
  revert this
  decide

theorem wrong_finding_from_the_raw_batch_breaks_recheck_frees : ¬ RecheckFrees findsFromRawBatch := by
  intro h
  obtain ⟨hw, hv, ha, hn, ho⟩ := sat_recheck_frees
  have := ((h mixed mixedVault hw hv ha hn ho).2.1 [d, e]).2
    (Or.inr ⟨by decide, [d], by decide, by decide⟩)
  revert this
  decide

theorem wrong_refreshing_on_delete_breaks_recheck_frees : ¬ RecheckFrees refreshesOnDelete := by
  intro h
  obtain ⟨hw, hv, ha, hn, ho⟩ := sat_recheck_frees_a_seen_gone_path
  have := (h mixedSeen mixedVault hw hv ha hn ho).2.2.2.1
  revert this
  decide

theorem wrong_settling_the_raw_disk_breaks_recheck_frees : ¬ RecheckFrees settlesRawDisk := by
  intro h
  obtain ⟨hw, hv, ha, hn, ho⟩ := sat_recheck_frees
  have := (h mixed mixedVault hw hv ha hn ho).2.2.2.2.1 [d, e, x]
  revert this
  decide

theorem wrong_deleting_on_unlock_breaks_recheck_frees : ¬ RecheckFrees deletesOnUnlock := by
  intro h
  obtain ⟨hw, hv, ha, hn, ho⟩ := sat_recheck_frees
  have := ((h mixed mixedVault hw hv ha hn ho).2.2.2.2.2 [d, a]).2 (by decide)
  revert this
  decide

theorem wrong_forgetting_locked_paths_breaks_recheck_events : ¬ RecheckEvents forgetsLocked := by
  intro h
  obtain ⟨hw, hv, ha, hn, ho⟩ := sat_recheck_events
  have := (h mixed mixedVault hw hv ha hn ho).2 (.removed [d, e, c] .file) (by decide) [d, e, c] (by decide)
  revert this
  decide

theorem wrong_keeping_gone_notes_breaks_recheck_events : ¬ RecheckEvents keepsGoneNotes := by
  intro h
  obtain ⟨hw, hv, ha, hn, ho⟩ := sat_recheck_frees_a_seen_gone_path
  have := (h mixedSeen mixedVault hw hv ha hn ho).1
  revert this
  decide

theorem wrong_dropping_reread_changes_breaks_recheck_events : ¬ RecheckEvents dropsRereadChanges := by
  intro h
  obtain ⟨hw, hv, ha, hn, ho⟩ := sat_recheck_events
  have := (h mixed mixedVault hw hv ha hn ho).1
  revert this
  decide

theorem wrong_flagging_unchanged_files_breaks_recheck_events : ¬ RecheckEvents flagsUnchanged := by
  intro h
  obtain ⟨hw, hv, ha, hn, ho⟩ := sat_recheck_events
  have := (h mixed mixedVault hw hv ha hn ho).1
  revert this
  decide

theorem wrong_splitting_identity_breaks_recheck_events : ¬ RecheckEvents splitsIdentity := by
  intro h
  obtain ⟨hw, hv, ha, hn, ho⟩ := sat_recheck_events
  have := (h mixed mixedVault hw hv ha hn ho).1
  revert this
  decide

theorem wrong_silence_when_nothing_is_freed_breaks_plain_when_nothing_locked :
    ¬ PlainWhenNothingLocked silentWhenNothingFreed := by
  intro h
  have := congrArg (·.events) (h idle openEdited editB rfl rfl).2.2.2.2
  revert this
  decide

theorem wrong_reporting_the_raw_disk_breaks_batch_hides_the_set : ¬ BatchHidesTheSet reportsRawDisk := by
  intro h
  obtain ⟨hw, hv⟩ := sat_batch_hides_the_set
  have := h holding insideEdited editInside hw hv (.changed [d, a] .file) (by decide) [d, a] (by decide) (by decide)
  revert this
  decide

theorem wrong_dropping_outside_edits_breaks_mixed_batch_composes : ¬ MixedBatchComposes dropsOutsideEdits := by
  intro h
  obtain ⟨hw, hv, ha, hn, hr, hu, ho, hi⟩ := sat_mixed_batch_composes
  have := (h mixed mixedOutside editBoth hw hv ha hn hr hu ho hi).2.2.2.2.1
  revert this
  decide

theorem wrong_removing_on_rename_breaks_locked_rename_moves : ¬ LockedRenameMoves removesOnRename := by
  intro h
  have := (h heldBeforeMove movedVault moveReport [d] [z] sat_locked_rename).2.2.2.2
  revert this
  decide

theorem wrong_keeping_the_moved_source_breaks_locked_rename_moves : ¬ LockedRenameMoves keepsMovedSource := by
  intro h
  have := ((h heldBeforeMove movedVault moveReport [d] [z] sat_locked_rename).2.1 [d]).1 (by decide)
  revert this
  decide

theorem wrong_moving_only_the_set_breaks_locked_rename_moves : ¬ LockedRenameMoves movesOnlyTheSet := by
  intro h
  have := (h readBeforeMove movedVault moveReport [d] [z] sat_lock_then_rename).2.2.2.2
  revert this
  decide

theorem wrong_moving_only_the_set_breaks_locked_file_rename : ¬ LockedRenameMoves movesOnlyTheSet := by
  intro h
  have := (h readFileBeforeMove fileMovedVault fileMoveReport [b] [c] sat_lock_then_rename_a_file).2.2.2.2
  revert this
  decide

theorem wrong_moving_only_the_set_breaks_moved_refreshes_on_unlock :
    ¬ MovedRefreshesOnUnlock movesOnlyTheSet := by
  intro h
  obtain ⟨hs, ho, hw, hl, hk⟩ := sat_lock_then_rename_refreshes_on_unlock
  have := ((h readBeforeMove movedVault movedUnlocked moveReport [d] [z] hs ho hw hl hk).2.2.2
    (.changed [z, a] .file)).2 ⟨[z, a], file 10 2, file 10 1, by decide, by decide, by decide, by decide,
      by decide, rfl⟩
  revert this
  decide

theorem wrong_recreating_on_unlock_breaks_moved_refreshes_on_unlock :
    ¬ MovedRefreshesOnUnlock recreatesOnUnlock := by
  intro h
  obtain ⟨hs, ho, hw, hl, hk⟩ := sat_moved_refreshes_on_unlock
  obtain ⟨p, n, o, -, -, -, -, -, heq⟩ :=
    ((h heldBeforeMove movedVault movedUnlocked moveReport [d] [z] hs ho hw hl hk).2.2.2 (.created [z] .dir)).1
      (by decide)
  cases heq

theorem wrong_batches_never_probing_breaks_batch_frees_like_recheck :
    ¬ BatchFreesLikeRecheck batchesNeverProbe := by
  intro h
  obtain ⟨hw, hv, ha, ho, hr, ht⟩ := sat_batch_frees_like_recheck
  have := (h mixed mixedVault editFreed hw hv ha ho hr ht).1
  revert this
  decide

theorem wrong_sticky_timer_breaks_timer_follows_set : ¬ TimerFollowsSet stickyTimer := by
  intro h
  have := (h holding unlockedVault .tick sat_timer_follows_set.1 sat_timer_follows_set.2.1).1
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
  have := (h holding lockedVault overwriteB overwriteStamp overwritten hw hv hd ha hf hs ho ht).2.2.2.2.2.2.2
  revert this
  decide

theorem wrong_keeping_the_moved_source_breaks_old_path_is_free : ¬ OldPathIsFree keepsMovedSource := by
  intro h
  obtain ⟨hs, hv, hl, ha, hi⟩ := sat_old_path_is_free
  have := (h heldBeforeMove movedVault reusedVault moveReport [d] [z] hs hv hl ha hi).1
  revert this
  decide

theorem wrong_moving_only_in_quiet_batches_breaks_locked_rename_composes :
    ¬ LockedRenameComposes movesOnlyQuietBatches := by
  intro h
  have := (h heldBeforeMove busyVault moveReport editOutsideB [d] [z] sat_locked_rename_beside_an_edit
    sat_locked_rename_composes.1).2.2.2.2.1
  revert this
  decide

theorem wrong_moving_only_in_quiet_batches_breaks_lock_then_rename_composes :
    ¬ LockedRenameComposes movesOnlyQuietBatches := by
  intro h
  have := (h readBeforeMove busyVault moveReport editOutsideB [d] [z] sat_lock_then_rename_beside_an_edit
    sat_locked_rename_composes.2).2.2.2.2.1
  revert this
  decide

theorem wrong_removing_on_rename_breaks_root_rescan_moves : ¬ RootRescanMoves removesOnRename := by
  intro h
  obtain ⟨hc, hs, hl, hx, ha, -, -⟩ := sat_root_rescan_moves
  have := (h heldBeforeMove movedVault [d] [z] hc hs hl hx ha).2.2.2.2.2
  revert this
  decide

theorem wrong_showing_unreached_moves_breaks_batch_hides_the_set : ¬ BatchHidesTheSet showsUnreachedMoves := by
  intro h
  obtain ⟨hw, hv⟩ := sat_batch_hides_an_unreached_move
  have := h readBeforeMove lookedVault oldPathOnly hw hv (.renamed [d] [z] .dir false) (by decide) [z] (by decide)
    (by decide)
  revert this
  decide

theorem wrong_removing_at_the_first_recheck_breaks_recheck_then_rename :
    ¬ RecheckThenRenameMoves removesAtFirstRecheck := by
  intro h
  have := (h heldBeforeMove movedVault moveReport [d] [z] sat_recheck_then_rename.1
    sat_recheck_then_rename.2.1).2.2.2.2.2.2.2.2.2.2
  revert this
  decide

theorem wrong_removing_at_the_first_recheck_breaks_recheck_frees : ¬ RecheckFrees removesAtFirstRecheck := by
  intro h
  obtain ⟨hw, hv, ha, hn, ho⟩ := sat_recheck_frees
  have := (h mixed mixedVault hw hv ha hn ho).2.2.1
  revert this
  decide

theorem wrong_never_removing_breaks_recheck_frees : ¬ RecheckFrees neverRemovesGone := by
  intro h
  obtain ⟨hw, hv, ha, hn, ho⟩ := sat_recheck_frees_a_seen_gone_path
  have := (h mixedSeen mixedVault hw hv ha hn ho).2.2.1
  revert this
  decide

theorem wrong_removing_despite_a_move_breaks_recheck_then_rename :
    ¬ RecheckThenRenameMoves removesDespiteAMove := by
  intro h
  have := (h heldBeforeMove movedVault moveReport [d] [z] sat_recheck_then_rename.1
    sat_recheck_then_rename.2.1).2.2.2.2.2.2.2.2.2.2
  revert this
  decide

theorem wrong_removing_despite_a_move_breaks_recheck_then_rename_by_new_path :
    ¬ RecheckThenRenameMoves removesDespiteAMove := by
  intro h
  have := (h heldBeforeMove movedVault zOnly [d] [z] sat_recheck_then_rename.1
    sat_recheck_then_rename.2.2).2.2.2.2.2.2.2.2.2.2
  revert this
  decide

theorem wrong_dropping_pending_from_the_set_breaks_timer_follows_set :
    ¬ TimerFollowsSet dropsPendingFromTheSet := by
  intro h
  have := (h holdingFile fileGoneVault .tick sat_timer_follows_set.2.2.1 sat_timer_follows_set.2.2.2).2 [b]
  revert this
  decide

theorem wrong_holding_each_nested_path_breaks_recheck_then_rename :
    ¬ RecheckThenRenameMoves holdsEachNestedPath := by
  intro h
  have := (h heldNestedBeforeMove nestedMovedVault zOnly [d] [z] sat_nested_recheck_then_rename.1
    sat_nested_recheck_then_rename.2).2.1
  revert this
  decide

theorem wrong_leaving_nested_paths_behind_breaks_recheck_then_rename :
    ¬ RecheckThenRenameMoves leavesNestedPathsBehind := by
  intro h
  have := (h heldNestedBeforeMove nestedMovedVault zOnly [d] [z] sat_nested_recheck_then_rename.1
    sat_nested_recheck_then_rename.2).2.2.2.2.2.2.2.2.2.2
  revert this
  decide

theorem wrong_leaving_nested_paths_behind_breaks_locked_rename_moves :
    ¬ LockedRenameMoves leavesNestedPathsBehind := by
  intro h
  have := (h heldNestedBeforeMove nestedMovedVault moveReport [d] [z] sat_nested_locked_rename).2.2.2.2
  revert this
  decide

theorem wrong_removing_at_once_in_a_batch_breaks_split_rename_moves : ¬ SplitRenameMoves batchRemovesAtOnce := by
  intro h
  obtain ⟨hh, ho, hr, hn⟩ := sat_split_rename
  have := (h heldBeforeMove movedVault oldPathOnly zOnly [d] [z] hh ho hr hn).2.2.2.2.2.2.2.2.2
  revert this
  decide

theorem wrong_removing_at_once_in_a_batch_breaks_batch_frees_like_recheck :
    ¬ BatchFreesLikeRecheck batchRemovesAtOnce := by
  intro h
  obtain ⟨hw, hv, ha, ho, hr, ht⟩ := sat_batch_frees_like_recheck
  have := (h mixed mixedVault editFreed hw hv ha ho hr ht).1
  revert this
  decide

theorem wrong_moving_pending_only_in_quiet_batches_breaks_recheck_then_rename_composes :
    ¬ RecheckThenRenameComposes movesPendingOnlyInQuietBatches := by
  intro h
  obtain ⟨hh, hr, ho⟩ := sat_recheck_then_rename_composes
  have := (h heldBeforeMove busyVault zOnly editOutsideB [d] [z] hh hr ho).2.2.2.2.1
  revert this
  decide

theorem wrong_waiting_for_unseen_moves_breaks_unseen_move_is_removed :
    ¬ UnseenMoveIsRemoved waitsForUnseenMoves := by
  intro h
  obtain ⟨hc, hp, hl⟩ := sat_unseen_move_is_removed
  have := (h pendingBeforeMove movedVault [d] [z] hc hp hl).2.1
  revert this
  decide

end AnthologyWatch.Examples
