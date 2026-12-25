import AnthologyIndex.Witnesses
import AnthologyIndex.Lemmas

namespace AnthologyIndex.Examples

def sqliteToday : Config := { linkChoice := .firstListed, relink := .unresolvedOnly }

theorem wrong_sqlite_today_breaks_tracks_vault : ¬ TracksVault sqliteToday := by
  intro h
  have := h toy [scan onlyLower 10] addUpper toyLaws (caught (by decide +kernel)) [s]
  revert this
  decide +kernel

theorem wrong_skipping_a_batch_while_unreachable_breaks_tracks_vault :
    ¬ TracksVault { retries := false } := by
  intro h
  have := h toy missedEdit (tick editedA 30) toyLaws (caught (by decide +kernel)) [a]
  revert this
  decide +kernel

theorem wrong_storing_whatever_is_there_breaks_tracks_vault :
    ¬ TracksVault { trustsView := true } := by
  intro h
  have := h toy [⟨.startup (stats readA) [], swappedA, 10⟩] (tick readA 20) toyLaws
    (caught (by decide +kernel)) [a]
  revert this
  decide +kernel

theorem wrong_no_racy_rule_breaks_tracks_vault : ¬ TracksVault { racyClean := false } := by
  intro h
  have := h toy [scan tickA 10] (scan sameTickA 20) toyLaws (caught (by decide +kernel)) [a]
  revert this
  decide +kernel

theorem wrong_forgetting_a_failed_recheck_breaks_tracks_vault :
    ¬ TracksVault { doubtSticks := false } := by
  intro h
  have := h toy [scan tickA 10, ⟨.startup (stats tickA) [], [], 20⟩] (tick sameTickA 30) toyLaws
    (caught (by decide +kernel)) [a]
  revert this
  decide +kernel

theorem wrong_exact_rescan_root_breaks_tracks_vault : ¬ TracksVault { rescanFolds := false } := by
  intro h
  have := h toy [scan folderTick 10] ⟨.batch [] [[D]] [] [], folderSameTick, 20⟩ toyLaws
    (caught (by decide +kernel)) [d, c]
  revert this
  decide +kernel

theorem wrong_storing_whatever_is_there_breaks_tracks_disk_alone :
    ¬ TracksDiskAlone { trustsView := true } := by
  intro h
  have := h toy [⟨.startup (stats readA) [], swappedA, 10⟩] (tick readA 20) toyLaws
    (caught (by decide +kernel)) (by decide +kernel) [a]
  revert this
  decide +kernel

theorem wrong_first_listed_breaks_arrival_order_free :
    ¬ ArrivalOrderFree { linkChoice := .firstListed } := by
  intro h
  have := h toy [scan onlyLower 10] [scan onlyUpper 10] addUpper addLower toyLaws
    (caught (by decide +kernel)) (caught (by decide +kernel)) (List.Perm.refl _) (by decide +kernel)
    [s]
  revert this
  decide +kernel

theorem wrong_first_listed_breaks_walk_order_free :
    ¬ WalkOrderFree (rebuildWith { linkChoice := .firstListed }) := by
  intro h
  have := h toy (fun _ => none) spellingsBoth spellingsBoth.reverse toyLaws (by decide +kernel)
    spellingsBoth.reverse_perm.symm [s]
  revert this
  decide +kernel

theorem wrong_skip_on_size_and_mtime_breaks_startup_is_rebuild :
    ¬ StartupIsRebuild { skip := .sameStamp } := by
  intro h
  have := h toy [scan readA 10] (stats keptMtimeA) keptMtimeA 20 toyLaws (by decide +kernel)
    (by decide +kernel) (by decide +kernel) [a]
  revert this
  decide +kernel

theorem wrong_storing_whatever_is_there_breaks_settled_is_current :
    ¬ SettledIsCurrent { trustsView := true } := by
  intro h
  have := h toy [⟨.startup (stats readA) [], swappedA, 10⟩] readA 20 toyLaws (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) [a]
  revert this
  decide +kernel

theorem wrong_skipping_a_batch_while_unreachable_breaks_readable_file_is_current :
    ¬ ReadableFileIsCurrent { retries := false } := by
  intro h
  obtain ⟨r, hr, hc, _⟩ := h toy missedEdit (tick editedA 30) [a] (file 1 12 twoTasks) toyLaws
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have hn : (run { retries := false } toy (missedEdit ++ [tick editedA 30])).rowAt [a] =
      some ⟨[a], some oneTask, true, []⟩ := by decide +kernel
  rw [hn] at hr
  cases hr
  revert hc
  decide +kernel

theorem wrong_indexing_symlinks_breaks_rows_are_eligible_files :
    ¬ RowsAreEligibleFiles { indexesSymlinks := true } := by
  intro h
  have := h toy [scan linkedPair 10] [b] toyLaws
  revert this
  decide +kernel

theorem wrong_indexing_hidden_notes_breaks_rows_are_eligible_files :
    ¬ RowsAreEligibleFiles { skipsHidden := false } := by
  intro wrong
  have := wrong toy [scan hiddenNote 10] [h, a] toyLaws
  have shown : ((run { skipsHidden := false } toy [scan hiddenNote 10]).rowAt [h, a]).isSome = true := by
    decide +kernel
  have file : (AnthologyWatch.find (run { skipsHidden := false } toy [scan hiddenNote 10]).table [h, a]).any
      (fun m => decide (m.kind = .file)) = true := by decide +kernel
  have hidden : eligible toy [h, a] = false := by decide +kernel
  rw [shown, file, hidden] at this
  cases this

theorem wrong_name_only_as_empty_note_breaks_rows_show_last_known :
    ¬ RowsShowLastKnown { nameOnlyAsEmpty := true } := by
  intro h
  obtain ⟨m, hm, hc, _⟩ := h toy [scan evictedA 10] [a] ⟨[a], some 0, true, []⟩ toyLaws
    (by decide +kernel)
  have hs : AnthologyWatch.find (run { nameOnlyAsEmpty := true } toy [scan evictedA 10]).table [a] =
      some (evicted 1 1 twoTasks).stat := by decide +kernel
  rw [hs] at hm
  cases hm
  revert hc
  decide +kernel

theorem wrong_resolving_among_indexed_breaks_links_match_vault :
    ¬ LinksMatchVault { among := .indexed } := by
  intro h
  have := h toy [scan lookalikeBeside 20] [s] ⟨[s], some toLookalike, false, [([lookalike], some [ss])]⟩ toyLaws
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_relinking_only_on_indexed_files_breaks_links_match_vault :
    ¬ LinksMatchVault { relink := .rowsOnly } := by
  intro h
  have := h toy [scan lookalikeAbsent 10, event (.created [lookalike] .file) lookalikeBeside 20] [s]
    ⟨[s], some toLookalike, false, [([lookalike], some [ss])]⟩ toyLaws (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_linking_to_hidden_files_breaks_links_match_vault :
    ¬ LinksMatchVault { skipsHidden := false } := by
  intro wrong
  have := wrong toy [scan toHiddenNote 10] [s] ⟨[s], some toHidden, false, [([h, a], some [h, a])]⟩ toyLaws
    (by decide +kernel)
  have hidden : toy.resolve (visibleFiles toy (run { skipsHidden := false } toy [scan toHiddenNote 10]).table)
      [s] [h, a] = none := by decide +kernel
  have parsed : parsedLinks toy (some toHidden) = [[h, a]] := by decide +kernel
  dsimp only at this
  rw [parsed] at this
  simp [hidden] at this

theorem wrong_linking_to_attachments_breaks_links_match_vault :
    ¬ LinksMatchVault { keepsUnindexedTargets := true } := by
  intro h
  have := h toy [scan toAttachment 10] [s] ⟨[s], some toX, false, [([x], some [x])]⟩ toyLaws
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_adopting_only_unresolved_links_breaks_links_match_vault :
    ¬ LinksMatchVault { relink := .unresolvedOnly } := by
  intro h
  have := h toy [scan onlyLower 10, addUpper] [s] ⟨[s], some toA, false, [([A], some [a])]⟩ toyLaws
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_smallest_path_wins_breaks_remembers_last_read :
    ¬ RemembersLastRead { newestWins := false } := by
  intro h
  have := h toy linkedReplacement 7
  revert this
  decide +kernel

theorem wrong_rows_keep_the_old_inode_breaks_known_content_follows_file :
    ¬ KnownContentFollowsFile { carry := .whileInPlace } := by
  intro h
  have := h toy replaced thenMoved 7 oneTask toyLaws (by decide +kernel) (by decide +kernel) [b]
    ⟨[b], none, true, []⟩ (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_rows_stay_with_the_path_breaks_known_content_follows_file :
    ¬ KnownContentFollowsFile { carry := .pathOnly } := by
  intro h
  have := h toy [scan readA 10] [event (.renamed [a] [b] .file false) evictedB 20] 1 oneTask toyLaws
    (by decide +kernel) (by decide +kernel) [b] ⟨[b], none, true, []⟩ (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_forgetting_unindexed_files_breaks_known_content_follows_file :
    ¬ KnownContentFollowsFile { forgetsUnindexed := true } := by
  intro h
  have := h toy [scan readA 10] throughAttachment 1 oneTask toyLaws (by decide +kernel)
    (by decide +kernel) [b] ⟨[b], none, true, []⟩ (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_inode_only_breaks_replacement_inherits : ¬ ReplacementInherits { carry := .inodeOnly } := by
  intro h
  have := h toy [scan readA 10] (scan replacedA 20) [a] 1 7 oneTask (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_emptying_a_safe_saved_note_breaks_replacement_inherits :
    ¬ ReplacementInherits { takeOver := .alwaysCareful } := by
  intro h
  have := h toy tempSeen tempOverA [a] 1 5 oneTask (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_inheriting_from_a_moved_file_breaks_never_indexed :
    ¬ NeverIndexedIsNameOnly { takeOver := .evenIfOldRemains } := by
  intro h
  have := h toy [scan readA 10] (scan oldBesideNew 20) [a] 7 ⟨[a], some oneTask, true, []⟩ toyLaws
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_online_only_file_moved_over_a_note_breaks_never_indexed :
    ¬ NeverIndexedIsNameOnly { takeOver := .evenIfNewWasHere } := by
  intro h
  have := h toy [scan readAB 10] movedOverNote [a] 2 ⟨[a], some oneTask, true, []⟩ toyLaws
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_keeping_borrowed_content_after_eviction_breaks_never_indexed :
    ¬ NeverIndexedIsNameOnly { evictedKeepsBorrowed := true } := by
  intro h
  have := h toy (tempSeen ++ [tempOverA]) tempEvicted [a] 5 ⟨[a], some oneTask, true, []⟩ toyLaws
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_unreadable_is_deleted_breaks_unreadable_is_kept :
    ¬ UnreadableIsKept { unreadableIsGone := true } := by
  intro h
  have := (h toy [scan inFolder 10] lockedBatch [d, c] (file 4 1 oneTask).stat toyLaws
    (by decide +kernel) (by decide +kernel)).1
  revert this
  decide +kernel

theorem wrong_unreachable_is_deleted_breaks_unreadable_is_kept :
    ¬ UnreadableIsKept { missingIsGone := true } := by
  intro h
  have := (h toy [scan readA 10] (tick [] 20) [a] (file 1 1 oneTask).stat toyLaws
    (by decide +kernel) (by decide +kernel)).1
  revert this
  decide +kernel

theorem wrong_updating_one_link_breaks_own_write_reaches_links :
    ¬ OwnWriteReachesLinks { ownLinks := false } := by
  intro h
  have := (h toy [scan linked1 10] bothChanged wroteA linked2 14 (file 7 12 twoTasks).stat [b]
    ⟨[b], some twoTasks, true, []⟩ toyLaws (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_root_lost_is_empty_vault_breaks_root_lost_inert :
    ¬ RootLostInert { rootLostClears := true } := by
  intro h
  have := h toy (run correct toy [scan readA 10]) [] 20
  revert this
  decide +kernel

theorem wrong_rereading_everything_breaks_reads_only_needed : ¬ ReadsOnlyNeeded { skip := .never } := by
  intro h
  obtain ⟨m, hm, _, _, hu⟩ := (h toy [scan readA 10] (scan readA 20) toyLaws).2.2.1 [a]
    (by decide +kernel)
  have hs : AnthologyWatch.find (stepWith { skip := .never } toy
      (run { skip := .never } toy [scan readA 10]) (scan readA 20)).index.table [a] =
      some (file 1 1 oneTask).stat := by decide +kernel
  rw [hs] at hm
  cases hm
  revert hu
  decide +kernel

theorem wrong_reading_hidden_notes_breaks_reads_only_needed :
    ¬ ReadsOnlyNeeded { skipsHidden := false } := by
  intro wrong
  obtain ⟨m, hm, hk, _⟩ := (wrong toy [] (scan hiddenNote 10) toyLaws).2.2.1 [h, a] (by decide +kernel)
  have hs : AnthologyWatch.find (stepWith { skipsHidden := false } toy
      (run { skipsHidden := false } toy []) (scan hiddenNote 10)).index.table [h, a] =
      some (file 21 1 oneTask).stat := by decide +kernel
  rw [hs] at hm
  cases hm
  have hidden : eligible toy [h, a] = false := by decide +kernel
  simp [mustKnow, hidden] at hk

theorem wrong_reading_evicted_files_breaks_never_reads_online_only :
    ¬ NeverReadsOnlineOnly { readsOnlineOnly := true } := by
  intro h
  obtain ⟨_, e, he, ho⟩ := h toy .empty (scan evictedA 10) [a] (by decide +kernel)
  have hs : lookup (scan evictedA 10).view [a] = some (evicted 1 1 twoTasks) := by decide +kernel
  rw [hs] at he
  cases he
  revert ho
  decide +kernel

theorem wrong_rewriting_touched_files_breaks_writes_only_needed :
    ¬ WritesOnlyNeeded { rewritesTouched := true } := by
  intro h
  have := (h toy [scan readA 10] (event (.changed [a] .file) touchedA 20) toyLaws).2
  revert this
  decide +kernel

theorem wrong_leaving_out_a_kind_of_write_breaks_writes_are_enough (kind : WriteKind) :
    ¬ WritesAreEnough { leavesOut := some kind } := by
  intro h
  have := (h toy untilBusyStep busyStep toyLaws).2
  cases kind with
  | drop => exact absurd (this [d, b]) (by decide +kernel)
  | newRow => exact absurd (this [A]) (by decide +kernel)
  | newContent => exact absurd (this [b]) (by decide +kernel)
  | markStale => exact absurd (this [c]) (by decide +kernel)
  | clearStale => exact absurd (this [ss]) (by decide +kernel)
  | setLink => exact absurd (this [s]) (by decide +kernel)
  | clearLink => exact absurd (this [d, c]) (by decide +kernel)

theorem wrong_keeping_replaced_rows_breaks_writes_are_enough :
    ¬ WritesAreEnough { keepsReplacedRows := true } := by
  intro h
  have := (h toy untilBusyStep busyStep toyLaws).1
  revert this
  decide +kernel

theorem wrong_relinking_everything_breaks_one_file_update : ¬ OneFileUpdate { relink := .everything } := by
  intro h
  have hw := (h toy [scan vault 10] saveB [b] toyLaws (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).2.1
  have hl : (stepWith { relink := .everything } toy
      (run { relink := .everything } toy [scan vault 10]) saveB).writes.length = 3 := by
    decide +kernel
  rcases hw with hw | ⟨w, hw, _⟩ <;> rw [hw] at hl <;> cases hl

theorem wrong_rereading_everything_breaks_quiet_startup : ¬ QuietStartup { skip := .never } := by
  intro h
  have := (h toy [scan readA 10] (stats readA) readA 20 toyLaws (by decide +kernel)
    (by decide +kernel)).1
  revert this
  decide +kernel

theorem wrong_feeding_every_touched_file_breaks_agenda_changes_exact :
    ¬ AgendaChangesExact { feed := .touched } := by
  intro h
  have := h toy [scan readA 10] (event (.changed [a] .file) touchedA 20) [a] toyLaws
  revert this
  decide +kernel

theorem wrong_taking_the_base_as_held_breaks_agenda_changes_exact :
    ¬ AgendaChangesExact { baseIsHeld := true } := by
  intro h
  have := h toy [scan heldA 10] absorbed [a] toyLaws
  revert this
  decide +kernel

theorem wrong_not_refreshing_after_an_abort_breaks_agenda_changes_exact :
    ¬ AgendaChangesExact { stoppedIsSilent := true } := by
  intro h
  have := h toy [scan heldA 10] (stoppedOn shiftedA shifted) [a] toyLaws
  revert this
  decide +kernel

theorem wrong_forgetting_removed_files_breaks_agenda_follows_index :
    ¬ AgendaFollowsIndex { feed := .presentOnly } := by
  intro h
  have := (h toy [scan readA 10] [.step (event (.removed [a] .file) [] 20)] today toyLaws
    (by decide +kernel) (by decide +kernel)).1
  revert this
  decide +kernel

theorem wrong_write_back_as_external_breaks_pending_actions_exact :
    ¬ PendingActionsExact { ownIsExternal := true } := by
  intro h
  have := (h toy [scan heldAndB 10] saveA fourPending [a] toyLaws (by decide +kernel)).2
    ⟨[a], 0, twinsAndC, twinsLater, some ⟨19, 0, 15⟩⟩ (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_taking_the_base_as_held_breaks_pending_actions_exact :
    ¬ PendingActionsExact { baseIsHeld := true } := by
  intro h
  have := (h toy [scan heldA 10] absorbed cThenB [a] toyLaws (by decide +kernel)).2
    ⟨[a], 0, shifted, shiftedCDone, some ⟨83, 1, 1⟩⟩ (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_not_refreshing_after_an_abort_breaks_pending_actions_exact :
    ¬ PendingActionsExact { stoppedIsSilent := true } := by
  intro h
  have := (h toy [scan heldA 10] { stoppedOn brokenA notText with view := [] } cThenB [a] toyLaws (by decide +kernel)).2
    ⟨[a], 0, notText, notText, none⟩ (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_following_the_disk_breaks_follows_messages : ¬ FollowsMessages { followsDisk := true } := by
  intro h
  have := (h toy [scan readA 10] (late [.removed [a] .file] [] recreatedA 20) [a]).2.2.1
  revert this
  decide +kernel

theorem wrong_following_the_disk_at_launch_breaks_follows_messages :
    ¬ FollowsMessages { followsDisk := true } := by
  intro h
  have := (h toy [] ⟨.startup [] [], readA, 10⟩ [a]).2.2.1
  revert this
  decide +kernel

theorem wrong_online_only_is_deleted_breaks_follows_messages :
    ¬ FollowsMessages { onlineOnlyIsGone := true } := by
  intro h
  have := (h toy [] (scan evictedA 10) [a]).2.2.1
  revert this
  decide +kernel

theorem wrong_unreadable_never_clears_breaks_follows_messages :
    ¬ FollowsMessages { unreadableSticks := true } := by
  intro h
  have := (h toy [scan inFolder 10, lockedBatch] (late [] inFolder inFolder 30 [[d]]) [d, c]).2.2.2.2.1
  revert this
  decide +kernel

theorem wrong_batch_list_is_the_whole_set_breaks_follows_messages :
    ¬ FollowsMessages { unreadableListIsWhole := true } := by
  intro h
  have := (h toy [scan (readA ++ inFolder) 10, lockedBatch]
    (late [.changed [a] .file] (editedA ++ inFolder) (editedA ++ emptyFolder) 30) [d, c]).2.2.2.2.1
  revert this
  decide +kernel

theorem wrong_rescan_clears_still_unreadable_breaks_follows_messages :
    ¬ FollowsMessages { rescanForgetsUnreadable := true } := by
  intro h
  have := (h toy [scan twoFolders 10, ⟨.batch [] [] [[d], [e]] [], twoFolders, 20⟩]
    (late [] twoFolders twoFolders 30 [[]] [[e]]) [e, c]).2.2.2.2.1
  revert this
  decide +kernel

theorem wrong_removed_covered_path_stays_breaks_follows_messages :
    ¬ FollowsMessages { removedStaysUnreadable := true } := by
  intro h
  have := (h toy [scan (readA ++ inFolder) 10, lockedBatch]
    (late [.removed [d] .dir, .removed [d, c] .file] inFolder readA 30) [d]).2.2.2.2.1
  revert this
  decide +kernel

theorem wrong_listed_folders_cover_nothing_breaks_follows_messages :
    ¬ FollowsMessages { listedIgnored := true } := by
  intro h
  have := (h toy lockedBeside (late [] inFolder (readA ++ inFolder) 30 [] [] [[d]]) [d, c]).2.2.2.2.1
  revert this
  decide +kernel

theorem wrong_listed_parent_clears_a_refused_child_breaks_follows_messages :
    ¬ FollowsMessages { listedClearsRefused := true } := by
  intro h
  have := (h toy [scan nestedFolders 10, ⟨.batch [] [] [[d]] [], nestedFolders, 20⟩]
    (late [] nestedFolders nestedFolders 30 [] [[d, e]] [[d]]) [d, e, c]).2.2.2.2.1
  revert this
  decide +kernel

theorem wrong_reports_keep_letter_case_breaks_follows_messages :
    ¬ FollowsMessages { reportsKeepCase := true } := by
  intro h
  have := (h toy [scan (readA ++ inFolder) 10, ⟨.batch [] [] [[D, c]] [], readA ++ inFolder, 20⟩]
    (late [.removed [d] .dir, .removed [d, c] .file] inFolder readA 30) [d, c]).2.2.2.2.1
  revert this
  decide +kernel

theorem wrong_batch_list_is_the_whole_set_breaks_one_file_update :
    ¬ OneFileUpdate { unreadableListIsWhole := true } := by
  intro h
  have := (h toy lockedBeside saveBesideLock [a] toyLaws (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).2.2.2.1 [d, c] (by decide)
  revert this
  decide +kernel

theorem wrong_forgetting_folders_breaks_follows_messages : ¬ FollowsMessages { dropsFolders := true } := by
  intro h
  have := (h toy [] (scan inFolder 10) [d]).2.2.2.1
  revert this
  decide +kernel

theorem wrong_ignoring_ctime_breaks_follows_messages : ¬ FollowsMessages { ignoresCtime := true } := by
  intro h
  have := (h toy [scan readA 10] (event (.changed [a] .file) evictedA 20) [a]).2.2.1
  revert this
  decide +kernel

theorem wrong_showing_unreadable_notes_as_current_breaks_follows_messages :
    ¬ FollowsMessages { unreadableIsFresh := true } := by
  intro h
  have := (h toy [scan inFolder 10] lockedBatch [d, c]).2.2.2.2.2
  revert this
  decide +kernel

theorem wrong_exact_rescan_root_breaks_named_note_is_current :
    ¬ NamedNoteIsCurrent { rescanFolds := false } := by
  intro h
  obtain ⟨r, hr, hc, _⟩ := h toy lockedTick reopened [d, c] (file 4 10 twoTasks) toyLaws
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hn : (run { rescanFolds := false } toy (lockedTick ++ [reopened])).rowAt [d, c] =
      some ⟨[d, c], some oneTask, false, []⟩ := by decide +kernel
  rw [hn] at hr
  cases hr
  revert hc
  decide +kernel

theorem wrong_no_racy_rule_breaks_named_note_is_current :
    ¬ NamedNoteIsCurrent { racyClean := false } := by
  intro h
  obtain ⟨r, hr, hc, _⟩ := h toy [scan tickA 10] (event (.changed [a] .file) sameTickA 20) [a]
    (file 1 10 twoTasks) toyLaws (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have hn : (run { racyClean := false } toy ([scan tickA 10] ++
      [event (.changed [a] .file) sameTickA 20])).rowAt [a] = some ⟨[a], some oneTask, false, []⟩ := by
    decide +kernel
  rw [hn] at hr
  cases hr
  revert hc
  decide +kernel

def gitignoreHonoured : Config := { honoursGitignore := true }

theorem wrong_honouring_gitignore_breaks_tracks_vault : ¬ TracksVault gitignoreHonoured := by
  intro wrong
  have := wrong toy [] (scan draftsIgnored 10) toyLaws (caught (by decide +kernel)) [d, sharp]
  have missing : (run gitignoreHonoured toy ([] ++ [scan draftsIgnored 10])).rowAt [d, sharp] = none := by
    decide +kernel
  have listed : (rowIn (rebuild toy (lastKnown gitignoreHonoured toy ([] ++ [scan draftsIgnored 10]))
      (scan draftsIgnored 10).view) [d, sharp]).isSome = true := by decide +kernel
  rw [missing] at this
  rw [← this] at listed
  cases listed

theorem wrong_honouring_gitignore_breaks_rows_are_eligible_files :
    ¬ RowsAreEligibleFiles gitignoreHonoured := by
  intro wrong
  have := wrong toy [scan draftsIgnored 10] [d, sharp] toyLaws
  have missing : (run gitignoreHonoured toy [scan draftsIgnored 10]).rowAt [d, sharp] = none := by
    decide +kernel
  have file : (AnthologyWatch.find (run gitignoreHonoured toy [scan draftsIgnored 10]).table [d, sharp]).any
      (fun m => decide (m.kind = .file)) = true := by decide +kernel
  have note : eligible toy [d, sharp] = true := by decide +kernel
  rw [missing, file, note] at this
  cases this

theorem wrong_honouring_gitignore_breaks_reads_only_needed : ¬ ReadsOnlyNeeded gitignoreHonoured := by
  intro wrong
  have read := (wrong toy [] (scan draftsIgnored 10) toyLaws).2.2.2 (by decide +kernel)
    ([d, sharp], (file 4 1 oneTask).stat) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have unread : learns (scan draftsIgnored 10)
      (stepWith gitignoreHonoured toy (run gitignoreHonoured toy []) (scan draftsIgnored 10))
      ([d, sharp], (file 4 1 oneTask).stat).snd.ino = false := by
    decide +kernel
  rw [unread] at read
  cases read

theorem wrong_honouring_gitignore_breaks_links_match_vault : ¬ LinksMatchVault gitignoreHonoured := by
  intro wrong
  have := wrong toy [scan draftsBeside 10] [d, s] ⟨[d, s], some toSharp, false, [([sharp], some [d, ss])]⟩
    toyLaws (by decide +kernel)
  revert this
  decide +kernel

theorem skipping_needs_edits_to_show :
    let steps := [scan readA 10]
    let last := scan [([a], file 1 1 twoTasks)] 20
    diskOK last.view = true ∧ noSilentEdits correct toy steps last = true ∧
      ¬ editsShow toy (sights correct toy .empty (steps ++ [last])) ∧
      (run correct toy (steps ++ [last])).contentAt [a] = some oneTask := by
  decide +kernel

theorem same_tick_edit_waits_for_a_pass :
    let last := tick sameTickA 20
    editsShow toy (sights correct toy .empty ([scan tickA 10] ++ [last])) ∧
      noSilentEdits correct toy [scan tickA 10] last = false ∧
      (run correct toy ([scan tickA 10] ++ [last])).contentAt [a] = some oneTask ∧
      (run correct toy ([scan tickA 10] ++ [last, scan sameTickA 30])).contentAt [a] =
        some twoTasks := by
  decide +kernel

def firstMatch : Env :=
  { toy with resolve := fun ps src l => ps.find? (fun p => toy.foldPath p == toy.linkKey src l) }

theorem tracking_needs_resolve_by_key :
    CaughtUp correct firstMatch lowerThenUpper addUpper ∧
      ((run correct firstMatch (lowerThenUpper ++ [addUpper])).rowAt [s]).map (·.links) ≠
        ((run correct firstMatch (upperThenLower ++ [addLower])).rowAt [s]).map (·.links) :=
  ⟨caught (by decide +kernel), by decide +kernel⟩

theorem first_match_breaks_the_laws : ¬ Laws firstMatch := by
  intro h
  have := h.resolve_by_key [[a], [A]] [[A], [a]] [s] [A] (by
    intro p _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact Or.comm)
  revert this
  decide +kernel

end AnthologyIndex.Examples
