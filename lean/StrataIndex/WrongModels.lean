import StrataIndex.Witnesses

namespace StrataIndex.Examples

open StrataWatch (Path Meta)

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
  have := h toy [scan folderTick 10] ⟨.batch [] [[D]] [], folderSameTick, 20⟩ toyLaws
    (caught (by decide +kernel)) [d, c]
  revert this
  decide +kernel

theorem wrong_ignore_file_is_just_hidden_breaks_tracks_disk_alone :
    ¬ TracksDiskAlone { ignoreWidens := false } := by
  intro h
  have := h toy [scan visibleNote 10] (event (.created [gi] .file) ignoresC 20) toyLaws
    (caught (by decide +kernel)) (by decide +kernel) [d, c]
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

theorem wrong_skipping_ineligible_breaks_rows_are_eligible_files :
    ¬ RowsAreEligibleFiles { dropsIneligible := false } := by
  intro h
  have := h toy [scan visibleNote 10, event (.created [gi] .file) ignoresC 20] [d, c] toyLaws
  revert this
  decide +kernel

theorem wrong_name_only_as_empty_note_breaks_rows_show_last_known :
    ¬ RowsShowLastKnown { nameOnlyAsEmpty := true } := by
  intro h
  obtain ⟨m, hm, hc, _⟩ := h toy [scan evictedA 10] [a] ⟨[a], some 0, true, []⟩ toyLaws
    (by decide +kernel)
  have hs : StrataWatch.find (run { nameOnlyAsEmpty := true } toy [scan evictedA 10]).table [a] =
      some (evicted 1 1 twoTasks).stat := by decide +kernel
  rw [hs] at hm
  cases hm
  revert hc
  decide +kernel

theorem wrong_resolving_among_indexed_breaks_links_match_vault :
    ¬ LinksMatchVault { among := .indexed } := by
  intro h
  have := h toy [scan sharpIgnored 10] [s] ⟨[s], some toSharp, false, [([sharp], some [ss])]⟩ toyLaws
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_relinking_only_on_indexed_files_breaks_links_match_vault :
    ¬ LinksMatchVault { relink := .rowsOnly } := by
  intro h
  have := h toy [scan sharpAbsent 10, event (.created [sharp] .file) sharpIgnored 20] [s]
    ⟨[s], some toSharp, false, [([sharp], some [ss])]⟩ toyLaws (by decide +kernel)
  revert this
  decide +kernel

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

theorem wrong_inheriting_from_a_moved_file_breaks_never_indexed :
    ¬ NeverIndexedIsNameOnly { carry := .evenIfMoved } := by
  intro h
  have := h toy [scan readAB 10] (scan movedOntoA 20) [a] 2 ⟨[a], some oneTask, true, []⟩ toyLaws
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_unreadable_is_deleted_breaks_unreadable_is_kept :
    ¬ UnreadableIsKept { unreadableIsGone := true } := by
  intro h
  have := (h toy [scan inFolder 10] ⟨.batch [] [] [[d]], [], 20⟩ [d, c] (file 4 1 oneTask).stat toyLaws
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

theorem wrong_locked_at_launch_is_deleted_breaks_unreadable_is_kept :
    ¬ UnreadableIsKept { startupKeeps := false } := by
  intro h
  have := (h toy [scan inFolder 10] lockedScan [d, c] (file 4 1 oneTask).stat toyLaws
    (by decide +kernel) (by decide +kernel)).1
  revert this
  decide +kernel

theorem wrong_online_only_rules_lapse_breaks_rules_outlive_their_file :
    ¬ RulesOutliveTheirFile { rulesLastKnown := false } := by
  intro h
  have := h toy [scan ignoresC 10] rulesEvicted [d, c] toyLaws (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_updating_one_link_breaks_own_write_reaches_links :
    ¬ OwnWriteReachesLinks { ownLinks := false } := by
  intro h
  have := h toy [scan linked1 10] bothChanged wroteA [] 14 (file 7 12 twoTasks).stat [b]
    ⟨[b], some twoTasks, true, []⟩ toyLaws (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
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
  have hs : StrataWatch.find (stepWith { skip := .never } toy
      (run { skip := .never } toy [scan readA 10]) (scan readA 20)).index.table [a] =
      some (file 1 1 oneTask).stat := by decide +kernel
  rw [hs] at hm
  cases hm
  revert hu
  decide +kernel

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

theorem wrong_relinking_everything_breaks_one_file_update : ¬ OneFileUpdate { relink := .everything } := by
  intro h
  have hw := (h toy [scan vault 10] saveB [b] toyLaws (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).2.1
  have hl : (stepWith { relink := .everything } toy
      (run { relink := .everything } toy [scan vault 10]) saveB).writes.length = 3 := by
    decide +kernel
  rcases hw with hw | ⟨w, hw, _⟩ <;> rw [hw] at hl <;> cases hl

theorem wrong_rereading_everything_breaks_quiet_startup : ¬ QuietStartup { skip := .never } := by
  intro h
  have := (h toy [scan readA 10] (stats readA) readA 20 toyLaws (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).1
  revert this
  decide +kernel

theorem wrong_feeding_every_touched_file_breaks_agenda_changes_exact :
    ¬ AgendaChangesExact { feed := .touched } := by
  intro h
  have := (((h toy [scan readA 10] (event (.changed [a] .file) touchedA 20) toyLaws).2.1 [a]
    (tasksOf toy [a] (some oneTask))).1 (by decide +kernel)).1
  revert this
  decide +kernel

theorem wrong_forgetting_removed_files_breaks_agenda_follows_index :
    ¬ AgendaFollowsIndex { feed := .presentOnly } := by
  intro h
  have := h toy [scan readA 10] [.step (event (.removed [a] .file) [] 20)] today toyLaws
    (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_write_back_as_external_breaks_pending_actions_survive :
    ¬ PendingActionsSurvive { ownIsExternal := true } := by
  intro h
  have := ((h toy [scan editedA 20, event (.changed [a] .file) tickA 21] saveA threePending [a] toyLaws
    (by decide +kernel)).2 ⟨1, secondTask, .done, today, 2⟩ (by decide +kernel) (by decide +kernel)
    (by intro b hb; cases hb; decide +kernel)).2 ⟨[a], twoTasks, 0, oneByte⟩
    ⟨1, secondTask, .done, today, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_following_the_disk_breaks_mirrors_watcher :
    ¬ MirrorsWatcher { followsDisk := true } StrataWatch.normalise := by
  intro h
  have := (h toy [] leftoverRow [a] (by decide +kernel)).2 (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_following_the_disk_at_launch_breaks_mirrors_watcher :
    ¬ MirrorsWatcher { followsDisk := true } StrataWatch.normalise := by
  intro h
  have := (h toy [] leftoverAtLaunch [a] (by decide +kernel)).2 (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_online_only_is_deleted_breaks_mirrors_watcher :
    ¬ MirrorsWatcher { onlineOnlyIsGone := true } StrataWatch.normalise := by
  intro h
  have := (h toy [] [started evictedA evictedA 10] [a] (by decide +kernel)).2 (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_keeping_locked_files_forever_breaks_mirrors_watcher :
    ¬ MirrorsWatcher { keptForever := true } StrataWatch.normalise := by
  intro h
  have := (h toy [scan inFolder 10] lockedAtLaunch [d, c] (by decide +kernel)).2 (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_unreadable_never_clears_breaks_mirrors_watcher :
    ¬ MirrorsWatcher { unreadableSticks := true } StrataWatch.normalise := by
  intro h
  have := (h toy [] lockedWhileRunning [d, c] (by decide +kernel)).1
  revert this
  decide +kernel

theorem wrong_unreported_eviction_breaks_mirrors_watcher :
    ¬ MirrorsWatcher correct (StrataWatch.normaliseWith { ctimeCounts := false }) := by
  intro h
  have := (h toy [] [started readA readA 10, settled evictedA [[a]] evictedA 20] [a]
    (by decide +kernel)).2 (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_remembering_vanished_files_breaks_table_catches_up :
    ¬ TableCatchesUp (StrataWatch.normaliseWith { dropVanished := false }) := by
  intro h
  have := (h toy ⟨stats readA, []⟩ (seen [] [[a]]) (by decide +kernel) (by decide +kernel)
    (no_locate_is_sound _ _ _ _ _) (by decide +kernel)).2.2 (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_following_the_disk_breaks_index_follows_vault :
    ¬ IndexFollowsVault { followsDisk := true } StrataWatch.normalise := by
  intro h
  have := h toy [] [scan readA 10, late [.removed [a] .file] [] recreatedA 20] leftoverRow (tick [] 40)
    toyLaws (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) [a]
  revert this
  decide +kernel

theorem wrong_updating_one_link_breaks_index_follows_vault :
    ¬ IndexFollowsVault { ownLinks := false } StrataWatch.normalise := by
  intro h
  have := h toy [] linkedBefore linkedWrite (tick linked2 20) toyLaws (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) [b]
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

end StrataIndex.Examples
