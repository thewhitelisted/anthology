import StrataIndex.Witnesses
import StrataIndex.Lemmas

namespace StrataIndex.Examples

open StrataWatch (Path Meta find)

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

theorem wrong_online_only_rules_lapse_breaks_rules_outlive_their_file :
    ¬ RulesOutliveTheirFile { rulesLastKnown := false } := by
  intro h
  have := h toy [scan ignoresC 10] rulesEvicted [d, c] toyLaws (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_skipping_ignored_rule_files_breaks_skipped_rules :
    ¬ SkippedRulesChangeNothing (rulesFrom { ruleSkip := .ignoredFile }) := by
  intro h
  have := h toy (ruleOf ignoresRuleFiles) (stats ignoresRuleFiles) [d, c] toyLaws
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
  have hs : StrataWatch.find (stepWith { skip := .never } toy
      (run { skip := .never } toy [scan readA 10]) (scan readA 20)).index.table [a] =
      some (file 1 1 oneTask).stat := by decide +kernel
  rw [hs] at hm
  cases hm
  revert hu
  decide +kernel

theorem wrong_reading_rules_in_ignored_folders_breaks_reads_only_needed :
    ¬ ReadsOnlyNeeded { ruleSkip := .nothing } := by
  intro h
  obtain ⟨m, hm, hk, _⟩ := (h toy [] (scan ignoredTree 10) toyLaws).2.2.1 [d, gi] (by decide +kernel)
  have hs : StrataWatch.find (stepWith { ruleSkip := .nothing } toy
      (run { ruleSkip := .nothing } toy []) (scan ignoredTree 10)).index.table [d, gi] =
      some (file 9 1 a).stat := by decide +kernel
  rw [hs] at hm
  cases hm
  revert hk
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
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2.1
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

def told (W : Watcher) (cfg : Config) (hs : List Handled) (earlier : List Step := []) : Prop :=
  Delivered W toy (run cfg toy earlier).watch (happenings hs)
    (stepsOf W toy (run cfg toy earlier).watch hs)

instance (W : Watcher) (cfg : Config) (hs : List Handled) (earlier : List Step) :
    Decidable (told W cfg hs earlier) := inferInstanceAs (Decidable (Delivered _ _ _ _ _))

theorem wrong_following_the_disk_breaks_mirrors_watcher :
    ¬ MirrorsWatcher { followsDisk := true } {} := by
  intro h
  have := (h toy [] _ (happenings leftoverRow) [a] (by decide +kernel :
    told {} { followsDisk := true } leftoverRow)).2.1
  revert this
  decide +kernel

theorem wrong_following_the_disk_at_launch_breaks_mirrors_watcher :
    ¬ MirrorsWatcher { followsDisk := true } {} := by
  intro h
  have := (h toy [] _ (happenings leftoverAtLaunch) [a] (by decide +kernel :
    told {} { followsDisk := true } leftoverAtLaunch)).2.1
  revert this
  decide +kernel

theorem wrong_online_only_is_deleted_breaks_mirrors_watcher :
    ¬ MirrorsWatcher { onlineOnlyIsGone := true } {} := by
  intro h
  have := (h toy [] _ (happenings [started evictedA evictedA 10]) [a] (by decide +kernel :
    told {} { onlineOnlyIsGone := true } [started evictedA evictedA 10])).2.1
  revert this
  decide +kernel

theorem wrong_unreadable_never_clears_breaks_mirrors_watcher :
    ¬ MirrorsWatcher { unreadableSticks := true } {} := by
  intro h
  have := (h toy [] _ (happenings lockedWhileRunning) [d, c] (by decide +kernel :
    told {} { unreadableSticks := true } lockedWhileRunning)).1
  revert this
  decide +kernel

theorem wrong_forgetting_folders_breaks_mirrors_watcher :
    ¬ MirrorsWatcher { dropsFolders := true } {} := by
  intro h
  have := (h toy [] _ (happenings [started inFolder inFolder 10]) [d] (by decide +kernel :
    told {} { dropsFolders := true } [started inFolder inFolder 10])).2.2
  revert this
  decide +kernel

def opensSilently : Watcher := { tellsOpened := false }

theorem wrong_saying_nothing_when_a_folder_opens_breaks_mirrors_watcher :
    ¬ MirrorsWatcher correct opensSilently := by
  intro h
  have := (h toy [] _ (happenings lockedWhileRunning) [d, c] (by decide +kernel :
    told opensSilently correct lockedWhileRunning)).1
  revert this
  decide +kernel

def ignoresCtime : Watcher := { normalise := StrataWatch.normaliseWith { ctimeCounts := false } }

theorem wrong_unreported_eviction_breaks_mirrors_watcher : ¬ MirrorsWatcher correct ignoresCtime := by
  intro h
  have := (h toy [] _ (happenings [started readA readA 10, settled evictedA [[a]] evictedA 20]) [a]
    (by decide +kernel :
      told ignoresCtime correct [started readA readA 10, settled evictedA [[a]] evictedA 20])).2.1
  revert this
  decide +kernel

def keepsVanished : Watcher := { normalise := StrataWatch.normaliseWith { dropVanished := false } }

theorem wrong_remembering_vanished_files_breaks_table_catches_up : ¬ TableCatchesUp keepsVanished := by
  intro h
  have := (h toy ⟨stats readA, []⟩ (seen [] [[a]]) [a] (possible (by decide +kernel))
    (by decide +kernel)).2.2 (by decide +kernel)
  revert this
  decide +kernel

def forgetsTheSet : Watcher :=
  { stillUnreadable := fun _ _ => [], rescansOpened := false, tellsOpened := false }

theorem wrong_forgetting_the_set_on_an_unrelated_batch_breaks_keeps_unreadable :
    ¬ KeepsUnreadable forgetsTheSet := by
  intro h
  have := (h toy lockedBesideA (.settled (seen (editedA ++ emptyFolder) [[a]] [[d]])) _ [d, c] rfl
    (by decide +kernel)).2.1 (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

def neverRechecks : Watcher := { stillUnreadable := fun u _ => u }

theorem wrong_never_rechecking_the_set_breaks_keeps_unreadable : ¬ KeepsUnreadable neverRechecks := by
  intro h
  have := (h toy lockedBesideA (.settled (seen (readA ++ inFolder) [])) _ [d, c] rfl
    (by decide +kernel)).1 (by decide +kernel)
  revert this
  decide +kernel

def marksOnlyNamed : Watcher := { failedIn := fun x b _ => b.touched.filter (blocked x.unreadable) }

theorem wrong_marking_only_the_named_path_breaks_keeps_unreadable : ¬ KeepsUnreadable marksOnlyNamed := by
  intro h
  have := (h toy knownFolder (.settled (seen emptyFolder [[d, b]] [[d]])) _ [d, c] rfl
    (by decide +kernel)).2.2 [d, b] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_saying_nothing_when_a_folder_opens_breaks_readable_again :
    ¬ ReadableAgainIsCurrent forgetsTheSet := by
  intro h
  have := (h toy lockedBesideA (.settled (seen (readA ++ inFolder) [[d]])) _ [d, c] rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  revert this
  decide +kernel

def opensUnlisted : Watcher := { rescansOpened := false }

theorem wrong_not_listing_an_opened_folder_breaks_readable_again :
    ¬ ReadableAgainIsCurrent opensUnlisted := by
  intro h
  have := (h toy lockedBesideA (.settled (seen (readA ++ changedInside) [])) _ [d, c] rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).1
  revert this
  decide +kernel

def watcherToday : Watcher := { asKnown := asKnownInPlace }

theorem wrong_watcher_today_breaks_moves_unlistable : ¬ MovesUnlistable watcherToday := by
  intro h
  have := h toy knownFolder (.settled (movedLocked [[d], [e]])) (movedLocked [[d], [e]]) [d] [e] [c]
    (file 4 1 oneTask).stat rfl (possible (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

def startsEmpty : Watcher := { startsFromSaved := false }

theorem wrong_starting_from_an_empty_table_breaks_moves_unlistable : ¬ MovesUnlistable startsEmpty := by
  intro h
  have := h toy knownFolder (.started (movedLocked [])) (movedLocked []) [d] [e] [c]
    (file 4 1 oneTask).stat rfl (possible (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

def movesWhen (asked : StrataWatch.Batch → Path → Bool) : Watcher :=
  { asKnown := fun known x => x.seen ++ (x.barriers.filter (fun r =>
      x.batch.touched.isEmpty || named x.batch r || (cameFrom known x r).any (fun o =>
        o == r || asked x.batch o))).flatMap (behind known x) }

def movesOnlyIfNamed : Watcher := movesWhen (fun b o => b.touched.contains o)

theorem wrong_moving_only_a_folder_named_itself_breaks_moves_unlistable :
    ¬ MovesUnlistable movesOnlyIfNamed := by
  intro h
  have := h toy knownDeep (.settled (deepSplit [[d]])) (deepSplit [[d]]) [d, l] [e, l] [c]
    (file 4 1 oneTask).stat rfl (possibleAtE (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

def staysAtThePath : Watcher :=
  { asKnown := fun known x => x.seen ++ x.barriers.flatMap (fun r =>
      behindFrom known x r (((find x.disk r).bind (fun m => folderAt known m.ino)).or (some r))) }

theorem wrong_new_folder_takes_the_notes_at_its_path_breaks_moves_unlistable :
    ¬ MovesUnlistable staysAtThePath := by
  intro h
  have := h toy knownInners (.settled (seen innerReplaced [[d], [e]] [[d, l]]))
    (seen innerReplaced [[d], [e]] [[d, l]]) [e, l] [d, l] [b] (file 2 1 plain).stat rfl
    (possible (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

def movesOnlyIfNamedAbove : Watcher := movesWhen named

theorem wrong_moving_only_if_the_old_path_is_named_breaks_loses_nothing :
    ¬ LosesNothing movesOnlyIfNamedAbove := by
  intro h
  have := h toy knownDeep (deepSplit [[d, b]]) [d, l] [e, l] [c] (file 4 1 oneTask).stat
    (possibleAtE (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_watcher_today_breaks_stays_sound : ¬ StaysSound watcherToday := by
  intro h
  have := (h toy knownDeep (.settled (seen insideOut [[d], [l]] [[d], [l]]))
    (seen insideOut [[d], [l]] [[d], [l]]) rfl (possible (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)).2.1
  revert this
  decide +kernel

def newLockedD : Disk := [([e], folder 3), ([e, c], file 4 1 oneTask), ([d], folder 9)]

theorem wrong_watcher_today_breaks_invents_nothing : ¬ InventsNothing watcherToday := by
  intro h
  obtain ⟨o, r, t, hu, hs, hp, hf⟩ := h toy knownFolder (.settled (seen newLockedD [[d], [e]] [[d]]))
    (seen newLockedD [[d], [e]] [[d]]) [d, c] (file 4 1 oneTask).stat rfl (possible (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hr : r = [d] := by
    simp only [unlistable, seen, Bool.and_eq_true, List.contains_iff_mem, List.mem_singleton] at hu
    exact hu.1
  subst hr
  cases hp
  have ho : o ++ [c] ∈ StrataWatch.keys knownFolder.table :=
    StrataWatch.mem_keys.2 ⟨_, StrataWatch.find_some_mem hf⟩
  have hk : StrataWatch.keys knownFolder.table = [[d], [d] ++ [c]] := by decide +kernel
  rw [hk, List.mem_cons, List.mem_singleton] at ho
  rcases ho with ho | ho
  · have hl := congrArg List.getLast? ho
    rw [List.getLast?_concat] at hl
    revert hl
    decide +kernel
  · rw [List.append_cancel_right ho] at hs
    revert hs
    decide +kernel

theorem wrong_watcher_today_breaks_moved_folder_keeps_notes :
    ¬ MovedFolderKeepsNotes correct watcherToday := by
  intro h
  have := (h toy [] (stepsOf watcherToday toy start onlyStart) (happenings onlyStart)
    ⟨.batch [⟨.renamed [d] [e] .dir false, some (folder 3).stat⟩, ⟨.removed [d, c] .file, none⟩] []
      [[e]], onlyE, 20⟩
    (.settled (movedLocked [[d], [e]])) (movedLocked [[d], [e]]) [d] [e] [c]
    (file 4 1 oneTask).stat oneTask toyLaws (by decide +kernel) (by decide +kernel) rfl
    (possible (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).1
  revert this
  decide +kernel

theorem wrong_starting_from_an_empty_table_breaks_moved_folder_keeps_notes :
    ¬ MovedFolderKeepsNotes correct startsEmpty := by
  intro h
  have := (h toy [scan inFolder 10] [] [] ⟨.startup [([e], (folder 3).stat)] [[e]], onlyE, 20⟩
    (.started (movedLocked [])) (movedLocked []) [d] [e] [c] (file 4 1 oneTask).stat oneTask toyLaws
    (by decide +kernel) (by decide +kernel) rfl (possible (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).1
  revert this
  decide +kernel

theorem wrong_following_the_disk_breaks_index_follows_vault :
    ¬ IndexFollowsVault { followsDisk := true } {} := by
  intro h
  have := h toy [] [scan readA 10, late [.removed [a] .file] [] recreatedA 20] (tick [] 40)
    (happenings leftoverRow) toyLaws (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) [a]
  revert this
  decide +kernel

theorem wrong_updating_one_link_breaks_index_follows_vault :
    ¬ IndexFollowsVault { ownLinks := false } {} := by
  intro h
  have := h toy [] linkedBefore (tick linked2 20) (happenings linkedWrite) toyLaws (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) [b]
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
