import StrataIndex.Witnesses

namespace StrataIndex.Examples

open StrataWatch (Path Meta)

def sqliteToday : Config := { linkChoice := .firstRow, relink := .unresolvedOnly }

theorem wrong_sqlite_today_breaks_tracks_vault_on_case_rename : ¬ TracksVault sqliteToday := by
  intro h
  have := h toy caseRenameNewFirst afterCaseRename toyLaws (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) [s]
  revert this
  decide +kernel

theorem wrong_name_only_as_empty_note_breaks_tracks_vault :
    ¬ TracksVault { nameOnlyAsEmpty := true } := by
  intro h
  have := h toy [scan evictedA, event (.changed [a] .file) downloadedA] downloadedA toyLaws
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) [a]
  revert this
  decide +kernel

theorem wrong_ignore_file_is_just_hidden_breaks_tracks_disk_alone :
    ¬ TracksDiskAlone { ignoreWidens := false } := by
  intro h
  have := h toy ignoreEdited ignoresC toyLaws (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) [d, c]
  revert this
  decide +kernel

theorem wrong_rescan_only_its_events_breaks_tracks_disk_alone :
    ¬ TracksDiskAlone { rescanIsPass := false } := by
  intro h
  have := h toy missedEdit editedA toyLaws (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) [a]
  revert this
  decide +kernel

theorem wrong_lowest_id_breaks_arrival_order_free :
    ¬ ArrivalOrderFree { linkChoice := .firstRow } := by
  intro h
  have := h toy lowerThenUpper upperThenLower spellingsBoth toyLaws (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) [s]
  revert this
  decide +kernel

theorem wrong_lowest_id_breaks_walk_order_free :
    ¬ WalkOrderFree (rebuildWith { linkChoice := .firstRow }) := by
  intro h
  have := h toy [] spellingsBoth spellingsBoth.reverse toyLaws (by decide +kernel)
    spellingsBoth.reverse_perm.symm [s]
  revert this
  decide +kernel

theorem wrong_sqlite_today_breaks_links_match_rows : ¬ LinksMatchRows sqliteToday := by
  intro h
  have := h toy caseRenameNewFirst [s]
    ⟨[s], some (⟨3, .file, 1, 0⟩, toLowerA), false, toyParse toLowerA, [([a], none)]⟩ toyLaws
    (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_adopting_only_unresolved_links_breaks_links_match_rows :
    ¬ LinksMatchRows { relink := .unresolvedOnly } := by
  intro h
  have := h toy exactAdded [s]
    ⟨[s], some (⟨3, .file, 1, 0⟩, toA), false, toyParse toA, [([A], some [a])]⟩ toyLaws
    (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_clearing_links_of_removed_files_breaks_links_match_rows :
    ¬ LinksMatchRows { relink := .unresolvedOnly } := by
  intro h
  have := h toy exactRemoved [s]
    ⟨[s], some (⟨3, .file, 1, 0⟩, toA), false, toyParse toA, [([A], none)]⟩ toyLaws
    (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_trusting_removed_breaks_reported_paths :
    ¬ ReportedPathsFollowDisk { trustRemoved := true } := by
  intro h
  obtain ⟨r, hr, _⟩ := h toy [scan readA] (.batch [.removed [a] .file] []) recreatedA [a]
    (file 2 5 twoTasks 5) toyLaws (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have hn : (run { trustRemoved := true } toy
      ([scan readA] ++ [⟨.batch [.removed [a] .file] [], some recreatedA⟩])).rowAt [a] = none := by
    decide +kernel
  rw [hn] at hr
  cases hr

theorem wrong_online_only_is_deleted_breaks_reported_paths :
    ¬ ReportedPathsFollowDisk { datalessIsGone := true } := by
  intro h
  obtain ⟨r, hr, _⟩ := h toy [scan readA] .startup evictedA [a] (evicted 1 1 twoTasks) toyLaws
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have hn : (run { datalessIsGone := true } toy
      ([scan readA] ++ [⟨.startup, some evictedA⟩])).rowAt [a] = none := by
    decide +kernel
  rw [hn] at hr
  cases hr

theorem wrong_exact_rescan_root_breaks_reported_paths :
    ¬ ReportedPathsFollowDisk { rescanFolds := false } := by
  intro h
  obtain ⟨r, hr, _, hread⟩ := h toy [scan beforeRescan]
    (.batch [] [[D]]) rescannedD [d, c] (file 4 2 twoTasks 1) toyLaws (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hc : ((run { rescanFolds := false } toy
      ([scan beforeRescan] ++
        [⟨.batch [] [[D]], some rescannedD⟩])).rowAt [d, c]).bind (·.read) =
      some (⟨4, .file, 1, 0⟩, oneTask) := by
    decide +kernel
  rw [hr, Option.bind_some, (hread rfl).1] at hc
  revert hc
  decide +kernel

theorem wrong_lstat_any_spelling_breaks_ineligible_leaves :
    ¬ IneligibleLeaves { exactSpelling := false } := by
  intro h
  have := h toy [scan beforeCaseRename] (.batch [.renamed [a] [A] .file false] []) afterCaseRename
    [a] toyLaws (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_skipping_ineligible_breaks_ineligible_leaves :
    ¬ IneligibleLeaves { dropIneligible := false } := by
  intro h
  have := h toy [scan readA] (.batch [.changed [a] .symlink] []) turnedSymlink [a] toyLaws
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_indexing_symlinks_breaks_only_eligible_rows :
    ¬ OnlyEligibleRows { checkKind := false } := by
  intro h
  obtain ⟨v, hv, he⟩ := h toy [scan linkedPair] [b]
    ⟨[b], some (⟨2, .symlink, 0, 0⟩, twoTasks), false, toyParse twoTasks, []⟩ toyLaws
    (by decide +kernel) (by decide +kernel)
  have hn : ∀ v ∈ views [scan linkedPair], eligible toy v [b] = false := by decide +kernel
  rw [hn v hv] at he
  cases he

theorem wrong_root_lost_is_empty_vault_breaks_root_lost_inert :
    ¬ RootLostInert { rootLostClears := true } := by
  intro h
  have := h toy [scan readA] ⟨.rootLost, none⟩ rfl
  revert this
  decide +kernel

theorem wrong_unreachable_root_is_empty_vault_breaks_root_lost_inert :
    ¬ RootLostInert { missingRootIsEmpty := true } := by
  intro h
  have := h toy [scan readA] rootGone rfl
  revert this
  decide +kernel

theorem wrong_skip_on_size_and_mtime_breaks_startup_is_rebuild :
    ¬ StartupIsRebuild { skip := .sameStamp } := by
  intro h
  have := h toy [scan readA] keptMtimeA toyLaws (by decide +kernel) (by decide +kernel) [a]
  revert this
  decide +kernel

theorem wrong_rereading_everything_breaks_reads_only_changed :
    ¬ ReadsOnlyChanged { skip := .never } := by
  intro h
  obtain ⟨_, _, v, hv, _, hne⟩ := ((h toy [scan readA] .startup readA toyLaws (by decide +kernel)).2
    [a]).1 (by decide +kernel)
  have he : lookup readA [a] = some (file 1 1 oneTask) := by decide +kernel
  rw [he] at hv
  cases hv
  revert hne
  decide +kernel

theorem wrong_reading_evicted_files_breaks_never_reads_online_only :
    ¬ NeverReadsOnlineOnly { readsDataless := true } := by
  intro h
  have := h toy [scan readA] .startup evictedA [a] (evicted 1 1 twoTasks) toyLaws
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

def readRow (p : Path) (ino : Nat) (n : Content) : FileRow :=
  ⟨p, some (⟨ino, .file, 1, 0⟩, n), false, toyParse n, []⟩

theorem wrong_rows_stay_with_the_path_breaks_evicted_rows_survive :
    ¬ EvictedRowsSurvive { carry := .pathOnly } := by
  intro h
  obtain ⟨r, hr, hread, _⟩ := h toy [scan readA] renamedTwice evictedC [a] [c]
    (readRow [a] 1 oneTask) ⟨1, .file, 1, 0⟩ oneTask toyLaws (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have hn : (run { carry := .pathOnly } toy ([scan readA] ++ renamedTwice)).rowAt [c] =
      some ⟨[c], none, true, .empty, []⟩ := by
    decide +kernel
  rw [hn] at hr
  cases hr
  cases hread

theorem wrong_dropping_before_locating_breaks_evicted_rows_survive :
    ¬ EvictedRowsSurvive { follow := .nothing } := by
  intro h
  obtain ⟨r, hr, hread, _⟩ := h toy [scan readA] renamedTwice evictedC [a] [c]
    (readRow [a] 1 oneTask) ⟨1, .file, 1, 0⟩ oneTask toyLaws (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have hn : (run { follow := .nothing } toy ([scan readA] ++ renamedTwice)).rowAt [c] =
      some ⟨[c], none, true, .empty, []⟩ := by
    decide +kernel
  rw [hn] at hr
  cases hr
  cases hread

theorem wrong_locating_one_hop_breaks_evicted_rows_survive :
    ¬ EvictedRowsSurvive { follow := .once } := by
  intro h
  obtain ⟨r, hr, hread, _⟩ := h toy [scan readThree] rotatedLater rotated [b] [c]
    (readRow [b] 2 twoTasks) ⟨2, .file, 1, 0⟩ twoTasks toyLaws (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have hn : (run { follow := .once } toy ([scan readThree] ++ rotatedLater)).rowAt [c] =
      some ⟨[c], none, true, .empty, []⟩ := by
    decide +kernel
  rw [hn] at hr
  cases hr
  cases hread

theorem wrong_inode_only_breaks_evicted_after_replace :
    ¬ EvictedAfterReplaceKeepsRows { carry := .inodeOnly } := by
  intro h
  obtain ⟨r, hr, hread, _⟩ := h toy [scan readA] .startup replacedA [a] (readRow [a] 1 oneTask)
    (evicted 7 2 twoTasks) ⟨1, .file, 1, 0⟩ oneTask toyLaws (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl (by decide +kernel)
    (by decide +kernel)
  have hn : (run { carry := .inodeOnly } toy
      ([scan readA] ++ [⟨.startup, some replacedA⟩])).rowAt [a] =
      some ⟨[a], none, true, .empty, []⟩ := by
    decide +kernel
  rw [hn] at hr
  cases hr
  cases hread

theorem wrong_name_only_as_empty_note_breaks_never_indexed :
    ¬ NeverIndexedIsNameOnly { nameOnlyAsEmpty := true } := by
  intro h
  have := h toy [] .startup evictedA [a] (evicted 1 1 twoTasks) toyLaws (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_rows_stay_with_the_path_breaks_never_indexed :
    ¬ NeverIndexedIsNameOnly { carry := .pathOnly } := by
  intro h
  have := h toy [scan readAB] .startup movedOntoA [a] (evicted 2 1 twoTasks 10) toyLaws
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_forgetting_removed_files_breaks_agenda_follows_index :
    ¬ AgendaFollowsIndex { feed := .presentOnly } := by
  intro h
  have := h toy [scan readA] [event (.removed [a] .file) []] ⟨2026, 12, 6⟩ toyLaws (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_feeding_every_touched_file_breaks_agenda_changes_exact :
    ¬ AgendaChangesExact { feed := .touched } := by
  intro h
  have := (((h toy [scan readA] (event (.changed [a] .file) readA) toyLaws (by decide +kernel)).2
    [a] [{ taskAt 0 1 with loc := ⟨toyPathId [a], 0⟩ }]).1 (by decide +kernel)).1
  revert this
  decide +kernel

def touchedA : Disk := [([a], file 1 1 oneTask 1)]

theorem wrong_rewriting_touched_files_breaks_writes_only_needed :
    ¬ WritesOnlyNeeded { rewriteTouched := true } := by
  intro h
  have := (h toy [scan readA] (event (.changed [a] .file) touchedA) toyLaws (by decide +kernel)).2
  revert this
  decide +kernel

theorem wrong_relinking_everything_breaks_writes_only_needed :
    ¬ WritesOnlyNeeded { relinkEverything := true } := by
  intro h
  have := (h toy [scan vault] (saved [b] savedB) toyLaws (by decide +kernel)).2
  revert this
  decide +kernel

theorem wrong_relinking_everything_breaks_one_file_update :
    ¬ OneFileUpdate { relinkEverything := true } := by
  intro h
  have hw := (h toy [scan vault] savedB [b] (readRow [b] 2 twoTasks) ⟨2, .file, 1, 0⟩ twoTasks
    (file 2 2 oneTask 2) toyLaws (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl).2.1
  have hl : (stepWith { relinkEverything := true } toy
      (run { relinkEverything := true } toy [scan vault]) (saved [b] savedB)).writes.length = 3 := by
    decide +kernel
  rcases hw with hw | ⟨w, hw, _⟩ <;> rw [hw] at hl <;> cases hl

theorem wrong_rewriting_touched_files_breaks_quiet_startup :
    ¬ QuietStartup { rewriteTouched := true } := by
  intro h
  have := h toy [scan readA] readA toyLaws (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_ignoring_ctime_breaks_watcher_keeps_index_caught_up :
    ¬ WatcherKeepsIndexCaughtUp (StrataWatch.normaliseWith { ctimeCounts := false }) := by
  intro h
  have hd : ∀ y ∈ [launch] ++ [eviction], StrataWatch.diskWF (stats y.disk) = true := by
    decide +kernel
  have := h toy [launch] eviction (fun y hy => ⟨hd y hy, by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> exact no_locate_is_sound _ _⟩) (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

def sameSecondA : Disk := [([a], file 1 1 twoTasks)]

theorem skipping_needs_stat_identifies_content :
    viewsOK toy [scan readA, scan sameSecondA] = true ∧ diskOK toy sameSecondA = true ∧
      caughtUp toy [scan readA, scan sameSecondA] sameSecondA = true ∧
      nothingOnlineOnly sameSecondA = true ∧
      statIdentifiesContent (views [scan readA, scan sameSecondA]) = false ∧
      (run correct toy [scan readA, scan sameSecondA]).contentAt [a] = some oneTask ∧
      (rebuild toy [] sameSecondA).contentAt [a] = some twoTasks := by
  decide +kernel

def firstMatch : Env :=
  { toy with resolve := fun ps src l => ps.find? (fun p => toy.foldPath p == toy.linkKey src l) }

theorem tracking_needs_resolve_by_key :
    viewsOK firstMatch lowerThenUpper = true ∧ viewsOK firstMatch upperThenLower = true ∧
      caughtUp firstMatch lowerThenUpper spellingsBoth = true ∧
      caughtUp firstMatch upperThenLower spellingsBoth = true ∧
      ((run correct firstMatch lowerThenUpper).rowAt [s]).map (·.links) = some [([A], some [a])] ∧
      ((run correct firstMatch upperThenLower).rowAt [s]).map (·.links) = some [([A], some [A])] := by
  decide +kernel

theorem first_match_breaks_the_laws : ¬ Laws firstMatch := by
  intro h
  have := h.resolve_by_key [[a], [A]] [[A], [a]] [s] [A] (by
    intro p _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact Or.comm)
  revert this
  decide +kernel

end StrataIndex.Examples
