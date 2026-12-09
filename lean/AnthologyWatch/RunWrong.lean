import AnthologyWatch.RunWitnesses
import AnthologyWatch.Describe
import AnthologyWatch.RunDescribe

namespace AnthologyWatch.Examples

theorem wrong_current_watcher_breaks_converges : ¬ Converges current record := by
  intro h
  have := h (world topNote) shortLink shortLink_worlds_ok (by decide) (by decide) [a]
  revert this
  decide

theorem wrong_no_root_rescan_breaks_converges : ¬ Converges noRootRescan record := by
  intro h
  have := h (world topNote) shortLink shortLink_worlds_ok (by decide) (by decide) [a]
  revert this
  decide

theorem wrong_no_doubt_breaks_converges_across_split_batches : ¬ Converges noDoubt record := by
  intro h
  have := h (world inFolder) renamedDuringBatch renamedDuringBatch_worlds_ok (by decide) (by decide)
    [d, a]
  revert this
  decide

theorem wrong_current_watcher_breaks_converges_across_split_batches : ¬ Converges current record := by
  intro h
  have := h (world inFolder) renamedDuringBatch renamedDuringBatch_worlds_ok (by decide) (by decide)
    [d, a]
  revert this
  decide

def stepDoubtingNothing (s : WatchState × World) (m : Moment) : WatchState × World :=
  match m with
  | .own op c _ =>
    match applyOwn op s.2.fs.entries c with
    | some t => ({ s.1 with table := record s.1.table t op }, m.world s.2)
    | none => s
  | _ => stepWith settle record s m

theorem wrong_own_operations_doubting_nothing_leave_a_link_stale :
    let s := displacedRun.foldl stepDoubtingNothing (settle ⟨[], []⟩ (world nestedBefore) wholeVault,
      world nestedBefore)
    sameRows s.1.table (view s.2.fs.entries) = false := by
  decide

def diskMetadata : Recorder := recordWith { knownContent := false }
def oldStatus : Recorder := recordWith { diskStatus := false }
def oneLinkOnly : Recorder := recordWith { otherLinks := false }
def everyStatusFromDisk : Recorder := recordWith { restampsAll := true }
def lastWriteWins : Recorder := recordWith { everyWrite := false }
def writtenFoldersOnly : Recorder := recordWith { linkFolders := false }
def uncheckedDisk : Recorder := recordWith { checksDisk := false }

theorem wrong_unchecked_disk_breaks_converges : ¬ Converges settle uncheckedDisk := by
  intro h
  have := h (world linkPair) sameInodeRun sameInodeRun_worlds_ok (by decide) (by decide) [a]
  revert this
  decide

theorem wrong_disk_metadata_breaks_records_only_what_anthology_did :
    ¬ OwnRecordsOnlyWhatAnthologyDid diskMetadata := by
  intro h
  have := h knownA [([a], file 10 2)] [([a], file 10 9)] writeA [a] (by decide) (by decide)
  revert this
  decide

theorem wrong_unchecked_disk_breaks_fails_like_the_disk : ¬ OwnFailsLikeTheDisk uncheckedDisk := by
  intro h
  have := h linkPair linkPair renameA (by decide)
  revert this
  decide

theorem wrong_disk_metadata_breaks_outside_changes_are_reported :
    ¬ OwnLeavesOutsideChanges diskMetadata := by
  intro h
  have := h knownA knownA editedA [([b], file 10 1 5)] [([b], file 10 9 5)] [([b], file 10 9 5)]
    renameA (stamps 5) [b] (by decide) (by decide) (by decide) (by decide) (fun _ => rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  revert this
  decide

theorem wrong_old_status_breaks_reports_only_outside_changes :
    ¬ OwnReportsOnlyOutsideChanges oldStatus := by
  intro h
  obtain ⟨x, _, hs⟩ := h knownA knownA knownA [([b], file 10 1 5)] [([b], file 10 1 5)]
    [([b], file 10 1 5)] renameA (stamps 5) (.changed [b] .file) (by decide) (by decide)
    (by decide) (by decide) (fun _ => rfl) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  rcases hs with hs | hs <;> simp [sameAt] at hs

theorem wrong_old_status_breaks_own_operations_are_quiet : ¬ OwnAloneIsQuiet oldStatus := by
  intro h
  have := h knownA knownA [([b], file 10 1 7)] renameA (stamps 7) (by decide) (by decide)
    (fun _ => rfl) (by decide) (by decide) (by decide) [b]
  revert this
  decide

theorem wrong_one_link_only_breaks_own_operations_are_quiet : ¬ OwnAloneIsQuiet oneLinkOnly := by
  intro h
  have := h linkPair linkPair [([b], file 10 2 3), ([a], file 10 2 3)] writeA (stamps 3)
    (by decide) (by decide) (fun _ => rfl) (by decide) (by decide) (by decide) [b]
  revert this
  decide

theorem wrong_every_status_from_disk_breaks_others_alone :
    ¬ OwnLeavesOthersAlone everyStatusFromDisk := by
  intro h
  have := h twoFiles twoFilesTouched writeA [b] (by decide)
  revert this
  decide

theorem wrong_last_write_wins_breaks_one_after_another : ¬ BatchIsOneAfterAnother lastWriteWins := by
  intro h
  have := h linkPair [([b], file 10 2 7), ([a], file 11 3 7)] twice (by decide) [b]
  revert this
  decide

theorem wrong_written_folders_only_breaks_one_after_another :
    ¬ BatchIsOneAfterAnother writtenFoldersOnly := by
  intro h
  have := h otherFolder [([d], dir 20), ([d, b], file 10 1 4), ([a], file 11 2 4)] intoFolder
    (by decide) [d, b]
  revert this
  decide

theorem wrong_a_listing_per_write_breaks_each_folder_once :
    ¬ ListsEachFolderOnce record (batchFoldersWith { listsOnce := false }) := by
  intro h
  have := (h [] oneFolder).1
  revert this
  decide

theorem wrong_every_folder_listed_breaks_each_folder_once :
    ¬ ListsEachFolderOnce record (fun sh ws => dedup ((keys sh ++ ws.map (·.1)).map folderOf)) := by
  intro h
  obtain ⟨x, hx, hf⟩ := (h apartFolder intoFolder).2.1 [d] (by decide)
  rcases hx with ⟨w, hw, he⟩ | ⟨m, hm, w, hw, hi⟩
  · simp only [intoFolder, List.mem_singleton] at hw
    subst hw
    subst he
    revert hf
    decide
  · simp only [intoFolder, List.mem_singleton] at hw
    subst hw
    simp only [apartFolder, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert hf hi <;> decide

theorem wrong_rescan_every_batch_breaks_widen_is_bounded :
    ¬ WidenIsBounded (widen { rescansEveryBatch := true }) := by
  intro h
  have := (h ⟨[], []⟩ (world []) (report [[a]])).1 (by decide)
  revert this
  decide

theorem wrong_read_every_doubted_link_breaks_widen_is_bounded :
    ¬ WidenIsBounded (widen { readsEveryDoubtedLink := true }) := by
  intro h
  rcases (h ⟨knownA, [10]⟩ (world knownA) (report [])).2 [a] (by decide) with hx | ⟨_, hs⟩
  · revert hx
    decide
  · exact hs rfl

theorem wrong_doubt_every_link_breaks_doubts_only_missing_links :
    ¬ DoubtsOnlyMissingLinks (settleWith { doubtsEveryLink := true }) := by
  intro h
  obtain ⟨_, _, _, _, hlt⟩ := h ⟨[], []⟩ (world topNote) wholeVault 10 (by decide)
  revert hlt
  decide

theorem wrong_below_the_other_way : ¬ BelowIsAPrefix (fun p x => x.isPrefixOf p) := by
  intro h
  have := (h [a] [a, b]).2 ⟨[b], rfl⟩
  revert this
  decide

theorem wrong_folder_of_keeps_the_name : ¬ FolderOfDropsTheName (fun p => p) := by
  intro h
  have := h.2 [a] b
  revert this
  decide

theorem wrong_move_under_keeps_the_prefix : ¬ MoveUnderSwapsThePrefix (fun _ dst x => dst ++ x) := by
  intro h
  have := h [a] [b] [c]
  revert this
  decide

theorem wrong_holders_only_the_first : ¬ HoldersAreThePathsOfAnInode (fun t i => (holders t i).take 1) := by
  intro h
  have := (h linkPair 10).1
  revert this
  decide

theorem wrong_nlink_without_outside_links :
    ¬ NlinkCountsEveryLink (fun w i => (holders w.fs.entries i).length) := by
  intro h
  have := h (world topNote outsideLink) 10
  revert this
  decide

theorem wrong_comparable_keeps_folder_stamps : ¬ ComparableForgetsFolderStamps (fun m => m) := by
  intro h
  have := ((h ⟨20, .dir, 5, 0⟩).2.2.2 rfl).1
  revert this
  decide

theorem wrong_comparable_table_keeps_folder_stamps : ¬ ComparableTableComparesEveryEntry (fun t => t) := by
  intro h
  have := h [([d], ⟨20, .dir, 5, 0⟩)] [d]
  revert this
  decide

theorem wrong_recordable_always : ¬ RecordableIsWhatTheDiskShows (fun _ _ => true) := by
  intro h
  have := ((h.2.1 linkPair [a] [b]).1 rfl).2
  revert this
  decide

def renameAnything (op : Own) (d : Table) (c : Nat → Nat) : Option Table :=
  match op with
  | .renamed _ _ => some d
  | _ => applyOwn op d c

theorem wrong_rename_of_a_missing_note_works : ¬ ApplyOwnFollowsTheDisk renameAnything := by
  intro h
  have := h.2.2.1 [] [a] [b] (stamps 1)
  revert this
  decide

theorem wrong_moment_world_stays : ¬ MomentWorldIsTheDiskAfter (fun d _ => d) := by
  intro h
  have := congrArg (fun w => w.fs.entries) (h.1 (world []) (world topNote) (report []))
  revert this
  decide

theorem wrong_worlds_only_the_first : ¬ WorldsListEveryDisk (fun d _ => [d]) := by
  intro h
  have := congrArg List.length ((h (world [])).2 (.handle wholeVault) [])
  revert this
  decide

theorem wrong_run_with_does_nothing : ¬ RunWithTakesTheMomentsInOrder (fun _ _ s _ => s) := by
  intro h
  have := congrArg (fun s => s.1.table)
    ((h settle record (⟨[], []⟩, world topNote)).2 (.handle wholeVault) [])
  revert this
  decide

def fixLate (f : List Path → List Path) : Nat → List Path → List Path
  | 0, s => s
  | n + 1, s => if (f s).length == s.length then f s else fixLate f n (f s)

theorem wrong_fixpoint_one_step_late : ¬ FixpointStopsWhenNothingGrows fixLate := by
  intro h
  obtain ⟨k, _, he, hj, _⟩ := h (fun s => s.map (fun p => 1 :: p)) 1 [[]]
  cases k with
  | zero =>
    revert he
    decide
  | succ k => exact hj 0 (Nat.succ_pos k) rfl

theorem wrong_fuel_counts_only_the_seeds : ¬ FuelBoundsTheScope (fun _ _ s => s.length) := by
  intro h
  have := h [] (noLocate [([a], file 10 1)]) []
  revert this
  decide

theorem wrong_nothing_is_every_kind :
    ¬ IsKindReadsTheKind (fun k m => m.all (fun x => decide (x.kind = k))) := by
  intro h
  obtain ⟨x, hx, _⟩ := (h .file none).1 rfl
  cases hx

theorem wrong_a_path_is_below_itself : ¬ StrictUnderIsStrictlyBelow (fun a p => a.isPrefixOf p) := by
  intro h
  obtain ⟨s, hs, he⟩ := (h [a] [a]).1 (by decide)
  simp at he
  exact hs he

def allOneName : Fs := ⟨[], none, fun _ => 0⟩

theorem wrong_spelling_counts_below_a_folder :
    ¬ FoldedUnderInAnySpelling (fun _ r p => r.isPrefixOf p) := by
  intro h
  have := (h allOneName [a] [b]).2 ⟨[b], [], rfl, rfl⟩
  revert this
  decide

theorem wrong_walks_fold_whatever_the_setting :
    ¬ WalkUnderFollowsTheSetting (fun _ fs r p => foldedUnder fs r p) := by
  intro h
  obtain ⟨q, s, he, hq⟩ := (h { foldWalks := false } allOneName [a] [b]).1 (by decide)
  simp at hq
  subst hq
  simp [a, b] at he

theorem wrong_nested_touched_paths_are_walked_too :
    ¬ MaximalTouchedIsOutermost (fun b => b.touched.filter wanted) := by
  intro h
  have := (h (touched [[a], [a, b]]) [a, b]).1 (by decide)
  exact this.2.2 ⟨[a], by simp [touched], by decide, [b], by simp, rfl⟩

theorem wrong_walk_roots_ignore_the_setting :
    ¬ WalkRootsFollowTheSetting (fun _ b => maximalTouched b) := by
  intro h
  have := (h { walkEvery := true } (touched [[a], [a, b]]) [a, b]).2
    ⟨by simp [touched], by decide, fun h => by cases h⟩
  revert this
  decide

theorem wrong_rescans_seed_nothing :
    ¬ SeededIsWhatTheBatchNames (fun v sh fs b x => seeded { v with rescanSeeds := false } sh fs b x) := by
  intro h
  have := (h correct knownA (noLocate []) ⟨[], [[]]⟩ [a]).2
    ⟨by decide, Or.inr (Or.inr ⟨Or.inr (by decide), Or.inl ⟨rfl, [], by simp, [], [a], rfl, by decide⟩⟩)⟩
  revert this
  decide

theorem wrong_nothing_is_the_same_object :
    ¬ SameObjectComparesInodes (fun _ x y => x.map (·.ino) == y.map (·.ino)) := by
  intro h
  obtain ⟨x, y, hx, _⟩ := (h correct none none).1 rfl
  cases hx

theorem wrong_grow_without_siblings :
    ¬ GrowAddsWhatTheRulesName (fun v sh fs s => grow { v with siblings := false } sh fs s) := by
  intro h
  have := ((h correct siblingShadow (noLocate siblingShadow) [[a]]).2 [b]).2
    ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, [a], by simp, file 10 1, Or.inl (by decide), Or.inl rfl, ([b], file 10 1),
        by simp [siblingShadow], rfl, rfl⟩))))⟩
  revert this
  decide

theorem wrong_scope_is_only_the_seeds :
    ¬ ScopeIsTheGrownSeeds (fun v sh fs b => seeds v sh fs b) := by
  intro h
  obtain ⟨k, _, hlen⟩ := h correct knownA (noLocate [([b], file 10 1 2)]) (touched [[b]])
  revert hlen
  decide

theorem wrong_ctime_does_not_count : ¬ CorrectIsTheWatcher { ctimeCounts := false } := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, hc, -⟩ := h
  cases hc

end AnthologyWatch.Examples
