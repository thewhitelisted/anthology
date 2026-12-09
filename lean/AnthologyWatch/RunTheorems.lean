import AnthologyWatch.RunSpec
import AnthologyWatch.Describe
import AnthologyWatch.RunDescribe
import AnthologyWatch.Lemmas

set_option warn.sorry false

namespace AnthologyWatch

theorem table_matches_the_disk_once_every_report_has_arrived : Converges settle record := sorry

theorem own_operations_record_only_what_anthology_did : OwnRecordsOnlyWhatAnthologyDid record := sorry

theorem own_operations_the_disk_does_not_show_are_not_recorded : OwnFailsLikeTheDisk record := by
  intro sh d op h
  simp [record, recordWith, recording, h]

theorem own_operations_alone_leave_nothing_to_report : OwnAloneIsQuiet record := sorry

theorem outside_changes_around_own_operations_are_reported_by_the_next_rescan :
    OwnLeavesOutsideChanges record := sorry

theorem the_next_rescan_reports_only_outside_changes : OwnReportsOnlyOutsideChanges record := sorry

theorem own_operations_leave_other_entries_alone : OwnLeavesOthersAlone record := sorry

theorem a_batch_of_own_writes_is_recorded_as_one_after_another : BatchIsOneAfterAnother record := sorry

theorem a_batch_of_own_writes_lists_each_folder_once : ListsEachFolderOnce record batchFolders := sorry

theorem a_batch_grows_only_by_a_vault_report_and_doubted_links : WidenIsBounded (widen fixed) := by
  intro w d b
  refine ⟨fun h => by simpa [widen, fixed] using h, fun x hx => ?_⟩
  simp only [widen, fixed, List.mem_append, List.mem_filter, ite_true] at hx
  rcases hx with hx | ⟨hx, hs⟩
  · exact Or.inl hx
  · right
    simp only [watchedLinks, List.mem_flatMap, holders, keys, List.mem_map, List.mem_filter] at hx
    obtain ⟨i, hi, ⟨y, m⟩, ⟨hm, he⟩, rfl⟩ := hx
    simp only [beq_iff_eq] at he
    subst he
    refine ⟨⟨m, hm, hi⟩, ?_⟩
    simpa [stale] using hs

theorem only_inodes_missing_links_are_doubted : DoubtsOnlyMissingLinks settle := sorry

theorem fixpoint_stops_when_nothing_grows : FixpointStopsWhenNothingGrows fixpoint := sorry

theorem fuel_bounds_the_scope : FuelBoundsTheScope fuel := sorry

theorem isKind_reads_the_kind : IsKindReadsTheKind isKind := by
  intro k m
  cases m <;> simp [isKind]

theorem strictUnder_is_strictly_below : StrictUnderIsStrictlyBelow strictUnder := sorry

theorem foldedUnder_in_any_spelling : FoldedUnderInAnySpelling foldedUnder := sorry

theorem walkUnder_follows_the_setting : WalkUnderFollowsTheSetting walkUnder := sorry

theorem maximalTouched_is_outermost : MaximalTouchedIsOutermost maximalTouched := sorry

theorem walkRoots_follow_the_setting : WalkRootsFollowTheSetting walkRoots := sorry

theorem seeded_is_what_the_batch_names : SeededIsWhatTheBatchNames seeded := sorry

theorem sameObject_compares_inodes : SameObjectComparesInodes sameObject := by
  intro v a b
  cases a <;> cases b <;> simp only [sameObject, sameMeta] <;> cases v.kindIdentity <;> simp

theorem grow_adds_what_the_rules_name : GrowAddsWhatTheRulesName grow := sorry

theorem scope_is_the_grown_seeds : ScopeIsTheGrownSeeds scope := sorry

theorem correct_is_the_watcher : CorrectIsTheWatcher correct := by
  simp [CorrectIsTheWatcher, correct]

theorem below_is_a_prefix : BelowIsAPrefix below := by
  intro p x
  rw [below, List.isPrefixOf_iff_prefix]
  exact ⟨fun ⟨s, hs⟩ => ⟨s, hs.symm⟩, fun ⟨s, hs⟩ => ⟨s, hs.symm⟩⟩

theorem folderOf_drops_the_name : FolderOfDropsTheName folderOf :=
  ⟨rfl, fun p n => by simp [folderOf]⟩

theorem moveUnder_swaps_the_prefix : MoveUnderSwapsThePrefix moveUnder := by
  intro src dst s
  simp [moveUnder]

theorem holders_are_the_paths_of_an_inode : HoldersAreThePathsOfAnInode holders := sorry

theorem nlink_counts_every_link : NlinkCountsEveryLink nlink := by
  intro w i
  simp [nlink, holders, keys]

theorem comparable_forgets_folder_stamps : ComparableForgetsFolderStamps comparable := by
  intro m
  by_cases h : m.kind = .dir <;> simp [comparable, h]

theorem comparableTable_compares_every_entry : ComparableTableComparesEveryEntry comparableTable := by
  intro t p
  induction t with
  | nil => rfl
  | cons e es ih =>
    simp only [comparableTable, List.map_cons] at ih ⊢
    rw [find_cons, find_cons, ih]
    split <;> simp

theorem recordable_is_what_the_disk_shows : RecordableIsWhatTheDiskShows recordable := by
  refine ⟨fun d p m => ?_, fun d src dst => ?_, fun _ _ => rfl, fun d ws => ?_⟩
  · simp [recordable, Option.isSome_iff_exists]
  · simp [recordable, Option.isSome_iff_exists]
  · simp [recordable, Option.isSome_iff_exists]

theorem applyOwn_follows_the_disk : ApplyOwnFollowsTheDisk applyOwn := sorry

theorem moment_world_is_the_disk_after : MomentWorldIsTheDiskAfter Moment.world := sorry

theorem worlds_list_every_disk : WorldsListEveryDisk worlds := fun _ => ⟨rfl, fun _ _ => rfl⟩

theorem runWith_takes_the_moments_in_order : RunWithTakesTheMomentsInOrder runWith :=
  fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩

end AnthologyWatch
