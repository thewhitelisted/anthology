import AnthologyWatch.RunSpec
import AnthologyWatch.Describe
import AnthologyWatch.RunDescribe
import AnthologyWatch.Lemmas
import AnthologyWatch.RunLemmas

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

theorem widen_adds_the_stale_links_of_doubted_inodes : WidenAddsStaleDoubtedLinks (widen fixed) := by
  intro w d b
  refine ⟨by simp [widen, fixed], fun x => ?_⟩
  simp only [widen, fixed, List.mem_append, List.mem_filter, ite_true, Bool.false_or]
  constructor
  · rintro (hx | ⟨hx, hs⟩)
    · exact Or.inl hx
    · right
      simp only [watchedLinks, List.mem_flatMap, holders, keys, List.mem_map, List.mem_filter] at hx
      obtain ⟨i, hi, ⟨y, m⟩, ⟨hm, he⟩, rfl⟩ := hx
      simp only [beq_iff_eq] at he
      subst he
      exact ⟨⟨m, hm, hi⟩, by simpa [stale] using hs⟩
  · rintro (hx | ⟨⟨m, hm, hi⟩, hs⟩)
    · exact Or.inl hx
    · right
      refine ⟨?_, by simpa [stale] using hs⟩
      simp only [watchedLinks, List.mem_flatMap, holders, keys, List.mem_map, List.mem_filter]
      exact ⟨m.ino, hi, (x, m), ⟨hm, by simp⟩, rfl⟩

theorem a_batch_reads_only_reported_paths_and_stale_doubted_links : SettleIsBounded settle := by
  intro w d b
  refine ⟨widen fixed w d b, rfl, fun h => ?_, fun x hx => ?_⟩
  · simp only [(widen_adds_the_stale_links_of_doubted_inodes w d b).1, h, Bool.false_eq_true, ite_false,
      List.append_nil]
  · exact ((widen_adds_the_stale_links_of_doubted_inodes w d b).2 x).1 hx

theorem only_inodes_missing_links_are_doubted : DoubtsOnlyMissingLinks settle := sorry

theorem fixpoint_stops_when_nothing_grows : FixpointStopsWhenNothingGrows fixpoint := sorry

theorem fuel_suffices_to_reach_the_fixpoint : FuelSuffices fuel := sorry

theorem properAncestors_are_the_folders_above : ProperAncestorsAreTheFoldersAbove properAncestors := sorry

theorem seeds_are_the_seeded_paths : SeedsAreTheSeeded seeds := sorry

theorem isKind_reads_the_kind : IsKindReadsTheKind isKind := by
  intro k m
  cases m <;> simp [isKind]

theorem strictUnder_is_strictly_below : StrictUnderIsStrictlyBelow strictUnder := by
  intro a p
  simp only [strictUnder, Bool.and_eq_true, decide_eq_true_eq, List.isPrefixOf_iff_prefix, StrictlyBelow]
  constructor
  · rintro ⟨hl, s, rfl⟩
    refine ⟨s, ?_, rfl⟩
    rintro rfl
    simp at hl
  · rintro ⟨s, hs, rfl⟩
    refine ⟨?_, s, rfl⟩
    simp only [List.length_append]
    exact Nat.lt_add_of_pos_right (List.length_pos_iff.2 hs)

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

theorem holders_are_the_paths_of_an_inode : HoldersAreThePathsOfAnInode holders := by
  intro t i
  refine ⟨by simp [holders, keys], fun p => ?_⟩
  simp [holders, keys]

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

theorem stampAll_stamps_the_inodes : StampAllStampsTheInodes stampAll := by
  intro t inos c
  refine ⟨?_, fun x => find_stampAll⟩
  simp [stampAll_as_map]

theorem parentIsFolder_reads_the_parent : ParentIsFolderReadsTheParent parentIsFolder := by
  intro d p
  simp only [parentIsFolder, Bool.or_eq_true, beq_iff_eq]
  rw [isKind_reads_the_kind]

theorem emptyFolder_has_nothing_below : EmptyFolderHasNothingBelow emptyFolder := by
  intro d p
  unfold emptyFolder
  rw [Bool.and_eq_true, isKind_reads_the_kind, Bool.not_eq_true', List.any_eq_false]
  apply and_congr Iff.rfl
  constructor
  · intro hb e he hs
    exact hb e.1 (List.mem_map_of_mem he) ((strictUnder_is_strictly_below p e.1).2 hs)
  · intro hb x hx h
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact hb e he ((strictUnder_is_strictly_below _ _).1 h)

theorem writeWorks_like_the_disk : WriteWorksLikeTheDisk writeWorks := by
  intro d p m
  have hk : isKind .dir (find d p) = false ↔ ∀ n, find d p = some n → n.kind ≠ .dir := by
    rw [Bool.eq_false_iff, Ne, isKind_reads_the_kind]
    constructor
    · intro h n hn hd
      exact h ⟨n, hn, hd⟩
    · rintro h ⟨n, hn, hd⟩
      exact h n hn hd
  unfold writeWorks
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.isEmpty_eq_false_iff, hk]
  constructor
  · rintro ⟨⟨⟨⟨hp, hf⟩, hn⟩, hm⟩, hi⟩
    exact ⟨hp, hf, hn, hm, hi⟩
  · rintro ⟨hp, hf, hn, hm, hi⟩
    exact ⟨⟨⟨⟨hp, hf⟩, hn⟩, hm⟩, hi⟩

theorem newInode_is_fresh_or_in_place : NewInodeIsFreshOrInPlace newInode := by
  intro d p m
  simp [newInode]

theorem renameWorks_like_the_disk : RenameWorksLikeTheDisk renameWorks := sorry

theorem writeOn_writes_every_link : WriteOnWritesEveryLink writeOn := by
  intro t p m c
  have hg : (fun e : Path × Meta => if e.2.ino == m.ino then (e.1, { m with cstamp := c m.ino }) else e) =
      (fun e => (e.1, if e.2.ino = m.ino then { m with cstamp := c m.ino } else e.2)) := by
    funext e
    by_cases h : e.2.ino = m.ino <;> simp [h]
  have hA : ∀ x, x ≠ p → find (stampAll ((t.filter (fun e => e.1 != p)).map
      (fun e => if e.2.ino == m.ino then (e.1, { m with cstamp := c m.ino }) else e))
      (((find t p).map (·.ino)).toList.filter (· != m.ino)) c) x =
      (find t x).map (fun n => if n.ino = m.ino then { m with cstamp := c m.ino }
        else if inoAt t p = some n.ino then { n with cstamp := c n.ino } else n) := by
    intro x hx
    rw [find_stampAll, hg, find_map_meta (g := fun n => if n.ino = m.ino then { m with cstamp := c m.ino } else n),
      find_filter_ne hx, Option.map_map]
    congr 1
    funext n
    by_cases hn : n.ino = m.ino
    · simp [hn]
    · have key : ∀ o : Option Meta, (if n.ino ∈ (o.map (·.ino)).toList.filter (· != m.ino) then
          { n with cstamp := c n.ino } else n) =
          (if o.map (·.ino) = some n.ino then { n with cstamp := c n.ino } else n) := by
        intro o
        cases o with
        | none => simp
        | some k =>
          by_cases hk : k.ino = n.ino
          · simp [hk, hn]
          · simp [hk, Ne.symm hk]
      simp only [Function.comp, hn, ite_false, inoAt]
      exact key (find t p)
  have hnone : find (stampAll ((t.filter (fun e => e.1 != p)).map
      (fun e => if e.2.ino == m.ino then (e.1, { m with cstamp := c m.ino }) else e))
      (((find t p).map (·.ino)).toList.filter (· != m.ino)) c) p = none := by
    rw [find_stampAll, hg, find_map_meta (g := fun n => if n.ino = m.ino then { m with cstamp := c m.ino } else n),
      find_filter_key (g := fun q => q != p)]
    simp
  refine ⟨?_, fun x hx => ?_⟩
  · simp only [writeOn]
    rw [find_append, hnone]
    simp [find_cons]
  · simp only [writeOn]
    rw [find_append, hA x hx]
    have hq : find [(p, { m with cstamp := c m.ino })] x = none := by
      rw [find_cons, ite_eq_right (Ne.symm hx)]
      rfl
    rw [hq]
    cases find t x <;> rfl

theorem renameOn_moves_the_tree : RenameOnMovesTheTree renameOn := sorry

theorem removeOn_removes_the_tree : RemoveOnRemovesTheTree removeOn := by
  intro t p c x
  simp only [removeOn, find_stampAll]
  rw [find_filter_key (g := fun q => !below p q)]
  constructor
  · intro h
    simp [h]
  · intro h
    simp only [h, Bool.not_false, ite_true]
    congr 1
    funext n
    have hc : n.ino ∈ (t.filter (fun e => below p e.1)).map (fun x => x.2.ino) ↔
        (t.any fun e => below p e.1 && e.2.ino == n.ino) = true := by
      simp only [List.mem_map, List.mem_filter, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact ⟨fun ⟨e, ⟨he, hb⟩, hi⟩ => ⟨e, he, hb, hi⟩, fun ⟨e, he, hb, hi⟩ => ⟨e, ⟨he, hb⟩, hi⟩⟩
    by_cases h1 : (t.any fun e => below p e.1 && e.2.ino == n.ino) = true
    · rw [ite_eq_left (hc.2 h1), ite_eq_left h1]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h1 (hc.1 h))),
        ite_eq_right_of_eq_false _ _ (eq_false h1)]

theorem applyWrite_writes_when_it_works : ApplyWriteWritesWhenItWorks applyWrite := fun _ _ _ => rfl

theorem applyOwn_follows_the_disk : ApplyOwnFollowsTheDisk applyOwn := by
  refine ⟨fun _ _ _ _ => rfl, fun d src dst c => ?_, fun d p c => ?_, fun _ _ _ => rfl⟩
  · simp only [applyOwn]
    cases hw : renameWorks d src dst <;> simp only [Bool.not_false, Bool.not_true, ite_true, ite_false,
      Bool.false_eq_true]
    cases find d src <;> simp only [Option.map_none, Option.map_some]
    split <;> next h => simp_all
  · simp only [applyOwn]

theorem ownInos_are_the_touched_inodes : OwnInosAreTheTouchedInodes ownInos := by
  intro sh i
  refine ⟨fun p m => by simp [ownInos], fun src dst => ?_, fun p => ?_, fun ws => by simp [ownInos]⟩ <;>
    simp only [ownInos, List.mem_map, List.mem_filter, Bool.or_eq_true, Prod.exists] <;>
    exact ⟨fun ⟨a, b, ⟨h1, h2⟩, h3⟩ => ⟨a, b, h1, h3, h2⟩, fun ⟨a, b, h1, h3, h2⟩ => ⟨a, b, ⟨h1, h2⟩, h3⟩⟩

theorem stepWith_follows_the_moment : StepWithFollowsTheMoment stepWith := by
  intro S R s
  refine ⟨fun _ => rfl, fun _ _ _ => rfl, fun op c look r t h => ?_, fun op c look r h => ?_⟩ <;>
    simp [stepWith, h]

theorem sameMeta_compares_inodes : SameMetaComparesInodes sameMeta := by
  intro v o n
  simp only [sameMeta]
  cases v.kindIdentity <;> simp

theorem inosOf_lists_every_inode : InosOfListsEveryInode inosOf := fun _ => rfl

theorem freeAt_is_an_empty_spot : FreeAtIsAnEmptySpot freeAt := by
  intro d p
  simp [freeAt, Option.isNone_iff_eq_none, and_assoc]

theorem metaOf_reads_a_link : MetaOfReadsALink metaOf := by
  intro d i m
  unfold metaOf
  cases h : d.find? (fun e => e.2.ino == i) with
  | some e =>
    left
    exact ⟨e, List.mem_of_find?_eq_some h, by simpa using List.find?_some h, rfl⟩
  | none =>
    right
    refine ⟨fun e he hi => ?_, rfl⟩
    have := List.find?_eq_none.1 h e he
    simp [hi] at this

theorem countIn_counts_the_file_links : CountInCountsTheFileLinks countIn := by
  intro t i
  simp [countIn, List.countP_eq_length_filter]

theorem onDisk_replaces_the_entries : OnDiskReplacesTheEntries onDisk := fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

theorem applyOp_changes_the_disk : ApplyOpChangesTheDisk applyOp := sorry

theorem moment_world_is_the_disk_after : MomentWorldIsTheDiskAfter Moment.world := by
  refine ⟨fun d op look r w h => ?_, fun d op look r h => ?_, fun _ _ => rfl, fun d op c look r t h => ?_,
    fun d op c look r h => ?_⟩ <;> simp [Moment.world, h]

theorem worlds_list_every_disk : WorldsListEveryDisk worlds := fun _ => ⟨rfl, fun _ _ => rfl⟩

theorem runWith_takes_the_moments_in_order : RunWithTakesTheMomentsInOrder runWith :=
  fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩

end AnthologyWatch
