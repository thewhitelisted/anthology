import AnthologyWatch.RunWitnesses
import AnthologyWatch.Describe
import AnthologyWatch.RunDescribe

namespace AnthologyWatch.Examples

theorem wrong_current_watcher_breaks_converges : ¬ Converges current record := by
  intro h
  have := h (world topNote) shortLink (worlds_ok _ _ (by decide)) (by decide) (by decide) (by decide) [a]
  revert this
  decide

theorem wrong_no_root_rescan_breaks_converges : ¬ Converges noRootRescan record := by
  intro h
  have := h (world topNote) shortLink (worlds_ok _ _ (by decide)) (by decide) (by decide) (by decide) [a]
  revert this
  decide

theorem wrong_no_doubt_breaks_converges_across_split_batches : ¬ Converges noDoubt record := by
  intro h
  have := h (world inFolder) renamedDuringBatch (worlds_ok _ _ (by decide)) (by decide) (by decide) (by decide) [d, a]
  revert this
  decide

theorem wrong_no_doubt_breaks_converges_with_a_backup_link : ¬ Converges noDoubt record := by
  intro h
  have := h (world topNote outsideLink) backupLinkedIn (worlds_ok _ _ (by decide)) (by decide) (by decide) (by decide) [a]
  revert this
  decide

theorem wrong_current_watcher_breaks_converges_across_split_batches : ¬ Converges current record := by
  intro h
  have := h (world inFolder) renamedDuringBatch (worlds_ok _ _ (by decide)) (by decide) (by decide) (by decide) [d, a]
  revert this
  decide

theorem no_settler_follows_an_unseen_change (S : Settler) (R : Recorder) :
    ¬ (SameTable (comparableTable (runWith S R (S ⟨[], []⟩ (world topNote outsideLink) wholeVault,
          world topNote outsideLink) (unseenRun 2)).1.table)
        (comparableTable (view (runWith S R (S ⟨[], []⟩ (world topNote outsideLink) wholeVault,
          world topNote outsideLink) (unseenRun 2)).2.fs.entries)) ∧
      SameTable (comparableTable (runWith S R (S ⟨[], []⟩ (world topNote outsideLink) wholeVault,
          world topNote outsideLink) (unseenRun 3)).1.table)
        (comparableTable (view (runWith S R (S ⟨[], []⟩ (world topNote outsideLink) wholeVault,
          world topNote outsideLink) (unseenRun 3)).2.fs.entries))) := by
  rintro ⟨h2, h3⟩
  have e2 := h2 [a]
  have e3 := h3 [a]
  simp only [runWith, unseenRun, List.foldl, stepWith] at e2 e3
  rw [e2] at e3
  revert e3
  decide

def stepWithoutDoubt (S : Settler) (R : Recorder) (s : WatchState × World) (m : Moment) : WatchState × World :=
  match m with
  | .own op c _ _ =>
    match applyOwn op s.2.fs.entries c with
    | some t => ({ s.1 with table := R s.1.table t op }, m.world s.2)
    | none => s
  | _ => stepWith S R s m

def ownInosSourceOnly (sh : Table) : Own → List Nat
  | .renamed src _ => (sh.filter (fun e => below src e.1)).map (·.2.ino)
  | op => ownInos sh op

def stepSourceOnly (S : Settler) (R : Recorder) (s : WatchState × World) (m : Moment) : WatchState × World :=
  match m with
  | .own op c _ _ =>
    match applyOwn op s.2.fs.entries c with
    | some t => (⟨R s.1.table t op, s.1.doubted ++ ownInosSourceOnly s.1.table op⟩, m.world s.2)
    | none => s
  | _ => stepWith S R s m

theorem wrong_own_renames_doubting_only_the_source_leave_a_link_stale :
    let s := renameOverAFlippedLink.foldl (stepSourceOnly settle record)
      (settle ⟨[], []⟩ (world flippedLinkBefore) wholeVault, world flippedLinkBefore)
    sameRows (comparableTable s.1.table) (comparableTable (view s.2.fs.entries)) = false := by
  decide

theorem wrong_own_renames_doubt_only_the_source : ¬ OwnInosAreTheTouchedInodes ownInosSourceOnly := by
  intro h
  have := ((h [([a], file 10 1), ([b], file 11 1)] 11).2.1 [a] [b]).2 ⟨([b], file 11 1), by simp, rfl, Or.inr rfl⟩
  revert this
  decide

theorem wrong_own_operations_doubting_nothing_leave_a_link_stale :
    let s := displacedRun.foldl (stepWithoutDoubt settle record) (settle ⟨[], []⟩ (world nestedBefore) wholeVault,
      world nestedBefore)
    sameRows (comparableTable s.1.table) (comparableTable (view s.2.fs.entries)) = false := by
  decide

def diskMetadata : Recorder := recordWith { knownContent := false }
def oldStatus : Recorder := recordWith { diskStatus := false }
def oneLinkOnly : Recorder := recordWith { otherLinks := false }
def everyStatusFromDisk : Recorder := recordWith { restampsAll := true }
def lastWriteWins : Recorder := recordWith { everyWrite := false }
def writtenFoldersOnly : Recorder := recordWith { linkFolders := false }
def uncheckedDisk : Recorder := recordWith { checksDisk := false }
def flagFromDisk : Recorder := recordWith { diskFlag := true }

theorem wrong_unchecked_disk_breaks_converges : ¬ Converges settle uncheckedDisk := by
  intro h
  have := h (world linkPair) sameInodeRun (worlds_ok _ _ (by decide)) (by decide) (by decide) (by decide) [a]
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
  have := h knownA knownA editedA [([b], file 10 1 11)] [([b], file 10 9 10)] [([b], file 10 9 10)]
    renameA (stamps 5) [b] (by decide) (by decide) (by decide) (by decide) (fun _ => rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  revert this
  decide

theorem wrong_old_status_breaks_reports_only_outside_changes :
    ¬ OwnReportsOnlyOutsideChanges oldStatus := by
  intro h
  obtain ⟨x, _, hs⟩ := h knownA knownA knownA [([b], file 10 1 11)] [([b], file 10 1 11)]
    [([b], file 10 1 11)] renameA (stamps 5) (.changed [b] .file) (by decide) (by decide)
    (by decide) (by decide) (fun _ => rfl) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  rcases hs with hs | hs <;> simp [sameAt] at hs

theorem wrong_old_status_breaks_own_operations_are_quiet : ¬ OwnAloneIsQuiet oldStatus := by
  intro h
  have := h knownA knownA [([b], file 10 1 15)] renameA (stamps 7) (by decide) (by decide)
    (fun _ => rfl) (by decide) (by decide) (by decide) [b]
  revert this
  decide

theorem wrong_one_link_only_breaks_own_operations_are_quiet : ¬ OwnAloneIsQuiet oneLinkOnly := by
  intro h
  have := h linkPair linkPair [([b], file 10 2 6), ([a], file 10 2 6)] writeA (stamps 3)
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

theorem wrong_rescan_every_batch_breaks_settle_is_bounded :
    ¬ SettleIsBounded (settleWith { rescansEveryBatch := true }) := by
  intro h
  obtain ⟨b', ht, hr, hx⟩ := h ⟨knownA, []⟩ (world editedA) (report [])
  have hnil : b'.touched = [] := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro y hy
    rcases hx y hy with hy | ⟨⟨m, -, hm⟩, -⟩
    · cases hy
    · cases hm
  have hb : b' = ⟨[], []⟩ := by
    rcases b' with ⟨t, r⟩
    simp only at hnil hr
    rw [hnil, hr (by decide)]
    rfl
  subst hb
  revert ht
  decide

theorem wrong_read_every_doubted_link_breaks_widen :
    ¬ WidenAddsStaleDoubtedLinks (widen { readsEveryDoubtedLink := true }) := by
  intro h
  rcases ((h ⟨knownA, [10]⟩ (world knownA) (report [])).2 [a]).1 (by decide) with hx | ⟨_, hs⟩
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
  have := ((h.2.1 linkPair [a] [b]).1 rfl).2.2.2
  revert this
  decide

def renameAnything (op : Own) (d : Table) (c : Nat → Nat) : Option Table :=
  match op with
  | .renamed _ _ => some d
  | _ => applyOwn op d c

theorem wrong_rename_of_a_missing_note_works : ¬ ApplyOwnFollowsTheDisk renameAnything := by
  intro h
  have := h.2.1 [] [a] [b] (stamps 1)
  revert this
  decide

theorem wrong_stampAll_stamps_nothing : ¬ StampAllStampsTheInodes (fun t _ _ => t) := by
  intro h
  have := (h knownA [10] (stamps 5)).2 [a]
  revert this
  decide

theorem wrong_a_top_path_has_no_parent_folder :
    ¬ ParentIsFolderReadsTheParent (fun d p => isKind .dir (find d p.dropLast)) := by
  intro h
  have := (h [] [a]).2 (Or.inl rfl)
  revert this
  decide

theorem wrong_a_full_folder_is_empty : ¬ EmptyFolderHasNothingBelow (fun d p => isKind .dir (find d p)) := by
  intro h
  have := ((h folderBefore [d]).1 (by decide)).2 ([d, a], file 10 1) (by simp [folderBefore])
  exact this ⟨[a], by simp, rfl⟩

theorem wrong_in_place_write_is_refused :
    ¬ NewInodeIsFreshOrInPlace (fun d _ m => !(d.map (·.2.ino)).contains m.ino) := by
  intro h
  have := (h knownA [a] (file 10 2)).2 (Or.inl rfl)
  revert this
  decide

theorem wrong_write_over_a_folder_works :
    ¬ WriteWorksLikeTheDisk (fun d p m => !p.isEmpty && parentIsFolder d p && decide (m.kind ≠ .dir) &&
      newInode d p m) := by
  intro h
  have := ((h [([d], dir 20)] [d] (file 30 1)).1 (by decide)).2.2.1 (dir 20) (by decide)
  exact this rfl

def renameWorksAnywhere (d : Table) (src dst : Path) : Bool :=
  match find d src, find d dst with
  | some _, none => !dst.isEmpty && parentIsFolder d dst
  | some m, some n => m.ino == n.ino || if m.kind = .dir then isKind .dir (some n) && emptyFolder d dst else n.kind != .dir
  | none, _ => false

theorem wrong_a_folder_moves_into_itself : ¬ RenameWorksLikeTheDisk renameWorksAnywhere := by
  intro h
  have := ((h [([d], dir 20)] [d] [d, x]).1 (by decide)).1
  exact this ⟨[x], by simp, rfl⟩

theorem wrong_writeOn_updates_one_link_only :
    ¬ WriteOnWritesEveryLink (fun t p m c => t.filter (fun e => e.1 != p) ++ [(p, { m with cstamp := c m.ino })]) := by
  intro h
  have := (h linkPair [a] (file 10 2) (stamps 3)).2 [b] (by decide)
  revert this
  decide

def renameOnStampingOnlyTheMoved (d : Table) (src dst : Path) (m : Meta) (c : Nat → Nat) : Table :=
  let rest := d.filter (fun e => !below src e.1 && !below dst e.1)
  let moved := (d.filter (fun e => below src e.1)).map (fun e =>
    if e.1 = src then (dst, { m with cstamp := c m.ino }) else (moveUnder src dst e.1, e.2))
  stampAll rest [m.ino] c ++ moved

theorem wrong_renameOn_leaves_displaced_links : ¬ RenameOnMovesTheTree renameOnStampingOnlyTheMoved := by
  intro h
  have := (h [([a], file 10 1), ([b], file 11 1), ([c], file 11 1)] [a] [b] (file 10 1) (stamps 5)).2.2.2 [c]
    (by decide) (by decide)
  revert this
  decide

theorem wrong_removeOn_leaves_other_links : ¬ RemoveOnRemovesTheTree (fun t p _ => t.filter (fun e => !below p e.1)) := by
  intro h
  have := (h linkPair [a] (stamps 5) [b]).2 (by decide)
  revert this
  decide

theorem wrong_applyWrite_never_fails :
    ¬ ApplyWriteWritesWhenItWorks (fun c d w => some (writeOn d w.1 w.2 c)) := by
  intro h
  have := h (stamps 1) [([d], dir 20)] ([d], file 30 1)
  revert this
  decide

def writeOneLink (op : Own) (d : Table) (c : Nat → Nat) : Option Table :=
  match op with
  | .wrote p m => if writeWorks d p m then some (d.filter (fun e => e.1 != p) ++ [(p, { m with cstamp := c m.ino })]) else none
  | _ => applyOwn op d c

theorem wrong_own_write_updates_one_link_only : ¬ ApplyOwnFollowsTheDisk writeOneLink := by
  intro h
  have := h.1 linkPair [a] (file 10 2) (stamps 3)
  revert this
  decide

theorem wrong_own_operations_touch_no_inode : ¬ OwnInosAreTheTouchedInodes (fun _ _ => []) := by
  intro h
  have := ((h knownA 10).1 [a] (file 10 2)).2 (Or.inl rfl)
  cases this

theorem wrong_own_operations_doubt_nothing : ¬ StepWithFollowsTheMoment stepWithoutDoubt := by
  intro h
  have := congrArg (fun s => s.1.doubted)
    ((h settle record (⟨knownA, []⟩, world knownA)).2.2.1 writeA (stamps 3) none (report [])
      [([a], file 10 2 6)] (by decide))
  revert this
  decide

theorem wrong_sameMeta_ignores_the_kind : ¬ SameMetaComparesInodes (fun _ o n => o.ino == n.ino) := by
  intro h
  have := ((h correct (file 10 1) (dir 10)).1 (by decide)).2 rfl
  cases this

theorem wrong_inosOf_skips_folders :
    ¬ InosOfListsEveryInode (fun t => (t.filter (fun e => e.2.kind != .dir)).map (·.2.ino)) := by
  intro h
  have := h [([d], dir 20)]
  revert this
  decide

theorem wrong_freeAt_ignores_the_folder :
    ¬ FreeAtIsAnEmptySpot (fun d p => !p.isEmpty && (find d p).isNone) := by
  intro h
  have := ((h [] [d, a]).1 (by decide)).2.2
  revert this
  decide

theorem wrong_metaOf_ignores_the_vault : ¬ MetaOfReadsALink (fun _ _ m => m) := by
  intro h
  rcases h knownA 10 (file 10 5) with ⟨e, he, -, hf⟩ | ⟨hall, -⟩
  · simp only [knownA, List.mem_singleton] at he
    subst he
    revert hf
    decide
  · exact hall ([a], file 10 1) (by simp [knownA]) rfl

theorem wrong_countIn_counts_folders :
    ¬ CountInCountsTheFileLinks (fun t i => (t.filter (fun e => e.2.ino == i)).length) := by
  intro h
  have := h [([d], dir 20)] 20
  revert this
  decide

theorem wrong_onDisk_keeps_the_outside_links :
    ¬ OnDiskReplacesTheEntries (fun w t _ => ⟨{ w.fs with entries := t }, w.outside⟩) := by
  intro h
  have := congrFun (h (world []) [] (fun _ => 1)).2.2.2 0
  revert this
  decide

def linkKeepsStatus (op : DiskOp) (w : World) : Option World :=
  match op with
  | .link src dst k => (find w.fs.entries src).bind (fun m =>
      if m.kind = .dir || !freeAt w.fs.entries dst then none
      else some (onDisk w (w.fs.entries ++ [(dst, { m with cstamp := k })]) w.outside))
  | _ => applyOp op w

theorem wrong_a_link_keeps_the_status_of_the_others : ¬ ApplyOpChangesTheDisk linkKeepsStatus := by
  intro h
  have := congrArg (Option.map (·.fs.entries)) ((h (world topNote)).2.2.2.2.2.1 [a] [z] 2)
  revert this
  decide

theorem wrong_moment_world_stays : ¬ MomentWorldIsTheDiskAfter (fun d _ => d) := by
  intro h
  have := congrArg (fun w => w.fs.entries)
    (h.1 (world []) (.create [a] (file 10 1)) none (report [])
      (onDisk (world []) [([a], file 10 1)] (world []).outside) rfl)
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

def chainTable : Table := [([c], file 10 1), ([a], dir 20), ([a, b], file 10 1)]

theorem chainTable_conditions : ScopeConditions chainTable (noLocate []) :=
  ⟨noLocate_sound _, Or.inl ⟨by decide, by decide⟩⟩

theorem wrong_fuel_counts_only_the_seeds : ¬ FuelSuffices (fun _ _ s => s.length) := by
  intro h
  have := (h correct chainTable (noLocate []) (touched [[c]]) chainTable_conditions [a]).1 (by decide)
  revert this
  decide

def collapsing : Name → Name := fun n => if 11 ≤ n ∧ n ≤ 19 then n + 10 else n

def spellingChain : Table :=
  [([11, 1], file 1 1), ([12, 1], file 2 1), ([13, 1], file 3 1), ([14, 1], file 4 1)]

def spellingChainShadow : Table :=
  [([100], file 1 1), ([21], file 2 1), ([22], file 3 1), ([23], file 4 1)]

def spellingChainLocate : Nat → Option Path :=
  fun i =>
    if i = 1 then some [11, 1]
    else if i = 2 then some [12, 1]
    else if i = 3 then some [13, 1]
    else if i = 4 then some [14, 1]
    else none

theorem scope_falls_short_without_the_conditions :
    LocateSound ⟨spellingChain, some spellingChainLocate, collapsing⟩ ∧
      treeClosed spellingChain = false ∧ collapsing 11 = collapsing 21 ∧
      [14] ∈ grow correct spellingChainShadow ⟨spellingChain, some spellingChainLocate, collapsing⟩
        (scope correct spellingChainShadow ⟨spellingChain, some spellingChainLocate, collapsing⟩ (touched [[100]])) ∧
      [14] ∉ scope correct spellingChainShadow ⟨spellingChain, some spellingChainLocate, collapsing⟩ (touched [[100]]) := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  intro f i p hf hp
  cases hf
  simp only [spellingChainLocate] at hp
  split at hp
  · subst_vars; cases hp; exact ⟨file 1 1, by decide, rfl⟩
  · split at hp
    · subst_vars; cases hp; exact ⟨file 2 1, by decide, rfl⟩
    · split at hp
      · subst_vars; cases hp; exact ⟨file 3 1, by decide, rfl⟩
      · split at hp
        · subst_vars; cases hp; exact ⟨file 4 1, by decide, rfl⟩
        · cases hp

theorem scope_conditions_hold_where_the_normaliser_is_specified (sh : Table) (fs : Fs)
    (hs : shadowWF sh = true) (hd : diskWF fs.entries = true) (hl : LocateSound fs) :
    ScopeConditions sh fs := by
  simp only [shadowWF, diskWF, Bool.and_eq_true] at hs hd
  exact ⟨hl, Or.inl ⟨hs.1.2, hd.1.1.2⟩⟩

def ownWriteIntoNewFolder : List Moment :=
  [.change (.create [d] (dir 20)) none (report [[d]]),
   .own (.wrote [d, a] (file 100 2)) (stamps 2) none (report [[d, a]]),
   .handle (report [[d], [d, a]])]

theorem a_run_table_need_not_be_tree_closed :
    plainWorlds (world []) ownWriteIntoNewFolder = true ∧
      reportedSteps (world []) ownWriteIntoNewFolder = true ∧ handledLater ownWriteIntoNewFolder = true ∧
      treeClosed (runWith settle record (settle ⟨[], []⟩ (world []) wholeVault, world [])
        (ownWriteIntoNewFolder.take 2)).1.table = false ∧
      sameRows (finalTable settle (world []) ownWriteIntoNewFolder)
        (finalDisk settle (world []) ownWriteIntoNewFolder) = true := by
  decide

theorem wrong_properAncestors_include_the_vault_folder :
    ¬ ProperAncestorsAreTheFoldersAbove (fun p => (List.range p.length).map (fun k => p.take k)) := by
  intro h
  have := ((h [a, b]).2 []).1 (by decide)
  exact this.1 rfl

theorem wrong_seeds_keep_repeats :
    ¬ SeedsAreTheSeeded (fun v sh fs b => (b.touched ++ b.rescan ++ keys fs.entries ++ keys sh).filter
      (seeded v sh fs b)) := by
  intro h
  have := (h correct [] (noLocate knownA) (touched [[a]])).1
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
  obtain ⟨k, _, hfix⟩ := h correct knownA (noLocate [([b], file 10 1 2)]) (touched [[b]])
    ⟨noLocate_sound _, Or.inl ⟨by decide, by decide⟩⟩
  have := (hfix [a]).1 (by decide)
  revert this
  decide

theorem wrong_ctime_does_not_count : ¬ CorrectIsTheWatcher { ctimeCounts := false } := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, hc, -⟩ := h
  cases hc

theorem wrong_restamp_overwrites_the_flag :
    ¬ RestampSetsTheCtimeAndKeepsTheFlag (fun m k => { m with cstamp := k }) := by
  intro h
  have := (h (file 10 1 1) 0).2.2.2.2
  revert this
  decide

theorem wrong_flipped_keeps_the_flag : ¬ FlippedSetsTheCtimeAndFlipsTheFlag restamp := by
  intro h
  have := (h (file 10 1 1) 0).2.2.2.2
  revert this
  decide

theorem wrong_flagOf_is_the_whole_cstamp : ¬ FlagOfIsTheLowBit (fun m => m.cstamp) := by
  intro h
  have := (h (file 10 1 5)).1
  revert this
  decide

theorem wrong_swapPath_moves_nothing : ¬ SwapPathExchangesTheTrees (fun _ _ x => x) := by
  intro h
  have := (h [a] [b] (by decide) (by decide)).1 []
  revert this
  decide

theorem wrong_diskWF_checks_only_the_keys : ¬ DiskWFIsAWellFormedTree nodupKeys := by
  intro h
  exact ((h [([], file 10 1)]).1 (by decide)).2.2.2 _ List.mem_cons_self rfl

theorem wrong_fitsIn_ignores_the_vault :
    ¬ FitsInIsATreeOfNewOrFileInodes (fun _ t => diskWF (t.map (fun e => (1 :: e.1, e.2)))) := by
  intro h
  exact (((h [([d], dir 20)] [([], dir 20)]).1 (by decide)).2 _ List.mem_cons_self _ List.mem_cons_self rfl).1 rfl

def moveInUnchecked (op : DiskOp) (w : World) : Option World :=
  match op with
  | .moveIn dst t k =>
    match find t [] with
    | some m =>
      if !freeAt w.fs.entries dst then none
      else some (onDisk w (stampAll (w.fs.entries ++ t.map (fun e => (dst ++ e.1, metaOf w.fs.entries e.2.ino e.2)))
        [m.ino] (fun _ => k)) w.outside)
    | none => none
  | _ => applyOp op w

theorem wrong_move_in_of_a_broken_tree_breaks_the_disk :
    ¬ ApplyOpKeepsTheDiskWellFormed moveInUnchecked := by
  intro h
  have := h (.moveIn [b] [([], dir 30), ([e, x], file 31 1)] 2) (world topNote) _ (by decide) rfl
  revert this
  decide

def removeTopOnly (op : Own) (d : Table) (c : Nat → Nat) : Option Table :=
  match op with
  | .removed p => if (find d p).isSome then some (d.filter (fun e => e.1 != p)) else none
  | _ => applyOwn op d c

theorem wrong_removing_only_the_folder_breaks_the_disk : ¬ ApplyOwnKeepsTheDiskWellFormed removeTopOnly := by
  intro h
  have := h (.removed [d]) inFolder (stamps 1) _ (by decide) rfl
  revert this
  decide

theorem wrong_flag_from_disk_breaks_outside_changes_are_reported :
    ¬ OwnLeavesOutsideChanges flagFromDisk := by
  intro h
  have := h knownA knownA evictedA [([b], file 10 1 11)] [([b], file 10 1 10)] [([b], file 10 1 10)]
    renameA (stamps 5) [b] (by decide) (by decide) (by decide) (by decide) (fun _ => rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  revert this
  decide

theorem wrong_no_doubt_misses_an_unseen_change_before_a_batch : ¬ Converges noDoubt record := by
  intro h
  have := h (world topNote outsideLink) unseenThenBatch (worlds_ok _ _ (by decide)) (by decide) (by decide)
    (by decide) [a]
  revert this
  decide

end AnthologyWatch.Examples
