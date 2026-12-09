import AnthologyWatch.RunExamples

namespace AnthologyWatch.Examples

theorem applyOp_keeps_the_fold {op : DiskOp} {d w : World} (h : applyOp op d = some w) :
    w.fs.fold = d.fs.fold := by
  cases op <;> simp only [applyOp] at h <;> (repeat' split at h) <;>
    first | (cases h; rfl) | (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl) | simp_all

theorem moment_keeps_the_fold (d : World) (m : Moment) : (m.world d).fs.fold = d.fs.fold := by
  cases m with
  | change op look sent =>
    simp only [Moment.world]
    cases hop : applyOp op d with
    | none => rfl
    | some w => exact (applyOp_keeps_the_fold hop : w.fs.fold = d.fs.fold)
  | own op c look sent =>
    simp only [Moment.world]
    split <;> rfl
  | handle b => rfl

theorem worlds_keep_the_fold (d0 : World) (ms : List Moment) : ∀ w ∈ worlds d0 ms, w.fs.fold = d0.fs.fold := by
  induction ms generalizing d0 with
  | nil => intro w hw; simp [worlds] at hw; subst hw; rfl
  | cons m ms ih =>
    intro w hw
    simp only [worlds, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rfl
    · rw [ih _ w hw, moment_keeps_the_fold]

def plainWorlds (d0 : World) (ms : List Moment) : Bool :=
  (worlds d0 ms).all (fun w => diskWF w.fs.entries && w.fs.locate.isNone)

theorem worlds_ok (d0 : World) (ms : List Moment) (h : plainWorlds d0 ms = true) :
    ∀ w ∈ worlds d0 ms, WorldOK d0 w := by
  intro w hw
  have hp := List.all_eq_true.1 h w hw
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hp
  refine ⟨hp.1, fun f i q hf _ => ?_, worlds_keep_the_fold d0 ms w hw⟩
  rw [hp.2] at hf
  cases hf

theorem sat_converges_short_link :
    (∀ w ∈ worlds (world topNote) shortLink, WorldOK (world topNote) w) ∧
      reportedSteps (world topNote) shortLink = true ∧ handledLater shortLink = true ∧
      unseenHandledLater shortLink = true :=
  ⟨worlds_ok _ _ (by decide), by decide, by decide, by decide⟩

theorem fixed_settles_short_link :
    sameRows (comparableTable (finalTable settle (world topNote) shortLink))
      (comparableTable (finalDisk settle (world topNote) shortLink)) = true := by
  decide

theorem sat_converges_split_batches :
    (∀ w ∈ worlds (world inFolder) renamedDuringBatch, WorldOK (world inFolder) w) ∧
      reportedSteps (world inFolder) renamedDuringBatch = true ∧ handledLater renamedDuringBatch = true ∧
      unseenHandledLater renamedDuringBatch = true :=
  ⟨worlds_ok _ _ (by decide), by decide, by decide, by decide⟩

theorem fixed_settles_split_batches :
    sameRows (comparableTable (finalTable settle (world inFolder) renamedDuringBatch))
      (comparableTable (finalDisk settle (world inFolder) renamedDuringBatch)) = true := by
  decide

theorem sat_converges_one_batch :
    (∀ w ∈ worlds (world inFolder) renamedOneBatch, WorldOK (world inFolder) w) ∧
      reportedSteps (world inFolder) renamedOneBatch = true ∧ handledLater renamedOneBatch = true ∧
      unseenHandledLater renamedOneBatch = true :=
  ⟨worlds_ok _ _ (by decide), by decide, by decide, by decide⟩

theorem fixed_settles_one_batch :
    sameRows (comparableTable (finalTable settle (world inFolder) renamedOneBatch))
      (comparableTable (finalDisk settle (world inFolder) renamedOneBatch)) = true := by
  decide

theorem sat_converges_backup_link_made_and_removed_inside :
    (∀ w ∈ worlds (world topNote outsideLink) backupLinkedIn, WorldOK (world topNote outsideLink) w) ∧
      reportedSteps (world topNote outsideLink) backupLinkedIn = true ∧ handledLater backupLinkedIn = true ∧
      unseenHandledLater backupLinkedIn = true :=
  ⟨worlds_ok _ _ (by decide), by decide, by decide, by decide⟩

theorem fixed_settles_backup_link_made_and_removed_inside :
    sameRows (comparableTable (finalTable settle (world topNote outsideLink) backupLinkedIn))
      (comparableTable (finalDisk settle (world topNote outsideLink) backupLinkedIn)) = true := by
  decide

theorem sat_converges_failed_own_rename :
    (∀ w ∈ worlds (world knownA) goneRun, WorldOK (world knownA) w) ∧
      reportedSteps (world knownA) goneRun = true ∧ handledLater goneRun = true ∧
      unseenHandledLater goneRun = true :=
  ⟨worlds_ok _ _ (by decide), by decide, by decide, by decide⟩

theorem fixed_settles_failed_own_rename :
    sameRows (comparableTable (finalTable settle (world knownA) goneRun))
      (comparableTable (finalDisk settle (world knownA) goneRun)) = true := by
  decide

theorem sat_converges_own_rename_between_links_of_one_inode :
    (∀ w ∈ worlds (world linkPair) sameInodeRun, WorldOK (world linkPair) w) ∧
      reportedSteps (world linkPair) sameInodeRun = true ∧ handledLater sameInodeRun = true ∧
      unseenHandledLater sameInodeRun = true :=
  ⟨worlds_ok _ _ (by decide), by decide, by decide, by decide⟩

theorem fixed_settles_own_rename_between_links_of_one_inode :
    sameRows (comparableTable (finalTable settle (world linkPair) sameInodeRun))
      (comparableTable (finalDisk settle (world linkPair) sameInodeRun)) = true := by
  decide

theorem sat_converges_own_write_to_a_linked_pair :
    (∀ w ∈ worlds (world linkPair) ownWriteRun, WorldOK (world linkPair) w) ∧
      reportedSteps (world linkPair) ownWriteRun = true ∧ handledLater ownWriteRun = true ∧
      unseenHandledLater ownWriteRun = true :=
  ⟨worlds_ok _ _ (by decide), by decide, by decide, by decide⟩

theorem fixed_settles_own_write_to_a_linked_pair :
    sameRows (comparableTable (finalTable settle (world linkPair) ownWriteRun))
      (comparableTable (finalDisk settle (world linkPair) ownWriteRun)) = true := by
  decide

theorem sat_converges_outside_edit_then_own_rename :
    (∀ w ∈ worlds (world knownA) ownRenameRun, WorldOK (world knownA) w) ∧
      reportedSteps (world knownA) ownRenameRun = true ∧ handledLater ownRenameRun = true ∧
      unseenHandledLater ownRenameRun = true :=
  ⟨worlds_ok _ _ (by decide), by decide, by decide, by decide⟩

theorem fixed_settles_outside_edit_then_own_rename :
    sameRows (comparableTable (finalTable settle (world knownA) ownRenameRun))
      (comparableTable (finalDisk settle (world knownA) ownRenameRun)) = true := by
  decide

theorem sat_converges_nested_folder_rename :
    (∀ w ∈ worlds (world nestedBefore) nestedRun, WorldOK (world nestedBefore) w) ∧
      reportedSteps (world nestedBefore) nestedRun = true ∧ handledLater nestedRun = true ∧
      unseenHandledLater nestedRun = true :=
  ⟨worlds_ok _ _ (by decide), by decide, by decide, by decide⟩

theorem fixed_settles_nested_folder_rename :
    sameRows (comparableTable (finalTable settle (world nestedBefore) nestedRun))
      (comparableTable (finalDisk settle (world nestedBefore) nestedRun)) = true := by
  decide

theorem sat_converges_own_nested_folder_rename :
    (∀ w ∈ worlds (world nestedBefore) ownNestedRun, WorldOK (world nestedBefore) w) ∧
      reportedSteps (world nestedBefore) ownNestedRun = true ∧ handledLater ownNestedRun = true ∧
      unseenHandledLater ownNestedRun = true :=
  ⟨worlds_ok _ _ (by decide), by decide, by decide, by decide⟩

theorem fixed_settles_own_nested_folder_rename :
    sameRows (comparableTable (finalTable settle (world nestedBefore) ownNestedRun))
      (comparableTable (finalDisk settle (world nestedBefore) ownNestedRun)) = true := by
  decide

theorem sat_converges_create_in_a_folder :
    (∀ w ∈ worlds (world folderBefore) folderRun, WorldOK (world folderBefore) w) ∧
      reportedSteps (world folderBefore) folderRun = true ∧ handledLater folderRun = true ∧
      unseenHandledLater folderRun = true :=
  ⟨worlds_ok _ _ (by decide), by decide, by decide, by decide⟩

theorem fixed_settles_create_in_a_folder :
    sameRows (comparableTable (finalTable settle (world folderBefore) folderRun))
      (comparableTable (finalDisk settle (world folderBefore) folderRun)) = true := by
  decide

theorem sat_converges_own_rename_over_an_unseen_link :
    (∀ w ∈ worlds (world nestedBefore) displacedRun, WorldOK (world nestedBefore) w) ∧
      reportedSteps (world nestedBefore) displacedRun = true ∧ handledLater displacedRun = true ∧
      unseenHandledLater displacedRun = true :=
  ⟨worlds_ok _ _ (by decide), by decide, by decide, by decide⟩

theorem fixed_settles_own_rename_over_an_unseen_link :
    sameRows (comparableTable (finalTable settle (world nestedBefore) displacedRun))
      (comparableTable (finalDisk settle (world nestedBefore) displacedRun)) = true := by
  decide

theorem no_doubt_settles_when_every_report_comes_in_one_batch :
    finalTable noDoubt (world inFolder) renamedOneBatch =
      finalDisk noDoubt (world inFolder) renamedOneBatch := by
  decide

theorem sat_unseen_change_but_for_the_exclusion :
    ∀ k ∈ [2, 3], (∀ w ∈ worlds (world topNote outsideLink) (unseenRun k), WorldOK (world topNote outsideLink) w) ∧
      handledLater (unseenRun k) = true ∧
      reportedSteps (world topNote outsideLink) (unseenRun k) = true ∧
      unseenHandledLater (unseenRun k) = false := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;> exact ⟨worlds_ok _ _ (by decide), by decide, by decide, by decide⟩

theorem sat_own_records_only_what_anthology_did :
    recordable [([a], file 10 2)] writeA = true ∧ recordable [([a], file 10 9)] writeA = true :=
  ⟨by decide, by decide⟩

theorem sat_own_fails_like_the_disk : recordable linkPair renameA = false := by decide

theorem sat_own_alone_is_quiet :
    shadowWF knownA = true ∧ diskWF knownA = true ∧
      SameTable (comparableTable knownA) (comparableTable (view knownA)) ∧
      ownFits knownA renameA = true ∧ applyOwn renameA knownA (stamps 7) = some [([b], file 10 1 15)] ∧
      diskWF [([b], file 10 1 15)] = true :=
  ⟨by decide, by decide, fun _ => rfl, by decide, by decide, by decide⟩

theorem sat_own_alone_is_quiet_links :
    shadowWF linkPair = true ∧ diskWF linkPair = true ∧
      SameTable (comparableTable linkPair) (comparableTable (view linkPair)) ∧
      ownFits linkPair writeA = true ∧
      applyOwn writeA linkPair (stamps 3) = some [([b], file 10 2 6), ([a], file 10 2 6)] ∧
      diskWF [([b], file 10 2 6), ([a], file 10 2 6)] = true :=
  ⟨by decide, by decide, fun _ => rfl, by decide, by decide, by decide⟩

theorem sat_own_leaves_outside_changes :
    shadowWF knownA = true ∧ diskWF knownA = true ∧ diskWF editedA = true ∧
      diskWF [([b], file 10 9 10)] = true ∧
      SameTable (comparableTable knownA) (comparableTable (view knownA)) ∧
      ownFits knownA renameA = true ∧ ownFits editedA renameA = true ∧
      applyOwn renameA knownA (stamps 5) = some [([b], file 10 1 11)] ∧
      applyOwn renameA editedA (stamps 5) = some [([b], file 10 9 10)] ∧ wanted [b] = true ∧
      contentAndFlagAt [([b], file 10 1 11)] [b] ≠ contentAndFlagAt [([b], file 10 9 10)] [b] :=
  ⟨by decide, by decide, by decide, by decide, fun _ => rfl, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

theorem sat_own_reports_only_outside_changes :
    shadowWF knownA = true ∧ diskWF knownA = true ∧ diskWF editedA = true ∧
      diskWF [([b], file 10 9 10)] = true ∧
      SameTable (comparableTable knownA) (comparableTable (view knownA)) ∧
      ownFits knownA renameA = true ∧ ownFits editedA renameA = true ∧
      applyOwn renameA knownA (stamps 5) = some [([b], file 10 1 11)] ∧
      applyOwn renameA editedA (stamps 5) = some [([b], file 10 9 10)] ∧
      Event.changed [b] .file ∈ (normalise (record knownA [([b], file 10 9 10)] renameA)
        ⟨[([b], file 10 9 10)], none, id⟩ wholeVault).events :=
  ⟨by decide, by decide, by decide, by decide, fun _ => rfl, by decide, by decide, by decide,
    by decide, by decide⟩

theorem sat_own_leaves_an_outside_flip :
    shadowWF knownA = true ∧ diskWF knownA = true ∧ diskWF evictedA = true ∧
      diskWF [([b], file 10 1 10)] = true ∧
      SameTable (comparableTable knownA) (comparableTable (view knownA)) ∧
      ownFits knownA renameA = true ∧ ownFits evictedA renameA = true ∧
      applyOwn renameA knownA (stamps 5) = some [([b], file 10 1 11)] ∧
      applyOwn renameA evictedA (stamps 5) = some [([b], file 10 1 10)] ∧ wanted [b] = true ∧
      contentAndFlagAt [([b], file 10 1 11)] [b] ≠ contentAndFlagAt [([b], file 10 1 10)] [b] ∧
      Event.changed [b] .file ∈ (normalise (record knownA [([b], file 10 1 10)] renameA)
        ⟨[([b], file 10 1 10)], none, id⟩ wholeVault).events :=
  ⟨by decide, by decide, by decide, by decide, fun _ => rfl, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

theorem sat_own_leaves_others_alone : touchedBy twoFiles writeA [b] = false := by decide

theorem sat_batch_is_one_after_another :
    recordable [([b], file 10 2 7), ([a], file 11 3 7)] (.wroteAll twice) = true ∧
      recordable [([d], dir 20), ([d, a], file 10 1), ([d, b], file 11 1)] (.wroteAll oneFolder) = true :=
  ⟨by decide, by decide⟩

theorem sat_doubts_only_missing_links :
    (settle ⟨[], []⟩ (world topNote outsideLink) wholeVault).doubted = [10] := by decide

theorem sat_disk_operations_keep_the_disk_well_formed :
    diskWF inFolder = true ∧ (applyOp (.moveIn [b] [([], dir 30), ([e], file 31 1)] 2) (world inFolder (fun i => if i = 31 then 1 else 0))).isSome = true ∧
      (applyOp (.swap [d] [a] 2) (world (inFolder ++ [([a], file 11 1)]))).isSome = true := by
  decide

theorem sat_own_operations_keep_the_disk_well_formed :
    diskWF inFolder = true ∧ (applyOwn (.renamed [d] [e]) inFolder (stamps 1)).isSome = true := by
  decide

theorem sat_converges_rename_over_a_flipped_link :
    (∀ w ∈ worlds (world flippedLinkBefore) renameOverAFlippedLink, WorldOK (world flippedLinkBefore) w) ∧
      reportedSteps (world flippedLinkBefore) renameOverAFlippedLink = true ∧
      handledLater renameOverAFlippedLink = true ∧ unseenHandledLater renameOverAFlippedLink = true :=
  ⟨worlds_ok _ _ (by decide), by decide, by decide, by decide⟩

theorem fixed_settles_rename_over_a_flipped_link :
    sameRows (comparableTable (finalTable settle (world flippedLinkBefore) renameOverAFlippedLink))
      (comparableTable (finalDisk settle (world flippedLinkBefore) renameOverAFlippedLink)) = true := by
  decide

theorem sat_converges_unseen_change_then_a_batch :
    (∀ w ∈ worlds (world topNote outsideLink) unseenThenBatch, WorldOK (world topNote outsideLink) w) ∧
      reportedSteps (world topNote outsideLink) unseenThenBatch = true ∧ handledLater unseenThenBatch = true ∧
      unseenHandledLater unseenThenBatch = true :=
  ⟨worlds_ok _ _ (by decide), by decide, by decide, by decide⟩

theorem fixed_settles_unseen_change_then_a_batch :
    sameRows (comparableTable (finalTable settle (world topNote outsideLink) unseenThenBatch))
      (comparableTable (finalDisk settle (world topNote outsideLink) unseenThenBatch)) = true := by
  decide

end AnthologyWatch.Examples
