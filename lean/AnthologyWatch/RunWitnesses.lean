import AnthologyWatch.RunExamples

namespace AnthologyWatch.Examples

theorem world_ok (t : Table) (out : Nat → Nat) (d0 : World) (h : diskWF t = true)
    (hf : d0.fs.fold = id) : WorldOK d0 (world t out) :=
  ⟨h, noLocate_sound t, hf.symm⟩

theorem shortLink_worlds_ok : ∀ w ∈ worlds (world topNote) shortLink, WorldOK (world topNote) w := by
  intro w hw
  simp only [worlds, shortLink, Moment.world, List.mem_cons,
    List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> exact world_ok _ _ _ (by decide) rfl

theorem renamedDuringBatch_worlds_ok :
    ∀ w ∈ worlds (world inFolder) renamedDuringBatch, WorldOK (world inFolder) w := by
  intro w hw
  simp only [worlds, renamedDuringBatch, Moment.world, List.mem_cons,
    List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact world_ok _ _ _ (by decide) rfl

theorem renamedOneBatch_worlds_ok :
    ∀ w ∈ worlds (world inFolder) renamedOneBatch, WorldOK (world inFolder) w := by
  intro w hw
  simp only [worlds, renamedOneBatch, Moment.world, List.mem_cons,
    List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> exact world_ok _ _ _ (by decide) rfl

theorem sat_converges_short_link :
    (∀ w ∈ worlds (world topNote) shortLink, WorldOK (world topNote) w) ∧
      explainedSteps (world topNote) shortLink = true ∧ handledLater shortLink = true :=
  ⟨shortLink_worlds_ok, by decide, by decide⟩

theorem sat_converges_split_batches :
    (∀ w ∈ worlds (world inFolder) renamedDuringBatch, WorldOK (world inFolder) w) ∧
      explainedSteps (world inFolder) renamedDuringBatch = true ∧
      handledLater renamedDuringBatch = true :=
  ⟨renamedDuringBatch_worlds_ok, by decide, by decide⟩

theorem sat_converges_one_batch :
    (∀ w ∈ worlds (world inFolder) renamedOneBatch, WorldOK (world inFolder) w) ∧
      explainedSteps (world inFolder) renamedOneBatch = true ∧
      handledLater renamedOneBatch = true :=
  ⟨renamedOneBatch_worlds_ok, by decide, by decide⟩

theorem fixed_settles_the_short_link :
    finalTable settle (world topNote) shortLink = finalDisk settle (world topNote) shortLink := by
  decide

theorem fixed_settles_split_batches :
    finalTable settle (world inFolder) renamedDuringBatch =
      finalDisk settle (world inFolder) renamedDuringBatch := by
  decide

theorem no_doubt_settles_when_every_report_comes_in_one_batch :
    finalTable noDoubt (world inFolder) renamedOneBatch =
      finalDisk noDoubt (world inFolder) renamedOneBatch := by
  decide

theorem goneRun_worlds_ok : ∀ w ∈ worlds (world knownA) goneRun, WorldOK (world knownA) w := by
  intro w hw
  simp only [worlds, goneRun, Moment.world, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> exact world_ok _ _ _ (by decide) rfl

theorem sameInodeRun_worlds_ok :
    ∀ w ∈ worlds (world linkPair) sameInodeRun, WorldOK (world linkPair) w := by
  intro w hw
  simp only [worlds, sameInodeRun, Moment.world, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> exact world_ok _ _ _ (by decide) rfl

theorem ownWriteRun_worlds_ok :
    ∀ w ∈ worlds (world linkPair) ownWriteRun, WorldOK (world linkPair) w := by
  intro w hw
  simp only [worlds, ownWriteRun, Moment.world, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> exact world_ok _ _ _ (by decide) rfl

theorem ownRenameRun_worlds_ok :
    ∀ w ∈ worlds (world knownA) ownRenameRun, WorldOK (world knownA) w := by
  intro w hw
  simp only [worlds, ownRenameRun, Moment.world, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> exact world_ok _ _ _ (by decide) rfl

theorem nestedRun_worlds_ok :
    ∀ w ∈ worlds (world nestedBefore) nestedRun, WorldOK (world nestedBefore) w := by
  intro w hw
  simp only [worlds, nestedRun, Moment.world, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> exact world_ok _ _ _ (by decide) rfl

theorem folderRun_worlds_ok :
    ∀ w ∈ worlds (world folderBefore) folderRun, WorldOK (world folderBefore) w := by
  intro w hw
  simp only [worlds, folderRun, Moment.world, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> exact world_ok _ _ _ (by decide) rfl

theorem displacedRun_worlds_ok :
    ∀ w ∈ worlds (world nestedBefore) displacedRun, WorldOK (world nestedBefore) w := by
  intro w hw
  simp only [worlds, displacedRun, Moment.world, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> exact world_ok _ _ _ (by decide) rfl

theorem sat_converges_own_rename_over_an_unseen_link :
    (∀ w ∈ worlds (world nestedBefore) displacedRun, WorldOK (world nestedBefore) w) ∧
      explainedSteps (world nestedBefore) displacedRun = true ∧ handledLater displacedRun = true :=
  ⟨displacedRun_worlds_ok, by decide, by decide⟩

theorem fixed_settles_an_own_rename_over_an_unseen_link :
    sameRows (finalTable settle (world nestedBefore) displacedRun)
      (finalDisk settle (world nestedBefore) displacedRun) = true := by
  decide

theorem sat_converges_failed_own_rename :
    (∀ w ∈ worlds (world knownA) goneRun, WorldOK (world knownA) w) ∧
      explainedSteps (world knownA) goneRun = true ∧ handledLater goneRun = true :=
  ⟨goneRun_worlds_ok, by decide, by decide⟩

theorem sat_converges_own_write_to_a_linked_pair :
    (∀ w ∈ worlds (world linkPair) ownWriteRun, WorldOK (world linkPair) w) ∧
      explainedSteps (world linkPair) ownWriteRun = true ∧ handledLater ownWriteRun = true :=
  ⟨ownWriteRun_worlds_ok, by decide, by decide⟩

theorem sat_converges_outside_edit_then_own_rename :
    (∀ w ∈ worlds (world knownA) ownRenameRun, WorldOK (world knownA) w) ∧
      explainedSteps (world knownA) ownRenameRun = true ∧ handledLater ownRenameRun = true :=
  ⟨ownRenameRun_worlds_ok, by decide, by decide⟩

theorem sat_converges_nested_folder_rename :
    (∀ w ∈ worlds (world nestedBefore) nestedRun, WorldOK (world nestedBefore) w) ∧
      explainedSteps (world nestedBefore) nestedRun = true ∧ handledLater nestedRun = true :=
  ⟨nestedRun_worlds_ok, by decide, by decide⟩

theorem sat_converges_folder_stamp_changes_unreported :
    (∀ w ∈ worlds (world folderBefore) folderRun, WorldOK (world folderBefore) w) ∧
      explainedSteps (world folderBefore) folderRun = true ∧ handledLater folderRun = true :=
  ⟨folderRun_worlds_ok, by decide, by decide⟩

theorem fixed_settles_a_failed_own_rename :
    finalTable settle (world knownA) goneRun = finalDisk settle (world knownA) goneRun := by
  decide

theorem fixed_settles_an_own_write_to_a_linked_pair :
    finalTable settle (world linkPair) ownWriteRun = finalDisk settle (world linkPair) ownWriteRun := by
  decide

theorem fixed_settles_an_outside_edit_then_own_rename :
    finalTable settle (world knownA) ownRenameRun = finalDisk settle (world knownA) ownRenameRun := by
  decide

theorem fixed_settles_a_nested_folder_rename :
    finalTable settle (world nestedBefore) nestedRun = finalDisk settle (world nestedBefore) nestedRun := by
  decide

theorem fixed_settles_a_folder_whose_stamp_changed :
    sameRows (comparableTable (finalTable settle (world folderBefore) folderRun))
      (comparableTable (finalDisk settle (world folderBefore) folderRun)) = true := by
  decide

theorem sat_own_records_only_what_anthology_did :
    recordable [([a], file 10 2)] writeA = true ∧ recordable [([a], file 10 9)] writeA = true :=
  ⟨by decide, by decide⟩

theorem sat_own_fails_like_the_disk : recordable linkPair renameA = false := by decide

theorem sat_own_alone_is_quiet :
    shadowWF knownA = true ∧ diskWF knownA = true ∧
      SameTable (comparableTable knownA) (comparableTable (view knownA)) ∧
      ownFits knownA renameA = true ∧ applyOwn renameA knownA (stamps 7) = some [([b], file 10 1 7)] ∧
      diskWF [([b], file 10 1 7)] = true :=
  ⟨by decide, by decide, fun _ => rfl, by decide, by decide, by decide⟩

theorem sat_own_alone_is_quiet_links :
    shadowWF linkPair = true ∧ diskWF linkPair = true ∧
      SameTable (comparableTable linkPair) (comparableTable (view linkPair)) ∧
      ownFits linkPair writeA = true ∧
      applyOwn writeA linkPair (stamps 3) = some [([b], file 10 2 3), ([a], file 10 2 3)] ∧
      diskWF [([b], file 10 2 3), ([a], file 10 2 3)] = true :=
  ⟨by decide, by decide, fun _ => rfl, by decide, by decide, by decide⟩

theorem sat_own_leaves_outside_changes :
    shadowWF knownA = true ∧ diskWF knownA = true ∧ diskWF editedA = true ∧
      diskWF [([b], file 10 9 5)] = true ∧
      SameTable (comparableTable knownA) (comparableTable (view knownA)) ∧
      ownFits knownA renameA = true ∧ ownFits editedA renameA = true ∧
      applyOwn renameA knownA (stamps 5) = some [([b], file 10 1 5)] ∧
      applyOwn renameA editedA (stamps 5) = some [([b], file 10 9 5)] ∧ wanted [b] = true ∧
      contentAt [([b], file 10 1 5)] [b] ≠ contentAt [([b], file 10 9 5)] [b] :=
  ⟨by decide, by decide, by decide, by decide, fun _ => rfl, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

theorem sat_own_reports_only_outside_changes :
    (normalise (record knownA [([b], file 10 9 5)] renameA) ⟨[([b], file 10 9 5)], none, id⟩
      wholeVault).events = [.changed [b] .file] := by
  decide

theorem sat_own_leaves_others_alone : touchedBy twoFiles writeA [b] = false := by decide

theorem sat_batch_is_one_after_another :
    recordable [([b], file 10 2 7), ([a], file 11 3 7)] (.wroteAll twice) = true ∧
      recordable [([d], dir 20), ([d, a], file 10 1), ([d, b], file 11 1)] (.wroteAll oneFolder) = true :=
  ⟨by decide, by decide⟩

theorem sat_widen_is_bounded :
    ([[a]] : List Path).contains [] = false ∧
      (widen fixed ⟨knownA, [10]⟩ (world editedA) (report [])).touched = [[a]] ∧
      (widen fixed ⟨knownA, [10]⟩ (world knownA) (report [])).touched = [] :=
  ⟨by decide, by decide, by decide⟩

theorem sat_doubts_only_missing_links :
    (settle ⟨[], []⟩ (world topNote outsideLink) wholeVault).doubted = [10] := by decide

end AnthologyWatch.Examples
