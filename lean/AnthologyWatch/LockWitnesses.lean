import AnthologyWatch.LockSpec
import AnthologyWatch.RunExamples

namespace AnthologyWatch.Examples

theorem vault_ok (v : Vault) (h1 : diskWF v.entries = true) (h2 : v.world.fs.locate = none)
    (h3 : v.locked.Nodup)
    (h4 : ∀ u ∈ v.locked, wanted u = true ∧ (isKind .dir (find v.entries u) || isKind .file (find v.entries u)) = true) :
    VaultOK v :=
  ⟨h1, ((fun f i q hf _ => absurd (h2.symm.trans hf) (by simp)) : LocateSound v.world.fs), h3, h4⟩

def lockedDisk : Table := [([d], dir 20), ([d, a], file 10 1), ([b], file 11 1)]
def editedOutside : Table := [([d], dir 20), ([d, a], file 10 1), ([b], file 11 2)]
def editedInside : Table := [([d], dir 20), ([d, a], file 10 2), ([b], file 11 1)]
def folderGone : Table := [([b], file 11 1)]

def lockedVault : Vault := ⟨world lockedDisk, [[d]]⟩
def lockedEdited : Vault := ⟨world editedOutside, [[d]]⟩
def unlockedVault : Vault := ⟨world editedInside, []⟩
def goneVault : Vault := ⟨world folderGone, []⟩
def openVault : Vault := ⟨world lockedDisk, []⟩

def holding : Watching := ⟨⟨lockedDisk, []⟩, [[d]], true, []⟩
def idle : Watching := ⟨⟨lockedDisk, []⟩, [], false, []⟩

def editB : Batch := ⟨[[b]], []⟩
def editInside : Batch := ⟨[[d, a]], []⟩

def overwriteB : Own := .wrote [b] (file 11 2)
def overwriteStamp : Nat → Nat := fun _ => 5
def overwritten : Table := [([d], dir 20), ([d, a], file 10 1), ([b], file 11 2 10)]

theorem holding_ok : WatchOK holding := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem idle_ok : WatchOK idle := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem locked_vault_ok : VaultOK lockedVault := vault_ok _ (by decide) rfl (by decide) (by decide)
theorem locked_edited_ok : VaultOK lockedEdited := vault_ok _ (by decide) rfl (by decide) (by decide)
theorem unlocked_vault_ok : VaultOK unlockedVault := vault_ok _ (by decide) rfl (by decide) (by decide)
theorem gone_vault_ok : VaultOK goneVault := vault_ok _ (by decide) rfl (by decide) (by decide)
theorem open_vault_ok : VaultOK openVault := vault_ok _ (by decide) rfl (by decide) (by decide)

theorem sat_set_survives_unrelated_batches :
    WatchOK holding ∧ (∀ vb ∈ [(lockedEdited, editB)], VaultOK vb.1) ∧
      (∀ vb ∈ [(lockedEdited, editB)], ∀ u ∈ holding.unreadable, reaches vb.2 u = false) ∧
      (∀ vb ∈ [(lockedEdited, editB)], ∀ l ∈ vb.1.locked, reaches vb.2 l = false) :=
  ⟨holding_ok, by simp only [List.mem_singleton]; rintro _ rfl; exact locked_edited_ok, by decide, by decide⟩

theorem correct_set_survives_an_unrelated_batch :
    (handleBatches locking holding [(lockedEdited, editB)]).unreadable = [[d]] ∧
      find (handleBatches locking holding [(lockedEdited, editB)]).state.table [d, a] = some (file 10 1) ∧
      find (handleBatches locking holding [(lockedEdited, editB)]).state.table [b] = some (file 11 2) := by
  decide

theorem sat_set_learns_reached :
    WatchOK idle ∧ VaultOK lockedVault ∧ NoMoveIntoReached idle lockedVault editInside ∧
      (∀ u ∈ idle.unreadable, reaches editInside u = true → u ∈ lockedVault.locked) :=
  ⟨idle_ok, locked_vault_ok, by unfold NoMoveIntoReached; decide, by decide⟩

theorem correct_set_learns_a_reached_folder :
    (handleWith locking idle lockedVault editInside).1.unreadable = [[d]] ∧
      (handleWith locking idle lockedVault editInside).2.unreadable = [[d]] ∧
      (handleWith locking idle lockedVault editInside).1.timer = true := by
  decide

def mixedShadow : Table :=
  [([z], dir 30), ([z, a], file 31 1), ([d], dir 20), ([d, a], file 10 1), ([d, e], dir 21), ([d, e, c], file 12 1),
    ([b], file 11 1), ([x], file 13 1)]
def mixedDisk : Table :=
  [([z], dir 30), ([z, a], file 31 5), ([d], dir 20), ([d, a], file 10 2), ([d, e], dir 21), ([d, e, c], file 12 7),
    ([d, e, x], file 14 1), ([d, b], file 15 1), ([x], file 13 1)]
def mixed : Watching := ⟨⟨mixedShadow, []⟩, [[z], [d], [b]], true, []⟩
def mixedVault : Vault := ⟨world mixedDisk, [[z], [d, e]]⟩
def nested : Watching := ⟨⟨mixedShadow, []⟩, [[z], [d, e], [d], [b]], true, []⟩
def editFreed : Batch := ⟨[[d, a], [b]], []⟩
def mixedSeen : Watching := { mixed with pending := [[b]] }
def nestedSeen : Watching := { nested with pending := [[b]] }

def fileShadow : Table := [([b], file 11 1), ([x], file 13 1)]
def holdingFile : Watching := ⟨⟨fileShadow, []⟩, [[b]], true, []⟩
def idleFile : Watching := ⟨⟨fileShadow, []⟩, [], false, []⟩
def fileLockedVault : Vault := ⟨world [([b], file 11 2), ([x], file 13 1)], [[b]]⟩
def fileUnlockedVault : Vault := ⟨world [([b], file 11 2), ([x], file 13 1)], []⟩
def fileGoneVault : Vault := ⟨world [([x], file 13 1)], []⟩

theorem mixed_ok : WatchOK mixed := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem mixed_seen_ok : WatchOK mixedSeen := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem nested_seen_ok : WatchOK nestedSeen := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem nested_ok : WatchOK nested := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem holding_file_ok : WatchOK holdingFile := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem idle_file_ok : WatchOK idleFile := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem mixed_vault_ok : VaultOK mixedVault := vault_ok _ (by decide) rfl (by decide) (by decide)
theorem file_locked_vault_ok : VaultOK fileLockedVault := vault_ok _ (by decide) rfl (by decide) (by decide)
theorem file_unlocked_vault_ok : VaultOK fileUnlockedVault := vault_ok _ (by decide) rfl (by decide) (by decide)
theorem file_gone_vault_ok : VaultOK fileGoneVault := vault_ok _ (by decide) rfl (by decide) (by decide)

theorem sat_set_learns_a_locked_file :
    WatchOK idleFile ∧ VaultOK fileLockedVault ∧ NoMoveIntoReached idleFile fileLockedVault editB ∧
      (∀ u ∈ idleFile.unreadable, reaches editB u = true → u ∈ fileLockedVault.locked) :=
  ⟨idle_file_ok, file_locked_vault_ok, by unfold NoMoveIntoReached; decide, by decide⟩

theorem correct_set_learns_a_locked_file :
    (handleWith locking idleFile fileLockedVault editB).1.unreadable = [[b]] ∧
      find (handleWith locking idleFile fileLockedVault editB).1.state.table [b] = some (file 11 1) ∧
      (handleWith locking idleFile fileLockedVault editB).2.events = [] := by
  decide

theorem sat_recheck_frees :
    WatchOK mixed ∧ VaultOK mixedVault ∧ FreedApart mixed mixedVault ∧ NoLockedMove mixed mixedVault ∧
      agreesOutside (mixed.unreadable ++ mixedVault.locked) mixed.state.table mixedVault.entries = true :=
  ⟨mixed_ok, mixed_vault_ok, by unfold FreedApart; decide, by unfold NoLockedMove; decide, by decide⟩

theorem sat_recheck_frees_a_nested_set :
    WatchOK nested ∧ VaultOK mixedVault ∧ FreedApart nested mixedVault ∧ NoLockedMove nested mixedVault ∧
      agreesOutside (nested.unreadable ++ mixedVault.locked) nested.state.table mixedVault.entries = true :=
  ⟨nested_ok, mixed_vault_ok, by unfold FreedApart; decide, by unfold NoLockedMove; decide, by decide⟩

theorem sat_recheck_frees_a_seen_nested_set :
    WatchOK nestedSeen ∧ VaultOK mixedVault ∧ FreedApart nestedSeen mixedVault ∧
      NoLockedMove nestedSeen mixedVault ∧
      agreesOutside (nestedSeen.unreadable ++ mixedVault.locked) nestedSeen.state.table mixedVault.entries = true :=
  ⟨nested_seen_ok, mixed_vault_ok, by unfold FreedApart; decide, by unfold NoLockedMove; decide, by decide⟩

theorem correct_recheck_keeps_a_nested_path_once :
    (recheckWith locking nestedSeen mixedVault).1.unreadable = [[z], [d, e]] ∧
      (recheckWith locking nestedSeen mixedVault).2.rescanned = [[d]] ∧
      (recheckWith locking nested mixedVault).1.unreadable = [[z], [b], [d, e]] ∧
      (recheckWith locking nested mixedVault).1.pending = [[b]] := by
  decide

theorem sat_recheck_frees_an_unlocked_file :
    WatchOK holdingFile ∧ VaultOK fileUnlockedVault ∧ FreedApart holdingFile fileUnlockedVault ∧
      NoLockedMove holdingFile fileUnlockedVault ∧
      agreesOutside (holdingFile.unreadable ++ fileUnlockedVault.locked) holdingFile.state.table
        fileUnlockedVault.entries = true :=
  ⟨holding_file_ok, file_unlocked_vault_ok, by unfold FreedApart; decide, by unfold NoLockedMove; decide, by decide⟩

theorem sat_recheck_frees_a_deleted_file :
    WatchOK holdingFile ∧ VaultOK fileGoneVault ∧ FreedApart holdingFile fileGoneVault ∧
      NoLockedMove holdingFile fileGoneVault ∧
      agreesOutside (holdingFile.unreadable ++ fileGoneVault.locked) holdingFile.state.table
        fileGoneVault.entries = true :=
  ⟨holding_file_ok, file_gone_vault_ok, by unfold FreedApart; decide, by unfold NoLockedMove; decide, by decide⟩

theorem sat_recheck_frees_a_seen_gone_path :
    WatchOK mixedSeen ∧ VaultOK mixedVault ∧ FreedApart mixedSeen mixedVault ∧
      NoLockedMove mixedSeen mixedVault ∧
      agreesOutside (mixedSeen.unreadable ++ mixedVault.locked) mixedSeen.state.table mixedVault.entries = true :=
  ⟨mixed_seen_ok, mixed_vault_ok, by unfold FreedApart; decide, by unfold NoLockedMove; decide, by decide⟩

theorem correct_first_recheck_holds_a_gone_file :
    (recheckWith locking mixed mixedVault).1.unreadable = [[z], [b], [d, e]] ∧
      (recheckWith locking mixed mixedVault).1.pending = [[b]] ∧
      (recheckWith locking mixed mixedVault).1.timer = true ∧
      (recheckWith locking mixed mixedVault).2.unreadable = [[z], [b], [d, e]] ∧
      (recheckWith locking mixed mixedVault).2.rescanned = [[d]] ∧
      find (recheckWith locking mixed mixedVault).1.state.table [d, a] = some (file 10 2) ∧
      find (recheckWith locking mixed mixedVault).1.state.table [d, b] = some (file 15 1) ∧
      find (recheckWith locking mixed mixedVault).1.state.table [d, e, c] = some (file 12 1) ∧
      find (recheckWith locking mixed mixedVault).1.state.table [d, e, x] = none ∧
      find (recheckWith locking mixed mixedVault).1.state.table [z, a] = some (file 31 1) ∧
      find (recheckWith locking mixed mixedVault).1.state.table [b] = some (file 11 1) ∧
      (recheckWith locking mixed mixedVault).2.events = [.created [d, b] .file, .changed [d, a] .file] := by
  decide

theorem correct_second_recheck_removes_the_gone_file :
    (recheckWith locking (recheckWith locking mixed mixedVault).1 mixedVault).1.unreadable = [[z], [d, e]] ∧
      (recheckWith locking (recheckWith locking mixed mixedVault).1 mixedVault).1.pending = [] ∧
      (recheckWith locking (recheckWith locking mixed mixedVault).1 mixedVault).2.rescanned = [] ∧
      find (recheckWith locking (recheckWith locking mixed mixedVault).1 mixedVault).1.state.table [b] = none ∧
      (recheckWith locking (recheckWith locking mixed mixedVault).1 mixedVault).2.events = [.removed [b] .file] := by
  decide

theorem correct_recheck_frees_the_mixed_set :
    (recheckWith locking mixedSeen mixedVault).1.unreadable = [[z], [d, e]] ∧
      (recheckWith locking mixedSeen mixedVault).1.pending = [] ∧
      (recheckWith locking mixedSeen mixedVault).2.unreadable = [[z], [d, e]] ∧
      (recheckWith locking mixedSeen mixedVault).2.rescanned = [[d]] ∧
      find (recheckWith locking mixedSeen mixedVault).1.state.table [d, a] = some (file 10 2) ∧
      find (recheckWith locking mixedSeen mixedVault).1.state.table [d, b] = some (file 15 1) ∧
      find (recheckWith locking mixedSeen mixedVault).1.state.table [d, e, c] = some (file 12 1) ∧
      find (recheckWith locking mixedSeen mixedVault).1.state.table [d, e, x] = none ∧
      find (recheckWith locking mixedSeen mixedVault).1.state.table [z, a] = some (file 31 1) ∧
      find (recheckWith locking mixedSeen mixedVault).1.state.table [b] = none ∧
      (recheckWith locking mixedSeen mixedVault).2.events =
        [.created [d, b] .file, .changed [d, a] .file, .removed [b] .file] := by
  decide

theorem correct_recheck_refreshes_an_unlocked_file :
    (recheckWith locking holdingFile fileUnlockedVault).1.unreadable = [] ∧
      (recheckWith locking holdingFile fileUnlockedVault).2.rescanned = [[b]] ∧
      find (recheckWith locking holdingFile fileUnlockedVault).1.state.table [b] = some (file 11 2) ∧
      (recheckWith locking holdingFile fileUnlockedVault).2.events = [.changed [b] .file] := by
  decide

theorem correct_first_recheck_holds_a_deleted_file :
    (recheckWith locking holdingFile fileGoneVault).1.unreadable = [[b]] ∧
      (recheckWith locking holdingFile fileGoneVault).1.pending = [[b]] ∧
      (recheckWith locking holdingFile fileGoneVault).1.timer = true ∧
      (recheckWith locking holdingFile fileGoneVault).2.rescanned = [] ∧
      (recheckWith locking holdingFile fileGoneVault).1.state.table = fileShadow ∧
      (recheckWith locking holdingFile fileGoneVault).2.events = [] := by
  decide

theorem correct_second_recheck_drops_a_deleted_file :
    (recheckWith locking (recheckWith locking holdingFile fileGoneVault).1 fileGoneVault).1.unreadable = [] ∧
      (recheckWith locking (recheckWith locking holdingFile fileGoneVault).1 fileGoneVault).1.pending = [] ∧
      (recheckWith locking (recheckWith locking holdingFile fileGoneVault).1 fileGoneVault).1.timer = false ∧
      (recheckWith locking (recheckWith locking holdingFile fileGoneVault).1 fileGoneVault).2.rescanned = [] ∧
      (recheckWith locking (recheckWith locking holdingFile fileGoneVault).1 fileGoneVault).1.state.table =
        [([x], file 13 1)] ∧
      (recheckWith locking (recheckWith locking holdingFile fileGoneVault).1 fileGoneVault).2.events =
        [.removed [b] .file] := by
  decide

theorem sat_recheck_events :
    WatchOK mixed ∧ VaultOK mixedVault ∧ FreedApart mixed mixedVault ∧ NoLockedMove mixed mixedVault ∧
      agreesOutside (mixed.unreadable ++ mixedVault.locked) mixed.state.table mixedVault.entries = true :=
  sat_recheck_frees

def nestedUnlocked : Vault := ⟨world mixedDisk, [[z]]⟩

theorem nested_unlocked_ok : VaultOK nestedUnlocked := vault_ok _ (by decide) rfl (by decide) (by decide)

theorem sat_recheck_frees_nested_unlocks :
    WatchOK nestedSeen ∧ VaultOK nestedUnlocked ∧ FreedApart nestedSeen nestedUnlocked ∧
      NoLockedMove nestedSeen nestedUnlocked ∧
      agreesOutside (nestedSeen.unreadable ++ nestedUnlocked.locked) nestedSeen.state.table
        nestedUnlocked.entries = true :=
  ⟨nested_seen_ok, nested_unlocked_ok, by unfold FreedApart; decide, by unfold NoLockedMove; decide, by decide⟩

theorem correct_recheck_frees_nested_unlocks :
    (recheckWith locking nestedSeen nestedUnlocked).1.unreadable = [[z]] ∧
      (recheckWith locking nestedSeen nestedUnlocked).2.rescanned = [[d, e], [d]] ∧
      find (recheckWith locking nestedSeen nestedUnlocked).1.state.table [d, e, x] = some (file 14 1) ∧
      find (recheckWith locking nestedSeen nestedUnlocked).1.state.table [d, e, c] = some (file 12 7) ∧
      (recheckWith locking nestedSeen nestedUnlocked).2.events.Perm
        [.created [d, b] .file, .created [d, e, x] .file, .changed [d, a] .file, .changed [d, e, c] .file,
          .removed [b] .file] := by
  decide

theorem sat_batch_frees_like_recheck :
    WatchOK mixed ∧ VaultOK mixedVault ∧ FreedApart mixed mixedVault ∧
      agreesOutside (mixed.unreadable ++ mixedVault.locked) mixed.state.table mixedVault.entries = true ∧
      (∀ u ∈ freedOf mixed mixedVault, reaches editFreed u = true) ∧
      (∀ t ∈ editFreed.touched ++ editFreed.rescan, within (freedOf mixed mixedVault) t = true) :=
  ⟨mixed_ok, mixed_vault_ok, by unfold FreedApart; decide, by decide, by decide, by decide⟩

theorem correct_batch_holds_a_gone_file_like_recheck :
    (handleWith locking mixed mixedVault editFreed).1.unreadable = [[z], [b], [d, e]] ∧
      (handleWith locking mixed mixedVault editFreed).1.pending = [[b]] ∧
      (handleWith locking mixed mixedVault editFreed).1.timer = true ∧
      (handleWith locking mixed mixedVault editFreed).2.rescanned = [[d]] ∧
      (handleWith locking mixed mixedVault editFreed).2.events = [.created [d, b] .file, .changed [d, a] .file] ∧
      find (handleWith locking mixed mixedVault editFreed).1.state.table [d, a] = some (file 10 2) ∧
      find (handleWith locking mixed mixedVault editFreed).1.state.table [b] = some (file 11 1) := by
  decide

theorem correct_batch_removes_a_pending_gone_file_like_recheck :
    (handleWith locking mixedSeen mixedVault editFreed).1.unreadable = [[z], [d, e]] ∧
      (handleWith locking mixedSeen mixedVault editFreed).1.pending = [] ∧
      (handleWith locking mixedSeen mixedVault editFreed).2.events =
        [.created [d, b] .file, .changed [d, a] .file, .removed [b] .file] ∧
      find (handleWith locking mixedSeen mixedVault editFreed).1.state.table [b] = none := by
  decide

def mixedOutside : Vault :=
  ⟨world ((mixedDisk.filter (·.1 != [x])) ++ [([x], file 13 2)]), [[z], [d, e]]⟩
def editBoth : Batch := ⟨[[d, a], [b], [x]], []⟩

theorem mixed_outside_ok : VaultOK mixedOutside := vault_ok _ (by decide) rfl (by decide) (by decide)

theorem sat_mixed_batch_composes :
    WatchOK mixed ∧ VaultOK mixedOutside ∧ FreedApart mixed mixedOutside ∧ NoLockedMove mixed mixedOutside ∧
      (∀ u ∈ freedOf mixed mixedOutside, reaches editBoth u = true) ∧
      (∀ t ∈ (outsideOf (freedOf mixed mixedOutside) editBoth).touched ++
          (outsideOf (freedOf mixed mixedOutside) editBoth).rescan,
        ∀ y ∈ mixed.unreadable ++ mixedOutside.locked, related t y = false) ∧
      agreesOutside (mixed.unreadable ++ mixedOutside.locked ++
        (outsideOf (freedOf mixed mixedOutside) editBoth).touched ++
        (outsideOf (freedOf mixed mixedOutside) editBoth).rescan) mixed.state.table mixedOutside.entries = true ∧
      (∀ f ∈ mixed.state.table ++ mixedOutside.entries, ∀ g ∈ mixed.state.table ++ mixedOutside.entries,
        within (freedOf mixed mixedOutside) f.1 = true →
        within ((outsideOf (freedOf mixed mixedOutside) editBoth).touched ++
          (outsideOf (freedOf mixed mixedOutside) editBoth).rescan) g.1 = true → f.2.ino ≠ g.2.ino) :=
  ⟨mixed_ok, mixed_outside_ok, by unfold FreedApart; decide, by unfold NoLockedMove; decide, by decide, by decide,
    by decide, by decide⟩

theorem correct_mixed_batch_keeps_the_outside_edit :
    (handleWith locking mixed mixedOutside editBoth).2.events.Perm
      [.changed [x] .file, .created [d, b] .file, .changed [d, a] .file] ∧
      find (handleWith locking mixed mixedOutside editBoth).1.state.table [x] = some (file 13 2) := by
  decide

def openEdited : Vault := ⟨world editedOutside, []⟩
def insideEdited : Vault := ⟨world editedInside, [[d]]⟩

theorem open_edited_ok : VaultOK openEdited := vault_ok _ (by decide) rfl (by decide) (by decide)
theorem inside_edited_ok : VaultOK insideEdited := vault_ok _ (by decide) rfl (by decide) (by decide)

theorem sat_plain_when_nothing_locked : idle.unreadable = [] ∧ openEdited.locked = [] := ⟨rfl, rfl⟩

theorem correct_plain_batch_reports_the_edit :
    (handleWith locking idle openEdited editB).2.events = [.changed [b] .file] := by
  decide

theorem sat_batch_hides_the_set : WatchOK holding ∧ VaultOK insideEdited := ⟨holding_ok, inside_edited_ok⟩

theorem correct_locked_edit_is_silent : (handleWith locking holding insideEdited editInside).2.events = [] := by
  decide

def preMove : Table := [([d], dir 20), ([d, a], file 10 1), ([d, e], file 12 1), ([b], file 11 1)]
def postMove : Table := [([z], dir 20), ([z, a], file 10 2), ([z, e], file 12 1), ([b], file 11 1)]
def heldBeforeMove : Watching := ⟨⟨preMove, []⟩, [[d]], true, []⟩
def movedVault : Vault := ⟨world postMove, [[z]]⟩
def movedUnlocked : Vault := ⟨world postMove, []⟩
def moveReport : Batch := ⟨[[d], [z]], []⟩
def reusedVault : Vault := ⟨world (postMove ++ [([d], dir 40), ([d, x], file 41 1)]), [[z]]⟩

def heldFileBeforeMove : Watching := ⟨⟨fileShadow, []⟩, [[b]], true, []⟩
def fileMovedVault : Vault := ⟨world [([x], file 13 1), ([c], file 11 2)], [[c]]⟩
def fileMoveReport : Batch := ⟨[[b], [c]], []⟩

theorem held_before_move_ok : WatchOK heldBeforeMove := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem moved_vault_ok : VaultOK movedVault := vault_ok _ (by decide) rfl (by decide) (by decide)
theorem reused_vault_ok : VaultOK reusedVault := vault_ok _ (by decide) rfl (by decide) (by decide)
theorem file_moved_vault_ok : VaultOK fileMovedVault := vault_ok _ (by decide) rfl (by decide) (by decide)

def readBeforeMove : Watching := ⟨⟨preMove, []⟩, [], false, []⟩
def readFileBeforeMove : Watching := ⟨⟨fileShadow, []⟩, [], false, []⟩

theorem read_before_move_ok : WatchOK readBeforeMove := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem sat_locked_rename : LockedRename heldBeforeMove movedVault moveReport [d] [z] :=
  ⟨⟨held_before_move_ok, moved_vault_ok, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide⟩, by decide⟩

theorem sat_locked_file_rename : LockedRename heldFileBeforeMove fileMovedVault fileMoveReport [b] [c] :=
  ⟨⟨holding_file_ok, file_moved_vault_ok, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide⟩, by decide⟩

theorem sat_lock_then_rename : LockedRename readBeforeMove movedVault moveReport [d] [z] :=
  ⟨⟨read_before_move_ok, moved_vault_ok, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide⟩, by decide⟩

theorem sat_lock_then_rename_a_file : LockedRename readFileBeforeMove fileMovedVault fileMoveReport [b] [c] :=
  ⟨⟨idle_file_ok, file_moved_vault_ok, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide⟩, by decide⟩

theorem sat_lock_then_rename_refreshes_on_unlock :
    LockedRename readBeforeMove movedVault moveReport [d] [z] ∧
      (∀ y ∈ readBeforeMove.unreadable, [d].isPrefixOf y = false → y ∈ movedVault.locked) ∧
      movedUnlocked.world = movedVault.world ∧ movedUnlocked.locked = movedVault.locked.erase [z] ∧
      (∀ p ∈ keys movedVault.entries ++ (keys readBeforeMove.state.table).map (moveUnder [d] [z]),
        [z].isPrefixOf p = true → (find movedVault.entries p).map (fun n => (n.ino, n.kind)) =
          (find readBeforeMove.state.table (moveUnder [z] [d] p)).map (fun n => (n.ino, n.kind))) :=
  ⟨sat_lock_then_rename, by decide, rfl, by decide, by decide⟩

theorem correct_lock_then_rename_moves_the_notes :
    (handleWith locking readBeforeMove movedVault moveReport).1.unreadable = [[z]] ∧
      (handleWith locking readBeforeMove movedVault moveReport).1.timer = true ∧
      (handleWith locking readBeforeMove movedVault moveReport).2.events =
        [.renamed [d] [z] .dir false, .renamed [d, a] [z, a] .file false, .renamed [d, e] [z, e] .file false] ∧
      find (handleWith locking readBeforeMove movedVault moveReport).1.state.table [z, a] = some (file 10 1) ∧
      find (handleWith locking readBeforeMove movedVault moveReport).1.state.table [d, a] = none ∧
      (recheckWith locking (handleWith locking readBeforeMove movedVault moveReport).1 movedUnlocked).2.events =
        [.changed [z, a] .file] := by
  decide

theorem correct_lock_then_rename_moves_a_file :
    (handleWith locking readFileBeforeMove fileMovedVault fileMoveReport).1.unreadable = [[c]] ∧
      (handleWith locking readFileBeforeMove fileMovedVault fileMoveReport).2.events =
        [.renamed [b] [c] .file false] ∧
      find (handleWith locking readFileBeforeMove fileMovedVault fileMoveReport).1.state.table [c] =
        some (file 11 1) ∧
      find (handleWith locking readFileBeforeMove fileMovedVault fileMoveReport).1.state.table [b] = none := by
  decide

def linkedPreMove : Table := [([d], dir 20), ([d, a], file 10 1), ([d, e], file 10 1), ([b], file 11 1)]
def linkedPostMove : Table := [([z], dir 20), ([z, a], file 10 1), ([z, e], file 10 1), ([b], file 11 1)]
def heldLinkedBeforeMove : Watching := ⟨⟨linkedPreMove, []⟩, [[d]], true, []⟩
def idleLinkedBeforeMove : Watching := ⟨⟨linkedPreMove, []⟩, [], false, []⟩
def linkedMovedVault : Vault := ⟨world linkedPostMove, [[z]]⟩
def linkedMovedOpen : Vault := ⟨world linkedPostMove, []⟩

theorem correct_linked_notes_in_a_locked_move_are_removed_and_created :
    (handleWith locking heldLinkedBeforeMove linkedMovedVault moveReport).2.events =
      [.renamed [d] [z] .dir false, .created [z, a] .file, .created [z, e] .file, .removed [d, a] .file,
        .removed [d, e] .file] ∧
      (handleWith locking idleLinkedBeforeMove linkedMovedVault moveReport).2.events =
        (handleWith locking heldLinkedBeforeMove linkedMovedVault moveReport).2.events ∧
      (handleWith locking idleLinkedBeforeMove linkedMovedOpen moveReport).2.events =
        (handleWith locking heldLinkedBeforeMove linkedMovedVault moveReport).2.events ∧
      (handleWith locking heldLinkedBeforeMove linkedMovedVault moveReport).1.unreadable = [[z]] ∧
      (handleWith locking idleLinkedBeforeMove linkedMovedVault moveReport).1.unreadable = [[z]] := by
  decide

theorem sat_moved_refreshes_on_unlock :
    LockedRename heldBeforeMove movedVault moveReport [d] [z] ∧
      (∀ y ∈ heldBeforeMove.unreadable, [d].isPrefixOf y = false → y ∈ movedVault.locked) ∧
      movedUnlocked.world = movedVault.world ∧ movedUnlocked.locked = movedVault.locked.erase [z] ∧
      (∀ p ∈ keys movedVault.entries ++ (keys heldBeforeMove.state.table).map (moveUnder [d] [z]),
        [z].isPrefixOf p = true → (find movedVault.entries p).map (fun n => (n.ino, n.kind)) =
          (find heldBeforeMove.state.table (moveUnder [z] [d] p)).map (fun n => (n.ino, n.kind))) :=
  ⟨sat_locked_rename, by decide, rfl, by decide, by decide⟩

theorem sat_old_path_is_free :
    LockedRename heldBeforeMove movedVault moveReport [d] [z] ∧ VaultOK reusedVault ∧
      reusedVault.locked = movedVault.locked ∧
      (∀ p ∈ keys movedVault.entries ++ keys reusedVault.entries, [d].isPrefixOf p = false →
        find reusedVault.entries p = find movedVault.entries p) ∧
      (∀ f ∈ reusedVault.entries, [d].isPrefixOf f.1 = true →
        ∀ g ∈ heldBeforeMove.state.table, g.2.ino ≠ f.2.ino) :=
  ⟨sat_locked_rename, reused_vault_ok, rfl, by decide, by decide⟩

theorem correct_locked_rename_moves_the_notes :
    (handleWith locking heldBeforeMove movedVault moveReport).1.unreadable = [[z]] ∧
      (handleWith locking heldBeforeMove movedVault moveReport).2.events =
        [.renamed [d] [z] .dir false, .renamed [d, a] [z, a] .file false, .renamed [d, e] [z, e] .file false] ∧
      find (handleWith locking heldBeforeMove movedVault moveReport).1.state.table [z, a] = some (file 10 1) ∧
      find (handleWith locking heldBeforeMove movedVault moveReport).1.state.table [d, a] = none := by
  decide

theorem correct_locked_file_rename_moves_the_note :
    (handleWith locking heldFileBeforeMove fileMovedVault fileMoveReport).1.unreadable = [[c]] ∧
      (handleWith locking heldFileBeforeMove fileMovedVault fileMoveReport).2.events =
        [.renamed [b] [c] .file false] ∧
      find (handleWith locking heldFileBeforeMove fileMovedVault fileMoveReport).1.state.table [c] =
        some (file 11 1) := by
  decide

theorem correct_moved_notes_refresh_as_changed :
    (recheckWith locking (handleWith locking heldBeforeMove movedVault moveReport).1 movedUnlocked).2.events =
      [.changed [z, a] .file] ∧
      (recheckWith locking (handleWith locking heldBeforeMove movedVault moveReport).1 movedUnlocked).1.unreadable =
        [] := by
  decide

theorem correct_new_folder_at_the_old_path :
    (handleWith locking (handleWith locking heldBeforeMove movedVault moveReport).1 reusedVault
      ⟨[[d]], []⟩).2.events =
      [.created [d] .dir, .created [d, x] .file] ∧
      (handleWith locking (handleWith locking heldBeforeMove movedVault moveReport).1 reusedVault
        ⟨[[d]], []⟩).1.unreadable = [[z]] ∧
      find (handleWith locking (handleWith locking heldBeforeMove movedVault moveReport).1 reusedVault
        ⟨[[d]], []⟩).1.state.table [z, a] = some (file 10 1) := by
  decide

theorem sat_timer_follows_set :
    holding.timer = !holding.unreadable.isEmpty ∧ (∀ y ∈ holding.pending, y ∈ holding.unreadable) ∧
      holdingFile.timer = !holdingFile.unreadable.isEmpty ∧
      (∀ y ∈ holdingFile.pending, y ∈ holdingFile.unreadable) :=
  ⟨rfl, by decide, rfl, by decide⟩

theorem correct_timer_stays_armed_while_a_path_is_pending :
    (beatWith locking holdingFile fileGoneVault .tick).1.timer = true ∧
      (beatWith locking holdingFile fileGoneVault .tick).1.pending = [[b]] ∧
      (beatWith locking (beatWith locking holdingFile fileGoneVault .tick).1 fileGoneVault .tick).1.timer =
        false := by
  decide

theorem correct_timer_stops_after_the_last_folder_reads :
    (beatWith locking holding unlockedVault .tick).1.timer = false ∧
      (beatWith locking holding lockedEdited (.batch editB)).1.timer = true := by
  decide

theorem sat_armed_tick_rechecks : holding.timer = true := rfl

theorem sat_idle_tick_is_silent : idle.timer = false := rfl

theorem correct_idle_tick_sends_nothing : (beatWith locking idle openVault .tick).2.2.isNone = true := by
  decide

theorem sat_own_then_recheck :
    WatchOK holding ∧ VaultOK lockedVault ∧ holding.state.doubted = [] ∧
      agreesOutside (holding.unreadable ++ lockedVault.locked) holding.state.table lockedVault.entries = true ∧
      ownFits lockedVault.entries overwriteB = true ∧
      ownStaysOut (holding.unreadable ++ lockedVault.locked) holding.state.table lockedVault.entries overwriteB = true ∧
      applyOwn overwriteB lockedVault.entries overwriteStamp = some overwritten ∧ diskWF overwritten = true :=
  ⟨holding_ok, locked_vault_ok, rfl, by decide, by decide, by decide, by decide, by decide⟩

theorem correct_own_write_stays_out_of_the_recheck :
    (recheckWith locking (beatWith locking holding lockedVault (.own overwriteB overwriteStamp)).1
      (beatWith locking holding lockedVault (.own overwriteB overwriteStamp)).2.1).2.events = [] ∧
      (recheckWith locking holding lockedVault).2.events = [] ∧
      (recheckWith locking holding lockedVault).1.unreadable = [[d]] := by
  decide

def zOnly : Batch := ⟨[[z]], []⟩

theorem sat_recheck_then_rename :
    HeldRename heldBeforeMove movedVault [d] [z] ∧ RenameBatch moveReport [d] [z] ∧ RenameBatch zOnly [d] [z] :=
  ⟨⟨sat_locked_rename.1, by decide, by decide, by decide⟩, sat_locked_rename.2.1, ⟨by decide, by decide⟩⟩

theorem correct_recheck_then_rename_moves_the_notes :
    (recheckWith locking heldBeforeMove movedVault).1.unreadable = [[d]] ∧
      (recheckWith locking heldBeforeMove movedVault).1.pending = [[d]] ∧
      (recheckWith locking heldBeforeMove movedVault).1.timer = true ∧
      (recheckWith locking heldBeforeMove movedVault).1.state.table = preMove ∧
      (recheckWith locking heldBeforeMove movedVault).2.events = [] ∧
      (handleWith locking (recheckWith locking heldBeforeMove movedVault).1 movedVault moveReport).1.unreadable =
        [[z]] ∧
      (handleWith locking (recheckWith locking heldBeforeMove movedVault).1 movedVault moveReport).1.pending = [] ∧
      (handleWith locking (recheckWith locking heldBeforeMove movedVault).1 movedVault moveReport).2.events =
        [.renamed [d] [z] .dir false, .renamed [d, a] [z, a] .file false, .renamed [d, e] [z, e] .file false] ∧
      (handleWith locking (recheckWith locking heldBeforeMove movedVault).1 movedVault zOnly).2.events =
        [.renamed [d] [z] .dir false, .renamed [d, a] [z, a] .file false, .renamed [d, e] [z, e] .file false] ∧
      find (handleWith locking (recheckWith locking heldBeforeMove movedVault).1 movedVault zOnly).1.state.table
        [z, a] = some (file 10 1) ∧
      find (handleWith locking (recheckWith locking heldBeforeMove movedVault).1 movedVault zOnly).1.state.table
        [d, a] = none := by
  decide

def busyDisk : Table := [([z], dir 20), ([z, a], file 10 2), ([z, e], file 12 1), ([b], file 11 2)]
def busyVault : Vault := ⟨world busyDisk, [[z]]⟩
def editOutsideB : Batch := ⟨[[b]], []⟩
def busyReport : Batch := ⟨moveReport.touched ++ editOutsideB.touched, moveReport.rescan ++ editOutsideB.rescan⟩

theorem busy_vault_ok : VaultOK busyVault := vault_ok _ (by decide) rfl (by decide) (by decide)

theorem sat_locked_rename_beside_an_edit : LockedRename heldBeforeMove busyVault moveReport [d] [z] :=
  ⟨⟨held_before_move_ok, busy_vault_ok, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩

theorem sat_lock_then_rename_beside_an_edit : LockedRename readBeforeMove busyVault moveReport [d] [z] :=
  ⟨⟨read_before_move_ok, busy_vault_ok, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩

theorem sat_locked_rename_composes :
    OutsideOf heldBeforeMove busyVault editOutsideB [d] [z] ∧ OutsideOf readBeforeMove busyVault editOutsideB [d] [z] :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

theorem correct_locked_rename_beside_an_edit :
    (handleWith locking heldBeforeMove busyVault busyReport).2.events =
      [.renamed [d] [z] .dir false, .renamed [d, a] [z, a] .file false, .renamed [d, e] [z, e] .file false,
        .changed [b] .file] ∧
      (handleWith locking readBeforeMove busyVault busyReport).2.events =
        [.renamed [d] [z] .dir false, .renamed [d, a] [z, a] .file false, .renamed [d, e] [z, e] .file false,
          .changed [b] .file] ∧
      (handleWith locking heldBeforeMove busyVault busyReport).1.unreadable = [[z]] ∧
      find (handleWith locking heldBeforeMove busyVault busyReport).1.state.table [z, a] = some (file 10 1) ∧
      find (handleWith locking heldBeforeMove busyVault busyReport).1.state.table [b] = some (file 11 2) := by
  decide

theorem sat_root_rescan_moves :
    RenameCore heldBeforeMove movedVault [d] [z] ∧
      (∀ y ∈ heldBeforeMove.unreadable, [d].isPrefixOf y = false → y ∈ movedVault.locked) ∧
      (∀ y ∈ movedVault.locked, y ≠ [z] → y ∈ heldBeforeMove.unreadable) ∧
      (∀ y ∈ movedVault.locked, y ≠ [z] →
        sameObject correct (find heldBeforeMove.state.table [d]) (find movedVault.entries y) = false) ∧
      agreesOutside ([d] :: heldBeforeMove.unreadable ++ movedVault.locked) heldBeforeMove.state.table
        movedVault.entries = true ∧
      RenameCore readBeforeMove movedVault [d] [z] ∧
      agreesOutside ([d] :: readBeforeMove.unreadable ++ movedVault.locked) readBeforeMove.state.table
        movedVault.entries = true :=
  ⟨sat_locked_rename.1, by decide, by decide, by decide, by decide, sat_lock_then_rename.1, by decide⟩

theorem correct_root_rescan_moves_the_notes :
    (handleWith locking heldBeforeMove movedVault wholeVault).2.events =
      [.renamed [d] [z] .dir false, .renamed [d, a] [z, a] .file false, .renamed [d, e] [z, e] .file false] ∧
      (handleWith locking heldBeforeMove movedVault wholeVault).2.rescanned = [[]] ∧
      (handleWith locking heldBeforeMove movedVault wholeVault).1.unreadable = [[z]] ∧
      (handleWith locking readBeforeMove movedVault wholeVault).2.events =
        [.renamed [d] [z] .dir false, .renamed [d, a] [z, a] .file false, .renamed [d, e] [z, e] .file false] := by
  decide

def lookPostMove (i : Nat) : Option Path :=
  if i = 20 then some [z] else if i = 10 then some [z, a] else if i = 12 then some [z, e]
  else if i = 11 then some [b] else none

def lookedVault : Vault := ⟨⟨{ noLocate postMove with locate := some lookPostMove }, fun _ => 0⟩, [[z]]⟩
def oldPathOnly : Batch := ⟨[[d]], []⟩

theorem looked_vault_ok : VaultOK lookedVault := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro f i q hf hq
  simp only [lookedVault, Option.some.injEq] at hf
  subst hf
  unfold lookPostMove at hq
  split at hq
  · cases hq; subst_vars; exact ⟨dir 20, by decide, rfl⟩
  split at hq
  · cases hq; subst_vars; exact ⟨file 10 2, by decide, rfl⟩
  split at hq
  · cases hq; subst_vars; exact ⟨file 12 1, by decide, rfl⟩
  split at hq
  · cases hq; subst_vars; exact ⟨file 11 1, by decide, rfl⟩
  cases hq

theorem sat_batch_hides_an_unreached_move : WatchOK readBeforeMove ∧ VaultOK lookedVault :=
  ⟨read_before_move_ok, looked_vault_ok⟩

theorem correct_unreached_lock_stays_hidden :
    (handleWith locking readBeforeMove lookedVault oldPathOnly).2.events =
      [.removed [d] .dir, .removed [d, a] .file, .removed [d, e] .file] ∧
      (handleWith locking readBeforeMove lookedVault oldPathOnly).1.unreadable = [] := by
  decide

def nestedPreMove : Table := [([d], dir 20), ([d, e], dir 21), ([d, e, a], file 10 1), ([b], file 11 1)]
def nestedPostMove : Table := [([z], dir 20), ([z, e], dir 21), ([z, e, a], file 10 1), ([b], file 11 1)]
def heldNestedBeforeMove : Watching := ⟨⟨nestedPreMove, []⟩, [[d], [d, e]], true, []⟩
def nestedMovedVault : Vault := ⟨world nestedPostMove, [[z]]⟩

theorem held_nested_before_move_ok : WatchOK heldNestedBeforeMove :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem nested_moved_vault_ok : VaultOK nestedMovedVault := vault_ok _ (by decide) rfl (by decide) (by decide)

theorem sat_nested_rename_core : RenameCore heldNestedBeforeMove nestedMovedVault [d] [z] :=
  ⟨held_nested_before_move_ok, nested_moved_vault_ok, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

theorem sat_nested_locked_rename : LockedRename heldNestedBeforeMove nestedMovedVault moveReport [d] [z] :=
  ⟨sat_nested_rename_core, ⟨by decide, by decide⟩, by decide⟩

theorem sat_nested_recheck_then_rename :
    HeldRename heldNestedBeforeMove nestedMovedVault [d] [z] ∧ RenameBatch zOnly [d] [z] :=
  ⟨⟨sat_nested_rename_core, by decide, by decide, by decide⟩, ⟨by decide, by decide⟩⟩

theorem correct_nested_set_moves_with_its_folder :
    (recheckWith locking heldNestedBeforeMove nestedMovedVault).1.pending = [[d]] ∧
      (recheckWith locking heldNestedBeforeMove nestedMovedVault).1.unreadable = [[d], [d, e]] ∧
      (handleWith locking (recheckWith locking heldNestedBeforeMove nestedMovedVault).1 nestedMovedVault
        zOnly).1.unreadable = [[z]] ∧
      (handleWith locking (recheckWith locking heldNestedBeforeMove nestedMovedVault).1 nestedMovedVault
        zOnly).1.pending = [] ∧
      (handleWith locking (recheckWith locking heldNestedBeforeMove nestedMovedVault).1 nestedMovedVault
        zOnly).2.events =
        [.renamed [d] [z] .dir false, .renamed [d, e] [z, e] .dir false, .renamed [d, e, a] [z, e, a] .file false] ∧
      (handleWith locking heldNestedBeforeMove nestedMovedVault moveReport).1.unreadable = [[z]] ∧
      (handleWith locking heldNestedBeforeMove nestedMovedVault moveReport).2.events =
        [.renamed [d] [z] .dir false, .renamed [d, e] [z, e] .dir false, .renamed [d, e, a] [z, e, a] .file false] := by
  decide

def zBusy : Batch := ⟨[[z], [b]], []⟩

theorem z_busy_is_the_rename_and_the_edit :
    zBusy = ⟨zOnly.touched ++ editOutsideB.touched, zOnly.rescan ++ editOutsideB.rescan⟩ := rfl

theorem sat_recheck_then_rename_composes :
    HeldRename heldBeforeMove busyVault [d] [z] ∧ RenameBatch zOnly [d] [z] ∧
      OutsideOf heldBeforeMove busyVault editOutsideB [d] [z] :=
  ⟨⟨sat_locked_rename_beside_an_edit.1, by decide, by decide, by decide⟩, ⟨by decide, by decide⟩,
    sat_locked_rename_composes.1⟩

theorem correct_pending_move_beside_an_edit :
    (handleWith locking (recheckWith locking heldBeforeMove busyVault).1 busyVault zBusy).2.events =
        [.renamed [d] [z] .dir false, .renamed [d, a] [z, a] .file false, .renamed [d, e] [z, e] .file false,
          .changed [b] .file] ∧
      (handleWith locking (recheckWith locking heldBeforeMove busyVault).1 busyVault zBusy).1.unreadable = [[z]] ∧
      (handleWith locking (recheckWith locking heldBeforeMove busyVault).1 busyVault zBusy).1.pending = [] ∧
      find (handleWith locking (recheckWith locking heldBeforeMove busyVault).1 busyVault zBusy).1.state.table
        [z, a] = some (file 10 1) ∧
      find (handleWith locking (recheckWith locking heldBeforeMove busyVault).1 busyVault zBusy).1.state.table
        [b] = some (file 11 2) := by
  decide

theorem sat_split_rename :
    HeldRename heldBeforeMove movedVault [d] [z] ∧ OldPathBatch oldPathOnly [d] ∧ RenameBatch zOnly [d] [z] ∧
      [d] ∉ zOnly.touched :=
  ⟨sat_recheck_then_rename.1, ⟨by decide, by decide⟩, sat_recheck_then_rename.2.2, by decide⟩

theorem correct_split_rename_moves_the_notes :
    (handleWith locking heldBeforeMove movedVault oldPathOnly).1.unreadable = [[d]] ∧
      (handleWith locking heldBeforeMove movedVault oldPathOnly).1.pending = [[d]] ∧
      (handleWith locking heldBeforeMove movedVault oldPathOnly).1.timer = true ∧
      (handleWith locking heldBeforeMove movedVault oldPathOnly).2.events = [] ∧
      (handleWith locking (handleWith locking heldBeforeMove movedVault oldPathOnly).1 movedVault zOnly).2.events =
        [.renamed [d] [z] .dir false, .renamed [d, a] [z, a] .file false, .renamed [d, e] [z, e] .file false] ∧
      (handleWith locking (handleWith locking heldBeforeMove movedVault oldPathOnly).1 movedVault
        zOnly).1.unreadable = [[z]] ∧
      find (handleWith locking (handleWith locking heldBeforeMove movedVault oldPathOnly).1 movedVault
        zOnly).1.state.table [z, a] = some (file 10 1) := by
  decide

def pendingBeforeMove : Watching := ⟨⟨preMove, []⟩, [[d]], true, [[d]]⟩

theorem pending_before_move_ok : WatchOK pendingBeforeMove := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem sat_unseen_move_is_removed :
    RenameCore pendingBeforeMove movedVault [d] [z] ∧ [d] ∈ pendingBeforeMove.pending ∧
      (∀ y ∈ pendingBeforeMove.unreadable, [d].isPrefixOf y = false → y ∈ movedVault.locked) :=
  ⟨⟨pending_before_move_ok, moved_vault_ok, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩, by decide, by decide⟩

theorem correct_second_recheck_removes_an_unseen_move :
    (recheckWith locking heldBeforeMove movedVault).1.pending = [[d]] ∧
      (recheckWith locking (recheckWith locking heldBeforeMove movedVault).1 movedVault).1.unreadable = [] ∧
      (recheckWith locking (recheckWith locking heldBeforeMove movedVault).1 movedVault).1.pending = [] ∧
      (recheckWith locking (recheckWith locking heldBeforeMove movedVault).1 movedVault).1.timer = false ∧
      (recheckWith locking (recheckWith locking heldBeforeMove movedVault).1 movedVault).2.events =
        [.removed [d] .dir, .removed [d, a] .file, .removed [d, e] .file] ∧
      find (recheckWith locking (recheckWith locking heldBeforeMove movedVault).1 movedVault).1.state.table [z, a] =
        none := by
  decide

def shownBeforeMove : Watching := ⟨⟨preMove, []⟩, [[d], [z]], true, []⟩

theorem correct_a_pending_folder_moves_onto_a_locked_path_already_in_the_set :
    (recheckWith locking shownBeforeMove movedVault).1.pending = [[d]] ∧
      (handleWith locking (recheckWith locking shownBeforeMove movedVault).1 movedVault zOnly).2.events =
        [.renamed [d] [z] .dir false, .renamed [d, a] [z, a] .file false, .renamed [d, e] [z, e] .file false] ∧
      (handleWith locking (recheckWith locking shownBeforeMove movedVault).1 movedVault zOnly).1.unreadable =
        [[z]] ∧
      (handleWith locking shownBeforeMove movedVault moveReport).2.events =
        [.renamed [d] [z] .dir false, .renamed [d, a] [z, a] .file false, .renamed [d, e] [z, e] .file false] ∧
      (handleWith locking shownBeforeMove movedVault moveReport).1.unreadable = [[z]] := by
  decide

end AnthologyWatch.Examples
