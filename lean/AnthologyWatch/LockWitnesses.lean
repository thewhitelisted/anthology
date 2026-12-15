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

def holding : Watching := ⟨⟨lockedDisk, []⟩, [[d]], true⟩
def idle : Watching := ⟨⟨lockedDisk, []⟩, [], false⟩

def editB : Batch := ⟨[[b]], []⟩
def editInside : Batch := ⟨[[d, a]], []⟩

def overwriteB : Own := .wrote [b] (file 11 2)
def overwriteStamp : Nat → Nat := fun _ => 5
def overwritten : Table := [([d], dir 20), ([d, a], file 10 1), ([b], file 11 2 10)]

theorem holding_ok : WatchOK holding := ⟨by decide, by decide, by decide⟩
theorem idle_ok : WatchOK idle := ⟨by decide, by decide, by decide⟩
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
    WatchOK idle ∧ VaultOK lockedVault ∧
      (∀ u ∈ idle.unreadable, reaches editInside u = true → u ∈ lockedVault.locked) :=
  ⟨idle_ok, locked_vault_ok, by decide⟩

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
def mixed : Watching := ⟨⟨mixedShadow, []⟩, [[z], [d], [b]], true⟩
def mixedVault : Vault := ⟨world mixedDisk, [[z], [d, e]]⟩
def nested : Watching := ⟨⟨mixedShadow, []⟩, [[z], [d, e], [d], [b]], true⟩
def editFreed : Batch := ⟨[[d, a], [b]], []⟩

def fileShadow : Table := [([b], file 11 1), ([x], file 13 1)]
def holdingFile : Watching := ⟨⟨fileShadow, []⟩, [[b]], true⟩
def idleFile : Watching := ⟨⟨fileShadow, []⟩, [], false⟩
def fileLockedVault : Vault := ⟨world [([b], file 11 2), ([x], file 13 1)], [[b]]⟩
def fileUnlockedVault : Vault := ⟨world [([b], file 11 2), ([x], file 13 1)], []⟩
def fileGoneVault : Vault := ⟨world [([x], file 13 1)], []⟩

theorem mixed_ok : WatchOK mixed := ⟨by decide, by decide, by decide⟩
theorem nested_ok : WatchOK nested := ⟨by decide, by decide, by decide⟩
theorem holding_file_ok : WatchOK holdingFile := ⟨by decide, by decide, by decide⟩
theorem idle_file_ok : WatchOK idleFile := ⟨by decide, by decide, by decide⟩
theorem mixed_vault_ok : VaultOK mixedVault := vault_ok _ (by decide) rfl (by decide) (by decide)
theorem file_locked_vault_ok : VaultOK fileLockedVault := vault_ok _ (by decide) rfl (by decide) (by decide)
theorem file_unlocked_vault_ok : VaultOK fileUnlockedVault := vault_ok _ (by decide) rfl (by decide) (by decide)
theorem file_gone_vault_ok : VaultOK fileGoneVault := vault_ok _ (by decide) rfl (by decide) (by decide)

theorem sat_set_learns_a_locked_file :
    WatchOK idleFile ∧ VaultOK fileLockedVault ∧
      (∀ u ∈ idleFile.unreadable, reaches editB u = true → u ∈ fileLockedVault.locked) :=
  ⟨idle_file_ok, file_locked_vault_ok, by decide⟩

theorem correct_set_learns_a_locked_file :
    (handleWith locking idleFile fileLockedVault editB).1.unreadable = [[b]] ∧
      find (handleWith locking idleFile fileLockedVault editB).1.state.table [b] = some (file 11 1) ∧
      (handleWith locking idleFile fileLockedVault editB).2.events = [] := by
  decide

theorem sat_recheck_frees :
    WatchOK mixed ∧ VaultOK mixedVault ∧ FreedApart mixed mixedVault ∧
      agreesOutside (mixed.unreadable ++ mixedVault.locked) mixed.state.table mixedVault.entries = true :=
  ⟨mixed_ok, mixed_vault_ok, by unfold FreedApart; decide, by decide⟩

theorem sat_recheck_frees_a_nested_set :
    WatchOK nested ∧ VaultOK mixedVault ∧ FreedApart nested mixedVault ∧
      agreesOutside (nested.unreadable ++ mixedVault.locked) nested.state.table mixedVault.entries = true :=
  ⟨nested_ok, mixed_vault_ok, by unfold FreedApart; decide, by decide⟩

theorem correct_recheck_keeps_a_nested_path_once :
    (recheckWith locking nested mixedVault).1.unreadable = [[z], [d, e]] ∧
      (recheckWith locking nested mixedVault).2.rescanned = [[d]] := by
  decide

theorem sat_recheck_frees_an_unlocked_file :
    WatchOK holdingFile ∧ VaultOK fileUnlockedVault ∧ FreedApart holdingFile fileUnlockedVault ∧
      agreesOutside (holdingFile.unreadable ++ fileUnlockedVault.locked) holdingFile.state.table
        fileUnlockedVault.entries = true :=
  ⟨holding_file_ok, file_unlocked_vault_ok, by unfold FreedApart; decide, by decide⟩

theorem sat_recheck_frees_a_deleted_file :
    WatchOK holdingFile ∧ VaultOK fileGoneVault ∧ FreedApart holdingFile fileGoneVault ∧
      agreesOutside (holdingFile.unreadable ++ fileGoneVault.locked) holdingFile.state.table
        fileGoneVault.entries = true :=
  ⟨holding_file_ok, file_gone_vault_ok, by unfold FreedApart; decide, by decide⟩

theorem correct_recheck_frees_the_mixed_set :
    (recheckWith locking mixed mixedVault).1.unreadable = [[z], [d, e]] ∧
      (recheckWith locking mixed mixedVault).2.unreadable = [[z], [d, e]] ∧
      (recheckWith locking mixed mixedVault).2.rescanned = [[d]] ∧
      find (recheckWith locking mixed mixedVault).1.state.table [d, a] = some (file 10 2) ∧
      find (recheckWith locking mixed mixedVault).1.state.table [d, b] = some (file 15 1) ∧
      find (recheckWith locking mixed mixedVault).1.state.table [d, e, c] = some (file 12 1) ∧
      find (recheckWith locking mixed mixedVault).1.state.table [d, e, x] = none ∧
      find (recheckWith locking mixed mixedVault).1.state.table [z, a] = some (file 31 1) ∧
      find (recheckWith locking mixed mixedVault).1.state.table [b] = none ∧
      (recheckWith locking mixed mixedVault).2.events =
        [.created [d, b] .file, .changed [d, a] .file, .removed [b] .file] := by
  decide

theorem correct_recheck_refreshes_an_unlocked_file :
    (recheckWith locking holdingFile fileUnlockedVault).1.unreadable = [] ∧
      (recheckWith locking holdingFile fileUnlockedVault).2.rescanned = [[b]] ∧
      find (recheckWith locking holdingFile fileUnlockedVault).1.state.table [b] = some (file 11 2) ∧
      (recheckWith locking holdingFile fileUnlockedVault).2.events = [.changed [b] .file] := by
  decide

theorem correct_recheck_drops_a_deleted_file :
    (recheckWith locking holdingFile fileGoneVault).1.unreadable = [] ∧
      (recheckWith locking holdingFile fileGoneVault).2.rescanned = [] ∧
      (recheckWith locking holdingFile fileGoneVault).1.state.table = [([x], file 13 1)] ∧
      (recheckWith locking holdingFile fileGoneVault).2.events = [.removed [b] .file] := by
  decide

theorem sat_recheck_events :
    WatchOK mixed ∧ VaultOK mixedVault ∧ FreedApart mixed mixedVault ∧
      agreesOutside (mixed.unreadable ++ mixedVault.locked) mixed.state.table mixedVault.entries = true ∧
      (∀ e ∈ mixed.state.table,
        within ((freedOf mixed mixedVault).filter (fun u => !present mixedVault u)) e.1 = true →
        ∀ f ∈ mixedVault.entries, within ((freedOf mixed mixedVault).filter (present mixedVault)) f.1 = true →
          f.2.ino ≠ e.2.ino) :=
  ⟨mixed_ok, mixed_vault_ok, by unfold FreedApart; decide, by decide, by decide⟩

theorem sat_recheck_events_of_files :
    (∀ e ∈ holdingFile.state.table,
        within ((freedOf holdingFile fileUnlockedVault).filter (fun u => !present fileUnlockedVault u)) e.1 = true →
        ∀ f ∈ fileUnlockedVault.entries,
          within ((freedOf holdingFile fileUnlockedVault).filter (present fileUnlockedVault)) f.1 = true →
          f.2.ino ≠ e.2.ino) ∧
      (∀ e ∈ holdingFile.state.table,
        within ((freedOf holdingFile fileGoneVault).filter (fun u => !present fileGoneVault u)) e.1 = true →
        ∀ f ∈ fileGoneVault.entries,
          within ((freedOf holdingFile fileGoneVault).filter (present fileGoneVault)) f.1 = true →
          f.2.ino ≠ e.2.ino) := by
  decide

theorem sat_batch_frees_like_recheck :
    WatchOK mixed ∧ VaultOK mixedVault ∧ FreedApart mixed mixedVault ∧
      agreesOutside (mixed.unreadable ++ mixedVault.locked) mixed.state.table mixedVault.entries = true ∧
      (∀ u ∈ freedOf mixed mixedVault, reaches editFreed u = true) ∧
      (∀ t ∈ editFreed.touched ++ editFreed.rescan, within (freedOf mixed mixedVault) t = true) :=
  ⟨mixed_ok, mixed_vault_ok, by unfold FreedApart; decide, by decide, by decide, by decide⟩

theorem correct_batch_frees_like_recheck :
    (handleWith locking mixed mixedVault editFreed).1.unreadable = [[z], [d, e]] ∧
      (handleWith locking mixed mixedVault editFreed).2.rescanned = [[d]] ∧
      (handleWith locking mixed mixedVault editFreed).2.events =
        [.created [d, b] .file, .changed [d, a] .file, .removed [b] .file] ∧
      find (handleWith locking mixed mixedVault editFreed).1.state.table [d, a] = some (file 10 2) ∧
      find (handleWith locking mixed mixedVault editFreed).1.state.table [b] = none := by
  decide

theorem sat_timer_follows_set : holding.timer = !holding.unreadable.isEmpty ∧ idle.timer = !idle.unreadable.isEmpty :=
  ⟨rfl, rfl⟩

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

end AnthologyWatch.Examples
