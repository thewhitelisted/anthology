import AnthologyWatch.LockSpec
import AnthologyWatch.RunExamples

namespace AnthologyWatch.Examples

theorem vault_ok (v : Vault) (h1 : diskWF v.entries = true) (h2 : v.world.fs.locate = none)
    (h3 : v.locked.Nodup) (h4 : ∀ u ∈ v.locked, wanted u = true ∧ present v u = true) : VaultOK v :=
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

theorem sat_recheck_revives :
    WatchOK holding ∧ VaultOK unlockedVault ∧ holding.unreadable = [d] :: [] ∧
      [d] ∉ unlockedVault.locked ∧ present unlockedVault [d] = true ∧
      (∀ r ∈ ([] : List Path), r ∈ unlockedVault.locked) ∧
      (∀ l ∈ unlockedVault.locked, related [d] l = false) ∧
      agreesOutside (holding.unreadable ++ unlockedVault.locked) holding.state.table unlockedVault.entries = true :=
  ⟨holding_ok, unlocked_vault_ok, rfl, by decide, by decide, by decide, by decide, by decide⟩

theorem correct_recheck_refreshes_the_unlocked_folder :
    (recheckWith locking holding unlockedVault).1.unreadable = [] ∧
      (recheckWith locking holding unlockedVault).2.rescanned = [[d]] ∧
      (recheckWith locking holding unlockedVault).2.unreadable = [] ∧
      find (recheckWith locking holding unlockedVault).1.state.table [d, a] = some (file 10 2) ∧
      (recheckWith locking holding unlockedVault).2.events = [.changed [d, a] .file] := by
  decide

theorem sat_recheck_drops_gone :
    WatchOK holding ∧ VaultOK goneVault ∧ holding.unreadable = [d] :: [] ∧ find goneVault.entries [d] = none ∧
      (∀ r ∈ ([] : List Path), r ∈ goneVault.locked) ∧ (∀ l ∈ goneVault.locked, related [d] l = false) ∧
      agreesOutside (holding.unreadable ++ goneVault.locked) holding.state.table goneVault.entries = true :=
  ⟨holding_ok, gone_vault_ok, rfl, by decide, by decide, by decide, by decide⟩

theorem correct_recheck_removes_the_gone_folder :
    (recheckWith locking holding goneVault).1.unreadable = [] ∧
      (recheckWith locking holding goneVault).2.rescanned = [] ∧
      (recheckWith locking holding goneVault).1.state.table = [([b], file 11 1)] ∧
      (recheckWith locking holding goneVault).2.events = [.removed [d] .dir, .removed [d, a] .file] := by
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
