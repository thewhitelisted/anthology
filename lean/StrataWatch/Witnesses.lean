import StrataWatch.Examples

namespace StrataWatch.Examples

theorem noLocate_sound (t : Table) : LocateSound (noLocate t) := by
  intro f i q h
  cases h

def renameLocate : Fs := ⟨renameDisk, some (fun i => if i = 10 then some [b] else none)⟩

theorem renameLocate_sound : LocateSound renameLocate := by
  intro f i q hf hq
  cases hf
  by_cases hi : i = 10
  · subst hi
    simp at hq
    subst hq
    exact ⟨file 10 1 2, by decide, rfl⟩
  · simp [hi] at hq

theorem renameLocate_complete : LocateComplete renameLocate := by
  intro i q m hq hi _
  have hq' : find renameDisk q = some m := hq
  by_cases hb : q = [b]
  · subst hb
    have : m = file 10 1 2 := by
      have h2 : find renameDisk [b] = some (file 10 1 2) := by decide
      rw [h2] at hq'
      exact (Option.some.inj hq').symm
    subst this
    subst hi
    exact ⟨_, [b], rfl, rfl⟩
  · have : find renameDisk q = none := by
      simp [find, renameDisk]
      intro h
      exact absurd h.symm hb
    rw [this] at hq'
    cases hq'

theorem sat_table_sound_touched :
    shadowWF renameShadow ∧ diskWF renameDisk ∧ LocateSound (noLocate renameDisk) ∧
      touchedCovers renameShadow renameDisk (touched [[a], [b]]) :=
  ⟨by decide, by decide, noLocate_sound _, by decide⟩

theorem sat_table_sound_reported :
    shadowWF dirShadow ∧ diskWF dirDisk ∧ LocateSound (noLocate dirDisk) ∧
      reported dirShadow dirDisk (touched [[d], [e]]) ∧
      touchedCovers dirShadow dirDisk (touched [[d], [e]]) = false :=
  ⟨by decide, by decide, noLocate_sound _, by decide, by decide⟩

theorem sat_table_sound_reported_siblings :
    shadowWF siblingShadow ∧ diskWF siblingDisk ∧ reported siblingShadow siblingDisk (touched [[b]]) ∧
      touchedCovers siblingShadow siblingDisk (touched [[b]]) = false :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem sat_shadow_stays_well_formed :
    shadowWF [] ∧ diskWF [([d], dir 20), ([d, a], file 10 1)] ∧
      LocateSound (noLocate [([d], dir 20), ([d, a], file 10 1)]) :=
  ⟨by decide, by decide, noLocate_sound _⟩

theorem sat_rescan_complete :
    shadowWF [] ∧ diskWF [([a], file 10 1)] ∧ LocateSound (noLocate [([a], file 10 1)]) ∧
      ([] : Path) ∈ (⟨[], [[]]⟩ : Batch).rescan ∧ ([] : Path).isPrefixOf [a] ∧ wanted [a] :=
  ⟨by decide, by decide, noLocate_sound _, by decide, by decide, by decide⟩

theorem sat_rename_emitted :
    shadowWF renameShadow ∧ diskWF renameDisk ∧ LocateSound (noLocate renameDisk) ∧
      inodeKinds renameShadow renameDisk ∧
      [a] ∈ (touched [[a], [b]]).touched ∧ [b] ∈ (touched [[a], [b]]).touched ∧
      wanted [a] ∧ wanted [b] ∧ [a] ≠ [b] ∧
      find renameShadow [a] = some (file 10 1) ∧ find renameDisk [b] = some (file 10 1 2) ∧
      (file 10 1 2).ino = (file 10 1).ino ∧ inoAt renameDisk [a] ≠ some 10 ∧
      links renameShadow 10 = [[a]] ∧ links renameDisk 10 = [[b]] ∧ find renameShadow [b] = none := by
  refine ⟨by decide, by decide, noLocate_sound _, ?_⟩
  decide

theorem sat_swap_emitted :
    shadowWF swapShadow ∧ diskWF swapDisk ∧ inodeKinds swapShadow swapDisk ∧
      find swapShadow [a] = some (file 10 1) ∧ find swapShadow [b] = some (file 11 2) ∧
      inoAt swapDisk [a] = some 11 ∧ inoAt swapDisk [b] = some 10 ∧
      links swapShadow 10 = [[a]] ∧ links swapShadow 11 = [[b]] ∧
      links swapDisk 10 = [[b]] ∧ links swapDisk 11 = [[a]] := by
  decide

theorem sat_no_rename_from_live_link :
    shadowWF linkShadow ∧ diskWF linkDisk ∧ (inoAt linkShadow [a]).isSome ∧
      inoAt linkDisk [a] = inoAt linkShadow [a] := by
  decide

theorem sat_hard_link_is_created :
    shadowWF linkShadow ∧ diskWF linkDisk ∧ inodeKinds linkShadow linkDisk ∧
      [b] ∈ (touched [[b]]).touched ∧ wanted [b] ∧ find linkShadow [a] = some (file 10 1) ∧
      links linkShadow 10 = [[a]] ∧ inoAt linkDisk [a] = some 10 ∧ inoAt linkDisk [b] = some 10 ∧
      find linkShadow [b] = none := by
  decide

theorem sat_replace_is_change :
    shadowWF replaceShadow ∧ diskWF replaceDisk ∧ inodeKinds replaceShadow replaceDisk ∧
      find replaceShadow [a] = some (file 10 1) ∧ find replaceShadow [b] = some (file 11 1) ∧
      links replaceShadow 10 = [[a]] ∧ links replaceDisk 10 = [[b]] ∧ find replaceDisk [a] = none ∧
      links replaceDisk 11 = [] := by
  decide

theorem sat_same_path_replace_is_changed :
    shadowWF saveShadow ∧ diskWF saveDisk ∧ find saveShadow [a] = some (file 10 1) ∧
      find saveDisk [a] = some (file 12 2) ∧ links saveShadow 12 = [] ∧ links saveDisk 10 = [] := by
  decide

theorem sat_folder_expansion :
    shadowWF dirShadow ∧ diskWF dirDisk ∧ inodeKinds dirShadow dirDisk ∧ find dirShadow [e] = none ∧
      find dirShadow [d, x, b] = some (file 11 1) ∧ links dirShadow 11 = [[d, x, b]] ∧
      links dirDisk 11 = [[e, x, b]] := by
  decide

theorem sat_quiescent :
    shadowWF saveShadow ∧ diskWF saveShadow ∧ diffPaths saveShadow saveShadow = [] := by
  decide

theorem sat_own_write :
    shadowWF saveShadow ∧ diskWF saveDisk ∧ wanted [a] ∧ agreeExcept saveShadow saveDisk [a] ∧
      find saveDisk [a] = some (file 12 2) ∧ links saveDisk 12 = [[a]] ∧ (file 12 2).kind = .file ∧
      (file 12 2 3).ino = 12 ∧ ((file 12 2 3).stamp ≠ 2 ∨ (file 12 2 3).cstamp ≠ 2) := by
  decide

theorem sat_events_replay :
    shadowWF swapShadow ∧ diskWF swapDisk ∧ inodeKinds swapShadow swapDisk := by
  decide

theorem sat_split_rename_located :
    shadowWF renameShadow ∧ diskWF renameDisk ∧ LocateSound renameLocate ∧
      LocateComplete renameLocate ∧ inodeKinds renameShadow renameDisk ∧
      find renameShadow [a] = some (file 10 1) ∧ inoAt renameDisk [b] = some 10 ∧
      inoAt renameDisk [a] ≠ some 10 ∧ links renameShadow 10 = [[a]] ∧
      links renameDisk 10 = [[b]] ∧ find renameShadow [b] = none :=
  ⟨by decide, by decide, renameLocate_sound, renameLocate_complete, by decide⟩

theorem renameDisk_only_b (y : Path) (h : inoAt renameDisk y = some 10) : y = [b] := by
  by_cases hy : y = [b]
  · exact hy
  · have : inoAt renameDisk y = none := by
      simp [inoAt, find, renameDisk]
      intro h'
      exact absurd h'.symm hy
    rw [this] at h
    cases h

theorem sat_vanished_without_locate :
    shadowWF renameShadow ∧ diskWF renameDisk ∧ (noLocate renameDisk).locate = none ∧
      [a] ∈ (touched [[a]]).touched ∧ wanted [a] ∧ find renameShadow [a] = some (file 10 1) ∧
      find renameDisk [a] = none ∧ links renameShadow 10 = [[a]] ∧
      (∀ y, inoAt renameDisk y = some 10 →
        y ∉ scope correct renameShadow (noLocate renameDisk) (touched [[a]])) := by
  refine ⟨by decide, by decide, rfl, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro y hy
  rw [renameDisk_only_b y hy]
  decide

end StrataWatch.Examples
