import StrataIndex.Examples

namespace StrataIndex.Examples

open StrataWatch (Path Meta)

def mixed : List Step :=
  [scan vault,
    events [.changed [b] .file, .created [gi] .file]
      [([a], file 1 1 oneTask), ([b], evicted 2 1 twoTasks), ([gi], file 8 1 c), ([d], folder 3),
        ([d, c], file 4 1 toB), ([d, b], file 5 1 plain)],
    rootGone, ⟨.rootLost, none⟩,
    rescan []
      [([a], file 1 2 plain 1), ([c], evicted 2 1 twoTasks 10), ([gi], file 8 2 b), ([d], folder 3),
        ([d, c], file 4 1 toB), ([d, b], file 5 1 plain)],
    ⟨.own [[a]], some
      [([a], file 9 3 oneTask 3), ([c], evicted 2 1 twoTasks 10), ([gi], file 8 2 b), ([d], folder 3),
        ([d, c], file 4 1 toB), ([d, b], file 5 1 plain)]⟩]

def mixedDisk : Disk :=
  [([d, b], file 5 1 plain), ([d, c], file 4 1 toB), ([d], folder 3), ([gi], file 8 2 b),
    ([c], evicted 2 1 twoTasks 10), ([a], file 9 3 oneTask 3)]

theorem sat_tracks_vault :
    Laws toy ∧ viewsOK toy mixed = true ∧ diskOK toy mixedDisk = true ∧
      statIdentifiesContent (views mixed) = true ∧ caughtUp toy mixed mixedDisk = true ∧
      nothingOnlineOnly mixedDisk = false ∧
      (run correct toy mixed).contentAt [c] = some twoTasks ∧
      (run correct toy mixed).paths.length = 3 :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_caught_up_is_not_automatic :
    caughtUp toy [scan readA] editedA = false ∧ caughtUp toy [] readA = false ∧
      caughtUp toy [scan readA, event (.changed [b] .file) editedA] editedA = false ∧
      caughtUp toy [scan readA, event (.changed [a] .file) editedA] editedA = true := by
  decide +kernel

theorem sat_tracks_disk_alone :
    Laws toy ∧ viewsOK toy ignoreEdited = true ∧ diskOK toy ignoresC = true ∧
      statIdentifiesContent (views ignoreEdited) = true ∧ caughtUp toy ignoreEdited ignoresC = true ∧
      nothingOnlineOnly ignoresC = true ∧ (run correct toy ignoreEdited).paths = [[a]] :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_arrival_order_free :
    Laws toy ∧ viewsOK toy lowerThenUpper = true ∧ viewsOK toy upperThenLower = true ∧
      diskOK toy spellingsBoth = true ∧ statIdentifiesContent (views lowerThenUpper) = true ∧
      statIdentifiesContent (views upperThenLower) = true ∧
      caughtUp toy lowerThenUpper spellingsBoth = true ∧
      caughtUp toy upperThenLower spellingsBoth = true ∧ nothingOnlineOnly spellingsBoth = true ∧
      (run correct toy lowerThenUpper).paths ≠ (run correct toy upperThenLower).paths :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_walk_order_free :
    Laws toy ∧ diskOK toy spellingsBoth = true ∧ spellingsBoth.Perm spellingsBoth.reverse ∧
      spellingsBoth ≠ spellingsBoth.reverse :=
  ⟨toyLaws, by decide +kernel, spellingsBoth.reverse_perm.symm, by decide +kernel⟩

theorem sat_links_match_rows :
    Laws toy ∧ viewsOK toy caseRenameNewFirst = true ∧
      ((run correct toy caseRenameNewFirst).rowAt [s]).map (·.links) = some [([a], some [A])] :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_reported_paths_follow_disk :
    Laws toy ∧ viewsOK toy ([scan readA] ++ [event (.removed [a] .file) recreatedA]) = true ∧
      statIdentifiesContent
        (views ([scan readA] ++ [event (.removed [a] .file) recreatedA])) = true ∧
      concerns toy (.batch [.removed [a] .file] []) [a] = true ∧
      eligible toy recreatedA [a] = true ∧ lookup recreatedA [a] = some (file 2 5 twoTasks 5) :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_ineligible_leaves :
    Laws toy ∧ viewsOK toy ([scan visibleNote] ++ [event (.created [gi] .file) ignoresC]) = true ∧
      names toy (.batch [.created [gi] .file] []) [d, c] = false ∧
      concerns toy (.batch [.created [gi] .file] []) [d, c] = true ∧
      eligible toy ignoresC [d, c] = false ∧
      ((run correct toy [scan visibleNote]).rowAt [d, c]).isSome = true :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_only_eligible_rows :
    Laws toy ∧ viewsOK toy [scan (linkedPair ++ hiddenNote)] = true ∧
      linkedPair.length + hiddenNote.length = 5 ∧
      ((run correct toy [scan (linkedPair ++ hiddenNote)]).rowAt [a]).isSome = true ∧
      (run correct toy [scan (linkedPair ++ hiddenNote)]).paths = [[a]] :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_root_lost_inert :
    (⟨.rootLost, none⟩ : Step).looked = none ∧ (⟨.rootLost, some []⟩ : Step).looked = none ∧
      rootGone.looked = none ∧ (run correct toy [scan readA]).files ≠ [] := by
  decide +kernel

theorem sat_startup_is_rebuild :
    Laws toy ∧ viewsOK toy ([scan vault] ++ [scan mixedDisk]) = true ∧
      statIdentifiesContent (views ([scan vault] ++ [scan mixedDisk])) = true ∧
      (recalled (run correct toy [scan vault]) mixedDisk).length = 4 :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_reads_only_changed :
    Laws toy ∧ viewsOK toy ([scan vault] ++ [scan mixedDisk]) = true ∧
      (stepWith correct toy (run correct toy [scan vault]) (scan mixedDisk)).reads = [[a]] ∧
      (stepWith correct toy (run correct toy []) (scan vault)).reads.length = 4 :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_never_reads_online_only :
    Laws toy ∧ viewsOK toy ([scan readA] ++ [scan evictedA]) = true ∧
      lookup evictedA [a] = some (evicted 1 1 twoTasks) ∧ (evicted 1 1 twoTasks).dataless = true :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_evicted_rows_survive :
    Laws toy ∧ viewsOK toy ([scan readA] ++ renamedTwice) = true ∧ diskOK toy evictedC = true ∧
      ((run correct toy [scan readA]).rowAt [a]).bind (·.read) = some (⟨1, .file, 1, 0⟩, oneTask) ∧
      (∀ r ∈ (run correct toy [scan readA]).files, r.ino = some 1 →
        r.read = some (⟨1, .file, 1, 0⟩, oneTask)) ∧
      (evictedC :: views renamedTwice).all (evictedIn toy 1) = true ∧
      caughtUp toy ([scan readA] ++ renamedTwice) evictedC = true ∧ inodeAt evictedC [c] = some 1 :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_evicted_rows_survive_rotation :
    Laws toy ∧ viewsOK toy ([scan readThree] ++ rotatedLater) = true ∧ diskOK toy rotated = true ∧
      ((run correct toy [scan readThree]).rowAt [b]).bind (·.read) =
        some (⟨2, .file, 1, 0⟩, twoTasks) ∧
      (∀ r ∈ (run correct toy [scan readThree]).files, r.ino = some 2 →
        r.read = some (⟨2, .file, 1, 0⟩, twoTasks)) ∧
      (rotated :: views rotatedLater).all (evictedIn toy 2) = true ∧
      caughtUp toy ([scan readThree] ++ rotatedLater) rotated = true ∧
      inodeAt rotated [c] = some 2 :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_evicted_after_replace :
    Laws toy ∧ viewsOK toy ([scan readA] ++ [scan replacedA]) = true ∧
      concerns toy .startup [a] = true ∧ eligible toy replacedA [a] = true ∧
      lookup replacedA [a] = some (evicted 7 2 twoTasks) ∧ (evicted 7 2 twoTasks).dataless = true ∧
      ((run correct toy [scan readA]).rowAt [a]).bind (·.read) = some (⟨1, .file, 1, 0⟩, oneTask) ∧
      (∀ r ∈ (run correct toy [scan readA]).files, r.ino ≠ some 7) ∧ holds replacedA 1 = false :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_never_indexed_is_name_only :
    Laws toy ∧ viewsOK toy ([] ++ [scan evictedA]) = true ∧
      concerns toy .startup [a] = true ∧ eligible toy evictedA [a] = true ∧
      lookup evictedA [a] = some (evicted 1 1 twoTasks) ∧ (evicted 1 1 twoTasks).dataless = true ∧
      (∀ r ∈ (run correct toy []).files, r.ino ≠ some 1) ∧
      (((run correct toy []).rowAt [a]).bind (·.ino)).all (holds evictedA) = true :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_never_indexed_moved_onto_indexed :
    Laws toy ∧ viewsOK toy ([scan readAB] ++ [scan movedOntoA]) = true ∧
      concerns toy .startup [a] = true ∧ eligible toy movedOntoA [a] = true ∧
      lookup movedOntoA [a] = some (evicted 2 1 twoTasks 10) ∧
      (∀ r ∈ (run correct toy [scan readAB]).files, r.ino ≠ some 2) ∧
      ((run correct toy [scan readAB]).rowAt [a]).bind (·.ino) = some 1 ∧
      (((run correct toy [scan readAB]).rowAt [a]).bind (·.ino)).all (holds movedOntoA) = true :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_agenda_follows_index :
    Laws toy ∧ viewsOK toy ([scan vault] ++ mixed.tail) = true ∧
      ((run correct toy [scan vault]).tasks toy).length = 4 ∧
      (feedFrom correct toy (run correct toy [scan vault]) mixed.tail).length = 7 ∧
      ((run correct toy ([scan vault] ++ mixed.tail)).tasks toy).length = 4 :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_agenda_changes_exact :
    Laws toy ∧ viewsOK toy ([scan readA] ++ [event (.changed [a] .file) editedA]) = true ∧
      (stepWith correct toy (run correct toy [scan readA])
        (event (.changed [a] .file) editedA)).agenda.map (·.1) = [[a]] :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_writes_only_needed :
    Laws toy ∧ viewsOK toy ([scan beforeCaseRename] ++
        [event (.renamed [a] [A] .file false) afterCaseRename]) = true ∧
      (stepWith correct toy (run correct toy [scan beforeCaseRename])
        (event (.renamed [a] [A] .file false) afterCaseRename)).writes.map Write.subject =
        [([A], 0), ([a], 0), ([s], 2)] :=
  ⟨toyLaws, by decide +kernel⟩

def savedB : Disk := vault.map (fun y => if y.1 = [b] then ([b], file 2 2 oneTask 2) else y)

theorem sat_one_file_update :
    Laws toy ∧ viewsOK toy ([scan vault] ++ [saved [b] savedB]) = true ∧
      [b].getLast? ≠ some toy.ignoreName ∧
      ((run correct toy [scan vault]).rowAt [b]).bind (·.read) = some (⟨2, .file, 1, 0⟩, twoTasks) ∧
      (∀ y ∈ savedB, y.2.stat.ino = 2 → y.1 = [b]) ∧ eligible toy savedB [b] = true ∧
      lookup savedB [b] = some (file 2 2 oneTask 2) ∧ (file 2 2 oneTask 2).dataless = false ∧
      (stepWith correct toy (run correct toy [scan vault]) (saved [b] savedB)).writes.length = 1 :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_quiet_startup :
    Laws toy ∧ viewsOK toy [scan vault] = true ∧ diskOK toy vault = true ∧
      statIdentifiesContent (views [scan vault]) = true ∧ caughtUp toy [scan vault] vault = true ∧
      nothingOnlineOnly vault = true ∧ (run correct toy [scan vault]).files.length = 4 :=
  ⟨toyLaws, by decide +kernel⟩

def launch : Emission := ⟨readA, none, ⟨[], [[]]⟩⟩
def eviction : Emission := ⟨evictedA, none, ⟨[[a]], []⟩⟩
def moving : Emission := ⟨evictedB, none, ⟨[[a], [b]], []⟩⟩

theorem no_locate_is_sound (v : Disk) (b : StrataWatch.Batch) :
    StrataWatch.LocateSound ((⟨v, none, b⟩ : Emission).fs toy) := by
  intro f i q hf
  cases hf

theorem sat_watcher_keeps_index_caught_up :
    (∀ y ∈ [launch, eviction] ++ [moving], StrataWatch.diskWF (stats y.disk) = true ∧
      StrataWatch.LocateSound (y.fs toy)) ∧
      allReported StrataWatch.normalise toy [] ([launch, eviction] ++ [moving]) = true ∧
      statIdentifiesEntry (([launch, eviction] ++ [moving]).map (·.disk)) = true := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  intro y hy
  have hn : ∀ z ∈ [launch, eviction] ++ [moving], StrataWatch.diskWF (stats z.disk) = true := by
    decide +kernel
  refine ⟨hn y hy, ?_⟩
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl <;> exact no_locate_is_sound _ _

end StrataIndex.Examples
