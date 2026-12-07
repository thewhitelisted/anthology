import StrataIndex.WrongModels

namespace StrataIndex.Examples

open StrataWatch (Path)

def agrees (steps : List Step) (v : Disk) (ps : List Path) : Bool :=
  ps.all (fun p => (run correct toy steps).rowAt p ==
    (rebuild toy (run correct toy steps).known v).rowAt p)

theorem correct_on_case_rename : agrees caseRenameNewFirst afterCaseRename [[a], [A], [s]] = true ∧
    ((run correct toy caseRenameNewFirst).rowAt [s]).map (·.links) = some [([a], some [A])] := by
  decide +kernel

theorem correct_on_download_of_never_indexed :
    agrees [scan evictedA, event (.changed [a] .file) downloadedA] downloadedA [[a]] = true ∧
      (run correct toy [scan evictedA]).contentAt [a] = none ∧
      (run correct toy [scan evictedA, event (.changed [a] .file) downloadedA]).contentAt [a] =
        some twoTasks := by
  decide +kernel

theorem correct_on_ignore_file_edit :
    agrees ignoreEdited ignoresC [[a], [d, c], [gi]] = true := by decide +kernel

theorem correct_on_edit_missed_while_root_was_gone :
    agrees missedEdit editedA [[a]] = true ∧
      (run correct toy missedEdit).contentAt [a] = some twoTasks := by decide +kernel

theorem correct_on_both_arrival_orders :
    ((run correct toy lowerThenUpper).rowAt [s]).map (·.links) = some [([A], some [A])] ∧
      ((run correct toy upperThenLower).rowAt [s]).map (·.links) = some [([A], some [A])] ∧
      (rebuild toy [] spellingsBoth).rowAt [s] = (rebuild toy [] spellingsBoth.reverse).rowAt [s] := by
  decide +kernel

theorem correct_on_resolved_link_taken_over :
    ((run correct toy [scan onlyLower]).rowAt [s]).map (·.links) = some [([A], some [a])] ∧
      ((run correct toy exactAdded).rowAt [s]).map (·.links) = some [([A], some [A])] ∧
      (stepWith correct toy (run correct toy [scan onlyLower])
        (event (.created [A] .file) spellingsBoth)).writes.map Write.subject =
          [([A], 0), ([s], 2)] := by
  decide +kernel

theorem correct_on_resolved_link_handed_to_a_sibling :
    ((run correct toy [scan spellingsBoth]).rowAt [s]).map (·.links) = some [([A], some [A])] ∧
      ((run correct toy exactRemoved).rowAt [s]).map (·.links) = some [([A], some [a])] := by
  decide +kernel

theorem correct_on_removed_then_recreated :
    (run correct toy [scan readA, event (.removed [a] .file) recreatedA]).contentAt [a] =
      some twoTasks := by decide +kernel

theorem correct_on_rescan_in_other_spelling :
    (run correct toy [scan beforeRescan, rescan [D] rescannedD]).contentAt [d, c] =
      some twoTasks := by decide +kernel

theorem correct_on_ineligible :
    (run correct toy [scan readA, event (.changed [a] .symlink) turnedSymlink]).files = [] ∧
      (run correct toy [scan linkedPair]).paths = [[a]] ∧
      (run correct toy [scan hiddenNote]).files = [] := by decide +kernel

theorem correct_on_root_lost :
    stepWith correct toy (run correct toy [scan readA]) ⟨.rootLost, none⟩ =
        quiet (run correct toy [scan readA]) ∧
      stepWith correct toy (run correct toy [scan readA]) rootGone =
        quiet (run correct toy [scan readA]) := by decide +kernel

theorem correct_on_restored_mtime :
    (run correct toy [scan readA, scan keptMtimeA]).contentAt [a] = some twoTasks := by
  decide +kernel

theorem correct_on_unchanged_startup :
    stepWith correct toy (run correct toy [scan vault]) (scan vault) =
      quiet (run correct toy [scan vault]) := by decide +kernel

theorem correct_on_eviction :
    stepWith correct toy (run correct toy [scan readA]) (scan evictedA) =
      ⟨⟨[{ readRow [a] 1 oneTask with stale := true }]⟩, [],
        [.stat [a] (some (⟨1, .file, 1, 0⟩, oneTask)) true], []⟩ := by decide +kernel

theorem correct_on_evicted_renames :
    (run correct toy ([scan readA] ++ renamedTwice)).files =
        [{ readRow [c] 1 oneTask with stale := true }] ∧
      (run correct toy ([scan readThree] ++ rotatedLater)).contentAt [a] = some plain ∧
      (run correct toy ([scan readThree] ++ rotatedLater)).contentAt [b] = some oneTask ∧
      (run correct toy ([scan readThree] ++ rotatedLater)).contentAt [c] = some twoTasks := by
  decide +kernel

theorem correct_on_evicted_replacement :
    (run correct toy [scan readA, scan replacedA]).files =
        [{ readRow [a] 1 oneTask with stale := true }] ∧
      (run correct toy [scan readAB, scan movedOntoA]).files = [⟨[a], none, true, .empty, []⟩] := by
  decide +kernel

theorem correct_on_removed_file_agenda :
    (stepWith correct toy (run correct toy [scan readA]) (event (.removed [a] .file) [])).agenda =
        [([a], [])] ∧
      (StrataAgenda.run {} ((run correct toy [scan readA]).tasks toy) ⟨2026, 12, 6⟩
        (feedFrom correct toy (run correct toy [scan readA]) [event (.removed [a] .file) []])).view =
        StrataAgenda.agenda [] ⟨2026, 12, 6⟩ := by decide +kernel

theorem correct_on_chmod :
    stepWith correct toy (run correct toy [scan readA]) (event (.changed [a] .file) touchedA) =
      ⟨⟨[{ readRow [a] 1 oneTask with read := some (⟨1, .file, 1, 1⟩, oneTask) }]⟩, [[a]],
        [.stat [a] (some (⟨1, .file, 1, 1⟩, oneTask)) false], []⟩ := by decide +kernel

theorem correct_on_watched_eviction :
    caughtUp toy (watched StrataWatch.normalise toy [] [launch, eviction, moving]) evictedB = true ∧
      (run correct toy (watched StrataWatch.normalise toy [] [launch, eviction, moving])).files =
        [{ readRow [b] 1 oneTask with stale := true }] := by decide +kernel

end StrataIndex.Examples
