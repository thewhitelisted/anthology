import StrataIndex.WrongModels

namespace StrataIndex.Examples

open StrataWatch (Path)

def follow (env : Env) (earlier : List Step) (hs : List Handled) : Index :=
  run correct env (earlier ++ stepsOf StrataWatch.normalise env .empty hs)

theorem b1_ignore_name_hidden_from_the_watcher :
    CaughtUp correct gitEnv [scan visibleNote 10] (tick gitHoldsC 20) ∧
      ∀ p ∈ [[a], [d, c]],
        (run correct gitEnv ([scan visibleNote 10] ++ [tick gitHoldsC 20])).rowAt p =
          rowIn (rebuild gitEnv (fun _ => none) gitHoldsC) p :=
  ⟨caught (by decide +kernel), by decide +kernel⟩

theorem b2_recreated_before_removal_is_handled :
    (follow toy [] (leftoverRow.take 2)).rows = [] ∧ (follow toy [] leftoverRow).rows = [] ∧
      (watch StrataWatch.normalise toy (watched StrataWatch.normalise toy .empty (leftoverRow.take 2))
        (.settled (seen [] [[a]]))).2 = none := by decide +kernel

theorem b2_created_after_the_launch_table :
    (follow toy [] (leftoverAtLaunch.take 1)).rows = [] ∧ (follow toy [] leftoverAtLaunch).rows = [] := by
  decide +kernel

theorem b2_deleted_after_the_launch_table :
    (follow toy [] [started readA [] 10]).rows = [⟨[a], none, true, []⟩] ∧
      (follow toy [] [started readA [] 10, settled [] [[a]] [] 20]).rows = [] := by decide +kernel

theorem b2_content_no_longer_matches_the_table :
    (stepWith correct toy (run correct toy [scan readA 10])
      (late [.changed [a] .file] touchedA recreatedA 20)).reads = [] ∧
      (run correct toy [scan readA 10, late [.changed [a] .file] touchedA recreatedA 20]).rows =
        [⟨[a], some oneTask, true, []⟩] ∧
      (run correct toy [scan readA 10, late [.changed [a] .file] touchedA recreatedA 20,
        event (.changed [a] .file) recreatedA 30]).rows = [⟨[a], some twoTasks, false, []⟩] := by
  decide +kernel

theorem b3_own_write_to_a_hard_link :
    (follow toy [] (linkedWrite.take 2)).rows =
        [⟨[a], some twoTasks, false, []⟩, ⟨[b], some twoTasks, false, []⟩] ∧
      (follow toy [] linkedWrite).rows = (follow toy [] (linkedWrite.take 2)).rows := by
  decide +kernel

theorem b4a_replaced_online_then_renamed :
    (run correct toy replaced).rows = [⟨[a], some oneTask, true, []⟩] ∧
      (run correct toy replacedThenMoved).rows = [⟨[b], some oneTask, true, []⟩] := by decide +kernel

theorem b4b_moved_over_a_file_and_edited :
    (run correct toy ((overB movedOverB).take 2)).contentAt [b] = none ∧
      (run correct toy (overB movedOverB)).rows = [⟨[c], some twoTasks, true, []⟩] ∧
      (run correct toy (overB [])).rows = [⟨[c], some oneTask, true, []⟩] := by decide +kernel

theorem b4_two_links_replace_two_notes :
    (run correct toy linkedReplacement).rows =
      [⟨[a], some twoTasks, true, []⟩, ⟨[b], some twoTasks, true, []⟩] := by decide +kernel

theorem b4_evicted_note_passes_through_an_attachment :
    (run correct toy (scan readA 10 :: throughAttachment.take 1)).rows = [] ∧
      (run correct toy (scan readA 10 :: throughAttachment)).rows = [⟨[b], some oneTask, true, []⟩] := by
  decide +kernel

theorem b4_old_file_still_exists_elsewhere :
    (run correct toy [scan readAB 10, scan movedOntoA 20]).rows = [⟨[a], none, true, []⟩] := by
  decide +kernel

theorem unread_online_file_moved_over_a_note_shows_the_note :
    (run correct toy [scan readAB 10,
      late [.changed [a] .file, .removed [b] .file] [([a], evicted 2 1 twoTasks 12)] [] 20]).rows =
        [⟨[a], some oneTask, true, []⟩] := by decide +kernel

theorem deleting_forgets_before_an_online_copy_arrives :
    (run correct toy [scan readA 10, event (.removed [a] .file) [] 20,
      event (.created [a] .file) replacedA 30]).rows = [⟨[a], none, true, []⟩] := by decide +kernel

theorem n1_write_back_moves_the_other_actions :
    (stepWith correct toy (run correct toy [scan editedA 20]) saveA).agenda =
        [.ours [a] (tasksOf toy [a] (some twoTasks)) 0 oneByte] ∧
      (stepWith correct toy (run correct toy [scan editedA 20]) saveA).reads = [] := by
  decide +kernel

theorem n1_same_tick_edit_after_a_write_back :
    (stepWith correct toy (run correct toy [scan readA 10])
      ⟨.own [⟨.changed [a] .file, some (file 1 22 oneTask).stat⟩]
        (some ⟨[a], twoTasks, 22, some (0, oneByte)⟩), [([a], file 1 22 oneTask)], 24⟩).agenda =
      [.ours [a] (tasksOf toy [a] (some twoTasks)) 0 oneByte,
        .external [a] (tasksOf toy [a] (some oneTask))] := by
  decide +kernel

theorem n2_batch_handled_while_unreachable :
    (run correct toy missedEdit).rows = [⟨[a], some oneTask, true, []⟩] ∧
      (run correct toy (missedEdit ++ [tick editedA 30])).rows = [⟨[a], some twoTasks, false, []⟩] := by
  decide +kernel

theorem n3_rules_are_read_and_kept :
    (stepWith correct toy .empty (scan ignoresC 10)).reads = [[gi], [a]] ∧
      contentOf (run correct toy [scan ignoresC 10]) 8 = some c ∧
      (run correct toy [scan ignoresC 10, rulesEvicted]).paths = [[a]] ∧
      (run correct toy [scan ignoresC 10, rulesEvicted, scan ignoresCOnline 30]).paths = [[a]] ∧
      (run correct toy [scan ignoresCOnline 10]).paths = [[a], [d, c]] := by decide +kernel

theorem n4_start_reports_a_table_and_resume_reports_events :
    (watch StrataWatch.normalise toy .empty (.started (seen readA []))).2 =
        some (.startup (stats readA) []) ∧
      (watch StrataWatch.normalise toy ⟨stats readA, []⟩ (.resumed (seen editedA []))).2 =
        some (.batch [⟨.changed [a] .file, some (file 1 12 twoTasks).stat⟩] [[]] []) := by
  decide +kernel

theorem locked_folder_keeps_stale_rows_until_it_opens :
    (follow toy [] (lockedWhileRunning.take 2)).rows = [⟨[d, c], some oneTask, true, []⟩] ∧
      (follow toy [] lockedWhileRunning).rows = [⟨[d, c], some oneTask, false, []⟩] ∧
      (follow toy [scan inFolder 10] (lockedAtLaunch.take 1)).rows =
        [⟨[d, c], some oneTask, true, []⟩] ∧
      (follow toy [scan inFolder 10] lockedAtLaunch).rows = [] := by decide +kernel

theorem visible_but_unindexed_file_takes_a_link :
    ((run correct toy [scan sharpAbsent 10, event (.created [sharp] .file) sharpIgnored 20]).rowAt
        [s]).map (·.links) = some [([sharp], none)] ∧
      ((run correct toy [scan sharpIgnored 10, event (.removed [sharp] .file) sharpAbsent 20]).rowAt
        [s]).map (·.links) = some [([sharp], some [ss])] := by decide +kernel

theorem eviction_and_download :
    (stepWith correct toy (run correct toy [scan readA 10])
      (event (.changed [a] .file) evictedA 20)).writes = [.stale [a] true] ∧
      (run correct toy [scan evictedA 10]).rows = [⟨[a], none, true, []⟩] ∧
      (run correct toy [scan evictedA 10, event (.changed [a] .file) downloadedA 20]).rows =
        [⟨[a], some twoTasks, false, []⟩] := by decide +kernel

theorem chmod_rereads_but_writes_nothing :
    (stepWith correct toy (run correct toy [scan readA 10])
      (event (.changed [a] .file) touchedA 20)).reads = [[a]] ∧
      (stepWith correct toy (run correct toy [scan readA 10])
        (event (.changed [a] .file) touchedA 20)).writes = [] := by decide +kernel

theorem turned_into_a_symlink_leaves :
    (run correct toy [scan readA 10, event (.changed [a] .symlink) turnedSymlink 20]).rows = [] := by
  decide +kernel

end StrataIndex.Examples
