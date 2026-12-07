import StrataIndex.WrongModels

namespace StrataIndex.Examples

open StrataWatch (Path Table find)

def follow (env : Env) (earlier : List Step) (hs : List Handled) (W : Watcher := {}) : Index :=
  run correct env (earlier ++ stepsOf W env (run correct env earlier).watch hs)

theorem b1_ignore_name_hidden_from_the_watcher :
    CaughtUp correct gitEnv [scan visibleNote 10] (tick gitHoldsC 20) ∧
      ∀ p ∈ [[a], [d, c]],
        (run correct gitEnv ([scan visibleNote 10] ++ [tick gitHoldsC 20])).rowAt p =
          rowIn (rebuild gitEnv (fun _ => none) gitHoldsC) p :=
  ⟨caught (by decide +kernel), by decide +kernel⟩

theorem b2_recreated_before_removal_is_handled :
    (follow toy [] (leftoverRow.take 2)).rows = [] ∧ (follow toy [] leftoverRow).rows = [] ∧
      (watch {} toy (watched {} toy start (happenings (leftoverRow.take 2)))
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

theorem unread_online_file_moved_over_a_note_is_listed_by_name :
    (run correct toy [scan readAB 10, movedOverNote]).rows = [⟨[a], none, true, []⟩] := by
  decide +kernel

theorem unread_readable_file_keeps_the_replaced_content_until_the_retry :
    (run correct toy (tempSeen ++ [tempOverA])).rows = [⟨[a], some oneTask, true, []⟩] ∧
      (run correct toy (tempSeen ++ [tempOverA, tick [([a], file 5 11 twoTasks 25)] 40])).rows =
        [⟨[a], some twoTasks, false, []⟩] ∧
      (run correct toy (tempSeen ++ [tempOverA, tempEvicted])).rows = [⟨[a], none, true, []⟩] ∧
      (run correct toy [scan readA 10,
        late [.renamed [a] [x] .file false, .created [a] .file] backupBesideA [] 20]).rows =
          [⟨[a], some oneTask, true, []⟩] := by decide +kernel

theorem deleting_forgets_before_an_online_copy_arrives :
    (run correct toy [scan readA 10, event (.removed [a] .file) [] 20,
      event (.created [a] .file) replacedA 30]).rows = [⟨[a], none, true, []⟩] := by decide +kernel

def pendingOf (cfg : Config) (earlier : List Step) (acts : List StrataAgenda.Op) (steps : List Step) :
    StrataAgenda.State :=
  let i := run cfg toy earlier
  StrataAgenda.specRun (i.tasks toy) today (acts ++ agendaOps cfg toy i (steps.map .step))

def completeCThenB : List StrataAgenda.Op := [.act (rowA 60) .done, .act (rowA 20) .done]

def shownOpen (st : StrataAgenda.State) : List Nat :=
  (st.display.filter (fun t => t.status == .open_)).map (·.loc.offset)

theorem b1_outside_edit_absorbed_by_a_write_back :
    (∀ hs ∈ [wroteC heldA, wroteC shiftedA],
      let st := pendingOf correct [scan heldA 5] completeCThenB
        (stepsOf {} toy (run correct toy [scan heldA 5]).watch hs)
      st.pending = [] ∧ shownOpen st = [0, 20, 40]) ∧
    (let st := pendingOf correct [scan heldA 5] completeCThenB
      [event (.changed [a] .file) shiftedA 13, ⟨absorbed.msg, writtenA, 20⟩]
     st.pending = [] ∧ shownOpen st = [0, 20, 40]) ∧
    (let st := pendingOf { baseIsHeld := true } [scan heldA 5] completeCThenB [absorbed]
     st.pending.map (·.loc.offset) = [20] ∧ shownOpen st = [0, 40]) := by
  decide +kernel

theorem b1_note_that_is_no_longer_text :
    (let st := pendingOf correct [scan heldAndB 5]
      (completeCThenB ++ [.act ⟨toyPathId [b], 0⟩ .done]) [{ stoppedOn brokenA notText with view := [] }]
     st.pending.map (·.id) = [2] ∧ st.disk.map (·.loc) = [⟨toyPathId [b], 0⟩]) ∧
    (run correct toy [scan heldA 5, { stoppedOn brokenA notText with view := [] }]).rows =
      [⟨[a], some notText, false, []⟩] := by
  decide +kernel

theorem b1_abort_on_an_unchanged_note_drops_only_its_own_action :
    pendingAfter correct [scan heldA 5] ⟨.own [] (some ⟨[a], .stopped 0 twinsAndC, 16⟩), [], 20⟩ cThenB =
      [(1, rowA 20)] := by decide +kernel

theorem undo_moves_the_other_actions_back :
    pendingAfter correct [scan heldAndB 10] saveA fourPending =
        [(1, rowA 35), (2, rowA 75), (3, ⟨toyPathId [b], 0⟩)] ∧
      (pendingOf correct [scan heldAndB 10]
        [.act (rowA 0) .deferDay, .act (rowA 20) .done, .act (rowA 60) .done] [saveA, undoA]).pending.map
          (fun y => (y.id, y.loc)) = [(1, rowA 20), (2, rowA 60)] := by
  decide +kernel

theorem autosave_drops_the_pending_actions_on_its_note :
    pendingAfter correct [scan heldAndB 10] ⟨.own (reportsBetween (stats heldAndB) (stats deferredAndB))
      (some ⟨[a], .saved twinsLater, 23⟩), [], 24⟩ fourPending = [(3, ⟨toyPathId [b], 0⟩)] := by
  decide +kernel

def renamedToB : Disk := [([b], file 1 1 twinsAndC 12)]
def deferredInB : Disk := [([b], file 2 22 twinsLater)]
def rowB (offset : Nat) : StrataAgenda.Loc := ⟨toyPathId [b], offset⟩

def renameThenWrite (ticket : Nat) : List Life :=
  [.user (.act (rowA 0) .deferDay), .step (event (.renamed [a] [b] .file false) renamedToB 20),
    .user (.act (rowB 60) .done),
    .step ⟨.own (reportsBetween (stats renamedToB) (stats deferredInB))
      (some ⟨[b], .edited ticket twinsAndC twinsLater ⟨19, 0, 15⟩, 23⟩), [], 24⟩]

def agendaAfter (life : List Life) : StrataAgenda.State :=
  let i := run correct toy [scan heldA 10]
  StrataAgenda.specRun (i.tasks toy) today (agendaOps correct toy i life)

def ticketsFitAfter (life : List Life) : Bool :=
  let i := run correct toy [scan heldA 10]
  ticketsFit correct toy i (StrataAgenda.initState (i.tasks toy) today) life

def indexAfter (life : List Life) : Index := run correct toy ([scan heldA 10] ++ Life.steps life)

theorem queued_write_after_a_rename_with_a_fresh_ticket :
    let st := agendaAfter (renameThenWrite 2)
    ticketsFitAfter (renameThenWrite 2) = true ∧
      (agendaAfter ((renameThenWrite 2).take 3)).nextId = 2 ∧
      st.disk = (indexAfter (renameThenWrite 2)).tasks toy ∧ st.disk.map (·.loc) = [rowB 0, rowB 35, rowB 75] ∧
      st.pending.map (fun y => (y.id, y.loc)) = [(1, rowB 75)] ∧ shownOpen st = [0, 35] := by
  decide +kernel

theorem queued_write_after_a_rename_with_the_old_ticket :
    let st := agendaAfter (renameThenWrite 0)
    ticketsFitAfter (renameThenWrite 0) = false ∧
      (indexAfter (renameThenWrite 0)).tasks toy = (indexAfter (renameThenWrite 2)).tasks toy ∧
      st.disk ≠ (indexAfter (renameThenWrite 0)).tasks toy ∧ st.disk.map (·.loc) = [rowB 0, rowB 20, rowB 60] ∧
      st.pending.map (fun y => (y.id, y.loc)) = [(1, rowB 60)] ∧ shownOpen st = [0, 20] := by
  decide +kernel

def linkedNotes (m : Entry) : Disk := [([a], m), ([b], m)]

theorem write_back_through_one_link_drops_actions_under_the_other :
    let before := linkedNotes (file 7 1 twinsAndC)
    let after := linkedNotes (file 7 22 twinsLater)
    let st : StrataAgenda.State :=
      ⟨tasksOf toy [a] (some twinsAndC) ++ tasksOf toy [b] (some twinsAndC), today,
        [⟨0, rowA 0, .deferDay, today, 1⟩, ⟨1, rowA 20, .done, today, 1⟩,
          ⟨2, ⟨toyPathId [b], 20⟩, .done, today, 1⟩],
        [(0, toyPathId [a]), (1, toyPathId [a]), (2, toyPathId [b])], 3⟩
    pendingAfter correct [scan before 10]
      ⟨.own (reportsBetween (stats before) (stats after))
        (some ⟨[a], .edited 0 twinsAndC twinsLater ⟨19, 0, 15⟩, 23⟩), [], 24⟩ st = [(1, rowA 35)] := by
  decide +kernel

theorem same_tick_edit_after_a_write_back :
    (stepWith correct toy (run correct toy [scan heldA 10])
      ⟨.own [⟨.changed [a] .file, some (file 2 22 shifted).stat⟩]
        (some ⟨[a], .edited 0 twinsAndC twinsLater ⟨19, 0, 15⟩, 22⟩), [([a], file 2 22 shifted)],
        24⟩).agenda =
      [.ours [a] (tasksOf toy [a] (some twinsLater)) 0 ⟨19, 0, 15⟩,
        .external [a] (tasksOf toy [a] (some shifted))] := by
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

theorem rules_in_ignored_folders_are_not_read :
    (stepWith correct toy .empty (scan ignoredTree 10)).reads = [[gi], [e, gi], [a]] ∧
      (run correct toy [scan ignoredTree 10]).paths = [[a]] ∧
      (stepWith correct toy (run correct toy [scan ignoredTree 10])
        (event (.removed [gi] .file) (ignoredTree.drop 1) 20)).reads = [[d, gi], [d, c]] := by
  decide +kernel

theorem n4_start_reports_a_table_and_resume_reports_events :
    (watch {} toy start (.started (seen readA []))).2 = some (.startup (stats readA) []) ∧
      (watch {} toy ⟨stats readA, []⟩ (.resumed (seen editedA []))).2 =
        some (.batch [⟨.changed [a] .file, some (file 1 12 twoTasks).stat⟩] [[]] []) := by
  decide +kernel

def staleE : List FileRow := [⟨[e, c], some oneTask, true, []⟩]

theorem b2_watcher_today_reports_the_notes_of_a_moved_locked_folder_removed :
    (watch watcherToday toy knownFolder (.settled (movedLocked [[d], [e]]))).2 =
        some (.batch [⟨.renamed [d] [e] .dir false, some (folder 3).stat⟩, ⟨.removed [d, c] .file, none⟩]
          [] [[e]]) ∧
      (follow toy [] movedInOneBatch watcherToday).rows = [] ∧
      (watch {} toy knownFolder (.settled (movedLocked [[d], [e]]))).2 = some moveSeen.msg := by
  decide +kernel

theorem b2_locked_folder_moved_in_one_batch_or_several_or_while_closed :
    (follow toy [] movedInOneBatch).rows = staleE ∧
      ([1, 2, 3, 4].map (fun n => (follow toy [] (movedAfterLocking.take n)).rows)) =
        [[⟨[d, c], some oneTask, false, []⟩], [⟨[d, c], some oneTask, true, []⟩], staleE, staleE] ∧
      (follow toy [scan inFolder 10] movedWhileClosed).rows = staleE := by decide +kernel

theorem b2_moved_folder_listable_again :
    (follow toy [] (movedInOneBatch ++ [settled folderE [[e]] folderE 30])).rows =
        [⟨[e, c], some oneTask, false, []⟩] ∧
      (stepWith correct toy (follow toy [] movedInOneBatch)
        ⟨.batch [] [] [], folderE, 30⟩).reads = [] ∧
      (follow toy [] (movedInOneBatch ++ [settled relisted [[e]] relisted 50])).rows =
        [⟨[e, c], some twoTasks, false, []⟩, ⟨[e, a], some plain, false, []⟩] ∧
      (follow toy [] (movedInOneBatch ++ [settled onlyE [[e]] onlyE 30])).rows = [] := by
  decide +kernel

def movesOf (known : Disk) (v : Disk) (u : List Path) : Table :=
  (watch {} toy ⟨stats known, []⟩ (.started (seen v [] u))).1.table

theorem b2_nested_folders :
    movesOf twoDeep [([e], folder 3)] [[e]] =
        [([e], (folder 3).stat), ([e, b], (file 6 1 plain).stat), ([e, l], (folder 5).stat),
          ([e, l, c], (file 4 1 oneTask).stat)] ∧
      movesOf twoDeep [([e], folder 3)] [[e], [e, l]] = movesOf twoDeep [([e], folder 3)] [[e]] ∧
      movesOf twoDeep [([e], folder 3), ([e, b], file 6 1 plain), ([e, l], folder 5)] [[e, l]] =
        movesOf twoDeep [([e], folder 3)] [[e]] ∧
      movesOf twoDeep [([e], folder 3), ([l], folder 5)] [[e], [l]] =
        [([e], (folder 3).stat), ([l], (folder 5).stat), ([e, b], (file 6 1 plain).stat),
          ([l, c], (file 4 1 oneTask).stat)] ∧
      movesOf twoDeep [([e], folder 3), ([l], folder 5), ([l, c], file 4 1 oneTask)] [[e]] =
        [([e], (folder 3).stat), ([l], (folder 5).stat), ([l, c], (file 4 1 oneTask).stat),
          ([e, b], (file 6 1 plain).stat)] := by
  decide +kernel

theorem b2_replaced_and_swapped_folders :
    movesOf inFolder [([d], folder 9)] [[d]] = [([d], (folder 9).stat), ([d, c], (file 4 1 oneTask).stat)] ∧
      movesOf inFolder [([d], folder 9), ([e], folder 3)] [[d], [e]] =
        [([d], (folder 9).stat), ([e], (folder 3).stat), ([e, c], (file 4 1 oneTask).stat)] ∧
      movesOf inFolder [([e], folder 3)] [[e], [e, c]] = movesOf inFolder [([e], folder 3)] [[e]] ∧
      movesOf inFolder [([e], folder 3)] [[e, c]] =
        [([e], (folder 3).stat), ([e, c], (file 4 1 oneTask).stat)] := by
  decide +kernel

theorem b2_new_folder_at_the_old_path_of_a_moved_folder :
    movesOf twoDeep [([e], folder 3), ([d], folder 8), ([d, l], folder 9)] [[e], [d, l]] =
        [([e], (folder 3).stat), ([d], (folder 8).stat), ([d, l], (folder 9).stat),
          ([e, b], (file 6 1 plain).stat), ([e, l], (folder 5).stat),
          ([e, l, c], (file 4 1 oneTask).stat)] ∧
      movesOf twoDeep [([d], folder 8), ([d, l], folder 9)] [[d, l]] =
        [([d], (folder 8).stat), ([d, l], (folder 9).stat), ([d, l, c], (file 4 1 oneTask).stat)] ∧
      movesOf inFolder [([e], file 3 1 plain)] [[e]] = [([e], (file 3 1 plain).stat)] := by
  decide +kernel

def staleAt (p : Path) : FileRow := ⟨p, some oneTask, true, []⟩

theorem locked_folder_below_a_folder_renamed_over_two_batches :
    ∀ n ∈ [2, 3],
      (∀ first ∈ [[[d]], [[d, b]]],
        (follow toy [] ((movedInTwoBatches first).take n)).rowAt [e, l, c] = some (staleAt [e, l, c])) ∧
      (follow toy [] ((movedInTwoBatches [[d]]).take n) movesOnlyIfNamed).paths = [[e, b]] ∧
      (follow toy [] ((movedInTwoBatches [[d, b]]).take n) movesOnlyIfNamedAbove).paths = [[e, b]] := by
  decide +kernel

theorem unrelated_edit_while_a_folder_is_locked :
    (follow toy [] lockedThenEdited).rows =
        [⟨[a], some twoTasks, false, []⟩, staleAt [d, c]] ∧
      (follow toy [] lockedThenEdited forgetsTheSet).rows =
        [⟨[a], some twoTasks, false, []⟩, ⟨[d, c], some oneTask, false, []⟩] := by
  decide +kernel

theorem folder_unlocked_with_or_without_an_event :
    (∀ touched ∈ [[], [[d]]], (follow toy [] (thenUnlocked touched inFolder)).rows =
        [⟨[a], some twoTasks, false, []⟩, ⟨[d, c], some oneTask, false, []⟩]) ∧
      (follow toy [] (thenUnlocked [] changedInside)).rows =
        [⟨[a], some twoTasks, false, []⟩, ⟨[d, c], some twoTasks, false, []⟩,
          ⟨[d, a], some plain, false, []⟩] ∧
      (watch {} toy lockedBesideA (.settled (seen (readA ++ emptyFolder) [] [[d]]))).2 = none ∧
      (watch forgetsTheSet toy knownLocked (.settled (seen inFolder [[d]]))).2 = none := by
  decide +kernel

theorem locked_folder_moved_before_its_own_events_arrive :
    let x := seen (editedA ++ onlyE) [[a]] [[e]] (some atE)
    (watch {} toy lockedBesideA (.settled x)).1.unreadable = [[e]] ∧
      find (watch {} toy lockedBesideA (.settled x)).1.table [e, c] = some (file 4 1 oneTask).stat := by
  decide +kernel

theorem folder_that_can_no_longer_be_searched :
    (watch {} toy knownDeep (.settled unsearchable)).1.unreadable = unsearchable.unreadable ∧
      sameFiles (watch {} toy knownDeep (.settled unsearchable)).1.table (stats twoDeep) = true ∧
      StrataWatch.shadowWF (watch {} toy knownDeep (.settled unsearchable)).1.table = true := by
  decide +kernel

theorem saved_into_a_folder_the_watcher_has_not_seen :
    StrataWatch.shadowWF savedIntoNewFolder.table = false ∧
      (watch {} toy savedIntoNewFolder (.settled (seen (readA ++ inFolder) [[d, c]]))).1.table =
        stats (readA ++ inFolder) ∧ StrataWatch.shadowWF (stats (readA ++ inFolder)) = true := by
  decide +kernel

theorem new_locked_folder_in_a_renamed_folder :
    movesOf twoInners innerReplaced [[d, l]] =
        [([d], (folder 7).stat), ([d, l], (folder 9).stat), ([d, l, b], (file 2 1 plain).stat)] ∧
      movesOf twoDeep [([e], folder 3), ([e, l], folder 9)] [[e, l]] =
        [([e], (folder 3).stat), ([e, l], (folder 9).stat), ([e, l, c], (file 4 1 oneTask).stat)] ∧
      movesOf twoDeep [([e], folder 3), ([e, l], folder 9), ([l], folder 5)] [[e, l], [l]] =
        [([e], (folder 3).stat), ([e, l], (folder 9).stat), ([l], (folder 5).stat),
          ([l, c], (file 4 1 oneTask).stat)] := by
  decide +kernel

def movedOut : Disk := [([a], file 4 1 oneTask 12), ([d], folder 3)]
def stillOutside : Disk := [([a], file 4 1 oneTask), ([d], folder 3)]

theorem note_moved_out_of_a_folder_that_is_then_locked_shows_twice :
    (follow toy [scan inFolder 10] [⟨some (.started (seen movedOut [] [[d]])), movedOut, 20⟩]).rows =
        [⟨[d, c], some oneTask, true, []⟩, ⟨[a], some oneTask, false, []⟩] ∧
      (follow toy [scan inFolder 10] [⟨some (.started (seen movedOut [] [[d]])), movedOut, 20⟩,
        settled movedOut [[d]] movedOut 30]).rows = [⟨[a], some oneTask, false, []⟩] := by
  decide +kernel

theorem note_moved_into_a_folder_that_is_then_locked_is_forgotten :
    let j := follow toy [scan stillOutside 10] [⟨some (.started (seen emptyFolder [] [[d]])), [], 20⟩]
    j.rows = [] ∧ contentOf j 4 = none := by
  decide +kernel

theorem locked_folder_keeps_stale_rows_until_it_opens :
    (follow toy [] (lockedWhileRunning.take 2)).rows = [⟨[d, c], some oneTask, true, []⟩] ∧
      (follow toy [] lockedWhileRunning).rows = [⟨[d, c], some oneTask, false, []⟩] ∧
      (follow toy [scan inFolder 10] (lockedAtLaunch.take 1)).rows =
        [⟨[d, c], some oneTask, true, []⟩] ∧
      (follow toy [scan inFolder 10] lockedAtLaunch).rows = [] := by decide +kernel

def editThenWrite : List Handled :=
  [started heldA heldA 10, settled shiftedA [[a]] writtenA 20,
    ⟨some (.wrote (stats writtenA) (some ⟨[a], .saved shiftedCDone, 16⟩)), writtenA, 21⟩]

def outOfOrder : List Step :=
  (stepsOf {} toy start editThenWrite).take 1 ++ ((stepsOf {} toy start editThenWrite).drop 1).reverse

theorem n1_an_older_batch_sent_after_an_own_write_is_never_repaired :
    (run correct toy (stepsOf {} toy start editThenWrite)).rows =
        [⟨[a], some shiftedCDone, false, []⟩] ∧
      (run correct toy outOfOrder).rows = [⟨[a], some shiftedCDone, true, []⟩] ∧
      (run correct toy (outOfOrder ++ [tick writtenA 30, tick writtenA 40])).rows =
        [⟨[a], some shiftedCDone, true, []⟩] ∧
      (watch {} toy (watched {} toy start (happenings editThenWrite))
        (.settled (seen writtenA [[a]]))).2 = none := by
  decide +kernel

def editedInPlace (since now : Nat) : List Step :=
  [scan linked1 10, ⟨.own (reportsBetween (stats linked1) (stats linked2))
    (some ⟨[a], .saved toB, since⟩), linked2, now⟩]

theorem n3_since_must_precede_a_write_in_place :
    (run correct toy (editedInPlace 13 14)).contentAt [a] = some toB ∧
      (run correct toy (editedInPlace 13 14 ++ [scan linked2 30])).contentAt [a] = some toB ∧
      (run correct toy (editedInPlace 11 14)).contentAt [a] = some twoTasks := by
  decide +kernel

def twoSecondVolume : Env := { toy with mtime := fun m => m.stamp / 2 * 2 }
def oddA : Disk := [([a], ⟨⟨1, .file, 10, 2⟩, oneTask⟩)]
def oddEditedA : Disk := [([a], ⟨⟨1, .file, 10, 2⟩, twoTasks⟩)]

theorem n3_now_must_be_rounded_down_to_the_volume_resolution :
    (run correct twoSecondVolume [scan oddA 11, scan oddEditedA 20]).contentAt [a] = some oneTask ∧
      (run correct twoSecondVolume [scan oddA (11 / 2 * 2), scan oddEditedA 20]).contentAt [a] =
        some twoTasks := by
  decide +kernel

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
