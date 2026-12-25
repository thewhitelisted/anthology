import AnthologyIndex.WrongModels

namespace AnthologyIndex.Examples

open AnthologyWatch (Path)

theorem notes_inside_git_are_skipped :
    CaughtUp correct toy [scan visibleNote 10] (tick gitHoldsC 20) ∧
      (run correct toy ([scan visibleNote 10] ++ [tick gitHoldsC 20])).paths = [[a], [d, c]] ∧
      (run correct toy [scan gitHoldsC 10]).paths = [[a], [d, c]] :=
  ⟨caught (by decide +kernel), by decide +kernel⟩

def removalThenRecreated : Step := late [.removed [a] .file] [] recreatedA 20

theorem b2_recreated_before_removal_is_handled :
    (run correct toy [scan readA 10, removalThenRecreated]).rows = [] ∧
      (run correct toy [scan readA 10, removalThenRecreated, tick [] 40]).rows = [] := by
  decide +kernel

theorem b2_created_after_the_launch_table :
    (run correct toy [⟨.startup [] [], readA, 10⟩]).rows = [] ∧
      (run correct toy [⟨.startup [] [], readA, 10⟩, tick [] 30]).rows = [] := by
  decide +kernel

theorem b2_deleted_after_the_launch_table :
    (run correct toy [⟨.startup (stats readA) [], [], 10⟩]).rows = [⟨[a], none, true, []⟩] ∧
      (run correct toy [⟨.startup (stats readA) [], [], 10⟩, event (.removed [a] .file) [] 20]).rows =
        [] := by
  decide +kernel

theorem b2_content_no_longer_matches_the_table :
    (stepWith correct toy (run correct toy [scan readA 10])
      (late [.changed [a] .file] touchedA recreatedA 20)).reads = [] ∧
      (run correct toy [scan readA 10, late [.changed [a] .file] touchedA recreatedA 20]).rows =
        [⟨[a], some oneTask, true, []⟩] ∧
      (run correct toy [scan readA 10, late [.changed [a] .file] touchedA recreatedA 20,
        event (.changed [a] .file) recreatedA 30]).rows = [⟨[a], some twoTasks, false, []⟩] := by
  decide +kernel

theorem b3_own_write_to_a_hard_link :
    let wrote : Step := ⟨.own bothChanged (some wroteA), linked2, 14⟩
    (run correct toy [scan linked1 10, wrote]).rows =
        [⟨[a], some twoTasks, false, []⟩, ⟨[b], some twoTasks, false, []⟩] ∧
      (run correct toy [scan linked1 10, wrote, tick linked2 20]).rows =
        (run correct toy [scan linked1 10, wrote]).rows := by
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

def newBesideRenamed : Disk := [([b], file 1 1 oneTask 22), ([a], file 5 22 twoTasks)]

def renamedThenRecreated : List Step :=
  [scan readA 10, late [.renamed [a] [b] .file false, .created [a] .file] newBesideRenamed
    (newBesideRenamed.take 1) 30]

theorem new_file_that_cannot_be_read_yet_shows_the_renamed_note_until_the_retry :
    (run correct toy renamedThenRecreated).rows =
        [⟨[a], some oneTask, true, []⟩, ⟨[b], some oneTask, false, []⟩] ∧
      (run correct toy (renamedThenRecreated ++ [tick newBesideRenamed 40])).rows =
        [⟨[a], some twoTasks, false, []⟩, ⟨[b], some oneTask, false, []⟩] := by decide +kernel

def replacedAgain : Step := late [.changed [a] .file] [([a], file 6 35 twoTasks)] [] 40
def thenEvicted : Step := late [.changed [a] .file] [([a], evicted 6 35 twoTasks 45)] [] 50

theorem borrowed_content_is_not_kept_through_a_second_replacement :
    (run correct toy (tempSeen ++ [tempOverA, replacedAgain])).rows = [⟨[a], some oneTask, true, []⟩] ∧
      (run correct toy (tempSeen ++ [tempOverA, replacedAgain, thenEvicted])).rows =
        [⟨[a], none, true, []⟩] := by decide +kernel

theorem deleting_forgets_before_an_online_copy_arrives :
    (run correct toy [scan readA 10, event (.removed [a] .file) [] 20,
      event (.created [a] .file) replacedA 30]).rows = [⟨[a], none, true, []⟩] := by decide +kernel

def pendingOf (cfg : Config) (earlier : List Step) (acts : List AnthologyAgenda.Op) (steps : List Step) :
    AnthologyAgenda.State :=
  let i := run cfg toy earlier
  AnthologyAgenda.specRun (i.tasks toy) today (acts ++ agendaOps cfg toy i (steps.map .step))

def completeCThenB : List AnthologyAgenda.Op := [.act (rowA 60) .done, .act (rowA 20) .done]

def shownOpen (st : AnthologyAgenda.State) : List Nat :=
  (st.display.filter (fun t => t.status == .open_)).map (·.loc.offset)

theorem b1_outside_edit_absorbed_by_a_write_back :
    (∀ steps ∈ [[absorbed], [late [.changed [a] .file] shiftedA writtenA 13, absorbed],
        [event (.changed [a] .file) shiftedA 13, absorbed]],
      let st := pendingOf correct [scan heldA 5] completeCThenB steps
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

theorem abort_drops_the_action_with_its_own_ticket :
    cThenB.pending.map (fun y => (y.id, y.loc)) = [(0, rowA 60), (1, rowA 20)] ∧
      (stepWith correct toy (run correct toy [scan heldA 5])
        ⟨.own [] (some ⟨[a], .stopped 1 twinsAndC, 16⟩), [], 20⟩).agenda = [.failed [a] 1] ∧
      pendingAfter correct [scan heldA 5] ⟨.own [] (some ⟨[a], .stopped 1 twinsAndC, 16⟩), [], 20⟩
        cThenB = [(0, rowA 60)] := by decide +kernel

theorem write_back_to_a_note_that_left_the_index_shows_no_tasks :
    (stepWith correct toy (run correct toy [scan heldA 10,
        event (.renamed [a] [h, a] .file false) [([h], folder 6), ([h, a], file 1 1 twinsAndC 12)] 20])
      ⟨.own [] (some ⟨[a], .edited 3 twinsAndC twinsLater ⟨19, 0, 15⟩, 23⟩), [], 24⟩).agenda =
      [.ours [a] [] 3 ⟨19, 0, 15⟩] := by decide +kernel

theorem undo_moves_the_other_actions_back :
    pendingAfter correct [scan heldAndB 10] saveA fourPending =
        [(1, rowA 35), (2, rowA 75), (3, ⟨toyPathId [b], 0⟩)] ∧
      (pendingOf correct [scan heldAndB 10]
        [.act (rowA 0) .deferDay, .act (rowA 20) .done, .act (rowA 60) .done] [saveA, undoA]).pending.map
          (fun y => (y.id, y.loc)) = [(1, rowA 20), (2, rowA 60)] := by
  decide +kernel

theorem autosave_drops_the_pending_actions_on_its_note :
    let autosave : Step := ⟨.own (reportsBetween (stats heldAndB) (stats deferredAndB))
      (some ⟨[a], .saved twinsLater, 23⟩), [], 24⟩
    (stepWith correct toy (run correct toy [scan heldAndB 10]) autosave).agenda =
        [.external [a] (tasksOf toy [a] (some twinsLater))] ∧
      pendingAfter correct [scan heldAndB 10] autosave fourPending = [(3, ⟨toyPathId [b], 0⟩)] := by
  decide +kernel

def renamedToB : Disk := [([b], file 1 1 twinsAndC 12)]
def deferredInB : Disk := [([b], file 2 22 twinsLater)]
def rowB (offset : Nat) : AnthologyAgenda.Loc := ⟨toyPathId [b], offset⟩

def renameThenWrite (ticket : Nat) : List Life :=
  [.user (.act (rowA 0) .deferDay), .step (event (.renamed [a] [b] .file false) renamedToB 20),
    .user (.act (rowB 60) .done),
    .step ⟨.own (reportsBetween (stats renamedToB) (stats deferredInB))
      (some ⟨[b], .edited ticket twinsAndC twinsLater ⟨19, 0, 15⟩, 23⟩), [], 24⟩]

def agendaAfter (life : List Life) : AnthologyAgenda.State :=
  let i := run correct toy [scan heldA 10]
  AnthologyAgenda.specRun (i.tasks toy) today (agendaOps correct toy i life)

def ticketsFitAfter (life : List Life) : Bool :=
  let i := run correct toy [scan heldA 10]
  ticketsFit correct toy i (AnthologyAgenda.initState (i.tasks toy) today) life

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
    let st : AnthologyAgenda.State :=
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

theorem gitignore_is_an_ordinary_hidden_file :
    (stepWith correct toy .empty (scan withGitignore 10)).reads = [[a], [d, c]] ∧
      contentOf (run correct toy [scan withGitignore 10]) 8 = none ∧
      (run correct toy [scan visibleNote 10, event (.created [gi] .file) withGitignore 20]).rows =
        (run correct toy [scan visibleNote 10]).rows ∧
      (stepWith correct toy (run correct toy [scan withGitignore 10])
        (event (.changed [gi] .file) withGitignoreOnline 20)).writes = [] := by decide +kernel

theorem gitignored_note_is_indexed_read_and_linked :
    (run correct toy [scan draftsBeside 10]).paths = [[d, sharp], [d, s], [d, ss]] ∧
      (stepWith correct toy .empty (scan draftsBeside 10)).reads = [[d, sharp], [d, s], [d, ss]] ∧
      ((run correct toy [scan draftsBeside 10]).rowAt [d, s]).map (·.links) = some [([sharp], some [d, sharp])] ∧
      (run gitignoreHonoured toy [scan draftsBeside 10]).paths = [[d, s], [d, ss]] := by
  decide +kernel

theorem hidden_file_takes_no_link :
    linksOfS [scan toHiddenNote 10] = [none] ∧
      (run { skipsHidden := false } toy [scan toHiddenNote 10]).paths = [[h, a], [s]] := by
  decide +kernel

def staleAt (p : Path) : FileRow := ⟨p, some oneTask, true, []⟩

def moveSeen (rescanned : List Path) (now : Nat) : Step :=
  late [.renamed [d] [e] .dir false, .renamed [d, c] [e, c] .file false] folderE onlyE now rescanned [[e]]

def movedLocked : List Step := [scan inFolder 10, moveSeen [] 20]

theorem b2_locked_folder_moved_in_one_batch_or_several_or_while_closed :
    (run correct toy movedLocked).rows = [staleAt [e, c]] ∧
      (run correct toy [scan inFolder 10, lockedBatch, moveSeen [[d]] 30]).rows = [staleAt [e, c]] ∧
      (run correct toy [scan inFolder 10, ⟨.startup (stats folderE) [[e]], onlyE, 20⟩]).rows =
        [staleAt [e, c]] := by
  decide +kernel

theorem own_rename_of_a_locked_folder_is_marked_stale_by_the_next_batch :
    let steps := [scan inFolder 10, lockedBatch, ⟨.own
      ([.renamed [d] [e] .dir false, .renamed [d, c] [e, c] .file false].map (report (stats folderE))) none,
      onlyE, 30⟩]
    (run correct toy steps).rows = [⟨[e, c], some oneTask, false, []⟩] ∧
      (run correct toy (steps ++ [late [] folderE onlyE 40 [] [[e]]])).rows = [staleAt [e, c]] := by
  decide +kernel

theorem b2_moved_folder_listable_again :
    (run correct toy (movedLocked ++ [late [] folderE folderE 30 [[e]]])).rows =
        [⟨[e, c], some oneTask, false, []⟩] ∧
      (stepWith correct toy (run correct toy movedLocked) (late [] folderE folderE 30 [[e]])).reads = [] ∧
      (run correct toy (movedLocked ++
        [late [.created [e, a] .file, .changed [e, c] .file] relisted relisted 50 [[e]]])).rows =
          [⟨[e, c], some twoTasks, false, []⟩, ⟨[e, a], some plain, false, []⟩] ∧
      (run correct toy (movedLocked ++ [late [.removed [e, c] .file] onlyE onlyE 30 [[e]]])).rows = [] := by
  decide +kernel

theorem unrelated_edit_while_a_folder_is_locked :
    let steps := [scan (readA ++ inFolder) 10, lockedBatch]
    let edit (unreadable : List Path) : Step :=
      late [.changed [a] .file] (editedA ++ inFolder) (editedA ++ emptyFolder) 30 [] unreadable
    (run correct toy (steps ++ [edit [[d]]])).rows = [⟨[a], some twoTasks, false, []⟩, staleAt [d, c]] ∧
      (run correct toy (steps ++ [edit []])).rows = [⟨[a], some twoTasks, false, []⟩, staleAt [d, c]] ∧
      (run correct toy (steps ++ [edit []])).unreadable = [[d]] := by
  decide +kernel

theorem locked_folder_found_readable_by_a_covering_batch_is_refreshed :
    let steps := [scan (readA ++ inFolder) 10, lockedBatch]
    let j := run correct toy (steps ++ [late [] inFolder (readA ++ inFolder) 30 [[D]]])
    j.unreadable = [] ∧ j.rows = [⟨[a], some oneTask, false, []⟩, ⟨[d, c], some oneTask, false, []⟩] := by
  decide +kernel

theorem locked_folder_found_removed_by_a_covering_batch_loses_its_rows :
    let steps := [scan (readA ++ inFolder) 10, lockedBatch]
    let j := run correct toy (steps ++ [late [.removed [d] .dir, .removed [d, c] .file] inFolder readA 30])
    j.unreadable = [] ∧ j.rows = [⟨[a], some oneTask, false, []⟩] := by
  decide +kernel

theorem rescan_clears_a_readable_folder_and_keeps_a_locked_one :
    let steps := [scan twoFolders 10, ⟨.batch [] [] [[d], [e]] [], twoFolders, 20⟩]
    let j := run correct toy (steps ++ [late [] twoFolders twoFolders 30 [[]] [[e]]])
    (run correct toy steps).unreadable = [[d], [e]] ∧ j.unreadable = [[e]] ∧
      j.rows = [⟨[d, c], some oneTask, false, []⟩, ⟨[e, c], some twoTasks, true, []⟩] := by
  decide +kernel

theorem nested_lock_under_a_covered_readable_folder_stays :
    let steps := [scan nestedFolders 10, ⟨.batch [] [] [[d]] [], nestedFolders, 20⟩]
    let j := run correct toy (steps ++ [late [] nestedFolders nestedFolders 30 [[d]] [[d, e]]])
    j.unreadable = [[d, e]] ∧
      j.rows = [⟨[d, c], some oneTask, false, []⟩, ⟨[d, e, c], some twoTasks, true, []⟩] := by
  decide +kernel

theorem unlocked_folder_listed_by_the_next_pass_is_current :
    let j := run correct toy (lockedBeside ++ [late [] inFolder (readA ++ inFolder) 30 [] [] [[d]]])
    (run correct toy lockedBeside).unreadable = [[d]] ∧ j.unreadable = [] ∧
      j.rows = [⟨[a], some oneTask, false, []⟩, ⟨[d, c], some oneTask, false, []⟩] ∧
      (stepWith correct toy (run correct toy lockedBeside)
        (late [] inFolder (readA ++ inFolder) 30 [] [] [[d]])).reads = [] := by
  decide +kernel

theorem listed_parent_keeps_a_child_the_same_pass_refused :
    let steps := [scan nestedFolders 10, ⟨.batch [] [] [[d]] [], nestedFolders, 20⟩]
    let j := run correct toy (steps ++ [late [] nestedFolders nestedFolders 30 [] [[d, e]] [[d]]])
    j.unreadable = [[d, e]] ∧
      j.rows = [⟨[d, c], some oneTask, false, []⟩, ⟨[d, e, c], some twoTasks, true, []⟩] := by
  decide +kernel

def withNewNote : Disk := inFolder ++ [([d, b], file 9 1 oneTask)]

theorem touched_note_inside_a_locked_folder_keeps_the_folder_stale :
    let touched := lockedBeside ++ [late [] inFolder withNewNote 30 [] [[d, b]]]
    let opened := touched ++ [late [.created [d, b] .file] withNewNote withNewNote 40 [] [] [[d]]]
    (run correct toy touched).unreadable = [[d], [d, b]] ∧
      (run correct toy touched).rows = [⟨[a], some oneTask, false, []⟩, staleAt [d, c]] ∧
      (run correct toy (touched ++ [late [] inFolder withNewNote 40 [] [[d, c]]])).unreadable =
        [[d], [d, b], [d, c]] ∧
      (run correct toy opened).unreadable = [] ∧
      (run correct toy opened).rows = [⟨[a], some oneTask, false, []⟩, ⟨[d, c], some oneTask, false, []⟩,
        ⟨[d, b], some oneTask, false, []⟩] := by
  decide +kernel

def editedInFolder : Disk := [([d], folder 3), ([d, c], file 4 12 twoTasks)]

theorem readable_note_inside_an_unlistable_folder_stays_stale :
    let steps := [scan inFolder 10, lockedBatch]
    let changed := late [.changed [d, c] .file] editedInFolder editedInFolder 30
    let out := stepWith correct toy (run correct toy steps) changed
    let listed := late [] editedInFolder editedInFolder 40 [] [] [[d]]
    out.reads = [] ∧ out.index.unreadable = [[d]] ∧ out.index.rows = [staleAt [d, c]] ∧
      (run correct toy (steps ++ [changed, listed])).unreadable = [] ∧
      (run correct toy (steps ++ [changed, listed])).rows = [⟨[d, c], some twoTasks, false, []⟩] := by
  decide +kernel

theorem report_coverage_folds_letter_case :
    let steps := [scan (readA ++ inFolder) 10, ⟨.batch [] [] [[D, c]] [], readA ++ inFolder, 20⟩]
    let gone := late [.removed [d] .dir, .removed [d, c] .file] inFolder readA 30
    let other := late [.changed [a] .file] (editedA ++ inFolder) (editedA ++ inFolder) 30
    (run correct toy steps).unreadable = [[D, c]] ∧ (run correct toy (steps ++ [gone])).unreadable = [] ∧
      (run correct toy (steps ++ [other])).unreadable = [[D, c]] := by
  decide +kernel

theorem save_beside_a_locked_folder_touches_only_that_note :
    let i := run correct toy lockedBeside
    let out := stepWith correct toy i saveBesideLock
    out.reads = [[a]] ∧ out.writes = [.put ⟨[a], some twoTasks, false, []⟩] ∧
      out.agenda.all (fun c => c.path == [a]) = true ∧ out.index.unreadable = [[d]] ∧
      out.index.rows = [⟨[a], some twoTasks, false, []⟩, staleAt [d, c]] := by
  decide +kernel

def movedOut : Disk := [([a], file 4 1 oneTask 12), ([d], folder 3)]
def stillOutside : Disk := [([a], file 4 1 oneTask), ([d], folder 3)]

theorem note_moved_out_of_a_folder_that_is_then_locked_shows_twice :
    let locked : Step := ⟨.startup (stats (movedOut ++ [([d, c], file 4 1 oneTask)])) [[d]], movedOut, 20⟩
    (run correct toy [scan inFolder 10, locked]).rows = [staleAt [d, c], ⟨[a], some oneTask, false, []⟩] ∧
      (run correct toy [scan inFolder 10, locked,
        late [.removed [d, c] .file] movedOut movedOut 30 [[d]]]).rows =
          [⟨[a], some oneTask, false, []⟩] := by
  decide +kernel

theorem note_moved_into_a_folder_that_is_then_locked_is_forgotten :
    let j := run correct toy [scan stillOutside 10, ⟨.startup (stats emptyFolder) [[d]], [], 20⟩]
    j.rows = [] ∧ contentOf j 4 = none := by
  decide +kernel

theorem locked_folder_keeps_stale_rows_until_it_opens :
    (run correct toy [scan inFolder 10, lockedBatch]).rows = [staleAt [d, c]] ∧
      (run correct toy [scan inFolder 10, lockedBatch, late [] inFolder inFolder 30 [[d]]]).rows =
        [⟨[d, c], some oneTask, false, []⟩] ∧
      (run correct toy [scan inFolder 10, ⟨.startup (stats inFolder) [[d]], [], 20⟩]).rows =
        [staleAt [d, c]] ∧
      (run correct toy [scan inFolder 10, ⟨.startup (stats inFolder) [[d]], [], 20⟩,
        late [.removed [d, c] .file] emptyFolder emptyFolder 30 [[d]]]).rows = [] := by
  decide +kernel

def editSeen : Step := late [.changed [a] .file] shiftedA writtenA 20
def thenWritten : Step :=
  ⟨.own (reportsBetween (stats shiftedA) (stats writtenA)) (some ⟨[a], .saved shiftedCDone, 16⟩),
    writtenA, 21⟩

theorem n1_an_older_batch_after_an_own_write_is_never_repaired :
    (run correct toy [scan heldA 10, editSeen, thenWritten]).rows = [⟨[a], some shiftedCDone, false, []⟩] ∧
      (run correct toy [scan heldA 10, thenWritten, editSeen]).rows =
        [⟨[a], some shiftedCDone, true, []⟩] ∧
      (run correct toy [scan heldA 10, thenWritten, editSeen, tick writtenA 30, tick writtenA 40]).rows =
        [⟨[a], some shiftedCDone, true, []⟩] := by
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

theorem exact_spelling_takes_the_link :
    linksOfS [scan sharpAbsent 10] = [some [ss]] ∧
      linksOfS [scan sharpAbsent 10, event (.created [sharp] .file) sharpShown 20] = [some [sharp]] ∧
      linksOfS [scan sharpShown 10, event (.removed [sharp] .file) sharpAbsent 20] = [some [ss]] := by
  decide +kernel

theorem attachment_takes_a_link :
    linksOfS [scan lookalikeAbsent 10] = [some [ss]] ∧
      linksOfS [scan lookalikeAbsent 10, event (.created [lookalike] .file) lookalikeBeside 20] = [none] ∧
      linksOfS [scan lookalikeBeside 20, event (.removed [lookalike] .file) lookalikeAbsent 30] =
        [some [ss]] := by
  decide +kernel

theorem hidden_folder_inside_a_visible_one :
    (run correct toy [scan hiddenInside 10]).paths = [[d, e, c]] ∧
      (stepWith correct toy .empty (scan hiddenInside 10)).reads = [[d, e, c]] := by decide +kernel

theorem gitignore_several_folders_down_changes_nothing :
    (stepWith correct toy .empty (scan deepTree 10)).reads = [[d, e, l, c], [d, e, l, e, c], [d, e, c]] ∧
      (run correct toy [scan deepTree 10]).paths = [[d, e, l, c], [d, e, l, e, c], [d, e, c]] := by
  decide +kernel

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

end AnthologyIndex.Examples
