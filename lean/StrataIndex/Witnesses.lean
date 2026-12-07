import StrataIndex.Examples

namespace StrataIndex.Examples

open StrataWatch (Path Meta Table find inoAt)

theorem caught {cfg : Config} {env : Env} {steps : List Step} {s : Step}
    (h : s.msg ≠ .rootLost ∧ diskOK s.view = true ∧
      editsShow env (sights cfg env .empty (steps ++ [s])) ∧
      sameFiles (run cfg env (steps ++ [s])).table (stats s.view) = true ∧
      (run cfg env (steps ++ [s])).unreadable = [] ∧ noSilentEdits cfg env steps s = true) :
    CaughtUp cfg env steps s :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

def mixedDisk : Disk :=
  [([a], file 1 1 oneTask), ([c], evicted 2 1 twoTasks 22), ([gi], file 8 23 b), ([d], folder 3),
    ([d, c], file 4 1 toB), ([d, b], file 5 1 plain)]

def evictedVault : Disk :=
  vault.map (fun y => if y.1 = [b] then ([b], evicted 2 1 twoTasks 12) else y)

def mixed : List Step :=
  [scan vault 10, event (.changed [b] .file) evictedVault 20, ⟨.rootLost, [], 21⟩,
    late [.renamed [b] [c] .file false, .created [gi] .file] mixedDisk [] 30]

theorem sat_tracks_vault :
    Laws toy ∧ CaughtUp correct toy mixed (tick mixedDisk 40) ∧
      nothingOnlineOnly toy mixedDisk = false ∧
      (run correct toy (mixed ++ [tick mixedDisk 40])).contentAt [c] = some twoTasks ∧
      (run correct toy (mixed ++ [tick mixedDisk 40])).paths = [[a], [d, c], [c]] :=
  ⟨toyLaws, caught (by decide +kernel), by decide +kernel⟩

theorem sat_caught_up_is_not_automatic :
    sameFiles (run correct toy [scan readA 10, tick editedA 20]).table (stats editedA) = false ∧
      ¬ editsShow toy (sights correct toy .empty
        [scan readA 10, scan [([a], file 1 1 twoTasks)] 20]) ∧
      noSilentEdits correct toy [scan tickA 10] (tick sameTickA 20) = false := by
  decide +kernel

theorem sat_tracks_disk_alone :
    Laws toy ∧ CaughtUp correct toy missedEdit (tick editedA 30) ∧
      nothingOnlineOnly toy editedA = true ∧
      (run correct toy (missedEdit ++ [tick editedA 30])).contentAt [a] = some twoTasks :=
  ⟨toyLaws, caught (by decide +kernel), by decide +kernel⟩

theorem sat_arrival_order_free :
    Laws toy ∧ CaughtUp correct toy lowerThenUpper addUpper ∧
      CaughtUp correct toy upperThenLower addLower ∧ addUpper.view.Perm addLower.view ∧
      nothingOnlineOnly toy addUpper.view = true ∧
      (run correct toy (lowerThenUpper ++ [addUpper])).paths ≠
        (run correct toy (upperThenLower ++ [addLower])).paths :=
  ⟨toyLaws, caught (by decide +kernel), caught (by decide +kernel), List.Perm.refl _,
    by decide +kernel⟩

theorem sat_walk_order_free :
    Laws toy ∧ diskOK spellingsBoth = true ∧ spellingsBoth.Perm spellingsBoth.reverse ∧
      spellingsBoth ≠ spellingsBoth.reverse :=
  ⟨toyLaws, by decide +kernel, spellingsBoth.reverse_perm.symm, by decide +kernel⟩

theorem sat_startup_is_rebuild :
    Laws toy ∧ diskOK mixedDisk = true ∧ sameFiles (stats mixedDisk).reverse (stats mixedDisk) = true ∧
      editsShow toy (sights correct toy .empty
        ([scan vault 10] ++ [⟨.startup (stats mixedDisk).reverse [], mixedDisk, 30⟩])) ∧
      (run correct toy ([scan vault 10] ++
        [⟨.startup (stats mixedDisk).reverse [], mixedDisk, 30⟩])).contentAt [c] = some twoTasks :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_settled_is_current :
    let i := run correct toy [scan vault 10]
    Laws toy ∧ diskOK vault = true ∧
      editsShow toy (sights correct toy .empty [scan vault 10] ++ sightsOf toy 20 vault) ∧
      sameFiles i.table (stats vault) = true ∧ i.unreadable = [] ∧
      (∀ e ∈ i.table, mustKnow toy i e = true → settledAs toy i e.2 = true) ∧ i.rows.length = 4 :=
  ⟨toyLaws, by decide +kernel⟩

def halfSeen : Step := late [.changed [b] .file] savedB (([x], file 70 30 plain) :: savedB.drop 1) 20

theorem sat_readable_file_is_current :
    let j := run correct toy ([scan vault 10] ++ [halfSeen])
    Laws toy ∧ halfSeen.msg ≠ .rootLost ∧
      editsShow toy (sights correct toy .empty ([scan vault 10] ++ [halfSeen])) ∧
      noSilentEdit correct toy [scan vault 10] halfSeen (file 2 12 oneTask) = true ∧
      find j.table [b] = some (file 2 12 oneTask).stat ∧
      lookup halfSeen.view [b] = some (file 2 12 oneTask) ∧
      (∀ f ∈ halfSeen.view, f.2.stat = (file 2 12 oneTask).stat → f.2.content = oneTask) ∧
      (∀ f ∈ j.table, f.2.ino = 2 → f.2 = (file 2 12 oneTask).stat) ∧
      toy.onlineOnly (file 2 12 oneTask).stat = false ∧ blocked j.unreadable [b] = false ∧
      j.eligible toy [b] = true ∧ sameFiles j.table (stats halfSeen.view) = false :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_rows_are_eligible_files :
    Laws toy ∧ (linkedPair ++ hiddenNote).length = 5 ∧
      (run correct toy [scan (linkedPair ++ hiddenNote) 10]).paths = [[a]] ∧
      (run correct toy [scan ignoresC 10]).paths = [[a]] ∧
      ((run correct toy [scan visibleNote 10]).rowAt [d, c]).isSome = true :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_rows_show_last_known :
    Laws toy ∧ (run correct toy [scan readA 10]).rowAt [a] = some ⟨[a], some oneTask, false, []⟩ ∧
      (run correct toy [scan readA 10, scan evictedA 20]).rowAt [a] =
        some ⟨[a], some oneTask, true, []⟩ :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_links_match_vault :
    Laws toy ∧ ((run correct toy [scan sharpAbsent 10]).rowAt [s]).map (·.links) =
        some [([sharp], some [ss])] ∧
      ((run correct toy [scan sharpIgnored 10]).rowAt [s]).map (·.links) = some [([sharp], none)] :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_remembers_last_read :
    lastKnown correct toy linkedReplacement 7 = some twoTasks ∧
      lastKnown correct toy replacedThenMoved 7 = some oneTask ∧
      lastKnown correct toy replacedThenMoved 1 = none := by decide +kernel

def replaced : List Step := [scan readA 10, scan replacedA 20]
def thenMoved : List Step := [event (.renamed [a] [b] .file false) replacedMovedB 30]

theorem sat_known_content_follows_file :
    Laws toy ∧ contentOf (run correct toy replaced) 7 = some oneTask ∧
      (∀ m ∈ moments correct toy (run correct toy replaced) thenMoved,
        holds m.table 7 = true ∧ (∀ l ∈ m.learned, l.stat.ino ≠ 7) ∧
          (borrowedBy (run correct toy replaced) 7 = false ∨ onlineOnlyIn toy m.table 7 = false)) ∧
      inoAt (run correct toy (replaced ++ thenMoved)).table [b] = some 7 ∧
      (run correct toy (replaced ++ thenMoved)).rowAt [b] = some ⟨[b], some oneTask, true, []⟩ :=
  ⟨toyLaws, by decide +kernel⟩

def tempSeen : List Step := [scan readA 10, event (.created [x] .file) tempBesideA 20]
def tempOverA : Step := late [.changed [a] .file, .removed [x] .file] [([a], file 5 11 twoTasks 25)] [] 30

def tempEvicted : Step := late [.changed [a] .file] [([a], evicted 5 11 twoTasks 35)] [] 40
def oldBesideNew : Disk := [([a], evicted 7 12 twoTasks), ([x], file 1 1 oneTask 12)]
def movedOverNote : Step :=
  late [.changed [a] .file, .removed [b] .file] [([a], evicted 2 1 twoTasks 12)] [] 20

theorem sat_replacement_inherits :
    (let i := run correct toy [scan readA 10]
     let j := run correct toy ([scan readA 10] ++ [scan replacedA 20])
     inoAt i.table [a] = some 1 ∧ contentOf i 1 = some oneTask ∧ inoAt j.table [a] = some 7 ∧
       (∀ e ∈ j.table, e.2.ino = 7 → e.1 = [a]) ∧ mayTakeOver toy i j 1 7 = true ∧
       onlineOnlyIn toy j.table 7 = true ∧ bringsNothing toy i j 7 = true ∧
       learns (scan replacedA 20) (stepWith correct toy i (scan replacedA 20)) 7 = false) ∧
    (let i := run correct toy tempSeen
     let j := run correct toy (tempSeen ++ [tempOverA])
     inoAt i.table [a] = some 1 ∧ contentOf i 1 = some oneTask ∧ inoAt j.table [a] = some 5 ∧
       (∀ e ∈ j.table, e.2.ino = 5 → e.1 = [a]) ∧ mayTakeOver toy i j 1 5 = true ∧
       holds i.table 5 = true ∧ bringsNothing toy i j 5 = true ∧
       learns tempOverA (stepWith correct toy i tempOverA) 5 = false) := by
  decide +kernel

theorem sat_never_indexed_is_name_only :
    let i := run correct toy [scan readAB 10]
    let j := run correct toy ([scan readAB 10] ++ [scan movedOntoA 20])
    Laws toy ∧ inoAt j.table [a] = some 2 ∧ bringsNothing toy i j 2 = true ∧
      learns (scan movedOntoA 20) (stepWith correct toy i (scan movedOntoA 20)) 2 = false ∧
      (∀ e ∈ j.table, e.2.ino = 2 → (inoAt i.table e.1).all (fun old =>
        !mayTakeOver toy i j old 2 || (contentOf i old).isNone) = true) ∧
      i.contentAt [a] = some oneTask ∧ j.rowAt [a] = some ⟨[a], none, true, []⟩ :=
  ⟨toyLaws, by decide +kernel⟩

def lockedBatch : Step := ⟨.batch [] [] [[d]], [], 20⟩

theorem sat_unreadable_is_kept :
    let i := run correct toy [scan inFolder 10]
    let j := run correct toy ([scan inFolder 10] ++ [lockedBatch])
    Laws toy ∧ find i.table [d, c] = some (file 4 1 oneTask).stat ∧
      leavesAlone lockedBatch.msg [d, c] (file 4 1 oneTask).stat = true ∧
      leavesAlone (.startup (stats inFolder) [[d]]) [d, c] (file 4 1 oneTask).stat = true ∧
      bringsNothing toy i j 4 = false ∧
      learns lockedBatch (stepWith correct toy i lockedBatch) 4 = false ∧
      blocked j.unreadable [d, c] = true ∧ j.rowAt [d, c] = some ⟨[d, c], some oneTask, true, []⟩ :=
  ⟨toyLaws, by decide +kernel⟩

def rulesEvicted : Step := event (.changed [gi] .file) ignoresCOnline 20

def ignoresRuleFiles : Disk :=
  [([gi], file 8 1 gi), ([d], folder 3), ([d, gi], file 9 1 c), ([d, c], file 4 1 plain)]

theorem sat_rules_outlive_their_file :
    let i := run correct toy [scan ignoresC 10]
    let j := run correct toy ([scan ignoresC 10] ++ [rulesEvicted])
    Laws toy ∧ (∀ f ∈ folders [d, c],
        inoAt i.table (f ++ [toy.ignoreName]) = inoAt j.table (f ++ [toy.ignoreName]) ∧
        (inoAt i.table (f ++ [toy.ignoreName])).all (fun n =>
          !learns rulesEvicted (stepWith correct toy i rulesEvicted) n &&
            (!bringsNothing toy i j n || ((contentOf i n).isNone && (contentOf j n).isNone))) = true) ∧
      (find i.table [d, c]).isSome = true ∧ (find j.table [d, c]).isSome = true ∧
      find i.table [gi] ≠ find j.table [gi] ∧ i.paths = [[a]] :=
  ⟨toyLaws, by decide +kernel⟩

def ignoredTree : Disk :=
  [([gi], file 8 1 d), ([a], file 1 1 oneTask), ([d], folder 3), ([d, gi], file 9 1 a),
    ([d, c], file 4 1 plain), ([e], folder 5), ([e, gi], file 10 1 c), ([e, c], file 6 1 plain)]

def ruleOf (v : Disk) (f : Path × Meta) : Option Content := (lookup v f.1).map (·.content)

theorem sat_skipped_rules_change_nothing :
    Laws toy ∧ rulesFrom correct toy (ruleOf ignoredTree) (stats ignoredTree) = [([], d), ([e], c)] ∧
      (rulesFrom { ruleSkip := .nothing } toy (ruleOf ignoredTree) (stats ignoredTree)).length = 3 :=
  ⟨toyLaws, by decide +kernel⟩

def bothChanged : List Report :=
  [⟨.changed [a] .file, some (file 7 12 twoTasks).stat⟩,
    ⟨.changed [b] .file, some (file 7 12 twoTasks).stat⟩]

def wroteA : Written := ⟨[a], .saved twoTasks, 11⟩

theorem sat_own_write_reaches_links :
    let i := run correct toy [scan linked1 10]
    let m := (file 7 12 twoTasks).stat
    Laws toy ∧ inoAt i.table wroteA.path = some m.ino ∧ m.kind = .file ∧
      bothChanged.all (fun r => r.stat == some m && onlyChanged r.event) = true ∧
      (∀ e ∈ i.table, e.2.ino = m.ino → ⟨.changed e.1 .file, some m⟩ ∈ bothChanged) ∧
      (∀ f ∈ linked2, f.2.stat = m → f.2.content = wroteA.content) ∧ toy.onlineOnly m = false ∧
      readableAs linked2 ([b], m) = true ∧ inoAt i.table [b] = some m.ino ∧
      (run correct toy ([scan linked1 10] ++ [⟨.own bothChanged (some wroteA), linked2, 14⟩])).rowAt
        [b] = some ⟨[b], some twoTasks, false, []⟩ ∧
      (run correct toy ([scan linked1 10] ++ [⟨.own bothChanged (some wroteA), [], 14⟩])).rowAt [b] =
        some ⟨[b], some twoTasks, true, []⟩ :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_root_lost_inert : (run correct toy [scan readA 10]).rows ≠ [] := by decide +kernel

theorem sat_reads_only_needed :
    Laws toy ∧ (stepWith correct toy .empty (scan ignoresC 10)).reads = [[gi], [a]] ∧
      (stepWith correct toy (run correct toy [scan ignoresC 10]) (scan ignoresC 20)).reads = [] ∧
      (stepWith correct toy .empty (scan linked1 10)).reads.length = 1 ∧
      (stepWith correct toy .empty (scan ignoredTree 10)).reads = [[gi], [e, gi], [a]] :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_never_reads_online_only :
    (stepWith correct toy .empty (scan readAB 10)).reads = [[a]] ∧
      (stepWith correct toy .empty (late [.created [a] .file] readA evictedA 10)).reads = [] := by
  decide +kernel

theorem sat_writes_only_needed :
    Laws toy ∧ (stepWith correct toy (run correct toy [scan onlyLower 10]) addUpper).writes =
      [.put ⟨[A], some plain, false, []⟩, .link [s] 0 (some [A])] :=
  ⟨toyLaws, by decide +kernel⟩

def saveB : Step := event (.changed [b] .file) savedB 20

theorem sat_one_file_update :
    let i := run correct toy [scan vault 10]
    let out := stepWith correct toy i saveB
    Laws toy ∧ savesOnly saveB.msg [b] i.unreadable = true ∧ (i.rowAt [b]).isSome = true ∧
      (out.index.rowAt [b]).isSome = true ∧
      (∀ e ∈ i.table ++ out.index.table, e.1 ≠ [b] → some e.2.ino ≠ inoAt i.table [b] ∧
        some e.2.ino ≠ inoAt out.index.table [b]) ∧
      ignoreFile toy [b] = false ∧
      (∀ e ∈ i.table, e.1 ≠ [b] → mustKnow toy i e = true →
        (knownOf i.memory e.2.ino).any (fun k => k.stat == some e.2) = true) ∧
      out.reads = [[b]] ∧ out.writes.length = 1 ∧ i.rows.length = 4 :=
  ⟨toyLaws, by decide +kernel⟩

def vaultLocked : List Step := [scan vault 10, ⟨.batch [] [] [[d]], [], 12⟩]

theorem sat_quiet_startup :
    let i := run correct toy vaultLocked
    Laws toy ∧ i.unreadable = [[d]] ∧ sameFiles (stats vault).reverse i.table = true ∧
      (∀ e ∈ i.table, (knownOf i.memory e.2.ino).all (fun k => !racy toy k) = true ∧
        (mustKnow toy i e = true → settledAs toy i e.2 = true)) ∧ i.rows.length = 4 :=
  ⟨toyLaws, by decide +kernel⟩

def today : Strata.Date := ⟨2026, 12, 7⟩
def rowA (offset : Nat) : StrataAgenda.Loc := ⟨toyPathId [a], offset⟩

def heldAndB : Disk := [([a], file 1 1 twinsAndC), ([b], file 3 1 oneTask)]
def deferredAndB : Disk := [([a], file 2 22 twinsLater), ([b], file 3 1 oneTask)]

def saveA : Step :=
  ⟨.own (reportsBetween (stats heldAndB) (stats deferredAndB))
    (some ⟨[a], .edited 0 twinsAndC twinsLater ⟨19, 0, 15⟩, 23⟩), [], 24⟩

def undoA : Step :=
  ⟨.own [⟨.changed [a] .file, some (file 4 32 twinsAndC).stat⟩]
    (some ⟨[a], .edited 0 twinsLater twinsAndC ⟨19, 15, 0⟩, 33⟩), [], 34⟩

theorem sat_agenda_changes_exact :
    Laws toy ∧ (stepWith correct toy (run correct toy [scan readA 10])
        (event (.changed [a] .file) editedA 20)).agenda =
          [.external [a] (tasksOf toy [a] (some twoTasks))] ∧
      (stepWith correct toy (run correct toy [scan readA 10])
        (event (.changed [a] .file) touchedA 20)).agenda = [] ∧
      (stepWith correct toy (run correct toy [scan heldAndB 10]) saveA).agenda =
        [.ours [a] (tasksOf toy [a] (some twinsLater)) 0 ⟨19, 0, 15⟩] ∧
      (stepWith correct toy (run correct toy [scan heldA 10]) (stoppedOn shiftedA shifted)).agenda =
        [.external [a] (tasksOf toy [a] (some shifted)), .failed [a] 0] :=
  ⟨toyLaws, by decide +kernel⟩

def busyDay : List Life :=
  [.user (.act (rowA 0) .deferDay), .user (.act (rowA 20) .done), .user (.act (rowA 60) .done),
    .user (.act ⟨toyPathId [b], 0⟩ .done), .step saveA, .user (.date ⟨2026, 12, 8⟩),
    .step (tick [] 30), .step undoA]

theorem sat_agenda_follows_index :
    let i := run correct toy [scan heldAndB 10]
    Laws toy ∧ busyDay.all Life.fair = true ∧
      ticketsFit correct toy i (StrataAgenda.initState (i.tasks toy) today) busyDay = true ∧
      (StrataAgenda.specRun (i.tasks toy) today (agendaOps correct toy i (busyDay.take 5))).pending.map
        (·.loc) = [rowA 35, rowA 75, ⟨toyPathId [b], 0⟩] ∧
      (StrataAgenda.specRun (i.tasks toy) today (agendaOps correct toy i busyDay)).pending.map
        (·.loc) = [rowA 20, rowA 60, ⟨toyPathId [b], 0⟩] ∧
      (i.tasks toy).length = 4 :=
  ⟨toyLaws, by decide +kernel⟩

def absorbed : Step :=
  ⟨.own (reportsBetween (stats heldA) (stats writtenA))
    (some ⟨[a], .edited 0 shifted shiftedCDone ⟨83, 1, 1⟩, 16⟩), writtenA, 20⟩

def cThenB : StrataAgenda.State :=
  StrataAgenda.specRun (tasksOf toy [a] (some twinsAndC)) today
    [.act (rowA 60) .done, .act (rowA 20) .done]

def fourPending : StrataAgenda.State :=
  ⟨tasksOf toy [a] (some twinsAndC) ++ tasksOf toy [b] (some oneTask), today,
    [⟨0, rowA 0, .deferDay, today, 1⟩, ⟨1, rowA 20, .done, today, 1⟩, ⟨2, rowA 60, .done, today, 3⟩,
      ⟨3, ⟨toyPathId [b], 0⟩, .done, today, 1⟩],
    [(0, toyPathId [a]), (1, toyPathId [a]), (2, toyPathId [a]), (3, toyPathId [b])], 4⟩

def pendingAfter (cfg : Config) (steps : List Step) (s : Step) (st : StrataAgenda.State) :
    List (Nat × StrataAgenda.Loc) :=
  (((stepWith cfg toy (run cfg toy steps) s).agenda.map (Change.op toy)).foldl StrataAgenda.specStep
    st).pending.map (fun y => (y.id, y.loc))

theorem sat_pending_actions_exact :
    let i := run correct toy [scan heldAndB 10]
    let j := (stepWith correct toy i saveA).index
    Laws toy ∧ ticketFits fourPending toy saveA.msg = true ∧
      writeBack saveA.msg = some ⟨[a], 0, twinsAndC, twinsLater, some ⟨19, 0, 15⟩⟩ ∧
      i.contentAt [a] = shownAs j [a] twinsAndC ∧ j.contentAt [a] = shownAs j [a] twinsLater ∧
      pendingAfter correct [scan heldAndB 10] saveA fourPending =
        [(1, rowA 35), (2, rowA 75), (3, ⟨toyPathId [b], 0⟩)] :=
  ⟨toyLaws, by decide +kernel⟩

def relocated : Disk :=
  [([e], folder 3), ([e, c], evicted 4 1 oneTask 12), ([a], folder 9), ([b], file 1 1 oneTask 12)]

def relocation : Step :=
  late [.renamed [d] [e] .dir false, .renamed [d, c] [e, c] .file false, .renamed [a] [b] .file false,
    .created [a] .dir] relocated [] 30 [] [[e]]

theorem sat_follows_messages :
    let i := run correct toy [scan (readA ++ inFolder) 10, lockedBatch]
    let j := run correct toy ([scan (readA ++ inFolder) 10, lockedBatch] ++ [relocation])
    i.unreadable = [[d]] ∧ j.unreadable = [[e]] ∧
      ([[d], [d, c], [e], [e, c], [a], [b], [c]].map (told relocation.msg)) =
        [some none, some none, some (some (folder 3).stat), some (some (evicted 4 1 oneTask 12).stat),
          some (some (folder 9).stat), some (some (file 1 1 oneTask 12).stat), none] ∧
      sameFiles j.table (stats relocated) = true ∧ j.table.length = 2 ∧
      [[a], [d], [e]].map i.folderInoAt = [none, some 3, none] ∧
      [[a], [d], [e]].map j.folderInoAt = [some 9, none, some 3] ∧
      i.rowAt [d, c] = some ⟨[d, c], some oneTask, true, []⟩ ∧
      j.rowAt [e, c] = some ⟨[e, c], some oneTask, true, []⟩ := by
  decide +kernel

def lockedTick : List Step := [scan (readA ++ folderTick) 10, lockedBatch]
def reopened : Step := late [] folderSameTick (readA ++ folderSameTick) 30 [[D]] [[l]]

theorem sat_named_note_is_current :
    let i := run correct toy lockedTick
    let j := run correct toy (lockedTick ++ [reopened])
    let m := (file 4 10 twoTasks).stat
    Laws toy ∧ editsShow toy (sights correct toy .empty (lockedTick ++ [reopened])) ∧
      (told reopened.msg [d, c]).isSome = false ∧
      (∃ f ∈ rescannedBy reopened.msg, toy.foldPath f <+: toy.foldPath [d, c]) ∧
      (told (event (.changed [a] .file) editedA 30).msg [a]).isSome = true ∧
      find i.table [d, c] = some m ∧ find j.table [d, c] = some m ∧
      lookup reopened.view [d, c] = some (file 4 10 twoTasks) ∧
      (∀ f ∈ reopened.view, f.2.stat = m → f.2.content = twoTasks) ∧
      (∀ f ∈ j.table, f.2.ino = m.ino → f.2 = m) ∧ toy.onlineOnly m = false ∧ j.unreadable = [[l]] ∧
      (∀ u ∈ j.unreadable, ¬ u <+: [d, c]) ∧ j.eligible toy [d, c] = true ∧
      i.rowAt [d, c] = some ⟨[d, c], some oneTask, true, []⟩ :=
  ⟨toyLaws, by decide +kernel⟩

def start : Watch := Index.empty.watch

theorem sat_delivered_is_not_automatic :
    Delivered {} toy start (happenings leftoverRow) (stepsOf {} toy start leftoverRow) ∧
      (stepsOf {} toy start leftoverRow).length = 3 ∧
      ¬ Delivered {} toy start (happenings leftoverRow) (stepsOf {} toy start leftoverRow).reverse := by
  decide +kernel

theorem sat_mirrors_watcher :
    Delivered {} toy start (happenings movedAfterLocking) (stepsOf {} toy start movedAfterLocking) ∧
      Delivered {} toy (run correct toy [scan inFolder 10]).watch (happenings movedWhileClosed)
        (stepsOf {} toy (run correct toy [scan inFolder 10]).watch movedWhileClosed) ∧
      (run correct toy (stepsOf {} toy start movedAfterLocking)).folderInoAt [e] = some 3 := by
  decide +kernel

theorem no_locate_is_sound (W : Watcher) (env : Env) (known : Table) (v : Disk) (ts u : List Path) :
    StrataWatch.LocateSound ((seen v ts u).fs W env known) := by
  intro f i q hf
  cases hf

theorem atE_is_sound (W : Watcher) (known : Table) (v : Disk) (ts u : List Path)
    (h : (find (W.asKnown known (seen v ts u (some atE))) [e]).map (·.ino) = some 3) :
    StrataWatch.LocateSound ((seen v ts u (some atE)).fs W toy known) := by
  intro f i q hf hq
  cases hf
  unfold atE at hq
  split at hq <;> rename_i hi
  · cases hq
    rw [Option.map_eq_some_iff] at h
    obtain ⟨m, hm, hi'⟩ := h
    exact ⟨m, hm, hi'.trans hi.symm⟩
  · cases hq

theorem possible {W : Watcher} {w : Watch} {v : Disk} {ts u : List Path}
    (h : tableOK w.table = true ∧ foldersOnce w.table = true ∧
      StrataWatch.diskWF (stats v) = true) : Possible W toy w (seen v ts u) :=
  ⟨h.1, h.2.1, h.2.2, no_locate_is_sound _ _ _ _ _ _⟩

theorem possibleAtE {W : Watcher} {w : Watch} {v : Disk} {ts u : List Path}
    (h : tableOK w.table = true ∧ foldersOnce w.table = true ∧ StrataWatch.diskWF (stats v) = true ∧
      (find (W.asKnown w.table (seen v ts u (some atE))) [e]).map (·.ino) = some 3) :
    Possible W toy w (seen v ts u (some atE)) :=
  ⟨h.1, h.2.1, h.2.2.1, atE_is_sound _ _ _ _ _ h.2.2.2⟩

theorem sat_table_catches_up :
    (Possible {} toy ⟨stats vault, []⟩ (seen savedB [[b]] [[d]]) ∧
      concealed (seen savedB [[b]] [[d]]) [b] = false ∧
      reportedOrRescanned (stats vault) (asKnown (stats vault) (seen savedB [[b]] [[d]]))
        ((seen savedB [[b]] [[d]]).pass ⟨stats vault, []⟩) = true ∧
      sameFiles (stats vault) (stats savedB) = false) ∧
    (let x := seen (editedA ++ inFolder) [[a], [d]]
     Possible {} toy savedIntoNewFolder x ∧
      StrataWatch.treeClosed savedIntoNewFolder.table = false ∧
      reportedOrRescanned savedIntoNewFolder.table (asKnown savedIntoNewFolder.table x)
        (x.pass savedIntoNewFolder) = true ∧
      sameFiles savedIntoNewFolder.table x.disk = false) :=
  ⟨⟨possible (by decide +kernel), by decide +kernel⟩, possible (by decide +kernel), by decide +kernel⟩

def knownFolder : Watch := ⟨stats inFolder, []⟩
def knownLocked : Watch := ⟨stats inFolder, [[d]]⟩
def knownDeep : Watch := ⟨stats twoDeep, []⟩
def knownInners : Watch := ⟨stats twoInners, []⟩
def lockedBesideA : Watch := ⟨stats (readA ++ inFolder), [[d]]⟩

theorem sat_keeps_unreadable :
    (let x := seen (editedA ++ emptyFolder) [[a]] [[d]]
     blocked x.unreadable [d, c] = true ∧ blocked lockedBesideA.unreadable [d, c] = true ∧
       named (x.pass lockedBesideA) [d, c] = false) ∧
    (let x := seen emptyFolder [[d, b]] [[d]]
     behindSame x [d, b] [d, c] = true ∧ [d, b] ∈ (x.pass knownFolder).touched ∧
       named (x.pass knownFolder) [d, c] = false ∧ blocked knownFolder.unreadable [d, c] = false) := by
  decide +kernel

theorem sat_readable_again_is_current :
    let x := seen (readA ++ changedInside) []
    ∀ p ∈ [[d, c], [d, a]], StrataWatch.wanted p = true ∧ blocked lockedBesideA.unreadable p = true ∧
      blocked x.unreadable p = false ∧ named x.batch p = false ∧
      find lockedBesideA.table p ≠ find x.disk p := by
  decide +kernel

theorem sat_moves_unlistable :
    Possible {} toy knownFolder (movedLocked [[d], [e]]) ∧
      Possible {} toy knownLocked (movedLocked [[d]] (some atE)) ∧
      (∀ x ∈ [movedLocked [[d], [e]], movedLocked [[d]] (some atE), movedLocked [[e]]],
        unlistable x [e] = true ∧ sameFolder knownFolder.table x [d] [e] = true ∧
        noticed knownFolder x [d] [e] (.settled x) = true ∧
        noFolderLeft knownFolder.table x [d] [e] [c] = true) ∧
      StrataWatch.wanted ([e] ++ [c]) = true ∧
      find knownFolder.table ([d] ++ [c]) = some (file 4 1 oneTask).stat :=
  ⟨possible (by decide +kernel), possibleAtE (by decide +kernel), by decide +kernel⟩

theorem sat_moves_unlistable_below_a_renamed_folder :
    let x := deepSplit [[d]]
    Possible {} toy knownDeep x ∧ unlistable x [e, l] = true ∧
      sameFolder knownDeep.table x [d, l] [e, l] = true ∧
      noticed knownDeep x [d, l] [e, l] (.settled x) = true ∧ x.batch.touched = [[d]] ∧
      noFolderLeft knownDeep.table x [d, l] [e, l] [c] = true ∧
      find knownDeep.table ([d, l] ++ [c]) = some (file 4 1 oneTask).stat :=
  ⟨possibleAtE (by decide +kernel), by decide +kernel⟩

theorem sat_moves_unlistable_replaced_in_a_renamed_folder :
    let x := seen innerReplaced [[d], [e]] [[d, l]]
    Possible {} toy knownInners x ∧ unlistable x [d, l] = true ∧
      sameFolder knownInners.table x [e, l] [d, l] = true ∧
      sameFolder knownInners.table x [d, l] [d, l] = false ∧
      noticed knownInners x [e, l] [d, l] (.settled x) = true ∧
      noFolderLeft knownInners.table x [e, l] [d, l] [b] = true ∧
      find knownInners.table ([e, l] ++ [b]) = some (file 2 1 plain).stat :=
  ⟨possible (by decide +kernel), by decide +kernel⟩

theorem sat_loses_nothing :
    let x := deepSplit [[d, b]]
    Possible {} toy knownDeep x ∧ parentsListed (knownDeep.table ++ asKnown knownDeep.table x) = true ∧
      unlistable x [e, l] = true ∧ sameFolder knownDeep.table x [d, l] [e, l] = true ∧
      traced knownDeep.table x [d, l] [e, l] = true ∧
      noFolderLeft knownDeep.table x [d, l] [e, l] [c] = true ∧
      noticed knownDeep x [d, l] [e, l] (.settled x) = false ∧
      find knownDeep.table ([d, l] ++ [c]) = some (file 4 1 oneTask).stat :=
  ⟨possibleAtE (by decide +kernel), by decide +kernel⟩

theorem sat_invents_nothing :
    Possible {} toy knownFolder (movedLocked [[d], [e]]) ∧
      concealed (movedLocked [[d], [e]]) [e, c] = true ∧
      reportedOrRescanned knownFolder.table (asKnown knownFolder.table (movedLocked [[d], [e]]))
        ((movedLocked [[d], [e]]).pass knownFolder) = true ∧
      find (watch {} toy knownFolder (.settled (movedLocked [[d], [e]]))).1.table [e, c] =
        some (file 4 1 oneTask).stat :=
  ⟨possible (by decide +kernel), by decide +kernel⟩

def insideOut : Disk := [([d], folder 3), ([l], folder 5)]

theorem sat_stays_sound :
    (let x := seen insideOut [[d], [l]] [[d], [l]]
     Possible {} toy knownDeep x ∧ x.barriers.all (reachedFrom x) = true ∧
       parentsListed (knownDeep.table ++ asKnown knownDeep.table x) = true) ∧
    (Possible {} toy knownDeep unsearchable ∧ unsearchable.barriers.all (reachedFrom unsearchable) = true ∧
       parentsListed (knownDeep.table ++ asKnown knownDeep.table unsearchable) = true ∧
       reachedFrom unsearchable [d, l, c] = false ∧ StrataWatch.treeClosed knownDeep.table = true) ∧
    (let x := seen (readA ++ inFolder) [[d, c]]
     Possible {} toy savedIntoNewFolder x ∧ x.barriers.all (reachedFrom x) = true ∧
       parentsListed (savedIntoNewFolder.table ++ asKnown savedIntoNewFolder.table x) = true ∧
       StrataWatch.treeClosed savedIntoNewFolder.table = false) :=
  ⟨⟨possible (by decide +kernel), by decide +kernel⟩, ⟨possible (by decide +kernel), by decide +kernel⟩,
    possible (by decide +kernel), by decide +kernel⟩

def onlyStart : List Handled := [started inFolder inFolder 10]
def moveSeen : Step :=
  ⟨.batch [⟨.renamed [d] [e] .dir false, some (folder 3).stat⟩,
    ⟨.renamed [d, c] [e, c] .file false, some (file 4 1 oneTask).stat⟩] [] [[e]], onlyE, 20⟩

theorem sat_moved_folder_keeps_notes :
    let steps := stepsOf {} toy start onlyStart
    let w := watched {} toy start (happenings onlyStart)
    let x := movedLocked [[d], [e]]
    let i := run correct toy ([] ++ steps)
    let j := run correct toy ([] ++ steps ++ [moveSeen])
    Laws toy ∧ Delivered {} toy start (happenings onlyStart) steps ∧
      (watch {} toy w (.settled x)).2 = some moveSeen.msg ∧ Possible {} toy w x ∧
      unlistable x [e] = true ∧ sameFolder w.table x [d] [e] = true ∧
      noticed w x [d] [e] (.settled x) = true ∧ noFolderLeft w.table x [d] [e] [c] = true ∧
      find i.table ([d] ++ [c]) = some (file 4 1 oneTask).stat ∧ contentOf i 4 = some oneTask ∧
      (∀ f ∈ j.table, f.2.ino = 4 → f.1 = [e] ++ [c]) ∧ j.eligible toy [e, c] = true :=
  ⟨toyLaws, by decide +kernel, by decide +kernel, possible (by decide +kernel), by decide +kernel⟩

def linkedBefore : List Step :=
  [scan linked1 10, ⟨.own bothChanged (some wroteA), linked2, 14⟩]

theorem sat_index_follows_vault :
    let w := watched {} toy start (happenings linkedWrite)
    Laws toy ∧
      Delivered {} toy start (happenings linkedWrite) (linkedBefore ++ [tick linked2 20]) ∧
      sameFiles w.table (stats linked2) = true ∧ w.unreadable = [] ∧
      (tick linked2 20).msg ≠ .rootLost ∧ diskOK linked2 = true ∧
      editsShow toy (sights correct toy .empty (linkedBefore ++ [tick linked2 20])) ∧
      noSilentEdits correct toy linkedBefore (tick linked2 20) = true ∧
      (run correct toy (linkedBefore ++ [tick linked2 20])).contentAt [b] = some twoTasks :=
  ⟨toyLaws, by decide +kernel⟩

def wroteTwiceInOneTick : List Step :=
  [⟨.startup (stats heldA) [], [([a], file 2 15 shifted)], 20⟩,
    ⟨.own [⟨.changed [a] .file, some (file 2 15 shifted).stat⟩]
      (some ⟨[a], .saved shiftedCDone, 15⟩), [([a], file 2 15 shifted)], 21⟩]

theorem sat_edits_show_with_a_late_own_write :
    editsShow toy (sights correct toy .empty wroteTwiceInOneTick) ∧
      (run correct toy wroteTwiceInOneTick).rows = [⟨[a], some shifted, false, []⟩] := by
  decide +kernel

end StrataIndex.Examples
