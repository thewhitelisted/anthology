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
        holds m.table 7 = true ∧ ∀ l ∈ m.learned, l.stat.ino ≠ 7) ∧
      inoAt (run correct toy (replaced ++ thenMoved)).table [b] = some 7 ∧
      (run correct toy (replaced ++ thenMoved)).rowAt [b] = some ⟨[b], some oneTask, true, []⟩ :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_replacement_inherits :
    let i := run correct toy [scan readA 10]
    let j := run correct toy ([scan readA 10] ++ [scan replacedA 20])
    inoAt i.table [a] = some 1 ∧ contentOf i 1 = some oneTask ∧ inoAt j.table [a] = some 7 ∧
      (∀ e ∈ j.table, e.2.ino = 7 → e.1 = [a]) ∧ holds j.table 1 = false ∧ contentOf i 7 = none ∧
      learns (scan replacedA 20) (stepWith correct toy i (scan replacedA 20)) 7 = false := by
  decide +kernel

theorem sat_never_indexed_is_name_only :
    let i := run correct toy [scan readAB 10]
    let j := run correct toy ([scan readAB 10] ++ [scan movedOntoA 20])
    Laws toy ∧ inoAt j.table [a] = some 2 ∧ contentOf i 2 = none ∧
      learns (scan movedOntoA 20) (stepWith correct toy i (scan movedOntoA 20)) 2 = false ∧
      (∀ e ∈ j.table, e.2.ino = 2 →
        (inoAt i.table e.1).all (fun old => holds j.table old || (contentOf i old).isNone) = true) ∧
      i.contentAt [a] = some oneTask ∧ j.rowAt [a] = some ⟨[a], none, true, []⟩ :=
  ⟨toyLaws, by decide +kernel⟩

def lockedScan : Step := ⟨.startup [([d], (folder 3).stat)] [[d]], [], 20⟩

theorem sat_unreadable_is_kept :
    let i := run correct toy [scan inFolder 10]
    let j := run correct toy ([scan inFolder 10] ++ [lockedScan])
    Laws toy ∧ find i.table [d, c] = some (file 4 1 oneTask).stat ∧
      silentOn lockedScan.msg [d, c] = true ∧ blocked j.unreadable [d, c] = true ∧
      j.rowAt [d, c] = some ⟨[d, c], some oneTask, true, []⟩ :=
  ⟨toyLaws, by decide +kernel⟩

def rulesEvicted : Step := event (.changed [gi] .file) ignoresCOnline 20

theorem sat_rules_outlive_their_file :
    let i := run correct toy [scan ignoresC 10]
    let j := run correct toy ([scan ignoresC 10] ++ [rulesEvicted])
    Laws toy ∧ (∀ f ∈ folders [d, c],
        inoAt i.table (f ++ [toy.ignoreName]) = inoAt j.table (f ++ [toy.ignoreName]) ∧
        (inoAt i.table (f ++ [toy.ignoreName])).all (fun n =>
          (contentOf i n).isSome && !learns rulesEvicted (stepWith correct toy i rulesEvicted) n) =
            true) ∧
      (find i.table [d, c]).isSome = true ∧ (find j.table [d, c]).isSome = true ∧
      find i.table [gi] ≠ find j.table [gi] ∧ i.paths = [[a]] :=
  ⟨toyLaws, by decide +kernel⟩

def bothChanged : List Report :=
  [⟨.changed [a] .file, some (file 7 12 twoTasks).stat⟩,
    ⟨.changed [b] .file, some (file 7 12 twoTasks).stat⟩]

def wroteA : Written := ⟨[a], twoTasks, 13, none⟩

theorem sat_own_write_reaches_links :
    let i := run correct toy [scan linked1 10]
    let m := (file 7 12 twoTasks).stat
    Laws toy ∧ inoAt i.table wroteA.path = some m.ino ∧ m.kind = .file ∧
      bothChanged.all (fun r => r.stat == some m && onlyChanged r.event) = true ∧
      (∀ e ∈ i.table, e.2.ino = m.ino → ⟨.changed e.1 .file, some m⟩ ∈ bothChanged) ∧
      toy.mtime m < wroteA.since ∧ toy.onlineOnly m = false ∧ i.unreadable = [] ∧
      inoAt i.table [b] = some m.ino ∧
      (run correct toy ([scan linked1 10] ++ [⟨.own bothChanged (some wroteA), [], 14⟩])).rowAt [b] =
        some ⟨[b], some twoTasks, false, []⟩ :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_root_lost_inert : (run correct toy [scan readA 10]).rows ≠ [] := by decide +kernel

theorem sat_reads_only_needed :
    Laws toy ∧ (stepWith correct toy .empty (scan ignoresC 10)).reads = [[gi], [a]] ∧
      (stepWith correct toy (run correct toy [scan ignoresC 10]) (scan ignoresC 20)).reads = [] ∧
      (stepWith correct toy .empty (scan linked1 10)).reads.length = 1 :=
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
      (out.index.rowAt [b]).isSome = true ∧ i.kept = [] ∧
      (∀ e ∈ i.table ++ out.index.table, e.1 ≠ [b] → some e.2.ino ≠ inoAt i.table [b] ∧
        some e.2.ino ≠ inoAt out.index.table [b]) ∧
      ignoreFile toy [b] = false ∧
      (∀ e ∈ i.table, e.1 ≠ [b] → mustKnow toy i e = true →
        (knownOf i.memory e.2.ino).any (fun k => k.stat == some e.2) = true) ∧
      out.reads = [[b]] ∧ out.writes.length = 1 ∧ i.rows.length = 4 :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_quiet_startup :
    let i := run correct toy [scan vault 10]
    Laws toy ∧ i.unreadable = [] ∧ sameFiles (stats vault).reverse i.table = true ∧
      (∀ e ∈ i.table, (knownOf i.memory e.2.ino).all (fun k => !racy toy k) = true ∧
        (mustKnow toy i e = true → settledAs toy i e.2 = true)) ∧ i.rows.length = 4 :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_agenda_changes_exact :
    Laws toy ∧ (stepWith correct toy (run correct toy [scan readA 10])
        (event (.changed [a] .file) editedA 20)).agenda =
          [.external [a] (tasksOf toy [a] (some twoTasks))] ∧
      (stepWith correct toy (run correct toy [scan readA 10])
        (event (.changed [a] .file) touchedA 20)).agenda = [] :=
  ⟨toyLaws, by decide +kernel⟩

def today : Strata.Date := ⟨2026, 12, 7⟩
def firstTask : StrataAgenda.Loc := ⟨toyPathId [a], 0⟩
def secondTask : StrataAgenda.Loc := ⟨toyPathId [a], 20⟩

def saveA : Step :=
  ⟨.own [⟨.changed [a] .file, some (file 1 22 twoTasks).stat⟩]
    (some ⟨[a], twoTasks, 23, some (0, oneByte)⟩), [], 24⟩

def busyDay : List Life :=
  [.user (.act firstTask .done), .user (.act secondTask .done), .step saveA,
    .user (.date ⟨2026, 12, 8⟩), .step (tick [] 30)]

theorem sat_agenda_follows_index :
    let i := run correct toy [scan editedA 20]
    Laws toy ∧ busyDay.all Life.fair = true ∧
      ticketsFit correct toy i (StrataAgenda.initState (i.tasks toy) today) busyDay = true ∧
      (StrataAgenda.specRun (i.tasks toy) today (agendaOps correct toy i busyDay)).pending.map (·.loc) =
        [secondTask] ∧
      (i.tasks toy).length = 2 :=
  ⟨toyLaws, by decide +kernel⟩

def threePending : StrataAgenda.State :=
  ⟨tasksOf toy [a] (some twoTasks), today,
    [⟨0, firstTask, .done, today, 1⟩, ⟨1, secondTask, .done, today, 2⟩,
      ⟨2, ⟨toyPathId [b], 0⟩, .done, today, 1⟩],
    [(0, toyPathId [a]), (1, toyPathId [a]), (2, toyPathId [b])], 3⟩

theorem sat_pending_actions_survive :
    let out := stepWith correct toy (run correct toy [scan editedA 20]) saveA
    Laws toy ∧ ticketFits threePending toy saveA.msg = true ∧
      writeBack saveA.msg = some ⟨[a], twoTasks, 0, oneByte⟩ ∧
      out.index.contentAt [a] = some twoTasks ∧
      ((out.agenda.map (Change.op toy)).foldl StrataAgenda.specStep threePending).pending.map (·.id) =
        [1, 2] :=
  ⟨toyLaws, by decide +kernel⟩

theorem sat_mirrors_watcher :
    startsWatching leftoverRow = true ∧ startsWatching lockedAtLaunch = true ∧
      (stepsOf StrataWatch.normalise toy .empty leftoverRow).length = 3 ∧
      (run correct toy ([scan inFolder 10] ++
        stepsOf StrataWatch.normalise toy .empty (lockedAtLaunch.take 1))).kept = [[d, c]] := by
  decide +kernel

theorem no_locate_is_sound (env : Env) (w : Watch) (v : Disk) (ts u : List Path) :
    StrataWatch.LocateSound ((seen v ts u).fs env w) := by
  intro f i q hf
  cases hf

theorem sat_table_catches_up :
    StrataWatch.shadowWF (stats vault) = true ∧ StrataWatch.diskWF (stats savedB) = true ∧
      StrataWatch.LocateSound ((seen savedB [[b]]).fs toy ⟨stats vault, []⟩) ∧
      (seen savedB [[b]]).unreadable = [] ∧
      reportedOrRescanned (stats vault) (seen savedB [[b]]).disk (seen savedB [[b]]).batch = true ∧
      sameFiles (stats vault) (stats savedB) = false :=
  ⟨by decide +kernel, by decide +kernel, no_locate_is_sound _ _ _ _ _, by decide +kernel⟩

def linkedBefore : List Step :=
  [scan linked1 10, ⟨.own bothChanged (some wroteA), linked2, 14⟩]

theorem sat_index_follows_vault :
    Laws toy ∧ startsWatching linkedWrite = true ∧
      stepsOf StrataWatch.normalise toy .empty linkedWrite = linkedBefore ++ [tick linked2 20] ∧
      sameFiles (watched StrataWatch.normalise toy .empty linkedWrite).table (stats linked2) = true ∧
      (watched StrataWatch.normalise toy .empty linkedWrite).unreadable = [] ∧
      (tick linked2 20).msg ≠ .rootLost ∧ diskOK linked2 = true ∧
      editsShow toy (sights correct toy .empty (linkedBefore ++ [tick linked2 20])) ∧
      noSilentEdits correct toy linkedBefore (tick linked2 20) = true ∧
      (run correct toy (linkedBefore ++ [tick linked2 20])).contentAt [b] = some twoTasks :=
  ⟨toyLaws, by decide +kernel⟩

end StrataIndex.Examples
