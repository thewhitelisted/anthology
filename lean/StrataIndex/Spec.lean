import StrataIndex.Model

namespace StrataIndex

open StrataWatch (Path Meta Table)

def names : Env → Msg → Path → Bool := namesWith correct

def concerns : Env → Msg → Path → Bool := concernsWith correct

def eligible : Env → Disk → Path → Bool := eligibleWith correct

structure Laws (env : Env) : Prop where
  resolve_by_key : ∀ (s s' : List Path) (src : Path) (l : Link),
    (∀ x, env.foldPath x = env.linkKey src l → (x ∈ s ↔ x ∈ s')) →
    env.resolve s src l = env.resolve s' src l
  ignore_by_folder : ∀ (rs rs' : IgnoreFiles) (p : Path),
    (∀ d c, StrataWatch.strictUnder d p = true → ((d, c) ∈ rs ↔ (d, c) ∈ rs')) →
    env.ignored rs p = env.ignored rs' p
  offsets_distinct : ∀ c, ((env.parse c).tasks.map (·.loc.offset)).Nodup
  pathId_injective : ∀ p q, env.pathId p = env.pathId q → p = q

def ignoreFilesReadable (env : Env) (d : Disk) : Bool :=
  d.all (fun e => e.1.getLast? != some env.ignoreName || !e.2.dataless)

def inodesShare (d : Disk) : Bool :=
  d.all (fun e => d.all (fun f => e.2.stat.ino != f.2.stat.ino || e.2 == f.2))

def diskOK (env : Env) (d : Disk) : Bool :=
  decide (paths d).Nodup && ignoreFilesReadable env d && inodesShare d

def Step.looked (s : Step) : Option Disk :=
  match s.msg with
  | .rootLost => none
  | _ => s.view

def views (steps : List Step) : List Disk := steps.filterMap Step.looked

def viewsOK (env : Env) (steps : List Step) : Bool := (views steps).all (diskOK env)

def statIdentifiesContent (ds : List Disk) : Bool :=
  let readable := ds.flatten.filter (fun e => decide (e.2.stat.kind = .file) && !e.2.dataless)
  readable.all (fun e => readable.all (fun f => e.2.stat != f.2.stat || e.2.content == f.2.content))

def fileAt (d : Disk) (p : Path) : Option Entry :=
  (lookup d p).filter (fun e => decide (e.stat.kind = .file))

def settledSinceNamed (env : Env) (d : Disk) (p : Path) : List Step → Bool
  | [] => (fileAt d p).isNone
  | s :: earlier =>
    match s.looked with
    | none => settledSinceNamed env d p earlier
    | some v =>
      fileAt v p == fileAt d p && (names env s.msg p || settledSinceNamed env d p earlier)

def caughtUp (env : Env) (steps : List Step) (d : Disk) : Bool :=
  ((d :: views steps).flatMap paths).all (fun p =>
    !StrataWatch.wanted p || settledSinceNamed env d p steps.reverse)

def nothingOnlineOnly (d : Disk) : Bool := d.all (fun e => !e.2.dataless)

def SameIndex (i j : Index) : Prop := ∀ p, i.rowAt p = j.rowAt p

def TracksVault (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (d : Disk), Laws env →
    viewsOK env steps = true → diskOK env d = true → statIdentifiesContent (views steps) = true →
    caughtUp env steps d = true →
    SameIndex (run cfg env steps) (rebuild env (run cfg env steps).known d)

def TracksDiskAlone (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (d : Disk), Laws env →
    viewsOK env steps = true → diskOK env d = true → statIdentifiesContent (views steps) = true →
    caughtUp env steps d = true → nothingOnlineOnly d = true →
    SameIndex (run cfg env steps) (rebuild env [] d)

def ArrivalOrderFree (cfg : Config) : Prop :=
  ∀ (env : Env) (steps steps' : List Step) (d : Disk), Laws env →
    viewsOK env steps = true → viewsOK env steps' = true → diskOK env d = true →
    statIdentifiesContent (views steps) = true → statIdentifiesContent (views steps') = true →
    caughtUp env steps d = true → caughtUp env steps' d = true → nothingOnlineOnly d = true →
    SameIndex (run cfg env steps) (run cfg env steps')

abbrev Rebuilder := Env → Memory → Disk → Index

def WalkOrderFree (rb : Rebuilder) : Prop :=
  ∀ (env : Env) (mem : Memory) (d d' : Disk), Laws env → diskOK env d = true → d.Perm d' →
    SameIndex (rb env mem d) (rb env mem d')

def LinksMatchRows (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (p : Path) (r : FileRow), Laws env →
    viewsOK env steps = true → (run cfg env steps).rowAt p = some r →
    r.links = r.parsed.links.map (fun l => (l, env.resolve (run cfg env steps).paths p l))

def ReportedPathsFollowDisk (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (m : Msg) (d : Disk) (p : Path) (e : Entry), Laws env →
    viewsOK env (steps ++ [⟨m, some d⟩]) = true →
    statIdentifiesContent (views (steps ++ [⟨m, some d⟩])) = true →
    concerns env m p = true → eligible env d p = true → lookup d p = some e →
    ∃ r, (run cfg env (steps ++ [⟨m, some d⟩])).rowAt p = some r ∧ r.stale = e.dataless ∧
      (e.dataless = false → r.read = some (e.stat, e.content) ∧ r.parsed = env.parse e.content)

def IneligibleLeaves (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (m : Msg) (d : Disk) (p : Path), Laws env →
    viewsOK env (steps ++ [⟨m, some d⟩]) = true →
    concerns env m p = true → eligible env d p = false →
    (run cfg env (steps ++ [⟨m, some d⟩])).rowAt p = none

def OnlyEligibleRows (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (p : Path) (r : FileRow), Laws env →
    viewsOK env steps = true → (run cfg env steps).rowAt p = some r →
    ∃ d ∈ views steps, eligible env d p = true

def RootLostInert (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (s : Step), s.looked = none →
    stepWith cfg env (run cfg env steps) s = ⟨run cfg env steps, [], [], []⟩

def StartupIsRebuild (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (d : Disk), Laws env →
    viewsOK env (steps ++ [⟨.startup, some d⟩]) = true →
    statIdentifiesContent (views (steps ++ [⟨.startup, some d⟩])) = true →
    SameIndex (run cfg env (steps ++ [⟨.startup, some d⟩]))
      (rebuild env (recalled (run cfg env steps) d) d)

def ReadsOnlyChanged (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (m : Msg) (d : Disk), Laws env →
    viewsOK env (steps ++ [⟨m, some d⟩]) = true →
    (stepWith cfg env (run cfg env steps) ⟨m, some d⟩).reads.Nodup ∧
    ∀ p, p ∈ (stepWith cfg env (run cfg env steps) ⟨m, some d⟩).reads ↔
      concerns env m p = true ∧ eligible env d p = true ∧
        ∃ e, lookup d p = some e ∧ e.dataless = false ∧
          (((run cfg env steps).rowAt p).bind (·.read)).map (·.1) ≠ some e.stat

def NeverReadsOnlineOnly (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (m : Msg) (d : Disk) (p : Path) (e : Entry), Laws env →
    viewsOK env (steps ++ [⟨m, some d⟩]) = true → lookup d p = some e → e.dataless = true →
    p ∉ (stepWith cfg env (run cfg env steps) ⟨m, some d⟩).reads

def evictedIn (env : Env) (ino : Nat) (d : Disk) : Bool :=
  match d.filter (fun e => e.2.stat.ino == ino) with
  | [e] => e.2.dataless && eligible env d e.1
  | _ => false

def EvictedRowsSurvive (cfg : Config) : Prop :=
  ∀ (env : Env) (steps later : List Step) (d : Disk) (p q : Path) (r : FileRow) (m : Meta)
    (c : Content), Laws env →
    viewsOK env (steps ++ later) = true → diskOK env d = true →
    (run cfg env steps).rowAt p = some r → r.read = some (m, c) →
    (∀ s ∈ (run cfg env steps).files, s.ino = some m.ino → s.read = some (m, c)) →
    (d :: views later).all (evictedIn env m.ino) = true →
    caughtUp env (steps ++ later) d = true →
    inodeAt d q = some m.ino →
    ∃ r', (run cfg env (steps ++ later)).rowAt q = some r' ∧ r'.read = some (m, c) ∧
      r'.stale = true ∧ r'.parsed = env.parse c

def EvictedAfterReplaceKeepsRows (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (msg : Msg) (d : Disk) (q : Path) (r : FileRow) (e : Entry)
    (m : Meta) (c : Content), Laws env →
    viewsOK env (steps ++ [⟨msg, some d⟩]) = true →
    concerns env msg q = true → eligible env d q = true →
    lookup d q = some e → e.dataless = true →
    (run cfg env steps).rowAt q = some r → r.read = some (m, c) →
    (∀ s ∈ (run cfg env steps).files, s.ino ≠ some e.stat.ino) → holds d m.ino = false →
    ∃ r', (run cfg env (steps ++ [⟨msg, some d⟩])).rowAt q = some r' ∧ r'.read = some (m, c) ∧
      r'.stale = true ∧ r'.parsed = env.parse c

def NeverIndexedIsNameOnly (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (msg : Msg) (d : Disk) (q : Path) (e : Entry), Laws env →
    viewsOK env (steps ++ [⟨msg, some d⟩]) = true →
    concerns env msg q = true → eligible env d q = true →
    lookup d q = some e → e.dataless = true →
    (∀ s ∈ (run cfg env steps).files, s.ino ≠ some e.stat.ino) →
    (((run cfg env steps).rowAt q).bind (·.ino)).all (holds d) = true →
    (run cfg env (steps ++ [⟨msg, some d⟩])).rowAt q = some ⟨q, none, true, .empty, []⟩

def AgendaFollowsIndex (cfg : Config) : Prop :=
  ∀ (env : Env) (steps later : List Step) (today : Strata.Date), Laws env →
    viewsOK env (steps ++ later) = true →
    (StrataAgenda.run {} ((run cfg env steps).tasks env) today
        (feedFrom cfg env (run cfg env steps) later)).view =
      StrataAgenda.agenda ((run cfg env (steps ++ later)).tasks env) today

def AgendaChangesExact (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (s : Step), Laws env → viewsOK env (steps ++ [s]) = true →
    ((stepWith cfg env (run cfg env steps) s).agenda.map (·.1)).Nodup ∧
    ∀ p ts, (p, ts) ∈ (stepWith cfg env (run cfg env steps) s).agenda ↔
      (run cfg env steps).contentAt p ≠ (run cfg env (steps ++ [s])).contentAt p ∧
        ts = (run cfg env (steps ++ [s])).tasksAt env p

def targetAt (i : Index) (p : Path) (n : Nat) : Option (Link × Option Path) :=
  (i.rowAt p).bind (fun r => r.links[n]?)

def needed (i j : Index) : Write → Bool
  | .put r => j.rowAt r.path == some r &&
      ((i.rowAt r.path).isNone || i.contentAt r.path != j.contentAt r.path)
  | .stat p read stale =>
    match i.rowAt p, j.rowAt p with
    | some o, some n => o.content == n.content && n.read == read && n.stale == stale &&
        (o.read != n.read || o.stale != n.stale)
    | _, _ => false
  | .link p n t => i.contentAt p == j.contentAt p && targetAt i p n != targetAt j p n &&
      (targetAt j p n).map (·.2) == some t
  | .drop p => (i.rowAt p).isSome && (j.rowAt p).isNone

def Write.subject : Write → Path × Nat
  | .put r => (r.path, 0)
  | .drop p => (p, 0)
  | .stat p _ _ => (p, 1)
  | .link p n _ => (p, n + 2)

def WritesOnlyNeeded (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (s : Step), Laws env → viewsOK env (steps ++ [s]) = true →
    ((stepWith cfg env (run cfg env steps) s).writes.map Write.subject).Nodup ∧
    ∀ w ∈ (stepWith cfg env (run cfg env steps) s).writes,
      needed (run cfg env steps) (run cfg env (steps ++ [s])) w = true

def saved (p : Path) (d : Disk) : Step := ⟨.batch [.changed p .file] [], some d⟩

def OneFileUpdate (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (d : Disk) (p : Path) (r : FileRow) (m : Meta) (c : Content)
    (e : Entry), Laws env →
    viewsOK env (steps ++ [saved p d]) = true →
    p.getLast? ≠ some env.ignoreName →
    (run cfg env steps).rowAt p = some r → r.read = some (m, c) →
    (∀ x ∈ d, x.2.stat.ino = m.ino → x.1 = p) →
    eligible env d p = true → lookup d p = some e → e.dataless = false →
    let out := stepWith cfg env (run cfg env steps) (saved p d)
    (out.reads = [] ∨ out.reads = [p]) ∧
    (out.writes = [] ∨ ∃ w, out.writes = [w] ∧ w.path = p) ∧
    (out.agenda = [] ∨ ∃ ts, out.agenda = [(p, ts)])

def QuietStartup (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (d : Disk), Laws env →
    viewsOK env steps = true → diskOK env d = true → statIdentifiesContent (views steps) = true →
    caughtUp env steps d = true → nothingOnlineOnly d = true →
    stepWith cfg env (run cfg env steps) ⟨.startup, some d⟩ = ⟨run cfg env steps, [], [], []⟩

structure Emission where
  disk : Disk
  locate : Option (Nat → Option Path)
  batch : StrataWatch.Batch

def Emission.fs (env : Env) (x : Emission) : StrataWatch.Fs := ⟨stats x.disk, x.locate, env.fold⟩

def watched (N : StrataWatch.Normaliser) (env : Env) : Table → List Emission → List Step
  | _, [] => []
  | sh, x :: rest =>
    ⟨.batch (N sh (x.fs env) x.batch).events (N sh (x.fs env) x.batch).rescanned, some x.disk⟩ ::
      watched N env (N sh (x.fs env) x.batch).shadow rest

def reportedOrRescanned (sh now : Table) (b : StrataWatch.Batch) : Bool :=
  (StrataWatch.diffPaths sh now).all (fun p =>
    b.touched.contains p || b.rescan.any (fun r => r.isPrefixOf p) ||
      b.touched.any (fun t => StrataWatch.wanted t && (StrataWatch.strictUnder t p ||
        (StrataWatch.inoAt sh p).any (fun n =>
          StrataWatch.inoAt sh t == some n || StrataWatch.inoAt now t == some n))))

def allReported (N : StrataWatch.Normaliser) (env : Env) : Table → List Emission → Bool
  | _, [] => true
  | sh, x :: rest =>
    reportedOrRescanned sh (stats x.disk) x.batch &&
      allReported N env (N sh (x.fs env) x.batch).shadow rest

def statIdentifiesEntry (ds : List Disk) : Bool :=
  let files := ds.flatten.filter (fun e => decide (e.2.stat.kind = .file))
  files.all (fun e => files.all (fun f => e.2.stat != f.2.stat || e.2 == f.2))

def WatcherKeepsIndexCaughtUp (N : StrataWatch.Normaliser) : Prop :=
  ∀ (env : Env) (xs : List Emission) (x : Emission),
    (∀ y ∈ xs ++ [x], StrataWatch.diskWF (stats y.disk) = true ∧
      StrataWatch.LocateSound (y.fs env)) →
    allReported N env [] (xs ++ [x]) = true →
    statIdentifiesEntry ((xs ++ [x]).map (·.disk)) = true →
    caughtUp env (watched N env [] (xs ++ [x])) x.disk = true

end StrataIndex
