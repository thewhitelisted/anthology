import StrataIndex.Model

namespace StrataIndex

open StrataWatch (Path Meta Table find keys inoAt)

structure Laws (env : Env) : Prop where
  resolve_by_key : ∀ (s s' : List Path) (src : Path) (l : Link),
    (∀ x, env.foldPath x = env.linkKey src l → (x ∈ s ↔ x ∈ s')) →
    env.resolve s src l = env.resolve s' src l
  resolve_has_key : ∀ (s : List Path) (src : Path) (l : Link) (x : Path),
    env.resolve s src l = some x → env.foldPath x = env.linkKey src l
  ignore_by_folder : ∀ (rs rs' : Rules) (p : Path),
    (∀ d c, StrataWatch.strictUnder d p = true → ((d, c) ∈ rs ↔ (d, c) ∈ rs')) →
    env.ignored rs p = env.ignored rs' p
  offsets_distinct : ∀ c, ((env.parse c).tasks.map (·.loc.offset)).Nodup
  pathId_injective : ∀ p q, env.pathId p = env.pathId q → p = q

def names : Env → Msg → Path → Bool := namesWith correct

def Index.rules (env : Env) (i : Index) : Rules := StrataIndex.rulesWith correct env i.table i.memory []

def Index.eligible (env : Env) (i : Index) (p : Path) : Bool :=
  StrataIndex.eligible env (i.rules env) p

def contentOf (i : Index) (ino : Nat) : Option Content := (knownOf i.memory ino).map (·.content)

def sameFiles (t t' : Table) : Bool :=
  (keys (files t) ++ keys (files t')).all (fun p => find (files t) p == find (files t') p)

def linksAgree (t : Table) : Bool := t.all (fun e => t.all (fun f => e.2.ino != f.2.ino || e.2 == f.2))

def diskOK (d : Disk) : Bool :=
  decide (d.map (·.1)).Nodup && d.all (fun e => d.all (fun f => e.2.stat.ino != f.2.stat.ino || e.2 == f.2))

def nothingOnlineOnly (env : Env) (d : Disk) : Bool := d.all (fun e => !env.onlineOnly e.2.stat)

structure Sight where
  since : Nat
  stat : Meta
  content : Content
deriving DecidableEq, Repr

def ownSight (j : Index) : Msg → List Sight
  | .own _ (some w) => ((find j.table w.path).map (fun m => ⟨w.since, m, w.content⟩)).toList
  | _ => []

structure Moment where
  table : Table
  learned : List Sight

def learnedIn (s : Step) (out : Out) : List Sight :=
  ownSight out.index s.msg ++
    out.reads.filterMap (fun p => (lookup s.view p).map (fun e => ⟨s.now, e.stat, e.content⟩))

def learns (s : Step) (out : Out) (ino : Nat) : Bool :=
  (learnedIn s out).any (fun l => l.stat.ino == ino)

def moments (cfg : Config) (env : Env) : Index → List Step → List Moment
  | _, [] => []
  | i, s :: rest =>
    ⟨(stepWith cfg env i s).index.table, learnedIn s (stepWith cfg env i s)⟩ ::
      moments cfg env (stepWith cfg env i s).index rest

def latest (xs : List (Path × Nat × Content)) : Option (Nat × Content) :=
  (xs.find? (fun x => xs.all (fun y =>
    decide (y.2.1 < x.2.1) || (y.2.1 == x.2.1 && decide (x.1 ≤ y.1))))).map (·.2)

def remembered : List Moment → Nat → Option (Nat × Content)
  | [], _ => none
  | m :: earlier, n =>
    if !holds m.table n then none
    else
      match m.learned.reverse.find? (fun l => l.stat.ino == n) with
      | some l => some (l.since, l.content)
      | none => (remembered earlier n).or (latest (m.table.filterMap (fun e =>
          if e.2.ino != n then none
          else (inoAt ((earlier.head?.map (·.table)).getD []) e.1).bind (fun o =>
            if holds m.table o then none else (remembered earlier o).map (fun x => (e.1, x))))))

def lastKnown (cfg : Config) (env : Env) (steps : List Step) (ino : Nat) : Option Content :=
  (remembered (moments cfg env .empty steps).reverse ino).map (·.2)

def sightsOf (env : Env) (now : Nat) (d : Disk) : List Sight :=
  d.filterMap (fun e => if e.2.stat.kind = .file && !env.onlineOnly e.2.stat then
    some ⟨now, e.2.stat, e.2.content⟩ else none)

def sightsIn (env : Env) (s : Step) (j : Index) : List Sight :=
  ownSight j s.msg ++ sightsOf env s.now s.view

def sights (cfg : Config) (env : Env) : Index → List Step → List Sight
  | _, [] => []
  | i, s :: rest => sightsIn env s (stepWith cfg env i s).index ++
      sights cfg env (stepWith cfg env i s).index rest

def editsShow (env : Env) (xs : List Sight) : Prop :=
  xs.Pairwise (fun a b => a.stat = b.stat → a.content = b.content ∨ a.since ≤ env.mtime a.stat)

instance (env : Env) (xs : List Sight) : Decidable (editsShow env xs) :=
  inferInstanceAs (Decidable (xs.Pairwise _))

def namesFile (env : Env) (msg : Msg) (t : Table) (ino : Nat) : Bool :=
  t.any (fun f => f.2.ino == ino && names env msg f.1)

def settledAs (env : Env) (i : Index) (m : Meta) : Bool :=
  (knownOf i.memory m.ino).any (fun k => k.stat == some m && !racy env k)

def recheckedFile (env : Env) (i j : Index) (msg : Msg) (m : Meta) : Bool :=
  (knownOf i.memory m.ino).all (fun k =>
    k.stat != some m || !racy env k || namesFile env msg j.table m.ino)

def steadySinceNamed (cfg : Config) (env : Env) (m : Meta) (c : Content) :
    Bool → Index → List Step → Bool
  | named, _, [] => named
  | named, i, s :: rest =>
    let j := (stepWith cfg env i s).index
    steadySinceNamed cfg env m c ((named || namesFile env s.msg j.table m.ino) &&
      (sightsIn env s j).all (fun x => x.stat != m || x.content == c)) j rest

def noSilentEdit (cfg : Config) (env : Env) (steps : List Step) (s : Step) (e : Entry) : Bool :=
  recheckedFile env (run cfg env steps) (run cfg env (steps ++ [s])) s.msg e.stat ||
    steadySinceNamed cfg env e.stat e.content false .empty (steps ++ [s])

def noSilentEdits (cfg : Config) (env : Env) (steps : List Step) (s : Step) : Bool :=
  s.view.all (fun e => find (run cfg env (steps ++ [s])).table e.1 != some e.2.stat ||
    noSilentEdit cfg env steps s e.2)

structure CaughtUp (cfg : Config) (env : Env) (steps : List Step) (s : Step) : Prop where
  awake : s.msg ≠ .rootLost
  disk_ok : diskOK s.view = true
  edits_show : editsShow env (sights cfg env .empty (steps ++ [s]))
  table_current : sameFiles (run cfg env (steps ++ [s])).table (stats s.view) = true
  all_readable : (run cfg env (steps ++ [s])).unreadable = []
  no_silent_edits : noSilentEdits cfg env steps s = true

def mustKnow (env : Env) (j : Index) (e : Path × Meta) : Bool :=
  (forRules env j.table e.2 || j.eligible env e.1) && !env.onlineOnly e.2 && !blocked j.unreadable e.1

def SameRows (i : Index) (rows : List FileRow) : Prop := ∀ p, i.rowAt p = rowIn rows p

def TracksVault (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (s : Step), Laws env → CaughtUp cfg env steps s →
    SameRows (run cfg env (steps ++ [s])) (rebuild env (lastKnown cfg env (steps ++ [s])) s.view)

def TracksDiskAlone (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (s : Step), Laws env → CaughtUp cfg env steps s →
    nothingOnlineOnly env s.view = true →
    SameRows (run cfg env (steps ++ [s])) (rebuild env (fun _ => none) s.view)

def ArrivalOrderFree (cfg : Config) : Prop :=
  ∀ (env : Env) (steps steps' : List Step) (s s' : Step), Laws env →
    CaughtUp cfg env steps s → CaughtUp cfg env steps' s' → s.view.Perm s'.view →
    nothingOnlineOnly env s.view = true →
    ∀ p, (run cfg env (steps ++ [s])).rowAt p = (run cfg env (steps' ++ [s'])).rowAt p

abbrev Rebuilder := Env → (Nat → Option Content) → Disk → List FileRow

def WalkOrderFree (rb : Rebuilder) : Prop :=
  ∀ (env : Env) (last : Nat → Option Content) (d d' : Disk), Laws env → diskOK d = true →
    d.Perm d' → ∀ p, rowIn (rb env last d) p = rowIn (rb env last d') p

def StartupIsRebuild (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (t : Table) (d : Disk) (now : Nat), Laws env →
    diskOK d = true → sameFiles t (stats d) = true →
    editsShow env (sights cfg env .empty (steps ++ [⟨.startup t [], d, now⟩])) →
    SameRows (run cfg env (steps ++ [⟨.startup t [], d, now⟩]))
      (rebuild env (lastKnown cfg env (steps ++ [⟨.startup t [], d, now⟩])) d)

def ReadableFileIsCurrent (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (s : Step) (p : Path) (e : Entry), Laws env →
    s.msg ≠ .rootLost → editsShow env (sights cfg env .empty (steps ++ [s])) →
    noSilentEdit cfg env steps s e = true →
    find (run cfg env (steps ++ [s])).table p = some e.stat → lookup s.view p = some e →
    (∀ f ∈ s.view, f.2.stat = e.stat → f.2.content = e.content) →
    (∀ f ∈ (run cfg env (steps ++ [s])).table, f.2.ino = e.stat.ino → f.2 = e.stat) →
    env.onlineOnly e.stat = false → blocked (run cfg env (steps ++ [s])).unreadable p = false →
    (run cfg env (steps ++ [s])).eligible env p = true →
    ∃ r, (run cfg env (steps ++ [s])).rowAt p = some r ∧ r.content = some e.content ∧ r.stale = false

def SettledIsCurrent (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (d : Disk) (now : Nat), Laws env → diskOK d = true →
    editsShow env (sights cfg env .empty steps ++ sightsOf env now d) →
    sameFiles (run cfg env steps).table (stats d) = true → (run cfg env steps).unreadable = [] →
    (∀ e ∈ (run cfg env steps).table, mustKnow env (run cfg env steps) e = true →
      settledAs env (run cfg env steps) e.2 = true) →
    SameRows (run cfg env steps) (rebuild env (lastKnown cfg env steps) d)

def RowsAreEligibleFiles (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (p : Path), Laws env →
    ((run cfg env steps).rowAt p).isSome =
      ((find (run cfg env steps).table p).any (fun m => decide (m.kind = .file)) &&
        (run cfg env steps).eligible env p)

def RowsShowLastKnown (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (p : Path) (r : FileRow), Laws env →
    (run cfg env steps).rowAt p = some r →
    ∃ m, find (run cfg env steps).table p = some m ∧
      r.content = contentOf (run cfg env steps) m.ino ∧
      (r.stale = false ↔ env.onlineOnly m = false ∧ blocked (run cfg env steps).unreadable p = false ∧
        ∃ k, knownOf (run cfg env steps).memory m.ino = some k ∧ k.stat = some m)

def LinksMatchVault (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (p : Path) (r : FileRow), Laws env →
    (run cfg env steps).rowAt p = some r →
    r.links = (parsedLinks env r.content).map (fun l =>
      (l, (env.resolve (visibleFiles env (run cfg env steps).table) p l).filter
        (fun q => ((run cfg env steps).rowAt q).isSome)))

def RemembersLastRead (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (ino : Nat),
    contentOf (run cfg env steps) ino = lastKnown cfg env steps ino

def KnownContentFollowsFile (cfg : Config) : Prop :=
  ∀ (env : Env) (steps later : List Step) (ino : Nat) (c : Content), Laws env →
    contentOf (run cfg env steps) ino = some c →
    (∀ m ∈ moments cfg env (run cfg env steps) later,
      holds m.table ino = true ∧ ∀ l ∈ m.learned, l.stat.ino ≠ ino) →
    ∀ p r, inoAt (run cfg env (steps ++ later)).table p = some ino →
      (run cfg env (steps ++ later)).rowAt p = some r → r.content = some c

def ReplacementInherits (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (s : Step) (q : Path) (old ino : Nat) (c : Content),
    inoAt (run cfg env steps).table q = some old → contentOf (run cfg env steps) old = some c →
    inoAt (run cfg env (steps ++ [s])).table q = some ino →
    (∀ e ∈ (run cfg env (steps ++ [s])).table, e.2.ino = ino → e.1 = q) →
    holds (run cfg env (steps ++ [s])).table old = false →
    contentOf (run cfg env steps) ino = none →
    learns s (stepWith cfg env (run cfg env steps) s) ino = false →
    contentOf (run cfg env (steps ++ [s])) ino = some c

def NeverIndexedIsNameOnly (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (s : Step) (q : Path) (ino : Nat) (r : FileRow), Laws env →
    inoAt (run cfg env (steps ++ [s])).table q = some ino →
    contentOf (run cfg env steps) ino = none →
    learns s (stepWith cfg env (run cfg env steps) s) ino = false →
    (∀ e ∈ (run cfg env (steps ++ [s])).table, e.2.ino = ino →
      (inoAt (run cfg env steps).table e.1).all (fun old =>
        holds (run cfg env (steps ++ [s])).table old || (contentOf (run cfg env steps) old).isNone) =
          true) →
    (run cfg env (steps ++ [s])).rowAt q = some r → r = ⟨q, none, true, []⟩

def silentOn (msg : Msg) (p : Path) : Bool :=
  match msg with
  | .startup t u => blocked u p && (find (files t) p).isNone
  | .batch rs _ u => blocked u p && !rs.any (fun r => about r p)
  | .own rs _ => !rs.any (fun r => about r p)
  | .tick => true
  | .rootLost => true

def UnreadableIsKept (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (s : Step) (p : Path) (m : Meta), Laws env →
    find (run cfg env steps).table p = some m → silentOn s.msg p = true →
    find (run cfg env (steps ++ [s])).table p = some m ∧
    (blocked (run cfg env (steps ++ [s])).unreadable p = true →
      ((run cfg env (steps ++ [s])).rowAt p).all (·.stale) = true)

def RulesOutliveTheirFile (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (s : Step) (p : Path), Laws env →
    (∀ f ∈ folders p,
      inoAt (run cfg env steps).table (f ++ [env.ignoreName]) =
        inoAt (run cfg env (steps ++ [s])).table (f ++ [env.ignoreName]) ∧
      (inoAt (run cfg env steps).table (f ++ [env.ignoreName])).all (fun n =>
        (contentOf (run cfg env steps) n).isSome &&
          !learns s (stepWith cfg env (run cfg env steps) s) n) = true) →
    (find (run cfg env steps).table p).isSome = true →
    (find (run cfg env (steps ++ [s])).table p).isSome = true →
    ((run cfg env (steps ++ [s])).rowAt p).isSome = ((run cfg env steps).rowAt p).isSome

def onlyChanged : StrataWatch.Event → Bool
  | .changed _ .file => true
  | _ => false

def OwnWriteReachesLinks (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (rs : List Report) (w : Written) (view : Disk) (now : Nat)
    (m : Meta) (q : Path) (r : FileRow), Laws env →
    inoAt (run cfg env steps).table w.path = some m.ino → m.kind = .file →
    rs.all (fun r => r.stat == some m && onlyChanged r.event) = true →
    (∀ e ∈ (run cfg env steps).table, e.2.ino = m.ino → ⟨.changed e.1 .file, some m⟩ ∈ rs) →
    env.mtime m < w.since → env.onlineOnly m = false → (run cfg env steps).unreadable = [] →
    inoAt (run cfg env steps).table q = some m.ino →
    (run cfg env (steps ++ [⟨.own rs (some w), view, now⟩])).rowAt q = some r →
    r.content = some w.content ∧ r.stale = false

def RootLostInert (cfg : Config) : Prop :=
  ∀ (env : Env) (i : Index) (view : Disk) (now : Nat),
    stepWith cfg env i ⟨.rootLost, view, now⟩ = ⟨i, [], [], []⟩

def unsettled (env : Env) (i j : Index) (msg : Msg) (m : Meta) : Bool :=
  match ownSight j msg with
  | o :: _ =>
    if o.stat.ino = m.ino then o.stat != m || decide (o.since ≤ env.mtime m) else unsettledBefore
  | [] => unsettledBefore
where
  unsettledBefore : Bool := (knownOf i.memory m.ino).all (fun k =>
    k.stat != some m || (racy env k && namesFile env msg j.table m.ino))

def readableAs (view : Disk) (e : Path × Meta) : Bool :=
  (lookup view e.1).any (fun f => f.stat == e.2)

def ReadsOnlyNeeded (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (s : Step), Laws env →
    let i := run cfg env steps
    let out := stepWith cfg env i s
    out.reads.Nodup ∧
    (linksAgree out.index.table = true → (out.reads.map (inoAt out.index.table)).Nodup) ∧
    (∀ p ∈ out.reads, ∃ m, find out.index.table p = some m ∧
      mustKnow env out.index (p, m) = true ∧ readableAs s.view (p, m) = true ∧
      (linksAgree out.index.table = true → unsettled env i out.index s.msg m = true)) ∧
    (s.msg ≠ .rootLost → ∀ e ∈ out.index.table, mustKnow env out.index e = true →
      readableAs s.view e = true → unsettled env i out.index s.msg e.2 = true →
      learns s out e.2.ino = true)

def NeverReadsOnlineOnly (cfg : Config) : Prop :=
  ∀ (env : Env) (i : Index) (s : Step), ∀ p ∈ (stepWith cfg env i s).reads,
    blocked (stepWith cfg env i s).index.unreadable p = false ∧
    ∃ e, lookup s.view p = some e ∧ env.onlineOnly e.stat = false

def targetAt (i : Index) (p : Path) (n : Nat) : Option (Link × Option Path) :=
  (i.rowAt p).bind (fun r => r.links[n]?)

def needed (i j : Index) : Write → Bool
  | .put r => j.rowAt r.path == some r &&
      ((i.rowAt r.path).isNone || i.contentAt r.path != j.contentAt r.path)
  | .stale p b =>
    match i.rowAt p, j.rowAt p with
    | some o, some n => o.content == n.content && n.stale == b && o.stale != b
    | _, _ => false
  | .link p n t => (i.rowAt p).isSome && (j.rowAt p).isSome && i.contentAt p == j.contentAt p &&
      targetAt i p n != targetAt j p n && (targetAt j p n).map (·.2) == some t
  | .drop p => (i.rowAt p).isSome && (j.rowAt p).isNone

def Write.subject : Write → Path × Nat
  | .put r => (r.path, 0)
  | .drop p => (p, 0)
  | .stale p _ => (p, 1)
  | .link p n _ => (p, n + 2)

def WritesOnlyNeeded (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (s : Step), Laws env →
    ((stepWith cfg env (run cfg env steps) s).writes.map Write.subject).Nodup ∧
    ∀ w ∈ (stepWith cfg env (run cfg env steps) s).writes,
      needed (run cfg env steps) (run cfg env (steps ++ [s])) w = true

def savesOnly (msg : Msg) (p : Path) (u : List Path) : Bool :=
  let onP (rs : List Report) := rs.all (fun r => r.event == .changed p .file)
  match msg with
  | .batch rs [] u' => onP rs && u' == u
  | .own rs w => onP rs && w.all (fun x => x.path == p)
  | _ => false

def OneFileUpdate (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (s : Step) (p : Path), Laws env →
    let i := run cfg env steps
    let out := stepWith cfg env i s
    savesOnly s.msg p i.unreadable = true →
    (i.rowAt p).isSome = true → (out.index.rowAt p).isSome = true →
    i.kept = [] →
    (∀ e ∈ i.table ++ out.index.table, e.1 ≠ p → some e.2.ino ≠ inoAt i.table p ∧
      some e.2.ino ≠ inoAt out.index.table p) →
    ignoreFile env p = false →
    (∀ e ∈ i.table, e.1 ≠ p → mustKnow env i e = true →
      (knownOf i.memory e.2.ino).any (fun k => k.stat == some e.2) = true) →
    (out.reads = [] ∨ out.reads = [p]) ∧
    (out.writes = [] ∨ ∃ w, out.writes = [w] ∧ w.path = p) ∧
    (∀ c ∈ out.agenda, c.path = p) ∧
    (∀ q, q ≠ p → out.index.rowAt q = i.rowAt q) ∧
    (∀ e ∈ i.table, e.1 ≠ p → knownOf out.index.memory e.2.ino = knownOf i.memory e.2.ino)

def QuietStartup (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (t : Table) (view : Disk) (now : Nat), Laws env →
    let i := run cfg env steps
    let out := stepWith cfg env i ⟨.startup t [], view, now⟩
    i.unreadable = [] → sameFiles t i.table = true →
    (∀ e ∈ i.table, (knownOf i.memory e.2.ino).all (fun k => !racy env k) = true ∧
      (mustKnow env i e = true → settledAs env i e.2 = true)) →
    out.reads = [] ∧ out.writes = [] ∧ out.agenda = [] ∧ out.index.rows = i.rows ∧
    ∀ e ∈ i.table, knownOf out.index.memory e.2.ino = knownOf i.memory e.2.ino

def writeBack : Msg → Option WriteBack := writeBackWith correct

def AgendaChangesExact (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (s : Step), Laws env →
    let i := run cfg env steps
    let out := stepWith cfg env i s
    out.agenda.Nodup ∧
    (∀ p ts, .external p ts ∈ out.agenda ↔
      shownBefore (writeBack s.msg) i out.index p ≠ out.index.contentAt p ∧
        ts = out.index.tasksAt env p) ∧
    ∀ p ts k e, .ours p ts k e ∈ out.agenda ↔
      ∃ c, writeBack s.msg = some ⟨p, c, k, e⟩ ∧
        ts = tasksOf env p ((out.index.rowAt p).map (fun _ => c))

inductive Life where
  | step (s : Step)
  | user (op : StrataAgenda.Op)

def byUser : StrataAgenda.Op → Bool
  | .act _ _ => true
  | .date _ => true
  | .resolve _ .fail => true
  | _ => false

def Life.fair : Life → Bool
  | .step _ => true
  | .user op => byUser op

def Life.steps : List Life → List Step :=
  List.filterMap (fun l => match l with
    | .step s => some s
    | .user _ => none)

def agendaOps (cfg : Config) (env : Env) : Index → List Life → List StrataAgenda.Op
  | _, [] => []
  | i, .user op :: rest => op :: agendaOps cfg env i rest
  | i, .step s :: rest => (stepWith cfg env i s).agenda.map (Change.op env) ++
      agendaOps cfg env (stepWith cfg env i s).index rest

def ticketFits (st : StrataAgenda.State) (env : Env) (msg : Msg) : Bool :=
  (writeBack msg).all (fun b => StrataAgenda.ticketPathOk st.tickets b.id (env.pathId b.path))

def ticketsFit (cfg : Config) (env : Env) : Index → StrataAgenda.State → List Life → Bool
  | _, _, [] => true
  | i, st, .user op :: rest => ticketsFit cfg env i (StrataAgenda.specStep st op) rest
  | i, st, .step s :: rest => ticketFits st env s.msg &&
      ticketsFit cfg env (stepWith cfg env i s).index
        (((stepWith cfg env i s).agenda.map (Change.op env)).foldl StrataAgenda.specStep st) rest

def AgendaFollowsIndex (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (life : List Life) (today : Strata.Date), Laws env →
    life.all Life.fair = true →
    let i := run cfg env steps
    ticketsFit cfg env i (StrataAgenda.initState (i.tasks env) today) life = true →
    let st := StrataAgenda.specRun (i.tasks env) today (agendaOps cfg env i life)
    (StrataAgenda.run {} (i.tasks env) today (agendaOps cfg env i life)).view =
      StrataAgenda.agenda (((run cfg env (steps ++ Life.steps life)).tasks env).map
        (fun x => StrataAgenda.replayAt st.pending x.loc x)) st.today

def PendingActionsSurvive (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (s : Step) (st : StrataAgenda.State) (q : Path), Laws env →
    let i := run cfg env steps
    let out := stepWith cfg env i s
    let after := (out.agenda.map (Change.op env)).foldl StrataAgenda.specStep st
    ticketFits st env s.msg = true →
    (∀ b, writeBack s.msg = some b → ∀ x ∈ after.pending, x.id ≠ b.id) ∧
    ∀ x ∈ st.pending, x.loc.path = env.pathId q → (∀ b, writeBack s.msg = some b → x.id ≠ b.id) →
      ((∀ b, writeBack s.msg = some b → b.path ≠ q) → i.contentAt q = out.index.contentAt q →
        x ∈ after.pending) ∧
      ∀ b y, writeBack s.msg = some b → b.path = q → out.index.contentAt q = some b.content →
        StrataAgenda.remapPending (env.pathId q) b.edit (out.index.tasksAt env q) x = some y →
        y ∈ after.pending

def startsWatching : List Handled → Bool
  | ⟨.started _, _, _⟩ :: _ => true
  | _ => false

def MirrorsWatcher (cfg : Config) (N : StrataWatch.Normaliser) : Prop :=
  ∀ (env : Env) (earlier : List Step) (hs : List Handled) (p : Path), startsWatching hs = true →
    let i := run cfg env (earlier ++ stepsOf N env .empty hs)
    let w := watched N env .empty hs
    i.unreadable = w.unreadable ∧
      (blocked w.unreadable p = false → find i.table p = find (files w.table) p)

def reportedOrRescanned (sh now : Table) (b : StrataWatch.Batch) : Bool :=
  (StrataWatch.diffPaths sh now).all (fun p =>
    b.touched.contains p || b.rescan.any (fun r => r.isPrefixOf p) ||
      b.touched.any (fun t => StrataWatch.wanted t && (StrataWatch.strictUnder t p ||
        (inoAt sh p).any (fun n => inoAt sh t == some n || inoAt now t == some n))))

def TableCatchesUp (N : StrataWatch.Normaliser) : Prop :=
  ∀ (env : Env) (w : Watch) (x : Emission), StrataWatch.shadowWF w.table = true →
    StrataWatch.diskWF x.disk = true → StrataWatch.LocateSound (x.fs env w) → x.unreadable = [] →
    sameFiles (watch N env w (.started x)).1.table x.disk = true ∧
    sameFiles (watch N env w (.resumed x)).1.table x.disk = true ∧
    (reportedOrRescanned w.table x.disk x.batch = true →
      sameFiles (watch N env w (.settled x)).1.table x.disk = true)

def IndexFollowsVault (cfg : Config) (N : StrataWatch.Normaliser) : Prop :=
  ∀ (env : Env) (earlier before : List Step) (hs : List Handled) (s : Step), Laws env →
    startsWatching hs = true → earlier ++ stepsOf N env .empty hs = before ++ [s] →
    sameFiles (watched N env .empty hs).table (stats s.view) = true →
    (watched N env .empty hs).unreadable = [] → s.msg ≠ .rootLost → diskOK s.view = true →
    editsShow env (sights cfg env .empty (before ++ [s])) →
    noSilentEdits cfg env before s = true →
    SameRows (run cfg env (before ++ [s])) (rebuild env (lastKnown cfg env (before ++ [s])) s.view)

end StrataIndex
