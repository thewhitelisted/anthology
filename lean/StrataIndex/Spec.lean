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
  folder_by_folder : ∀ (rs rs' : Rules) (p : Path),
    (∀ d c, StrataWatch.strictUnder d p = true → ((d, c) ∈ rs ↔ (d, c) ∈ rs')) →
    env.ignoredFolder rs p = env.ignoredFolder rs' p
  ignored_folder_hides : ∀ (rs : Rules) (d p : Path),
    env.ignoredFolder rs d = true → StrataWatch.strictUnder d p = true →
    env.ignored rs p = true ∧ env.ignoredFolder rs p = true
  offsets_distinct : ∀ c, ((env.parse c).tasks.map (·.loc.offset)).Nodup
  pathId_injective : ∀ p q, env.pathId p = env.pathId q → p = q

def names : Env → Msg → Path → Bool := namesWith correct

def Index.rules (env : Env) (i : Index) : Rules := StrataIndex.rulesWith correct env i.table i.memory []

def Index.eligible (env : Env) (i : Index) (p : Path) : Bool :=
  StrataIndex.eligible env (i.rules env) p

def contentOf (i : Index) (ino : Nat) : Option Content := (knownOf i.memory ino).map (·.content)

def borrowedBy (i : Index) (ino : Nat) : Bool := (knownOf i.memory ino).any (·.borrowed)

def Index.folderInoAt (i : Index) (p : Path) : Option Nat :=
  (i.folders.find? (fun f => f.1 == p)).map (·.2)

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

structure Recalled where
  since : Nat
  content : Content
  borrowed : Bool
deriving DecidableEq, Repr

def latest (xs : List (Path × Recalled)) : Option Recalled :=
  (xs.find? (fun x => xs.all (fun y =>
    decide (y.2.since < x.2.since) || (y.2.since == x.2.since && decide (x.1 ≤ y.1))))).map (·.2)

def remembered (env : Env) : List Moment → Nat → Option Recalled
  | [], _ => none
  | m :: earlier, n =>
    let before := (earlier.head?.map (·.table)).getD []
    let allowed (r : Recalled) : Bool := !r.borrowed || !onlineOnlyIn env m.table n
    if !holds m.table n then none
    else
      match m.learned.reverse.find? (fun l => l.stat.ino == n) with
      | some l => some ⟨l.since, l.content, false⟩
      | none => ((remembered env earlier n).filter allowed).or
          (latest (m.table.filterMap (fun e =>
            if e.2.ino != n then none
            else (inoAt before e.1).bind (fun o =>
              if o = n then none
              else (((remembered env earlier o).map (fun r =>
                { r with borrowed := r.borrowed || holds m.table o || holds before n })).filter
                  allowed).map (fun r => (e.1, r))))))

def lastKnown (cfg : Config) (env : Env) (steps : List Step) (ino : Nat) : Option Content :=
  (remembered env (moments cfg env .empty steps).reverse ino).map (·.content)

def sightsOf (env : Env) (now : Nat) (d : Disk) : List Sight :=
  d.filterMap (fun e => if e.2.stat.kind = .file && !env.onlineOnly e.2.stat then
    some ⟨now, e.2.stat, e.2.content⟩ else none)

def sightsIn (env : Env) (s : Step) (j : Index) : List Sight :=
  (ownSight j s.msg).filter (fun x => decide (env.mtime x.stat < x.since)) ++
    sightsOf env s.now s.view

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
  (forRules correct env j.table (j.rules env) e.2 || j.eligible env e.1) && !env.onlineOnly e.2 &&
    !blocked j.unreadable e.1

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
    (∀ f ∈ (run cfg env (steps ++ [s])).table, f.2.ino = e.stat.ino →
      f.2 = e.stat ∨ blocked (run cfg env (steps ++ [s])).unreadable f.1 = true) →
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
      holds m.table ino = true ∧ (∀ l ∈ m.learned, l.stat.ino ≠ ino) ∧
        (borrowedBy (run cfg env steps) ino = false ∨ onlineOnlyIn env m.table ino = false)) →
    ∀ p r, inoAt (run cfg env (steps ++ later)).table p = some ino →
      (run cfg env (steps ++ later)).rowAt p = some r → r.content = some c

def bringsNothing (env : Env) (i j : Index) (ino : Nat) : Bool :=
  (contentOf i ino).isNone || (borrowedBy i ino && onlineOnlyIn env j.table ino)

def mayTakeOver (env : Env) (i j : Index) (old ino : Nat) : Bool :=
  old != ino && (!onlineOnlyIn env j.table ino ||
    (!holds j.table old && !holds i.table ino && !borrowedBy i old))

def ReplacementInherits (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (s : Step) (q : Path) (old ino : Nat) (c : Content),
    let i := run cfg env steps
    let j := run cfg env (steps ++ [s])
    inoAt i.table q = some old → contentOf i old = some c → inoAt j.table q = some ino →
    (∀ e ∈ j.table, e.2.ino = ino → e.1 = q) → mayTakeOver env i j old ino = true →
    bringsNothing env i j ino = true → learns s (stepWith cfg env i s) ino = false →
    contentOf j ino = some c

def NeverIndexedIsNameOnly (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (s : Step) (q : Path) (ino : Nat) (r : FileRow), Laws env →
    let i := run cfg env steps
    let j := run cfg env (steps ++ [s])
    inoAt j.table q = some ino → bringsNothing env i j ino = true →
    learns s (stepWith cfg env i s) ino = false →
    (∀ e ∈ j.table, e.2.ino = ino → (inoAt i.table e.1).all (fun old =>
      !mayTakeOver env i j old ino || (contentOf i old).isNone) = true) →
    j.rowAt q = some r → r = ⟨q, none, true, []⟩

def leavesAlone (msg : Msg) (p : Path) (m : Meta) : Bool :=
  match msg with
  | .startup t _ => find (files t) p == some m
  | .batch rs _ _ => !rs.any (fun r => about r p)
  | .own rs _ => !rs.any (fun r => about r p)
  | .tick => true
  | .rootLost => true

def UnreadableIsKept (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (s : Step) (p : Path) (m : Meta), Laws env →
    let i := run cfg env steps
    let j := run cfg env (steps ++ [s])
    find i.table p = some m → leavesAlone s.msg p m = true →
    find j.table p = some m ∧
    (bringsNothing env i j m.ino = false → learns s (stepWith cfg env i s) m.ino = false →
      contentOf j m.ino = contentOf i m.ino) ∧
    (blocked j.unreadable p = true → (j.rowAt p).all (·.stale) = true)

def RulesOutliveTheirFile (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (s : Step) (p : Path), Laws env →
    let i := run cfg env steps
    let j := run cfg env (steps ++ [s])
    (∀ f ∈ folders p, inoAt i.table (f ++ [env.ignoreName]) = inoAt j.table (f ++ [env.ignoreName]) ∧
      (inoAt i.table (f ++ [env.ignoreName])).all (fun n =>
        !learns s (stepWith cfg env i s) n &&
          (!bringsNothing env i j n || ((contentOf i n).isNone && (contentOf j n).isNone))) = true) →
    (find i.table p).isSome = true → (find j.table p).isSome = true →
    (j.rowAt p).isSome = (i.rowAt p).isSome

abbrev RuleReader := Env → (Path × Meta → Option Content) → Table → Rules

def SkippedRulesChangeNothing (rr : RuleReader) : Prop :=
  ∀ (env : Env) (contentOf : Path × Meta → Option Content) (t : Table) (p : Path), Laws env →
    env.ignored (rr env contentOf t) p =
      env.ignored ((t.filter (fun e => ignoreFile env e.1)).flatMap (fun e =>
        addRule [] e.1 (contentOf e))) p

def readableAs (view : Disk) (e : Path × Meta) : Bool :=
  (lookup view e.1).any (fun f => f.stat == e.2)

def onlyChanged : StrataWatch.Event → Bool
  | .changed _ .file => true
  | _ => false

def OwnWriteReachesLinks (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (rs : List Report) (w : Written) (view : Disk) (now : Nat)
    (m : Meta) (q : Path) (r : FileRow), Laws env →
    let i := run cfg env steps
    let j := run cfg env (steps ++ [⟨.own rs (some w), view, now⟩])
    inoAt i.table w.path = some m.ino → m.kind = .file →
    rs.all (fun r => r.stat == some m && onlyChanged r.event) = true →
    (∀ e ∈ i.table, e.2.ino = m.ino → ⟨.changed e.1 .file, some m⟩ ∈ rs) →
    (∀ f ∈ view, f.2.stat = m → f.2.content = w.content) →
    inoAt i.table q = some m.ino → j.rowAt q = some r →
    r.content = some w.content ∧
      (env.onlineOnly m = false → blocked j.unreadable q = false →
        env.mtime m < w.since ∨ readableAs view (q, m) = true → r.stale = false)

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
    let out := stepWith cfg env i ⟨.startup t i.unreadable, view, now⟩
    sameFiles t i.table = true →
    (∀ e ∈ i.table, (knownOf i.memory e.2.ino).all (fun k => !racy env k) = true ∧
      (mustKnow env i e = true → settledAs env i e.2 = true)) →
    out.reads = [] ∧ out.writes = [] ∧ out.agenda = [] ∧ out.index.rows = i.rows ∧
    ∀ e ∈ i.table, knownOf out.index.memory e.2.ino = knownOf i.memory e.2.ino

def writeBack : Msg → Option WriteBack := writeBackWith correct

def changesAt (env : Env) (msg : Msg) (i j : Index) (p : Path) : List Change :=
  match (writeBack msg).filter (fun b => b.path == p) with
  | none => outside env p (i.contentAt p) (j.contentAt p)
  | some b =>
    outside env p (i.contentAt p) (shownAs j p b.base) ++
    [match b.edit with
      | some e => .ours p (tasksOf env p (shownAs j p b.content)) b.id e
      | none => .failed p b.id] ++
    outside env p (shownAs j p b.content) (j.contentAt p)

def AgendaChangesExact (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (s : Step) (p : Path), Laws env →
    let i := run cfg env steps
    let out := stepWith cfg env i s
    out.agenda.filter (fun c => c.path == p) = changesAt env s.msg i out.index p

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
  (writeBack msg).all (fun b =>
    (b.edit.isNone || StrataAgenda.ticketPathOk st.tickets b.id (env.pathId b.path)) &&
      st.pending.all (fun x => x.id != b.id || x.loc.path == env.pathId b.path))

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
    let j := run cfg env (steps ++ Life.steps life)
    let st := StrataAgenda.specRun (i.tasks env) today (agendaOps cfg env i life)
    (StrataAgenda.run {} (i.tasks env) today (agendaOps cfg env i life)).view =
        StrataAgenda.agenda ((j.tasks env).map (fun x => StrataAgenda.replayAt st.pending x.loc x))
          st.today ∧
      ∀ p, st.disk.filter (fun x => x.loc.path == env.pathId p) = j.tasksAt env p

def pendingAt (env : Env) (ps : List StrataAgenda.Pending) (p : Path) : List StrataAgenda.Pending :=
  ps.filter (fun x => x.loc.path == env.pathId p)

def PendingActionsExact (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (s : Step) (st : StrataAgenda.State) (p : Path), Laws env →
    let i := run cfg env steps
    let out := stepWith cfg env i s
    let j := out.index
    let after := (out.agenda.map (Change.op env)).foldl StrataAgenda.specStep st
    let here := pendingAt env st.pending p
    ticketFits st env s.msg = true →
    ((∀ b, writeBack s.msg = some b → b.path ≠ p) →
      pendingAt env after.pending p = if i.contentAt p = j.contentAt p then here else []) ∧
    ∀ b, writeBack s.msg = some b → b.path = p →
      pendingAt env after.pending p =
        if i.contentAt p = shownAs j p b.base ∧ j.contentAt p = shownAs j p b.content then
          match b.edit with
          | some e => (here.filter (fun x => x.id != b.id)).filterMap
              (StrataAgenda.remapPending (env.pathId p) e (j.tasksAt env p))
          | none => StrataAgenda.dropFrom here b.id
        else []

def toldBy (rs : List Report) (p : Path) : Option (Option Meta) :=
  match rs.findSome? (fun r => if StrataWatch.postSubject r.event = some p then r.stat else none) with
  | some m => some (some m)
  | none => if rs.any (fun r => match r.event with
      | .removed q _ => q == p
      | .renamed q _ _ _ => q == p
      | _ => false) then some none else none

def told : Msg → Path → Option (Option Meta)
  | .startup t _, p => some (find t p)
  | .batch rs _ _, p => toldBy rs p
  | .own rs _, p => toldBy rs p
  | .tick, _ => none
  | .rootLost, _ => none

def FollowsMessages (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (s : Step) (p : Path),
    let i := run cfg env steps
    let j := run cfg env (steps ++ [s])
    let is (kind : StrataWatch.Kind) (m : Meta) : Bool := StrataWatch.wanted p && decide (m.kind = kind)
    (keys j.table).Nodup ∧ (j.folders.map (·.1)).Nodup ∧
    find j.table p = (told s.msg p).elim (find i.table p) (·.filter (is .file)) ∧
    j.folderInoAt p = (told s.msg p).elim (i.folderInoAt p) (fun m => (m.filter (is .dir)).map (·.ino)) ∧
    (j.unreadable = match s.msg with
      | .startup _ u => u
      | .batch _ _ u => u
      | _ => i.unreadable) ∧
    ∀ u ∈ j.unreadable, u <+: p → (j.rowAt p).all (·.stale) = true

def rescannedBy : Msg → List Path
  | .batch _ rescanned _ => rescanned
  | _ => []

def NamedNoteIsCurrent (cfg : Config) : Prop :=
  ∀ (env : Env) (steps : List Step) (s : Step) (p : Path) (e : Entry), Laws env →
    let j := run cfg env (steps ++ [s])
    editsShow env (sights cfg env .empty (steps ++ [s])) →
    (told s.msg p).isSome = true ∨ (∃ f ∈ rescannedBy s.msg, env.foldPath f <+: env.foldPath p) →
    find j.table p = some e.stat → lookup s.view p = some e →
    (∀ f ∈ s.view, f.2.stat = e.stat → f.2.content = e.content) →
    (∀ f ∈ j.table, f.2.ino = e.stat.ino → f.2 = e.stat) →
    env.onlineOnly e.stat = false → (∀ u ∈ j.unreadable, ¬ u <+: p) → j.eligible env p = true →
    ∃ r, j.rowAt p = some r ∧ r.content = some e.content ∧ r.stale = false

def Delivered (W : Watcher) (env : Env) (w : Watch) (hs : List Happening) (steps : List Step) :
    Prop :=
  (steps.map (·.msg)).filter (fun m => m != .tick) = messages W env w hs

instance (W : Watcher) (env : Env) (w : Watch) (hs : List Happening) (steps : List Step) :
    Decidable (Delivered W env w hs steps) :=
  inferInstanceAs (Decidable (_ = _))

def folderInoIn (t : Table) (p : Path) : Option Nat :=
  ((find t p).filter (fun m => StrataWatch.wanted p && decide (m.kind = .dir))).map (·.ino)

def MirrorsWatcher (cfg : Config) (W : Watcher) : Prop :=
  ∀ (env : Env) (earlier steps : List Step) (hs : List Happening) (p : Path),
    Delivered W env (run cfg env earlier).watch hs steps →
    let j := run cfg env (earlier ++ steps)
    let w := watched W env (run cfg env earlier).watch hs
    j.unreadable = w.unreadable ∧ find j.table p = find (files w.table) p ∧
      j.folderInoAt p = folderInoIn w.table p

def reportedOrRescanned (sh now : Table) (b : StrataWatch.Batch) : Bool :=
  (StrataWatch.diffPaths sh now).all (fun p =>
    b.touched.contains p || b.rescan.any (fun r => r.isPrefixOf p) ||
      b.touched.any (fun t => StrataWatch.wanted t && (StrataWatch.strictUnder t p ||
        (inoAt sh p).any (fun n => inoAt sh t == some n || inoAt now t == some n))))

def foldersOnce (t : Table) : Bool :=
  t.all (fun e => t.all (fun f => decide (e.2.kind ≠ .dir) || decide (f.2.kind ≠ .dir) ||
    e.2.ino != f.2.ino || e.1 == f.1))

def tableOK (t : Table) : Bool := StrataWatch.nodupKeys t && t.all (fun e => StrataWatch.wanted e.1)

def parentsListed (t : Table) : Bool :=
  t.all (fun e => decide (e.1.length ≤ 1) || (keys t).contains e.1.dropLast)

structure Possible (W : Watcher) (env : Env) (w : Watch) (x : Emission) : Prop where
  known_ok : tableOK w.table = true
  folders_once : foldersOnce w.table = true
  disk_ok : StrataWatch.diskWF x.disk = true
  locate_ok : StrataWatch.LocateSound (x.fs W env w.table)

def TableCatchesUp (W : Watcher) : Prop :=
  ∀ (env : Env) (w : Watch) (x : Emission) (p : Path), Possible W env w x → concealed x p = false →
    find (files (watch W env w (.started x)).1.table) p = find (files x.disk) p ∧
    find (files (watch W env w (.resumed x)).1.table) p = find (files x.disk) p ∧
    (reportedOrRescanned w.table (W.asKnown w.table x) (x.pass w) = true →
      find (files (watch W env w (.settled x)).1.table) p = find (files x.disk) p)

def folderIs (t : Table) (p : Path) (ino : Nat) : Bool :=
  (find t p).any (fun m => decide (m.kind = .dir) && m.ino == ino)

def samePlace (known : Table) (x : Emission) : Path → Path → Bool
  | [], [] => true
  | n :: d, k :: e =>
    let replaced := n == k && x.seen.all (fun f => !folderIs known (n :: d).reverse f.2.ino) &&
      samePlace known x d e
    match find x.disk (k :: e).reverse with
    | some m => decide (m.kind = .dir) && (folderIs known (n :: d).reverse m.ino ||
        (known.all (fun f => !folderIs known f.1 m.ino) && replaced))
    | none => replaced
  | _, _ => false

def sameFolder (known : Table) (x : Emission) (d e : Path) : Bool :=
  samePlace known x d.reverse e.reverse

def noFolderLeft (known : Table) (x : Emission) (d e t : Path) : Bool :=
  (folders t ++ [t]).all (fun u => (u.isEmpty && (find x.disk e).isSome) ||
    x.seen.all (fun f => !folderIs known (d ++ u) f.2.ino))

def unlistable (x : Emission) (e : Path) : Bool :=
  x.unreadable.contains e && (folders e).all (fun a => !x.unreadable.contains a)

def named (b : StrataWatch.Batch) (p : Path) : Bool :=
  b.touched.any (fun t => StrataWatch.wanted t && t.isPrefixOf p) || b.rescan.any (fun r => r.isPrefixOf p)

def traced (known : Table) (x : Emission) (d e : Path) : Bool :=
  (folders d ++ [d]).any (fun a => (find known a).any (fun m => decide (m.kind = .dir) &&
    known.all (fun k => k.2.ino != m.ino || k.1 == a) &&
    x.locate.any (fun f => (f m.ino).any (fun b => b != a && b.isPrefixOf e))))

def noticed (w : Watch) (x : Emission) (d e : Path) : Happening → Bool
  | .settled _ => d == e || named (x.pass w) e || (named (x.pass w) d && traced w.table x d e)
  | _ => true

def Happening.emission : Happening → Option Emission
  | .started x => some x
  | .settled x => some x
  | .resumed x => some x
  | _ => none

def Happening.pass (w : Watch) : Happening → StrataWatch.Batch
  | .settled x => x.pass w
  | _ => wholeVault

def behindSame (x : Emission) (q p : Path) : Bool :=
  x.unreadable.any (fun r => r.isPrefixOf q && r.isPrefixOf p)

def KeepsUnreadable (W : Watcher) : Prop :=
  ∀ (env : Env) (w : Watch) (h : Happening) (x : Emission) (p : Path), h.emission = some x →
    StrataWatch.wanted p = true →
    let after := (watch W env w h).1
    (blocked after.unreadable p = true → blocked x.unreadable p = true) ∧
    (blocked x.unreadable p = true → blocked w.unreadable p = true ∨ named (h.pass w) p = true →
      blocked after.unreadable p = true) ∧
    (∀ q, StrataWatch.wanted q = true → behindSame x q p = true →
      q ∈ (h.pass w).touched ++ (h.pass w).rescan ∨ find after.table q ≠ find w.table q →
      blocked after.unreadable p = true)

def ReadableAgainIsCurrent (W : Watcher) : Prop :=
  ∀ (env : Env) (w : Watch) (h : Happening) (x : Emission) (p : Path), h.emission = some x →
    StrataWatch.wanted p = true → blocked w.unreadable p = true → blocked x.unreadable p = false →
    find (watch W env w h).1.table p = find x.disk p ∧
      (watch W env w h).2.any (fun msg => names env msg p) = true

def reachedFrom (x : Emission) (r : Path) : Bool :=
  decide (r.length ≤ 1) || (find x.disk r.dropLast).any (fun m => decide (m.kind = .dir))

def StaysSound (W : Watcher) : Prop :=
  ∀ (env : Env) (w : Watch) (h : Happening) (x : Emission), h.emission = some x →
    Possible W env w x → x.barriers.all (reachedFrom x) = true →
    parentsListed (w.table ++ W.asKnown w.table x) = true →
    tableOK (watch W env w h).1.table = true ∧ foldersOnce (watch W env w h).1.table = true ∧
    (StrataWatch.treeClosed w.table = true ∨ (x.unreadable = [] ∧
        reportedOrRescanned w.table (W.asKnown w.table x) (h.pass w) = true) →
      StrataWatch.treeClosed (watch W env w h).1.table = true)

def MovesUnlistable (W : Watcher) : Prop :=
  ∀ (env : Env) (w : Watch) (h : Happening) (x : Emission) (d e t : Path) (m : Meta),
    h.emission = some x → Possible W env w x → unlistable x e = true →
    sameFolder w.table x d e = true → noticed w x d e h = true →
    (t = [] → find x.disk e = none) →
    StrataWatch.wanted (e ++ t) = true → noFolderLeft w.table x d e t = true →
    find w.table (d ++ t) = some m →
    find (watch W env w h).1.table (e ++ t) = some m

def LosesNothing (W : Watcher) : Prop :=
  ∀ (env : Env) (w : Watch) (x : Emission) (d e t : Path) (m : Meta),
    Possible W env w x → parentsListed (w.table ++ W.asKnown w.table x) = true →
    unlistable x e = true → sameFolder w.table x d e = true → traced w.table x d e = true →
    (t = [] → find x.disk e = none) →
    StrataWatch.wanted (e ++ t) = true → noFolderLeft w.table x d e t = true →
    find w.table (d ++ t) = some m →
    find (watch W env w (.settled x)).1.table (e ++ t) = some m ∨
      find (watch W env w (.settled x)).1.table (d ++ t) = some m

def InventsNothing (W : Watcher) : Prop :=
  ∀ (env : Env) (w : Watch) (h : Happening) (x : Emission) (p : Path) (m : Meta),
    h.emission = some x → Possible W env w x → concealed x p = true →
    reportedOrRescanned w.table (W.asKnown w.table x) (h.pass w) = true →
    find (watch W env w h).1.table p = some m →
    ∃ d e t, unlistable x e = true ∧ sameFolder w.table x d e = true ∧ p = e ++ t ∧
      find w.table (d ++ t) = some m

def MovedFolderKeepsNotes (cfg : Config) (W : Watcher) : Prop :=
  ∀ (env : Env) (earlier steps : List Step) (hs : List Happening) (s : Step) (h : Happening)
    (x : Emission) (d e t : Path) (m : Meta) (c : Content), Laws env →
    let i := run cfg env (earlier ++ steps)
    let w := watched W env (run cfg env earlier).watch hs
    let j := run cfg env (earlier ++ steps ++ [s])
    Delivered W env (run cfg env earlier).watch hs steps → (watch W env w h).2 = some s.msg →
    h.emission = some x → Possible W env w x → unlistable x e = true →
    sameFolder w.table x d e = true → noticed w x d e h = true →
    (t = [] → find x.disk e = none) →
    StrataWatch.wanted (e ++ t) = true → noFolderLeft w.table x d e t = true →
    find i.table (d ++ t) = some m → contentOf i m.ino = some c →
    (∀ f ∈ j.table, f.2.ino = m.ino → f.1 = e ++ t) →
    find j.table (e ++ t) = some m ∧ contentOf j m.ino = some c ∧
    (j.eligible env (e ++ t) = true →
      ∃ r, j.rowAt (e ++ t) = some r ∧ r.content = some c ∧
        (d ≠ e ∨ blocked j.unreadable e = true → r.stale = true))

def IndexFollowsVault (cfg : Config) (W : Watcher) : Prop :=
  ∀ (env : Env) (earlier later : List Step) (s : Step) (hs : List Happening), Laws env →
    Delivered W env (run cfg env earlier).watch hs (later ++ [s]) →
    let before := earlier ++ later
    let w := watched W env (run cfg env earlier).watch hs
    sameFiles w.table (stats s.view) = true → w.unreadable = [] → s.msg ≠ .rootLost →
    diskOK s.view = true → editsShow env (sights cfg env .empty (before ++ [s])) →
    noSilentEdits cfg env before s = true →
    SameRows (run cfg env (before ++ [s])) (rebuild env (lastKnown cfg env (before ++ [s])) s.view)

end StrataIndex
