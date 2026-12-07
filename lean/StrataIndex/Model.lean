import StrataWatch.Spec
import StrataAgenda.Model

namespace StrataIndex

open StrataWatch (Name Path Kind Meta Event Table find keys inoAt wanted)

abbrev Content := Nat
abbrev Link := List Nat
abbrev Task := StrataAgenda.Task

structure Parsed where
  links : List Link
  tasks : List Task
deriving DecidableEq, Repr

abbrev Rules := List (Path × Content)

structure Env where
  fold : Name → Name
  hidden : Name → Bool
  note : Name → Bool
  ignoreName : Name
  ignored : Rules → Path → Bool
  mtime : Meta → Nat
  onlineOnly : Meta → Bool
  parse : Content → Parsed
  linkKey : Path → Link → Path
  resolve : List Path → Path → Link → Option Path
  pathId : Path → Nat

def Env.foldPath (env : Env) (p : Path) : Path := p.map env.fold

structure Entry where
  stat : Meta
  content : Content
deriving DecidableEq, Repr

abbrev Disk := List (Path × Entry)

def lookup (d : Disk) (p : Path) : Option Entry :=
  (d.find? (fun e => decide (e.1 = p))).map (·.2)

def stats (d : Disk) : Table := d.map (fun e => (e.1, e.2.stat))

structure Known where
  stat : Option Meta
  content : Content
  since : Nat
deriving DecidableEq, Repr

abbrev Memory := List (Nat × Known)

def knownOf (mem : Memory) (ino : Nat) : Option Known :=
  (mem.find? (fun e => e.1 == ino)).map (·.2)

def learn (mem : Memory) (ino : Nat) (k : Known) : Memory :=
  (ino, k) :: mem.filter (fun e => e.1 != ino)

structure FileRow where
  path : Path
  content : Option Content
  stale : Bool
  links : List (Link × Option Path)
deriving DecidableEq, Repr

structure Index where
  table : Table
  kept : List Path
  unreadable : List Path
  memory : Memory
  rows : List FileRow
deriving DecidableEq, Repr

def Index.empty : Index := ⟨[], [], [], [], []⟩

def Index.paths (i : Index) : List Path := i.rows.map (·.path)

def rowIn (rows : List FileRow) (p : Path) : Option FileRow := rows.find? (fun r => r.path == p)

def Index.rowAt (i : Index) (p : Path) : Option FileRow := rowIn i.rows p

def Index.contentAt (i : Index) (p : Path) : Option Content := (i.rowAt p).bind (·.content)

structure Report where
  event : Event
  stat : Option Meta
deriving DecidableEq, Repr

structure Written where
  path : Path
  content : Content
  since : Nat
  ticket : Option (Nat × StrataAgenda.Edit)
deriving DecidableEq, Repr

inductive Msg where
  | startup (table : Table) (unreadable : List Path)
  | batch (reports : List Report) (rescanned unreadable : List Path)
  | own (reports : List Report) (written : Option Written)
  | tick
  | rootLost
deriving DecidableEq, Repr

structure Step where
  msg : Msg
  view : Disk
  now : Nat
deriving DecidableEq, Repr

inductive Skip where
  | sameStat
  | sameStamp
  | never
deriving DecidableEq, Repr

inductive Carry where
  | inodeThenPath
  | inodeOnly
  | pathOnly
  | evenIfMoved
  | whileInPlace
deriving DecidableEq, Repr

inductive Among where
  | visible
  | indexed
deriving DecidableEq, Repr

inductive LinkChoice where
  | resolver
  | firstListed
deriving DecidableEq, Repr

inductive Relink where
  | byKey
  | unresolvedOnly
  | rowsOnly
  | everything
deriving DecidableEq, Repr

inductive Feed where
  | changed
  | touched
  | presentOnly
deriving DecidableEq, Repr

structure Config where
  followsDisk : Bool := false
  ownLinks : Bool := true
  indexesSymlinks : Bool := false
  onlineOnlyIsGone : Bool := false
  unreadableIsGone : Bool := false
  missingIsGone : Bool := false
  startupKeeps : Bool := true
  keptForever : Bool := false
  unreadableSticks : Bool := false
  carry : Carry := .inodeThenPath
  newestWins : Bool := true
  forgetsUnindexed : Bool := false
  racyClean : Bool := true
  doubtSticks : Bool := true
  rescanFolds : Bool := true
  retries : Bool := true
  skip : Skip := .sameStat
  trustsView : Bool := false
  readsOnlineOnly : Bool := false
  rulesLastKnown : Bool := true
  ignoreWidens : Bool := true
  dropsIneligible : Bool := true
  nameOnlyAsEmpty : Bool := false
  linkChoice : LinkChoice := .resolver
  among : Among := .visible
  keepsUnindexedTargets : Bool := false
  relink : Relink := .byKey
  rewritesTouched : Bool := false
  feed : Feed := .changed
  ownIsExternal : Bool := false
  rootLostClears : Bool := false
deriving DecidableEq, Repr

def correct : Config := {}

def blocked (unreadable : List Path) (p : Path) : Bool := unreadable.any (fun r => r.isPrefixOf p)

def isFile (cfg : Config) (m : Meta) : Bool :=
  decide (m.kind = .file) || (cfg.indexesSymlinks && decide (m.kind = .symlink))

def filesWith (cfg : Config) (t : Table) : Table :=
  (StrataWatch.dedup (keys t)).filterMap (fun p =>
    (find t p).bind (fun m => if wanted p && isFile cfg m then some (p, m) else none))

def files : Table → Table := filesWith correct

def leaves (rs : List Report) (p : Path) : Bool :=
  rs.any (fun r => match r.event with
    | .removed q _ => q == p
    | .renamed q _ _ _ => q == p
    | _ => false)

def arrivals (rs : List Report) : Table :=
  rs.filterMap (fun r =>
    (StrataWatch.postSubject r.event).bind (fun p => r.stat.map (fun m => (p, m))))

def about (r : Report) (p : Path) : Bool :=
  StrataWatch.preSubject r.event == some p || StrataWatch.postSubject r.event == some p

def subjects (rs : List Report) : List Path :=
  rs.flatMap (fun r =>
    [StrataWatch.preSubject r.event, StrataWatch.postSubject r.event].filterMap id)

def followWith (cfg : Config) (t : Table) (rs : List Report) (view : Disk) : Table :=
  if cfg.followsDisk then
    filesWith cfg ((subjects rs).filterMap (fun p => (lookup view p).map (fun e => (p, e.stat))) ++
      t.filter (fun e => !(subjects rs).contains e.1))
  else filesWith cfg (arrivals rs ++ t.filter (fun e => !leaves rs e.1))

def ownReports (cfg : Config) (rs : List Report) : Option Written → List Report
  | some w => if cfg.ownLinks then rs else rs.filter (fun r => about r w.path)
  | none => rs

def nextTable (cfg : Config) (i : Index) (s : Step) : Table × List Path :=
  match s.msg with
  | .startup t u =>
    let fresh := filesWith cfg (if cfg.followsDisk then stats s.view else t)
    let held := i.table.filter (fun e =>
      cfg.startupKeeps && blocked u e.1 && (find fresh e.1).isNone)
    (fresh ++ held, keys held)
  | .batch rs _ u =>
    (followWith cfg (i.table.filter (fun e =>
        cfg.keptForever || !i.kept.contains e.1 || blocked u e.1)) rs s.view,
      i.kept.filter (fun p => blocked u p && !(keys (arrivals rs)).contains p))
  | .own rs w =>
    (followWith cfg i.table (ownReports cfg rs w) s.view,
      i.kept.filter (fun p => !(keys (arrivals rs)).contains p))
  | _ => (i.table, i.kept)

def nextUnreadable (cfg : Config) (i : Index) : Msg → List Path
  | .startup _ u => u
  | .batch _ _ u => if cfg.unreadableSticks then i.unreadable ++ u else u
  | _ => i.unreadable

def prune (cfg : Config) (env : Env) (unreadable : List Path) (view : Disk) (t : Table) : Table :=
  t.filter (fun e => !(cfg.unreadableIsGone && blocked unreadable e.1) &&
    !(cfg.missingIsGone && (lookup view e.1).isNone) &&
    !(cfg.onlineOnlyIsGone && env.onlineOnly e.2))

def holds (t : Table) (ino : Nat) : Bool := t.any (fun e => e.2.ino == ino)

def newest (cfg : Config) : List (Path × Known) → Option (Path × Known)
  | [] => none
  | x :: xs =>
    match newest cfg xs with
    | none => some x
    | some y =>
      if (cfg.newestWins && decide (y.2.since < x.2.since)) ||
          ((!cfg.newestWins || x.2.since == y.2.since) && decide (x.1 ≤ y.1)) then some x
      else some y

def inheritedWith (cfg : Config) (old new : Table) (mem : Memory) (ino : Nat) : Option Known :=
  (newest cfg (new.filterMap (fun e =>
    if e.2.ino != ino then none
    else (inoAt old e.1).bind (fun o =>
      if holds new o && cfg.carry == .inodeThenPath then none
      else (knownOf mem o).map (fun k =>
        (e.1, if o = ino then k else { k with stat := none })))))).map (·.2)

def movedAway (old new : Table) (ino : Nat) : Bool :=
  new.any (fun e => e.2.ino == ino && inoAt old e.1 != some ino)

def carriedWith (cfg : Config) (old new : Table) (mem : Memory) (ino : Nat) : Option Known :=
  match cfg.carry with
  | .inodeThenPath => (knownOf mem ino).or (inheritedWith cfg old new mem ino)
  | .evenIfMoved => (knownOf mem ino).or (inheritedWith cfg old new mem ino)
  | .inodeOnly => knownOf mem ino
  | .pathOnly => inheritedWith cfg old new mem ino
  | .whileInPlace =>
    ((knownOf mem ino).filter (fun k => k.stat.isSome || !movedAway old new ino)).or
      (inheritedWith correct old new mem ino)

def carryAll (cfg : Config) (old new : Table) (mem : Memory) : Memory :=
  (StrataWatch.dedupNat (new.map (·.2.ino))).filterMap (fun n =>
    (carriedWith cfg old new mem n).map (fun k => (n, k)))

def under (env : Env) (root p : Path) : Bool := (env.foldPath root).isPrefixOf (env.foldPath p)

def namesWith (cfg : Config) (env : Env) : Msg → Path → Bool
  | .startup _ _, _ => true
  | .batch rs rescanned _, p =>
    rs.any (fun r => about r p) ||
      rescanned.any (fun r => if cfg.rescanFolds then under env r p else r.isPrefixOf p)
  | .own rs _, p => rs.any (fun r => about r p)
  | .tick, _ => false
  | .rootLost, _ => false

def racy (env : Env) (k : Known) : Bool := k.stat.any (fun m => decide (k.since ≤ env.mtime m))

def unlessRacy (cfg : Config) (env : Env) (k : Known) : Known :=
  if cfg.racyClean && racy env k then { k with stat := none } else k

def doubtNamed (cfg : Config) (env : Env) (msg : Msg) (new : Table) (mem : Memory) : Memory :=
  mem.map (fun e =>
    if new.any (fun f => f.2.ino == e.1 && namesWith cfg env msg f.1) then
      (e.1, unlessRacy cfg env e.2)
    else e)

def recordWritten (cfg : Config) (env : Env) (new : Table) (mem : Memory) : Msg → Memory
  | .own _ (some w) =>
    match find new w.path with
    | some m => learn mem m.ino (unlessRacy cfg env ⟨some m, w.content, w.since⟩)
    | none => mem
  | _ => mem

def fits (cfg : Config) (mem : Memory) (m : Meta) : Bool :=
  (knownOf mem m.ino).any (fun k => k.stat.any (fun o =>
    if cfg.skip = .sameStamp then o.stamp == m.stamp else o == m))

structure Looked where
  memory : Memory
  reads : List Path
deriving DecidableEq, Repr

def look (cfg : Config) (env : Env) (unreadable : List Path) (s : Step) (acc : Looked)
    (e : Path × Meta) : Looked :=
  if (env.onlineOnly e.2 && !cfg.readsOnlineOnly) || blocked unreadable e.1 ||
      (fits cfg acc.memory e.2 && cfg.skip != .never) ||
      (!cfg.retries && !namesWith cfg env s.msg e.1) then acc
  else
    match lookup s.view e.1 with
    | none => acc
    | some f =>
      if f.stat = e.2 || cfg.trustsView then
        ⟨learn acc.memory e.2.ino ⟨some e.2, f.content, s.now⟩, acc.reads ++ [e.1]⟩
      else acc

def inTheOpen (env : Env) (p : Path) : Bool := p.all (fun n => !env.hidden n)

def visible (env : Env) (p : Path) : Bool := wanted p && inTheOpen env p

def ignoreFile (env : Env) (p : Path) : Bool :=
  p.getLast? == some env.ignoreName && inTheOpen env p.dropLast

def rulesWith (cfg : Config) (env : Env) (t : Table) (mem : Memory) (unreadable : List Path) :
    Rules :=
  t.filterMap (fun e =>
    if ignoreFile env e.1 && (cfg.rulesLastKnown ||
        (fits cfg mem e.2 && !env.onlineOnly e.2 && !blocked unreadable e.1)) then
      (knownOf mem e.2.ino).map (fun k => (e.1.dropLast, k.content))
    else none)

def eligible (env : Env) (rs : Rules) (p : Path) : Bool :=
  visible env p && p.getLast?.any env.note && !env.ignored rs p

def forRules (env : Env) (t : Table) (m : Meta) : Bool :=
  t.any (fun f => ignoreFile env f.1 && f.2.ino == m.ino)

def visibleFiles (env : Env) (t : Table) : List Path := (keys t).filter (visible env)

def restoreDoubted (cfg : Config) (before after : Memory) : Memory :=
  if cfg.doubtSticks then after
  else after.map (fun e =>
    match knownOf before e.1 with
    | some k =>
      if e.2.stat.isNone && k.content = e.2.content then (e.1, { e.2 with stat := k.stat }) else e
    | none => e)

structure Gathered where
  memory : Memory
  rules : Rules
  reads : List Path

def gather (cfg : Config) (env : Env) (i : Index) (table : Table) (unreadable : List Path)
    (s : Step) : Gathered :=
  let carried := carryAll cfg i.table table i.memory
  let start := recordWritten cfg env table (doubtNamed cfg env s.msg table carried) s.msg
  let first := (table.filter (fun e => forRules env table e.2)).foldl (look cfg env unreadable s)
    ⟨start, []⟩
  let rs := rulesWith cfg env table first.memory unreadable
  let last := (table.filter (fun e => !forRules env table e.2 && eligible env rs e.1)).foldl
    (look cfg env unreadable s) first
  let memory := restoreDoubted cfg carried last.memory
  { memory := if cfg.forgetsUnindexed then memory.filter (fun k => table.any (fun e =>
        e.2.ino == k.1 && (forRules env table e.2 || eligible env rs e.1))) else memory
    rules := rulesWith cfg env table memory unreadable
    reads := last.reads }

def ruleAt (rs : Rules) (folder : Path) : Option Content :=
  (rs.find? (fun r => r.1 == folder)).map (·.2)

def folders (p : Path) : List Path := (List.range p.length).map p.take

structure State where
  table : Table
  unreadable : List Path
  memory : Memory
  rules : Rules

def Index.state (cfg : Config) (env : Env) (i : Index) : State :=
  ⟨i.table, i.unreadable, i.memory, rulesWith cfg env i.table i.memory i.unreadable⟩

def knownAt (st : State) (p : Path) : Option Known :=
  (find st.table p).bind (fun m => knownOf st.memory m.ino)

def touched (cfg : Config) (before after : State) (p : Path) : Bool :=
  find before.table p != find after.table p || knownAt before p != knownAt after p ||
    blocked before.unreadable p != blocked after.unreadable p ||
    (cfg.ignoreWidens && (folders p).any (fun f => ruleAt before.rules f != ruleAt after.rules f))

def settle (cfg : Config) (env : Env) (i : Index) (st : State) (p : Path) : Option FileRow :=
  match find st.table p with
  | none => none
  | some m =>
    if !eligible env st.rules p then (if cfg.dropsIneligible then none else i.rowAt p)
    else some {
      path := p
      content := ((knownOf st.memory m.ino).map (·.content)).or
        (if cfg.nameOnlyAsEmpty then some 0 else none)
      stale := env.onlineOnly m || blocked st.unreadable p || !fits cfg st.memory m
      links := [] }

def parsedLinks (env : Env) (c : Option Content) : List Link :=
  (c.map (fun x => (env.parse x).links)).getD []

structure Targets where
  visible : List Path
  indexed : List Path

def targetWith (cfg : Config) (env : Env) (ts : Targets) (src : Path) (l : Link) : Option Path :=
  let among := match cfg.among with
    | .visible => ts.visible
    | .indexed => ts.indexed
  let found := match cfg.linkChoice with
    | .resolver => env.resolve among src l
    | .firstListed => among.find? (fun p => env.foldPath p == env.linkKey src l)
  found.filter (fun p => cfg.keepsUnindexedTargets || ts.indexed.contains p)

def linked (cfg : Config) (env : Env) (ts : Targets) (r : FileRow) : FileRow :=
  { r with links := (parsedLinks env r.content).map (fun l => (l, targetWith cfg env ts r.path l)) }

def shifted (cfg : Config) (before after : Targets) : List Path :=
  (StrataWatch.dedup (before.visible ++ after.visible)).filter (fun p =>
    before.indexed.contains p != after.indexed.contains p ||
      (cfg.relink != .rowsOnly && before.visible.contains p != after.visible.contains p))

def retarget (cfg : Config) (env : Env) (before after : Targets) (moved : List Path) (src : Path)
    (l : Link) (t : Option Path) : Option Path :=
  let keyed (p : Path) : Bool := env.foldPath p == env.linkKey src l
  match cfg.relink with
  | .unresolvedOnly =>
    if t.isSome then t.filter after.indexed.contains
    else (after.indexed.filter (fun p => !before.indexed.contains p)).find? keyed
  | .everything => targetWith cfg env after src l
  | _ => if moved.any keyed then targetWith cfg env after src l else t

inductive Write where
  | put (row : FileRow)
  | stale (path : Path) (stale : Bool)
  | link (path : Path) (nth : Nat) (target : Option Path)
  | drop (path : Path)
deriving DecidableEq, Repr

def Write.path : Write → Path
  | .put r => r.path
  | .stale p _ => p
  | .link p _ _ => p
  | .drop p => p

def modify (rows : List FileRow) (p : Path) (f : FileRow → FileRow) : List FileRow :=
  rows.map (fun r => if r.path = p then f r else r)

def applyWrite (rows : List FileRow) : Write → List FileRow
  | .put r => if (rowIn rows r.path).isSome then modify rows r.path (fun _ => r) else rows ++ [r]
  | .stale p b => modify rows p (fun r => { r with stale := b })
  | .link p n t => modify rows p (fun r =>
      { r with links := r.links.mapIdx (fun k l => if k = n then (l.1, t) else l) })
  | .drop p => rows.filter (fun r => r.path != p)

def rowWrites (cfg : Config) (env : Env) (ts : Targets) (p : Path) :
    Option FileRow → Option FileRow → List Write
  | none, none => []
  | some _, none => [.drop p]
  | none, some n => [.put (linked cfg env ts n)]
  | some o, some n =>
    if o.content = n.content && !cfg.rewritesTouched then
      if o.stale = n.stale then [] else [.stale p n.stale]
    else [.put (linked cfg env ts n)]

def linkWrites (cfg : Config) (env : Env) (before after : Targets) (moved : List Path)
    (r : FileRow) : List Write :=
  (r.links.zipIdx.map (fun x =>
    let t := retarget cfg env before after moved r.path x.1.1 x.1.2
    if t = x.1.2 && cfg.relink != .everything then [] else [Write.link r.path x.2 t])).flatten

def rowsWritten (ws : List Write) : List Path :=
  ws.filterMap (fun w => match w with
    | .put r => some r.path
    | .drop p => some p
    | _ => none)

inductive Change where
  | external (path : Path) (tasks : List Task)
  | ours (path : Path) (tasks : List Task) (id : Nat) (edit : StrataAgenda.Edit)
deriving DecidableEq, Repr

def Change.path : Change → Path
  | .external p _ => p
  | .ours p _ _ _ => p

def Change.op (env : Env) : Change → StrataAgenda.Op
  | .external p ts => .file (env.pathId p) ts
  | .ours p ts k e => .resolve k (.ok (env.pathId p) ts e)

def tasksOf (env : Env) (p : Path) (c : Option Content) : List Task :=
  ((c.map (fun x => (env.parse x).tasks)).getD []).map
    (fun t => { t with loc := ⟨env.pathId p, t.loc.offset⟩ })

def Index.tasksAt (env : Env) (i : Index) (p : Path) : List Task :=
  tasksOf env p (i.contentAt p)

def Index.tasks (env : Env) (i : Index) : List Task :=
  i.rows.flatMap (fun r => tasksOf env r.path r.content)

structure WriteBack where
  path : Path
  content : Content
  id : Nat
  edit : StrataAgenda.Edit
deriving DecidableEq, Repr

def writeBackWith (cfg : Config) : Msg → Option WriteBack
  | .own _ (some w) =>
    if cfg.ownIsExternal then none else w.ticket.map (fun t => ⟨w.path, w.content, t.1, t.2⟩)
  | _ => none

def shownBefore (b : Option WriteBack) (i j : Index) (p : Path) : Option Content :=
  match b with
  | some b => if b.path = p then (j.rowAt p).map (fun _ => b.content) else i.contentAt p
  | none => i.contentAt p

structure Out where
  index : Index
  reads : List Path
  writes : List Write
  agenda : List Change
deriving DecidableEq, Repr

def quiet (i : Index) : Out := ⟨i, [], [], []⟩

def feedWith (cfg : Config) (env : Env) (msg : Msg) (scope : List Path) (i j : Index) :
    List Change :=
  let back := writeBackWith cfg msg
  let external := (StrataWatch.dedup (scope ++ back.toList.map (·.path))).filter (fun p =>
    match cfg.feed with
    | .changed => shownBefore back i j p != j.contentAt p
    | .touched => true
    | .presentOnly => shownBefore back i j p != j.contentAt p && (j.rowAt p).isSome)
  back.toList.map (fun b =>
      .ours b.path (tasksOf env b.path (shownBefore back i j b.path)) b.id b.edit) ++
    external.map (fun p => .external p (j.tasksAt env p))

def refresh (cfg : Config) (env : Env) (i : Index) (s : Step) : Out :=
  let unreadable := nextUnreadable cfg i s.msg
  let table := prune cfg env unreadable s.view (nextTable cfg i s).1
  let got := gather cfg env i table unreadable s
  let before := i.state cfg env
  let after : State := ⟨table, unreadable, got.memory, got.rules⟩
  let scope := (StrataWatch.dedup (keys table ++ i.paths)).filter (fun p =>
    touched cfg before after p || (cfg.rewritesTouched && namesWith cfg env s.msg p))
  let settled := scope.map (fun p => (p, settle cfg env i after p))
  let indexed := i.paths.filter (fun p => !scope.contains p) ++
    (settled.filter (·.2.isSome)).map (·.1)
  let was : Targets := ⟨visibleFiles env i.table, i.paths⟩
  let now : Targets := ⟨visibleFiles env table, indexed⟩
  let rowPart := settled.flatMap (fun x => rowWrites cfg env now x.1 (i.rowAt x.1) x.2)
  let moved := shifted cfg was now
  let linkPart := (i.rows.filter (fun r => !(rowsWritten rowPart).contains r.path)).flatMap
    (linkWrites cfg env was now moved)
  let writes := rowPart ++ linkPart
  let index : Index :=
    ⟨table, (nextTable cfg i s).2, unreadable, got.memory, writes.foldl applyWrite i.rows⟩
  ⟨index, got.reads, writes, feedWith cfg env s.msg scope i index⟩

def stepWith (cfg : Config) (env : Env) (i : Index) (s : Step) : Out :=
  match s.msg with
  | .rootLost =>
    if cfg.rootLostClears then refresh cfg env i ⟨.startup [] [], s.view, s.now⟩ else quiet i
  | _ => refresh cfg env i s

def runFrom (cfg : Config) (env : Env) (i : Index) (steps : List Step) : Index :=
  steps.foldl (fun i s => (stepWith cfg env i s).index) i

def run (cfg : Config) (env : Env) (steps : List Step) : Index := runFrom cfg env .empty steps

def rebuildWith (cfg : Config) (env : Env) (last : Nat → Option Content) (d : Disk) :
    List FileRow :=
  let t := files (stats d)
  let contentOf (e : Path × Meta) : Option Content :=
    if env.onlineOnly e.2 then last e.2.ino else (lookup d e.1).map (·.content)
  let rs : Rules := t.filterMap (fun e =>
    if ignoreFile env e.1 then (contentOf e).map (fun c => (e.1.dropLast, c)) else none)
  let listed := t.filter (fun e => eligible env rs e.1)
  let ts : Targets := ⟨visibleFiles env t, keys listed⟩
  listed.map (fun e => linked cfg env ts ⟨e.1, contentOf e, env.onlineOnly e.2, []⟩)

def rebuild : Env → (Nat → Option Content) → Disk → List FileRow := rebuildWith correct

structure Emission where
  disk : Table
  locate : Option (Nat → Option Path)
  batch : StrataWatch.Batch
  unreadable : List Path

structure Watch where
  table : Table
  unreadable : List Path
deriving DecidableEq, Repr

def Watch.empty : Watch := ⟨[], []⟩

inductive Happening where
  | started (x : Emission)
  | settled (x : Emission)
  | resumed (x : Emission)
  | wrote (after : Table) (written : Option Written)
  | idle
  | lost

structure Handled where
  what : Happening
  view : Disk
  now : Nat

def masked (w : Watch) (x : Emission) : Table :=
  x.disk.filter (fun e => !blocked x.unreadable e.1) ++
    w.table.filter (fun e => blocked x.unreadable e.1)

def Emission.fs (env : Env) (w : Watch) (x : Emission) : StrataWatch.Fs :=
  ⟨masked w x, x.locate, env.fold⟩

def report (t : Table) (e : Event) : Report :=
  ⟨e, (StrataWatch.postSubject e).bind (find t)⟩

def reportsBetween (before after : Table) : List Report :=
  (StrataWatch.dedup (keys (files before) ++ keys (files after))).filterMap (fun p =>
    match find (files before) p, find (files after) p with
    | some _, none => some ⟨.removed p .file, none⟩
    | none, some m => some ⟨.created p .file, some m⟩
    | some o, some m => if o = m then none else some ⟨.changed p .file, some m⟩
    | none, none => none)

def wholeVault : StrataWatch.Batch := ⟨[], [[]]⟩

def emit (N : StrataWatch.Normaliser) (env : Env) (w : Watch) (x : Emission)
    (b : StrataWatch.Batch) : Watch × Option Msg :=
  let out := N w.table (x.fs env w) b
  let reports := out.events.map (report out.shadow)
  (⟨out.shadow, x.unreadable⟩,
    if reports.isEmpty && out.rescanned.isEmpty && x.unreadable = w.unreadable then none
    else some (.batch reports out.rescanned x.unreadable))

def watch (N : StrataWatch.Normaliser) (env : Env) (w : Watch) : Happening → Watch × Option Msg
  | .started x =>
    let out := N [] (x.fs env .empty) wholeVault
    (⟨out.shadow, x.unreadable⟩, some (.startup out.shadow x.unreadable))
  | .settled x => emit N env w x x.batch
  | .resumed x => emit N env w x wholeVault
  | .wrote after written =>
    ({ w with table := after }, some (.own (reportsBetween w.table after) written))
  | .idle => (w, some .tick)
  | .lost => (w, some .rootLost)

def watched (N : StrataWatch.Normaliser) (env : Env) (w : Watch) (hs : List Handled) : Watch :=
  hs.foldl (fun w h => (watch N env w h.what).1) w

def stepsOf (N : StrataWatch.Normaliser) (env : Env) : Watch → List Handled → List Step
  | _, [] => []
  | w, h :: rest =>
    (((watch N env w h.what).2.map (fun m => ⟨m, h.view, h.now⟩)).toList : List Step) ++
      stepsOf N env (watch N env w h.what).1 rest

end StrataIndex
