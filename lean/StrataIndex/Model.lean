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
  ignoredFolder : Rules → Path → Bool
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
  borrowed : Bool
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
  folders : List (Path × Nat)
  unreadable : List Path
  memory : Memory
  rows : List FileRow
deriving DecidableEq, Repr

def Index.empty : Index := ⟨[], [], [], [], []⟩

def folderStat (ino : Nat) : Meta := ⟨ino, .dir, 0, 0⟩

def Index.saved (i : Index) : Table := i.table ++ i.folders.map (fun f => (f.1, folderStat f.2))

def Index.paths (i : Index) : List Path := i.rows.map (·.path)

def rowIn (rows : List FileRow) (p : Path) : Option FileRow := rows.find? (fun r => r.path == p)

def Index.rowAt (i : Index) (p : Path) : Option FileRow := rowIn i.rows p

def Index.contentAt (i : Index) (p : Path) : Option Content := (i.rowAt p).bind (·.content)

structure Report where
  event : Event
  stat : Option Meta
deriving DecidableEq, Repr

inductive Wrote where
  | saved (content : Content)
  | edited (id : Nat) (base content : Content) (edit : StrataAgenda.Edit)
  | stopped (id : Nat) (base : Content)
deriving DecidableEq, Repr

structure Written where
  path : Path
  what : Wrote
  since : Nat
deriving DecidableEq, Repr

def Written.content (w : Written) : Content :=
  match w.what with
  | .saved c => c
  | .edited _ _ c _ => c
  | .stopped _ base => base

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
  | whileInPlace
deriving DecidableEq, Repr

inductive TakeOver where
  | careful
  | evenIfOldRemains
  | evenIfNewWasHere
  | alwaysCareful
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

inductive RuleSkip where
  | ignoredFolder
  | ignoredFile
  | nothing
deriving DecidableEq, Repr

inductive Feed where
  | changed
  | touched
  | presentOnly
deriving DecidableEq, Repr

structure Config where
  followsDisk : Bool := false
  ignoresCtime : Bool := false
  ownLinks : Bool := true
  indexesSymlinks : Bool := false
  onlineOnlyIsGone : Bool := false
  unreadableIsGone : Bool := false
  missingIsGone : Bool := false
  dropsFolders : Bool := false
  unreadableSticks : Bool := false
  unreadableIsFresh : Bool := false
  carry : Carry := .inodeThenPath
  newestWins : Bool := true
  takeOver : TakeOver := .careful
  evictedKeepsBorrowed : Bool := false
  forgetsUnindexed : Bool := false
  racyClean : Bool := true
  doubtSticks : Bool := true
  rescanFolds : Bool := true
  retries : Bool := true
  skip : Skip := .sameStat
  trustsView : Bool := false
  readsOnlineOnly : Bool := false
  rulesLastKnown : Bool := true
  ruleSkip : RuleSkip := .ignoredFolder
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
  baseIsHeld : Bool := false
  stoppedIsSilent : Bool := false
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

def foldersIn (t : Table) : List (Path × Nat) :=
  (StrataWatch.dedup (keys t)).filterMap (fun p =>
    (find t p).bind (fun m => if wanted p && decide (m.kind = .dir) then some (p, m.ino) else none))

def follow (cfg : Config) (t : Table) (rs : List Report) (view : Disk) : Table :=
  if cfg.followsDisk then
    (subjects rs).filterMap (fun p => (lookup view p).map (fun e => (p, e.stat))) ++
      t.filter (fun e => !(subjects rs).contains e.1)
  else
    (arrivals rs).filter (fun e => !(cfg.ignoresCtime &&
      (find t e.1).any (fun o => o == { e.2 with cstamp := o.cstamp }))) ++
      t.filter (fun e => !leaves rs e.1)

def ownReports (cfg : Config) (rs : List Report) : Option Written → List Report
  | some w => if cfg.ownLinks then rs else rs.filter (fun r => about r w.path)
  | none => rs

def nextEntries (cfg : Config) (i : Index) (s : Step) : Table :=
  match s.msg with
  | .startup t _ => if cfg.followsDisk then stats s.view else t
  | .batch rs _ _ => follow cfg i.saved rs s.view
  | .own rs w => follow cfg i.saved (ownReports cfg rs w) s.view
  | _ => i.saved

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

def onlineOnlyIn (env : Env) (t : Table) (ino : Nat) : Bool :=
  t.any (fun e => e.2.ino == ino && env.onlineOnly e.2)

def ownKnown (cfg : Config) (env : Env) (new : Table) (mem : Memory) (ino : Nat) : Option Known :=
  (knownOf mem ino).filter (fun k =>
    !(k.borrowed && onlineOnlyIn env new ino && !cfg.evictedKeepsBorrowed))

def handedOver (cfg : Config) (env : Env) (old new : Table) (mem : Memory) (o ino : Nat) :
    Option Known :=
  if o = ino then ownKnown cfg env new mem ino
  else (knownOf mem o).bind (fun k =>
    let online := onlineOnlyIn env new ino
    let refused := match cfg.takeOver with
      | .careful => online && (k.borrowed || holds new o || holds old ino)
      | .evenIfOldRemains => online && (k.borrowed || holds old ino)
      | .evenIfNewWasHere => online && (k.borrowed || holds new o)
      | .alwaysCareful => k.borrowed || holds new o || holds old ino
    if refused then none
    else some { k with stat := none, borrowed := k.borrowed || holds new o || holds old ino })

def inheritedWith (cfg : Config) (env : Env) (old new : Table) (mem : Memory) (ino : Nat) :
    Option Known :=
  (newest cfg (new.filterMap (fun e =>
    if e.2.ino != ino then none
    else (inoAt old e.1).bind (fun o =>
      (handedOver cfg env old new mem o ino).map (fun k => (e.1, k)))))).map (·.2)

def movedAway (old new : Table) (ino : Nat) : Bool :=
  new.any (fun e => e.2.ino == ino && inoAt old e.1 != some ino)

def carriedWith (cfg : Config) (env : Env) (old new : Table) (mem : Memory) (ino : Nat) :
    Option Known :=
  match cfg.carry with
  | .inodeThenPath => (ownKnown cfg env new mem ino).or (inheritedWith cfg env old new mem ino)
  | .inodeOnly => ownKnown cfg env new mem ino
  | .pathOnly => inheritedWith cfg env old new mem ino
  | .whileInPlace =>
    ((ownKnown cfg env new mem ino).filter (fun k => k.stat.isSome || !movedAway old new ino)).or
      (inheritedWith correct env old new mem ino)

def carryAll (cfg : Config) (env : Env) (old new : Table) (mem : Memory) : Memory :=
  (StrataWatch.dedupNat (new.map (·.2.ino))).filterMap (fun n =>
    (carriedWith cfg env old new mem n).map (fun k => (n, k)))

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
    match find new w.path, w.what, cfg.stoppedIsSilent with
    | none, _, _ => mem
    | some _, .stopped _ _, true => mem
    | some m, _, _ => learn mem m.ino (unlessRacy cfg env ⟨some m, w.content, w.since, false⟩)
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
        ⟨learn acc.memory e.2.ino ⟨some e.2, f.content, s.now, false⟩, acc.reads ++ [e.1]⟩
      else acc

def inTheOpen (env : Env) (p : Path) : Bool := p.all (fun n => !env.hidden n)

def visible (env : Env) (p : Path) : Bool := wanted p && inTheOpen env p

def ignoreFile (env : Env) (p : Path) : Bool :=
  p.getLast? == some env.ignoreName && inTheOpen env p.dropLast

def deepest (t : Table) : Nat := t.foldl (fun n e => max n e.1.length) 0

def ruleFiles (env : Env) (t : Table) : Table :=
  (List.range (deepest t + 1)).flatMap (fun n =>
    t.filter (fun e => ignoreFile env e.1 && e.1.length == n))

def counts (cfg : Config) (env : Env) (rs : Rules) (p : Path) : Bool :=
  match cfg.ruleSkip with
  | .ignoredFolder => !env.ignoredFolder rs p.dropLast
  | .ignoredFile => !env.ignored rs p
  | .nothing => true

def addRule (rs : Rules) (p : Path) (c : Option Content) : Rules :=
  rs ++ (c.map (fun x => (p.dropLast, x))).toList

def rulesFrom (cfg : Config) (env : Env) (contentOf : Path × Meta → Option Content) (t : Table) :
    Rules :=
  (ruleFiles env t).foldl (fun rs e =>
    if counts cfg env rs e.1 then addRule rs e.1 (contentOf e) else rs) []

def ruleContent (cfg : Config) (env : Env) (mem : Memory) (unreadable : List Path)
    (e : Path × Meta) : Option Content :=
  if cfg.rulesLastKnown || (fits cfg mem e.2 && !env.onlineOnly e.2 && !blocked unreadable e.1) then
    (knownOf mem e.2.ino).map (·.content)
  else none

def rulesWith (cfg : Config) (env : Env) (t : Table) (mem : Memory) (unreadable : List Path) :
    Rules :=
  rulesFrom cfg env (ruleContent cfg env mem unreadable) t

def eligible (env : Env) (rs : Rules) (p : Path) : Bool :=
  visible env p && p.getLast?.any env.note && !env.ignored rs p

def forRules (cfg : Config) (env : Env) (t : Table) (rs : Rules) (m : Meta) : Bool :=
  t.any (fun f => ignoreFile env f.1 && counts cfg env rs f.1 && f.2.ino == m.ino)

def visibleFiles (env : Env) (t : Table) : List Path := (keys t).filter (visible env)

def restoreDoubted (cfg : Config) (before after : Memory) : Memory :=
  if cfg.doubtSticks then after
  else after.map (fun e =>
    match knownOf before e.1 with
    | some k =>
      if e.2.stat.isNone && k.content = e.2.content then (e.1, { e.2 with stat := k.stat }) else e
    | none => e)

structure Descent where
  looked : Looked
  rules : Rules
  tried : List Nat

def descend (cfg : Config) (env : Env) (table : Table) (unreadable : List Path) (s : Step)
    (acc : Descent) (e : Path × Meta) : Descent :=
  if !counts cfg env acc.rules e.1 then acc
  else
    let looked := if acc.tried.contains e.2.ino then acc.looked
      else (table.filter (fun f => f.2.ino == e.2.ino)).foldl (look cfg env unreadable s) acc.looked
    ⟨looked, addRule acc.rules e.1 (ruleContent cfg env looked.memory unreadable e),
      e.2.ino :: acc.tried⟩

structure Gathered where
  memory : Memory
  rules : Rules
  reads : List Path

def gather (cfg : Config) (env : Env) (i : Index) (table : Table) (unreadable : List Path)
    (s : Step) : Gathered :=
  let carried := carryAll cfg env i.table table i.memory
  let start := recordWritten cfg env table (doubtNamed cfg env s.msg table carried) s.msg
  let first := (ruleFiles env table).foldl (descend cfg env table unreadable s) ⟨⟨start, []⟩, [], []⟩
  let last := (table.filter (fun e =>
      !forRules cfg env table first.rules e.2 && eligible env first.rules e.1)).foldl
    (look cfg env unreadable s) first.looked
  let memory := restoreDoubted cfg carried last.memory
  { memory := if cfg.forgetsUnindexed then memory.filter (fun k => table.any (fun e =>
        e.2.ino == k.1 && (forRules cfg env table first.rules e.2 || eligible env first.rules e.1)))
      else memory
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
      stale := env.onlineOnly m || (blocked st.unreadable p && !cfg.unreadableIsFresh) ||
        !fits cfg st.memory m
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
  | failed (path : Path) (id : Nat)
deriving DecidableEq, Repr

def Change.path : Change → Path
  | .external p _ => p
  | .ours p _ _ _ => p
  | .failed p _ => p

def Change.op (env : Env) : Change → StrataAgenda.Op
  | .external p ts => .file (env.pathId p) ts
  | .ours p ts k e => .resolve k (.ok (env.pathId p) ts e)
  | .failed _ k => .resolve k .fail

def tasksOf (env : Env) (p : Path) (c : Option Content) : List Task :=
  ((c.map (fun x => (env.parse x).tasks)).getD []).map
    (fun t => { t with loc := ⟨env.pathId p, t.loc.offset⟩ })

def Index.tasksAt (env : Env) (i : Index) (p : Path) : List Task :=
  tasksOf env p (i.contentAt p)

def Index.tasks (env : Env) (i : Index) : List Task :=
  i.rows.flatMap (fun r => tasksOf env r.path r.content)

structure WriteBack where
  path : Path
  id : Nat
  base : Content
  content : Content
  edit : Option StrataAgenda.Edit
deriving DecidableEq, Repr

def writeBackWith (cfg : Config) : Msg → Option WriteBack
  | .own _ (some w) =>
    match w.what with
    | .saved _ => none
    | .edited k b c e => if cfg.ownIsExternal then none else some ⟨w.path, k, b, c, some e⟩
    | .stopped k b => some ⟨w.path, k, b, b, none⟩
  | _ => none

def shownAs (i : Index) (p : Path) (c : Content) : Option Content := (i.rowAt p).map (fun _ => c)

structure Out where
  index : Index
  reads : List Path
  writes : List Write
  agenda : List Change
deriving DecidableEq, Repr

def quiet (i : Index) : Out := ⟨i, [], [], []⟩

def outside (env : Env) (p : Path) (old new : Option Content) : List Change :=
  if old = new then [] else [.external p (tasksOf env p new)]

def resultOf (env : Env) (j : Index) (b : WriteBack) : Change :=
  match b.edit with
  | some e => .ours b.path (tasksOf env b.path (shownAs j b.path b.content)) b.id e
  | none => .failed b.path b.id

def feedBack (cfg : Config) (env : Env) (i j : Index) (b : WriteBack) : List Change :=
  let base := if cfg.baseIsHeld || (cfg.stoppedIsSilent && b.edit.isNone) then i.contentAt b.path
    else shownAs j b.path b.base
  let after := if b.edit.isNone then base else shownAs j b.path b.content
  outside env b.path (i.contentAt b.path) base ++ [resultOf env j b] ++
    outside env b.path after (j.contentAt b.path)

def feedWith (cfg : Config) (env : Env) (msg : Msg) (scope : List Path) (i j : Index) :
    List Change :=
  let back := writeBackWith cfg msg
  back.toList.flatMap (feedBack cfg env i j) ++
    (scope.filter (fun p => !back.any (fun b => b.path == p))).flatMap (fun p =>
      match cfg.feed with
      | .changed => outside env p (i.contentAt p) (j.contentAt p)
      | .touched => [.external p (j.tasksAt env p)]
      | .presentOnly => if (j.rowAt p).isSome then outside env p (i.contentAt p) (j.contentAt p)
        else [])

def refresh (cfg : Config) (env : Env) (i : Index) (s : Step) : Out :=
  let unreadable := nextUnreadable cfg i s.msg
  let entries := nextEntries cfg i s
  let table := prune cfg env unreadable s.view (filesWith cfg entries)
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
    ⟨table, if cfg.dropsFolders then [] else foldersIn entries, unreadable, got.memory,
      writes.foldl applyWrite i.rows⟩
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
  let rs := rulesFrom cfg env contentOf t
  let listed := t.filter (fun e => eligible env rs e.1)
  let ts : Targets := ⟨visibleFiles env t, keys listed⟩
  listed.map (fun e => linked cfg env ts ⟨e.1, contentOf e, env.onlineOnly e.2, []⟩)

def rebuild : Env → (Nat → Option Content) → Disk → List FileRow := rebuildWith correct

structure Emission where
  disk : Table
  locate : Option (Nat → Option Path)
  batch : StrataWatch.Batch
  unreadable : List Path

def concealed (x : Emission) (p : Path) : Bool :=
  x.unreadable.any (fun r => StrataWatch.strictUnder r p || (r == p && (find x.disk p).isNone))

def Emission.seen (x : Emission) : Table := x.disk.filter (fun e => !concealed x e.1)

def Emission.barriers (x : Emission) : List Path :=
  (StrataWatch.dedup x.unreadable).filter (fun r =>
    !x.unreadable.any (fun q => StrataWatch.strictUnder q r))

def folderAt (t : Table) (ino : Nat) : Option Path :=
  (t.find? (fun e => decide (e.2.kind = .dir) && e.2.ino == ino)).map (·.1)

def trackedFrom (known : Table) (x : Emission) (b : Path) : Option Path :=
  if b.isEmpty then some []
  else (find x.disk b).bind (fun m => if m.kind = .dir then folderAt known m.ino else none)

def cameFrom (known : Table) (x : Emission) (r : Path) : Option Path :=
  if (folders r ++ [r]).any (fun b => (find x.disk b).any (fun m => decide (m.kind ≠ .dir))) then none
  else
    ((folders r ++ [r]).reverse.findSome? (fun b =>
      (trackedFrom known x b).map (fun o => (o, r.drop b.length)))).bind (fun (o, new) =>
        if (folders new ++ [new]).any (fun u => !u.isEmpty && (find known (o ++ u)).any (fun m =>
            decide (m.kind = .dir) && holds x.seen m.ino)) then none
        else some (o ++ new))

def behindFrom (known : Table) (x : Emission) (r : Path) : Option Path → Table
  | none => []
  | some o =>
    let within := known.filter (fun e =>
      StrataWatch.strictUnder o e.1 || (o == e.1 && (find x.disk r).isNone))
    let left := within.filter (fun g => decide (g.2.kind = .dir) && holds x.seen g.2.ino)
    (within.filter (fun e => !left.any (fun g => g.1.isPrefixOf e.1))).map (fun e =>
      (r ++ e.1.drop o.length, e.2))

def behind (known : Table) (x : Emission) (r : Path) : Table :=
  behindFrom known x r (cameFrom known x r)

def asKnown (known : Table) (x : Emission) : Table :=
  x.seen ++ x.barriers.flatMap (behind known x)

def asKnownInPlace (known : Table) (x : Emission) : Table :=
  x.seen ++ known.filter (fun e => concealed x e.1)

def stillUnreadable (unreadable : List Path) (x : Emission) : List Path :=
  unreadable.filter (blocked x.unreadable)

def opened (unreadable : List Path) (x : Emission) : List Path :=
  unreadable.filter (fun p => !blocked x.unreadable p)

def failedIn (x : Emission) (b : StrataWatch.Batch) (scope : List Path) : List Path :=
  x.unreadable.filter (fun r => r.isEmpty || scope.any (fun p => r.isPrefixOf p) ||
    b.rescan.any (fun t => t.isPrefixOf r) || b.touched.any (fun t => wanted t && t.isPrefixOf r))

structure Watcher where
  normalise : StrataWatch.Normaliser := StrataWatch.normalise
  asKnown : Table → Emission → Table := StrataIndex.asKnown
  startsFromSaved : Bool := true
  stillUnreadable : List Path → Emission → List Path := StrataIndex.stillUnreadable
  failedIn : Emission → StrataWatch.Batch → List Path → List Path := StrataIndex.failedIn
  rescansOpened : Bool := true
  tellsOpened : Bool := true

def Emission.fs (W : Watcher) (env : Env) (known : Table) (x : Emission) : StrataWatch.Fs :=
  ⟨W.asKnown known x, x.locate, env.fold⟩

structure Watch where
  table : Table
  unreadable : List Path
deriving DecidableEq, Repr

def Index.watch (i : Index) : Watch := ⟨i.saved, i.unreadable⟩

inductive Happening where
  | started (x : Emission)
  | settled (x : Emission)
  | resumed (x : Emission)
  | wrote (after : Table) (written : Option Written)
  | lost

def report (t : Table) (e : Event) : Report :=
  ⟨e, (StrataWatch.postSubject e).bind (find t)⟩

def reportsBetween (before after : Table) : List Report :=
  ((StrataWatch.dedup (keys before ++ keys after)).filter wanted).filterMap (fun p =>
    match find before p, find after p with
    | some o, none => some ⟨.removed p o.kind, none⟩
    | none, some m => some ⟨.created p m.kind, some m⟩
    | some o, some m => if o = m then none else some ⟨.changed p m.kind, some m⟩
    | none, none => none)

def wholeVault : StrataWatch.Batch := ⟨[], [[]]⟩

def Emission.pass (x : Emission) (w : Watch) : StrataWatch.Batch :=
  { x.batch with rescan := x.batch.rescan ++ opened w.unreadable x }

def nextSet (W : Watcher) (env : Env) (w : Watch) (x : Emission) (b : StrataWatch.Batch) : List Path :=
  let still := W.stillUnreadable w.unreadable x
  let scope := StrataWatch.scope StrataWatch.correct w.table (x.fs W env w.table) b
  still ++ (W.failedIn x b scope).filter (fun r => !still.contains r)

def emit (W : Watcher) (env : Env) (w : Watch) (x : Emission) (b : StrataWatch.Batch) :
    Watch × Option Msg :=
  let out := W.normalise w.table (x.fs W env w.table) b
  let reports := out.events.map (report out.shadow)
  let unreadable := nextSet W env w x b
  let nothingNew := if W.tellsOpened then out.rescanned.isEmpty && unreadable = w.unreadable
    else x.batch.rescan.isEmpty && unreadable.isEmpty
  (⟨out.shadow, unreadable⟩,
    if reports.isEmpty && nothingNew then none
    else some (.batch reports out.rescanned unreadable))

def watch (W : Watcher) (env : Env) (w : Watch) : Happening → Watch × Option Msg
  | .started x =>
    let out := W.normalise [] (x.fs W env (if W.startsFromSaved then w.table else [])) wholeVault
    (⟨out.shadow, x.unreadable⟩, some (.startup out.shadow x.unreadable))
  | .settled x => emit W env w x (if W.rescansOpened then x.pass w else x.batch)
  | .resumed x => emit W env w x wholeVault
  | .wrote after written =>
    ({ w with table := after }, some (.own (reportsBetween w.table after) written))
  | .lost => (w, some .rootLost)

def watched (W : Watcher) (env : Env) (w : Watch) (hs : List Happening) : Watch :=
  hs.foldl (fun w h => (watch W env w h).1) w

def messages (W : Watcher) (env : Env) : Watch → List Happening → List Msg
  | _, [] => []
  | w, h :: rest => (watch W env w h).2.toList ++ messages W env (watch W env w h).1 rest

end StrataIndex
