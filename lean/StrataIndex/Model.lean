import StrataWatch.Spec
import StrataAgenda.Model

namespace StrataIndex

open StrataWatch (Name Path Kind Meta Event Table)

abbrev Content := Nat
abbrev Link := List Nat
abbrev Task := StrataAgenda.Task

structure Parsed where
  links : List Link
  tasks : List Task
  extra : Nat
deriving DecidableEq, Repr

def Parsed.empty : Parsed := ⟨[], [], 0⟩

abbrev IgnoreFiles := List (Path × Content)

structure Env where
  fold : Name → Name
  hidden : Name → Bool
  note : Name → Bool
  ignoreName : Name
  ignored : IgnoreFiles → Path → Bool
  parse : Content → Parsed
  linkKey : Path → Link → Path
  resolve : List Path → Path → Link → Option Path
  pathId : Path → Nat

def Env.foldPath (env : Env) (p : Path) : Path := p.map env.fold

structure Entry where
  stat : Meta
  dataless : Bool
  content : Content
deriving DecidableEq, Repr

abbrev Disk := List (Path × Entry)

def paths (d : Disk) : List Path := d.map (·.1)

def lookup (d : Disk) (p : Path) : Option Entry :=
  (d.find? (fun e => decide (e.1 = p))).map (·.2)

def stats (d : Disk) : Table := d.map (fun e => (e.1, e.2.stat))

def holds (d : Disk) (ino : Nat) : Bool := d.any (fun e => e.2.stat.ino == ino)

def inodeAt (d : Disk) (p : Path) : Option Nat := (lookup d p).map (·.stat.ino)

def ignoreFiles (env : Env) (d : Disk) : IgnoreFiles :=
  d.filterMap (fun e =>
    if e.1.getLast? = some env.ignoreName && e.2.stat.kind = .file && !e.2.dataless then
      some (e.1.dropLast, e.2.content)
    else none)

def visible (env : Env) (p : Path) : Bool :=
  StrataWatch.wanted p && p.all (fun n => !env.hidden n) && p.getLast?.any env.note

structure FileRow where
  path : Path
  read : Option (Meta × Content)
  stale : Bool
  parsed : Parsed
  links : List (Link × Option Path)
deriving DecidableEq, Repr

def FileRow.ino (r : FileRow) : Option Nat := r.read.map (·.1.ino)

def FileRow.content (r : FileRow) : Option Content := r.read.map (·.2)

structure Index where
  files : List FileRow
deriving DecidableEq, Repr

def Index.empty : Index := ⟨[]⟩

def Index.paths (i : Index) : List Path := i.files.map (·.path)

def Index.rowAt (i : Index) (p : Path) : Option FileRow := i.files.find? (fun r => r.path == p)

def Index.contentAt (i : Index) (p : Path) : Option Content := (i.rowAt p).bind (·.content)

inductive Msg where
  | batch (events : List Event) (rescanned : List Path)
  | own (written : List Path)
  | startup
  | rootLost
deriving DecidableEq, Repr

structure Step where
  msg : Msg
  view : Option Disk
deriving DecidableEq, Repr

inductive LinkChoice where
  | resolver
  | firstRow
deriving DecidableEq, Repr

inductive Relink where
  | byKey
  | unresolvedOnly
deriving DecidableEq, Repr

inductive Skip where
  | sameStat
  | sameStamp
  | never
deriving DecidableEq, Repr

inductive Carry where
  | inodeThenPath
  | pathOnly
  | inodeOnly
deriving DecidableEq, Repr

inductive Follow where
  | closure
  | once
  | nothing
deriving DecidableEq, Repr

inductive Feed where
  | changed
  | touched
  | presentOnly
deriving DecidableEq, Repr

structure Config where
  linkChoice : LinkChoice := .resolver
  relink : Relink := .byKey
  skip : Skip := .sameStat
  carry : Carry := .inodeThenPath
  follow : Follow := .closure
  feed : Feed := .changed
  readsDataless : Bool := false
  datalessIsGone : Bool := false
  nameOnlyAsEmpty : Bool := false
  checkKind : Bool := true
  dropIneligible : Bool := true
  ignoreWidens : Bool := true
  exactSpelling : Bool := true
  trustRemoved : Bool := false
  rescanIsPass : Bool := true
  rescanFolds : Bool := true
  rootLostClears : Bool := false
  missingRootIsEmpty : Bool := false
  rewriteTouched : Bool := false
  relinkEverything : Bool := false
deriving DecidableEq, Repr

def correct : Config := {}

def under (env : Env) (root p : Path) : Bool := (env.foldPath root).isPrefixOf (env.foldPath p)

def namesWith (cfg : Config) (env : Env) : Msg → Path → Bool
  | .batch evs rescanned, p =>
    evs.any (fun e => StrataWatch.preSubject e == some p || StrataWatch.postSubject e == some p) ||
      (cfg.rescanIsPass &&
        rescanned.any (fun r => if cfg.rescanFolds then under env r p else r.isPrefixOf p))
  | .own written, p => written.any (fun w => w.isPrefixOf p)
  | .startup, _ => true
  | .rootLost, _ => false

def folders (p : Path) : List Path := (List.range p.length).map p.take

def concernsWith (cfg : Config) (env : Env) (m : Msg) (p : Path) : Bool :=
  namesWith cfg env m p ||
    (cfg.ignoreWidens && (folders p).any (fun d => namesWith cfg env m (d ++ [env.ignoreName])))

def removedBy (m : Msg) (p : Path) : Bool :=
  match m with
  | .batch evs _ => evs.contains (.removed p .file)
  | _ => false

def lookupWith (cfg : Config) (env : Env) (d : Disk) (p : Path) : Option Entry :=
  if cfg.exactSpelling then lookup d p
  else (d.find? (fun e => env.foldPath e.1 == env.foldPath p)).map (·.2)

def eligibleWith (cfg : Config) (env : Env) (d : Disk) (p : Path) : Bool :=
  visible env p && !env.ignored (ignoreFiles env d) p &&
    (lookupWith cfg env d p).any (fun e =>
      decide (e.stat.kind = .file) || (!cfg.checkKind && decide (e.stat.kind = .symlink)))

def least : List FileRow → Option FileRow
  | [] => none
  | r :: rs =>
    match least rs with
    | none => some r
    | some s => if r.path ≤ s.path then some r else some s

def lastKnownWith (cfg : Config) (i : Index) (d : Disk) (q : Path) (ino : Nat) : Option FileRow :=
  let here := i.rowAt q
  let byInode :=
    if here.bind (·.ino) = some ino then here
    else least (i.files.filter (fun r => r.ino == some ino))
  let byPath := here.filter (fun r => r.ino.any (fun n => !holds d n))
  match cfg.carry with
  | .inodeThenPath => byInode.or byPath
  | .pathOnly => here
  | .inodeOnly => byInode

def lastKnown : Index → Disk → Path → Nat → Option FileRow := lastKnownWith correct

def moved (d : Disk) (r : FileRow) : List Path :=
  if r.ino.isNone || r.ino == inodeAt d r.path then []
  else paths (d.filter (fun e => e.2.dataless && some e.2.stat.ino == r.ino))

def follow (i : Index) (d : Disk) (s : List Path) : List Path :=
  StrataWatch.dedup (s ++ (s.filterMap i.rowAt).flatMap (moved d))

def scopeWith (cfg : Config) (env : Env) (i : Index) (d : Disk) (m : Msg) : List Path :=
  let named := StrataWatch.dedup ((paths d ++ i.paths).filter (concernsWith cfg env m))
  match cfg.follow with
  | .closure => StrataWatch.fixpoint (follow i d) (d.length + 1) named
  | .once => follow i d named
  | .nothing => named

def mayKeep (cfg : Config) (stored now : Meta) : Bool :=
  match cfg.skip with
  | .sameStat => stored == now
  | .sameStamp => stored.ino == now.ino && stored.stamp == now.stamp
  | .never => false

structure Settled where
  row : Option FileRow
  opened : Bool

def unlinked (parsed : Parsed) : List (Link × Option Path) := parsed.links.map (fun l => (l, none))

def settleWith (cfg : Config) (env : Env) (i : Index) (d : Disk) (m : Msg) (p : Path) : Settled :=
  if cfg.trustRemoved && removedBy m p then ⟨none, false⟩
  else if !eligibleWith cfg env d p then ⟨if cfg.dropIneligible then none else i.rowAt p, false⟩
  else
    match lookupWith cfg env d p with
    | none => ⟨none, false⟩
    | some e =>
      if e.dataless && cfg.datalessIsGone then ⟨none, false⟩
      else if e.dataless && !cfg.readsDataless then
        match lastKnownWith cfg i d p e.stat.ino with
        | some r => ⟨some ⟨p, r.read, true, r.parsed, unlinked r.parsed⟩, false⟩
        | none =>
          ⟨some ⟨p, if cfg.nameOnlyAsEmpty then some (e.stat, 0) else none, true, .empty, []⟩, false⟩
      else
        let fresh : Settled :=
          let parsed := env.parse e.content
          ⟨some ⟨p, some (e.stat, e.content), false, parsed, unlinked parsed⟩, true⟩
        match i.rowAt p with
        | none => fresh
        | some r =>
          if r.read.any (fun x => mayKeep cfg x.1 e.stat) then ⟨some { r with stale := false }, false⟩
          else fresh

inductive Write where
  | put (row : FileRow)
  | stat (path : Path) (read : Option (Meta × Content)) (stale : Bool)
  | link (path : Path) (nth : Nat) (target : Option Path)
  | drop (path : Path)
deriving DecidableEq, Repr

def Write.path : Write → Path
  | .put r => r.path
  | .stat p _ _ => p
  | .link p _ _ => p
  | .drop p => p

def Index.modify (i : Index) (p : Path) (f : FileRow → FileRow) : Index :=
  ⟨i.files.map (fun r => if r.path = p then f r else r)⟩

def Index.write (i : Index) : Write → Index
  | .put r => if (i.rowAt r.path).isSome then i.modify r.path (fun _ => r) else ⟨i.files ++ [r]⟩
  | .stat p read stale => i.modify p (fun r => { r with read := read, stale := stale })
  | .link p n t => i.modify p (fun r =>
      { r with links := r.links.mapIdx (fun k l => if k = n then (l.1, t) else l) })
  | .drop p => ⟨i.files.filter (fun r => r.path != p)⟩

def chooseWith (cfg : Config) (env : Env) (ps : List Path) (src : Path) (l : Link) : Option Path :=
  match cfg.linkChoice with
  | .resolver => env.resolve ps src l
  | .firstRow => ps.find? (fun p => env.foldPath p == env.linkKey src l)

def linked (cfg : Config) (env : Env) (ps : List Path) (r : FileRow) : FileRow :=
  { r with links := r.parsed.links.map (fun l => (l, chooseWith cfg env ps r.path l)) }

def retarget (cfg : Config) (env : Env) (before after : List Path) (src : Path) (l : Link)
    (t : Option Path) : Option Path :=
  let appeared := after.filter (fun p => !before.contains p)
  let gone := before.filter (fun p => !after.contains p)
  match cfg.relink with
  | .byKey =>
    if (appeared ++ gone).any (fun p => env.foldPath p == env.linkKey src l) then
      chooseWith cfg env after src l
    else t
  | .unresolvedOnly =>
    let kept := t.filter (fun p => !gone.contains p)
    if t.isSome then kept else appeared.find? (fun p => env.foldPath p == env.linkKey src l)

structure Out where
  index : Index
  reads : List Path
  writes : List Write
  agenda : List (Path × List Task)
deriving DecidableEq, Repr

def FileRow.taskRows (env : Env) (r : FileRow) : List Task :=
  r.parsed.tasks.map (fun t => { t with loc := ⟨env.pathId r.path, t.loc.offset⟩ })

def Index.tasksAt (env : Env) (i : Index) (p : Path) : List Task :=
  ((i.rowAt p).map (·.taskRows env)).getD []

def Index.tasks (env : Env) (i : Index) : List Task := i.files.flatMap (·.taskRows env)

def rowWrites (cfg : Config) (env : Env) (after : List Path) (p : Path) :
    Option FileRow → Option FileRow → List Write
  | none, none => []
  | some _, none => [.drop p]
  | none, some n => [.put (linked cfg env after n)]
  | some o, some n =>
    if o.content = n.content && !cfg.rewriteTouched then
      if o.read = n.read && o.stale = n.stale then [] else [.stat p n.read n.stale]
    else [.put (linked cfg env after n)]

def linkWrites (cfg : Config) (env : Env) (before after : List Path) (r : FileRow) : List Write :=
  (r.links.zipIdx.map (fun x =>
    let t := retarget cfg env before after r.path x.1.1 x.1.2
    if t = x.1.2 && !cfg.relinkEverything then [] else [Write.link r.path x.2 t])).flatten

def quiet (i : Index) : Out := ⟨i, [], [], []⟩

def refreshWith (cfg : Config) (env : Env) (i : Index) (m : Msg) (d : Disk) : Out :=
  let scope := scopeWith cfg env i d m
  let settled := scope.map (fun p => (p, settleWith cfg env i d m p))
  let kept := i.paths.filter (fun p =>
    !scope.contains p || settled.any (fun s => s.1 == p && s.2.row.isSome))
  let added := (settled.filter (fun s => s.2.row.isSome && !i.paths.contains s.1)).map (·.1)
  let after := kept ++ added
  let rows := settled.flatMap (fun s => rowWrites cfg env after s.1 (i.rowAt s.1) s.2.row)
  let replaced := rows.filterMap (fun w =>
    match w with
    | .put r => some r.path
    | .drop p => some p
    | _ => none)
  let links := (i.files.filter (fun r => !replaced.contains r.path)).flatMap
    (linkWrites cfg env i.paths after)
  let writes := rows ++ links
  let index := writes.foldl Index.write i
  let changed := match cfg.feed with
    | .changed => scope.filter (fun p => i.contentAt p != index.contentAt p)
    | .touched => scope
    | .presentOnly =>
      scope.filter (fun p => i.contentAt p != index.contentAt p && (index.rowAt p).isSome)
  { index := index
    reads := (settled.filter (·.2.opened)).map (·.1)
    writes := writes
    agenda := changed.map (fun p => (p, index.tasksAt env p)) }

def stepWith (cfg : Config) (env : Env) (i : Index) (s : Step) : Out :=
  match s.msg, s.view with
  | .rootLost, _ => if cfg.rootLostClears then refreshWith cfg env i .startup [] else quiet i
  | m, some d => refreshWith cfg env i m d
  | m, none => if cfg.missingRootIsEmpty then refreshWith cfg env i m [] else quiet i

def runFrom (cfg : Config) (env : Env) (i : Index) (steps : List Step) : Index :=
  steps.foldl (fun i s => (stepWith cfg env i s).index) i

def run (cfg : Config) (env : Env) (steps : List Step) : Index := runFrom cfg env .empty steps

def feedFrom (cfg : Config) (env : Env) : Index → List Step → List StrataAgenda.Op
  | _, [] => []
  | i, s :: rest =>
    let out := stepWith cfg env i s
    out.agenda.map (fun c => .file (env.pathId c.1) c.2) ++ feedFrom cfg env out.index rest

abbrev Memory := List (Path × Meta × Content)

def Index.known (i : Index) : Memory :=
  i.files.filterMap (fun r => r.read.map (fun x => (r.path, x)))

def recalled (i : Index) (d : Disk) : Memory :=
  d.filterMap (fun e => ((lastKnown i d e.1 e.2.stat.ino).bind (·.read)).map (fun x => (e.1, x)))

def rebuildWith (cfg : Config) (env : Env) (mem : Memory) (d : Disk) : Index :=
  let listed := d.filter (fun e => eligibleWith cfg env d e.1)
  ⟨listed.map (fun e =>
    let read := if e.2.dataless then (mem.find? (fun x => decide (x.1 = e.1))).map (·.2)
      else some (e.2.stat, e.2.content)
    let parsed := match read with
      | some x => env.parse x.2
      | none => .empty
    linked cfg env (paths listed) ⟨e.1, read, e.2.dataless, parsed, []⟩)⟩

def rebuild : Env → Memory → Disk → Index := rebuildWith correct

end StrataIndex
