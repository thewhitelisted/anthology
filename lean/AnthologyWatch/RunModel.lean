import AnthologyWatch.Model

namespace AnthologyWatch

structure World where
  fs : Fs
  outside : Nat → Nat

def holders (t : Table) (i : Nat) : List Path := keys (t.filter (fun e => e.2.ino == i))

def nlink (w : World) (i : Nat) : Nat := (holders w.fs.entries i).length + w.outside i

def comparable (m : Meta) : Meta := if m.kind = .dir then { m with stamp := 0, cstamp := 0 } else m

def comparableTable (t : Table) : Table := t.map (fun e => (e.1, comparable e.2))

structure WatchState where
  table : Table
  doubted : List Nat

def wholeVault : Batch := ⟨[], [[]]⟩

structure Settings where
  rootRescans : Bool := true
  doubtsLinks : Bool := true
  rescansEveryBatch : Bool := false
  doubtsEveryLink : Bool := false
  readsEveryDoubtedLink : Bool := false

def fixed : Settings := {}

def watchedLinks (w : WatchState) : List Path := w.doubted.flatMap (holders w.table)

def stale (w : WatchState) (d : World) (p : Path) : Bool := find w.table p != find d.fs.entries p

def widen (st : Settings) (w : WatchState) (d : World) (b : Batch) : Batch :=
  ⟨b.touched ++ (if st.doubtsLinks then
      (watchedLinks w).filter (fun p => st.readsEveryDoubtedLink || stale w d p) else []),
    b.rescan ++ (if st.rescansEveryBatch || (st.rootRescans && b.touched.contains []) then [[]] else [])⟩

def linkedFiles (d : Table) (s : List Path) : List Nat :=
  s.filterMap (fun p => (find d p).bind (fun m => if m.kind = .dir then none else some m.ino))

def doubtWith (st : Settings) (w : World) (after : Table) (inos : List Nat) : List Nat :=
  (dedupNat inos).filter (fun i =>
    !(holders after i).isEmpty && (st.doubtsEveryLink || decide ((holders after i).length < nlink w i)))

def settleWith (st : Settings) (w : WatchState) (d : World) (b : Batch) : WatchState :=
  let b' := widen st w d b
  let out := normalise w.table d.fs b'
  let seen := linkedFiles d.fs.entries (scope correct w.table d.fs b')
  ⟨out.shadow, if st.doubtsLinks then doubtWith st d out.shadow (w.doubted ++ seen) else []⟩

def settle : WatchState → World → Batch → WatchState := settleWith fixed

def start (st : Settings) (d : World) : WatchState := settleWith st ⟨[], []⟩ d wholeVault

inductive Own where
  | wrote (p : Path) (m : Meta)
  | renamed (src dst : Path)
  | removed (p : Path)
  | wroteAll (ws : List (Path × Meta))

def below (p x : Path) : Bool := p.isPrefixOf x

def moveUnder (src dst x : Path) : Path := dst ++ x.drop src.length

def stampAll (t : Table) (inos : List Nat) (c : Nat → Nat) : Table :=
  t.map (fun e => if inos.contains e.2.ino then (e.1, { e.2 with cstamp := c e.2.ino }) else e)

def parentIsFolder (d : Table) (p : Path) : Bool := p.length == 1 || isKind .dir (find d p.dropLast)

def emptyFolder (d : Table) (p : Path) : Bool := isKind .dir (find d p) && !(keys d).any (strictUnder p)

def newInode (d : Table) (p : Path) (m : Meta) : Bool :=
  inoAt d p == some m.ino || !(d.map (·.2.ino)).contains m.ino

def writeWorks (d : Table) (p : Path) (m : Meta) : Bool :=
  !p.isEmpty && parentIsFolder d p && !isKind .dir (find d p) && decide (m.kind ≠ .dir) && newInode d p m

def renameWorks (d : Table) (src dst : Path) : Bool :=
  !strictUnder src dst &&
    match find d src, find d dst with
    | some _, none => !dst.isEmpty && parentIsFolder d dst
    | some m, some n =>
      m.ino == n.ino || if m.kind = .dir then isKind .dir (some n) && emptyFolder d dst else n.kind != .dir
    | none, _ => false

def writeOn (t : Table) (p : Path) (m : Meta) (c : Nat → Nat) : Table :=
  let old := ((find t p).map (·.ino)).toList.filter (· != m.ino)
  let m' := { m with cstamp := c m.ino }
  stampAll ((t.filter (fun e => e.1 != p)).map (fun e => if e.2.ino == m.ino then (e.1, m') else e)) old c
    ++ [(p, m')]

def renameOn (d : Table) (src dst : Path) (m : Meta) (c : Nat → Nat) : Table :=
  let displaced := d.filter (fun e => below dst e.1 && !below src e.1)
  let rest := d.filter (fun e => !below src e.1 && !below dst e.1)
  let moved := (d.filter (fun e => below src e.1)).map (fun e =>
    if e.1 = src then (dst, { m with cstamp := c m.ino }) else (moveUnder src dst e.1, e.2))
  stampAll rest (m.ino :: displaced.map (·.2.ino)) c ++ moved

def removeOn (d : Table) (p : Path) (c : Nat → Nat) : Table :=
  stampAll (d.filter (fun e => !below p e.1)) ((d.filter (fun e => below p e.1)).map (·.2.ino)) c

def applyWrite (c : Nat → Nat) (d : Table) (w : Path × Meta) : Option Table :=
  if writeWorks d w.1 w.2 then some (writeOn d w.1 w.2 c) else none

def applyOwn (op : Own) (d : Table) (c : Nat → Nat) : Option Table :=
  match op with
  | .wrote p m => applyWrite c d (p, m)
  | .renamed src dst =>
    if !renameWorks d src dst then none
    else match find d src with
      | none => none
      | some m => if inoAt d dst == some m.ino then some d else some (renameOn d src dst m c)
  | .removed p => if (find d p).isSome then some (removeOn d p c) else none
  | .wroteAll ws => ws.foldlM (applyWrite c) d

structure Recording where
  knownContent : Bool := true
  diskStatus : Bool := true
  otherLinks : Bool := true
  everyWrite : Bool := true
  linkFolders : Bool := true
  listsOnce : Bool := true
  checksDisk : Bool := true
  restampsAll : Bool := false

def recording : Recording := {}

def inosOf (t : Table) : List Nat := t.map (·.2.ino)

def recordable (d : Table) : Own → Bool
  | .wrote p _ => (find d p).isSome
  | .renamed src dst => (find d dst).isSome && (find d src).isNone
  | .removed _ => true
  | .wroteAll ws => ws.all (fun w => (find d w.1).isSome)

def restampWith (r : Recording) (d : Table) (p : Path) (m : Meta) : Meta :=
  match find d p with
  | some n =>
    if !r.knownContent then n
    else if r.diskStatus && n.ino == m.ino && decide (n.kind = m.kind) then { m with cstamp := n.cstamp }
    else m
  | none => m

def relink (r : Recording) (d t : Table) (inos : List Nat) : Table :=
  t.map (fun e => if inos.contains e.2.ino then (e.1, restampWith r d e.1 e.2) else e)

def recordWrite (r : Recording) (d sh : Table) (p : Path) (m : Meta) : Table :=
  let old := ((find sh p).map (·.ino)).toList.filter (· != m.ino)
  let m' := restampWith r d p m
  let kept := sh.filter (fun e => e.1 != p)
  let same := if r.otherLinks then kept.map (fun e => if e.2.ino == m.ino then (e.1, m') else e) else kept
  relink r d same old ++ [(p, m')]

def folderOf (p : Path) : Path := p.dropLast

def linkedTo (sh : Table) (ws : List (Path × Meta)) : List Path :=
  let inos := ws.filterMap (fun w => inoAt sh w.1) ++ ws.map (·.2.ino)
  keys (sh.filter (fun e => inos.contains e.2.ino))

def batchFoldersWith (r : Recording) (sh : Table) (ws : List (Path × Meta)) : List Path :=
  let read := (ws.map (·.1) ++ if r.linkFolders then linkedTo sh ws else []).map folderOf
  if r.listsOnce then dedup read else read

def batchFolders : Table → List (Path × Meta) → List Path := batchFoldersWith recording

def snapshot (d : Table) (folders : List Path) : Table := d.filter (fun e => folders.contains (folderOf e.1))

def lastPerPath (ws : List (Path × Meta)) : List (Path × Meta) :=
  ws.filter (fun w => (ws.reverse.find? (fun v => v.1 == w.1)) == some w)

def recordAllWith (r : Recording) (d sh : Table) (ws : List (Path × Meta)) : Table :=
  let listed := snapshot d (batchFoldersWith r sh ws)
  (if r.everyWrite then ws else lastPerPath ws).foldl (fun t w => recordWrite r listed t w.1 w.2) sh

def recordOnce (r : Recording) (sh d : Table) : Own → Table
  | .wrote p m => recordWrite r d sh p m
  | .renamed src dst =>
    match find sh src with
    | none => sh.filter (fun e => !below src e.1 && !below dst e.1)
    | some m =>
      let displaced := sh.filter (fun e => below dst e.1 && !below src e.1)
      let rest := sh.filter (fun e => !below src e.1 && !below dst e.1)
      let moved := (sh.filter (fun e => below src e.1)).map (fun e =>
        if e.1 = src then (dst, restampWith r d dst m) else (moveUnder src dst e.1, e.2))
      relink r d rest (m.ino :: displaced.map (·.2.ino)) ++ moved
  | .removed p =>
    relink r d (sh.filter (fun e => !below p e.1)) ((sh.filter (fun e => below p e.1)).map (·.2.ino))
  | .wroteAll ws => recordAllWith r d sh ws

def recordWith (r : Recording) (sh d : Table) (op : Own) : Table :=
  if r.checksDisk && !recordable d op then sh
  else
    let t := recordOnce r sh d op
    if r.restampsAll then relink r d t (inosOf t) else t

def record : Table → Table → Own → Table := recordWith recording

inductive Moment where
  | change (after : World) (sent : Batch)
  | own (op : Own) (stamps : Nat → Nat) (sent : Batch)
  | handle (b : Batch)

def Moment.sent : Moment → Batch
  | .change _ r => r
  | .own _ _ r => r
  | .handle _ => ⟨[], []⟩

def Moment.world (d : World) : Moment → World
  | .change after _ => after
  | .own op c _ =>
    match applyOwn op d.fs.entries c with
    | some t => { d with fs := { d.fs with entries := t } }
    | none => d
  | .handle _ => d

abbrev Settler := WatchState → World → Batch → WatchState
abbrev Recorder := Table → Table → Own → Table

def ownInos (sh : Table) : Own → List Nat
  | .wrote p m => m.ino :: (inoAt sh p).toList
  | .renamed src dst => (sh.filter (fun e => below src e.1 || below dst e.1)).map (·.2.ino)
  | .removed p => (sh.filter (fun e => below p e.1)).map (·.2.ino)
  | .wroteAll ws => ws.flatMap (fun w => w.2.ino :: (inoAt sh w.1).toList)

def stepWith (S : Settler) (R : Recorder) (s : WatchState × World) (m : Moment) : WatchState × World :=
  match m with
  | .handle b => (S s.1 s.2 b, s.2)
  | .own op c _ =>
    match applyOwn op s.2.fs.entries c with
    | some t => (⟨R s.1.table t op, s.1.doubted ++ ownInos s.1.table op⟩, m.world s.2)
    | none => s
  | .change after _ => (s.1, after)

def runWith (S : Settler) (R : Recorder) (s : WatchState × World) (ms : List Moment) :
    WatchState × World :=
  ms.foldl (stepWith S R) s

end AnthologyWatch
