import AnthologyWatch.Spec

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

def flagOf (m : Meta) : Nat := m.cstamp % 2

def restamp (m : Meta) (k : Nat) : Meta := { m with cstamp := 2 * k + flagOf m }

def flipped (m : Meta) (k : Nat) : Meta := { m with cstamp := 2 * k + (1 - flagOf m) }

def stampAll (t : Table) (inos : List Nat) (c : Nat → Nat) : Table :=
  t.map (fun e => if inos.contains e.2.ino then (e.1, restamp e.2 (c e.2.ino)) else e)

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
  let m' := restamp m (c m.ino)
  stampAll ((t.filter (fun e => e.1 != p)).map (fun e => if e.2.ino == m.ino then (e.1, m') else e)) old c
    ++ [(p, m')]

def renameOn (d : Table) (src dst : Path) (m : Meta) (c : Nat → Nat) : Table :=
  let displaced := d.filter (fun e => below dst e.1 && !below src e.1)
  stampAll ((d.filter (fun e => !below dst e.1 || below src e.1)).map (fun e =>
    (if below src e.1 then moveUnder src dst e.1 else e.1, e.2))) (m.ino :: displaced.map (·.2.ino)) c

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
  diskFlag : Bool := false
  otherLinks : Bool := true
  everyWrite : Bool := true
  linkFolders : Bool := true
  listsOnce : Bool := true
  checksDisk : Bool := true
  restampsAll : Bool := false

def recording : Recording := {}

def inosOf (t : Table) : List Nat := t.map (·.2.ino)

def recordable (d : Table) : Own → Bool
  | .wrote p _ => wanted p && (find d p).isSome
  | .renamed src dst => wanted src && wanted dst && (find d dst).isSome && (find d src).isNone
  | .removed p => wanted p
  | .wroteAll ws => ws.all (fun w => wanted w.1 && (find d w.1).isSome)

def restampWith (r : Recording) (d : Table) (p : Path) (m : Meta) : Meta :=
  match find d p with
  | some n =>
    if !r.knownContent then n
    else if r.diskStatus && n.ino == m.ino && decide (n.kind = m.kind) then
      if r.diskFlag then { m with cstamp := n.cstamp } else restamp m (n.cstamp / 2)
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

inductive DiskOp where
  | create (p : Path) (m : Meta)
  | write (i : Nat) (content : Bool) (k : Nat)
  | chmod (p : Path) (k : Nat)
  | flip (p : Path) (k : Nat)
  | remove (p : Path) (k : Nat)
  | link (src dst : Path) (k : Nat)
  | linkOut (src : Path) (k : Nat)
  | linkIn (dst : Path) (m : Meta) (k : Nat)
  | move (src dst : Path) (k : Nat)
  | moveOut (p : Path) (k : Nat)
  | moveIn (dst : Path) (t : Table) (k : Nat)
  | swap (a b : Path) (k : Nat)
  | touchRoot
  | unseen (i n k : Nat)

def freeAt (d : Table) (p : Path) : Bool := !p.isEmpty && (find d p).isNone && parentIsFolder d p

def metaOf (d : Table) (i : Nat) (m : Meta) : Meta := ((d.find? (fun e => e.2.ino == i)).map (·.2)).getD m

def countIn (t : Table) (i : Nat) : Nat := (t.filter (fun e => e.2.kind != .dir && e.2.ino == i)).length

def onDisk (w : World) (t : Table) (o : Nat → Nat) : World := ⟨{ w.fs with entries := t }, o⟩

def fitsIn (d t : Table) : Bool :=
  diskWF (t.map (fun e => (1 :: e.1, e.2))) &&
    t.all (fun e => d.all (fun f => f.2.ino != e.2.ino || (e.2.kind != .dir && f.2.kind != .dir)))

def swapPath (a b x : Path) : Path :=
  if below a x then moveUnder a b x else if below b x then moveUnder b a x else x

def applyOp (op : DiskOp) (w : World) : Option World :=
  let d := w.fs.entries
  match op with
  | .create p m =>
    if freeAt d p && !(inosOf d).contains m.ino && w.outside m.ino == 0 then
      some (onDisk w (d ++ [(p, m)]) w.outside)
    else none
  | .write i content k =>
    if d.any (fun e => e.2.ino == i && e.2.kind == .dir) then none
    else some (onDisk w (stampAll (d.map (fun e => if e.2.ino == i then
      (e.1, { e.2 with stamp := if content then k else e.2.stamp }) else e)) [i] (fun _ => k)) w.outside)
  | .chmod p k => (find d p).map (fun m => onDisk w (stampAll d [m.ino] (fun _ => k)) w.outside)
  | .flip p k => (find d p).map (fun m => onDisk w (d.map (fun e =>
      if e.2.ino == m.ino then (e.1, flipped e.2 k) else e)) w.outside)
  | .remove p k =>
    match find d p with
    | some m =>
      if m.kind = .dir && (keys d).any (strictUnder p) then none
      else some (onDisk w (stampAll (d.filter (fun e => e.1 != p)) [m.ino] (fun _ => k)) w.outside)
    | none => none
  | .link src dst k =>
    match find d src with
    | some m =>
      if m.kind = .dir || !freeAt d dst then none
      else some (onDisk w (stampAll (d ++ [(dst, m)]) [m.ino] (fun _ => k)) w.outside)
    | none => none
  | .linkOut src k =>
    match find d src with
    | some m =>
      if m.kind = .dir then none
      else some (onDisk w (stampAll d [m.ino] (fun _ => k))
        (fun j => if j = m.ino then w.outside j + 1 else w.outside j))
    | none => none
  | .linkIn dst m k =>
    let n := metaOf d m.ino m
    if n.kind = .dir || !freeAt d dst || w.outside m.ino == 0 then none
    else some (onDisk w (stampAll (d ++ [(dst, n)]) [m.ino] (fun _ => k)) w.outside)
  | .move src dst k => (applyOwn (.renamed src dst) d (fun _ => k)).map (fun t => onDisk w t w.outside)
  | .moveOut p k =>
    match find d p with
    | some m =>
      some (onDisk w (stampAll (d.filter (fun e => !below p e.1)) [m.ino] (fun _ => k))
        (fun j => w.outside j + countIn (d.filter (fun e => below p e.1)) j))
    | none => none
  | .moveIn dst t k =>
    match find t [] with
    | some m =>
      if !freeAt d dst || !fitsIn d t || t.any (fun e => decide (w.outside e.2.ino < countIn t e.2.ino)) then none
      else some (onDisk w (stampAll (d ++ t.map (fun e => (dst ++ e.1, metaOf d e.2.ino e.2))) [m.ino] (fun _ => k))
        (fun j => w.outside j - countIn t j))
    | none => none
  | .swap a b k =>
    match find d a, find d b with
    | some ma, some mb =>
      if below a b || below b a then none
      else some (onDisk w (stampAll (d.map (fun e => (swapPath a b e.1, e.2))) [ma.ino, mb.ino] (fun _ => k))
        w.outside)
    | _, _ => none
  | .touchRoot => some w
  | .unseen i n k =>
    if w.outside i == 0 then none
    else some (onDisk w (stampAll d [i] (fun _ => k)) (fun j => if j = i then n else w.outside j))

def DiskOp.seen : DiskOp → Bool
  | .unseen _ _ _ => false
  | _ => true

def fsReports (op : DiskOp) (d : Table) : List Path :=
  match op with
  | .create p _ => [p]
  | .write i _ _ => holders d i
  | .chmod p _ => [p]
  | .flip p _ => [p]
  | .remove p _ => [p]
  | .link src dst _ => [dst, folderOf src]
  | .linkOut src _ => [folderOf src]
  | .linkIn dst _ _ => [dst]
  | .move src dst _ => if (inoAt d src).isSome && inoAt d src == inoAt d dst then [] else [src, dst]
  | .moveOut p _ => [p]
  | .moveIn dst _ _ => [dst]
  | .swap a b _ => [a, b]
  | .touchRoot => [[]]
  | .unseen _ _ _ => []

def ownWriteReports (d : Table) (w : Path × Meta) : List Path :=
  if inoAt d w.1 == some w.2.ino then fsReports (.write w.2.ino true 0) d else [w.1]

def ownReports (c : Nat → Nat) (op : Own) (d : Table) : List Path :=
  match op with
  | .wrote p m => ownWriteReports d (p, m)
  | .renamed src dst => fsReports (.move src dst 0) d
  | .removed p => fsReports (.remove p 0) d
  | .wroteAll ws =>
    (ws.foldl (fun (acc : Table × List Path) w =>
      ((applyWrite c acc.1 w).getD acc.1, acc.2 ++ ownWriteReports acc.1 w)) (d, [])).2

abbrev Lookup := Option (Nat → Option Path)

inductive Moment where
  | change (op : DiskOp) (look : Lookup) (sent : Batch)
  | own (op : Own) (stamps : Nat → Nat) (look : Lookup) (sent : Batch)
  | handle (b : Batch)

def Moment.sent : Moment → Batch
  | .change _ _ r => r
  | .own _ _ _ r => r
  | .handle _ => ⟨[], []⟩

def Moment.world (d : World) : Moment → World
  | .change op look _ =>
    match applyOp op d with
    | some w => { w with fs := { w.fs with locate := look } }
    | none => d
  | .own op c look _ =>
    match applyOwn op d.fs.entries c with
    | some t => { d with fs := { d.fs with entries := t, locate := look } }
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
  | .own op c _ _ =>
    match applyOwn op s.2.fs.entries c with
    | some t => (⟨R s.1.table t op, s.1.doubted ++ ownInos s.1.table op⟩, m.world s.2)
    | none => s
  | .change _ _ _ => (s.1, m.world s.2)

def runWith (S : Settler) (R : Recorder) (s : WatchState × World) (ms : List Moment) :
    WatchState × World :=
  ms.foldl (stepWith S R) s

end AnthologyWatch
