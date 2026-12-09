import AnthologyWatch.RunWrong

open AnthologyWatch AnthologyWatch.Examples

structure Disk where
  t : Table
  out : List (Nat × Nat)

def outOf (o : List (Nat × Nat)) (i : Nat) : Nat := ((o.find? (·.1 == i)).map (·.2)).getD 0

def toWorld (d : Disk) : World := ⟨⟨d.t, none, id⟩, outOf d.out⟩

def bump (t : Table) (i k : Nat) (content : Bool) : Table :=
  t.map (fun e => if e.2.ino == i then
    (e.1, { e.2 with cstamp := k, stamp := if content then k else e.2.stamp }) else e)

def filesOf (t : Table) : List (Path × Meta) := t.filter (fun e => e.2.kind == .file)

def foldersOf (t : Table) : List (Path × Meta) := t.filter (fun e => e.2.kind == .dir)

def fileSpots : List Path := [[a], [z], [d, a], [d, z]]

def folderSpots : List Path := [[e], [d, x]]

def free (t : Table) (q : Path) : Bool := (find t q).isNone && parentIsFolder t q

def showPath (p : Path) : String := "/".intercalate (p.map toString)

def showPaths (ps : List Path) : String := "[" ++ ", ".intercalate (ps.map showPath) ++ "]"

def outsideMoves (light : Bool) (d : Disk) (k next : Nat) : List (String × Disk × List Path) :=
  let fs := filesOf d.t
  let lns := fs.flatMap (fun f => (fileSpots.filter (free d.t)).map (fun q =>
    (s!"ln {showPath f.1} {showPath q}", ⟨bump (d.t ++ [(q, f.2)]) f.2.ino k false, d.out⟩,
      [q, f.1.dropLast])))
  let rms := fs.map (fun f =>
    (s!"rm {showPath f.1}", ⟨bump (d.t.filter (·.1 != f.1)) f.2.ino k false, d.out⟩, [f.1]))
  let mvs := fs.flatMap (fun f => (fileSpots.filter (fun q => q != f.1 && parentIsFolder d.t q &&
      match find d.t q with
      | none => true
      | some n => n.kind == .file && n.ino != f.2.ino)).map (fun q =>
    let gone := (find d.t q).map (·.ino)
    let t0 := bump (d.t.filter (fun e => e.1 != f.1 && e.1 != q) ++ [(q, f.2)]) f.2.ino k false
    (s!"mv {showPath f.1} {showPath q}", ⟨(gone.map (fun i => bump t0 i k false)).getD t0, d.out⟩,
      [f.1, q])))
  let chmods := fs.map (fun f => (s!"chmod {showPath f.1}", ⟨bump d.t f.2.ino k false, d.out⟩, [f.1]))
  let outs := fs.map (fun f =>
    (s!"mv {showPath f.1} out", ⟨bump (d.t.filter (·.1 != f.1)) f.2.ino k false,
      (f.2.ino, outOf d.out f.2.ino + 1) :: d.out.filter (·.1 != f.2.ino)⟩, [f.1]))
  let writes := fs.map (fun f =>
    (s!"write {showPath f.1}", ⟨bump d.t f.2.ino k true, d.out⟩, holders d.t f.2.ino))
  let outWrites := (dedupNat (fs.map (·.2.ino))).filterMap (fun i =>
    if outOf d.out i == 0 then none
    else some (s!"write {i} outside", ⟨bump d.t i k true, d.out⟩, holders d.t i))
  let dirMoves := (foldersOf d.t).flatMap (fun f => (folderSpots.filter (fun g =>
      free d.t g && !below f.1 g)).map (fun g =>
    (s!"mv {showPath f.1} {showPath g}",
      ⟨d.t.map (fun e => if below f.1 e.1 then (moveUnder f.1 g e.1, e.2) else e), d.out⟩, [f.1, g])))
  let creates := (fileSpots.filter (free d.t)).map (fun q =>
    (s!"create {showPath q}", ⟨d.t ++ [(q, file next k)], d.out⟩, [q]))
  lns ++ rms ++ mvs ++ chmods ++ outs ++ outWrites ++ dirMoves ++
    (if light then [] else writes ++ creates)

def ownOps (light : Bool) (sh disk : Table) (k next : Nat) : List (String × Own) :=
  let fs := filesOf sh
  let atomic := fs.map (fun f => (s!"own save {showPath f.1}", Own.wrote f.1 (file next k)))
  let inPlace := fs.map (fun f => (s!"own write {showPath f.1}",
    Own.wrote f.1 (file ((inoAt disk f.1).getD next) k)))
  let renames := fs.flatMap (fun f => (fileSpots.filter (· != f.1)).map (fun q =>
    (s!"own mv {showPath f.1} {showPath q}", Own.renamed f.1 q)))
  let dirRenames := (foldersOf sh).flatMap (fun f => (folderSpots.filter (fun g => !below f.1 g)).map
    (fun g => (s!"own mv {showPath f.1} {showPath g}", Own.renamed f.1 g)))
  let removes := fs.map (fun f => (s!"own rm {showPath f.1}", Own.removed f.1))
  let sameTwice := fs.map (fun f => (s!"own batch {showPath f.1} twice",
    Own.wroteAll [(f.1, file ((inoAt disk f.1).getD next) k), (f.1, file (next + 1) k)]))
  let pairs := fs.flatMap (fun f => (fs.filter (fun g => g.1 != f.1)).map (fun g =>
    (s!"own batch {showPath f.1} {showPath g.1}",
      Own.wroteAll [(f.1, file next k), (g.1, file (next + 1) k)])))
  atomic ++ renames ++ dirRenames ++ removes ++
    (if light then [] else inPlace ++ sameTwice ++ pairs)

def ownReport (before after : Table) : Own → List Path
  | .wrote p m => if inoAt before p == some m.ino then holders after m.ino else [p]
  | .renamed src dst => [src, dst]
  | .removed p => [p]
  | .wroteAll ws => dedup (ws.flatMap (fun w => w.1 :: holders after w.2.ino))

def sameRowsB (x y : Table) : Bool := sameRows x y

def agrees (w : WatchState) (d : Disk) : Bool :=
  sameRowsB (comparableTable w.table) (comparableTable (view d.t))

structure Tally where
  runs : Nat := 0
  bad : Nat := 0
  unexplained : Nat := 0
  invalid : Nat := 0
  unbounded : Nat := 0
  example_ : Option String := none

def doubtsOk (w : WatchState) (d : Disk) : Bool :=
  w.doubted.all (fun i =>
    let held := (w.table.filter (fun e => e.2.ino == i)).length
    0 < held && decide (held < (d.t.filter (fun e => e.2.ino == i)).length + outOf d.out i))

def widenOk (w : WatchState) (d : Disk) (b : Batch) : Bool :=
  let b' := widen fixed w (toWorld d) b
  (b.touched.contains [] || b'.rescan == b.rescan) &&
    b'.touched.all (fun x => b.touched.contains x ||
      w.table.any (fun e => e.1 == x && w.doubted.contains e.2.ino) && find w.table x != find d.t x)

def handleSets (pend : List Path) : List (List Path) :=
  let ones := pend.map (fun p => [p])
  let twos := pend.flatMap (fun p => (pend.filter (fun q => q != p && decide (p.length ≤ q.length))).map
    (fun q => [p, q]))
  [] :: ones ++ (if pend.length > 2 then twos else []) ++ (if pend.length > 1 then [pend] else [])

def stepPlain (S : Settler) (R : Recorder) (s : WatchState × World) (m : Moment) : WatchState × World :=
  match m with
  | .own op c _ =>
    match applyOwn op s.2.fs.entries c with
    | some t => ({ s.1 with table := R s.1.table t op }, m.world s.2)
    | none => s
  | _ => stepWith S R s m

def search (S : Settler) (R : Recorder) (ownDoubts light ownMoves : Bool) (start : Disk) (depth : Nat) : Tally :=
  Id.run do
    let mut tally : Tally := {}
    let w0 := S ⟨[], []⟩ (toWorld start) wholeVault
    let mut stack : List (Disk × WatchState × List Path × Nat × Nat × Nat × List String) :=
      [(start, w0, [], depth, 1, 100, [])]
    while !stack.isEmpty do
      match stack with
      | [] => pure ()
      | (d, w, pend, n, k, next, trail) :: rest =>
        stack := rest
        tally := { tally with runs := tally.runs + 1 }
        let b : Batch := ⟨pend, []⟩
        let final := S w (toWorld d) b
        if !(widenOk w d b && doubtsOk final d) then
          tally := { tally with unbounded := tally.unbounded + 1 }
        if !(agrees final d) then
          tally := { tally with bad := tally.bad + 1 }
          if tally.example_.isNone then
            tally := { tally with example_ := some (" ; ".intercalate (trail.reverse ++ [s!"handle {showPaths pend}"])) }
        if n > 0 then
          let outside := (outsideMoves light d k next).map (fun (name, d', sent) =>
            (name, Moment.change (toWorld d') ⟨sent, []⟩, d'))
          let own := if !ownMoves then [] else (ownOps light (view w.table) d.t k next).map (fun (name, op) =>
            let m := Moment.own op (fun _ => k) ⟨[], []⟩
            let after := m.world (toWorld d)
            let sent : Batch := ⟨if after.fs.entries != d.t then ownReport d.t after.fs.entries op else [], []⟩
            (name, Moment.own op (fun _ => k) sent, ⟨after.fs.entries, d.out⟩))
          for (name, m, d') in outside ++ own do
            if diskWF d'.t = false then
              tally := { tally with invalid := tally.invalid + 1 }
            else if !(explained d.t d'.t m.sent) then
              tally := { tally with unexplained := tally.unexplained + 1 }
              if tally.example_.isNone then
                tally := { tally with example_ := some ("unexplained " ++ " ; ".intercalate (trail.reverse ++ [name])) }
            else
              let (w1, _) := (if ownDoubts then stepWith S R else stepPlain S R) (w, toWorld d) m
              let pend' := dedup (pend ++ m.sent.touched)
              for h in handleSets pend' do
                let w2 := if h.isEmpty then w1 else S w1 (toWorld d') ⟨h, []⟩
                let label := if h.isEmpty then [name] else [s!"handle {showPaths h}", name]
                stack := (d', w2, pend'.filter (fun p => !h.contains p), n - 1, k + 1, next + 2,
                  label ++ trail) :: stack
    return tally

def starts : List (String × Disk) :=
  [("one note", ⟨[([a], file 10 1)], []⟩),
   ("a note in a folder", ⟨[([d], dir 20), ([d, a], file 10 1)], []⟩),
   ("two notes", ⟨[([a], file 10 1), ([d], dir 20), ([d, a], file 11 1)], []⟩),
   ("a nested link", ⟨[([a], file 10 1), ([d], dir 20), ([d, x], dir 21), ([d, x, a], file 10 1)], []⟩),
   ("a note with a backup link", ⟨[([a], file 10 1), ([d], dir 20)], [(10, 1)]⟩)]

def smallDisks : List Disk :=
  starts.flatMap (fun (_, s) => s :: (outsideMoves false s 2 60).map (·.2.1)) |>.filter (fun d => diskWF d.t)

def contentKeys (xs : List Table) : List Path := dedup (xs.flatMap keys)

def ownChecks (R : Recorder) : Nat × Option String := Id.run do
  let c : Nat → Nat := fun _ => 50
  let mut fails := 0
  let mut ex : Option String := none
  for d0 in smallDisks do
    let sh := view d0.t
    for (name, op) in ownOps false sh d0.t 40 70 do
      if !ownFits d0.t op then continue
      let some d0' := applyOwn op d0.t c | continue
      if !diskWF d0' then continue
      let mut ok := true
      if !sameRowsB (comparableTable (R sh d0' op)) (comparableTable (view d0')) then ok := false
      let ones := (outsideMoves false ⟨d0.t, d0.out⟩ 45 80).map (·.2.1.t)
      for d1 in d0.t :: ones do
        if !(diskWF d1 && ownFits d1 op) then continue
        let some d1' := applyOwn op d1 c | continue
        if recordable d0' op && recordable d1' op &&
            !(contentKeys [d0', d1', sh]).all (fun x => contentAt (R sh d0' op) x == contentAt (R sh d1' op) x) then
          ok := false
        if !(recordable d1' op || R sh d1' op == sh) then ok := false
        if !(recordable d1 op || R sh d1 op == sh) then ok := false
        if !(contentKeys [sh, d1']).all (fun x => touchedBy sh op x || find (R sh d1' op) x == find sh x) then
          ok := false
        let threes := (outsideMoves false ⟨d1', d0.out⟩ 55 90).map (·.2.1.t)
        for d3 in d1' :: threes do
          if !diskWF d3 then continue
          let events := (normalise (R sh d1' op) ⟨d3, none, id⟩ wholeVault).events
          for x in contentKeys [d0', d3] do
            if wanted x && contentAt d0' x != contentAt d3 x && !events.any (fun e => eventNames e x) then
              ok := false
          for ev in events do
            let names := contentKeys [d0', d1', d3, R sh d1' op]
            if !names.any (fun x => eventNames ev x && (!sameAt d0' d1' x || !sameAt d1' d3 x)) then
              ok := false
      match op with
      | .wroteAll ws =>
        if recordable d0' op then
          if !sameRowsB (R sh d0' op) (ws.foldl (fun t w => R t d0' (.wrote w.1 w.2)) sh) then ok := false
        let fs := batchFolders sh ws
        if (dedup fs).length != fs.length then ok := false
        if R sh d0' op != R sh (d0'.filter (fun e => fs.contains (folderOf e.1))) op then ok := false
      | _ => pure ()
      if !ok then
        fails := fails + 1
        if ex.isNone then ex := some s!"{name} on {repr d0.t}"
  return (fails, ex)

def depthFrom (args : List String) : Nat := (args.head?.bind String.toNat?).getD 3

def main (args : List String) : IO UInt32 := do
  let depth := depthFrom args
  let mut failed := false
  let only := (args.drop 1).head?.bind String.toNat?
  let plans := [(false, min depth 2)] ++ (if depth > 2 then [(true, depth)] else [])
  for (label, s) in (starts.zip (List.range starts.length)).filterMap
      (fun ((l, s), i) => if only.all (· == i) then some (l, s) else none) do
    for (light, n) in plans do
      let t := search settle record true light true s n
      let ops := if light then "renames, links, removals and status changes" else "every operation"
      IO.println s!"bounded check depth {n} with {ops} start {label}: runs {t.runs} bad {t.bad} unexplained {t.unexplained} invalid {t.invalid} unbounded {t.unbounded}"
      if let some x := t.example_ then IO.println s!"  first: {x}"
      if t.bad + t.unexplained + t.invalid + t.unbounded > 0 then failed := true
  let wrongSettlers : List (String × Settler × Recorder × Bool) :=
    [("current", current, record, true), ("no root rescan", noRootRescan, record, true),
     ("no doubt", noDoubt, record, true), ("unchecked disk", settle, uncheckedDisk, true),
     ("own operations doubt nothing", settle, record, false)]
  let mut missed := 0
  for (label, S, R, own) in wrongSettlers do
    let caught := plans.any (fun (light, n) => starts.any (fun (_, s) => (search S R own light true s n).bad > 0))
    IO.println s!"wrong run model {label} caught {caught}"
    if !caught then missed := missed + 1
  let (fails, ex) := ownChecks record
  IO.println s!"own operation checks on {smallDisks.length} disks fails {fails}"
  if let some x := ex then IO.println s!"  first: {x}"
  let wrongRecorders : List (String × Recorder) :=
    [("disk metadata", diskMetadata), ("old status", oldStatus), ("one link only", oneLinkOnly),
     ("every status from disk", everyStatusFromDisk), ("last write wins", lastWriteWins),
     ("written folders only", writtenFoldersOnly), ("unchecked disk", uncheckedDisk)]
  for (label, R) in wrongRecorders do
    let caught := decide ((ownChecks R).1 > 0)
    IO.println s!"wrong recorder {label} caught {caught}"
    if !caught then missed := missed + 1
  IO.println s!"wrong models not caught {missed}"
  return if failed || fails > 0 || missed > 0 then 1 else 0
