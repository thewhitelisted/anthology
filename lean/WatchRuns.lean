import AnthologyWatch.RunWrong

open AnthologyWatch AnthologyWatch.Examples

def toWorld (t : Table) (out : List (Nat × Nat)) : World :=
  ⟨⟨t, none, id⟩, fun i => ((out.find? (·.1 == i)).map (·.2)).getD 0⟩

def filesOf (t : Table) : List (Path × Meta) := t.filter (fun e => e.2.kind == .file)

def foldersOf (t : Table) : List (Path × Meta) := t.filter (fun e => e.2.kind == .dir)

def fileSpots : List Path := [[a], [z], [d, a], [d, z]]

def folderSpots : List Path := [[e], [d, x]]

def outsideCandidates : List Nat := [10, 11, 30]

def showPath (p : Path) : String := "/".intercalate (p.map toString)

def showPaths (ps : List Path) : String := "[" ++ ", ".intercalate (ps.map showPath) ++ "]"

def linkedOut (w : World) : List Nat :=
  (dedupNat (inosOf w.fs.entries ++ outsideCandidates)).filter (fun i => w.outside i > 0)

def pairsOf : List Path → List (Path × Path)
  | [] => []
  | p :: ps => ps.map (fun q => (p, q)) ++ pairsOf ps

def diskOps (light : Bool) (w : World) (k next : Nat) : List (String × DiskOp) :=
  let t := w.fs.entries
  let fs := filesOf t
  let outs := linkedOut w
  let lns := fs.flatMap (fun f => fileSpots.map (fun q => (s!"ln {showPath f.1} {showPath q}", DiskOp.link f.1 q k)))
  let rms := fs.map (fun f => (s!"rm {showPath f.1}", DiskOp.remove f.1 k))
  let mvs := fs.flatMap (fun f => (fileSpots.filter (· != f.1)).map (fun q =>
    (s!"mv {showPath f.1} {showPath q}", DiskOp.move f.1 q k)))
  let chmods := fs.map (fun f => (s!"chmod {showPath f.1}", DiskOp.chmod f.1 k))
  let flips := fs.map (fun f => (s!"evict or download {showPath f.1}", DiskOp.flip f.1 k))
  let fileSwaps := (pairsOf (keys fs)).map (fun (p, q) => (s!"swap {showPath p} {showPath q}", DiskOp.swap p q k))
  let unseens := outs.flatMap (fun i =>
    [(s!"chmod out/{i}", DiskOp.unseen i (w.outside i) k), (s!"rm out/{i}", DiskOp.unseen i (w.outside i - 1) k),
     (s!"ln out/{i} out/more", DiskOp.unseen i (w.outside i + 1) k)])
  let otherSwaps := (pairsOf (keys t)).filter (fun (p, q) => !((keys fs).contains p && (keys fs).contains q))
    |>.map (fun (p, q) => (s!"swap {showPath p} {showPath q}", DiskOp.swap p q k))
  let mvOuts := fs.map (fun f => (s!"mv {showPath f.1} out", DiskOp.moveOut f.1 k))
  let lnOuts := fs.map (fun f => (s!"ln {showPath f.1} out", DiskOp.linkOut f.1 k))
  let outWrites := outs.map (fun i => (s!"write {i} through a link outside", DiskOp.write i true k))
  let lnIns := outs.flatMap (fun i => fileSpots.map (fun q =>
    (s!"ln out/{i} {showPath q}", DiskOp.linkIn q (file i k) k)))
  let mvIns := outs.flatMap (fun i => fileSpots.map (fun q =>
    (s!"mv out/{i} {showPath q}", DiskOp.moveIn q [([], file i k)] k)))
  let dirMoves := (foldersOf t).flatMap (fun f => folderSpots.map (fun g =>
    (s!"mv {showPath f.1} {showPath g}", DiskOp.move f.1 g k)))
  let writes := (dedupNat (fs.map (·.2.ino))).flatMap (fun i =>
    [(s!"write {i}", DiskOp.write i true k), (s!"xattr {i}", DiskOp.write i false k)])
  let creates := fileSpots.map (fun q => (s!"create {showPath q}", DiskOp.create q (file next k)))
  let mkdirs := folderSpots.map (fun g => (s!"mkdir {showPath g}", DiskOp.create g (dir next)))
  let rmdirs := (foldersOf t).map (fun f => (s!"rmdir {showPath f.1}", DiskOp.remove f.1 k))
  let dirOuts := (foldersOf t).map (fun f => (s!"mv {showPath f.1} out", DiskOp.moveOut f.1 k))
  let dirIns := outs.flatMap (fun i => folderSpots.map (fun g =>
    (s!"mv out/folder-with-{i} {showPath g}", DiskOp.moveIn g [([], dir next), ([a], file i k)] k)))
  lns ++ rms ++ mvs ++ chmods ++ flips ++ fileSwaps ++ unseens ++ mvOuts ++ lnOuts ++ outWrites ++ lnIns ++
    mvIns ++ dirMoves ++
    (if light then [] else otherSwaps ++ writes ++ creates ++ mkdirs ++ rmdirs ++ dirOuts ++ dirIns ++
      [("touch the vault folder", DiskOp.touchRoot)])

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
  let inPlacePairs := fs.flatMap (fun f => (fs.filter (fun g => g.1 != f.1)).map (fun g =>
    (s!"own batch in place {showPath f.1} {showPath g.1}",
      Own.wroteAll [(f.1, file ((inoAt disk f.1).getD next) k), (g.1, file ((inoAt disk g.1).getD (next + 1)) k)])))
  atomic ++ renames ++ dirRenames ++ removes ++
    (if light then [] else inPlace ++ sameTwice ++ pairs ++ inPlacePairs)

def agrees (w : WatchState) (d : World) : Bool :=
  sameRows (comparableTable w.table) (comparableTable (view d.fs.entries))

structure Tally where
  runs : Nat := 0
  bad : Nat := 0
  unreported : Nat := 0
  invalid : Nat := 0
  unbounded : Nat := 0
  example_ : Option String := none

def doubtsOk (w : WatchState) (d : World) : Bool :=
  w.doubted.all (fun i =>
    let held := (w.table.filter (fun e => e.2.ino == i)).length
    0 < held && decide (held < (d.fs.entries.filter (fun e => e.2.ino == i)).length + d.outside i))

def widenOk (w : WatchState) (d : World) (b : Batch) : Bool :=
  let b' := widen fixed w d b
  let staleDoubted (x : Path) : Bool :=
    w.table.any (fun e => e.1 == x && w.doubted.contains e.2.ino) && find w.table x != find d.fs.entries x
  b'.rescan == b.rescan ++ (if b.touched.contains [] then [[]] else []) &&
    b'.touched.all (fun x => b.touched.contains x || staleDoubted x) &&
    (keys w.table).all (fun x => !staleDoubted x || b'.touched.contains x) &&
    (settle w d b).table == (normalise w.table d.fs b').shadow

def handleSets (pend : List Path) : List (List Path) :=
  let ones := pend.map (fun p => [p])
  let twos := pend.flatMap (fun p => (pend.filter (fun q => q != p && decide (p.length ≤ q.length))).map
    (fun q => [p, q]))
  [] :: ones ++ (if pend.length > 2 then twos else []) ++ (if pend.length > 1 then [pend] else [])

def moments (light ownMoves : Bool) (d : World) (w : WatchState) (k next : Nat) :
    List (String × Moment) :=
  let outside := (diskOps light d k next).filterMap (fun (name, op) =>
    (applyOp op d).map (fun _ => (name, Moment.change op none ⟨fsReports op d.fs.entries, []⟩)))
  let own := if !ownMoves then [] else (ownOps light (view w.table) d.fs.entries k next).map
    (fun (name, op) =>
      let works := (applyOwn op d.fs.entries (fun _ => k)).isSome
      (name, Moment.own op (fun _ => k) none
        ⟨if works then ownReports (fun _ => k) op d.fs.entries else [], []⟩))
  outside ++ own

def search (S : Settler) (R : Recorder) (step : Settler → Recorder → WatchState × World → Moment → WatchState × World)
    (light ownMoves stopAtBad : Bool) (start : World)
    (depth : Nat) : Tally :=
  Id.run do
    let mut tally : Tally := {}
    let w0 := S ⟨[], []⟩ start wholeVault
    let mut stack : List (World × WatchState × List Path × Nat × Nat × Nat × List String) :=
      [(start, w0, [], depth, 1, 100, [])]
    while !stack.isEmpty && !(stopAtBad && tally.bad > 0) do
      match stack with
      | [] => pure ()
      | (d, w, pend, n, k, next, trail) :: rest =>
        stack := rest
        tally := { tally with runs := tally.runs + 1 }
        let b : Batch := ⟨pend, []⟩
        let final := S w d b
        if !(widenOk w d b && doubtsOk final d) then
          tally := { tally with unbounded := tally.unbounded + 1 }
        if !(agrees final d) then
          tally := { tally with bad := tally.bad + 1 }
          if tally.example_.isNone then
            tally := { tally with example_ := some (" ; ".intercalate (trail.reverse ++ [s!"handle {showPaths pend}"])) }
        if n > 0 then
          for (name, m) in moments light ownMoves d w k next do
            let d' := m.world d
            if diskWF d'.fs.entries = false then
              tally := { tally with invalid := tally.invalid + 1 }
              if tally.example_.isNone then
                tally := { tally with example_ := some ("invalid " ++ " ; ".intercalate (trail.reverse ++ [name])) }
            else if !(reportedStep d m) then
              tally := { tally with unreported := tally.unreported + 1 }
              if tally.example_.isNone then
                tally := { tally with example_ := some ("unreported " ++ " ; ".intercalate (trail.reverse ++ [name])) }
            else
              let (w1, _) := step S R (w, d) m
              let pend' := dedup (pend ++ m.sent.touched)
              for h in handleSets pend' do
                let w2 := if h.isEmpty then w1 else S w1 d' ⟨h, []⟩
                let label := if h.isEmpty then [name] else [s!"handle {showPaths h}", name]
                stack := (d', w2, pend'.filter (fun p => !h.contains p), n - 1, k + 1, next + 2,
                  label ++ trail) :: stack
    return tally

def starts : List (String × World) :=
  [("one note", toWorld [([a], file 10 1)] []),
   ("a note in a folder", toWorld [([d], dir 20), ([d, a], file 10 1)] []),
   ("two notes", toWorld [([a], file 10 1), ([d], dir 20), ([d, a], file 11 1)] []),
   ("a nested link", toWorld [([a], file 10 1), ([d], dir 20), ([d, x], dir 21), ([d, x, a], file 10 1)] []),
   ("a note with a backup link and a file outside", toWorld [([a], file 10 1), ([d], dir 20)] [(10, 1), (30, 1)]),
   ("a nested note with a backup link", toWorld [([d], dir 20), ([d, x], dir 21), ([d, x, a], file 10 1)] [(10, 1)])]

def teethStarts : List (String × World) := starts.filter (·.1 == "a nested link") ++ starts.filter (·.1 != "a nested link")

def smallDisks : List World :=
  starts.flatMap (fun (_, s) => s :: (diskOps false s 2 60).filterMap (fun (_, op) => applyOp op s))
    |>.filter (fun w => diskWF w.fs.entries)

def contentKeys (xs : List Table) : List Path := dedup (xs.flatMap keys)

def nextDisks (w : World) (k next : Nat) : List Table :=
  w.fs.entries :: (diskOps false w k next).filterMap (fun (_, op) => (applyOp op w).map (·.fs.entries))

def ownChecks (R : Recorder) (stopAtFail : Bool := false) : Nat × Option String := Id.run do
  let c : Nat → Nat := fun _ => 50
  let mut fails := 0
  let mut ex : Option String := none
  for w0 in smallDisks do
    if stopAtFail && fails > 0 then break
    let d0 := w0.fs.entries
    let sh := view d0
    for (name, op) in ownOps false sh d0 40 70 do
      if stopAtFail && fails > 0 then break
      if !ownFits d0 op then continue
      let some d0' := applyOwn op d0 c | continue
      if !diskWF d0' then continue
      let mut ok := true
      if !sameRows (comparableTable (R sh d0' op)) (comparableTable (view d0')) then ok := false
      for d1 in nextDisks w0 45 80 do
        if !(diskWF d1 && ownFits d1 op) then continue
        let some d1' := applyOwn op d1 c | continue
        if recordable d0' op && recordable d1' op &&
            !(contentKeys [d0', d1', sh]).all (fun x => contentAndFlagAt (R sh d0' op) x == contentAndFlagAt (R sh d1' op) x) then
          ok := false
        if !(recordable d1' op || R sh d1' op == sh) then ok := false
        if !(recordable d1 op || R sh d1 op == sh) then ok := false
        if !(contentKeys [sh, d1']).all (fun x => touchedBy sh op x || find (R sh d1' op) x == find sh x) then
          ok := false
        for d3 in nextDisks { w0 with fs := { w0.fs with entries := d1' } } 55 90 do
          if !diskWF d3 then continue
          let events := (normalise (R sh d1' op) ⟨d3, none, id⟩ wholeVault).events
          for x in contentKeys [d0', d3] do
            if wanted x && contentAndFlagAt d0' x != contentAndFlagAt d3 x && !events.any (fun e => eventNames e x) then
              ok := false
          for ev in events do
            let names := contentKeys [d0', d1', d3, R sh d1' op]
            if !names.any (fun x => eventNames ev x && (!sameAt d0' d1' x || !sameAt d1' d3 x)) then
              ok := false
      match op with
      | .wroteAll ws =>
        if recordable d0' op then
          if !sameRows (R sh d0' op) (ws.foldl (fun t w => R t d0' (.wrote w.1 w.2)) sh) then ok := false
        let fs := batchFolders sh ws
        if (dedup fs).length != fs.length then ok := false
        if R sh d0' op != R sh (d0'.filter (fun e => fs.contains (folderOf e.1))) op then ok := false
      | _ => pure ()
      if !ok then
        fails := fails + 1
        if ex.isNone then ex := some s!"{name} on {repr d0}"
  return (fails, ex)

def mirrorPath (p : Path) : String :=
  if p.isEmpty then "." else "/".intercalate (p.map toString)

def mirrorKind : Kind → String
  | .file => "f"
  | .dir => "d"
  | .symlink => "s"

def mirrorMeta (m : Meta) : String :=
  s!"{m.ino}:{mirrorKind m.kind}:{m.stamp}:{m.cstamp}"

def mirrorList (l : List String) : String :=
  if l.isEmpty then "-" else ",".intercalate l

def mirrorTable (t : Table) : String :=
  mirrorList ((t.map (fun e => mirrorPath e.1 ++ ":" ++ mirrorMeta e.2)).mergeSort (fun a b => !(decide (b < a))))

def mirrorOwn : Own → String
  | .wrote p m => s!"wrote {mirrorPath p} {mirrorMeta m}"
  | .renamed src dst => s!"renamed {mirrorPath src} {mirrorPath dst}"
  | .removed p => s!"removed {mirrorPath p}"
  | .wroteAll ws => s!"all {mirrorList (ws.map (fun w => mirrorPath w.1 ++ "=" ++ mirrorMeta w.2))}"

def mirrorMoment (d : World) : Moment → String
  | .own op c _ _ => s!"own {if (applyOwn op d.fs.entries c).isSome then 1 else 0} {mirrorOwn op}"
  | _ => "change"

def mirrorNode (level : Nat) (moment : String) (d : World) (h pend : List Path) (final : WatchState) : String :=
  " | ".intercalate
    ["node " ++ toString level, moment, mirrorTable d.fs.entries,
     mirrorList ((dedupNat (inosOf d.fs.entries)).filter (fun i => d.outside i > 0) |>.map (fun i => s!"{i}>{d.outside i}")),
     mirrorList (h.map mirrorPath), mirrorList (pend.map mirrorPath), mirrorTable final.table,
     mirrorList (((dedupNat final.doubted).mergeSort (fun a b => decide (a ≤ b))).map toString)]

def mirror (light : Bool) (start : World) (depth : Nat) (out : IO.FS.Stream) : IO Unit := do
  let w0 := settle ⟨[], []⟩ start wholeVault
  let mut stack : List (World × WatchState × List Path × Nat × Nat × Nat × Nat × String × List Path) :=
    [(start, w0, [], depth, 1, 100, 0, "start", [])]
  while !stack.isEmpty do
    match stack with
    | [] => pure ()
    | (d, w, pend, n, k, next, level, moment, h) :: rest =>
      stack := rest
      out.putStrLn (mirrorNode level moment d h pend (settle w d ⟨pend, []⟩))
      if n > 0 then
        for (_, m) in moments light true d w k next do
          let d' := m.world d
          if diskWF d'.fs.entries && reportedStep d m then
            let (w1, _) := stepWith settle record (w, d) m
            let pend' := dedup (pend ++ m.sent.touched)
            for h' in handleSets pend' do
              let w2 := if h'.isEmpty then w1 else settle w1 d' ⟨h', []⟩
              stack := (d', w2, pend'.filter (fun p => !h'.contains p), n - 1, k + 1, next + 2, level + 1,
                mirrorMoment d m, h') :: stack

def minimumDepth : Nat := 3

def expectedCleanLines : Nat := 12

def expectedDisks : Nat := 196

def depthFrom (args : List String) : Nat := (args.head?.bind String.toNat?).getD minimumDepth

def isClean (t : Tally) : Bool := t.bad + t.unreported + t.invalid + t.unbounded == 0

def parseShard (s : String) : Option (Nat × Nat) :=
  match s.splitOn "/" with
  | [a, b] =>
    match a.toNat?, b.toNat? with
    | some i, some n => if 1 ≤ i && i ≤ n then some (i, n) else none
    | _, _ => none
  | _ => none

def extractShard : List String → Except String (Option (Nat × Nat) × List String)
  | [] => .ok (none, [])
  | "--shard" :: spec :: rest =>
    match parseShard spec with
    | some sh =>
      match extractShard rest with
      | .ok (none, remaining) => .ok (some sh, remaining)
      | .ok (some _, _) => .error "duplicate --shard flag"
      | .error e => .error e
    | none => .error s!"invalid --shard value '{spec}': expected <i>/<n> with 1 <= i <= n"
  | ["--shard"] => .error "missing value for --shard: expected <i>/<n>"
  | a :: rest =>
    match extractShard rest with
    | .ok (sh, remaining) => .ok (sh, a :: remaining)
    | .error e => .error e

inductive WorkItem where
  | startCheck (label : String) (world : World)
  | ownRecord
  | wrongSettler (label : String) (S : Settler) (R : Recorder)
      (step : Settler → Recorder → WatchState × World → Moment → WatchState × World)
  | wrongRecorder (label : String) (R : Recorder)

def wrongSettlerModels : List (String × Settler × Recorder ×
    (Settler → Recorder → WatchState × World → Moment → WatchState × World)) :=
  [("current", current, record, stepWith), ("no root rescan", noRootRescan, record, stepWith),
   ("no doubt", noDoubt, record, stepWith), ("unchecked disk", settle, uncheckedDisk, stepWith),
   ("own operations doubt nothing", settle, record, stepWithoutDoubt),
   ("own renames doubt only the source", settle, record, stepSourceOnly)]

def wrongRecorderModels : List (String × Recorder) :=
  [("disk metadata", diskMetadata), ("old status", oldStatus), ("one link only", oneLinkOnly),
   ("every status from disk", everyStatusFromDisk), ("last write wins", lastWriteWins),
   ("written folders only", writtenFoldersOnly), ("unchecked disk", uncheckedDisk),
   ("flag from disk", flagFromDisk)]

def allWorkItems : List WorkItem :=
  starts.map (fun (l, s) => WorkItem.startCheck l s) ++
    [WorkItem.ownRecord] ++
    wrongSettlerModels.map (fun (l, S, R, step) => WorkItem.wrongSettler l S R step) ++
    wrongRecorderModels.map (fun (l, R) => WorkItem.wrongRecorder l R)

def main (args : List String) : IO UInt32 := do
  let (shard, args) ← match extractShard args with
    | .ok pair => pure pair
    | .error msg =>
      IO.eprintln msg
      return 2
  if args.head? == some "mirror" then
    let depth := depthFrom (args.drop 1)
    let out ← IO.getStdout
    for (label, s) in starts do
      for (light, n) in [(false, min depth 2), (true, depth)] do
        out.putStrLn s!"plan {label} {light} {n}"
        mirror light s n out
    out.flush
    return 0
  let shallow := args.head? == some "shallow"
  let rest := if shallow then args.drop 1 else args
  let depth := depthFrom rest
  if !shallow && depth < minimumDepth then
    IO.eprintln s!"depth {depth} is below the minimum {minimumDepth}: at depth 2 the wrong model in which own operations doubt nothing is not caught; a check of the wrapper alone is `shallow {depth}`"
    return 2
  if shallow then
    IO.println s!"shallow wrapper check at depth {depth}: not the bounded check, and wrong models need not be caught"
  let plans := [(false, min depth 2), (true, depth)]
  if let some (shardIdx, shardTotal) := shard then
    if shallow then
      IO.eprintln "--shard cannot be combined with shallow"
      return 2
    let items := allWorkItems
    let selected := (items.zip (List.range items.length)).filterMap
      (fun (item, pos) => if pos % shardTotal == shardIdx - 1 then some item else none)
    IO.println s!"shard {shardIdx}/{shardTotal}: running {selected.length} of {items.length} work items"
    (← IO.getStdout).flush
    let mut failed := false
    let mut clean := 0
    let mut expectedShardClean := 0
    let mut ownFails := 0
    let mut missed := 0
    for item in selected do
      match item with
      | .startCheck label s =>
        expectedShardClean := expectedShardClean + plans.length
        for (light, n) in plans do
          let t := search settle record stepWith light true false s n
          let ops := if light then "renames, swaps, links, removals, status changes, unseen changes and moves across the vault edge"
            else "every operation"
          IO.println s!"bounded check depth {n} with {ops} start {label}: runs {t.runs} bad {t.bad} unreported {t.unreported} invalid {t.invalid} unbounded {t.unbounded}"
          if let some x := t.example_ then IO.println s!"  first: {x}"
          (← IO.getStdout).flush
          if isClean t then clean := clean + 1 else failed := true
      | .ownRecord =>
        let (fails, ex) := ownChecks record false
        ownFails := ownFails + fails
        IO.println s!"own operation checks on {smallDisks.length} disks fails {fails}"
        if let some x := ex then IO.println s!"  first: {x}"
        if smallDisks.length != expectedDisks then
          IO.println s!"small disks {smallDisks.length}, expected {expectedDisks}"
          failed := true
        (← IO.getStdout).flush
      | .wrongSettler label S R own =>
        let caught := plans.any (fun (light, n) => teethStarts.any (fun (_, s) => (search S R own light true true s n).bad > 0))
        IO.println s!"wrong run model {label} caught {caught}"
        (← IO.getStdout).flush
        if !caught then missed := missed + 1
      | .wrongRecorder label R =>
        let caught := decide ((ownChecks R true).1 > 0)
        IO.println s!"wrong recorder {label} caught {caught}"
        (← IO.getStdout).flush
        if !caught then missed := missed + 1
    if clean != expectedShardClean then
      IO.println s!"clean bounded-check lines {clean}, expected {expectedShardClean}"
      failed := true
    IO.println s!"shard {shardIdx}/{shardTotal} done: clean {clean}/{expectedShardClean} own_fails {ownFails} wrong_missed {missed}"
    return if failed || ownFails > 0 || missed > 0 then 1 else 0
  let mut failed := false
  let only := (rest.drop 1).head?.bind String.toNat?
  let mut clean := 0
  for (label, s) in (starts.zip (List.range starts.length)).filterMap
      (fun ((l, s), i) => if only.all (· == i) then some (l, s) else none) do
    for (light, n) in plans do
      let t := search settle record stepWith light true false s n
      let ops := if light then "renames, swaps, links, removals, status changes, unseen changes and moves across the vault edge"
        else "every operation"
      IO.println s!"bounded check depth {n} with {ops} start {label}: runs {t.runs} bad {t.bad} unreported {t.unreported} invalid {t.invalid} unbounded {t.unbounded}"
      if let some x := t.example_ then IO.println s!"  first: {x}"
      (← IO.getStdout).flush
      if isClean t then clean := clean + 1 else failed := true
  if only.isNone && clean != expectedCleanLines then
    IO.println s!"clean bounded-check lines {clean}, expected {expectedCleanLines}"
    failed := true
  let (fails, ex) := ownChecks record false
  IO.println s!"own operation checks on {smallDisks.length} disks fails {fails}"
  if let some x := ex then IO.println s!"  first: {x}"
  if smallDisks.length != expectedDisks then
    IO.println s!"small disks {smallDisks.length}, expected {expectedDisks}"
    failed := true
  if shallow then
    return if failed || fails > 0 then 1 else 0
  let mut missed := 0
  for (label, S, R, own) in wrongSettlerModels do
    let caught := plans.any (fun (light, n) => teethStarts.any (fun (_, s) => (search S R own light true true s n).bad > 0))
    IO.println s!"wrong run model {label} caught {caught}"
    (← IO.getStdout).flush
    if !caught then missed := missed + 1
  for (label, R) in wrongRecorderModels do
    let caught := decide ((ownChecks R true).1 > 0)
    IO.println s!"wrong recorder {label} caught {caught}"
    if !caught then missed := missed + 1
  IO.println s!"wrong models not caught {missed}"
  return if failed || fails > 0 || missed > 0 then 1 else 0
