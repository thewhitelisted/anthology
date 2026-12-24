import AnthologyIndex

open AnthologyWatch (Path Meta Kind Event Table)
open AnthologyIndex
open AnthologyIndex.Examples

def parsePath (s : String) : Option Path :=
  if s = "." then some [] else (s.splitOn "/").mapM String.toNat?

def showPath (p : Path) : String :=
  if p.isEmpty then "." else String.intercalate "/" (p.map toString)

def parseKind : String → Option Kind
  | "f" => some .file
  | "d" => some .dir
  | "s" => some .symlink
  | _ => none

def showKind : Kind → String
  | .file => "f"
  | .dir => "d"
  | .symlink => "s"

def parseList {α : Type} (f : String → Option α) (s : String) : Option (List α) :=
  if s = "-" then some [] else (s.splitOn ",").mapM f

def showList {α : Type} (f : α → String) (l : List α) : String :=
  if l.isEmpty then "-" else String.intercalate "," (l.map f)

def showBool (b : Bool) : String := if b then "1" else "0"

def parseBool : String → Option Bool
  | "1" => some true
  | "0" => some false
  | _ => none

def parseMeta (s : String) : Option Meta := do
  let [i, k, st, ct] := s.splitOn ":" | none
  pure ⟨← i.toNat?, ← parseKind k, ← st.toNat?, ← ct.toNat?⟩

def showMeta (m : Meta) : String :=
  toString m.ino ++ ":" ++ showKind m.kind ++ ":" ++ toString m.stamp ++ ":" ++ toString m.cstamp

def parseTableEntry (s : String) : Option (Path × Meta) := do
  let [p, m] := s.splitOn "=" | none
  pure (← parsePath p, ← parseMeta m)

def showTableEntry (e : Path × Meta) : String := showPath e.1 ++ "=" ++ showMeta e.2

def parseDiskEntry (s : String) : Option (Path × Entry) := do
  let [p, m, c] := s.splitOn "=" | none
  pure (← parsePath p, ⟨← parseMeta m, ← c.toNat?⟩)

def showDiskEntry (e : Path × Entry) : String :=
  showPath e.1 ++ "=" ++ showMeta e.2.stat ++ "=" ++ toString e.2.content

def parseEvent (s : String) : Option Event :=
  match s.splitOn "~" with
  | ["r", p, k] => do pure (.removed (← parsePath p) (← parseKind k))
  | ["n", p, q, k, c] => do pure (.renamed (← parsePath p) (← parsePath q) (← parseKind k) (← parseBool c))
  | ["c", p, k] => do pure (.created (← parsePath p) (← parseKind k))
  | ["h", p, k] => do pure (.changed (← parsePath p) (← parseKind k))
  | _ => none

def showEvent : Event → String
  | .removed p k => "r~" ++ showPath p ++ "~" ++ showKind k
  | .renamed p q k c => "n~" ++ showPath p ++ "~" ++ showPath q ++ "~" ++ showKind k ++ "~" ++ showBool c
  | .created p k => "c~" ++ showPath p ++ "~" ++ showKind k
  | .changed p k => "h~" ++ showPath p ++ "~" ++ showKind k

def parseOptMeta (s : String) : Option (Option Meta) :=
  if s = "-" then some none else (parseMeta s).map some

def showOptMeta : Option Meta → String
  | none => "-"
  | some m => showMeta m

def parseReport (s : String) : Option Report := do
  let [e, m] := s.splitOn "@" | none
  pure ⟨← parseEvent e, ← parseOptMeta m⟩

def showReport (r : Report) : String := showEvent r.event ++ "@" ++ showOptMeta r.stat

def parseWrote (s : String) : Option Wrote :=
  match s.splitOn "." with
  | ["s", c] => do pure (.saved (← c.toNat?))
  | ["e", k, b, c, st, o, n] =>
    do pure (.edited (← k.toNat?) (← b.toNat?) (← c.toNat?) ⟨← st.toNat?, ← o.toNat?, ← n.toNat?⟩)
  | ["p", k, b] => do pure (.stopped (← k.toNat?) (← b.toNat?))
  | _ => none

def showWrote : Wrote → String
  | .saved c => "s." ++ toString c
  | .edited k b c e => "e." ++ toString k ++ "." ++ toString b ++ "." ++ toString c ++ "." ++
      toString e.start ++ "." ++ toString e.oldLen ++ "." ++ toString e.newLen
  | .stopped k b => "p." ++ toString k ++ "." ++ toString b

def parseWritten (s : String) : Option (Option Written) :=
  if s = "-" then some none
  else do
    let [p, w, t] := s.splitOn "~" | none
    pure (some ⟨← parsePath p, ← parseWrote w, ← t.toNat?⟩)

def showWritten : Option Written → String
  | none => "-"
  | some w => showPath w.path ++ "~" ++ showWrote w.what ++ "~" ++ toString w.since

def parseMsg (s : String) : Option Msg :=
  match s.splitOn " " with
  | ["S", t, u] => do pure (.startup (← parseList parseTableEntry t) (← parseList parsePath u))
  | ["B", rs, r, u, l] =>
    do pure (.batch (← parseList parseReport rs) (← parseList parsePath r) (← parseList parsePath u)
      (← parseList parsePath l))
  | ["O", rs, w] => do pure (.own (← parseList parseReport rs) (← parseWritten w))
  | ["T"] => some .tick
  | ["L"] => some .rootLost
  | _ => none

def showMsg : Msg → String
  | .startup t u => "S " ++ showList showTableEntry t ++ " " ++ showList showPath u
  | .batch rs r u l => "B " ++ showList showReport rs ++ " " ++ showList showPath r ++ " " ++
      showList showPath u ++ " " ++ showList showPath l
  | .own rs w => "O " ++ showList showReport rs ++ " " ++ showWritten w
  | .tick => "T"
  | .rootLost => "L"

def parseStep (s : String) : Option Step := do
  let [m, v, n] := s.splitOn " | " | none
  pure ⟨← parseMsg m, ← parseList parseDiskEntry v, ← n.toNat?⟩

def showStep (s : Step) : String :=
  showMsg s.msg ++ " | " ++ showList showDiskEntry s.view ++ " | " ++ toString s.now

def showHistory (steps : List Step) : String := String.intercalate " ; " (steps.map showStep)

def showOptNat : Option Nat → String
  | none => "-"
  | some n => toString n

def showKnown (e : Nat × Known) : String :=
  toString e.1 ++ "=" ++ showOptMeta e.2.stat ++ "=" ++ toString e.2.content ++ "=" ++
    toString e.2.since ++ "=" ++ showBool e.2.borrowed

def showOptPath : Option Path → String
  | none => "-"
  | some p => showPath p

def showLinks (ls : List (Link × Option Path)) : String :=
  if ls.isEmpty then "-"
  else String.intercalate "+" (ls.map (fun l => showPath l.1 ++ ">" ++ showOptPath l.2))

def showRow (r : FileRow) : String :=
  showPath r.path ++ "=" ++ showOptNat r.content ++ "=" ++ showBool r.stale ++ "=" ++ showLinks r.links

def showWrite : Write → String
  | .put r => "put=" ++ showRow r
  | .stale p b => "stale=" ++ showPath p ++ "=" ++ showBool b
  | .link p n t => "link=" ++ showPath p ++ "=" ++ toString n ++ "=" ++ showOptPath t
  | .drop p => "drop=" ++ showPath p

def showStatus : AnthologyAgenda.Status → String
  | .open_ => "o"
  | .done => "d"
  | .cancelled => "c"

def showTask (p : Path) (t : Task) : String :=
  (if t.loc.path = toyPathId p then "" else "WRONGPATH") ++
    toString t.loc.offset ++ "." ++ showStatus t.status ++ "." ++ toString t.text

def showTasks (p : Path) (ts : List Task) : String :=
  if ts.isEmpty then "-" else String.intercalate "+" (ts.map (showTask p))

def showChange : Change → String
  | .external p ts => "x~" ++ showPath p ++ "~" ++ showTasks p ts
  | .ours p ts k e => "o~" ++ showPath p ++ "~" ++ showTasks p ts ++ "~" ++ toString k ++ "~" ++
      toString e.start ++ "." ++ toString e.oldLen ++ "." ++ toString e.newLen
  | .failed p k => "f~" ++ showPath p ++ "~" ++ toString k

def byIno (m : Memory) : Memory := m.mergeSort (fun x y => decide (x.1 ≤ y.1))

def showOut (o : Out) : String :=
  String.intercalate " | "
    [showList showTableEntry o.index.table,
     showList (fun f => showPath f.1 ++ "=" ++ toString f.2) o.index.folders,
     showList showPath o.index.unreadable,
     showList showKnown (byIno o.index.memory),
     showList showRow o.index.rows,
     showList showPath o.reads,
     showList showWrite o.writes,
     showList showChange o.agenda]

def runHistory (steps : List Step) : List String :=
  (steps.foldl (fun (acc : Index × List String) s =>
    let out := stepWith correct toy acc.1 s
    (out.index, acc.2 ++ [showOut out])) (Index.empty, [])).2

def scenarios : List (List Step) :=
  [mixed ++ [tick mixedDisk 40],
   [scan readA 10, tick editedA 20],
   [scan readA 10, scan [([a], file 1 1 twoTasks)] 20],
   [scan tickA 10, tick sameTickA 20],
   missedEdit ++ [tick editedA 30],
   lowerThenUpper ++ [addUpper],
   upperThenLower ++ [addLower],
   [scan spellingsBoth 10],
   [scan spellingsBoth.reverse 10],
   [scan vault 10, ⟨.startup (stats mixedDisk).reverse [], mixedDisk, 30⟩],
   [scan vault 10, halfSeen],
   [scan (linkedPair ++ hiddenNote) 10],
   [scan withGitignore 10, scan withGitignore 20],
   [scan withGitignoreOnline 10],
   [scan gitHoldsC 10],
   [scan visibleNote 10, tick gitHoldsC 20],
   [scan readA 10, scan evictedA 20],
   [scan sharpAbsent 10], [scan sharpShown 10], [scan lookalikeBeside 20],
   [scan lookalikeAbsent 10, event (.created [lookalike] .file) lookalikeBeside 20],
   [scan toHiddenNote 10], [scan toAttachment 10], [scan onlyLower 10, addUpper],
   linkedReplacement, [scan twoNotes 10, scan bothReplaced 30], replacedThenMoved,
   replaced ++ thenMoved,
   [scan readA 10, event (.renamed [a] [b] .file false) evictedB 20],
   [scan readA 10] ++ throughAttachment,
   tempSeen ++ [tempOverA, tempEvicted],
   tempSeen ++ [tempOverA, tick [([a], file 5 11 twoTasks 25)] 40],
   [scan readA 10, scan oldBesideNew 20],
   [scan readAB 10, movedOverNote],
   [scan readAB 10, scan movedOntoA 20],
   [scan inFolder 10, lockedBatch],
   [scan inFolder 10, lockedBatch, late [] inFolder inFolder 30 [[d]]],
   [scan readA 10, tick [] 20],
   [scan linked1 10, ⟨.own bothChanged (some wroteA), linked2, 14⟩],
   [scan linked1 10, ⟨.own bothChanged (some wroteA), [], 14⟩, tick linked2 20],
   [scan readA 10, ⟨.rootLost, readA, 20⟩],
   [scan readAB 10], [late [.created [a] .file] readA evictedA 10],
   [scan linked1 10],
   untilBusyStep ++ [busyStep],
   [scan vault 10, saveB],
   vaultLocked ++ [⟨.startup (stats vault).reverse [[d]], vault, 20⟩],
   [scan readA 10, ⟨.startup (stats readA) [], readA, 20⟩],
   [scan readA 10, event (.changed [a] .file) editedA 20],
   [scan readA 10, event (.changed [a] .file) touchedA 20],
   [scan heldAndB 10, saveA, tick [] 30, undoA],
   [scan heldA 10, stoppedOn shiftedA shifted],
   [scan heldA 10, absorbed],
   [scan heldA 10, { stoppedOn brokenA notText with view := [] }],
   [scan readA 10, event (.removed [a] .file) [] 20],
   [scan (readA ++ inFolder) 10, lockedBatch, relocation],
   lockedTick ++ [reopened],
   wroteTwiceInOneTick,
   [⟨.startup (stats readA) [], swappedA, 10⟩, tick readA 20],
   [scan tickA 10, ⟨.startup (stats tickA) [], [], 20⟩, tick sameTickA 30],
   [scan folderTick 10, ⟨.batch [] [[D]] [] [], folderSameTick, 20⟩],
   [scan readA 10, ⟨.startup (stats keptMtimeA) [], keptMtimeA, 20⟩],
   [scan evictedA 10],
   [scan readA 10, late [.removed [a] .file] [] recreatedA 20],
   [⟨.startup [] [], readA, 10⟩, tick [] 30],
   [⟨.startup (stats readA) [], [], 10⟩, event (.removed [a] .file) [] 20],
   [scan readA 10, late [.changed [a] .file] touchedA recreatedA 20, tick recreatedA 30],
   [scan readA 10, scan replacedA 20],
   overB movedOverB, overB [],
   renamedThenRecreated ++ [tick newBesideRenamed 40],
   tempSeen ++ [tempOverA, replacedAgain, thenEvicted],
   [scan inFolder 10], [scan emptyFolder 10], [scan onlyE 10, scan folderE 20, scan relisted 30],
   [scan tickA 10, event (.changed [a] .file) sameTickA 20],
   [scan draftsIgnored 10], [scan draftsBeside 10], [scan hiddenInside 10], [scan deepTree 10],
   [scan readA 10, scan turnedSymlink 20]]

def runLine (line : String) : Option (List String) := do
  let steps ← (line.splitOn " ; ").mapM parseStep
  pure (runHistory steps)

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let line := line.trimAsciiEnd.toString
  match runLine line with
  | some outs => for o in outs do stdout.putStrLn o
  | none => stdout.putStrLn ("BAD " ++ line)
  stdout.putStrLn "end"
  stdout.flush
  loop stdin stdout

structure Tally where
  instances : Nat := 0
  held : Nat := 0
  failed : Nat := 0
  first : Option (List Step) := none

def Tally.add (t : Tally) (steps : List Step) (cs : List Bounded.Check) : Tally :=
  let bad := cs.filter (fun x => !x.holds)
  { instances := t.instances + cs.length
    held := t.held + (cs.filter (·.hyp)).length
    failed := t.failed + bad.length
    first := if bad.isEmpty then t.first
      else match t.first with
        | some f => if steps.length < f.length then some steps else some f
        | none => some steps }

partial def visit (depth : Nat) (x : Bounded.Case) (f : Bounded.Case → IO Bool) : IO Bool := do
  if !x.steps.isEmpty then
    if ← f x then return true
  if x.steps.length < depth then
    for y in Bounded.moves' x.world (Bounded.nowAt x.steps.length) do
      if ← visit depth ⟨x.steps ++ [y.1], y.2⟩ f then return true
  return false

def visitAll (f : Bounded.Case → IO Bool) : IO Bool := do
  if ← Bounded.worlds.anyM (fun w => visit 2 ⟨[], w⟩ f) then return true
  Bounded.scannedFirst.anyM (fun w =>
    let (s, w') := Bounded.launch w
    visit 3 ⟨[s], w'⟩ f)

structure Found where
  count : Nat
  tallies : Array Tally
  caught : Array Bounded.Caught

instance : Inhabited Found := ⟨⟨0, #[], #[]⟩⟩

partial def explore (depth least : Nat) (statements : Array (String × (Bounded.Case → List Bounded.Check)))
    (x : Bounded.Case) (acc : Found) : Found :=
  let acc := if x.steps.length < least then acc
    else ⟨acc.count + 1, (acc.tallies.zip statements).map (fun (t, st) => t.add x.steps (st.2 x)),
      acc.caught ++ (Bounded.arrivalCandidates correct [x]).toArray⟩
  if x.steps.length < depth then
    (Bounded.moves' x.world (Bounded.nowAt x.steps.length)).foldl
      (fun acc y => explore depth least statements ⟨x.steps ++ [y.1], y.2⟩ acc) acc
  else acc

def Tally.merge (t u : Tally) : Tally :=
  { instances := t.instances + u.instances, held := t.held + u.held, failed := t.failed + u.failed
    first := match t.first, u.first with
      | some f, some g => if g.length < f.length then some g else some f
      | some f, none => some f
      | none, g => g }

def bounded : IO UInt32 := do
  let statements := (Bounded.statements correct).toArray
  let empty : Found := ⟨0, statements.map (fun _ => {}), #[]⟩
  let short := Bounded.worlds.flatMap (fun w => (Bounded.moves' w (Bounded.nowAt 0)).map (fun (s, w') =>
    Task.spawn (fun _ => explore 2 1 statements ⟨[s], w'⟩ empty)))
  let long := Bounded.scannedFirst.flatMap (fun w =>
    let (s, w') := Bounded.launch w
    (Bounded.moves' w' (Bounded.nowAt 1)).map (fun (s2, w2) =>
      Task.spawn (fun _ => explore 3 3 statements ⟨[s, s2], w2⟩ empty)))
  let tasks := short ++ long
  let found := tasks.map Task.get
  let count := (found.map (·.count)).sum
  let tallies := found.foldl (fun acc f => (acc.zip f.tallies).map (fun (t, u) => t.merge u)) empty.tallies
  let mut status : UInt32 := 0
  IO.println s!"every history of 1 or 2 steps from {Bounded.worlds.length} starting vaults, and of 3 steps after a launch scan of {Bounded.scannedFirst.length} of them: {count}"
  for (t, st) in tallies.zip statements do
    IO.println s!"{st.1}: {t.instances} instances, hypotheses held in {t.held}, {t.failed} failed"
    if let some f := t.first then
      status := 1
      IO.println s!"  smallest counterexample: {showHistory f}"
  let cs := (found.flatMap (·.caught.toList))
  IO.println s!"arrival_order_free: {cs.length} caught-up histories without online-only files compared pairwise"
  if let some (x, y) := Bounded.arrivalClash cs then
    status := 1
    IO.println s!"  counterexample: {showHistory x.steps}\n  against: {showHistory y.steps}"
  return status

def caughtWrong (name : String) (cfg : Config) : IO (Option (List Step)) := do
  if name = "arrival_order_free" then
    let caught ← IO.mkRef (#[] : Array Bounded.Caught)
    let _ ← visitAll (fun x => do
      caught.modify (· ++ (Bounded.arrivalCandidates cfg [x]).toArray)
      return false)
    return (Bounded.arrivalClash (← caught.get).toList).map (·.1.steps)
  let some st := (Bounded.statements cfg).find? (·.1 == name) | return none
  let found ← IO.mkRef none
  let _ ← visitAll (fun x => do
    if (st.2 x).any (fun c => !c.holds) then
      found.set (some x.steps)
      return true
    return false)
  found.get

def boundedWrong : IO UInt32 := do
  let mut status : UInt32 := 0
  for k in Bounded.knownMisses do
    if !Bounded.wrongs.contains (k.name, k.cfg) then
      status := 1
      IO.println s!"{k.name} {repr k.cfg} is allowed to escape but is not a wrong model of the bounded check"
  for (name, cfg) in Bounded.wrongs do
    match ← caughtWrong name cfg, Bounded.knownMiss name cfg with
    | some f, none => IO.println s!"{name} caught {repr cfg}: {showHistory f}"
    | some f, some k =>
      status := 1
      IO.println s!"{name} caught {repr cfg}, which is allowed to escape as {k.theorem_}: remove it from Bounded.knownMisses: {showHistory f}"
    | none, some k => IO.println s!"{name} missed {repr cfg}, allowed: {k.theorem_} refutes it"
    | none, none =>
      status := 1
      IO.println s!"{name} missed {repr cfg}"
  return status

def main (args : List String) : IO UInt32 := do
  match args with
  | ["scenarios"] => do
    for s in scenarios do IO.println (showHistory s)
    return 0
  | ["bounded"] => bounded
  | ["bounded-wrong"] => boundedWrong
  | _ => do
    loop (← IO.getStdin) (← IO.getStdout)
    return 0
