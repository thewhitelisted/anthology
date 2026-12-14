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
  | ["B", rs, r, u] =>
    do pure (.batch (← parseList parseReport rs) (← parseList parsePath r) (← parseList parsePath u))
  | ["O", rs, w] => do pure (.own (← parseList parseReport rs) (← parseWritten w))
  | ["T"] => some .tick
  | ["L"] => some .rootLost
  | _ => none

def showMsg : Msg → String
  | .startup t u => "S " ++ showList showTableEntry t ++ " " ++ showList showPath u
  | .batch rs r u => "B " ++ showList showReport rs ++ " " ++ showList showPath r ++ " " ++
      showList showPath u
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
   [scan folderTick 10, ⟨.batch [] [[D]] [], folderSameTick, 20⟩],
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

def main (args : List String) : IO Unit := do
  match args with
  | ["scenarios"] => for s in scenarios do IO.println (showHistory s)
  | _ => loop (← IO.getStdin) (← IO.getStdout)
