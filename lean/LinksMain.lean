import AnthologyLinks.Model
import Std.Data.HashMap

open AnthologyLinks

structure Tables where
  spans : Std.HashMap Bytes (List LinkSpan) := {}
  names : Std.HashMap Name (Name × Name) := {}

structure State where
  tables : Tables := {}
  caseSensitive : Bool := false
  change : Change := ⟨[], [], [], []⟩
  renamed : Result := ⟨[], [], [], []⟩

def isAscii (n : Name) : Bool := n.all (· < 128)

def Tables.keys (t : Tables) (n : Name) : Name × Name :=
  match t.names[n]? with
  | some k => k
  | none => if isAscii n then (n, n.map lowerAscii) else panic! s!"no key for {n}"

def Tables.scan (t : Tables) : Scan := fun text =>
  match t.spans[text]? with
  | some spans => spans
  | none =>
    if ByteArray.validateUTF8 ⟨text.toArray⟩ then panic! s!"no spans for {text}" else []

def State.volume (s : State) : Volume :=
  ⟨s.caseSensitive, fun n => (s.tables.keys n).1, fun n => (s.tables.keys n).2⟩

def parseHex (s : String) : Option Bytes :=
  let rec go : List Char → Option Bytes
    | [] => some []
    | [_] => none
    | h :: l :: rest => do
      let x ← hexValue h.val.toUInt8
      let y ← hexValue l.val.toUInt8
      pure ((x * 16 + y) :: (← go rest))
  go s.toList

def showHex (bs : Bytes) : String :=
  String.ofList (bs.flatMap (fun b =>
    [Char.ofNat (hexDigit (b / 16)).toNat, Char.ofNat (hexDigit (b % 16)).toNat]))

def parseText (s : String) : Option Bytes := do
  let 'x' :: rest := s.toList | none
  parseHex (String.ofList rest)

def showText (bs : Bytes) : String := "x" ++ showHex bs

def parsePath (s : String) : Option Path := (s.splitOn "/").mapM parseHex

def showPath (p : Path) : String := String.intercalate "/" (p.map showHex)

def parseList {α : Type} (f : String → Option α) (s : String) : Option (List α) :=
  if s = "-" then some [] else (s.splitOn ",").mapM f

def showList {α : Type} (f : α → String) (l : List α) : String :=
  if l.isEmpty then "-" else String.intercalate "," (l.map f)

def showOption {α : Type} (f : α → String) : Option α → String
  | some a => f a
  | none => "none"

def parseMove (s : String) : Option Move := do
  let [old, new] := s.splitOn ">" | none
  pure ⟨← parsePath old, ← parsePath new⟩

def showMove (m : Move) : String := showPath m.old ++ ">" ++ showPath m.new

def parseBool : String → Option Bool
  | "0" => some false
  | "1" => some true
  | _ => none

def parseSpan (s : String) : Option LinkSpan := do
  let [start, stop, angle] := s.splitOn ":" | none
  pure ⟨← start.toNat?, ← stop.toNat?, ← parseBool angle⟩

def parseLocation (s : String) : Option Location := do
  let [above, p] := s.splitOn ":" | none
  pure ⟨← above.toNat?, ← parsePath p⟩

def showLocation (l : Location) : String := toString l.above ++ ":" ++ showPath l.path

def parseNote (s : String) : Option Note := do
  let [p, text, state, online] := s.splitOn ":" | none
  let text ← parseText text
  let indexed ← match state with
    | "none" => some none
    | "outdated" => some (some (text ++ [0]))
    | "current" => some (some text)
    | _ => none
  pure ⟨← parsePath p, text, indexed, ← parseBool online⟩

def showNote (n : Note) : String :=
  let state := match n.indexed with
    | none => "none"
    | some t => if t == n.text then "current" else "outdated"
  String.intercalate ":" [showPath n.path, showText n.text, state, if n.onlineOnly then "1" else "0"]

def showSkip : Skip → String
  | .contentChanged => "contentChanged"
  | .linksWouldChange => "linksWouldChange"
  | .noteMissing => "noteMissing"
  | .onlineOnly => "onlineOnly"

def showSkipped (e : Path × Skip) : String := showPath e.1 ++ ":" ++ showSkip e.2

def showEdit (e : Edit) : String :=
  String.intercalate ":" [showPath e.old, showPath e.new, showText e.was, showText e.wrote]

def showStray (s : Stray) : String :=
  String.intercalate ":" [showPath s.note, showText s.target, showOption showPath s.withoutRename]

def showOutcome : Outcome → String
  | .unchanged => "unchanged"
  | .rewritten text => "rewritten " ++ showText text
  | .skipped why => "skipped " ++ showSkip why

def showDest (d : Dest) : String := (if d.angle then "1" else "0") ++ showText d.raw

def fields (l : List String) : String := String.intercalate " " l

def runLine (s : State) (line : String) : Option (State × String) := do
  let v := s.volume
  let scan := s.tables.scan
  let c := s.change
  match line.splitOn " " with
  | ["spans", text, spans] =>
    let spans ← parseList parseSpan spans
    let tables := { s.tables with spans := s.tables.spans.insert (← parseText text) spans }
    pure ({ s with tables }, "ok")
  | ["name", name, nfc, folded] =>
    let keys := (← parseHex nfc, ← parseHex folded)
    let tables := { s.tables with names := s.tables.names.insert (← parseHex name) keys }
    pure ({ s with tables }, "ok")
  | ["change", sensitive, before, after, moves, folders] =>
    let change := ⟨← parseList parsePath before, ← parseList parsePath after,
      ← parseList parseMove moves, ← parseList parseMove folders⟩
    pure ({ s with caseSensitive := ← parseBool sensitive, change }, "ok")
  | ["locate", src, raw] =>
    pure (s, showOption showLocation (locate (← parsePath src) (← parseText raw)))
  | ["resolve", src, raw] =>
    let src ← parsePath src
    let raw ← parseText raw
    pure (s, fields [showOption showPath (resolve v c.before src raw),
      showOption showPath (resolve v c.after src raw)])
  | ["write", src, l] =>
    pure (s, showText (writeTarget (← parsePath src) (← parseLocation l)))
  | ["paths", p] =>
    let p ← parsePath p
    pure (s, fields [showPath (c.move p), showOption showPath (c.follow p),
      showPath (undoPath v c p)])
  | ["folder", files, old, new] =>
    let r := renameFolder (← parseList parsePath files) (← parsePath old) (← parsePath new)
    pure (s, fields [showList showPath r.after, showList showMove r.moves,
      showList showMove r.folders])
  | ["dest", src, angle, raw] =>
    pure (s, showDest (rewriteDest v c (← parsePath src) ⟨← parseBool angle, ← parseText raw⟩))
  | ["note", n] =>
    pure (s, showOutcome (plan scan v c (← parseNote n)))
  | ["vault", notes] =>
    let renamed := rewriteVault scan v c (← parseList parseNote notes)
    pure ({ s with renamed }, fields [showList showNote renamed.notes,
      showList showSkipped renamed.skipped, showList showEdit renamed.edits,
      showList showStray renamed.strays])
  | ["undo", files, visible, visible', notes] =>
    let undone := undo scan v c s.renamed.edits s.renamed.strays (← parseList parsePath files)
      (← parseList parsePath visible) (← parseList parsePath visible') (← parseList parseNote notes)
    pure (s, showOption (fun (u : Undone) => fields [showList showPath u.files,
      showList showNote u.notes, showList showSkipped u.skipped, showList showPath u.broken]) undone)
  | ["backlinks", notes, dst] =>
    let found := backlinks scan v c.before (← parseList parseNote notes) (← parsePath dst)
    pure (s, showList (fun (l : Path × Nat) => showPath l.1 ++ ":" ++ toString l.2) found)
  | _ => none

partial def loop (stdin stdout : IO.FS.Stream) (s : State) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let line := line.trimAsciiEnd.toString
  match runLine s line with
  | some (s, out) =>
    stdout.putStrLn out
    loop stdin stdout s
  | none =>
    stdout.putStrLn ("BAD " ++ line)
    loop stdin stdout s

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout) {}
