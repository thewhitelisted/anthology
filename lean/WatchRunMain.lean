import AnthologyWatch.RunModel

open AnthologyWatch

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

def sorted (l : List String) : List String := l.mergeSort (fun a b => !(decide (b < a)))

def parseMeta (s : String) : Option Meta := do
  let [i, k, st, ct] := s.splitOn ":" | none
  pure ⟨← i.toNat?, ← parseKind k, ← st.toNat?, ← ct.toNat?⟩

def showMeta (m : Meta) : String :=
  toString m.ino ++ ":" ++ showKind m.kind ++ ":" ++ toString m.stamp ++ ":" ++ toString m.cstamp

def parseEntry (s : String) : Option (Path × Meta) := do
  let [p, i, k, st, ct] := s.splitOn ":" | none
  pure (← parsePath p, ⟨← i.toNat?, ← parseKind k, ← st.toNat?, ← ct.toNat?⟩)

def showEntry (e : Path × Meta) : String := showPath e.1 ++ ":" ++ showMeta e.2

def parsePair (s : String) : Option (Nat × Nat) := do
  let [i, n] := s.splitOn ">" | none
  pure (← i.toNat?, ← n.toNat?)

def parseLocated (s : String) : Option (Nat × Path) := do
  let [i, p] := s.splitOn ">" | none
  pure (← i.toNat?, ← parsePath p)

def parseLook (s : String) : Option Lookup :=
  if s = "off" then some none
  else (parseList parseLocated s).map (fun tbl => some (fun i => (tbl.find? (·.1 == i)).map (·.2)))

def parseWrite (s : String) : Option (Path × Meta) := do
  let [p, m] := s.splitOn "=" | none
  pure (← parsePath p, ← parseMeta m)

def parseOp : List String → Option DiskOp
  | ["create", p, m] => do pure (.create (← parsePath p) (← parseMeta m))
  | ["write", i, c, k] => do pure (.write (← i.toNat?) (c == "1") (← k.toNat?))
  | ["chmod", p, k] => do pure (.chmod (← parsePath p) (← k.toNat?))
  | ["flip", p, k] => do pure (.flip (← parsePath p) (← k.toNat?))
  | ["remove", p, k] => do pure (.remove (← parsePath p) (← k.toNat?))
  | ["link", s, d, k] => do pure (.link (← parsePath s) (← parsePath d) (← k.toNat?))
  | ["linkOut", s, k] => do pure (.linkOut (← parsePath s) (← k.toNat?))
  | ["linkIn", d, m, k] => do pure (.linkIn (← parsePath d) (← parseMeta m) (← k.toNat?))
  | ["move", s, d, k] => do pure (.move (← parsePath s) (← parsePath d) (← k.toNat?))
  | ["moveOut", p, k] => do pure (.moveOut (← parsePath p) (← k.toNat?))
  | ["moveIn", d, t, k] => do pure (.moveIn (← parsePath d) (← parseList parseEntry t) (← k.toNat?))
  | ["swap", a, b, k] => do pure (.swap (← parsePath a) (← parsePath b) (← k.toNat?))
  | ["touchRoot"] => some .touchRoot
  | ["unseen", i, n, k] => do pure (.unseen (← i.toNat?) (← n.toNat?) (← k.toNat?))
  | _ => none

def parseOwn : List String → Option Own
  | ["wrote", p, m] => do pure (.wrote (← parsePath p) (← parseMeta m))
  | ["renamed", s, d] => do pure (.renamed (← parsePath s) (← parsePath d))
  | ["removed", p] => do pure (.removed (← parsePath p))
  | ["all", ws] => do pure (.wroteAll (← parseList parseWrite ws))
  | _ => none

def parseMoment (s : String) : Option Moment :=
  match s.splitOn " " with
  | "c" :: look :: op => do pure (.change (← parseOp op) (← parseLook look) ⟨[], []⟩)
  | "o" :: look :: k :: op => do
    let k ← k.toNat?
    pure (.own (← parseOwn op) (fun _ => k) (← parseLook look) ⟨[], []⟩)
  | ["h", t, r] => do pure (.handle ⟨← parseList parsePath t, ← parseList parsePath r⟩)
  | _ => none

def applied (d : World) : Moment → Bool
  | .change op _ _ => (applyOp op d).isSome
  | .own op c _ _ => (applyOwn op d.fs.entries c).isSome
  | .handle _ => true

def reportsOf (d : World) : Moment → List Path
  | .change op _ _ => if (applyOp op d).isSome then fsReports op d.fs.entries else []
  | .own op c _ _ => if (applyOwn op d.fs.entries c).isSome then ownReports c op d.fs.entries else []
  | .handle _ => []

def showState (inos : List Nat) (s : WatchState) (d : World) (reports : List Path) (ok : Bool) : String :=
  " # ".intercalate
    [showList id (sorted (d.fs.entries.map showEntry)),
     showList id ((inos.filter (fun i => d.outside i > 0)).map (fun i => toString i ++ ">" ++ toString (d.outside i))),
     showList id (sorted (dedup reports |>.map showPath)),
     showList id (sorted (s.table.map showEntry)),
     showList toString ((dedupNat s.doubted).mergeSort (fun a b => decide (a ≤ b))),
     if ok then "1" else "0"]

def runLine (line : String) : Option String := do
  let [disk, out, inos, look, ms] := line.splitOn " | " | none
  let disk ← parseList parseEntry disk
  let look ← parseLook look
  let out ← parseList parsePair out
  let inos ← parseList String.toNat? inos
  let ms ← if ms = "-" then some [] else (ms.splitOn " ; ").mapM parseMoment
  let d0 : World := ⟨⟨disk, look, id⟩, fun i => ((out.find? (·.1 == i)).map (·.2)).getD 0⟩
  let s0 := settle ⟨[], []⟩ d0 wholeVault
  let step (acc : (WatchState × World) × List String) (m : Moment) :=
    let (s, d) := acc.1
    let next := stepWith settle record (s, d) m
    (next, acc.2 ++ [showState inos next.1 next.2 (reportsOf d m) (applied d m)])
  let (_, shown) := ms.foldl step ((s0, d0), [showState inos s0 d0 [] true])
  pure (" ; ".intercalate shown)

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let line := line.trimAsciiEnd.toString
  stdout.putStrLn ((runLine line).getD ("BAD " ++ line))
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
