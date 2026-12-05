import StrataAgenda.Model

open Strata StrataAgenda

def parseDate (s : String) : Option Date :=
  match s.splitOn "-" with
  | [y, m, d] => do pure ⟨← y.toInt?, ← m.toInt?, ← d.toInt?⟩
  | _ => none

def parseOptDate (s : String) : Option (Option Date) :=
  if s = "-" then some none else (parseDate s).map some

def parseStatus : String → Option Status
  | "o" => some .open_
  | "d" => some .done
  | "c" => some .cancelled
  | _ => none

def parsePriority : String → Option Priority
  | "h" => some .high
  | "m" => some .med
  | "n" => some .none_
  | "l" => some .low
  | _ => none

def parseFlag : String → Option Bool
  | "1" => some true
  | "0" => some false
  | _ => none

def parseTask (s : String) : Option Task := do
  let [path, offset, status, prio, sched, due, flag] := s.splitOn ":" | none
  pure ⟨⟨← path.toNat?, ← offset.toNat?⟩, ← parseStatus status, ← parsePriority prio,
    ← parseOptDate sched, ← parseOptDate due, none, ← parseFlag flag⟩

def showLoc (t : Task) : String := toString t.loc.path ++ ":" ++ toString t.loc.offset

def showSection (tag : String) (ts : List Task) : String :=
  tag ++ " " ++ (if ts.isEmpty then "-" else String.intercalate "," (ts.map showLoc))

def runAgenda (args : List String) : Option String := do
  let today :: rest := args | none
  let today ← parseDate today
  let tasks ← rest.mapM parseTask
  if !nodupLocs tasks then none
  let a := agenda tasks today
  pure (String.intercalate " "
    [showSection "O" a.overdue, showSection "T" a.today, showSection "U" a.upcoming,
      showSection "I" a.inbox, "F " ++ toString a.inboxFlagged])

def runLine (line : String) : String :=
  let words := (line.splitOn " ").filter (· ≠ "")
  let result := match words with
    | "G" :: args => runAgenda args
    | _ => none
  result.getD ("BAD " ++ line)

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  stdout.putStrLn (runLine line.trimAsciiEnd.toString)
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
