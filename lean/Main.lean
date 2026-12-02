import StrataModel

open Strata

def pad (width : Nat) (n : Int) : String :=
  let s := toString n.natAbs
  String.ofList (List.replicate (width - s.length) '0') ++ s

def showDate (date : Date) : String :=
  pad 4 date.y ++ "-" ++ pad 2 date.m ++ "-" ++ pad 2 date.d

def parseDate (s : String) : Option Date :=
  match s.splitOn "-" with
  | [y, m, d] => do pure ⟨← y.toInt?, ← m.toInt?, ← d.toInt?⟩
  | _ => none

def parseOptDate (s : String) : Option (Option Date) :=
  if s = "-" then some none else (parseDate s).map some

def parseUnit : String → Option TimeUnit
  | "d" => some .day
  | "w" => some .week
  | "m" => some .month
  | "y" => some .year
  | _ => none

def showOpt : Option Date → String
  | some date => showDate date
  | none => "-"

def inRange : Option Date → Bool
  | some date => 0 ≤ date.y ∧ date.y ≤ 9999
  | none => true

def runAdvance (args : List String) : Option String := do
  let [kind, count, unit, sched, due, today] := args | none
  let iv : Interval := ⟨← count.toInt?, ← parseUnit unit⟩
  let rule ← match kind with
    | "every" => some (Rule.every iv)
    | "after" => some (Rule.after iv)
    | _ => none
  let result := advance ⟨← parseOptDate sched, ← parseOptDate due⟩ rule (← parseDate today)
  if inRange result.sched && inRange result.due then
    pure (showOpt result.sched ++ " " ++ showOpt result.due)
  else
    pure "ERR"

def parseState : String → Option TaskState
  | "o" => some .open_
  | "d" => some .done
  | "c" => some .cancelled
  | _ => none

def parseTask (s : String) : Option Task := do
  let [state, sched, due] := s.splitOn "," | none
  pure ⟨← parseState state, ← parseOptDate sched, ← parseOptDate due⟩

def runAgenda (args : List String) : Option String := do
  let today :: rest := args | none
  let today ← parseDate today
  let tasks ← rest.mapM parseTask
  let a := agenda tasks today
  let labels := (List.range tasks.length).map fun i =>
    let marks :=
      (if a.overdue.contains i then ["O"] else []) ++
      (a.today.filter (·.1 == i)).map (fun e => "T" ++ toString e.2) ++
      (a.upcoming.filter (·.1 == i)).map (fun e => "U" ++ showDate e.2) ++
      (if a.inbox.contains i then ["I"] else [])
    if marks.isEmpty then "-" else String.intercalate "+" marks
  pure (String.intercalate " " labels)

def runLine (line : String) : String :=
  let words := (line.splitOn " ").filter (· ≠ "")
  let result := match words with
    | "A" :: args => runAdvance args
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
