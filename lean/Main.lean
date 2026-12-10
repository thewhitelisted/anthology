import AnthologyModel

open Anthology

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

def runLine (line : String) : String :=
  let words := (line.splitOn " ").filter (· ≠ "")
  let result := match words with
    | "A" :: args => runAdvance args
    | _ => none
  result.getD ("BAD " ++ line)

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  stdout.putStrLn (runLine line.trimAsciiEnd.toString)
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
