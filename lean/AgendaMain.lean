import AnthologyAgenda.Model

open Anthology AnthologyAgenda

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

def parseUnit : Char → Option TimeUnit
  | 'd' => some .day
  | 'w' => some .week
  | 'm' => some .month
  | 'y' => some .year
  | _ => none

def parseRule (s : String) : Option (Option Rule) :=
  if s = "-" then some none
  else match s.toList with
    | k :: rest =>
      match rest.reverse with
      | u :: countRev => do
        let iv : Interval := ⟨← (String.ofList countRev.reverse).toInt?, ← parseUnit u⟩
        match k with
        | 'e' => some (some (.every iv))
        | 'a' => some (some (.after iv))
        | _ => none
      | [] => none
    | [] => none

def parseTask (s : String) : Option Task := do
  let [path, offset, status, prio, sched, due, rule, invalid, pastMax, text] := s.splitOn ":" | none
  pure ⟨⟨← path.toNat?, ← offset.toNat?⟩, ← parseStatus status, ← parsePriority prio,
    ← parseOptDate sched, ← parseOptDate due, ← parseRule rule, ← invalid.toNat?,
    ← parseFlag pastMax, ← text.toNat?⟩

def showDate (d : Date) : String := s!"{d.y}-{d.m}-{d.d}"

def showOptDate : Option Date → String
  | some d => showDate d
  | none => "-"

def showStatus : Status → String
  | .open_ => "o"
  | .done => "d"
  | .cancelled => "c"

def showPriority : Priority → String
  | .high => "h"
  | .med => "m"
  | .none_ => "n"
  | .low => "l"

def showUnit : TimeUnit → String
  | .day => "d"
  | .week => "w"
  | .month => "m"
  | .year => "y"

def showRule : Option Rule → String
  | none => "-"
  | some (.every iv) => s!"e{iv.count}{showUnit iv.unit}"
  | some (.after iv) => s!"a{iv.count}{showUnit iv.unit}"

def showLoc (l : Loc) : String := toString l.path ++ ":" ++ toString l.offset

def showTask (t : Task) : String :=
  String.intercalate ":" [toString t.loc.path, toString t.loc.offset, showStatus t.status,
    showPriority t.prio, showOptDate t.sched, showOptDate t.due, showRule t.rule,
    toString t.invalid, if t.pastMax then "1" else "0", toString t.text]

def showSection (tag : String) (ts : List Task) : String :=
  tag ++ " " ++ (if ts.isEmpty then "-" else String.intercalate "," (ts.map (showLoc ·.loc)))

def daysAgo (today : Date) (t : Task) : String :=
  match t.placement with
  | some p => toString (max 0 (toDays today - toDays p))
  | none => "-"

def showAgenda (a : Agenda) : String :=
  String.intercalate " "
    [showSection "O" a.overdue, showSection "T" a.today, showSection "U" a.upcoming,
      showSection "I" a.inbox,
      s!"F {a.overdueFlagged},{a.todayFlagged},{a.upcomingFlagged},{a.inboxFlagged}"]

def runAgenda (args : List String) : Option String := do
  let today :: rest := args | none
  let today ← parseDate today
  let tasks ← rest.mapM parseTask
  if !nodupLocs tasks then none
  let a := agenda tasks today
  let ago := if a.today.isEmpty then "-" else String.intercalate "," (a.today.map (daysAgo today))
  pure (showAgenda a ++ " A " ++ ago)

def parseAction (s : String) : Option Action :=
  match s.toList with
  | ['x'] => some .done
  | ['n'] => some .deferDay
  | ['c'] => some .cancel
  | ['i'] => some .removeInvalid
  | ['r'] => some .removeRepeat
  | 'd' :: rest => (parseDate (String.ofList rest)).map .defer
  | 'u' :: rest => (parseDate (String.ofList rest)).map .setDue
  | 's' :: rest => do
    let [rule, sched] := (String.ofList rest).splitOn "," | none
    let some rule ← parseRule rule | none
    if sched = "-" then pure (.setRepeat rule none)
    else pure (.setRepeat rule (some (← parseDate sched)))
  | _ => none

def parseLoc (s : String) : Option Loc := do
  let [path, offset] := s.splitOn ":" | none
  pure ⟨← path.toNat?, ← offset.toNat?⟩

def parseOp (s : String) : Option Op :=
  match (s.splitOn " ").filter (· ≠ "") with
  | "F" :: path :: tasks => do pure (.file (← path.toNat?) (← tasks.mapM parseTask))
  | ["D", d] => do pure (.date (← parseDate d))
  | ["A", loc, a] => do pure (.act (← parseLoc loc) (← parseAction a))
  | ["K", k] => do pure (.resolve (← k.toNat?) .fail)
  | "S" :: k :: start :: oldLen :: newLen :: path :: tasks => do
    pure (.resolve (← k.toNat?) (.ok (← path.toNat?) (← tasks.mapM parseTask)
      ⟨← start.toNat?, ← oldLen.toNat?, ← newLen.toNat?⟩))
  | _ => none

def showRefusal : Refusal → String
  | .notOnAgenda => "NotOnAgenda"
  | .repeatPastMax => "RepeatPastMax"
  | .deferPastMax => "DeferPastMax"
  | .noSuchToken => "NoSuchToken"

def opResult (i : Index) : Op → String
  | .act loc a =>
    match i.optimistic {} loc a with
    | .applied _ k => s!"W{k}"
    | .refused r => "R" ++ showRefusal r
  | .resolve k (.ok f _ _) =>
    if ticketPathOk i.pending.tickets k f then "-" else "EWrongPath"
  | _ => "-"

def showIndex (i : Index) : String :=
  showAgenda i.view ++ " # " ++
    String.intercalate " " ((sortBy (fun t => locKey t.loc) i.store).map showTask)

def runIndex (parts : List String) : Option String := do
  let header :: rest := parts | none
  let "R" :: today :: tasks := (header.splitOn " ").filter (· ≠ "") | none
  let today ← parseDate today
  let tasks ← tasks.mapM parseTask
  let ops ← rest.mapM parseOp
  if !wf tasks ops then none
  let (_, outs) := ops.foldl (fun (acc : Index × List String) op =>
    let res := opResult acc.1 op
    let i := acc.1.step {} op
    (i, acc.2 ++ [res ++ " # " ++ showIndex i])) (build {} tasks today, [])
  pure (String.intercalate " | " (showIndex (build {} tasks today) :: outs))

def runLine (line : String) : String :=
  let words := (line.splitOn " ").filter (· ≠ "")
  let result := match words with
    | "G" :: args => runAgenda args
    | "R" :: _ => runIndex (line.splitOn " | ")
    | _ => none
  result.getD ("BAD " ++ line)

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  stdout.putStrLn (runLine line.trimAsciiEnd.toString)
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
