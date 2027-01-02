import AnthologyWriteback

open Anthology AnthologyAgenda AnthologyWriteback AnthologyWriteback.Examples

def hexDigit (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | 9 => '9'
  | 10 => 'a' | 11 => 'b' | 12 => 'c' | 13 => 'd' | 14 => 'e'
  | _ => 'f'

def parseHexDigit : Char → Option Nat
  | '0' => some 0 | '1' => some 1 | '2' => some 2 | '3' => some 3 | '4' => some 4
  | '5' => some 5 | '6' => some 6 | '7' => some 7 | '8' => some 8 | '9' => some 9
  | 'a' => some 10 | 'b' => some 11 | 'c' => some 12 | 'd' => some 13 | 'e' => some 14 | 'f' => some 15
  | 'A' => some 10 | 'B' => some 11 | 'C' => some 12 | 'D' => some 13 | 'E' => some 14 | 'F' => some 15
  | _ => none

def toHex (bs : Bytes) : String :=
  if bs.isEmpty then "-"
  else String.ofList (bs.flatMap (fun x => [hexDigit (x.toNat / 16), hexDigit (x.toNat % 16)]))

def fromHexChars : List Char → Option Bytes
  | [] => some []
  | a :: b :: rest => do
    let hi ← parseHexDigit a
    let lo ← parseHexDigit b
    let tail ← fromHexChars rest
    pure (UInt8.ofNat (hi * 16 + lo) :: tail)
  | [_] => none

def fromHex (s : String) : Option Bytes :=
  if s = "-" then some [] else fromHexChars s.toList

def parseDateStr (s : String) : Option Date :=
  parseDate (b s)

def showDateStr (d : Date) : String :=
  String.ofList ((formatDate d).map (fun x => Char.ofNat x.toNat))

def parseRuleStr (s : String) : Option Rule :=
  match s.toList with
  | 'e' :: rest => (parseInterval (b (String.ofList rest))).map .every
  | 'a' :: rest => (parseInterval (b (String.ofList rest))).map .after
  | _ => none

def parseOptDate (s : String) : Option (Option Date) :=
  if s = "-" then some none else (parseDateStr s).map some

def parseAction (s : String) : Option Action :=
  if s = "done" then some .done
  else if s = "cancel" then some .cancel
  else if s = "deferDay" then some .deferDay
  else if s = "removeInvalid" then some .removeInvalid
  else if s = "removeRepeat" then some .removeRepeat
  else match s.splitOn ":" with
    | ["defer", d] => (parseDateStr d).map .defer
    | ["setRepeat", rule, d] => do pure (.setRepeat (← parseRuleStr rule) (← parseOptDate d))
    | ["setDue", d] => (parseDateStr d).map .setDue
    | _ => none

def showStatus : Status → String
  | .open_ => "o"
  | .done => "d"
  | .cancelled => "c"

def showPrio : Priority → String
  | .high => "h"
  | .med => "m"
  | .low => "l"
  | .none_ => "n"

def showUnit : TimeUnit → String
  | .day => "d"
  | .week => "w"
  | .month => "m"
  | .year => "y"

def showRule : Option Rule → String
  | none => "-"
  | some (.every i) => "e" ++ toString i.count ++ showUnit i.unit
  | some (.after i) => "a" ++ toString i.count ++ showUnit i.unit

def showOptDate : Option Date → String
  | none => "-"
  | some d => showDateStr d

def showBool (x : Bool) : String := if x then "1" else "0"

def showTask (t : Task) : String :=
  toString t.loc.offset ++ "." ++ showStatus t.status ++ "." ++ showPrio t.prio ++ "." ++
    showOptDate t.sched ++ "." ++ showOptDate t.due ++ "." ++ showRule t.rule ++ "." ++
    toString t.invalid ++ "." ++ showBool t.pastMax ++ "." ++ toString t.text

def showTasks (ts : List Task) : String :=
  if ts.isEmpty then "-" else String.intercalate "," (ts.map showTask)

def showEdit (e : Edit) : String :=
  toString e.start ++ "." ++ toString e.oldLen ++ "." ++ toString e.newLen

def showAbort : Abort → String
  | .notUtf8 => "notUtf8"
  | .notFound => "notFound"
  | .ambiguous => "ambiguous"
  | .unsafeEdit => "unsafeEdit"

def showRefusal : Refusal → String
  | .notOnAgenda => "notOnAgenda"
  | .repeatPastMax => "repeatPastMax"
  | .deferPastMax => "deferPastMax"
  | .noSuchToken => "noSuchToken"

def showVerdict : Verdict → String
  | .aborted why => "aborted:" ++ showAbort why
  | .refused why => "refused:" ++ showRefusal why
  | .written w => "written:" ++ showEdit w.edit ++ ":" ++
      showTasks (w.after.map (·.task)) ++ ":" ++ toString w.receipt.offset

def showResult (r : Result) : String :=
  toHex r.base ++ " | " ++ toHex r.file ++ " | " ++ showVerdict r.verdict

def showLocated : Located → String
  | .found e => "found:" ++ toString e.offset ++ ":" ++ toHex e.line
  | .notFound => "notFound"
  | .ambiguous => "ambiguous"

def showOp : Op → String
  | .file p ts => "file:" ++ toString p ++ ":" ++ showTasks ts
  | .resolve id (.ok p ts e) => "ok:" ++ toString id ++ ":" ++ toString p ++ ":" ++ showEdit e ++ ":" ++ showTasks ts
  | .resolve id .fail => "fail:" ++ toString id
  | _ => "other"

def parseNatList (s : String) : Option (List Nat) :=
  if s = "-" then some [] else (s.splitOn ",").mapM String.toNat?

def dynamicEnv (docs : List Bytes) : AnthologyIndex.Env where
  fold := id
  hidden := fun _ => false
  note := fun _ => true
  ignoreName := 999
  ignores := fun _ _ => false
  mtime := fun m => m.stamp
  onlineOnly := fun _ => false
  parse := fun c => ⟨[], AnthologyWriteback.tasksOf Examples.parse notePathId (docs.getD c [])⟩
  linkKey := fun _ _ => []
  resolve := fun _ _ _ => none
  pathId := AnthologyIndex.Examples.toyPathId

def runCompose (held file : Bytes) (clicks : List Nat) (targetIdx : Nat) (today : Date)
    (action : Action) : Option String := do
  let targetOff ← clicks[targetIdx]?
  let q := Request.act (storedAt held targetOff) today action
  let r := run Examples.parse notePathId file q
  let docs := [held, file, r.file]
  let encode : Bytes → AnthologyIndex.Content := fun bs => (docs.idxOf? bs).getD 99
  let env := dynamicEnv docs
  let st1 : AnthologyIndex.Step :=
    ⟨.startup [(notePath, noteStat 1)] [], [(notePath, ⟨noteStat 1, encode held⟩)], 2⟩
  let i := AnthologyIndex.run AnthologyIndex.correct env [st1]
  let st2 : AnthologyIndex.Step :=
    ⟨.own [⟨.changed notePath .file, some (noteStat 3)⟩]
        (some ⟨notePath, wroteOf encode targetIdx r, 4⟩),
      [(notePath, ⟨noteStat 3, encode r.file⟩)], 5⟩
  let out := AnthologyIndex.stepWith AnthologyIndex.correct env i st2
  let start := initState (AnthologyWriteback.tasksOf Examples.parse notePathId held) today
  let st := clicks.foldl (fun s off => specStep s (.act ⟨notePathId, off⟩ action)) start
  let after := (out.agenda.map (AnthologyIndex.Change.op env)).foldl specStep st
  let disk := after.disk.filter (fun t => t.loc.path == notePathId)
  let disp := after.display.filter (fun t => t.loc.path == notePathId)
  let pend := AnthologyIndex.pendingAt env after.pending notePath
  let pendStr := if pend.isEmpty then "-"
    else String.intercalate "," (pend.map (fun p => toString p.id ++ "@" ++ toString p.loc.offset))
  pure (showVerdict r.verdict ++ " | " ++ showTasks disk ++ " | " ++ showTasks disp ++ " | " ++ pendStr)

def runLine (line : String) : Option String :=
  match line.splitOn " " with
  | ["L", seenHex, offStr, fileHex] => do
    let seen ← fromHex seenHex
    let off ← offStr.toNat?
    let file ← fromHex fileHex
    let entries := entriesOf Examples.parse 1 (bodyOf file)
    pure (showLocated (locate file entries (storedAt seen off)))
  | ["R", seenHex, offStr, fileHex, todayStr, actStr] => do
    let seen ← fromHex seenHex
    let off ← offStr.toNat?
    let file ← fromHex fileHex
    let today ← parseDateStr todayStr
    let action ← parseAction actStr
    let r := run Examples.parse 1 file (.act (storedAt seen off) today action)
    pure (showResult r)
  | ["U", seenHex, offStr, fileHex, todayStr, actStr, laterHex] => do
    let seen ← fromHex seenHex
    let off ← offStr.toNat?
    let file ← fromHex fileHex
    let today ← parseDateStr todayStr
    let action ← parseAction actStr
    let later ← fromHex laterHex
    let r1 := run Examples.parse 1 file (.act (storedAt seen off) today action)
    match r1.verdict with
    | .written w =>
      let r2 := run Examples.parse 1 later (.undo w.receipt)
      pure (showResult r2)
    | _ => pure "no_receipt"
  | ["F", seenHex, offStr, fileHex, todayStr, actStr, otherSeenHex, otherOffStr] => do
    let seen ← fromHex seenHex
    let off ← offStr.toNat?
    let file ← fromHex fileHex
    let today ← parseDateStr todayStr
    let action ← parseAction actStr
    let otherSeen ← fromHex otherSeenHex
    let otherOff ← otherOffStr.toNat?
    let r := run Examples.parse 1 file (.act (storedAt seen off) today action)
    match follow Examples.parse 1 (storedAt otherSeen otherOff) r with
    | none => pure "none"
    | some s => pure ("some:" ++ toString s.offset ++ ":" ++ toHex s.line)
  | ["E", heldHex, seenHex, offStr, fileHex, todayStr, actStr, idStr] => do
    let held ← fromHex heldHex
    let seen ← fromHex seenHex
    let off ← offStr.toNat?
    let file ← fromHex fileHex
    let today ← parseDateStr todayStr
    let action ← parseAction actStr
    let id ← idStr.toNat?
    let r := run Examples.parse 1 file (.act (storedAt seen off) today action)
    let ops := feed Examples.parse 1 held id r
    pure (String.intercalate " ; " (ops.map showOp))
  | ["C", heldHex, fileHex, clicksStr, idxStr, todayStr, actStr] => do
    let held ← fromHex heldHex
    let file ← fromHex fileHex
    let clicks ← parseNatList clicksStr
    let idx ← idxStr.toNat?
    let today ← parseDateStr todayStr
    let action ← parseAction actStr
    runCompose held file clicks idx today action
  | _ => none

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let line := line.trimAsciiEnd.toString
  match runLine line with
  | some out => stdout.putStrLn out
  | none => stdout.putStrLn ("BAD " ++ line)
  stdout.flush
  loop stdin stdout

def main : IO UInt32 := do
  loop (← IO.getStdin) (← IO.getStdout)
  return 0
