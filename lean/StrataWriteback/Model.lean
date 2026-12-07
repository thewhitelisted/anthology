import StrataAgenda.Model
import StrataParse.Document

namespace StrataWriteback

open Strata StrataAgenda
open StrataParse (Span)

abbrev Bytes := List UInt8

def bom : Bytes := [239, 187, 191]

def bomOf (file : Bytes) : Bytes := if bom.isPrefixOf file then bom else []

def bodyOf (file : Bytes) : Bytes := file.drop (bomOf file).length

def isUtf8 (file : Bytes) : Bool := file.toByteArray.validateUTF8

def isEol (b : UInt8) : Bool := b == 10 || b == 13

def isBlank (b : UInt8) : Bool := b == 32 || b == 9

def isDigit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

def slice (text : Bytes) (s : Span) : Bytes := (text.drop s.start).take (s.stop - s.start)

def lineStart (text : Bytes) (pos : Nat) : Nat :=
  pos - ((text.take pos).reverse.takeWhile (fun b => !isEol b)).length

def lineStop (text : Bytes) (pos : Nat) : Nat :=
  pos + ((text.drop pos).takeWhile (fun b => !isEol b)).length

def lineAt (text : Bytes) (pos : Nat) : Bytes := slice text ⟨lineStart text pos, lineStop text pos⟩

def number (digits : Bytes) : Int := digits.foldl (fun n b => n * 10 + ((b.toNat : Int) - 48)) 0

def parseDate (arg : Bytes) : Option Date :=
  let date : Date := ⟨number (arg.take 4), number ((arg.drop 5).take 2), number (arg.drop 8)⟩
  if arg.length = 10 ∧ arg[4]? = some 45 ∧ arg[7]? = some 45 ∧
      (arg.take 4 ++ (arg.drop 5).take 2 ++ arg.drop 8).all isDigit ∧ date.Valid then
    some date
  else none

def digit (n : Int) : UInt8 := UInt8.ofNat (48 + (n % 10).toNat)

def formatDate (d : Date) : Bytes :=
  [digit (d.y / 1000), digit (d.y / 100), digit (d.y / 10), digit d.y, 45,
    digit (d.m / 10), digit d.m, 45, digit (d.d / 10), digit d.d]

def maxCount : Int := 4294967295

def parseUnit : Bytes → Option TimeUnit
  | [100] => some .day
  | [119] => some .week
  | [109] => some .month
  | [121] => some .year
  | _ => none

def parseInterval (arg : Bytes) : Option Interval :=
  let digits := arg.takeWhile isDigit
  let count := number digits
  if digits.isEmpty ∨ digits.head? = some 48 ∨ maxCount < count then none
  else (parseUnit (arg.drop digits.length)).map (fun unit => ⟨count, unit⟩)

structure Token where
  span : Span
  name : Span
  arg : Span
deriving DecidableEq, Repr

structure TaskSyntax where
  checkbox : Span
  status : Status
  tokens : List Token
  priorities : List (Span × Priority)
  heading : Option Bytes
deriving DecidableEq, Repr

abbrev Parser := Bytes → List TaskSyntax

def TaskSyntax.lineStart (text : Bytes) (r : TaskSyntax) : Nat :=
  StrataWriteback.lineStart text r.checkbox.start

def TaskSyntax.lineStop (text : Bytes) (r : TaskSyntax) : Nat :=
  StrataWriteback.lineStop text r.checkbox.start

def TaskSyntax.line (text : Bytes) (r : TaskSyntax) : Bytes := lineAt text r.checkbox.start

def TaskSyntax.lineTokens (text : Bytes) (r : TaskSyntax) : List Token :=
  r.tokens.filter (fun t => decide (t.span.stop ≤ r.lineStop text))

def TaskSyntax.linePriorities (text : Bytes) (r : TaskSyntax) : List (Span × Priority) :=
  r.priorities.filter (fun p => decide (p.1.stop ≤ r.lineStop text))

inductive Meaning where
  | sched (date : Date)
  | due (date : Date)
  | repeats (rule : Rule)
  | invalid
deriving DecidableEq, Repr

def schedName : Bytes := [115, 99, 104, 101, 100]
def dueName : Bytes := [100, 117, 101]
def everyName : Bytes := [101, 118, 101, 114, 121]
def afterName : Bytes := [97, 102, 116, 101, 114]

def meaning (text : Bytes) (t : Token) : Option Meaning :=
  let name := slice text t.name
  let arg := slice text t.arg
  if name = schedName then some (((parseDate arg).map .sched).getD .invalid)
  else if name = dueName then some (((parseDate arg).map .due).getD .invalid)
  else if name = everyName then
    some (((parseInterval arg).map (fun i => .repeats (.every i))).getD .invalid)
  else if name = afterName then
    some (((parseInterval arg).map (fun i => .repeats (.after i))).getD .invalid)
  else none

structure Rules where
  lastCounts : Bool := false
  insertAfterCheckbox : Bool := false
deriving DecidableEq, Repr

def Rules.choose (rules : Rules) (l : List α) : Option α :=
  if rules.lastCounts then l.getLast? else l.head?

def schedToken (rules : Rules) (text : Bytes) (r : TaskSyntax) : Option (Token × Date) :=
  rules.choose ((r.lineTokens text).filterMap (fun t =>
    match meaning text t with
    | some (.sched d) => some (t, d)
    | _ => none))

def dueToken (rules : Rules) (text : Bytes) (r : TaskSyntax) : Option (Token × Date) :=
  rules.choose ((r.lineTokens text).filterMap (fun t =>
    match meaning text t with
    | some (.due d) => some (t, d)
    | _ => none))

def repeatToken (rules : Rules) (text : Bytes) (r : TaskSyntax) : Option (Token × Rule) :=
  rules.choose ((r.lineTokens text).filterMap (fun t =>
    match meaning text t with
    | some (.repeats rule) => some (t, rule)
    | _ => none))

def invalidTokens (text : Bytes) (r : TaskSyntax) : List Token :=
  (r.lineTokens text).filter (fun t => meaning text t == some .invalid)

def tidy (started gap : Bool) : Bytes → Bytes
  | [] => []
  | c :: rest =>
    if isBlank c then tidy started true rest
    else if started && gap then 32 :: c :: tidy true false rest
    else c :: tidy true false rest

def title (text : Bytes) (r : TaskSyntax) : Bytes :=
  let hidden := ((r.lineTokens text).filter (fun t => (meaning text t).isSome)).map (·.span) ++
    (r.linePriorities text).map (·.1)
  let shown := ((slice text ⟨r.checkbox.stop, r.lineStop text⟩).zipIdx r.checkbox.stop).filter
    (fun x => !hidden.any (fun s => decide (s.start ≤ x.2 ∧ x.2 < s.stop)))
  tidy false false (shown.map (·.1))

def textKey (title : Bytes) : Nat := title.foldl (fun n b => n * 256 + b.toNat) 1

def ruleInterval : Rule → Interval
  | .every i => i
  | .after i => i

def stepPastMax (t : Task) : Bool :=
  match t.rule, t.placement with
  | some rule, some p => before maxDate (jump p (ruleInterval rule) 1)
  | _, _ => false

def reflag (t : Task) : Task := { t with pastMax := stepPastMax t }

def taskOf (rules : Rules) (path : Nat) (text : Bytes) (r : TaskSyntax) : Task :=
  reflag
    { loc := ⟨path, r.lineStart text⟩
      status := r.status
      prio := ((rules.choose (r.linePriorities text)).map (·.2)).getD .none_
      sched := (schedToken rules text r).map (·.2)
      due := (dueToken rules text r).map (·.2)
      rule := (repeatToken rules text r).map (·.2)
      invalid := (invalidTokens text r).length
      pastMax := false
      text := textKey (title text r) }

structure Entry where
  task : Task
  line : Bytes
  heading : Option Bytes
deriving DecidableEq, Repr

def Entry.offset (e : Entry) : Nat := e.task.loc.offset

def entryOf (rules : Rules) (path : Nat) (text : Bytes) (r : TaskSyntax) : Entry :=
  ⟨taskOf rules path text r, r.line text, r.heading⟩

def entriesOf (rules : Rules) (parse : Parser) (path : Nat) (text : Bytes) : List Entry :=
  (parse text).map (entryOf rules path text)

structure Stored where
  offset : Nat
  line : Bytes
  heading : Option Bytes
deriving DecidableEq, Repr

inductive Located where
  | found (e : Entry)
  | notFound
  | ambiguous
deriving DecidableEq, Repr

def distance (s : Stored) (e : Entry) : Nat := (e.offset - s.offset) + (s.offset - e.offset)

def locate (entries : List Entry) (s : Stored) : Located :=
  let same := entries.filter (fun e => e.line == s.line)
  match same.filter (fun e => e.offset == s.offset) with
  | [e] => .found e
  | _ =>
    match same.filter (fun e => same.all (fun o => decide (distance s e ≤ distance s o))) with
    | [] => .notFound
    | [e] => .found e
    | nearest =>
      match nearest.filter (fun e => e.heading == s.heading) with
      | [e] => .found e
      | _ => .ambiguous

structure Splice where
  span : Span
  put : Bytes
deriving DecidableEq, Repr

def spliceFrom (text : Bytes) (pos : Nat) : List Splice → Bytes
  | [] => text.drop pos
  | s :: rest => slice text ⟨pos, s.span.start⟩ ++ s.put ++ spliceFrom text s.span.stop rest

def splice (text : Bytes) (edits : List Splice) : Bytes := spliceFrom text 0 edits

def hull : List Splice → Edit
  | [] => ⟨0, 0, 0⟩
  | s :: rest =>
    let stop := ((rest.getLast?).getD s).span.stop
    let removed := ((s :: rest).map (fun x => x.span.stop - x.span.start)).sum
    let added := ((s :: rest).map (·.put.length)).sum
    ⟨s.span.start, stop - s.span.start, stop - s.span.start - removed + added⟩

def markAs (r : TaskSyntax) (mark : UInt8) : Splice :=
  ⟨⟨r.checkbox.start + 1, r.checkbox.start + 2⟩, [mark]⟩

def insertionPoint (rules : Rules) (text : Bytes) (r : TaskSyntax) : Nat :=
  if rules.insertAfterCheckbox then r.checkbox.stop
  else
    let rest := slice text ⟨r.checkbox.stop, r.lineStop text⟩
    r.checkbox.stop + (rest.length - (rest.reverse.takeWhile isBlank).length)

def schedText (d : Date) : Bytes := [32, 64] ++ schedName ++ [40] ++ formatDate d ++ [41]

def setSched (rules : Rules) (text : Bytes) (r : TaskSyntax) (to : Option Date) : List Splice :=
  match to, schedToken rules text r with
  | none, _ => []
  | some d, some (t, _) => [⟨t.arg, formatDate d⟩]
  | some d, none =>
    [⟨⟨insertionPoint rules text r, insertionPoint rules text r⟩, schedText d⟩]

def setDue (rules : Rules) (text : Bytes) (r : TaskSyntax) (to : Option Date) : List Splice :=
  match to, dueToken rules text r with
  | some d, some (t, _) => [⟨t.arg, formatDate d⟩]
  | _, _ => []

def inOrder (a b : List Splice) : List Splice :=
  match a, b with
  | [x], [y] => if x.span.start ≤ y.span.start then [x, y] else [y, x]
  | _, _ => a ++ b

def cutToken (text : Bytes) (t : Token) : Splice :=
  let loose := (text[t.span.stop]?).all (fun b => isBlank b || isEol b)
  let blankBefore := (text[t.span.start - 1]?).any isBlank
  ⟨⟨if loose && blankBefore then t.span.start - 1 else t.span.start, t.span.stop⟩, []⟩

def plan (rules : Rules) (text : Bytes) (r : TaskSyntax) (old new : Task) : Action → List Splice
  | .done =>
    if old.rule.isNone then [markAs r 120]
    else inOrder (setSched rules text r new.sched) (setDue rules text r new.due)
  | .cancel => [markAs r 45]
  | .defer _ => setSched rules text r new.sched
  | .deferDay => setSched rules text r new.sched
  | .removeInvalid => ((invalidTokens text r).map (cutToken text)).take 1
  | .removeRepeat => ((repeatToken rules text r).map (fun t => cutToken text t.1)).toList

def movedBy (edit : Edit) (offset : Nat) : Nat := (edit.remap offset).getD offset

def expected (entries : List Entry) (target : Entry) (new : Task) (line : Bytes) (edit : Edit) :
    List Entry :=
  entries.map (fun e =>
    if e.offset = target.offset then { e with task := new, line := line }
    else { e with task := { e.task with loc := ⟨e.task.loc.path, movedBy edit e.offset⟩ } })

def rebuild (file : Bytes) (edits : List Splice) : Bytes := bomOf file ++ splice (bodyOf file) edits

inductive Abort where
  | notUtf8
  | notFound
  | ambiguous
  | unsafeEdit
deriving DecidableEq, Repr

inductive Verdict where
  | aborted (why : Abort)
  | refused (why : Refusal)
  | written (edit : Edit) (entries : List Entry)
deriving DecidableEq, Repr

def Verdict.isWritten : Verdict → Bool
  | .written _ _ => true
  | _ => false

structure Result where
  file : Bytes
  verdict : Verdict
deriving DecidableEq, Repr

structure Parts where
  locate : List Entry → Stored → Located := StrataWriteback.locate
  act : List Task → Date → Loc → Action → Local := actOn true true
  plan : Rules → Bytes → TaskSyntax → Task → Task → Action → List Splice := StrataWriteback.plan
  settle : Task → Task := reflag
  accept : List Entry → List Entry → Bool := fun reparsed wanted => reparsed == wanted
  rebuild : Bytes → List Splice → Bytes := StrataWriteback.rebuild
  report : Bytes → List Splice → Edit := fun _ edits => hull edits
  unsafeFile : Bytes → Bytes → Bytes := fun file _ => file

def editTask (parts : Parts) (rules : Rules) (parse : Parser) (path : Nat) (file : Bytes)
    (target : Entry) (r : TaskSyntax) (new : Task) (a : Action) : Result :=
  let text := bodyOf file
  let edits := parts.plan rules text r target.task new a
  let next := splice text edits
  let reparsed := entriesOf rules parse path next
  let wanted := expected (entriesOf rules parse path text) target (parts.settle new)
    (lineAt next target.offset) (hull edits)
  if isUtf8 next && parts.accept reparsed wanted then
    ⟨parts.rebuild file edits, .written (parts.report file edits) reparsed⟩
  else ⟨parts.unsafeFile file (parts.rebuild file edits), .aborted .unsafeEdit⟩

def writeBackWith (parts : Parts) (rules : Rules) (parse : Parser) (path : Nat) (file : Bytes)
    (s : Stored) (today : Date) (a : Action) : Result :=
  let text := bodyOf file
  if isUtf8 file then
    let entries := entriesOf rules parse path text
    match parts.locate entries s with
    | .notFound => ⟨file, .aborted .notFound⟩
    | .ambiguous => ⟨file, .aborted .ambiguous⟩
    | .found e =>
      match parts.act (entries.map (·.task)) today e.task.loc a with
      | .refused why => ⟨file, .refused why⟩
      | .updated new =>
        match (parse text).find? (fun r => r.lineStart text == e.offset) with
        | none => ⟨file, .aborted .notFound⟩
        | some r => editTask parts rules parse path file e r new a
  else ⟨file, .aborted .notUtf8⟩

def writeBack : Rules → Parser → Nat → Bytes → Stored → Date → Action → Result := writeBackWith {}

end StrataWriteback
