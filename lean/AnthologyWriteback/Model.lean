import AnthologyAgenda.Model
import AnthologyParse.Document

namespace AnthologyWriteback

open Anthology AnthologyAgenda
open AnthologyParse (Span)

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
  (text.take pos).length - ((text.take pos).reverse.takeWhile (fun b => !isEol b)).length

def lineStop (text : Bytes) (pos : Nat) : Nat :=
  (text.take pos).length + ((text.drop pos).takeWhile (fun b => !isEol b)).length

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
deriving DecidableEq, Repr

inductive MarkKind where
  | link
  | image
  | autolink
  | tag
  | code
  | math
  | html
deriving DecidableEq, Repr

structure Mark where
  kind : MarkKind
  spans : List Span
deriving DecidableEq, Repr

structure Parsed where
  tasks : List TaskSyntax
  marks : List Mark
deriving DecidableEq, Repr

abbrev Parser := Bytes → Parsed

def marksIn (text : Bytes) (parsed : Parsed) : List (MarkKind × List Bytes) :=
  parsed.marks.map (fun m => (m.kind, m.spans.map (slice text)))

def TaskSyntax.lineStart (text : Bytes) (r : TaskSyntax) : Nat :=
  AnthologyWriteback.lineStart text r.checkbox.start

def TaskSyntax.lineStop (text : Bytes) (r : TaskSyntax) : Nat :=
  AnthologyWriteback.lineStop text r.checkbox.start

def TaskSyntax.line (text : Bytes) (r : TaskSyntax) : Bytes := lineAt text r.checkbox.start

def TaskSyntax.holds (text : Bytes) (r : TaskSyntax) (s : Span) : Bool :=
  decide (r.checkbox.stop ≤ s.start) && decide (s.stop ≤ r.lineStop text)

def TaskSyntax.lineTokens (text : Bytes) (r : TaskSyntax) : List Token :=
  r.tokens.filter (fun t => r.holds text t.span)

def TaskSyntax.linePriorities (text : Bytes) (r : TaskSyntax) : List (Span × Priority) :=
  r.priorities.filter (fun p => r.holds text p.1)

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

def schedTokens (text : Bytes) (r : TaskSyntax) : List (Token × Date) :=
  (r.lineTokens text).filterMap (fun t =>
    match meaning text t with
    | some (.sched d) => some (t, d)
    | _ => none)

def dueTokens (text : Bytes) (r : TaskSyntax) : List (Token × Date) :=
  (r.lineTokens text).filterMap (fun t =>
    match meaning text t with
    | some (.due d) => some (t, d)
    | _ => none)

def repeatTokens (text : Bytes) (r : TaskSyntax) : List (Token × Rule) :=
  (r.lineTokens text).filterMap (fun t =>
    match meaning text t with
    | some (.repeats rule) => some (t, rule)
    | _ => none)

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

def taskOf (path : Nat) (text : Bytes) (r : TaskSyntax) : Task :=
  reflag
    { loc := ⟨path, r.lineStart text⟩
      status := r.status
      prio := ((r.linePriorities text).head?.map (·.2)).getD .none_
      sched := (schedTokens text r).head?.map (·.2)
      due := (dueTokens text r).head?.map (·.2)
      rule := (repeatTokens text r).head?.map (·.2)
      invalid := (invalidTokens text r).length
      pastMax := false
      text := textKey (title text r) }

structure Facts where
  task : Task
  line : Bytes
deriving DecidableEq, Repr

def Facts.offset (e : Facts) : Nat := e.task.loc.offset

structure Entry extends Facts where
  source : TaskSyntax
deriving DecidableEq, Repr

def entryOf (path : Nat) (text : Bytes) (r : TaskSyntax) : Entry :=
  ⟨⟨taskOf path text r, r.line text⟩, r⟩

def entriesOf (parse : Parser) (path : Nat) (text : Bytes) : List Entry :=
  (parse text).tasks.map (entryOf path text)

structure Snapshot where
  file : Bytes
  lines : List Bytes
deriving DecidableEq, Repr

structure Stored where
  seen : Snapshot
  offset : Nat
  line : Bytes
deriving DecidableEq, Repr

def linesOf (text : Bytes) : List Bytes :=
  text.foldr (fun c acc => if isEol c then [] :: acc else (c :: acc.headD []) :: acc.drop 1) [[]]

def copies (text line : Bytes) : Nat := (linesOf text).count line

def storedAt (file : Bytes) (offset : Nat) : Stored :=
  ⟨⟨file, linesOf (bodyOf file)⟩, offset, lineAt (bodyOf file) offset⟩

def lineNumber (file : Bytes) (offset : Nat) : Nat := ((bodyOf file).take offset).countP isEol

def lineNow (held : Bytes) (s : Stored) : Option Nat :=
  if held = s.seen.file then some (lineNumber held s.offset)
  else if s.seen.lines.count s.line = 1 ∧ copies (bodyOf held) s.line = 1 then
    (linesOf (bodyOf held)).idxOf? s.line
  else none

inductive Located where
  | found (e : Entry)
  | notFound
  | ambiguous
deriving DecidableEq, Repr

def toLocated : List Entry → Located
  | [] => .notFound
  | [e] => .found e
  | _ => .ambiguous

def locate (file : Bytes) (entries : List Entry) (s : Stored) : Located :=
  let same := entries.filter (fun e => e.line == s.line)
  if file = s.seen.file then toLocated (same.filter (fun e => e.offset == s.offset))
  else if same.isEmpty || (s.seen.lines.count s.line == 1 && copies (bodyOf file) s.line == 1) then
    toLocated same
  else .ambiguous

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

def invert (text : Bytes) (added removed : Nat) : List Splice → List Splice
  | [] => []
  | s :: rest =>
    let start := s.span.start + added - removed
    ⟨⟨start, start + s.put.length⟩, slice text s.span⟩ ::
      invert text (added + s.put.length) (removed + (s.span.stop - s.span.start)) rest

def lowercase (b : UInt8) : Bool := 97 ≤ b && b ≤ 122

def tokenOk (text : Bytes) (t : Token) : Bool :=
  t.name.start == t.span.start + 1 && t.arg.start == t.name.stop + 1 &&
    t.span.stop == t.arg.stop + 1 && decide (t.name.start < t.name.stop) &&
    decide (t.arg.start ≤ t.arg.stop) && text[t.span.start]? == some 64 &&
    text[t.name.stop]? == some 40 && text[t.arg.stop]? == some 41 &&
    (slice text t.name).all lowercase && (slice text t.arg).all (fun b => !isEol b && b != 41)

def lineOk (text : Bytes) (r : TaskSyntax) : Bool :=
  r.checkbox.stop == r.checkbox.start + 3 && slice text r.checkbox == [91, 32, 93] &&
    (r.lineTokens text).all (tokenOk text) &&
    decide ((r.lineTokens text).Pairwise (fun a b => a.span.stop ≤ b.span.start))

def markAs (r : TaskSyntax) (mark : UInt8) : Splice :=
  ⟨⟨r.checkbox.start + 1, r.checkbox.start + 2⟩, [mark]⟩

def lineEnd (text : Bytes) (r : TaskSyntax) : Nat :=
  let rest := slice text ⟨r.checkbox.stop, r.lineStop text⟩
  r.checkbox.stop + (rest.length - (rest.reverse.takeWhile isBlank).length)

def schedText (d : Date) : Bytes := [32, 64] ++ schedName ++ [40] ++ formatDate d ++ [41]

def unitByte : TimeUnit → UInt8
  | .day => 100
  | .week => 119
  | .month => 109
  | .year => 121

def formatInterval (i : Interval) : Bytes :=
  (Nat.toDigits 10 i.count.toNat).map (fun c => UInt8.ofNat c.toNat) ++ [unitByte i.unit]

def ruleName : Rule → Bytes
  | .every _ => everyName
  | .after _ => afterName

def ruleText (rule : Rule) : Bytes :=
  [64] ++ ruleName rule ++ [40] ++ formatInterval (ruleInterval rule) ++ [41]

def dueText (d : Date) : Bytes := [64] ++ dueName ++ [40] ++ formatDate d ++ [41]

def setSched (text : Bytes) (r : TaskSyntax) : Option Date → List (List Splice)
  | none => [[]]
  | some d =>
    match (schedTokens text r).head? with
    | some (t, _) => [[⟨t.arg, formatDate d⟩]]
    | none => [lineEnd text r, r.checkbox.stop].map (fun p => [⟨⟨p, p⟩, schedText d⟩])

def setDue (text : Bytes) (r : TaskSyntax) (to : Option Date) : List Splice :=
  match to, (dueTokens text r).head? with
  | some d, some (t, _) => [⟨t.arg, formatDate d⟩]
  | _, _ => []

def inOrder (a b : List Splice) : List Splice :=
  match a, b with
  | [x], [y] => if x.span.start ≤ y.span.start then [x, y] else [y, x]
  | _, _ => a ++ b

def insertToken (text : Bytes) (r : TaskSyntax) (token : Bytes) : List (List Splice) :=
  [lineEnd text r, r.checkbox.stop].map (fun p => [⟨⟨p, p⟩, 32 :: token⟩])

def putRule (text : Bytes) (r : TaskSyntax) (rule : Rule) : List (List Splice) :=
  match (repeatTokens text r).head? with
  | some (t, _) => [[⟨t.span, ruleText rule⟩]]
  | none => insertToken text r (ruleText rule)

def repeatFirst (a b : List Splice) : List Splice :=
  match a, b with
  | [x], [y] => if x.span.stop ≤ y.span.start then [x, y] else [y, x]
  | _, _ => a ++ b

def putRepeat (text : Bytes) (r : TaskSyntax) (rule : Rule) (to : Option Date) :
    List (List Splice) :=
  let rules := putRule text r rule
  let scheds := setSched text r to
  if rules.length = scheds.length then List.zipWith repeatFirst rules scheds
  else rules.flatMap (fun x => scheds.map (repeatFirst x))

def putDue (text : Bytes) (r : TaskSyntax) (d : Date) : List (List Splice) :=
  if (dueTokens text r).isEmpty then insertToken text r (dueText d) else [setDue text r (some d)]

def cutToken (text : Bytes) (t : Token) : Splice :=
  let loose := (text[t.span.stop]?).all (fun b => isBlank b || isEol b)
  let blankBefore := (text[t.span.start - 1]?).any isBlank
  ⟨⟨if loose && blankBefore then t.span.start - 1 else t.span.start, t.span.stop⟩, []⟩

def plans (text : Bytes) (r : TaskSyntax) (old new : Task) : Action → List (List Splice)
  | .done =>
    if old.rule.isNone then [[markAs r 120]]
    else (setSched text r new.sched).map (fun x => inOrder x (setDue text r new.due))
  | .cancel => [[markAs r 45]]
  | .defer _ => setSched text r new.sched
  | .deferDay => setSched text r new.sched
  | .removeInvalid => [((invalidTokens text r).map (cutToken text)).take 1]
  | .removeRepeat => [(repeatTokens text r).map (fun t => cutToken text t.1)]
  | .setRepeat rule to => putRepeat text r rule to
  | .setDue d => putDue text r d

def insideLine (text : Bytes) (offset : Nat) (edits : List Splice) : Bool :=
  !edits.isEmpty &&
    edits.all (fun e => decide (offset < e.span.start) && decide (e.span.start ≤ e.span.stop) &&
      decide (e.span.stop ≤ lineStop text offset) && e.put.all (fun b => !isEol b)) &&
    decide (edits.Pairwise (fun a b => a.span.stop ≤ b.span.start))

def movedBy (edit : Edit) (offset : Nat) : Nat := (edit.remap offset).getD offset

def expected (entries : List Entry) (offset : Nat) (new : Task) (line : Bytes) (edit : Edit) :
    List Facts :=
  entries.map (fun e =>
    if e.offset = offset then { e.toFacts with task := new, line := line }
    else { e.toFacts with task := { e.task with loc := ⟨e.task.loc.path, movedBy edit e.offset⟩ } })

structure Receipt where
  text : Bytes
  offset : Nat
  task : Task
  back : List Splice
deriving DecidableEq, Repr

structure Written where
  edit : Edit
  after : List Entry
  receipt : Receipt
deriving DecidableEq, Repr

inductive Abort where
  | notUtf8
  | notFound
  | ambiguous
  | unsafeEdit
deriving DecidableEq, Repr

inductive Verdict where
  | aborted (why : Abort)
  | refused (why : Refusal)
  | written (w : Written)
deriving DecidableEq, Repr

def Verdict.isWritten : Verdict → Bool
  | .written _ => true
  | _ => false

structure Result where
  base : Bytes
  file : Bytes
  verdict : Verdict
deriving DecidableEq, Repr

inductive Request where
  | act (stored : Stored) (today : Date) (action : Action)
  | undo (receipt : Receipt)
deriving DecidableEq, Repr

def Receipt.place (rc : Receipt) (text : Bytes) : Option Nat :=
  let line := lineAt rc.text rc.offset
  let above := rc.text.take rc.offset
  let below := rc.text.drop (rc.offset + line.length)
  let fits := fun at_ => lineStart text at_ == at_ && lineAt text at_ == line
  let fromBottom := text.length - below.length - line.length
  if copies text line ≠ copies rc.text line then none
  else if fits above.length && text.take above.length == above then some above.length
  else if fits fromBottom && text.drop (fromBottom + line.length) == below then some fromBottom
  else none

def slide (from_ to : Nat) (s : Splice) : Splice :=
  ⟨⟨s.span.start + to - from_, s.span.stop + to - from_⟩, s.put⟩

def sameEncoding (text next : Bytes) : Bool := isUtf8 next && bomOf next == bomOf text

abbrev Marks := List (MarkKind × List Bytes)

structure Parts where
  locate : Bytes → List Entry → Stored → Located := AnthologyWriteback.locate
  act : List Task → Date → Loc → Action → Local := actOn true true
  plans : Bytes → TaskSyntax → Task → Task → Action → List (List Splice) := AnthologyWriteback.plans
  settle : Task → Task := reflag
  place : Receipt → Bytes → Option Nat := Receipt.place
  insideLine : Bytes → Nat → List Splice → Bool := AnthologyWriteback.insideLine
  sameEncoding : Bytes → Bytes → Bool := AnthologyWriteback.sameEncoding
  sameTasks : List Facts → List Facts → Bool := fun reparsed wanted => reparsed == wanted
  sameMarks : Marks → Marks → Bool := fun reparsed wanted => reparsed == wanted
  sameTitle : Task → Task → Bool := fun old new => old.text == new.text
  rebuild : Bytes → List Splice → Bytes := fun file edits => bomOf file ++ splice (bodyOf file) edits
  report : Bytes → List Splice → Edit := fun _ edits => hull edits
  receipt : Bytes → Bytes → Entry → List Splice → Receipt := fun text next e edits =>
    ⟨next, e.offset, e.task, invert text 0 0 edits⟩
  unsafeFile : Bytes → Bytes → Bytes := fun file _ => file

def safeEdit (parts : Parts) (parse : Parser) (path : Nat) (text : Bytes) (e : Entry) (new : Task)
    (edits : List Splice) : Bool :=
  let next := splice text edits
  parts.insideLine text e.offset edits && parts.sameEncoding text next &&
    parts.sameTitle e.task new &&
    parts.sameTasks ((entriesOf parse path next).map (·.toFacts))
      (expected (entriesOf parse path text) e.offset new (lineAt next e.offset) (hull edits)) &&
    parts.sameMarks (marksIn next (parse next)) (marksIn text (parse text))

def commit (parts : Parts) (parse : Parser) (path : Nat) (file : Bytes) (e : Entry) (new : Task)
    (candidates : List (List Splice)) : Result :=
  let text := bodyOf file
  match candidates.find? (safeEdit parts parse path text e new) with
  | some edits =>
    let next := splice text edits
    ⟨file, parts.rebuild file edits, .written ⟨parts.report file edits,
      entriesOf parse path next, parts.receipt text next e edits⟩⟩
  | none =>
    ⟨file, parts.unsafeFile file (parts.rebuild file (candidates.headD [])), .aborted .unsafeEdit⟩

def stopped (file : Bytes) (why : Abort) : Result := ⟨file, file, .aborted why⟩

def actWith (parts : Parts) (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date)
    (a : Action) : Result :=
  let text := bodyOf file
  match parts.locate file (entriesOf parse path text) s with
  | .notFound => stopped file .notFound
  | .ambiguous => stopped file .ambiguous
  | .found e =>
    match parts.act [e.task] today e.task.loc a with
    | .refused why => ⟨file, file, .refused why⟩
    | .updated new =>
      commit parts parse path file e (parts.settle new)
        (if lineOk text e.source then parts.plans text e.source e.task new a else [])

def undoWith (parts : Parts) (parse : Parser) (path : Nat) (file : Bytes) (rc : Receipt) : Result :=
  let text := bodyOf file
  match parts.place rc text with
  | none => stopped file .notFound
  | some at_ =>
    match (entriesOf parse path text).filter (fun e => e.offset == at_) with
    | [e] =>
      commit parts parse path file e { rc.task with loc := e.task.loc }
        [rc.back.map (slide rc.offset at_)]
    | _ => stopped file .notFound

def runWith (parts : Parts) (parse : Parser) (path : Nat) (file : Bytes) (q : Request) : Result :=
  if isUtf8 file then
    match q with
    | .act s today a => actWith parts parse path file s today a
    | .undo rc => undoWith parts parse path file rc
  else stopped file .notUtf8

def run : Parser → Nat → Bytes → Request → Result := runWith {}

def follow (parse : Parser) (path : Nat) (s : Stored) (r : Result) : Option Stored :=
  match r.verdict with
  | .written w =>
    match locate r.base (entriesOf parse path (bodyOf r.base)) s with
    | .found e => (w.edit.remap e.offset).map (storedAt r.file)
    | _ => none
  | _ => some s

structure Row where
  refreshes : Nat
  line : Option Nat
deriving DecidableEq, Repr

inductive Job where
  | act (stored : Stored) (today : Date) (action : Action)
  | undo (id : Nat)
deriving DecidableEq, Repr

structure Queued where
  id : Nat
  row : Row
  job : Job
  renamed : Bool
deriving DecidableEq, Repr

structure Done where
  id : Nat
  receipt : Receipt
  stored : Option Stored
deriving DecidableEq, Repr

def keep (parse : Parser) (path : Nat) (first : Queued) (r : Result) (q : Queued) : Option Queued :=
  match q.job with
  | .undo _ => some q
  | .act s today a =>
    if r.verdict.isWritten = false ∧ first.row = q.row then none
    else (follow parse path s r).map (fun moved => { q with job := .act moved today a })

def remember (parse : Parser) (path : Nat) (first : Queued) (r : Result) (done : List Done) :
    List Done :=
  let own := match first.job, r.verdict with
    | .act s _ _, .written w => [⟨first.id, w.receipt, some s⟩]
    | _, _ => []
  (done.filter (fun x => !(r.verdict.isWritten && first.job == .undo x.id)) ++ own).map (fun x =>
    { x with stored := x.stored.bind (fun s => follow parse path s r) })

def tasksOf (parse : Parser) (path : Nat) (file : Bytes) : List Task :=
  if isUtf8 file then (entriesOf parse path (bodyOf file)).map (·.task) else []

def feed (parse : Parser) (path : Nat) (held : Bytes) (id : Nat) (r : Result) : List Op :=
  (if held = r.base then [] else [.file path (tasksOf parse path r.base)]) ++
    [.resolve id (match r.verdict with
      | .written w => .ok path (w.after.map (·.task)) w.edit
      | _ => .fail)]

def reported : Op → Option (Nat × Bool)
  | .resolve id (.ok _ _ _) => some (id, true)
  | .resolve id .fail => some (id, false)
  | _ => none

inductive Event where
  | click (offset : Nat) (action : Action)
  | undo (id : Nat)
  | date (today : Date)
  | outside (file : Bytes)
  | noticed
  | renamed (to : Nat) (left : Option Bytes := none)
  | deleted (left : Option Bytes := none)
  | write
  | writeError
  | readError
  | elsewhere (op : Op)
  | countedElsewhere
deriving Repr

def aboutOther (path : Option Nat) (tickets : List (Nat × Nat)) (op : Op) : Bool :=
  opWF op &&
    match op with
    | .file f _ => some f != path
    | .date _ => false
    | .act loc _ => some loc.path != path
    | .resolve _ (.ok f _ _) => some f != path
    | .resolve id .fail => path.all (fun own => !tickets.contains (id, own))

structure Session where
  path : Option Nat
  disk : Bytes
  held : Bytes
  agenda : State
  refreshes : Nat
  queue : List Queued
  done : List Done
  saves : List (Nat × Bytes)
  told : List (Nat × Bool)

def Session.undoable (s : Session) (id : Nat) : Option (Option Stored) :=
  if s.queue.any (fun q => q.job == .undo id) then none
  else
    (s.queue.findSome? (fun q =>
      match q.job with
      | .act stored _ _ => if q.id = id then some (some stored) else none
      | .undo _ => none)).or ((s.done.find? (fun x => x.id == id)).map (·.stored))

def Session.request (s : Session) : Job → Option Request
  | .act stored today a => some (.act stored today a)
  | .undo id => (s.done.find? (fun x => x.id == id)).map (fun x => .undo x.receipt)

def ticketFor (st : State) (q : Queued) : Nat := if q.renamed then st.nextId else q.id

def failAll (st : State) (path : Nat) : State :=
  ((st.pending.filter (fun p => p.loc.path == path)).map (fun p => .resolve p.id .fail)).foldl
    specStep st

def reload (st : State) (path : Nat) (rows : List Task) : State :=
  if st.disk.filter (fun t => t.loc.path == path) = rows then st else specStep st (.file path rows)

structure QueueParts where
  run : Parser → Nat → Bytes → Request → Result := AnthologyWriteback.run
  keep : Parser → Nat → Queued → Result → Queued → Option Queued := AnthologyWriteback.keep
  giveUp : List Queued → List Op := fun gone => gone.map (fun q => .resolve q.id .fail)
  ticketFor : State → Queued → Nat := AnthologyWriteback.ticketFor

def finish (parts : QueueParts) (parse : Parser) (path : Nat) (s : Session) (first : Queued)
    (rest : List Queued) (seen : Bytes) (attempt : Option Result) : Session :=
  let r := attempt.getD (stopped seen .notFound)
  let kept := if attempt.isSome then parts.keep parse path first r else some
  let ticket := if r.verdict.isWritten then parts.ticketFor s.agenda first else first.id
  let dropped := parts.giveUp (rest.filter (fun q => (kept q).isNone))
  { s with
    disk := r.file
    held := r.file
    agenda := (feed parse path s.held ticket r ++ dropped).foldl specStep
      { s.agenda with nextId := max s.agenda.nextId (ticket + 1) }
    refreshes := if s.held = r.base then s.refreshes else s.refreshes + 1
    queue := rest.filterMap kept
    done := remember parse path first r s.done
    saves := if r.verdict.isWritten then s.saves ++ [(path, r.file)] else s.saves
    told := s.told ++ (first.id, r.verdict.isWritten) :: dropped.filterMap reported }

def step (parts : QueueParts) (parse : Parser) (s : Session) (e : Event) : Session :=
  match e, s.path with
  | .click offset a, some path =>
    let id := s.agenda.nextId
    let agenda := specStep s.agenda (.act ⟨path, offset⟩ a)
    if agenda.nextId = id then s
    else
      { s with
        agenda := agenda
        queue := s.queue ++ [⟨id, ⟨s.refreshes, some (lineNumber s.held offset)⟩,
          .act (storedAt s.held offset) s.agenda.today a, false⟩] }
  | .undo id, path =>
    match s.undoable id with
    | none => s
    | some stored =>
      let asked := { s with agenda := { s.agenda with nextId := s.agenda.nextId + 1 } }
      if path.isNone then { asked with told := s.told ++ [(s.agenda.nextId, false)] }
      else
        { asked with
          queue := s.queue ++
            [⟨s.agenda.nextId, ⟨s.refreshes, stored.bind (lineNow s.held)⟩, .undo id, false⟩] }
  | .date today, _ => { s with agenda := specStep s.agenda (.date today) }
  | .outside file, some _ => { s with disk := file }
  | .noticed, some path =>
    { s with
      held := s.disk
      agenda := specStep s.agenda (.file path (tasksOf parse path s.disk))
      refreshes := s.refreshes + 1 }
  | .renamed to left, some path =>
    let failed := failAll (failAll s.agenda path) to
    { s with
      path := some to
      agenda := reload (reload failed path (left.toList.flatMap (tasksOf parse path))) to
        (tasksOf parse to s.held)
      refreshes := s.refreshes + 1
      queue := s.queue.map (fun q => { q with renamed := true }) }
  | .deleted left, some path =>
    let ops := parts.giveUp s.queue
    { s with
      path := none
      agenda := reload (ops.foldl specStep s.agenda) path (left.toList.flatMap (tasksOf parse path))
      queue := []
      told := s.told ++ ops.filterMap reported }
  | .write, some path =>
    match s.queue with
    | [] => s
    | q :: rest =>
      finish parts parse path s q rest s.disk ((s.request q.job).map (parts.run parse path s.disk))
  | .writeError, some path =>
    match s.queue with
    | [] => s
    | q :: rest =>
      finish parts parse path s q rest s.disk
        ((s.request q.job).map (fun _ => stopped s.disk .unsafeEdit))
  | .readError, some path =>
    match s.queue with
    | [] => s
    | q :: rest =>
      { finish parts parse path s q rest s.held
          ((s.request q.job).map (fun _ => stopped s.held .notFound)) with
        disk := s.disk }
  | .elsewhere op, path =>
    if aboutOther path s.agenda.tickets op then { s with agenda := specStep s.agenda op } else s
  | .countedElsewhere, _ =>
    { s with agenda := { s.agenda with nextId := s.agenda.nextId + 1 } }
  | _, none => s

def onlyNote (parse : Parser) (path : Nat) (file : Bytes) (today : Date) : State :=
  initState (tasksOf parse path file) today

def sessionWith (next : Parser → Session → Event → Session) (parse : Parser) (path : Nat)
    (file : Bytes) (start : State) (events : List Event) : Session :=
  events.foldl (next parse) ⟨some path, file, file, start, 0, [], [], [], []⟩

def session : Parser → Nat → Bytes → State → List Event → Session := sessionWith (step {})

end AnthologyWriteback
