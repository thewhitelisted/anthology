import StrataWriteback.Model

namespace StrataWriteback

open Strata StrataAgenda
open StrataParse (Span)

abbrev LocateFn := List Entry → Stored → Located

abbrev WriteFn := Rules → Parser → Nat → Bytes → Stored → Date → Action → Result

def OneTaskPerLine (entries : List Entry) : Prop := (entries.map (·.offset)).Nodup

instance (entries : List Entry) : Decidable (OneTaskPerLine entries) := by
  unfold OneTaskPerLine
  infer_instance

def OffsetWins (loc : LocateFn) : Prop :=
  ∀ (entries : List Entry) (s : Stored) (e : Entry), OneTaskPerLine entries →
    e ∈ entries → e.offset = s.offset → e.line = s.line → loc entries s = .found e

def ChosenHasLine (loc : LocateFn) : Prop :=
  ∀ (entries : List Entry) (s : Stored) (e : Entry),
    loc entries s = .found e → e ∈ entries ∧ e.line = s.line

def Nearest (entries : List Entry) (s : Stored) (e : Entry) : Prop :=
  e ∈ entries ∧ e.line = s.line ∧
    ∀ o ∈ entries, o.line = s.line →
      (e.offset - s.offset) + (s.offset - e.offset) ≤ (o.offset - s.offset) + (s.offset - o.offset)

instance (entries : List Entry) (s : Stored) (e : Entry) : Decidable (Nearest entries s e) := by
  unfold Nearest
  infer_instance

def FollowsLocateRule (loc : LocateFn) : Prop :=
  ∀ (entries : List Entry) (s : Stored), OneTaskPerLine entries →
    (loc entries s = .notFound ↔ ∀ e ∈ entries, e.line ≠ s.line) ∧
    (∀ e, loc entries s = .found e ↔
      Nearest entries s e ∧ ∀ o ∈ entries, Nearest entries s o → o ≠ e →
        e.heading = s.heading ∧ o.heading ≠ s.heading) ∧
    (loc entries s = .ambiguous ↔
      ∃ e ∈ entries, ∃ o ∈ entries, e ≠ o ∧ Nearest entries s e ∧ Nearest entries s o ∧
        (e.heading = s.heading ↔ o.heading = s.heading))

def IgnoresScanOrder (loc : LocateFn) : Prop :=
  ∀ (entries entries' : List Entry) (s : Stored), OneTaskPerLine entries →
    entries.Perm entries' → loc entries s = loc entries' s

def UniqueLineFoundAtAnyOffset (loc : LocateFn) : Prop :=
  ∀ (entries : List Entry) (s : Stored) (e : Entry) (offset : Nat), OneTaskPerLine entries →
    e ∈ entries → e.line = s.line → (∀ o ∈ entries, o.line = s.line → o = e) →
    loc entries { s with offset := offset } = .found e

def lowercase (b : UInt8) : Bool := 97 ≤ b && b ≤ 122

def tokenOk (text : Bytes) (t : Token) : Bool :=
  t.name.start == t.span.start + 1 && t.arg.start == t.name.stop + 1 &&
    t.span.stop == t.arg.stop + 1 && decide (t.name.start < t.name.stop) &&
    decide (t.arg.start ≤ t.arg.stop) && text[t.span.start]? == some 64 &&
    text[t.name.stop]? == some 40 && text[t.arg.stop]? == some 41 &&
    (slice text t.name).all lowercase && (slice text t.arg).all (fun b => !isEol b && b != 41)

def priorityText : Priority → Bytes
  | .high => [33, 104, 105, 103, 104]
  | .med => [33, 109, 101, 100]
  | .low => [33, 108, 111, 119]
  | .none_ => []

def priorityOk (text : Bytes) (p : Span × Priority) : Bool :=
  p.2 != .none_ && slice text p.1 == priorityText p.2 &&
    p.1.stop == p.1.start + (priorityText p.2).length

def marks : Status → List UInt8
  | .open_ => [32]
  | .done => [120, 88]
  | .cancelled => [45]

def apart (a b : Span) : Bool := decide (a.stop ≤ b.start) || decide (b.stop ≤ a.start)

def syntaxOk (text : Bytes) (r : TaskSyntax) : Bool :=
  r.checkbox.stop == r.checkbox.start + 3 && decide (r.lineStart text < r.checkbox.start) &&
    decide (r.checkbox.stop ≤ r.lineStop text) &&
    (marks r.status).any (fun m => slice text r.checkbox == [91, m, 93]) &&
    (text[r.checkbox.stop]?).all (fun b => isBlank b || isEol b) &&
    r.tokens.all (fun t => tokenOk text t && decide (r.checkbox.stop < t.span.start)) &&
    r.priorities.all (fun p => priorityOk text p && decide (r.checkbox.stop < p.1.start)) &&
    r.tokens.all (fun t => r.priorities.all (fun p => apart t.span p.1)) &&
    decide (r.tokens.Pairwise (fun a b => a.span.stop ≤ b.span.start)) &&
    decide (r.priorities.Pairwise (fun a b => a.1.stop ≤ b.1.start))

def ParsesWell (parse : Parser) (text : Bytes) : Prop :=
  (∀ r ∈ parse text, syntaxOk text r = true) ∧
    (parse text).Pairwise (fun a b => a.lineStart text < b.lineStart text)

instance (parse : Parser) (text : Bytes) : Decidable (ParsesWell parse text) := by
  unfold ParsesWell
  infer_instance

def ChangesOnlyAnOpenTaskLine (w : WriteFn) : Prop :=
  ∀ (rules : Rules) (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date)
    (a : Action),
    ParsesWell parse (bodyOf file) → (w rules parse path file s today a).verdict.isWritten = true →
    ∃ r ∈ parse (bodyOf file), r.line (bodyOf file) = s.line ∧ r.status = .open_ ∧
      let next := (w rules parse path file s today a).file
      let start := (bomOf file).length + r.lineStart (bodyOf file)
      let tail := file.drop ((bomOf file).length + r.lineStop (bodyOf file))
      next.take start = file.take start ∧ start + tail.length ≤ next.length ∧
      next.drop (next.length - tail.length) = tail

def OnlyChosenLineChanges (w : WriteFn) : Prop :=
  ∀ (rules : Rules) (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date)
    (a : Action),
    ParsesWell parse (bodyOf file) → (w rules parse path file s today a).verdict.isWritten = true →
    ∃ e ∈ entriesOf rules parse path (bodyOf file),
      locate (entriesOf rules parse path (bodyOf file)) s = .found e ∧
      let start := (bomOf file).length + e.offset
      let stop := start + s.line.length
      let next := (w rules parse path file s today a).file
      let newLine := (next.drop start).takeWhile (fun b => !isEol b)
      file = file.take start ++ s.line ++ file.drop stop ∧
      next = file.take start ++ newLine ++ file.drop stop ∧
      s.line.all (fun b => !isEol b) = true ∧
      (file.drop stop).head?.all isEol = true ∧
      (e.offset = 0 ∨ (file.take start).getLast?.any isEol = true)

def accepted : Local → List Task
  | .refused _ => []
  | .updated new => [new]

def meaningTokens (text : Bytes) (r : TaskSyntax) (wanted : Meaning → Bool) : List Token :=
  (r.lineTokens text).filter (fun t => (meaning text t).any wanted)

def Meaning.isSched : Meaning → Bool
  | .sched _ => true
  | _ => false

def Meaning.isDue : Meaning → Bool
  | .due _ => true
  | _ => false

def Meaning.isRepeat : Meaning → Bool
  | .repeats _ => true
  | _ => false

def Meaning.isInvalid : Meaning → Bool
  | .invalid => true
  | _ => false

def insertsAt (rules : Rules) (text : Bytes) (r : TaskSyntax) (at_ : Nat) : Bool :=
  if rules.insertAfterCheckbox then at_ == r.checkbox.stop
  else
    (slice text ⟨at_, r.lineStop text⟩).all isBlank &&
      (at_ == r.checkbox.stop || (text[at_ - 1]?).any (fun b => !isBlank b))

def schedEdits (rules : Rules) (text : Bytes) (r : TaskSyntax) (old : Task) (d : Date) : List Splice :=
  if old.sched.isSome then
    (meaningTokens text r Meaning.isSched).map (fun t => ⟨t.arg, formatDate d⟩)
  else
    (((List.range (r.lineStop text + 1)).drop r.checkbox.stop).filter (insertsAt rules text r)).map
      (fun at_ => ⟨⟨at_, at_⟩, schedText d⟩)

def dueEdits (text : Bytes) (r : TaskSyntax) (d : Date) : List Splice :=
  (meaningTokens text r Meaning.isDue).map (fun t => ⟨t.arg, formatDate d⟩)

def cutEdit (text : Bytes) (t : Token) : Splice :=
  match text[t.span.start - 1]?, text[t.span.stop]? with
  | some prev, some next =>
    if isBlank prev && (isBlank next || isEol next) then ⟨⟨t.span.start - 1, t.span.stop⟩, []⟩
    else ⟨t.span, []⟩
  | some prev, none =>
    if isBlank prev then ⟨⟨t.span.start - 1, t.span.stop⟩, []⟩ else ⟨t.span, []⟩
  | none, _ => ⟨t.span, []⟩

def permitted (rules : Rules) (text : Bytes) (r : TaskSyntax) (old new : Task) :
    Action → List (List Splice)
  | .done =>
    if old.rule.isNone then [[markAs r 120]]
    else
      match new.sched, new.due with
      | some sched, none => (schedEdits rules text r old sched).map (fun x => [x])
      | none, some due => (dueEdits text r due).map (fun x => [x])
      | some sched, some due =>
        (schedEdits rules text r old sched).flatMap (fun x =>
          (dueEdits text r due).map (fun y =>
            if x.span.start ≤ y.span.start then [x, y] else [y, x]))
      | none, none => []
  | .cancel => [[markAs r 45]]
  | .defer _ => (new.sched.toList.flatMap (schedEdits rules text r old)).map (fun x => [x])
  | .deferDay => (new.sched.toList.flatMap (schedEdits rules text r old)).map (fun x => [x])
  | .removeInvalid =>
    ((meaningTokens text r Meaning.isInvalid).take 1).map (fun t => [cutEdit text t])
  | .removeRepeat =>
    (meaningTokens text r Meaning.isRepeat).map (fun t => [cutEdit text t])

def TouchesOnlyCheckboxAndTokens (w : WriteFn) : Prop :=
  ∀ (rules : Rules) (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date)
    (a : Action),
    ParsesWell parse (bodyOf file) → (w rules parse path file s today a).verdict.isWritten = true →
    ∃ r ∈ parse (bodyOf file),
      locate (entriesOf rules parse path (bodyOf file)) s =
        .found (entryOf rules path (bodyOf file) r) ∧
      ∃ new ∈ accepted (applyAction true true today (taskOf rules path (bodyOf file) r) a),
        ∃ edits ∈ permitted rules (bodyOf file) r (taskOf rules path (bodyOf file) r) new a,
          (w rules parse path file s today a).file = bomOf file ++ splice (bodyOf file) edits

def shiftAfter (from_ : Nat) (oldLen newLen : Nat) (e : Entry) : Entry :=
  if e.offset ≤ from_ then e
  else { e with task := { e.task with loc := ⟨e.task.loc.path, e.offset + newLen - oldLen⟩ } }

def ReparseGivesActedTask (w : WriteFn) : Prop :=
  ∀ (rules : Rules) (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date)
    (a : Action) (edit : Edit) (after : List Entry),
    ParsesWell parse (bodyOf file) →
    (w rules parse path file s today a).verdict = .written edit after →
    ∃ e ∈ entriesOf rules parse path (bodyOf file),
      locate (entriesOf rules parse path (bodyOf file)) s = .found e ∧
      ∃ new ∈ accepted (actOn true true
          ((entriesOf rules parse path (bodyOf file)).map (·.task)) today e.task.loc a),
        let next := (w rules parse path file s today a).file
        after = entriesOf rules parse path (bodyOf next) ∧
        after = (entriesOf rules parse path (bodyOf file)).map (fun x =>
          if x.offset = e.offset then ⟨reflag new, lineAt (bodyOf next) e.offset, e.heading⟩
          else shiftAfter e.offset file.length next.length x)

def EditIsExact (w : WriteFn) : Prop :=
  ∀ (rules : Rules) (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date)
    (a : Action) (edit : Edit) (after : List Entry),
    ParsesWell parse (bodyOf file) →
    (w rules parse path file s today a).verdict = .written edit after →
    let text := bodyOf file
    let next := bodyOf (w rules parse path file s today a).file
    let entries := entriesOf rules parse path text
    ∃ e ∈ entries, locate entries s = .found e ∧
      e.offset < edit.start ∧ edit.start + edit.oldLen ≤ e.offset + s.line.length ∧
      next.take edit.start = text.take edit.start ∧
      next.drop (edit.start + edit.newLen) = text.drop (edit.start + edit.oldLen) ∧
      next.length + edit.oldLen = text.length + edit.newLen ∧
      entries.map (fun x => edit.remap x.offset) = after.map (fun x => some x.offset)

def PendingActionsSurvive (w : WriteFn) : Prop :=
  ∀ (rules : Rules) (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date)
    (a : Action) (edit : Edit) (after : List Entry) (p : Pending),
    ParsesWell parse (bodyOf file) →
    (w rules parse path file s today a).verdict = .written edit after →
    ∀ x ∈ (entriesOf rules parse path (bodyOf file)).zip after,
      p.loc = x.1.task.loc → p.text = x.1.task.text →
      remapPending path edit (after.map (·.task)) p = some { p with loc := x.2.task.loc }

def QueuedWritesStillFound (w : WriteFn) : Prop :=
  ∀ (rules : Rules) (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date)
    (a : Action) (edit : Edit) (after : List Entry),
    ParsesWell parse (bodyOf file) →
    (w rules parse path file s today a).verdict = .written edit after →
    let entries := entriesOf rules parse path (bodyOf file)
    entries.length = after.length ∧
    ∀ x ∈ entries.zip after,
      let line := if locate entries s = .found x.1 then x.2.line else x.1.line
      locate after ⟨movedBy edit x.1.offset, line, x.1.heading⟩ = .found x.2

def UnchangedUnlessWritten (w : WriteFn) : Prop :=
  ∀ (rules : Rules) (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date)
    (a : Action),
    (w rules parse path file s today a).verdict.isWritten = false →
    (w rules parse path file s today a).file = file

def VerdictIsExact (w : WriteFn) : Prop :=
  ∀ (rules : Rules) (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date)
    (a : Action), ParsesWell parse (bodyOf file) →
    let verdict := (w rules parse path file s today a).verdict
    let entries := entriesOf rules parse path (bodyOf file)
    (verdict = .aborted .notUtf8 ↔ isUtf8 file = false) ∧
    (verdict = .aborted .notFound ↔ isUtf8 file = true ∧ locate entries s = .notFound) ∧
    (verdict = .aborted .ambiguous ↔ isUtf8 file = true ∧ locate entries s = .ambiguous) ∧
    (∀ why, verdict = .refused why ↔
      isUtf8 file = true ∧ ∃ e ∈ entries, locate entries s = .found e ∧
        actOn true true (entries.map (·.task)) today e.task.loc a = .refused why)

def BomIsTransparent (w : WriteFn) : Prop :=
  ∀ (rules : Rules) (parse : Parser) (path : Nat) (text : Bytes) (s : Stored) (today : Date)
    (a : Action), bomOf text = [] →
    w rules parse path (bom ++ text) s today a =
      ⟨bom ++ (w rules parse path text s today a).file, (w rules parse path text s today a).verdict⟩

def shiftPos (edit : Edit) (pos : Nat) : Nat :=
  if pos ≤ edit.start then pos else pos + edit.newLen - edit.oldLen

def shiftSpan (edit : Edit) (s : Span) : Span := ⟨shiftPos edit s.start, shiftPos edit s.stop⟩

def shiftToken (edit : Edit) (t : Token) : Token :=
  ⟨shiftSpan edit t.span, shiftSpan edit t.name, shiftSpan edit t.arg⟩

def shiftSyntax (edit : Edit) (r : TaskSyntax) : TaskSyntax :=
  { r with
    checkbox := shiftSpan edit r.checkbox
    tokens := r.tokens.map (shiftToken edit)
    priorities := r.priorities.map (fun p => (shiftSpan edit p.1, p.2)) }

def insertedToken (s : Splice) : Option Token :=
  if s.span.start = s.span.stop then
    let at_ := s.span.start
    some ⟨⟨at_ + 1, at_ + 19⟩, ⟨at_ + 2, at_ + 7⟩, ⟨at_ + 8, at_ + 18⟩⟩
  else none

def actedStatus (old : Task) (status : Status) : Action → Status
  | .done => if old.rule.isNone then .done else status
  | .cancel => .cancelled
  | _ => status

def actedSyntax (r : TaskSyntax) (old : Task) (a : Action) (edits : List Splice) : TaskSyntax :=
  let edit := hull edits
  let kept := r.tokens.filter (fun t =>
    !edits.any (fun s => s.put.isEmpty && decide (s.span.start ≤ t.span.start) &&
      decide (t.span.stop ≤ s.span.stop)))
  let early := kept.filter (fun t => decide (t.span.stop ≤ edit.start))
  let late := kept.filter (fun t => decide (edit.start < t.span.stop))
  { shiftSyntax edit r with
    status := actedStatus old r.status a
    tokens := early.map (shiftToken edit) ++ edits.filterMap insertedToken ++
      late.map (shiftToken edit) }

def ParserSeesOnlyTheEdit (parse : Parser) (text : Bytes) (r : TaskSyntax) (old : Task) (a : Action)
    (edits : List Splice) : Prop :=
  parse (splice text edits) =
    (parse text).map (fun x => if x = r then actedSyntax r old a edits else shiftSyntax (hull edits) x)

instance (parse : Parser) (text : Bytes) (r : TaskSyntax) (old : Task) (a : Action)
    (edits : List Splice) : Decidable (ParserSeesOnlyTheEdit parse text r old a edits) := by
  unfold ParserSeesOnlyTheEdit
  infer_instance

def deferInRange : Action → Prop
  | .defer d => InRange d
  | _ => True

instance (a : Action) : Decidable (deferInRange a) := by
  cases a <;> unfold deferInRange <;> infer_instance

def WritesWhenParserSeesOnlyTheEdit (w : WriteFn) : Prop :=
  ∀ (rules : Rules) (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date)
    (a : Action) (r : TaskSyntax) (new : Task),
    let text := bodyOf file
    let old := taskOf rules path text r
    isUtf8 file = true → ParsesWell parse text → r ∈ parse text →
    locate (entriesOf rules parse path text) s = .found (entryOf rules path text r) →
    InRange today → deferInRange a →
    actOn true true ((entriesOf rules parse path text).map (·.task)) today old.loc a = .updated new →
    (a = .removeRepeat → (meaningTokens text r Meaning.isRepeat).length = 1) →
    ParserSeesOnlyTheEdit parse text r old a (plan rules text r old new a) →
    (w rules parse path file s today a).verdict.isWritten = true

def DatesRoundTrip (read : Bytes → Option Date) (write : Date → Bytes) : Prop :=
  (∀ d : Date, InRange d → read (write d) = some d) ∧
    (∀ (arg : Bytes) (d : Date), read arg = some d → InRange d ∧ write d = arg)

end StrataWriteback
