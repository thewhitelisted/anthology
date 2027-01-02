import AnthologyModel.Steps
import AnthologyWriteback.Model

namespace AnthologyWriteback

open Anthology AnthologyAgenda
open AnthologyParse (Span)

abbrev LocateFn := Bytes → List Entry → Stored → Located

abbrev ReadFn := Parser → Nat → Bytes → List Entry

abbrev RunFn := Parser → Nat → Bytes → Request → Result

abbrev FollowFn := Parser → Nat → Stored → Result → Option Stored

abbrev KeepFn := Parser → Nat → Queued → Result → Queued → Option Queued

abbrev StepFn := Parser → Session → Event → Session

abbrev SessionFn := Parser → Nat → Bytes → State → List Event → Session

abbrev FeedFn := Parser → Nat → Bytes → Nat → Result → List Op

def Candidate (file : Bytes) (s : Stored) (e : Entry) : Prop :=
  e.line = s.line ∧ (file = s.seen.file → e.offset = s.offset)

instance (file : Bytes) (s : Stored) (e : Entry) : Decidable (Candidate file s e) := by
  unfold Candidate
  infer_instance

def IsStoredTask (file : Bytes) (entries : List Entry) (s : Stored) (e : Entry) : Prop :=
  e ∈ entries ∧ Candidate file s e ∧
    entries.countP (fun o => decide (Candidate file s o)) = 1 ∧
    (file ≠ s.seen.file → s.seen.lines.count s.line = 1 ∧ copies (bodyOf file) s.line = 1)

instance (file : Bytes) (entries : List Entry) (s : Stored) (e : Entry) :
    Decidable (IsStoredTask file entries s e) := by
  unfold IsStoredTask
  infer_instance

def FollowsLocateRule (loc : LocateFn) : Prop :=
  ∀ (file : Bytes) (entries : List Entry) (s : Stored),
    (∀ e, loc file entries s = .found e ↔ IsStoredTask file entries s e) ∧
    (loc file entries s = .notFound ↔ ∀ e ∈ entries, ¬ Candidate file s e)

def IsLineAt (text : Bytes) (start : Nat) (line : Bytes) : Prop :=
  start ≤ text.length ∧ text = text.take start ++ line ++ text.drop (start + line.length) ∧
    line.all (fun b => !isEol b) = true ∧
    (text.drop (start + line.length)).head?.all isEol = true ∧
    (start = 0 ∨ (text.take start).getLast?.any isEol = true)

instance (text : Bytes) (start : Nat) (line : Bytes) : Decidable (IsLineAt text start line) := by
  unfold IsLineAt
  infer_instance

def EntryIsItsWholeLine (read : ReadFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (text : Bytes),
    (read parse path text).map (·.source) = (parse text).tasks ∧
    ∀ e ∈ read parse path text, e.task.loc.path = path ∧
      IsLineAt text e.offset e.line ∧
      (e.source.checkbox.start ≤ text.length →
        e.offset ≤ e.source.checkbox.start ∧ e.source.checkbox.start ≤ e.offset + e.line.length)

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

def FirstCounts (text : Bytes) (tokens : List Token) (wanted : Meaning → Bool) :
    Option Meaning → Prop
  | none => ∀ t ∈ tokens, (meaning text t).any wanted = false
  | some m => wanted m = true ∧ ∃ t ∈ tokens, meaning text t = some m ∧
      ∀ o ∈ tokens, o.span.start < t.span.start → (meaning text o).any wanted = false

instance (text : Bytes) (tokens : List Token) (wanted : Meaning → Bool) (m : Option Meaning) :
    Decidable (FirstCounts text tokens wanted m) := by
  cases m <;> unfold FirstCounts <;> infer_instance

def onLine (e : Entry) (s : Span) : Bool :=
  decide (e.source.checkbox.stop ≤ s.start ∧ s.stop ≤ e.offset + e.line.length)

def FirstValidTokenCounts (read : ReadFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (text : Bytes), ∀ e ∈ read parse path text,
    let tokens := e.source.tokens.filter (fun t => onLine e t.span)
    let priorities := e.source.priorities.filter (fun p => onLine e p.1)
    e.task.status = e.source.status ∧
    e.task.invalid = tokens.countP (fun t => (meaning text t).any Meaning.isInvalid) ∧
    (tokens.Pairwise (fun a b => a.span.start < b.span.start) →
      FirstCounts text tokens Meaning.isSched (e.task.sched.map .sched) ∧
      FirstCounts text tokens Meaning.isDue (e.task.due.map .due) ∧
      FirstCounts text tokens Meaning.isRepeat (e.task.rule.map .repeats)) ∧
    (priorities.Pairwise (fun a b => a.1.start < b.1.start) →
      (priorities = [] → e.task.prio = .none_) ∧
      ∀ p ∈ priorities, (∀ o ∈ priorities, p.1.start ≤ o.1.start) → e.task.prio = p.2)

def RepeatFlagIsOneStepPastMax (read : ReadFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (text : Bytes), ∀ e ∈ read parse path text,
    e.task.pastMax = true ↔
      ∃ rule ∈ e.task.rule, ∃ placed ∈ e.task.sched.or e.task.due,
        before maxDate (stepOnce (ruleInterval rule) placed) = true

def words (l : Bytes) : List Bytes :=
  (l.foldr (fun c acc => if isBlank c then [] :: acc else (c :: acc.headD []) :: acc.drop 1)
    [[]]).filter (fun w => !w.isEmpty)

def visible (text : Bytes) (e : Entry) : Bytes :=
  let stop := e.offset + e.line.length
  let hides := fun (s : Span) (pos : Nat) => decide (e.source.checkbox.stop ≤ s.start ∧
    s.stop ≤ stop ∧ s.start ≤ pos ∧ pos < s.stop)
  (((List.range stop).drop e.source.checkbox.stop).filter (fun pos =>
    !e.source.tokens.any (fun t => (meaning text t).isSome && hides t.span pos) &&
      !e.source.priorities.any (fun p => hides p.1 pos))).filterMap (fun pos => text[pos]?)

def TitleIsTheVisibleWords (read : ReadFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (text : Bytes), ∀ e ∈ read parse path text,
    e.task.text = textKey ([32].intercalate (words (visible text e)))

def StillThere (rc : Receipt) (text : Bytes) (at_ : Nat) : Prop :=
  let line := lineAt rc.text rc.offset
  IsLineAt text at_ line ∧ copies text line = copies rc.text line ∧
    (text.take at_ = rc.text.take rc.offset ∨
      text.drop (at_ + line.length) = rc.text.drop (rc.offset + line.length))

instance (rc : Receipt) (text : Bytes) (at_ : Nat) : Decidable (StillThere rc text at_) := by
  unfold StillThere
  infer_instance

def spots (rc : Receipt) (text : Bytes) : List Nat :=
  (List.range (text.length + 1)).filter (fun at_ => decide (StillThere rc text at_))

def IsTarget (parse : Parser) (path : Nat) (file : Bytes) (q : Request) (e : Entry) : Prop :=
  match q with
  | .act s _ _ => IsStoredTask file (entriesOf parse path (bodyOf file)) s e
  | .undo rc => spots rc (bodyOf file) = [e.offset]

instance (parse : Parser) (path : Nat) (file : Bytes) (q : Request) (e : Entry) :
    Decidable (IsTarget parse path file q e) := by
  unfold IsTarget
  cases q <;> infer_instance

def lineOf : Request → Bytes
  | .act s _ _ => s.line
  | .undo rc => lineAt rc.text rc.offset

def OnlyLineChanges (file next : Bytes) (offset : Nat) (line : Bytes) : Prop :=
  let start := (bomOf file).length + offset
  let newLine := (next.drop start).takeWhile (fun b => !isEol b)
  IsLineAt (bodyOf file) offset line ∧
    next = file.take start ++ newLine ++ file.drop (start + line.length)

instance (file next : Bytes) (offset : Nat) (line : Bytes) :
    Decidable (OnlyLineChanges file next offset line) := by
  unfold OnlyLineChanges
  infer_instance

def OnlyTheTargetLineChanges (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (q : Request),
    (w parse path file q).verdict.isWritten = true →
    ∃ e ∈ entriesOf parse path (bodyOf file), IsTarget parse path file q e ∧
      OnlyLineChanges file (w parse path file q).file e.offset (lineOf q)

def NeverLandsOnAnotherCopy (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (held file : Bytes) (today : Date) (a : Action),
    ∀ clicked ∈ entriesOf parse path (bodyOf held),
    let r := w parse path file (.act (storedAt held clicked.offset) today a)
    r.verdict.isWritten = true →
    ∃ e ∈ entriesOf parse path (bodyOf file),
      OnlyLineChanges file r.file e.offset clicked.line ∧ e.source.status = .open_ ∧
      (file = held → e = clicked) ∧
      (file ≠ held →
        copies (bodyOf held) clicked.line = 1 ∧ copies (bodyOf file) clicked.line = 1)

def accepted : Local → List Task
  | .refused _ => []
  | .updated new => [new]

def outcomes (e : Entry) (today : Date) (a : Action) : List Task :=
  accepted (actOn true true [e.task] today e.task.loc a)

def meaningTokens (text : Bytes) (r : TaskSyntax) (wanted : Meaning → Bool) : List Token :=
  (r.lineTokens text).filter (fun t => (meaning text t).any wanted)

def beforeTrailingBlanks (text : Bytes) (r : TaskSyntax) (at_ : Nat) : Bool :=
  (slice text ⟨at_, r.lineStop text⟩).all isBlank &&
    (at_ == r.checkbox.stop || (text[at_ - 1]?).any (fun b => !isBlank b))

def schedEdits (text : Bytes) (r : TaskSyntax) (old : Task) (d : Date) : List Splice :=
  if old.sched.isSome then
    ((meaningTokens text r Meaning.isSched).take 1).map (fun t => ⟨t.arg, formatDate d⟩)
  else
    (((List.range (r.lineStop text + 1)).drop r.checkbox.stop).filter (beforeTrailingBlanks text r) ++
      [r.checkbox.stop]).map (fun at_ => ⟨⟨at_, at_⟩, schedText d⟩)

def dueEdits (text : Bytes) (r : TaskSyntax) (d : Date) : List Splice :=
  ((meaningTokens text r Meaning.isDue).take 1).map (fun t => ⟨t.arg, formatDate d⟩)

def cutEdit (text : Bytes) (t : Token) : Splice :=
  match text[t.span.start - 1]?, text[t.span.stop]? with
  | some prev, some next =>
    if isBlank prev && (isBlank next || isEol next) then ⟨⟨t.span.start - 1, t.span.stop⟩, []⟩
    else ⟨t.span, []⟩
  | some prev, none =>
    if isBlank prev then ⟨⟨t.span.start - 1, t.span.stop⟩, []⟩ else ⟨t.span, []⟩
  | none, _ => ⟨t.span, []⟩

def tokenText : Meaning → Bytes
  | .sched d => [64] ++ schedName ++ [40] ++ formatDate d ++ [41]
  | .due d => [64] ++ dueName ++ [40] ++ formatDate d ++ [41]
  | .repeats (.every i) => [64] ++ everyName ++ [40] ++ formatInterval i ++ [41]
  | .repeats (.after i) => [64] ++ afterName ++ [40] ++ formatInterval i ++ [41]
  | .invalid => []

def places (text : Bytes) (r : TaskSyntax) : List Nat :=
  ((List.range (r.lineStop text + 1)).drop r.checkbox.stop).filter (beforeTrailingBlanks text r) ++
    [r.checkbox.stop]

def insertAt (m : Meaning) (at_ : Nat) : Splice := ⟨⟨at_, at_⟩, 32 :: tokenText m⟩

def ruleEdits (text : Bytes) (r : TaskSyntax) (old : Task) (rule : Rule) : List Splice :=
  if old.rule.isSome then
    ((meaningTokens text r Meaning.isRepeat).take 1).map (fun t => ⟨t.span, tokenText (.repeats rule)⟩)
  else (places text r).map (insertAt (.repeats rule))

def permitted (text : Bytes) (r : TaskSyntax) (old new : Task) : Action → List (List Splice)
  | .done =>
    if old.rule.isNone then [[markAs r 120]]
    else
      match new.sched, new.due with
      | some sched, none => (schedEdits text r old sched).map (fun x => [x])
      | none, some due => (dueEdits text r due).map (fun x => [x])
      | some sched, some due =>
        (schedEdits text r old sched).flatMap (fun x =>
          (dueEdits text r due).map (fun y =>
            if x.span.start ≤ y.span.start then [x, y] else [y, x]))
      | none, none => []
  | .cancel => [[markAs r 45]]
  | .defer _ => (new.sched.toList.flatMap (schedEdits text r old)).map (fun x => [x])
  | .deferDay => (new.sched.toList.flatMap (schedEdits text r old)).map (fun x => [x])
  | .removeInvalid =>
    ((meaningTokens text r Meaning.isInvalid).take 1).map (fun t => [cutEdit text t])
  | .removeRepeat => [(meaningTokens text r Meaning.isRepeat).map (cutEdit text)]
  | .setRepeat rule none => (ruleEdits text r old rule).map (fun x => [x])
  | .setRepeat rule (some d) =>
    if old.rule.isNone && old.sched.isNone then
      (places text r).map (fun at_ => [insertAt (.repeats rule) at_, insertAt (.sched d) at_])
    else
      (ruleEdits text r old rule).flatMap (fun x =>
        (schedEdits text r old d).map (fun y =>
          if x.span.stop ≤ y.span.start then [x, y] else [y, x]))
  | .setDue d =>
    (if old.due.isSome then dueEdits text r d else (places text r).map (insertAt (.due d))).map
      (fun x => [x])

def carried (offset oldLen newLen : Nat) (x : Facts) : Facts :=
  if x.offset < offset then x
  else { x with task := { x.task with loc := ⟨x.task.loc.path, x.offset + newLen - oldLen⟩ } }

def faithful (parse : Parser) (path : Nat) (text : Bytes) (e : Entry) (new : Task)
    (edits : List Splice) : Bool :=
  let next := splice text edits
  isUtf8 next && decide (bomOf next = bomOf text) && decide (new.text = e.task.text) &&
    decide (marksIn next (parse next) = marksIn text (parse text)) &&
    decide ((entriesOf parse path next).map (·.toFacts) =
      (entriesOf parse path text).map (fun x =>
        if x.offset = e.offset then ⟨new, lineAt next e.offset⟩
        else carried e.offset text.length next.length x.toFacts))

def TouchesOnlyCheckboxAndTokens (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date) (a : Action),
    (w parse path file (.act s today a)).verdict.isWritten = true →
    let text := bodyOf file
    ∃ e ∈ entriesOf parse path text, IsStoredTask file (entriesOf parse path text) s e ∧
      lineOk text e.source = true ∧ ∃ new ∈ outcomes e today a,
        ∃ edits ∈ permitted text e.source e.task new a,
          (permitted text e.source e.task new a).find? (faithful parse path text e (reflag new)) =
            some edits ∧
          (w parse path file (.act s today a)).file = bomOf file ++ splice text edits

def ReparseGivesTheActedTask (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date) (a : Action)
    (x : Written), (w parse path file (.act s today a)).verdict = .written x →
    let next := bodyOf (w parse path file (.act s today a)).file
    ∃ e ∈ entriesOf parse path (bodyOf file),
      IsStoredTask file (entriesOf parse path (bodyOf file)) s e ∧ e.task.status = .open_ ∧
      ∃ new ∈ outcomes e today a, ∃ y ∈ entriesOf parse path next,
        y.toFacts = ⟨reflag new, lineAt next e.offset⟩ ∧ y.task.text = e.task.text

def OneTaskPerLine (entries : List Entry) : Prop := (entries.map (·.offset)).Nodup

instance (entries : List Entry) : Decidable (OneTaskPerLine entries) := by
  unfold OneTaskPerLine
  infer_instance

def EverythingElseSurvives (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (q : Request) (x : Written),
    (w parse path file q).verdict = .written x →
    let text := bodyOf file
    let next := bodyOf (w parse path file q).file
    ∃ e ∈ entriesOf parse path text, IsTarget parse path file q e ∧
      isUtf8 (w parse path file q).file = true ∧ x.after = entriesOf parse path next ∧
      marksIn next (parse next) = marksIn text (parse text) ∧
      x.after.length = (entriesOf parse path text).length ∧
      ∀ p ∈ (entriesOf parse path text).zip x.after,
        if p.1.offset = e.offset then p.2.offset = e.offset
        else p.2.toFacts = carried e.offset text.length next.length p.1.toFacts

def EditIsExact (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (q : Request) (x : Written),
    (w parse path file q).verdict = .written x →
    let text := bodyOf (w parse path file q).base
    let next := bodyOf (w parse path file q).file
    let entries := entriesOf parse path text
    (w parse path file q).base = file ∧
    ∃ e ∈ entries, IsTarget parse path file q e ∧
      e.offset < x.edit.start ∧ x.edit.start + x.edit.oldLen ≤ e.offset + e.line.length ∧
      next.take x.edit.start = text.take x.edit.start ∧
      next.drop (x.edit.start + x.edit.newLen) = text.drop (x.edit.start + x.edit.oldLen) ∧
      next.length + x.edit.oldLen = text.length + x.edit.newLen ∧
      entries.map (fun y => x.edit.remap y.offset) = x.after.map (fun y => some y.offset)

def AloneOnItsLine (entries : List Entry) (e : Entry) : Prop :=
  entries.countP (fun o => o.offset == e.offset) = 1

instance (entries : List Entry) (e : Entry) : Decidable (AloneOnItsLine entries e) := by
  unfold AloneOnItsLine
  infer_instance

def PendingActionsFollowTheirTask (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (q : Request) (x : Written) (p : Pending),
    (w parse path file q).verdict = .written x →
    let entries := entriesOf parse path (bodyOf (w parse path file q).base)
    let moved := remapPending path x.edit (x.after.map (·.task)) p
    (∀ y ∈ entries.zip x.after, AloneOnItsLine entries y.1 → p.loc = y.1.task.loc →
      p.text = y.2.task.text → moved = some { p with loc := y.2.task.loc }) ∧
    (p.loc.path = path → ∀ p' ∈ moved, ∃ y ∈ entries.zip x.after,
      p.loc = y.1.task.loc ∧ p' = { p with loc := y.2.task.loc })

def QueuedWritesFollowTheirTask (w : RunFn) (f : FollowFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (q : Request) (s : Stored),
    let r := w parse path file q
    let entries := entriesOf parse path (bodyOf file)
    (r.verdict.isWritten = false → f parse path s r = some s) ∧
    ∀ x, r.verdict = .written x →
      (∀ y ∈ entries.zip x.after, IsStoredTask file entries s y.1 →
        f parse path s r = some ⟨⟨r.file, linesOf (bodyOf r.file)⟩, y.2.offset, y.2.line⟩) ∧
      ((∀ e ∈ entries, ¬ IsStoredTask file entries s e) → f parse path s r = none)

def acrossOutsideEdits (seen : Bytes) (n : Nat) (now : Bytes) : Option Nat :=
  if now = seen then some n
  else
    (linesOf (bodyOf now)).findIdx? (fun line =>
      (linesOf (bodyOf seen))[n]? == some line && copies (bodyOf seen) line == 1 &&
        copies (bodyOf now) line == 1)

def tasksOnLine (parse : Parser) (path : Nat) (file : Bytes) (n : Nat) : List Entry :=
  (entriesOf parse path (bodyOf file)).filter (fun e => lineNumber file e.offset == n)

structure Change where
  path : Nat
  before : Bytes
  after : Bytes
deriving DecidableEq, Repr

def whereIsIt (parse : Parser) (seen : Bytes) (n : Nat) (now : Bytes) : List Change → Option Nat
  | [] => acrossOutsideEdits seen n now
  | write :: later =>
    match acrossOutsideEdits seen n write.before with
    | none => none
    | some m =>
      if (tasksOnLine parse write.path write.before m).length = 1 then
        whereIsIt parse write.after m now later
      else none

inductive Want where
  | act (today : Date) (action : Action)
  | undo (id : Nat)
deriving DecidableEq, Repr

def Want.isAct : Want → Bool
  | .act _ _ => true
  | .undo _ => false

structure Asked where
  id : Nat
  want : Want
  renames : Nat
  shown : Bytes
  line : Option Nat
  refreshes : Nat
  writes : Nat
deriving DecidableEq, Repr

structure History where
  path : Option Nat
  disk : Bytes
  shown : Bytes
  others : State
  renames : Nat
  refreshes : Nat
  asked : List Asked
  writes : List Change
  results : List (Nat × Option Receipt)

def History.waiting (h : History) : List Asked :=
  h.asked.filter (fun q => h.results.all (fun x => x.1 != q.id))

def History.whereIs (parse : Parser) (h : History) (q : Asked) (now : Bytes) : Option Nat :=
  q.line.bind (fun n => whereIsIt parse q.shown n now (h.writes.drop q.writes))

def History.agenda (parse : Parser) (h : History) : State :=
  match h.path with
  | none => h.others
  | some path =>
    let rows := if isUtf8 h.shown then (entriesOf parse path (bodyOf h.shown)).map (·.task) else []
    let rowOf := fun (q : Asked) =>
      (h.whereIs parse q h.shown).bind (fun n =>
        rows.find? (fun t => lineNumber h.shown t.loc.offset == n))
    { h.others with
      disk := h.others.disk ++ rows
      pending := h.others.pending ++
        (h.waiting.filter (fun q => q.refreshes == h.refreshes)).filterMap (fun q =>
          match q.want with
          | .act today a => (rowOf q).map (fun t => ⟨q.id, t.loc, a, today, t.text⟩)
          | .undo _ => none) }

def History.ask (h : History) (want : Want) (line : Option Nat) : History :=
  let id := h.others.nextId
  let ticket := if want.isAct then h.path.toList.map (fun path => (id, path)) else []
  { h with
    asked := h.asked ++ [⟨id, want, h.renames, h.shown, line, h.refreshes, h.writes.length⟩]
    others := { h.others with tickets := h.others.tickets ++ ticket, nextId := id + 1 } }

def History.canUndo (h : History) (q : Asked) : Bool :=
  q.want.isAct && h.results.all (fun x => x != (q.id, none)) &&
    h.asked.all (fun o => o.want != .undo q.id || h.results.contains (o.id, none))

def newFile (r : Result) : Option (Bytes × Receipt) :=
  match r.verdict with
  | .written w => some (r.file, w.receipt)
  | _ => none

def History.turn (parse : Parser) (path : Nat) (h : History) (q : Asked) : Option (Bytes × Receipt) :=
  match q.want with
  | .act today a =>
    match (h.whereIs parse q h.disk).map (tasksOnLine parse path h.disk) with
    | some [e] =>
      newFile (run parse path h.disk
        (.act ⟨⟨h.disk, linesOf (bodyOf h.disk)⟩, e.offset, e.line⟩ today a))
    | _ => none
  | .undo id =>
    match h.results.lookup id with
    | some (some receipt) => newFile (run parse path h.disk (.undo receipt))
    | _ => none

def History.tries (h : History) (q : Asked) : Bool :=
  match q.want with
  | .act _ _ => true
  | .undo id => h.results.any (fun x => x.1 == id && x.2.isSome)

def History.answer (h : History) (asked : List Asked) (receipt : Option Receipt) : History :=
  { h with results := h.results ++ asked.map (fun q => (q.id, receipt)) }

def History.count (h : History) : History :=
  { h with others := { h.others with nextId := h.others.nextId + 1 } }

def History.notice (h : History) : History := { h with shown := h.disk, refreshes := h.refreshes + 1 }

def History.look (h : History) : History := if h.shown = h.disk then h else h.notice

def History.fails (h : History) (q : Asked) : History :=
  let next := h.answer [q] none
  next.answer (next.waiting.filter (fun o =>
    o.want.isAct && h.tries q && o.refreshes == q.refreshes && o.line == q.line)) none

def History.writesFor (parse : Parser) (path : Nat) (h : History) (q : Asked) (now : Bytes)
    (receipt : Receipt) : History :=
  let written : History := { h with
    disk := now
    shown := now
    writes := h.writes ++ [⟨path, h.disk, now⟩] }
  let next := written.answer [q] (some receipt)
  let told := next.answer (next.waiting.filter (fun o =>
    o.want.isAct && (next.whereIs parse o now).isNone)) none
  if q.renames = h.renames then told else told.count

def History.next (parse : Parser) (h : History) (e : Event) : History :=
  match e, h.path with
  | .click offset a, some path =>
    match actOn true true (h.agenda parse).display h.others.today ⟨path, offset⟩ a with
    | .updated _ => h.ask (.act h.others.today a) (some (lineNumber h.shown offset))
    | .refused _ => h
  | .undo id, path =>
    match h.asked.find? (fun q => q.id == id && h.canUndo q) with
    | none => h
    | some q =>
      let next := h.ask (.undo id) (h.whereIs parse q h.shown)
      if path.isNone then next.answer next.waiting none else next
  | .date today, _ => { h with others := { h.others with today := today } }
  | .outside file, some _ => { h with disk := file }
  | .noticed, some _ => h.notice
  | .renamed to left, some path =>
    { h with
      path := some to
      others := { h.others with
        disk := (h.others.disk ++ left.toList.flatMap (tasksOf parse path)).filter
          (fun t => t.loc.path != to)
        pending := h.others.pending.filter (fun p => p.loc.path != to) }
      renames := h.renames + 1
      refreshes := h.refreshes + 1 }
  | .deleted left, some path =>
    { h.answer h.waiting none with
      path := none
      others := { h.others with
        disk := h.others.disk ++ left.toList.flatMap (tasksOf parse path) } }
  | .write, some path =>
    match h.waiting with
    | [] => h
    | q :: _ =>
      match h.turn parse path q with
      | some (now, receipt) => h.look.writesFor parse path q now receipt
      | none => h.look.fails q
  | .writeError, some _ =>
    match h.waiting with
    | [] => h
    | q :: _ => h.look.fails q
  | .readError, some _ =>
    match h.waiting with
    | [] => h
    | q :: _ => h.fails q
  | .elsewhere op, path =>
    if aboutOther path h.others.tickets op then { h with others := specStep h.others op } else h
  | .countedElsewhere, _ => h.count
  | _, none => h

def history (parse : Parser) (path : Nat) (file : Bytes) (start : State) (events : List Event) :
    History :=
  let others := { start with disk := start.disk.filter (fun t => t.loc.path != path) }
  events.foldl (History.next parse) ⟨some path, file, file, others, 0, 0, [], [], []⟩

def History.told (h : History) : List (Nat × Bool) := h.results.map (fun x => (x.1, x.2.isSome))

def History.saves (h : History) : List (Nat × Bytes) := h.writes.map (fun x => (x.path, x.after))

def StartsFrom (parse : Parser) (path : Nat) (file : Bytes) (start : State) : Prop :=
  start.disk.filter (fun t => t.loc.path == path) = tasksOf parse path file ∧
    (∀ p ∈ start.pending, p.loc.path ≠ path ∧ p.id < start.nextId) ∧
    (start.pending.map (·.id)).Nodup ∧
    ∀ t ∈ start.tickets, t.1 < start.nextId

instance (parse : Parser) (path : Nat) (file : Bytes) (start : State) :
    Decidable (StartsFrom parse path file start) := by
  unfold StartsFrom
  infer_instance

def DoesExactlyWhatWasClicked (go : SessionFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (start : State) (events : List Event),
    StartsFrom parse path file start →
    let s := go parse path file start events
    let h := history parse path file start events
    s.path = h.path ∧ s.disk = h.disk ∧ s.saves = h.saves ∧ s.told = h.told

def SameFor (notes : Nat → Bool) (a b : State) : Prop :=
  a.disk.filter (fun t => notes t.loc.path) = b.disk.filter (fun t => notes t.loc.path) ∧
    a.pending.filter (fun p => notes p.loc.path) = b.pending.filter (fun p => notes p.loc.path)

instance (notes : Nat → Bool) (a b : State) : Decidable (SameFor notes a b) := by
  unfold SameFor
  infer_instance

def notesIn (st : State) : List Nat := st.disk.map (·.loc.path) ++ st.pending.map (·.loc.path)

def SameAgenda (a b : State) : Prop :=
  (∀ note ∈ notesIn a ++ notesIn b, SameFor (fun f => f == note) a b) ∧
    (a.today, a.tickets, a.nextId) = (b.today, b.tickets, b.nextId)

instance (a b : State) : Decidable (SameAgenda a b) := by
  unfold SameAgenda
  infer_instance

def ShowsTheFileAndWhatWaits (go : SessionFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (start : State) (events : List Event),
    StartsFrom parse path file start →
    SameAgenda (go parse path file start events).agenda
      ((history parse path file start events).agenda parse)

def AgendaFollowsTheFile (w : RunFn) (f : FeedFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (held file : Bytes) (q : Request) (id : Nat) (st : State),
    ticketPathOk st.tickets id path = true → (∀ p ∈ st.pending, p.id = id → p.loc.path = path) →
    st.disk.filter (fun t => t.loc.path == path) = tasksOf parse path held →
    let r := w parse path file q
    let st' := (f parse path held id r).foldl specStep st
    st'.disk.filter (fun t => t.loc.path == path) = tasksOf parse path r.file ∧
    st'.disk.filter (fun t => t.loc.path != path) = st.disk.filter (fun t => t.loc.path != path) ∧
    (st'.today, st'.tickets, st'.nextId) = (st.today, st.tickets, st.nextId) ∧
    st'.pending.filter (fun p => p.loc.path != path) =
      st.pending.filter (fun p => p.loc.path != path) ∧
    (held ≠ file → ∀ p ∈ st'.pending, p.loc.path ≠ path) ∧
    (held = file → st'.pending = match r.verdict with
      | .written x =>
        (st.pending.filter (fun p => p.id != id)).filterMap
          (remapPending path x.edit (x.after.map (·.task)))
      | _ => dropFrom st.pending id)

def EveryResultIsReportedOnce (w : RunFn) (f : FeedFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (held file : Bytes) (q : Request) (id : Nat),
    let r := w parse path file q
    (f parse path held id r).filterMap reported = [(id, r.verdict.isWritten)] ∧
    (OneTaskPerLine (entriesOf parse path (bodyOf file)) → (f parse path held id r).all opWF = true)

def UnchangedUnlessWritten (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (q : Request),
    (w parse path file q).base = file ∧
      ((w parse path file q).verdict.isWritten = false → (w parse path file q).file = file)

def ActVerdictIsExact (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date) (a : Action),
    let text := bodyOf file
    let verdict := (w parse path file (.act s today a)).verdict
    let entries := entriesOf parse path text
    (verdict = .aborted .notUtf8 ↔ isUtf8 file = false) ∧
    (verdict = .aborted .notFound ↔ isUtf8 file = true ∧ ∀ e ∈ entries, ¬ Candidate file s e) ∧
    (verdict = .aborted .ambiguous ↔ isUtf8 file = true ∧ (∃ e ∈ entries, Candidate file s e) ∧
      ∀ e ∈ entries, ¬ IsStoredTask file entries s e) ∧
    (∀ why, verdict = .refused why ↔ isUtf8 file = true ∧
      ∃ e ∈ entries, IsStoredTask file entries s e ∧
        actOn true true [e.task] today e.task.loc a = .refused why) ∧
    (verdict = .aborted .unsafeEdit ↔ isUtf8 file = true ∧
      ∃ e ∈ entries, IsStoredTask file entries s e ∧ ∃ new ∈ outcomes e today a,
        lineOk text e.source = false ∨
          ∀ edits ∈ permitted text e.source e.task new a,
            faithful parse path text e (reflag new) edits = false)

def UndoVerdictIsExact (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (rc : Receipt),
    let text := bodyOf file
    let verdict := (w parse path file (.undo rc)).verdict
    let entries := entriesOf parse path text
    (verdict = .aborted .notUtf8 ↔ isUtf8 file = false) ∧
    (verdict = .aborted .notFound ↔ isUtf8 file = true ∧
      ∀ at_ ∈ spots rc text, entries.countP (fun e => e.offset == at_) ≠ 1) ∧
    verdict ≠ .aborted .ambiguous ∧ (∀ why, verdict ≠ .refused why) ∧
    (verdict = .aborted .unsafeEdit ↔ isUtf8 file = true ∧
      ∃ e ∈ entries, AloneOnItsLine entries e ∧ spots rc text = [e.offset] ∧
        let edits := rc.back.map (slide rc.offset e.offset)
        (insideLine text e.offset edits &&
          faithful parse path text e { rc.task with loc := e.task.loc } edits) = false)

def UndoRestoresTheFile (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date) (a : Action)
    (x : Written), (w parse path file (.act s today a)).verdict = .written x →
    let wrote := (w parse path file (.act s today a)).file
    let back := w parse path wrote (.undo x.receipt)
    back.verdict.isWritten = true ∧ back.file = file ∧ x.receipt.text = bodyOf wrote ∧
    ∃ e ∈ entriesOf parse path (bodyOf file),
      IsStoredTask file (entriesOf parse path (bodyOf file)) s e ∧
      x.receipt.offset = e.offset ∧ x.receipt.task = e.task

def UndoRestoresOnlyItsOwnLine (w : RunFn) : Prop :=
  ∀ (parse parse' : Parser) (path path' : Nat) (file later : Bytes) (s : Stored) (today : Date)
    (a : Action) (x : Written), (w parse path file (.act s today a)).verdict = .written x →
    (w parse' path' later (.undo x.receipt)).verdict.isWritten = true →
    let wrote := bodyOf (w parse path file (.act s today a)).file
    let now := bodyOf later
    ∃ e ∈ entriesOf parse path (bodyOf file),
      IsStoredTask file (entriesOf parse path (bodyOf file)) s e ∧
      let line := lineAt wrote e.offset
      copies now line = copies wrote line ∧
      ∃ at_ ∈ List.range (now.length + 1), IsLineAt now at_ line ∧
        (now.take at_ = wrote.take e.offset ∨
          now.drop (at_ + line.length) = wrote.drop (e.offset + line.length)) ∧
        (w parse' path' later (.undo x.receipt)).file =
          bomOf later ++ now.take at_ ++ s.line ++ now.drop (at_ + line.length)

def UndoGivesBackTheTask (w : RunFn) : Prop :=
  ∀ (parse parse' : Parser) (path path' : Nat) (file later : Bytes) (s : Stored) (today : Date)
    (a : Action) (x y : Written), (w parse path file (.act s today a)).verdict = .written x →
    (w parse' path' later (.undo x.receipt)).verdict = .written y →
    ∃ e ∈ entriesOf parse path (bodyOf file),
      IsStoredTask file (entriesOf parse path (bodyOf file)) s e ∧
      ∃ t ∈ (entriesOf parse' path' (bodyOf later)).zip y.after,
        IsTarget parse' path' later (.undo x.receipt) t.1 ∧ t.2.line = s.line ∧
        t.2.task = { e.task with loc := t.1.task.loc }

def underBom : Request → Request
  | .act s today a => .act { s with seen := { s.seen with file := bom ++ s.seen.file } } today a
  | .undo rc => .undo rc

def BomIsTransparent (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (text : Bytes) (q : Request), bomOf text = [] →
    w parse path (bom ++ text) (underBom q) =
      ⟨bom ++ text, bom ++ (w parse path text q).file, (w parse path text q).verdict⟩

def shiftSpan (edits : List Splice) (s : Span) : Span :=
  let earlier := edits.filter (fun e => decide (e.span.stop ≤ s.start))
  let move := fun pos => pos + (earlier.map (·.put.length)).sum -
    (earlier.map (fun e => e.span.stop - e.span.start)).sum
  ⟨move s.start, move s.stop⟩

def shiftToken (edits : List Splice) (t : Token) : Token :=
  ⟨shiftSpan edits t.span, shiftSpan edits t.name, shiftSpan edits t.arg⟩

def shiftTask (edits : List Splice) (r : TaskSyntax) : TaskSyntax :=
  { r with
    checkbox := shiftSpan edits r.checkbox
    tokens := r.tokens.map (shiftToken edits)
    priorities := r.priorities.map (fun p => (shiftSpan edits p.1, p.2)) }

def insertedToken (s : Splice) : Option Token :=
  if s.span.start = s.span.stop then
    let at_ := s.span.start
    some ⟨⟨at_ + 1, at_ + 19⟩, ⟨at_ + 2, at_ + 7⟩, ⟨at_ + 8, at_ + 18⟩⟩
  else none

def actedStatus (old : Task) (status : Status) : Action → Status
  | .done => if old.rule.isNone then .done else status
  | .cancel => .cancelled
  | _ => status

def cuts (e : Splice) (t : Token) : Bool :=
  e.put.isEmpty && decide (e.span.start ≤ t.span.start) && decide (t.span.stop ≤ e.span.stop)

def actedSyntax (r : TaskSyntax) (old : Task) (a : Action) (edits : List Splice) : TaskSyntax :=
  let kept := r.tokens.filter (fun t => !edits.any (fun e => cuts e t))
  let added := edits.filterMap insertedToken
  let early := kept.filter (fun t => added.all (fun n => decide (t.span.stop < n.span.start)))
  let late := kept.filter (fun t => !added.all (fun n => decide (t.span.stop < n.span.start)))
  { shiftTask edits r with
    status := actedStatus old r.status a
    tokens := early.map (shiftToken edits) ++ added ++ late.map (shiftToken edits) }

def landings (added removed : Nat) : List Splice → List (Nat × Bytes)
  | [] => []
  | s :: rest =>
    (s.span.start + added - removed, s.put) ::
      landings (added + s.put.length) (removed + (s.span.stop - s.span.start)) rest

def writtenToken (at_ : Nat) (put : Bytes) : Option Token :=
  let start := at_ + (put.takeWhile (· != 64)).length
  let stop := at_ + put.length
  let nameStop := start + 1 + (((put.dropWhile (· != 64)).drop 1).takeWhile lowercase).length
  if put.contains 64 then
    some ⟨⟨start, stop⟩, ⟨start + 1, nameStop⟩, ⟨nameStop + 1, stop - 1⟩⟩
  else none

def placeToken (tokens : List Token) (new : Token) : List Token :=
  tokens.filter (fun t => decide (t.span.stop ≤ new.span.start)) ++
    new :: tokens.filter (fun t => !decide (t.span.stop ≤ new.span.start))

def setSyntax (r : TaskSyntax) (edits : List Splice) : TaskSyntax :=
  let kept := r.tokens.filter (fun t => edits.all (fun e => e.span != t.span))
  let written := (landings 0 0 edits).filterMap (fun x => writtenToken x.1 x.2)
  { shiftTask edits r with tokens := written.foldl placeToken (kept.map (shiftToken edits)) }

def setsTokens : Action → Bool
  | .setRepeat _ _ => true
  | .setDue _ => true
  | _ => false

def syntaxAfter (r : TaskSyntax) (old : Task) (a : Action) (edits : List Splice) : TaskSyntax :=
  if setsTokens a then setSyntax r edits else actedSyntax r old a edits

def SeesOnlyTheEdit (parse : Parser) (text : Bytes) (r : TaskSyntax) (old : Task) (a : Action)
    (edits : List Splice) : Prop :=
  parse (splice text edits) =
    ⟨(parse text).tasks.map (fun x => if x = r then syntaxAfter r old a edits else shiftTask edits x),
      (parse text).marks.map (fun m => { m with spans := m.spans.map (shiftSpan edits) })⟩

instance (parse : Parser) (text : Bytes) (r : TaskSyntax) (old : Task) (a : Action)
    (edits : List Splice) : Decidable (SeesOnlyTheEdit parse text r old a edits) := by
  unfold SeesOnlyTheEdit
  infer_instance

def priorityText : Priority → Bytes
  | .high => [33, 104, 105, 103, 104]
  | .med => [33, 109, 101, 100]
  | .low => [33, 108, 111, 119]
  | .none_ => []

def taskOk (text : Bytes) (r : TaskSyntax) : Bool :=
  lineOk text r && r.tokens.all (tokenOk text) &&
    decide (r.tokens.Pairwise (fun a b => a.span.stop ≤ b.span.start)) &&
    r.priorities.all (fun p => slice text p.1 == priorityText p.2)

def clearOf (text : Bytes) (edits : List Splice) (s : Span) : Bool :=
  decide (s.start ≤ s.stop) && decide (s.stop ≤ text.length) &&
    edits.all (fun e => decide (e.span.stop ≤ s.start) ||
      (decide (s.start < e.span.start) && decide (s.stop ≤ e.span.start)))

def tokenSpans (t : Token) : List Span := [t.span, t.name, t.arg]

def taskSpans (r : TaskSyntax) : List Span :=
  r.checkbox :: r.tokens.flatMap tokenSpans ++ r.priorities.map (·.1)

def changesToken (a : Action) (e : Splice) (t : Token) : Bool :=
  if setsTokens a then t.arg == e.span || t.span == e.span else cuts e t || t.arg == e.span

def editStandsAlone (text : Bytes) (parsed : Parsed) (r : TaskSyntax) (a : Action)
    (edits : List Splice) : Bool :=
  (parsed.tasks.all (fun x => x == r || (taskSpans x).all (clearOf text edits))) &&
    r.priorities.all (fun p => clearOf text edits p.1) &&
    r.tokens.all (fun t => edits.any (fun e => changesToken a e t) ||
      (tokenSpans t).all (clearOf text edits)) &&
    parsed.marks.all (fun m => m.spans.all (clearOf text edits))

def intervalInRange (i : Interval) : Prop := 1 ≤ i.count ∧ i.count ≤ maxCount

instance (i : Interval) : Decidable (intervalInRange i) := by
  unfold intervalInRange
  infer_instance

def actionInRange : Action → Prop
  | .defer d => InRange d
  | .setRepeat rule sched => intervalInRange (ruleInterval rule) ∧ ∀ d ∈ sched, InRange d
  | .setDue d => InRange d
  | _ => True

instance (a : Action) : Decidable (actionInRange a) := by
  cases a <;> unfold actionInRange <;> infer_instance

def WritesWhenTheParserSeesOnlyTheEdit (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date) (a : Action)
    (e : Entry) (new : Task) (edits : List Splice),
    let text := bodyOf file
    isUtf8 file = true → IsStoredTask file (entriesOf parse path text) s e →
    taskOk text e.source = true → InRange today → actionInRange a → new ∈ outcomes e today a →
    edits ∈ permitted text e.source e.task new a →
    editStandsAlone text (parse text) e.source a edits = true →
    SeesOnlyTheEdit parse text e.source e.task a edits →
    (w parse path file (.act s today a)).verdict.isWritten = true

def asked : Action → List Meaning
  | .setRepeat rule sched => .repeats rule :: sched.toList.map .sched
  | .setDue d => [.due d]
  | _ => []

def sameKind : Meaning → Meaning → Bool
  | .sched _ => Meaning.isSched
  | .due _ => Meaning.isDue
  | .repeats _ => Meaning.isRepeat
  | .invalid => Meaning.isInvalid

def validTokens (text : Bytes) (r : TaskSyntax) (m : Meaning) : List Token :=
  meaningTokens text r (sameKind m)

def WritesTheTask (w : RunFn) (parse : Parser) (path : Nat) (file : Bytes) (s : Stored)
    (today : Date) (a : Action) (before after : Entry) : Prop :=
  let entries := entriesOf parse path (bodyOf file)
  let next := bodyOf (w parse path file (.act s today a)).file
  (w parse path file (.act s today a)).verdict.isWritten = true ∧
    (before, after) ∈ entries.zip (entriesOf parse path next) ∧ IsStoredTask file entries s before

instance (w : RunFn) (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date)
    (a : Action) (before after : Entry) :
    Decidable (WritesTheTask w parse path file s today a before after) := by
  unfold WritesTheTask
  infer_instance

def TheNewValueCounts (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date) (a : Action)
    (before after : Entry), WritesTheTask w parse path file s today a before after →
    let next := bodyOf (w parse path file (.act s today a)).file
    ∀ m ∈ asked a, (validTokens next after.source m).head?.bind (meaning next) = some m

def ReadsTheEditAlone (parse : Parser) (path : Nat) (text : Bytes) (e : Entry) (today : Date)
    (a : Action) : Prop :=
  ∀ new ∈ outcomes e today a, ∀ edits ∈ permitted text e.source e.task new a,
    faithful parse path text e (reflag new) edits = true →
    editStandsAlone text (parse text) e.source a edits = true ∧
      SeesOnlyTheEdit parse text e.source e.task a edits

instance (parse : Parser) (path : Nat) (text : Bytes) (e : Entry) (today : Date) (a : Action) :
    Decidable (ReadsTheEditAlone parse path text e today a) := by
  unfold ReadsTheEditAlone
  infer_instance

def AddsNoSecondToken (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date) (a : Action)
    (before after : Entry), WritesTheTask w parse path file s today a before after →
    let text := bodyOf file
    let next := bodyOf (w parse path file (.act s today a)).file
    taskOk text before.source = true → ReadsTheEditAlone parse path text before today a →
    ∀ m ∈ asked a, (validTokens next after.source m).length =
      max 1 (validTokens text before.source m).length

def LeavesTheRestOfTheTask (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date) (a : Action)
    (before after : Entry), WritesTheTask w parse path file s today a before after →
    let old := before.task
    let new := after.task
    (∀ rule sched, a = .setRepeat rule sched →
      new.due = old.due ∧ (sched = none → new.sched = old.sched)) ∧
    (∀ d, a = .setDue d → new.sched = old.sched ∧ new.rule = old.rule) ∧
    (setsTokens a = true → (new.loc, new.status, new.prio, new.invalid, new.text) =
      (old.loc, old.status, old.prio, old.invalid, old.text))

def outside (text : Bytes) (spans : List Span) : Bytes :=
  (text.zipIdx.filter (fun x => !spans.any (fun s => decide (s.start ≤ x.2 ∧ x.2 < s.stop)))).map
    (·.1)

def OnlyTheTokensChange (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date) (a : Action)
    (before after : Entry), WritesTheTask w parse path file s today a before after →
    setsTokens a = true →
    let text := bodyOf file
    let result := (w parse path file (.act s today a)).file
    let next := bodyOf result
    let first := fun m => (validTokens text before.source m).head?
    bomOf result = bomOf file ∧
    ∃ spans : List Span,
      spans.map (slice next) =
        (asked a).map (fun m => (if (first m).isNone then [32] else []) ++ tokenText m) ∧
      (∀ x ∈ spans, before.offset < x.start ∧ x.stop ≤ before.offset + after.line.length) ∧
      outside next spans = outside text (((asked a).filterMap first).map (·.span))

def RefusalChangesNothing (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date) (a : Action),
    setsTokens a = true →
    let r := w parse path file (.act s today a)
    (∀ why, r.verdict = .refused why → why = .notOnAgenda) ∧
    (r.verdict.isWritten = false → r.file = file)

def NeverWritesAnImpossibleValue (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date) (a : Action),
    setsTokens a = true → ¬ actionInRange a →
    (w parse path file (.act s today a)).verdict.isWritten = false

def IntervalsRoundTrip (read : Bytes → Option Interval) (write : Interval → Bytes) : Prop :=
  (∀ i : Interval, intervalInRange i → read (write i) = some i) ∧
    (∀ (arg : Bytes) (i : Interval), read arg = some i → intervalInRange i ∧ write i = arg)

def DatesRoundTrip (read : Bytes → Option Date) (write : Date → Bytes) : Prop :=
  (∀ d : Date, InRange d → read (write d) = some d) ∧
    (∀ (arg : Bytes) (d : Date), read arg = some d → InRange d ∧ write d = arg)

end AnthologyWriteback
