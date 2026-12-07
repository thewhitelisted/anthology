import StrataModel.Steps
import StrataWriteback.Model

namespace StrataWriteback

open Strata StrataAgenda
open StrataParse (Span)

abbrev LocateFn := Bytes → List Entry → Stored → Located

abbrev ReadFn := Parser → Nat → Bytes → List Entry

abbrev RunFn := Parser → Nat → Bytes → Request → Result

abbrev FollowFn := Parser → Nat → Stored → Result → Option Stored

abbrev KeepFn := Parser → Nat → Request → Result → Request → Option Request

abbrev SessionFn := Parser → Nat → Bytes → Date → List Event → Session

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

def carried (offset oldLen newLen : Nat) (x : Facts) : Facts :=
  if x.offset < offset then x
  else { x with task := { x.task with loc := ⟨x.task.loc.path, x.offset + newLen - oldLen⟩ } }

def faithful (parse : Parser) (path : Nat) (text : Bytes) (e : Entry) (new : Task)
    (edits : List Splice) : Bool :=
  let next := splice text edits
  isUtf8 next && decide (bomOf next = bomOf text) &&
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

def FailureDropsOnlyTheSameTask (k : KeepFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (first : Request) (r : Result),
    (∀ rc, k parse path first r (.undo rc) = some (.undo rc)) ∧
    (r.verdict.isWritten = false → ∀ (s : Stored) (today : Date) (a : Action),
      k parse path first r (.act s today a) =
        if first.stored = some s then none else some (.act s today a))

def lineNumber (file : Bytes) (offset : Nat) : Nat := ((bodyOf file).take offset).countP isEol

def acrossOutsideEdits (seen : Bytes) (n : Nat) (now : Bytes) : Option Nat :=
  if now = seen then some n
  else
    (linesOf (bodyOf now)).findIdx? (fun line =>
      (linesOf (bodyOf seen))[n]? == some line && copies (bodyOf seen) line == 1 &&
        copies (bodyOf now) line == 1)

def whereIsIt (seen : Bytes) (n : Nat) (now : Bytes) : List Happened → Option Nat
  | [] => acrossOutsideEdits seen n now
  | .ran _ r :: later =>
    if r.verdict.isWritten then
      (acrossOutsideEdits seen n r.base).bind (fun m => whereIsIt r.file m now later)
    else whereIsIt seen n now later
  | _ :: later => whereIsIt seen n now later

def OnlyLineChanged (n : Nat) (file next : Bytes) : Prop :=
  (linesOf (bodyOf next)).eraseIdx n = (linesOf (bodyOf file)).eraseIdx n

instance (n : Nat) (file next : Bytes) : Decidable (OnlyLineChanged n file next) := by
  unfold OnlyLineChanged
  infer_instance

def ActionsEditOnlyTheClickedTask (go : SessionFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (today : Date) (events : List Event)
    (before between after : List Happened) (id : Nat) (held : Bytes) (offset : Nat) (r : Result),
    (go parse path file today events).log =
      before ++ [.clicked id held offset] ++ between ++ [.ran id r] ++ after →
    r.verdict.isWritten = true →
    ∃ n ∈ whereIsIt held (lineNumber held offset) r.base between, OnlyLineChanged n r.base r.file

def Event.isOutside : Event → Bool
  | .outside _ => true
  | _ => false

def clickedLine (log : List Happened) (id : Nat) : Option Nat :=
  log.findSome? (fun x =>
    match x with
    | .clicked k held offset => if k = id then some (lineNumber held offset) else none
    | _ => none)

def ranWith (wrote : Bool) (log : List Happened) : List Nat :=
  log.filterMap (fun x =>
    match x with
    | .ran id r => if r.verdict.isWritten = wrote then some id else none
    | _ => none)

def StrataAloneCancelsNothing (go : SessionFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (today : Date) (events : List Event),
    OneTaskPerLine (entriesOf parse path (bodyOf file)) →
    events.all (fun e => !e.isOutside) = true →
    let log := (go parse path file today events).log
    (∀ id r, .ran id r ∈ log → (clickedLine log id).isSome = true →
      r.verdict ≠ .aborted .notFound ∧ r.verdict ≠ .aborted .ambiguous) ∧
    ∀ id, .told id false ∈ log → ∃ k ∈ ranWith false log,
      k = id ∨ k < id ∧ ∃ n ∈ clickedLine log k, clickedLine log id = some n

def EveryActionGetsOneResult (go : SessionFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (today : Date) (events : List Event),
    let s := go parse path file today events
    let waiting := s.queue.map (·.id)
    (∀ p ∈ s.agenda.pending, p.id ∈ waiting) ∧
    ∀ id, s.log.count (.told id true) + s.log.count (.told id false) + waiting.count id =
        (if id < s.agenda.nextId then 1 else 0) ∧
      s.log.count (.told id true) = (ranWith true s.log).count id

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

def SeesOnlyTheEdit (parse : Parser) (text : Bytes) (r : TaskSyntax) (old : Task) (a : Action)
    (edits : List Splice) : Prop :=
  parse (splice text edits) =
    ⟨(parse text).tasks.map (fun x => if x = r then actedSyntax r old a edits else shiftTask edits x),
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

def editStandsAlone (text : Bytes) (parsed : Parsed) (r : TaskSyntax) (edits : List Splice) : Bool :=
  (parsed.tasks.all (fun x => x == r || (taskSpans x).all (clearOf text edits))) &&
    r.priorities.all (fun p => clearOf text edits p.1) &&
    r.tokens.all (fun t => edits.any (fun e => cuts e t || t.arg == e.span) ||
      (tokenSpans t).all (clearOf text edits)) &&
    parsed.marks.all (fun m => m.spans.all (clearOf text edits))

def deferInRange : Action → Prop
  | .defer d => InRange d
  | _ => True

instance (a : Action) : Decidable (deferInRange a) := by
  cases a <;> unfold deferInRange <;> infer_instance

def WritesWhenTheParserSeesOnlyTheEdit (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date) (a : Action)
    (e : Entry) (new : Task) (edits : List Splice),
    let text := bodyOf file
    isUtf8 file = true → IsStoredTask file (entriesOf parse path text) s e →
    taskOk text e.source = true → InRange today → deferInRange a → new ∈ outcomes e today a →
    edits ∈ permitted text e.source e.task new a →
    editStandsAlone text (parse text) e.source edits = true →
    SeesOnlyTheEdit parse text e.source e.task a edits →
    (w parse path file (.act s today a)).verdict.isWritten = true

def DatesRoundTrip (read : Bytes → Option Date) (write : Date → Bytes) : Prop :=
  (∀ d : Date, InRange d → read (write d) = some d) ∧
    (∀ (arg : Bytes) (d : Date), read arg = some d → InRange d ∧ write d = arg)

end StrataWriteback
