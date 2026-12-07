import StrataWriteback.Model

namespace StrataWriteback

open Strata StrataAgenda
open StrataParse (Span)

abbrev LocateFn := Note → Stored → Located

abbrev NoteFn := Parser → Nat → Bytes → Note

abbrev RunFn := Parser → Nat → Bytes → Request → Result

abbrev FeedFn := Parser → Nat → Bytes → Nat → Result → List Op

def OneTaskPerLine (entries : List Entry) : Prop := (entries.map (·.offset)).Nodup

instance (entries : List Entry) : Decidable (OneTaskPerLine entries) := by
  unfold OneTaskPerLine
  infer_instance

def Stands (n : Note) (s : Stored) : Prop := ∀ h ∈ s.heading, h ∈ n.headings

instance (n : Note) (s : Stored) : Decidable (Stands n s) := by
  unfold Stands
  infer_instance

def Counts (n : Note) (s : Stored) (e : Entry) : Prop :=
  e ∈ n.entries ∧ e.line = s.line ∧ (Stands n s → e.heading = s.heading)

instance (n : Note) (s : Stored) (e : Entry) : Decidable (Counts n s e) := by
  unfold Counts
  infer_instance

def Nearest (n : Note) (s : Stored) (e : Entry) : Prop :=
  Counts n s e ∧ ∀ o ∈ n.entries, Counts n s o →
    (e.offset - s.offset) + (s.offset - e.offset) ≤ (o.offset - s.offset) + (s.offset - o.offset)

instance (n : Note) (s : Stored) (e : Entry) : Decidable (Nearest n s e) := by
  unfold Nearest
  infer_instance

def FollowsLocateRule (loc : LocateFn) : Prop :=
  ∀ (n : Note) (s : Stored), n.entries.Nodup →
    (loc n s = .notFound ↔ ∀ e ∈ n.entries, ¬ Counts n s e) ∧
    (∀ e, loc n s = .found e ↔ Nearest n s e ∧ ∀ o ∈ n.entries, Nearest n s o → o = e) ∧
    (loc n s = .ambiguous ↔
      ∃ e ∈ n.entries, ∃ o ∈ n.entries, e ≠ o ∧ Nearest n s e ∧ Nearest n s o)

def ChosenStaysUnderHeading (loc : LocateFn) : Prop :=
  ∀ (n : Note) (s : Stored) (e : Entry), loc n s = .found e →
    e ∈ n.entries ∧ e.line = s.line ∧ (Stands n s → e.heading = s.heading)

def IgnoresOtherSections (loc : LocateFn) : Prop :=
  ∀ (n n' : Note) (s : Stored), Stands n s → Stands n' s →
    n.entries.filter (fun e => e.line == s.line && e.heading == s.heading) =
      n'.entries.filter (fun e => e.line == s.line && e.heading == s.heading) →
    loc n s = loc n' s

def OffsetWins (loc : LocateFn) : Prop :=
  ∀ (n : Note) (s : Stored) (e : Entry), OneTaskPerLine n.entries →
    Counts n s e → e.offset = s.offset → loc n s = .found e

def IgnoresScanOrder (loc : LocateFn) : Prop :=
  ∀ (headings : List Bytes) (entries entries' : List Entry) (s : Stored), entries.Perm entries' →
    loc ⟨headings, entries⟩ s = loc ⟨headings, entries'⟩ s

def UniqueLineFoundAtAnyOffset (loc : LocateFn) : Prop :=
  ∀ (n : Note) (s : Stored) (e : Entry) (offset : Nat), n.entries.Nodup →
    Counts n s e → (∀ o ∈ n.entries, Counts n s o → o = e) →
    loc n { s with offset := offset } = .found e

def UnderHeading (text : Bytes) (headings : List HeadingSyntax) (offset : Nat) (t : Bytes) : Prop :=
  ∃ h ∈ headings, headingText text h = t ∧ h.span.start < offset ∧
    ∀ o ∈ headings, o.span.start < offset → o.span.start ≤ h.span.start

instance (text : Bytes) (headings : List HeadingSyntax) (offset : Nat) (t : Bytes) :
    Decidable (UnderHeading text headings offset t) := by
  unfold UnderHeading
  infer_instance

def HeadingIsNearestAbove (read : NoteFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (text : Bytes),
    (read parse path text).headings = (parse text).headings.map (headingText text) ∧
    ∀ e ∈ (read parse path text).entries,
      (e.heading = none → ∀ h ∈ (parse text).headings, e.offset ≤ h.span.start) ∧
      ∀ t ∈ e.heading, UnderHeading text (parse text).headings e.offset t

def IsLineAt (text : Bytes) (start : Nat) (line : Bytes) : Prop :=
  start ≤ text.length ∧ text = text.take start ++ line ++ text.drop (start + line.length) ∧
    line.all (fun b => !isEol b) = true ∧
    (text.drop (start + line.length)).head?.all isEol = true ∧
    (start = 0 ∨ (text.take start).getLast?.any isEol = true)

instance (text : Bytes) (start : Nat) (line : Bytes) : Decidable (IsLineAt text start line) := by
  unfold IsLineAt
  infer_instance

def EntryIsItsWholeLine (read : NoteFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (text : Bytes),
    (read parse path text).entries.map (·.source) = (parse text).tasks ∧
    ∀ e ∈ (read parse path text).entries, e.task.loc.path = path ∧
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

def FirstValidTokenCounts (read : NoteFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (text : Bytes), ∀ e ∈ (read parse path text).entries,
    let onLine := e.source.tokens.filter (fun t =>
      decide (e.source.checkbox.stop ≤ t.span.start ∧ t.span.stop ≤ e.offset + e.line.length))
    onLine.Pairwise (fun a b => a.span.start < b.span.start) →
    FirstCounts text onLine Meaning.isSched (e.task.sched.map .sched) ∧
    FirstCounts text onLine Meaning.isDue (e.task.due.map .due) ∧
    FirstCounts text onLine Meaning.isRepeat (e.task.rule.map .repeats) ∧
    e.task.invalid = onLine.countP (fun t => (meaning text t).any Meaning.isInvalid) ∧
    e.task.status = e.source.status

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

def TitleIsTheVisibleWords (read : NoteFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (text : Bytes), ∀ e ∈ (read parse path text).entries,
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
  | .act s _ _ => locate (noteOf parse path (bodyOf file)) s = .found e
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
    ∃ e ∈ (noteOf parse path (bodyOf file)).entries, IsTarget parse path file q e ∧
      OnlyLineChanges file (w parse path file q).file e.offset (lineOf q)

def StaysUnderTheStoredHeading (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date) (a : Action),
    (w parse path file (.act s today a)).verdict.isWritten = true →
    let text := bodyOf file
    let headings := (parse text).headings
    ∃ r ∈ (parse text).tasks, r.status = .open_ ∧
      OnlyLineChanges file (w parse path file (.act s today a)).file (r.lineStart text) s.line ∧
      (s.heading = none → ∀ h ∈ headings, r.lineStart text ≤ h.span.start) ∧
      ∀ t ∈ s.heading, t ∈ headings.map (headingText text) →
        UnderHeading text headings (r.lineStart text) t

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
  isUtf8 next && decide (marksIn next (parse next) = marksIn text (parse text)) &&
    decide ((noteOf parse path next).entries.map (·.toFacts) =
      (noteOf parse path text).entries.map (fun x =>
        if x.offset = e.offset then ⟨new, lineAt next e.offset, e.heading⟩
        else carried e.offset text.length next.length x.toFacts))

def TouchesOnlyCheckboxAndTokens (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date) (a : Action),
    (w parse path file (.act s today a)).verdict.isWritten = true →
    let text := bodyOf file
    ∃ e ∈ (noteOf parse path text).entries, locate (noteOf parse path text) s = .found e ∧
      lineOk text e.source = true ∧ ∃ new ∈ outcomes e today a,
        ∃ edits ∈ permitted text e.source e.task new a,
          (permitted text e.source e.task new a).find? (faithful parse path text e (reflag new)) =
            some edits ∧
          (w parse path file (.act s today a)).file = bomOf file ++ splice text edits

def ReparseGivesTheActedTask (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date) (a : Action)
    (x : Written), (w parse path file (.act s today a)).verdict = .written x →
    let next := bodyOf (w parse path file (.act s today a)).file
    ∃ e ∈ (noteOf parse path (bodyOf file)).entries,
      locate (noteOf parse path (bodyOf file)) s = .found e ∧ e.task.status = .open_ ∧
      ∃ new ∈ outcomes e today a, ∃ y ∈ (noteOf parse path next).entries,
        y.toFacts = ⟨reflag new, lineAt next e.offset, e.heading⟩ ∧ y.task.text = e.task.text

def EverythingElseSurvives (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (q : Request) (x : Written),
    (w parse path file q).verdict = .written x →
    let text := bodyOf file
    let next := bodyOf (w parse path file q).file
    ∃ e ∈ (noteOf parse path text).entries, IsTarget parse path file q e ∧
      x.after = (noteOf parse path next).entries ∧
      marksIn next (parse next) = marksIn text (parse text) ∧
      x.after.length = (noteOf parse path text).entries.length ∧
      ∀ p ∈ (noteOf parse path text).entries.zip x.after,
        if p.1.offset = e.offset then p.2.offset = e.offset ∧ p.2.heading = e.heading
        else p.2.toFacts = carried e.offset text.length next.length p.1.toFacts

def EditIsExact (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (q : Request) (x : Written),
    (w parse path file q).verdict = .written x →
    let text := bodyOf (w parse path file q).base
    let next := bodyOf (w parse path file q).file
    let entries := (noteOf parse path text).entries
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
    let entries := (noteOf parse path (bodyOf (w parse path file q).base)).entries
    let moved := remapPending path x.edit (x.after.map (·.task)) p
    (∀ y ∈ entries.zip x.after, AloneOnItsLine entries y.1 → p.loc = y.1.task.loc →
      p.text = y.2.task.text → moved = some { p with loc := y.2.task.loc }) ∧
    (p.loc.path = path → ∀ p' ∈ moved, ∃ y ∈ entries.zip x.after,
      p.loc = y.1.task.loc ∧ p' = { p with loc := y.2.task.loc })

def QueuedWritesStillFound (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (q : Request) (x : Written),
    (w parse path file q).verdict = .written x →
    let entries := (noteOf parse path (bodyOf (w parse path file q).base)).entries
    ∀ y ∈ entries.zip x.after, AloneOnItsLine entries y.1 →
      locate (noteOf parse path (bodyOf (w parse path file q).file))
        ⟨movedBy x.edit y.1.offset, y.2.line, y.1.heading⟩ = .found y.2

def AgendaFollowsTheFile (f : FeedFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (held file : Bytes) (q : Request) (id : Nat) (st : State),
    isUtf8 file = true → ticketPathOk st.tickets id path = true →
    st.disk.filter (fun t => t.loc.path == path) = tasksIn parse path (bodyOf held) →
    let r := run parse path file q
    let st' := (f parse path held id r).foldl specStep st
    st'.disk.filter (fun t => t.loc.path == path) = tasksIn parse path (bodyOf r.file) ∧
    st'.disk.filter (fun t => t.loc.path != path) = st.disk.filter (fun t => t.loc.path != path) ∧
    (held ≠ file → ∀ p ∈ st'.pending, p.loc.path ≠ path) ∧
    (held = file → st'.pending = match r.verdict with
      | .written x =>
        (st.pending.filter (fun p => p.id != id)).filterMap
          (remapPending path x.edit (x.after.map (·.task)))
      | _ => dropFrom st.pending id)

def UnchangedUnlessWritten (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (q : Request),
    (w parse path file q).base = file ∧
      ((w parse path file q).verdict.isWritten = false → (w parse path file q).file = file)

def ActVerdictIsExact (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (s : Stored) (today : Date) (a : Action),
    let text := bodyOf file
    let verdict := (w parse path file (.act s today a)).verdict
    let n := noteOf parse path text
    (verdict = .aborted .notUtf8 ↔ isUtf8 file = false) ∧
    (verdict = .aborted .notFound ↔ isUtf8 file = true ∧ locate n s = .notFound) ∧
    (verdict = .aborted .ambiguous ↔ isUtf8 file = true ∧ locate n s = .ambiguous) ∧
    (∀ why, verdict = .refused why ↔ isUtf8 file = true ∧
      ∃ e ∈ n.entries, locate n s = .found e ∧
        actOn true true [e.task] today e.task.loc a = .refused why) ∧
    (verdict = .aborted .unsafeEdit ↔ isUtf8 file = true ∧
      ∃ e ∈ n.entries, locate n s = .found e ∧ ∃ new ∈ outcomes e today a,
        lineOk text e.source = false ∨
          ∀ edits ∈ permitted text e.source e.task new a,
            faithful parse path text e (reflag new) edits = false)

def UndoVerdictIsExact (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes) (rc : Receipt),
    let text := bodyOf file
    let verdict := (w parse path file (.undo rc)).verdict
    let entries := (noteOf parse path text).entries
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
    let back := w parse path (w parse path file (.act s today a)).file (.undo x.receipt)
    back.verdict.isWritten = true ∧ back.file = file

def UndoRestoresOnlyItsOwnLine (w : RunFn) : Prop :=
  ∀ (parse parse' : Parser) (path path' : Nat) (file later : Bytes) (s : Stored) (today : Date)
    (a : Action) (x : Written), (w parse path file (.act s today a)).verdict = .written x →
    (w parse' path' later (.undo x.receipt)).verdict.isWritten = true →
    let wrote := bodyOf (w parse path file (.act s today a)).file
    let now := bodyOf later
    ∃ e ∈ (noteOf parse path (bodyOf file)).entries,
      locate (noteOf parse path (bodyOf file)) s = .found e ∧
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
    ∃ e ∈ (noteOf parse path (bodyOf file)).entries,
      locate (noteOf parse path (bodyOf file)) s = .found e ∧
      ∃ t ∈ (noteOf parse' path' (bodyOf later)).entries.zip y.after,
        IsTarget parse' path' later (.undo x.receipt) t.1 ∧ t.2.line = s.line ∧
        t.2.task = { e.task with loc := t.1.task.loc }

def BomIsTransparent (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (text : Bytes) (q : Request), bomOf text = [] →
    w parse path (bom ++ text) q =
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
      (parse text).headings.map (fun h => ⟨shiftSpan edits h.span, h.lines.map (shiftSpan edits)⟩),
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
    parsed.headings.all (fun h => (h.span :: h.lines).all (clearOf text edits)) &&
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
    isUtf8 file = true → locate (noteOf parse path text) s = .found e →
    taskOk text e.source = true → InRange today → deferInRange a → new ∈ outcomes e today a →
    edits ∈ permitted text e.source e.task new a →
    editStandsAlone text (parse text) e.source edits = true →
    SeesOnlyTheEdit parse text e.source e.task a edits →
    (w parse path file (.act s today a)).verdict.isWritten = true

def DatesRoundTrip (read : Bytes → Option Date) (write : Date → Bytes) : Prop :=
  (∀ d : Date, InRange d → read (write d) = some d) ∧
    (∀ (arg : Bytes) (d : Date), read arg = some d → InRange d ∧ write d = arg)

end StrataWriteback
