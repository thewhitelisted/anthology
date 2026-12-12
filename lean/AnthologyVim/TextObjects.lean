import AnthologyVim.Types
import AnthologyVim.Selection

namespace AnthologyVim

/-- A line classified as blank (whitespace-only) or non-blank, with its byte span `[start, end_)`.
    Used to model `ih` trailing blank-line trimming (`SPEC.md:307`). -/
structure DocLine where
  start : Nat
  end_ : Nat
  isBlank : Bool
  deriving Repr, DecidableEq, BEq

/-- A top-level Markdown heading in the document (Gate 0 C4). -/
structure HeadingInfo where
  start : Nat
  end_ : Nat
  level : Nat
  deriving Repr, DecidableEq, BEq

/-- Abstract parsed document view matching the Gate 0 C4 contract (`anthology-parse`). -/
structure DocModel where
  len : Nat
  lines : List DocLine
  headings : List HeadingInfo
  objects : List TextObject
  deriving Repr, DecidableEq, BEq

/-- Well-formedness of a `DocModel`:
    - Every object has `outer.start ≤ inner.start ≤ inner.end_ ≤ outer.end_ ≤ len` and `outer.start < outer.end_`.
    - Every heading has `start < end_ ≤ len` and `1 ≤ level ≤ 6`, and headings are strictly ordered.
    - Every line has `start ≤ end_ ≤ len`. -/
def TextObject.wf (docLen : Nat) (obj : TextObject) : Bool :=
  decide (obj.outer.start < obj.outer.end_ ∧
    obj.outer.start ≤ obj.inner.start ∧
    obj.inner.start ≤ obj.inner.end_ ∧
    obj.inner.end_ ≤ obj.outer.end_ ∧
    obj.outer.end_ ≤ docLen)

def headingsSorted : List HeadingInfo → Bool
  | [] => true
  | [h] => decide (h.start < h.end_ ∧ 1 ≤ h.level ∧ h.level ≤ 6)
  | h1 :: h2 :: rest =>
    decide (h1.start < h1.end_ ∧ h1.end_ ≤ h2.start ∧ 1 ≤ h1.level ∧ h1.level ≤ 6) &&
      headingsSorted (h2 :: rest)

def DocModel.wf (doc : DocModel) : Bool :=
  doc.objects.all (TextObject.wf doc.len) &&
  headingsSorted doc.headings &&
  doc.headings.all (fun h => decide (h.end_ ≤ doc.len)) &&
  doc.lines.all (fun l => decide (l.start ≤ l.end_ ∧ l.end_ ≤ doc.len))

/-- Compute the section `TextObject` for heading `h` given the remaining headings after it (Gate 0 C4). -/
def sectionFor (docLen : Nat) (h : HeadingInfo) (later : List HeadingInfo) : TextObject :=
  let endOff :=
    match later.find? (fun h' => h'.level ≤ h.level) with
    | some nextH => nextH.start
    | none => docLen
  { kind := .section
    outer := { start := h.start, end_ := endOff }
    inner := { start := h.end_, end_ := endOff } }

/-- All section objects derived from top-level headings. -/
def sectionsOfAux (docLen : Nat) : List HeadingInfo → List TextObject
  | [] => []
  | h :: rest => sectionFor docLen h rest :: sectionsOfAux docLen rest

def DocModel.sections (doc : DocModel) : List TextObject :=
  sectionsOfAux doc.len doc.headings

def DocModel.objectsOfKind (doc : DocModel) (kind : ObjectKind) : List TextObject :=
  match kind with
  | .section => doc.sections
  | _ => doc.objects.filter (fun o => o.kind == kind)

/-- Select the innermost (shortest `outer`) object from a list. -/
def pickInnermost : List TextObject → Option TextObject
  | [] => none
  | o :: rest =>
    match pickInnermost rest with
    | none => some o
    | some best => if o.outerLen < best.outerLen then some o else some best

/-- Select the earliest object (`min outer.start`, outermost tie-break `max outer.end_`; C4). -/
def pickEarliest : List TextObject → Option TextObject
  | [] => none
  | o :: rest =>
    match pickEarliest rest with
    | none => some o
    | some best =>
      if o.outer.start < best.outer.start ||
         (o.outer.start == best.outer.start && o.outer.end_ > best.outer.end_) then
        some o
      else
        some best

/-- Select the latest object (`max outer.start`, outermost tie-break `max outer.end_`; C4). -/
def pickLatest : List TextObject → Option TextObject
  | [] => none
  | o :: rest =>
    match pickLatest rest with
    | none => some o
    | some best =>
      if o.outer.start > best.outer.start ||
         (o.outer.start == best.outer.start && o.outer.end_ > best.outer.end_) then
        some o
      else
        some best

/-- Gate 0 C4 `Document::object_at`: innermost object containing `offset`
    (for `Section`, the last heading at or before `offset` whose section contains `offset`). -/
def DocModel.objectAt (doc : DocModel) (kind : ObjectKind) (offset : Nat) : Option TextObject :=
  let cands := (doc.objectsOfKind kind).filter (fun o => o.contains offset)
  match kind with
  | .section => cands.getLast?
  | _ => pickInnermost cands

/-- Gate 0 C4 `Document::next_object`: first object with `outer.start > offset`. -/
def DocModel.nextObject (doc : DocModel) (kind : ObjectKind) (offset : Nat) : Option TextObject :=
  pickEarliest ((doc.objectsOfKind kind).filter (fun o => decide (offset < o.outer.start)))

/-- Gate 0 C4 `Document::prev_object`: last object with `outer.start < offset`. -/
def DocModel.prevObject (doc : DocModel) (kind : ObjectKind) (offset : Nat) : Option TextObject :=
  pickLatest ((doc.objectsOfKind kind).filter (fun o => decide (o.outer.start < offset)))

/-- Trim trailing blank lines from a section body `[bodyStart, bodyEnd)` (`SPEC.md:307`). -/
def trimTrailingBlanks (lines : List DocLine) (bodyStart bodyEnd : Nat) : Nat :=
  let bodyLines := lines.filter (fun l => decide (bodyStart ≤ l.start ∧ l.end_ ≤ bodyEnd))
  let nonBlank := bodyLines.filter (fun l => !l.isBlank)
  match nonBlank.getLast? with
  | some lastNB => lastNB.end_
  | none => bodyStart

/-- Byte span of the line containing `offset` (for inline same-line seek-forward; `SPEC.md:308`). -/
def DocModel.lineSpanAt (doc : DocModel) (offset : Nat) : Option ByteRange :=
  (doc.lines.find? (fun l => decide (l.start ≤ offset ∧ offset < l.end_))).map fun l =>
    { start := l.start, end_ := l.end_ }

/-- Policy switches for wrong text-object models. -/
structure TextObjectPolicy where
  trimInnerSectionBlanks : Bool := true
  innerEmptyIsNone : Bool := true
  inlineSeekSameLineOnly : Bool := true
  jumpStrictlyMonotone : Bool := true
  deriving Repr, DecidableEq, BEq

def TextObjectPolicy.correct : TextObjectPolicy := {}

/-- Vim `ih` / `ah` resolution (`SPEC.md:307`, Gate 0 C4).
    - No-op in preamble before the first heading.
    - `ah` selects `outer` (heading + body + trailing blank lines).
    - `ih` selects body below heading excluding trailing blank lines;
      if the trimmed body is empty, `ih` is a no-op (`none`) while `ah` still succeeds. -/
def resolveSectionWith (p : TextObjectPolicy) (doc : DocModel) (scope : ObjectScope) (cursor : Nat) :
    Option ByteRange :=
  match doc.objectAt .section cursor with
  | none => none
  | some sec =>
    match scope with
    | .around => some sec.outer
    | .inner =>
      let trimmedEnd :=
        if p.trimInnerSectionBlanks then
          trimTrailingBlanks doc.lines sec.inner.start sec.inner.end_
        else
          sec.inner.end_
      if p.innerEmptyIsNone && trimmedEnd ≤ sec.inner.start then
        none
      else
        some { start := sec.inner.start, end_ := trimmedEnd }

def resolveSection (doc : DocModel) (scope : ObjectScope) (cursor : Nat) : Option ByteRange :=
  resolveSectionWith .correct doc scope cursor

/-- Vim inline text-object resolution (`i$`/`a$`, `il`/`al`; `SPEC.md:308`).
    - If cursor is inside a span (`objectAt`), select it.
    - Otherwise seek forward on the current line only; no-op if none on the current line. -/
def resolveInlineWith (p : TextObjectPolicy) (doc : DocModel) (kind : ObjectKind)
    (scope : ObjectScope) (cursor : Nat) : Option ByteRange :=
  let pick (o : TextObject) : ByteRange :=
    match scope with
    | .inner => o.inner
    | .around => o.outer
  match doc.objectAt kind cursor with
  | some o => some (pick o)
  | none =>
    let lineEndOpt := (doc.lineSpanAt cursor).map (·.end_)
    let cands := (doc.objectsOfKind kind).filter fun o =>
      decide (cursor ≤ o.outer.start) &&
      (if p.inlineSeekSameLineOnly then
        match lineEndOpt with
        | some le => decide (o.outer.start < le)
        | none => false
       else true)
    (pickEarliest cands).map pick

def resolveInline (doc : DocModel) (kind : ObjectKind) (scope : ObjectScope) (cursor : Nat) :
    Option ByteRange :=
  resolveInlineWith .correct doc kind scope cursor

/-- Vim fenced code block text-object resolution (`ic`/`ac`; Gate 0 C4). -/
def resolveFencedCode (doc : DocModel) (scope : ObjectScope) (cursor : Nat) : Option ByteRange :=
  match doc.objectAt .fencedCode cursor with
  | none => none
  | some o =>
    match scope with
    | .inner => some o.inner
    | .around => some o.outer

/-- Structural jump (`]]`/`[[`, `]$`/`[$`, `]k`/`[k`, `]-`/`[-`; Gate 0 C4). -/
inductive JumpDir where
  | next
  | prev
  deriving Repr, DecidableEq, BEq

def structuralJumpWith (p : TextObjectPolicy) (doc : DocModel) (kind : ObjectKind)
    (dir : JumpDir) (cursor : Nat) : Option Nat :=
  match dir with
  | .next =>
    if p.jumpStrictlyMonotone then
      (doc.nextObject kind cursor).map (·.outer.start)
    else
      -- Wrong model: uses `≥` instead of `>`, stalling on the current heading
      (pickEarliest ((doc.objectsOfKind kind).filter (fun o => decide (cursor ≤ o.outer.start)))).map
        (·.outer.start)
  | .prev =>
    if p.jumpStrictlyMonotone then
      (doc.prevObject kind cursor).map (·.outer.start)
    else
      (pickLatest ((doc.objectsOfKind kind).filter (fun o => decide (o.outer.start ≤ cursor)))).map
        (·.outer.start)

def structuralJump (doc : DocModel) (kind : ObjectKind) (dir : JumpDir) (cursor : Nat) :
    Option Nat :=
  structuralJumpWith .correct doc kind dir cursor

end AnthologyVim
