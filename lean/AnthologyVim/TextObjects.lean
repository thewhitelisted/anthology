import AnthologyVim.Types
import AnthologyVim.Selection

namespace AnthologyVim

structure DocLine where
  start : Nat
  end_ : Nat
  isBlank : Bool
  deriving Repr, DecidableEq, BEq

structure HeadingInfo where
  start : Nat
  end_ : Nat
  level : Nat
  deriving Repr, DecidableEq, BEq

structure DocModel where
  len : Nat
  lines : List DocLine
  headings : List HeadingInfo
  objects : List TextObject
  deriving Repr, DecidableEq, BEq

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

def sectionFor (docLen : Nat) (h : HeadingInfo) (later : List HeadingInfo) : TextObject :=
  let endOff :=
    match later.find? (fun h' => h'.level ≤ h.level) with
    | some nextH => nextH.start
    | none => docLen
  { kind := .section
    outer := { start := h.start, end_ := endOff }
    inner := { start := h.end_, end_ := endOff } }

def sectionsOfAux (docLen : Nat) : List HeadingInfo → List TextObject
  | [] => []
  | h :: rest => sectionFor docLen h rest :: sectionsOfAux docLen rest

def DocModel.sections (doc : DocModel) : List TextObject :=
  sectionsOfAux doc.len doc.headings

def DocModel.objectsOfKind (doc : DocModel) (kind : ObjectKind) : List TextObject :=
  match kind with
  | .section => doc.sections
  | _ => doc.objects.filter (fun o => o.kind == kind)

def pickInnermost : List TextObject → Option TextObject
  | [] => none
  | o :: rest =>
    match pickInnermost rest with
    | none => some o
    | some best => if o.outerLen < best.outerLen then some o else some best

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

def DocModel.objectAt (doc : DocModel) (kind : ObjectKind) (offset : Nat) : Option TextObject :=
  let cands := (doc.objectsOfKind kind).filter (fun o => o.contains offset)
  match kind with
  | .section => cands.getLast?
  | _ => pickInnermost cands

def DocModel.nextObject (doc : DocModel) (kind : ObjectKind) (offset : Nat) : Option TextObject :=
  pickEarliest ((doc.objectsOfKind kind).filter (fun o => decide (offset < o.outer.start)))

def DocModel.prevObject (doc : DocModel) (kind : ObjectKind) (offset : Nat) : Option TextObject :=
  pickLatest ((doc.objectsOfKind kind).filter (fun o => decide (o.outer.start < offset)))

def trimTrailingBlanks (lines : List DocLine) (bodyStart bodyEnd : Nat) : Nat :=
  let bodyLines := lines.filter (fun l => decide (bodyStart ≤ l.start ∧ l.end_ ≤ bodyEnd))
  let nonBlank := bodyLines.filter (fun l => !l.isBlank)
  match nonBlank.getLast? with
  | some lastNB => lastNB.end_
  | none => bodyStart

def DocModel.lineSpanAt (doc : DocModel) (offset : Nat) : Option ByteRange :=
  (doc.lines.find? (fun l => decide (l.start ≤ offset ∧ offset < l.end_))).map fun l =>
    { start := l.start, end_ := l.end_ }

structure TextObjectPolicy where
  trimInnerSectionBlanks : Bool := true
  innerEmptyIsNone : Bool := true
  inlineSeekSameLineOnly : Bool := true
  jumpStrictlyMonotone : Bool := true
  deriving Repr, DecidableEq, BEq

def TextObjectPolicy.correct : TextObjectPolicy := {}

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

def resolveFencedCode (doc : DocModel) (scope : ObjectScope) (cursor : Nat) : Option ByteRange :=
  match doc.objectAt .fencedCode cursor with
  | none => none
  | some o =>
    match scope with
    | .inner => some o.inner
    | .around => some o.outer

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
