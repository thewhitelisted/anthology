import AnthologyTitle.Model

namespace AnthologyTitle

open AnthologyLinks (Bytes Name Path Volume Scan Note Result rewriteVault undoNote)
open AnthologyParse.Model (toLines)

def isBlankByte (b : UInt8) : Bool := b == 32 || b == 9 || b == 10 || b == 13

def isMarkerByte (b : UInt8) : Bool := b == 32 || b == 9 || b == 35

def HiddenLineIsOnlyTheTitle (p : Policy) : Prop :=
  ∀ (v : Volume) (text : Bytes) (name : Name) (h : Heading),
    titleHeadingWith p v text name = some h →
    h.line ≤ h.start ∧ h.start < h.stop ∧ h.stop ≤ h.lineStop ∧ h.lineStop ≤ text.length ∧
    v.key [h.name text] = v.key [name] ∧
    (slice text h.line h.start).all isMarkerByte ∧
    (slice text h.line h.start).count 35 = 1 ∧
    (slice text h.stop h.lineStop).all isMarkerByte

def OnlyBlankLinesAboveTheTitle (p : Policy) : Prop :=
  ∀ (v : Volume) (text : Bytes) (name : Name) (h : Heading),
    titleHeadingWith p v text name = some h →
    frontmatterLength (toLines (asChars text)) ≤ h.line ∧
    (slice text (frontmatterLength (toLines (asChars text))) h.line).all isBlankByte

def PlainName (stem : Name) : Prop :=
  stem ≠ [] ∧ stem.head? ≠ some 32 ∧ stem.getLast? ≠ some 32 ∧ endsWithHash stem = false ∧
    ∀ b ∈ stem, 32 ≤ b

def WholeFrontmatter (front : Bytes) : Prop :=
  front = [] ∨
    (front.getLast? = some 10 ∧ frontmatterLength (toLines (asChars front)) = front.length)

def OwnHeadingsAreFound (p : Policy) : Prop :=
  ∀ (v : Volume) (front : Bytes) (stem name : Name) (body : Bytes),
    WholeFrontmatter front → PlainName stem → v.key [stem] = v.key [name] →
    (titleHeadingWith p v (front ++ [35, 32] ++ stem ++ [10] ++ body) name).isSome

def TitleEditKeepsOtherBytes (p : Policy) : Prop :=
  ∀ (v : Volume) (text after : Bytes) (name stem : Name) (h : Heading),
    titleHeadingWith p v text name = some h → editHeadingWith p v text h stem = some after →
    after = text.take h.start ++ stem ++ text.drop h.stop

def TitleEditMatchesAgain (p : Policy) : Prop :=
  ∀ (v : Volume) (text after : Bytes) (name stem : Name) (h : Heading),
    titleHeadingWith p v text name = some h → editHeadingWith p v text h stem = some after →
    ∃ k, titleHeadingWith p v after stem = some k ∧ k.name after = stem

def PlainNamesAlwaysFit (p : Policy) : Prop :=
  ∀ (v : Volume) (text : Bytes) (name stem : Name) (h : Heading),
    titleHeadingWith p v text name = some h → PlainName stem →
    (editHeadingWith p v text h stem).isSome

def Unchanged (clean : Bytes → Name) (s : Situation) : Prop :=
  s.typed = s.before ∨ s.typed = s.current ∨ clean s.typed = s.current

def Taken (v : Volume) (s : Situation) (stem : Name) : Prop :=
  ∃ file ∈ s.folder, file ≠ fileName s.current ∧ v.key [file] = v.key [fileName stem]

def HeadingCannotHold (v : Volume) (s : Situation) (stem : Name) : Prop :=
  ∃ h, titleHeading v s.text s.current = some h ∧ editHeading v s.text h stem = none

def Blocks (v : Volume) (s : Situation) (stem : Name) : Reason → Prop
  | .empty => stem = []
  | .readOnly => s.writable = false
  | .indexing => s.indexReady = false
  | .unsafeVolume => s.movesAreSafe = false
  | .accentForm => v.caseSensitive = true ∧ v.key [fileName s.current] = v.key [fileName stem]
  | .taken => Taken v s stem
  | .heading => HeadingCannotHold v s stem

def KeepsExactlyWhenUnchanged (p : Policy) : Prop :=
  ∀ (v : Volume) (clean : Bytes → Name) (s : Situation),
    decideWith p v clean s = .keep ↔ Unchanged clean s

def RenamesExactlyWhenNothingBlocks (p : Policy) : Prop :=
  ∀ (v : Volume) (clean : Bytes → Name) (s : Situation) (stem : Name),
    decideWith p v clean s = .rename stem ↔
      ¬ Unchanged clean s ∧ stem = clean s.typed ∧ ∀ why, ¬ Blocks v s stem why

def RefusalsAreTrue (p : Policy) : Prop :=
  ∀ (v : Volume) (clean : Bytes → Name) (s : Situation) (why : Reason),
    decideWith p v clean s = .refuse why → ¬ Unchanged clean s ∧ Blocks v s (clean s.typed) why

def RefusalKeepsTypedText (p : Policy) : Prop :=
  ∀ (v : Volume) (clean : Bytes → Name) (s : Situation) (why : Reason),
    decideWith p v clean s = .refuse why →
    fieldAfterWith p .confirm s (decideWith p v clean s) = ⟨s.typed, true, some why⟩

def LeavingRestoresAndSaysWhy (p : Policy) : Prop :=
  ∀ (v : Volume) (clean : Bytes → Name) (s : Situation) (why : Reason),
    decideWith p v clean s = .refuse why →
    fieldAfterWith p .leave s (decideWith p v clean s) = ⟨s.current, false, some why⟩

def MessageMeansNothingWritten (p : Policy) : Prop :=
  ∀ (scan : Scan) (v : Volume) (clean : Bytes → Name) (t : Trigger) (s : Situation)
    (files : List Path) (notes : List Note) (folder : Path),
    (commitWith p scan v clean t s files notes folder).field.message.isSome →
    (commitWith p scan v clean t s files notes folder).written = none

def SameAsPlainRename (p : Policy) : Prop :=
  ∀ (scan : Scan) (v : Volume) (files : List Path) (notes : List Note) (folder : Path)
    (old stem : Name) (r : Result), retitleWith p scan v files notes folder old stem = some r →
    let target := notePath folder stem
    let plain := rewriteVault scan v (titleChange files folder old stem) notes
    r.skipped = plain.skipped ∧ r.strays = plain.strays ∧
    r.notes.map (·.path) = plain.notes.map (·.path) ∧
    r.notes.filter (fun n => n.path != target) = plain.notes.filter (fun n => n.path != target) ∧
    r.edits.filter (fun e => e.new != target) = plain.edits.filter (fun e => e.new != target) ∧
    ((∀ n ∈ plain.notes, n.path = target → titleHeading v n.text old = none) → r = plain)

def OneUndoRestoresTheNote (p : Policy) : Prop :=
  ∀ (scan : Scan) (v : Volume) (files : List Path) (notes : List Note) (folder : Path)
    (old stem : Name) (r : Result) (k : Nat) (n : Note),
    (notes.map (·.path)).Nodup → notePath folder stem ∉ notes.map (·.path) →
    retitleWith p scan v files notes folder old stem = some r →
    notes[k]? = some n → n.path = notePath folder old →
    ∃ m, r.notes[k]? = some m ∧ m.path = notePath folder stem ∧
      (undoNote v (titleChange files folder old stem) r.edits m).path = n.path ∧
      (undoNote v (titleChange files folder old stem) r.edits m).text = n.text

end AnthologyTitle
