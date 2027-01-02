import AnthologyTitle.Model

namespace AnthologyTitle

open AnthologyLinks (Bytes Name Path Volume Scan Note Result Stray Edit rewriteVault undoNote undo)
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

def beforeHashes (stem : Name) : Bytes := (stem.reverse.dropWhile (· == 35)).reverse

def closesHeading (stem : Name) : Bool :=
  endsWithHash stem &&
    ((beforeHashes stem).isEmpty || (beforeHashes stem).getLast? == some 32 ||
      (beforeHashes stem).getLast? == some 9)

def PlainName (stem : Name) : Prop :=
  stem ≠ [] ∧ stem.head? ≠ some 32 ∧ stem.head? ≠ some 9 ∧ stem.getLast? ≠ some 32 ∧
    stem.getLast? ≠ some 9 ∧ closesHeading stem = false ∧ ∀ b ∈ stem, b ≠ 10 ∧ b ≠ 13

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

def HeadingCannotHold (v : Volume) (text : Bytes) (current stem : Name) : Prop :=
  ∃ h, titleHeading v text current = some h ∧ editHeading v text h stem = none

def Blocks (v : Volume) (s : Situation) (stem : Name) : Reason → Prop
  | .empty => stem = []
  | .readOnly => s.writable = false
  | .indexing => s.indexReady = false
  | .unsafeVolume => s.movesAreSafe = false
  | .accentForm => v.caseSensitive = true ∧ v.key [fileName s.current] = v.key [fileName stem]
  | .taken => Taken v s stem
  | .heading => HeadingCannotHold v s.text s.current stem
  | .failed => False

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

def LeavingSaysWhy (p : Policy) : Prop :=
  ∀ (v : Volume) (clean : Bytes → Name) (s : Situation) (why : Reason),
    decideWith p v clean s = .refuse why →
    fieldAfterWith p .leave s (decideWith p v clean s) =
      ⟨if why = .indexing then s.typed else s.current, false, some why⟩

def CommitWritesExactlyTheRename (p : Policy) : Prop :=
  ∀ (scan : Scan) (v : Volume) (clean : Bytes → Name) (t : Trigger) (disk : Disk) (q : Request)
    (files : List Path) (notes : List Note) (folder : Path) (r : Result),
    (commitWith p scan v clean t disk q files notes folder).written = some r ↔
      disk = .moved ∧ ∃ stem,
        decideWith p v clean (situationWith p v files notes folder q) = .rename stem ∧
        retitleWith p scan v files notes (notePath folder q.current) (notePath folder stem)
          q.current stem = some r

def CommitShowsWhatHappened (p : Policy) : Prop :=
  ∀ (scan : Scan) (v : Volume) (clean : Bytes → Name) (t : Trigger) (disk : Disk) (q : Request)
    (files : List Path) (notes : List Note) (folder : Path),
    let c := commitWith p scan v clean t disk q files notes folder
    let unchanged := Unchanged clean (situationWith p v files notes folder q)
    (c.written.isSome → ¬ unchanged ∧ c.field = ⟨clean q.typed, false, none⟩) ∧
    (unchanged → c.written = none ∧ c.field = ⟨q.current, false, none⟩) ∧
    (¬ unchanged → c.written = none → ∃ why, c.field =
      match t with
      | .confirm => ⟨q.typed, true, some why⟩
      | .leave => ⟨if why = .indexing then q.typed else q.current, false, some why⟩)

def CommitMessagesAreTrue (p : Policy) : Prop :=
  ∀ (scan : Scan) (v : Volume) (clean : Bytes → Name) (t : Trigger) (disk : Disk) (q : Request)
    (files : List Path) (notes : List Note) (folder : Path) (why : Reason),
    let c := commitWith p scan v clean t disk q files notes folder
    let source := notePath folder q.current
    let target := notePath folder (clean q.typed)
    c.field.message = some why → c.written = none ∧
      match why with
      | .failed => disk = .stopped ∨ source ∉ notes.map (·.path)
      | .heading => ∃ text, (text = textAt notes source ∨
          text = textAt (rewriteVault scan v (renameChange files source target) notes).notes target) ∧
          HeadingCannotHold v text q.current (clean q.typed)
      | why => Blocks v (situationWith .correct v files notes folder q) (clean q.typed) why

def CommitKeepsPathsApart (p : Policy) : Prop :=
  ∀ (scan : Scan) (v : Volume) (clean : Bytes → Name) (t : Trigger) (disk : Disk) (q : Request)
    (files : List Path) (notes : List Note) (folder : Path) (r : Result),
    (∀ n ∈ notes, n.path ∈ files) → (notes.map (fun n => v.key n.path)).Nodup →
    (commitWith p scan v clean t disk q files notes folder).written = some r →
    (r.notes.map (fun n => v.key n.path)).Nodup

def SameAsPlainRename (p : Policy) : Prop :=
  ∀ (scan : Scan) (v : Volume) (files : List Path) (notes : List Note) (source target : Path)
    (old stem : Name) (r : Result),
    retitleWith p scan v files notes source target old stem = some r →
    let plain := rewriteVault scan v (renameChange files source target) notes
    r.skipped = plain.skipped ∧ r.strays = plain.strays ∧
    r.notes.map (·.path) = plain.notes.map (·.path) ∧
    r.notes.filter (fun n => n.path != target) = plain.notes.filter (fun n => n.path != target) ∧
    r.edits.filter (fun e => e.new != target) = plain.edits.filter (fun e => e.new != target) ∧
    ((∀ n ∈ plain.notes, n.path = target → titleHeading v n.text old = none) → r = plain)

def HeadingFollowsTheName (p : Policy) : Prop :=
  ∀ (scan : Scan) (v : Volume) (files : List Path) (notes : List Note) (source target : Path)
    (old stem : Name) (k : Nat) (n now : Note),
    let plain := rewriteVault scan v (renameChange files source target) notes
    let renamed := retitleWith p scan v files notes source target old stem
    (notes.map (·.path)).Nodup → target ∉ notes.map (·.path) → notes[k]? = some n →
    n.path = source → plain.notes[k]? = some now →
    now.path = target ∧
    match if n.onlineOnly then none else titleHeading v now.text old with
    | none => renamed.map (·.notes[k]?) = some (some now)
    | some h => renamed.map (·.notes[k]?) =
        (editHeading v now.text h stem).map (fun text =>
          some { now with text := text, indexed := now.indexed.map (fun _ => text) })

def OneUndoRestoresTheNote (p : Policy) : Prop :=
  ∀ (scan : Scan) (v : Volume) (files : List Path) (notes : List Note) (source target : Path)
    (old stem : Name) (r : Result) (k : Nat) (n : Note),
    (notes.map (·.path)).Nodup → target ∉ notes.map (·.path) →
    retitleWith p scan v files notes source target old stem = some r →
    notes[k]? = some n → n.path = source →
    ∃ m, r.notes[k]? = some m ∧ m.path = target ∧
      let u := undoNoteWith p v (renameChange files source target) source target old stem r.edits m
      u.path = n.path ∧ u.text = n.text

def UndoRestoresTheHeading (p : Policy) : Prop :=
  ∀ (scan : Scan) (v : Volume) (files : List Path) (notes : List Note) (source target : Path)
    (old stem : Name) (r : Result) (k : Nat) (n renamed typed : Note) (was now : Heading),
    (notes.map (·.path)).Nodup → target ∉ notes.map (·.path) →
    retitleWith p scan v files notes source target old stem = some r →
    notes[k]? = some n → n.path = source → r.notes[k]? = some renamed →
    titleHeading v n.text old = some was → (titleHeading v renamed.text stem).isSome →
    renamed.text ≠ n.text →
    typed.path = target → typed.onlineOnly = false →
    titleHeading v typed.text stem = some now →
    let u := undoNoteWith p v (renameChange files source target) source target old stem r.edits typed
    u.path = source ∧
    (firstHeading u.text).map (fun h => h.name u.text) = some (was.name n.text) ∧
    (typed.text ≠ renamed.text →
      u.text.take now.start = typed.text.take now.start ∧
      typed.text.drop now.lineStop <:+ u.text ∧
      (PlainName (was.name n.text) →
        u.text = typed.text.take now.start ++ was.name n.text ++ typed.text.drop now.stop))

def SameAsPlainUndo (p : Policy) : Prop :=
  ∀ (scan : Scan) (v : Volume) (files : List Path) (source target : Path) (old stem : Name)
    (edits : List Edit) (recorded : List Stray) (here visible visible' : List Path)
    (notes : List Note),
    match undoRetitleWith p scan v files source target old stem edits recorded here visible visible'
        notes, undo scan v (renameChange files source target) edits recorded here visible visible'
        notes with
    | none, none => True
    | some u, some plain =>
      u.files = plain.files ∧ u.broken = plain.broken ∧
      u.notes.map (·.path) = plain.notes.map (·.path) ∧
      (∀ (k : Nat) (n : Note), notes[k]? = some n → n.path ≠ target ∨ titleHeading v n.text stem = none →
        u.notes[k]? = plain.notes[k]?) ∧
      (∀ s ∈ u.skipped, s ∈ plain.skipped) ∧
      u.skipped.filter (fun s => s.1 != source) = plain.skipped.filter (fun s => s.1 != source)
    | _, _ => False

def Cuts (cut : Bytes → Bytes) : Prop := ∀ t, cut t <+: t ∧ (cut t).length ≤ longestStem

def CleanNamesAreFileNames (p : Policy) : Prop :=
  ∀ (cut : Bytes → Bytes) (typed : Bytes), Cuts cut →
    let stem := cleanTitleWith p cut typed
    (∀ b ∈ stem, b ≠ 47 ∧ b ≠ 92 ∧ b ≠ 58 ∧ b ≠ 127 ∧ 32 ≤ b) ∧
    (∀ b, stem.head? = some b → isEdge b = false) ∧
    (∀ b, stem.getLast? = some b → isEdge b = false) ∧
    (fileName stem).length ≤ 255

def BlankTitlesStayEmpty (p : Policy) : Prop :=
  ∀ (cut : Bytes → Bytes) (typed : Bytes), Cuts cut →
    (∀ b ∈ typed, b = 47 ∨ b = 92 ∨ b = 58 ∨ b = 127 ∨ b < 32 ∨ isEdge b = true) →
    cleanTitleWith p cut typed = []

def GoodNamesStay (p : Policy) : Prop :=
  ∀ (cut : Bytes → Bytes) (typed : Bytes), cut typed = typed → dropControls typed = typed →
    (∀ b ∈ typed, b ≠ 47 ∧ b ≠ 92 ∧ b ≠ 58) →
    (∀ b, typed.head? = some b → isEdge b = false) →
    (∀ b, typed.getLast? = some b → isEdge b = false) →
    withoutMd typed = typed → cleanTitleWith p cut typed = typed

def FilesKeepTheirBom (p : Policy) : Prop :=
  ∀ raw text : Bytes, fileBytesWith p raw (afterBom raw) = raw ∧
    fileBytesWith p (bom ++ raw) text = bom ++ text

end AnthologyTitle
