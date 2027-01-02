import AnthologyLinks.Model
import AnthologyParse.Build

namespace AnthologyTitle

open AnthologyLinks (Bytes Name Path Volume Scan Note Edit Change Result Stray Skip Undone renames
  rewriteVault undoNote undoSkip undo)
open AnthologyParse.Model (toLines lineText isSpace indentOf nonspace atx)

structure Policy where
  onlyLevelOne : Bool := true
  onlyFirstBlock : Bool := true
  skipsFrontmatter : Bool := true
  comparesNames : Bool := true
  comparesByKey : Bool := true
  seesOutsideRename : Bool := true
  leavesUntouched : Bool := true
  refusesEmpty : Bool := true
  refusesReadOnly : Bool := true
  refusesWhileIndexing : Bool := true
  refusesUnsafeVolume : Bool := true
  refusesAccentForm : Bool := true
  refusesTaken : Bool := true
  skipsItself : Bool := true
  keepsTypedText : Bool := true
  saysWhyOnLeave : Bool := true
  stopsOnRefusal : Bool := true
  keepsMarkers : Bool := true
  readsBack : Bool := true
  takesClosedNames : Bool := true
  recordsOriginal : Bool := true
  rewritesLinks : Bool := true
  editsHeading : Bool := true
  keepsNoteText : Bool := true
  looksInFolder : Bool := true
  keepsTypedWhileIndexing : Bool := true
  writesRename : Bool := true
  keepWritesNothing : Bool := true
  reportsFailure : Bool := true
  undoesHeading : Bool := true
  undoKeepsTyping : Bool := true
  undoesOnlyItsNote : Bool := true
  stripsBackslash : Bool := true
  leavesBlankEmpty : Bool := true
  keepsOtherBytes : Bool := true
  keepsBom : Bool := true
deriving DecidableEq, Repr

def Policy.correct : Policy := {}

def asChars (text : Bytes) : List Char := text.map (fun b => Char.ofNat b.toNat)

structure Heading where
  line : Nat
  start : Nat
  stop : Nat
  lineStop : Nat
deriving DecidableEq, Repr

def slice (text : Bytes) (start stop : Nat) : Bytes := (text.take stop).drop start

def Heading.name (h : Heading) (text : Bytes) : Name := slice text h.start h.stop

def isFence (line : List Char) : Bool :=
  let text := lineText line
  text.take 3 == ['-', '-', '-'] && (text.drop 3).all isSpace

def frontmatterLines : List (List Char) → Nat
  | [] => 0
  | first :: rest =>
    if isFence first then
      match rest.findIdx? isFence with
      | some i => i + 2
      | none => 0
    else 0

def frontmatterLength (lines : List (List Char)) : Nat :=
  ((lines.take (frontmatterLines lines)).map List.length).sum

def headingOfLine (p : Policy) (at_ : Nat) (line : List Char) : Option Heading :=
  let text := lineText line
  let origin := ⟨0, 0, false⟩
  if 4 ≤ indentOf text origin then none
  else
    match atx text (nonspace text origin).1 with
    | some (level, start, stop) =>
      if (level == 1 || !p.onlyLevelOne) && start < stop then
        some ⟨at_, at_ + start, at_ + stop, at_ + text.length⟩
      else none
    | none => none

def headingFrom (p : Policy) : Nat → List (List Char) → Option Heading
  | _, [] => none
  | at_, line :: rest =>
    if (lineText line).all isSpace then headingFrom p (at_ + line.length) rest
    else
      match headingOfLine p at_ line with
      | some h => some h
      | none => if p.onlyFirstBlock then none else headingFrom p (at_ + line.length) rest

def firstHeadingWith (p : Policy) (text : Bytes) : Option Heading :=
  let lines := toLines (asChars text)
  if p.skipsFrontmatter then
    headingFrom p (frontmatterLength lines) (lines.drop (frontmatterLines lines))
  else headingFrom p 0 lines

def sameNameWith (p : Policy) (v : Volume) (a b : Name) : Bool :=
  if !p.comparesNames then true
  else if p.comparesByKey then v.key [a] == v.key [b] else a == b

def titleHeadingWith (p : Policy) (v : Volume) (text : Bytes) (name : Name) : Option Heading :=
  (firstHeadingWith p text).filter (fun h => sameNameWith p v (h.name text) name)

def replaceHeading (p : Policy) (text : Bytes) (h : Heading) (stem : Name) : Bytes :=
  if p.keepsMarkers then text.take h.start ++ stem ++ text.drop h.stop
  else text.take h.line ++ [35, 32] ++ stem ++ text.drop h.lineStop

def endsWithHash (stem : Name) : Bool := stem.getLast? == some 35

def editHeadingWith (p : Policy) (v : Volume) (text : Bytes) (h : Heading) (stem : Name) :
    Option Bytes :=
  let after := replaceHeading p text h stem
  if p.readsBack && (titleHeadingWith p v after stem).map (fun k => k.name after) != some stem then none
  else if !p.takesClosedNames && endsWithHash stem then none
  else some after

def dotMd : Bytes := [46, 109, 100]

def fileName (stem : Name) : Name := stem ++ dotMd

structure Request where
  before : Name
  typed : Bytes
  current : Name
  writable : Bool
  indexReady : Bool
  movesAreSafe : Bool
deriving DecidableEq, Repr

structure Situation extends Request where
  folder : List Name
  text : Bytes
deriving DecidableEq, Repr

inductive Reason where
  | empty
  | readOnly
  | indexing
  | unsafeVolume
  | accentForm
  | taken
  | heading
  | failed
deriving DecidableEq, Repr

inductive Decision where
  | keep
  | rename (stem : Name)
  | refuse (why : Reason)
deriving DecidableEq, Repr

def takenWith (p : Policy) (v : Volume) (folder : List Name) (current stem : Name) : Bool :=
  folder.any (fun file =>
    (file != fileName current || !p.skipsItself) && v.key [file] == v.key [fileName stem])

def onlyAccentForm (v : Volume) (current stem : Name) : Bool :=
  v.caseSensitive && v.key [fileName current] == v.key [fileName stem]

def headingRefuses (p : Policy) (v : Volume) (text : Bytes) (current stem : Name) : Bool :=
  match titleHeadingWith p v text current with
  | some h => (editHeadingWith p v text h stem).isNone
  | none => false

def decideWith (p : Policy) (v : Volume) (clean : Bytes → Name) (s : Situation) : Decision :=
  let stem := clean s.typed
  let now := if p.seesOutsideRename then s.current else s.before
  if (p.leavesUntouched && s.typed == s.before) || s.typed == now || stem == now then .keep
  else if p.refusesEmpty && stem.isEmpty then .refuse .empty
  else if p.refusesReadOnly && !s.writable then .refuse .readOnly
  else if p.refusesWhileIndexing && !s.indexReady then .refuse .indexing
  else if p.refusesUnsafeVolume && !s.movesAreSafe then .refuse .unsafeVolume
  else if p.refusesAccentForm && onlyAccentForm v s.current stem then .refuse .accentForm
  else if p.refusesTaken && takenWith p v s.folder s.current stem then .refuse .taken
  else if headingRefuses p v s.text s.current stem then .refuse .heading
  else .rename stem

inductive Trigger where
  | confirm
  | leave
deriving DecidableEq, Repr

structure Field where
  text : Bytes
  focused : Bool
  message : Option Reason
deriving DecidableEq, Repr

def fieldAfterWith (p : Policy) (t : Trigger) (s : Situation) : Decision → Field
  | .keep => ⟨s.current, false, none⟩
  | .rename stem => ⟨stem, false, none⟩
  | .refuse why =>
    match t with
    | .confirm => ⟨if p.keepsTypedText then s.typed else s.current, true, some why⟩
    | .leave => ⟨if why == .indexing && p.keepsTypedWhileIndexing then s.typed else s.current, false,
      if p.saysWhyOnLeave then some why else none⟩

def notePath (folder : Path) (stem : Name) : Path := folder ++ [fileName stem]

def entriesIn (v : Volume) (folder : Path) (files : List Path) : List Name :=
  files.filterMap (fun f =>
    if (v.key f).take folder.length == v.key folder then f[folder.length]? else none)

def textAt (notes : List Note) (at_ : Path) : Bytes :=
  match notes.find? (fun n => n.path == at_) with
  | some n => if n.onlineOnly then [] else n.text
  | none => []

def situationWith (p : Policy) (v : Volume) (files : List Path) (notes : List Note) (folder : Path)
    (q : Request) : Situation :=
  { q with
    folder := if p.looksInFolder then entriesIn v folder files else []
    text := textAt notes (notePath folder q.current) }

def renameChange (files : List Path) (source target : Path) : Change :=
  renames files [⟨source, target⟩] []

def retext (at_ : Path) (text : Bytes) (n : Note) : Note :=
  if n.path == at_ then { n with text := text, indexed := n.indexed.map (fun _ => text) } else n

def recordWith (p : Policy) (old new : Path) (was linked wrote : Bytes) (edits : List Edit) :
    List Edit :=
  edits.filter (fun e => e.new != new) ++ [⟨old, new, if p.recordsOriginal then was else linked, wrote⟩]

def plainRename (p : Policy) (scan : Scan) (v : Volume) (c : Change) (notes : List Note) : Result :=
  if p.rewritesLinks then rewriteVault scan v c notes
  else ⟨notes.map (fun n => { n with path := c.move n.path }), [], [], []⟩

def retitleWith (p : Policy) (scan : Scan) (v : Volume) (files : List Path) (notes : List Note)
    (source target : Path) (old stem : Name) : Option Result :=
  let r := plainRename p scan v (renameChange files source target) notes
  match notes.find? (fun n => n.path == source), r.notes.find? (fun n => n.path == target) with
  | some was, some now =>
    if now.onlineOnly || !p.editsHeading then some r
    else
      match titleHeadingWith p v now.text old with
      | none => some r
      | some h =>
        (editHeadingWith p v now.text h stem).map (fun edited =>
          let text := if p.keepsNoteText then edited else []
          { r with
            notes := r.notes.map (retext target text)
            edits := recordWith p source target was.text now.text text r.edits })
  | _, _ => none

def restoreNameWith (p : Policy) (v : Volume) (text : Bytes) (now : Heading) (name rest : Bytes) :
    Bytes :=
  (editHeadingWith p v text now name).getD
    (text.take now.start ++ (name ++ rest) ++ text.drop now.lineStop)

def undoHeadingWith (p : Policy) (v : Volume) (source target : Path) (old stem : Name)
    (edits : List Edit) (n : Note) : Option Bytes :=
  if !p.undoesHeading || (n.path != target && p.undoesOnlyItsNote) || n.onlineOnly ||
      edits.any (fun e => e.intact n) then none
  else
    (edits.find? (fun e => e.old == source && e.new == target)).bind (fun e =>
      (titleHeadingWith p v e.was old).bind (fun was =>
        (titleHeadingWith p v n.text stem).map (fun now =>
          if p.undoKeepsTyping then
            restoreNameWith p v n.text now (was.name e.was) (slice e.was was.stop was.lineStop)
          else e.was)))

def undoNoteWith (p : Policy) (v : Volume) (c : Change) (source target : Path) (old stem : Name)
    (edits : List Edit) (n : Note) : Note :=
  let u := undoNote v c edits n
  match undoHeadingWith p v source target old stem edits n with
  | some text => { u with text := text, indexed := n.indexed.map (fun _ => text) }
  | none => u

def onlyHeadingChanged (v : Volume) (old stem : Name) (e : Edit) : Bool :=
  match titleHeadingWith .correct v e.was old with
  | some h => editHeadingWith .correct v e.was h stem == some e.wrote
  | none => false

def undoSkipWith (p : Policy) (v : Volume) (source target : Path) (old stem : Name)
    (edits : List Edit) (notes : List Note) (e : Edit) : Option (Path × Skip) :=
  if e.old == source && onlyHeadingChanged v old stem e &&
      notes.any (fun n => (undoHeadingWith p v source target old stem edits n).isSome) then none
  else undoSkip notes e

def undoRetitleWith (p : Policy) (scan : Scan) (v : Volume) (files : List Path)
    (source target : Path) (old stem : Name) (edits : List Edit) (recorded : List Stray)
    (here visible visible' : List Path) (notes : List Note) : Option Undone :=
  let c := renameChange files source target
  (undo scan v c edits recorded here visible visible' notes).map (fun u =>
    { u with
      notes := notes.map (undoNoteWith p v c source target old stem edits)
      skipped := edits.filterMap (undoSkipWith p v source target old stem edits notes) })

inductive Disk where
  | stopped
  | moved
deriving DecidableEq, Repr

structure Committed where
  written : Option Result
  field : Field
deriving DecidableEq, Repr

def commitWith (p : Policy) (scan : Scan) (v : Volume) (clean : Bytes → Name) (t : Trigger)
    (disk : Disk) (q : Request) (files : List Path) (notes : List Note) (folder : Path) :
    Committed :=
  let s := situationWith p v files notes folder q
  let source := notePath folder q.current
  let write := fun stem =>
    retitleWith p scan v files notes source (notePath folder stem) q.current stem
  match decideWith p v clean s with
  | .keep =>
    ⟨if p.keepWritesNothing then none else write (clean q.typed), fieldAfterWith p t s .keep⟩
  | .refuse why =>
    ⟨if p.stopsOnRefusal then none else write (clean q.typed), fieldAfterWith p t s (.refuse why)⟩
  | .rename stem =>
    if disk == .stopped then
      ⟨none, fieldAfterWith p t s (if p.reportsFailure then .refuse .failed else .rename stem)⟩
    else
      match write stem with
      | some r => ⟨if p.writesRename then some r else none, fieldAfterWith p t s (.rename stem)⟩
      | none =>
        ⟨none, fieldAfterWith p t s
          (.refuse (if notes.any (fun n => n.path == source) then .heading else .failed))⟩

def dropControls : Bytes → Bytes
  | [] => []
  | [b] => if b < 32 || b == 127 then [] else [b]
  | b :: c :: rest =>
    if b == 194 && 128 ≤ c && c ≤ 159 then dropControls rest
    else if b < 32 || b == 127 then dropControls (c :: rest)
    else b :: dropControls (c :: rest)

def isForbidden (p : Policy) (b : UInt8) : Bool :=
  b == 47 || b == 58 || (b == 92 && p.stripsBackslash) || (b == 35 && !p.keepsOtherBytes)

def isEdge (b : UInt8) : Bool := b == 32 || b == 46

def trimEnds (t : Bytes) : Bytes := (t.reverse.dropWhile isEdge).reverse

def lowerByte (b : UInt8) : UInt8 := if 65 ≤ b && b ≤ 90 then b + 32 else b

def withoutMd (t : Bytes) : Bytes :=
  if (t.drop (t.length - 3)).map lowerByte == dotMd then trimEnds (t.take (t.length - 3)) else t

def longestStem : Nat := 252

def cleanTitleWith (p : Policy) (cut : Bytes → Bytes) (typed : Bytes) : Name :=
  let allowed := (dropControls typed).filter (fun b => !isForbidden p b)
  let stem := trimEnds (cut (withoutMd (trimEnds (allowed.dropWhile isEdge))))
  if stem.isEmpty && !p.leavesBlankEmpty then [85, 110, 116, 105, 116, 108, 101, 100] else stem

def bom : Bytes := [239, 187, 191]

def afterBom (raw : Bytes) : Bytes := if raw.take 3 == bom then raw.drop 3 else raw

def fileBytesWith (p : Policy) (raw text : Bytes) : Bytes :=
  if raw.take 3 == bom && p.keepsBom then bom ++ text else text

def firstHeading := firstHeadingWith .correct
def titleHeading := titleHeadingWith .correct
def editHeading := editHeadingWith .correct
def decideTitle := decideWith .correct
def fieldAfter := fieldAfterWith .correct
def situationOf := situationWith .correct
def retitle := retitleWith .correct
def undoHeading := undoHeadingWith .correct
def undoTitledNote := undoNoteWith .correct
def undoRetitle := undoRetitleWith .correct
def cleanTitle := cleanTitleWith .correct
def fileBytes := fileBytesWith .correct
def commit := commitWith .correct

end AnthologyTitle
