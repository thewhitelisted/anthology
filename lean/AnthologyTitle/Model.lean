import AnthologyLinks.Model
import AnthologyParse.Build

namespace AnthologyTitle

open AnthologyLinks (Bytes Name Path Volume Scan Note Edit Move Change Result renames rewriteVault)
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
  takesPlainNames : Bool := true
  recordsOriginal : Bool := true
  rewritesLinks : Bool := true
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
  else if !p.takesPlainNames && stem.contains 32 then none
  else some after

def dotMd : Bytes := [46, 109, 100]

def fileName (stem : Name) : Name := stem ++ dotMd

structure Situation where
  before : Name
  typed : Bytes
  current : Name
  folder : List Name
  writable : Bool
  indexReady : Bool
  movesAreSafe : Bool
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
    | .leave => ⟨s.current, false, if p.saysWhyOnLeave then some why else none⟩

def notePath (folder : Path) (stem : Name) : Path := folder ++ [fileName stem]

def titleChange (files : List Path) (folder : Path) (old stem : Name) : Change :=
  renames files [⟨notePath folder old, notePath folder stem⟩] []

def retext (at_ : Path) (text : Bytes) (n : Note) : Note :=
  if n.path == at_ then { n with text := text, indexed := n.indexed.map (fun _ => text) } else n

def recordWith (p : Policy) (old new : Path) (was linked wrote : Bytes) (edits : List Edit) :
    List Edit :=
  edits.filter (fun e => e.new != new) ++ [⟨old, new, if p.recordsOriginal then was else linked, wrote⟩]

def plainRename (p : Policy) (scan : Scan) (v : Volume) (c : Change) (notes : List Note) : Result :=
  if p.rewritesLinks then rewriteVault scan v c notes
  else ⟨notes.map (fun n => { n with path := c.move n.path }), [], [], []⟩

def retitleWith (p : Policy) (scan : Scan) (v : Volume) (files : List Path) (notes : List Note)
    (folder : Path) (old stem : Name) : Option Result :=
  let source := notePath folder old
  let target := notePath folder stem
  let r := plainRename p scan v (titleChange files folder old stem) notes
  match notes.find? (fun n => n.path == source), r.notes.find? (fun n => n.path == target) with
  | some was, some now =>
    match titleHeadingWith p v now.text old with
    | none => some r
    | some h =>
      if now.onlineOnly then none
      else (editHeadingWith p v now.text h stem).map (fun text =>
        { r with
          notes := r.notes.map (retext target text)
          edits := recordWith p source target was.text now.text text r.edits })
  | _, _ => some r

structure Committed where
  written : Option Result
  field : Field
deriving DecidableEq, Repr

def commitWith (p : Policy) (scan : Scan) (v : Volume) (clean : Bytes → Name) (t : Trigger)
    (s : Situation) (files : List Path) (notes : List Note) (folder : Path) : Committed :=
  let write := retitleWith p scan v files notes folder s.current
  match decideWith p v clean s with
  | .keep => ⟨none, fieldAfterWith p t s .keep⟩
  | .refuse why =>
    ⟨if p.stopsOnRefusal then none else write (clean s.typed), fieldAfterWith p t s (.refuse why)⟩
  | .rename stem =>
    match write stem with
    | some r => ⟨some r, fieldAfterWith p t s (.rename stem)⟩
    | none => ⟨none, fieldAfterWith p t s (.refuse .heading)⟩

def firstHeading := firstHeadingWith .correct
def titleHeading := titleHeadingWith .correct
def editHeading := editHeadingWith .correct
def decideTitle := decideWith .correct
def fieldAfter := fieldAfterWith .correct
def retitle := retitleWith .correct
def commit := commitWith .correct

end AnthologyTitle
