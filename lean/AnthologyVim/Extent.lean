import AnthologyVim.Selection
import AnthologyVim.Modal
import AnthologyVim.Units

namespace AnthologyVim

structure ChangeExtent where
  lines : Nat
  lastClusters : Nat
  deriving Repr, DecidableEq, BEq

structure ExtentChange where
  extent : ChangeExtent
  insertedLen : Nat
  deriving Repr, DecidableEq, BEq

structure ExtentPolicy where
  clampsAtLineEnd : Bool := true
  overflowAdvances : Bool := true
  multiLineClamps : Bool := true
  multiLineFromLineStart : Bool := true
  clampsAtBufferEnd : Bool := true
  replaceBecomesInsert : Bool := true
  acceptsOnlyTyping : Bool := true
  oneEdit : Bool := true
  deriving Repr, DecidableEq, BEq

def ExtentPolicy.correct : ExtentPolicy := {}

def BufferModel.advanceOnLine (buf : BufferModel) (line col : Nat) : Nat :=
  match buf.lineBounds[line]?, buf.lines[line]? with
  | some lb, some l => advanceClusters lb.start col l.clusters
  | _, _ => buf.len

def recordExtent (buf : BufferModel) (r : ByteRange) : ChangeExtent :=
  let first := buf.lineOf r.start
  let last := buf.lineOf r.end_
  { lines := last - first
    lastClusters :=
      if last = first then buf.graphemeColumn r.end_ - buf.graphemeColumn r.start
      else buf.graphemeColumn r.end_ }

def extentEndWith (p : ExtentPolicy) (buf : BufferModel) (ext : ChangeExtent) (caret : Nat) : Nat :=
  let line := buf.lineOf caret
  let lineLen := fun l => ((buf.lines[l]?).map (·.clusters.length)).getD 0
  if ext.lines = 0 then
    if !p.overflowAdvances && lineLen line < buf.graphemeColumn caret + ext.lastClusters then caret
    else if p.clampsAtLineEnd then buf.advanceOnLine line (buf.graphemeColumn caret + ext.lastClusters)
    else caret + ext.lastClusters
  else if line + ext.lines < buf.lines.length then
    let col :=
      if p.multiLineFromLineStart then ext.lastClusters
      else buf.graphemeColumn caret + ext.lastClusters
    if !p.multiLineClamps && lineLen (line + ext.lines) < col then
      buf.advanceOnLine (line + ext.lines) col + (col - lineLen (line + ext.lines))
    else buf.advanceOnLine (line + ext.lines) col
  else if p.clampsAtBufferEnd then buf.len
  else buf.advanceOnLine (buf.lines.length - 1) ext.lastClusters

def typeOverSelectionWith (p : ExtentPolicy) (buf : BufferModel) (mode : Mode) (r : ByteRange)
    (insertedLen : Nat) : Option (Mode × ExtentChange) :=
  let change : ExtentChange := { extent := recordExtent buf r, insertedLen := insertedLen }
  match mode with
  | .insert => some (.insert, change)
  | .replace => some (if p.replaceBecomesInsert then .insert else .replace, change)
  | .normal => if p.acceptsOnlyTyping then none else some (.insert, change)
  | _ => none

def repeatExtentWith (p : ExtentPolicy) (buf : BufferModel) (ch : ExtentChange) (caret : Nat) :
    List Effect :=
  let e := extentEndWith p buf ch.extent caret
  if p.oneEdit then
    [ .buffer .openUndoSession
    , .buffer (.replace [({ start := caret, end_ := e }, ch.insertedLen)])
    , .buffer .closeUndoSession
    , .select (Selection.caret (caret + ch.insertedLen)) ]
  else
    [ .buffer (.replace [({ start := caret, end_ := e }, 0)])
    , .buffer (.replace [({ start := caret, end_ := caret }, ch.insertedLen)])
    , .select (Selection.caret (caret + ch.insertedLen)) ]

def extentEnd (buf : BufferModel) (ext : ChangeExtent) (caret : Nat) : Nat :=
  extentEndWith .correct buf ext caret

def ExtentRoundTrip (p : ExtentPolicy) : Prop :=
  ∀ (buf : BufferModel) (a b : Nat),
    buf.wf = true →
    buf.isGraphemeBoundary a = true →
    buf.isGraphemeBoundary b = true →
    a ≤ b →
    extentEndWith p buf (recordExtent buf ⟨a, b⟩) a = b

def ExtentEndInBuffer (p : ExtentPolicy) : Prop :=
  ∀ (buf : BufferModel) (ext : ChangeExtent) (caret : Nat),
    buf.wf = true →
    buf.isGraphemeBoundary caret = true →
    let e := extentEndWith p buf ext caret
    caret ≤ e ∧ e ≤ buf.len ∧ buf.isGraphemeBoundary e = true

def SingleLineExtentIsClamped (p : ExtentPolicy) : Prop :=
  ∀ (buf : BufferModel) (ext : ChangeExtent) (caret : Nat) (lb : LineBounds) (l : LineSpec),
    buf.wf = true →
    buf.isGraphemeBoundary caret = true →
    ext.lines = 0 →
    buf.lineBounds[buf.lineOf caret]? = some lb →
    buf.lines[buf.lineOf caret]? = some l →
    extentEndWith p buf ext caret =
      lb.start + widthBefore l.clusters
        (min (buf.graphemeColumn caret + ext.lastClusters) l.clusters.length)

def MultiLineExtentLandsOnTargetLine (p : ExtentPolicy) : Prop :=
  ∀ (buf : BufferModel) (ext : ChangeExtent) (caret : Nat) (lb : LineBounds) (l : LineSpec),
    0 < ext.lines →
    buf.lineBounds[buf.lineOf caret + ext.lines]? = some lb →
    buf.lines[buf.lineOf caret + ext.lines]? = some l →
    extentEndWith p buf ext caret =
      lb.start + widthBefore l.clusters (min ext.lastClusters l.clusters.length)

def ExtentClampsAtBufferEnd (p : ExtentPolicy) : Prop :=
  ∀ (buf : BufferModel) (ext : ChangeExtent) (caret : Nat),
    0 < ext.lines →
    buf.lines.length ≤ buf.lineOf caret + ext.lines →
    extentEndWith p buf ext caret = buf.len

def TypeOverSelectionIsInsert (p : ExtentPolicy) : Prop :=
  ∀ (buf : BufferModel) (r : ByteRange) (n : Nat),
    typeOverSelectionWith p buf .replace r n = typeOverSelectionWith p buf .insert r n ∧
    typeOverSelectionWith p buf .insert r n =
      some (.insert, { extent := recordExtent buf r, insertedLen := n })

def TypeOverSelectionOnlyWhileTyping (p : ExtentPolicy) : Prop :=
  ∀ (buf : BufferModel) (mode : Mode) (r : ByteRange) (n : Nat),
    mode ≠ .insert → mode ≠ .replace → typeOverSelectionWith p buf mode r n = none

def RepeatIsOneEdit (p : ExtentPolicy) : Prop :=
  ∀ (buf : BufferModel) (ch : ExtentChange) (caret : Nat),
    repeatExtentWith p buf ch caret =
      [ .buffer .openUndoSession
      , .buffer (.replace [({ start := caret, end_ := extentEndWith p buf ch.extent caret },
          ch.insertedLen)])
      , .buffer .closeUndoSession
      , .select (Selection.caret (caret + ch.insertedLen)) ]

end AnthologyVim
