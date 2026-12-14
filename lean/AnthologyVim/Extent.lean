import AnthologyVim.Selection

namespace AnthologyVim

structure ChangeExtent where
  lines : Nat
  lastClusters : Nat
  deriving Repr, DecidableEq, BEq

structure ExtentChange where
  extent : ChangeExtent
  insertedLen : Nat
  overwriteClusters : Nat
  deriving Repr, DecidableEq, BEq

structure ExtentPolicy where
  clampsAtLineEnd : Bool := true
  multiLineFromLineStart : Bool := true
  clampsAtBufferEnd : Bool := true
  overwriteStaysOnLine : Bool := true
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
  if ext.lines = 0 then
    if p.clampsAtLineEnd then buf.advanceOnLine line (buf.graphemeColumn caret + ext.lastClusters)
    else caret + ext.lastClusters
  else if line + ext.lines < buf.lines.length then
    buf.advanceOnLine (line + ext.lines)
      (if p.multiLineFromLineStart then ext.lastClusters
       else buf.graphemeColumn caret + ext.lastClusters)
  else if p.clampsAtBufferEnd then buf.len
  else buf.advanceOnLine (buf.lines.length - 1) ext.lastClusters

def overwriteEndWith (p : ExtentPolicy) (buf : BufferModel) (o n : Nat) : Nat :=
  if p.overwriteStaysOnLine then buf.advanceOnLine (buf.lineOf o) (buf.graphemeColumn o + n)
  else o + n

def repeatExtentWith (p : ExtentPolicy) (buf : BufferModel) (ch : ExtentChange) (caret : Nat) :
    List Effect :=
  let e := extentEndWith p buf ch.extent caret
  let oe := overwriteEndWith p buf e ch.overwriteClusters
  if p.oneEdit then
    [ .buffer .openUndoSession
    , .buffer (.replace [({ start := caret, end_ := oe }, ch.insertedLen)])
    , .buffer .closeUndoSession
    , .select (Selection.caret (caret + ch.insertedLen)) ]
  else
    [ .buffer (.replace [({ start := caret, end_ := e }, ch.insertedLen)])
    , .buffer (.replace [({ start := caret + ch.insertedLen, end_ := oe }, 0)])
    , .select (Selection.caret (caret + ch.insertedLen)) ]

def extentEnd (buf : BufferModel) (ext : ChangeExtent) (caret : Nat) : Nat :=
  extentEndWith .correct buf ext caret

def overwriteEnd (buf : BufferModel) (o n : Nat) : Nat :=
  overwriteEndWith .correct buf o n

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

def SingleLineExtentStaysOnLine (p : ExtentPolicy) : Prop :=
  ∀ (buf : BufferModel) (ext : ChangeExtent) (caret : Nat) (lb : LineBounds),
    buf.wf = true →
    buf.isGraphemeBoundary caret = true →
    ext.lines = 0 →
    buf.lineBounds[buf.lineOf caret]? = some lb →
    extentEndWith p buf ext caret ≤ lb.contentEnd

def ExtentClampsAtBufferEnd (p : ExtentPolicy) : Prop :=
  ∀ (buf : BufferModel) (ext : ChangeExtent) (caret : Nat),
    0 < ext.lines →
    buf.lines.length ≤ buf.lineOf caret + ext.lines →
    extentEndWith p buf ext caret = buf.len

def OverwriteStaysOnLine (p : ExtentPolicy) : Prop :=
  ∀ (buf : BufferModel) (o n : Nat) (lb : LineBounds),
    buf.wf = true →
    buf.isGraphemeBoundary o = true →
    buf.lineBounds[buf.lineOf o]? = some lb →
    o ≤ overwriteEndWith p buf o n ∧ overwriteEndWith p buf o n ≤ lb.contentEnd

def RepeatIsOneEdit (p : ExtentPolicy) : Prop :=
  ∀ (buf : BufferModel) (ch : ExtentChange) (caret : Nat),
    repeatExtentWith p buf ch caret =
      [ .buffer .openUndoSession
      , .buffer (.replace [({ start := caret
                              end_ := overwriteEndWith p buf (extentEndWith p buf ch.extent caret)
                                ch.overwriteClusters }, ch.insertedLen)])
      , .buffer .closeUndoSession
      , .select (Selection.caret (caret + ch.insertedLen)) ]

end AnthologyVim
