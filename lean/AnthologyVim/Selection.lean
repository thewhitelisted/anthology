import AnthologyVim.Types

namespace AnthologyVim

structure LineSpec where
  clusters : List Nat
  breakLen : Nat
  deriving Repr, DecidableEq, BEq

def LineSpec.contentLen (l : LineSpec) : Nat :=
  l.clusters.foldl (· + ·) 0

def LineSpec.totalLen (l : LineSpec) : Nat :=
  l.contentLen + l.breakLen

structure BufferModel where
  lines : List LineSpec
  deriving Repr, DecidableEq, BEq

def linesWF : List LineSpec → Bool
  | [] => false
  | [last] => last.clusters.all (· > 0) && last.breakLen == 0
  | l :: rest =>
    l.clusters.all (· > 0) && (l.breakLen == 1 || l.breakLen == 2) && linesWF rest

def BufferModel.wf (buf : BufferModel) : Bool :=
  linesWF buf.lines

def BufferModel.len (buf : BufferModel) : Nat :=
  buf.lines.foldl (fun acc l => acc + l.totalLen) 0

def clusterOffsetsFrom (base : Nat) : List Nat → List Nat
  | [] => []
  | w :: rest =>
    let next := base + w
    next :: clusterOffsetsFrom next rest

def lineBoundariesFrom (base : Nat) : List LineSpec → List Nat
  | [] => []
  | l :: rest =>
    let contentEnd := base + l.contentLen
    let lineEnd := contentEnd + l.breakLen
    let cs := clusterOffsetsFrom base l.clusters
    let withBreak := if l.breakLen > 0 then cs ++ [lineEnd] else cs
    withBreak ++ lineBoundariesFrom lineEnd rest

def BufferModel.boundaries (buf : BufferModel) : List Nat :=
  0 :: lineBoundariesFrom 0 buf.lines

def BufferModel.isGraphemeBoundary (buf : BufferModel) (o : Nat) : Bool :=
  buf.boundaries.contains o

def BufferModel.nextGraphemeBoundary (buf : BufferModel) (o : Nat) : Option Nat :=
  buf.boundaries.find? (fun b => o < b)

def BufferModel.prevGraphemeBoundary (buf : BufferModel) (o : Nat) : Option Nat :=
  (buf.boundaries.filter (fun b => b < o)).getLast?

def BufferModel.snapToGraphemeBoundary (buf : BufferModel) (o : Nat) : Nat :=
  let clamped := min o buf.len
  (buf.boundaries.filter (fun b => b ≤ clamped)).getLast?.getD 0

def BufferModel.graphemeAfter (buf : BufferModel) (o : Nat) : ByteRange :=
  { start := o, end_ := (buf.nextGraphemeBoundary o).getD o }

structure LineBounds where
  start : Nat
  contentEnd : Nat
  end_ : Nat
  deriving Repr, DecidableEq, BEq

def lineBoundsAux (base : Nat) : List LineSpec → List LineBounds
  | [] => []
  | l :: rest =>
    let ce := base + l.contentLen
    let e := ce + l.breakLen
    { start := base, contentEnd := ce, end_ := e } :: lineBoundsAux e rest

def BufferModel.lineBounds (buf : BufferModel) : List LineBounds :=
  lineBoundsAux 0 buf.lines

def BufferModel.lineRange (buf : BufferModel) (line : Nat) : Option ByteRange :=
  (buf.lineBounds[line]?).map fun lb => { start := lb.start, end_ := lb.end_ }

def BufferModel.lineContentRange (buf : BufferModel) (line : Nat) : Option ByteRange :=
  (buf.lineBounds[line]?).map fun lb => { start := lb.start, end_ := lb.contentEnd }

def lineOfAux (idx : Nat) (o : Nat) : List LineBounds → Nat
  | [] => idx
  | [_] => idx
  | lb :: rest =>
    if o < lb.end_ then idx else lineOfAux (idx + 1) o rest

def BufferModel.lineOf (buf : BufferModel) (o : Nat) : Nat :=
  lineOfAux 0 o buf.lineBounds

def countClustersBefore (base o : Nat) : List Nat → Nat
  | [] => 0
  | w :: rest =>
    if base + w ≤ o then 1 + countClustersBefore (base + w) o rest else 0

def BufferModel.graphemeColumn (buf : BufferModel) (o : Nat) : Nat :=
  let line := buf.lineOf o
  match buf.lineBounds[line]?, buf.lines[line]? with
  | some lb, some l => countClustersBefore lb.start o l.clusters
  | _, _ => 0

def advanceClusters (base : Nat) : Nat → List Nat → Nat
  | 0, _ => base
  | _, [] => base
  | n + 1, w :: rest => advanceClusters (base + w) n rest

def BufferModel.offsetAtGraphemeColumn (buf : BufferModel) (line col : Nat) : Option Nat :=
  match buf.lineBounds[line]?, buf.lines[line]? with
  | some lb, some l => some (advanceClusters lb.start col l.clusters)
  | _, _ => none

inductive Bias where
  | before
  | after
  deriving Repr, DecidableEq, BEq

structure AppliedEdit where
  replaced : ByteRange
  inserted : ByteRange
  deriving Repr, DecidableEq, BEq

def AppliedEdit.mapOffset (e : AppliedEdit) (o : Nat) (bias : Bias) : Nat :=
  if o < e.replaced.start then
    o
  else if o > e.replaced.end_ then
    o + (e.inserted.end_ - e.inserted.start) - (e.replaced.end_ - e.replaced.start)
  else
    match bias with
    | .before => e.inserted.start
    | .after => e.inserted.end_

structure SelectionPolicy where
  checkBoundaries : Bool := true
  charIncludesEndCluster : Bool := true
  blockExcludesLineBreak : Bool := true
  blockDropsEmptyLines : Bool := true
  deriving Repr, DecidableEq, BEq

def SelectionPolicy.correct : SelectionPolicy := {}

def selectionRangesWith (p : SelectionPolicy) (buf : BufferModel) (sel : Selection) :
    Option (List ByteRange) :=
  if p.checkBoundaries && (!buf.isGraphemeBoundary sel.anchor || !buf.isGraphemeBoundary sel.head) then
    none
  else
    let low := min sel.anchor sel.head
    let high := max sel.anchor sel.head
    match sel.kind with
    | .exclusive => some [{ start := low, end_ := high }]
    | .visual .char =>
      let endOff := if p.charIncludesEndCluster then (buf.graphemeAfter high).end_ else high
      some [{ start := low, end_ := endOff }]
    | .visual .line =>
      let firstLine := buf.lineOf low
      let lastLine := buf.lineOf high
      match buf.lineRange firstLine, buf.lineRange lastLine with
      | some r1, some r2 => some [{ start := r1.start, end_ := r2.end_ }]
      | _, _ => none
    | .visual (.block toLineEnd) =>
      let aCol := buf.graphemeColumn sel.anchor
      let hCol := buf.graphemeColumn sel.head
      let left := min aCol hCol
      let right := max aCol hCol + 1
      let firstLine := buf.lineOf low
      let lastLine := buf.lineOf high
      let lineIndices := List.range (lastLine + 1 - firstLine) |>.map (· + firstLine)
      let ranges := lineIndices.filterMap fun line =>
        match buf.offsetAtGraphemeColumn line left,
              buf.offsetAtGraphemeColumn line right,
              buf.lineContentRange line,
              buf.lineRange line with
        | some s, some rEnd, some cr, some lr =>
          let e :=
            if toLineEnd then
              if p.blockExcludesLineBreak then cr.end_ else lr.end_
            else
              if p.blockExcludesLineBreak then rEnd else lr.end_
          if p.blockDropsEmptyLines then
            if s < e then some { start := s, end_ := e } else none
          else
            some { start := s, end_ := e }
        | _, _, _, _ => none
      some ranges

def selectionRanges (buf : BufferModel) (sel : Selection) : Option (List ByteRange) :=
  selectionRangesWith .correct buf sel

def rangesSortedNonOverlapping : List ByteRange → Bool
  | [] => true
  | [_] => true
  | r1 :: r2 :: rest => decide (r1.end_ ≤ r2.start) && rangesSortedNonOverlapping (r2 :: rest)

end AnthologyVim
