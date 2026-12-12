import AnthologyVim.Types

namespace AnthologyVim

/-- A single buffer line modelled by its extended grapheme cluster byte widths
    and its line-break byte width (`0` = none on the last line, `1` = LF, `2` = CRLF). -/
structure LineSpec where
  clusters : List Nat
  breakLen : Nat
  deriving Repr, DecidableEq, BEq

def LineSpec.contentLen (l : LineSpec) : Nat :=
  l.clusters.foldl (· + ·) 0

def LineSpec.totalLen (l : LineSpec) : Nat :=
  l.contentLen + l.breakLen

/-- A buffer modelled as a non-empty list of lines (matching `anthology-text` / `ropey`:
    an empty buffer has one empty line; a trailing newline yields a final empty line). -/
structure BufferModel where
  lines : List LineSpec
  deriving Repr, DecidableEq, BEq

/-- Well-formedness of a `BufferModel` (Gate 0 C1):
    - At least one line.
    - Every grapheme cluster has strictly positive byte width.
    - Every non-last line ends with LF (`1`) or CRLF (`2`).
    - The last line has `breakLen = 0`. -/
def linesWF : List LineSpec → Bool
  | [] => false
  | [last] => last.clusters.all (· > 0) && last.breakLen == 0
  | l :: rest =>
    l.clusters.all (· > 0) && (l.breakLen == 1 || l.breakLen == 2) && linesWF rest

def BufferModel.wf (buf : BufferModel) : Bool :=
  linesWF buf.lines

def BufferModel.len (buf : BufferModel) : Nat :=
  buf.lines.foldl (fun acc l => acc + l.totalLen) 0

/-- Prefix-sum boundaries within a single line starting at `base`, excluding `base` itself. -/
def clusterOffsetsFrom (base : Nat) : List Nat → List Nat
  | [] => []
  | w :: rest =>
    let next := base + w
    next :: clusterOffsetsFrom next rest

/-- All grapheme boundaries after `base` for a list of lines. -/
def lineBoundariesFrom (base : Nat) : List LineSpec → List Nat
  | [] => []
  | l :: rest =>
    let contentEnd := base + l.contentLen
    let lineEnd := contentEnd + l.breakLen
    let cs := clusterOffsetsFrom base l.clusters
    let withBreak := if l.breakLen > 0 then cs ++ [lineEnd] else cs
    withBreak ++ lineBoundariesFrom lineEnd rest

/-- Complete sorted list of grapheme boundaries in `0..=buf.len` (Gate 0 C1). -/
def BufferModel.boundaries (buf : BufferModel) : List Nat :=
  0 :: lineBoundariesFrom 0 buf.lines

def BufferModel.isGraphemeBoundary (buf : BufferModel) (o : Nat) : Bool :=
  buf.boundaries.contains o

/-- Smallest grapheme boundary strictly greater than `o` (`none` at `buf.len`). -/
def BufferModel.nextGraphemeBoundary (buf : BufferModel) (o : Nat) : Option Nat :=
  buf.boundaries.find? (fun b => o < b)

/-- Largest grapheme boundary strictly less than `o` (`none` at `0`). -/
def BufferModel.prevGraphemeBoundary (buf : BufferModel) (o : Nat) : Option Nat :=
  (buf.boundaries.filter (fun b => b < o)).getLast?

/-- Largest grapheme boundary `≤ min o buf.len` (C3 cursor snap-back). -/
def BufferModel.snapToGraphemeBoundary (buf : BufferModel) (o : Nat) : Nat :=
  let clamped := min o buf.len
  (buf.boundaries.filter (fun b => b ≤ clamped)).getLast?.getD 0

/-- The cluster starting at `o` (`o..next(o)`, empty at `buf.len`; Gate 0 C2). -/
def BufferModel.graphemeAfter (buf : BufferModel) (o : Nat) : ByteRange :=
  { start := o, end_ := (buf.nextGraphemeBoundary o).getD o }

/-- Computed byte span of a line: `(start, contentEnd, end_)`. -/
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

/-- Line index containing byte offset `o` (Gate 0 C1). -/
def lineOfAux (idx : Nat) (o : Nat) : List LineBounds → Nat
  | [] => idx
  | [_] => idx
  | lb :: rest =>
    if o < lb.end_ then idx else lineOfAux (idx + 1) o rest

def BufferModel.lineOf (buf : BufferModel) (o : Nat) : Nat :=
  lineOfAux 0 o buf.lineBounds

/-- Number of grapheme clusters between the start of `o`'s line and `o` (Gate 0 C1). -/
def countClustersBefore (base o : Nat) : List Nat → Nat
  | [] => 0
  | w :: rest =>
    if base + w ≤ o then 1 + countClustersBefore (base + w) o rest else 0

def BufferModel.graphemeColumn (buf : BufferModel) (o : Nat) : Nat :=
  let line := buf.lineOf o
  match buf.lineBounds[line]?, buf.lines[line]? with
  | some lb, some l => countClustersBefore lb.start o l.clusters
  | _, _ => 0

/-- Byte offset `col` clusters into `line`, clamped to `lineContentRange.end_` (Gate 0 C1). -/
def advanceClusters (base : Nat) : Nat → List Nat → Nat
  | 0, _ => base
  | _, [] => base
  | n + 1, w :: rest => advanceClusters (base + w) n rest

def BufferModel.offsetAtGraphemeColumn (buf : BufferModel) (line col : Nat) : Option Nat :=
  match buf.lineBounds[line]?, buf.lines[line]? with
  | some lb, some l => some (advanceClusters lb.start col l.clusters)
  | _, _ => none

/-- Edit offset-mapping bias matching `anthology_text::Bias` (Gate 0 C3). -/
inductive Bias where
  | before
  | after
  deriving Repr, DecidableEq, BEq

/-- Applied edit record matching `anthology_text::AppliedEdit` (Gate 0 C3). -/
structure AppliedEdit where
  replaced : ByteRange
  inserted : ByteRange
  deriving Repr, DecidableEq, BEq

/-- Map an offset across a single `AppliedEdit` (Gate 0 C3). -/
def AppliedEdit.mapOffset (e : AppliedEdit) (o : Nat) (bias : Bias) : Nat :=
  if o < e.replaced.start then
    o
  else if o > e.replaced.end_ then
    o + (e.inserted.end_ - e.inserted.start) - (e.replaced.end_ - e.replaced.start)
  else
    match bias with
    | .before => e.inserted.start
    | .after => e.inserted.end_

/-- Policy switches for constructing wrong selection models. -/
structure SelectionPolicy where
  checkBoundaries : Bool := true
  charIncludesEndCluster : Bool := true
  blockExcludesLineBreak : Bool := true
  blockDropsEmptyLines : Bool := true
  deriving Repr, DecidableEq, BEq

def SelectionPolicy.correct : SelectionPolicy := {}

/-- Compute the byte ranges for a `Selection` (Gate 0 C2, matching `crates/anthology-text/src/selection.rs`). -/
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

/-- Predicate: ranges are sorted and non-overlapping. -/
def rangesSortedNonOverlapping : List ByteRange → Bool
  | [] => true
  | [_] => true
  | r1 :: r2 :: rest => decide (r1.end_ ≤ r2.start) && rangesSortedNonOverlapping (r2 :: rest)

end AnthologyVim
