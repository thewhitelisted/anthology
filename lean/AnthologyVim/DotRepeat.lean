import AnthologyVim.Extent

namespace AnthologyVim

inductive VisualOp where
  | delete
  | change (typed : Nat)
  | indent
  | dedent
  | toggleCase
  deriving Repr, DecidableEq, BEq

def VisualOp.isShift : VisualOp → Bool
  | .indent => true
  | .dedent => true
  | _ => false

inductive PlanOp where
  | delete
  | change
  | indent
  | dedent
  | toggleCase
  | overwrite
  deriving Repr, DecidableEq, BEq

def VisualOp.planOp : VisualOp → PlanOp
  | .delete => .delete
  | .change _ => .change
  | .indent => .indent
  | .dedent => .dedent
  | .toggleCase => .toggleCase

def VisualOp.typed : VisualOp → Nat
  | .change n => n
  | _ => 0

inductive SelectionOrigin where
  | keyboard
  | mouse
  deriving Repr, DecidableEq, BEq

structure VisualDot where
  op : VisualOp
  linewise : Bool
  extent : ChangeExtent
  deriving Repr, DecidableEq, BEq

structure ReplaceDot where
  typed : List Nat
  count : Nat
  deriving Repr, DecidableEq, BEq

inductive DotRecord where
  | visual (d : VisualDot)
  | replace (r : ReplaceDot)
  deriving Repr, DecidableEq, BEq

structure DotPlan where
  op : PlanOp
  linewise : Bool
  range : ByteRange
  inserted : Nat
  deriving Repr, DecidableEq, BEq

structure DotPolicy where
  extent : ExtentPolicy := {}
  recordsVisual : Bool := true
  mouseRecords : Bool := true
  countsClusters : Bool := true
  includesHeadCluster : Bool := true
  linewiseCountsSpan : Bool := true
  shiftKeepsLines : Bool := true
  changeKeepsText : Bool := true
  linewiseClampsAtEnd : Bool := true
  visualIgnoresCount : Bool := true
  replaceOverwrites : Bool := true
  overwriteStopsAtLineEnd : Bool := true
  replaceCountsClusters : Bool := true
  backspaceClamped : Bool := true
  backspaceRestores : Bool := true
  recordsNetText : Bool := true
  countRepeatsText : Bool := true
  countIsKept : Bool := true
  countedSessionOverwrites : Bool := true
  deriving Repr, DecidableEq, BEq

def DotPolicy.correct : DotPolicy := {}

def SelectionOrigin.recordsWith (p : DotPolicy) : SelectionOrigin → Bool
  | .keyboard => p.recordsVisual
  | .mouse => p.recordsVisual && p.mouseRecords

def charExtentWith (p : DotPolicy) (buf : BufferModel) (sel : Selection) (r : ByteRange) :
    ChangeExtent :=
  let r := if p.includesHeadCluster then r else ⟨min sel.anchor sel.head, max sel.anchor sel.head⟩
  let ext := recordExtent buf r
  if p.countsClusters then ext
  else if ext.lines = 0 then { ext with lastClusters := r.end_ - r.start }
  else { ext with lastClusters := r.end_ - ((buf.lineBounds[buf.lineOf r.end_]?).map (·.start)).getD 0 }

def recordVisualWith (p : DotPolicy) (buf : BufferModel) (sel : Selection) (op : VisualOp)
    (origin : SelectionOrigin) : Option VisualDot :=
  if !origin.recordsWith p then none
  else
    let shiftOne := op.isShift && !p.shiftKeepsLines
    match sel.kind, selectionRanges buf sel with
    | .visual .char, some [r] =>
      some { op := op, linewise := false
             extent := if shiftOne then { lines := 0, lastClusters := 1 } else charExtentWith p buf sel r }
    | .visual .line, some [_] =>
      let lines := buf.lineOf (max sel.anchor sel.head) - buf.lineOf (min sel.anchor sel.head)
      some { op := op, linewise := true
             extent := { lines := if p.linewiseCountsSpan && !shiftOne then lines else 0, lastClusters := 0 } }
    | _, _ => none

def recordVisual (buf : BufferModel) (sel : Selection) (op : VisualOp) (origin : SelectionOrigin) :
    Option VisualDot :=
  recordVisualWith .correct buf sel op origin

def BufferModel.lineSpan (buf : BufferModel) (first last : Nat) : ByteRange :=
  match buf.lineBounds[first]?, buf.lineBounds[last]? with
  | some a, some b => ⟨a.start, b.end_⟩
  | _, _ => ⟨buf.len, buf.len⟩

def BufferModel.lineStart (buf : BufferModel) (line : Nat) : Nat :=
  ((buf.lineBounds[line]?).map (·.start)).getD buf.len

def repeatVisualWith (p : DotPolicy) (buf : BufferModel) (d : VisualDot) (caret : Nat) : DotPlan :=
  let inserted := if p.changeKeepsText then d.op.typed else 0
  if d.linewise then
    let first := buf.lineOf caret
    let last :=
      if p.linewiseClampsAtEnd then min (first + d.extent.lines) (buf.lines.length - 1)
      else first + d.extent.lines
    { op := d.op.planOp, linewise := true, range := buf.lineSpan first last, inserted := inserted }
  else
    { op := d.op.planOp, linewise := false
      range := ⟨caret, extentEndWith p.extent buf d.extent caret⟩, inserted := inserted }

def repeatVisual (buf : BufferModel) (d : VisualDot) (caret : Nat) : DotPlan :=
  repeatVisualWith .correct buf d caret

def overwriteEndWith (p : DotPolicy) (buf : BufferModel) (caret clusters : Nat) : Nat :=
  if !p.replaceOverwrites then caret
  else if p.overwriteStopsAtLineEnd then extentEndWith p.extent buf ⟨0, clusters⟩ caret
  else if clusters = 0 then caret
  else ((buf.boundaries.filter (caret < ·))[clusters - 1]?).getD buf.len

def overwritePlanWith (p : DotPolicy) (buf : BufferModel) (caret : Nat) (typed : List Nat)
    (copies : Nat) : DotPlan :=
  let clusters := if p.replaceCountsClusters then copies * typed.length else copies * typed.sum
  { op := .overwrite, linewise := false
    range := ⟨caret, overwriteEndWith p buf caret clusters⟩, inserted := copies * typed.sum }

def repeatReplaceWith (p : DotPolicy) (buf : BufferModel) (r : ReplaceDot) (caret : Nat) : DotPlan :=
  overwritePlanWith p buf caret r.typed r.count

def repeatReplace (buf : BufferModel) (r : ReplaceDot) (caret : Nat) : DotPlan :=
  repeatReplaceWith .correct buf r caret

def ChangeExtent.scale (e : ChangeExtent) (k : Nat) : ChangeExtent :=
  { lines := e.lines * k, lastClusters := if e.lines = 0 then e.lastClusters * k else e.lastClusters }

def dotWith (p : DotPolicy) (buf : BufferModel) (rec : DotRecord) (caret : Nat) (count : Option Nat) :
    DotPlan × DotRecord :=
  match rec with
  | .visual d =>
    let used := match count with
      | some k => if p.visualIgnoresCount then d else { d with extent := d.extent.scale k }
      | none => d
    (repeatVisualWith p buf used caret, .visual d)
  | .replace r =>
    let used := match count with
      | some k => if p.countRepeatsText then { r with count := k } else r
      | none => r
    (repeatReplaceWith p buf used caret, .replace (if p.countIsKept then used else r))

def dot (buf : BufferModel) (rec : DotRecord) (caret : Nat) (count : Option Nat) : DotPlan × DotRecord :=
  dotWith .correct buf rec caret count

inductive ReplaceKey where
  | type (bytes : Nat)
  | backspace
  deriving Repr, DecidableEq, BEq

structure ReplaceUnit where
  typed : Nat
  restores : Option ByteRange
  deriving Repr, DecidableEq, BEq

structure ReplaceSession where
  caret : Nat
  next : Nat
  units : List ReplaceUnit
  keys : List Nat
  deriving Repr, DecidableEq, BEq

def ReplaceSession.begin (caret : Nat) : ReplaceSession :=
  { caret := caret, next := caret, units := [], keys := [] }

inductive SessionEdit where
  | typeOver (r : ByteRange) (bytes : Nat)
  | restore (r : ByteRange) (original : Option ByteRange)
  deriving Repr, DecidableEq, BEq

def stepReplaceWith (p : DotPolicy) (start : BufferModel) (s : ReplaceSession) :
    ReplaceKey → ReplaceSession × List SessionEdit
  | .type w =>
    let lineEnd := ((start.lineBounds[start.lineOf s.next]?).map (·.contentEnd)).getD s.next
    if s.next < lineEnd then
      let o := (start.nextGraphemeBoundary s.next).getD lineEnd
      ({ s with caret := s.caret + w, next := o
                units := { typed := w, restores := some ⟨s.next, o⟩ } :: s.units
                keys := s.keys ++ [w] },
       [.typeOver ⟨s.caret, s.caret + (o - s.next)⟩ w])
    else
      ({ s with caret := s.caret + w, units := { typed := w, restores := none } :: s.units
                keys := s.keys ++ [w] },
       [.typeOver ⟨s.caret, s.caret⟩ w])
  | .backspace =>
    match s.units with
    | u :: rest =>
      if p.backspaceRestores then
        ({ s with caret := s.caret - u.typed, next := (u.restores.map (·.start)).getD s.next, units := rest },
         [.restore ⟨s.caret - u.typed, s.caret⟩ u.restores])
      else ({ s with caret := s.caret - u.typed, units := rest }, [])
    | [] =>
      if p.backspaceClamped then (s, [])
      else
        let prev := (start.prevGraphemeBoundary s.caret).getD s.caret
        ({ s with caret := prev, next := prev }, [.restore ⟨prev, s.caret⟩ none])

def runReplaceWith (p : DotPolicy) (start : BufferModel) (s : ReplaceSession) :
    List ReplaceKey → ReplaceSession × List SessionEdit
  | [] => (s, [])
  | k :: rest =>
    let r1 := stepReplaceWith p start s k
    let r2 := runReplaceWith p start r1.1 rest
    (r2.1, r1.2 ++ r2.2)

def ReplaceSession.netWith (p : DotPolicy) (s : ReplaceSession) : List Nat :=
  if p.recordsNetText then s.units.reverse.map (·.typed) else s.keys

def replaceExitWith (p : DotPolicy) (after : BufferModel) (s : ReplaceSession) (count : Nat)
    (prev : Option DotRecord) : Option DotPlan × Option DotRecord :=
  let net := s.netWith p
  if net = [] then (none, prev)
  else
    let copies := count - 1
    let plan :=
      if copies = 0 then none
      else if p.countedSessionOverwrites then some (overwritePlanWith p after s.caret net copies)
      else some { op := .overwrite, linewise := false, range := ⟨s.caret, s.caret⟩, inserted := copies * net.sum }
    (plan, some (.replace { typed := net, count := count }))

def netOf (ks : List ReplaceKey) : List Nat :=
  ks.foldl (fun acc k => match k with
    | .type w => acc ++ [w]
    | .backspace => acc.dropLast) []

abbrev DotWF (buf : BufferModel) (o : Nat) : Prop :=
  buf.wf = true ∧ buf.isGraphemeBoundary o = true

abbrev VisualCharRecordsCase (p : DotPolicy) (buf : BufferModel) (sel : Selection) (op : VisualOp)
    (origin : SelectionOrigin) (r : ByteRange) : Prop :=
  DotWF buf sel.anchor → DotWF buf sel.head → sel.kind = .visual .char →
    selectionRanges buf sel = some [r] →
    recordVisualWith p buf sel op origin = some { op := op, linewise := false, extent := recordExtent buf r }

def VisualCharRecordsExtent (p : DotPolicy) : Prop :=
  ∀ buf sel op origin r, VisualCharRecordsCase p buf sel op origin r

abbrev VisualLineRecordsCase (p : DotPolicy) (buf : BufferModel) (sel : Selection) (op : VisualOp)
    (origin : SelectionOrigin) : Prop :=
  DotWF buf sel.anchor → DotWF buf sel.head → sel.kind = .visual .line →
    recordVisualWith p buf sel op origin =
      some { op := op, linewise := true
             extent := { lines := buf.lineOf (max sel.anchor sel.head) - buf.lineOf (min sel.anchor sel.head)
                         lastClusters := 0 } }

def VisualLineRecordsLines (p : DotPolicy) : Prop :=
  ∀ buf sel op origin, VisualLineRecordsCase p buf sel op origin

abbrev IgnoresOriginCase (p : DotPolicy) (buf : BufferModel) (sel : Selection) (op : VisualOp) : Prop :=
  recordVisualWith p buf sel op .mouse = recordVisualWith p buf sel op .keyboard

def VisualRecordIgnoresOrigin (p : DotPolicy) : Prop :=
  ∀ buf sel op, IgnoresOriginCase p buf sel op

abbrev ChangeIsTypeOverCase (p : DotPolicy) (buf : BufferModel) (sel : Selection) (n : Nat)
    (origin : SelectionOrigin) (r : ByteRange) : Prop :=
  DotWF buf sel.anchor → DotWF buf sel.head → sel.kind = .visual .char →
    selectionRanges buf sel = some [r] →
    (recordVisualWith p buf sel (.change n) origin).map
        (fun d => ({ extent := d.extent, insertedLen := d.op.typed } : ExtentChange)) =
      (typeOverSelectionWith .correct buf .replace r n).map (·.2)

def VisualChangeIsTypeOver (p : DotPolicy) : Prop :=
  ∀ buf sel n origin r, ChangeIsTypeOverCase p buf sel n origin r

abbrev CharRepeatCase (p : DotPolicy) (buf : BufferModel) (d : VisualDot) (caret : Nat) : Prop :=
  d.linewise = false →
    repeatVisualWith p buf d caret =
      { op := d.op.planOp, linewise := false, range := ⟨caret, extentEnd buf d.extent caret⟩
        inserted := d.op.typed }

def VisualCharRepeatsExtent (p : DotPolicy) : Prop :=
  ∀ buf d caret, CharRepeatCase p buf d caret

abbrev CharRepeatSelectionCase (p : DotPolicy) (buf : BufferModel) (d : VisualDot) (caret : Nat) : Prop :=
  DotWF buf caret → d.linewise = false → caret < extentEnd buf d.extent caret →
    selectionRanges buf
        { anchor := caret, head := (buf.prevGraphemeBoundary (extentEnd buf d.extent caret)).getD caret
          kind := .visual .char } =
      some [(repeatVisualWith p buf d caret).range]

def VisualCharRepeatIsKeyboardSelection (p : DotPolicy) : Prop :=
  ∀ buf d caret, CharRepeatSelectionCase p buf d caret

abbrev LineRepeatCase (p : DotPolicy) (buf : BufferModel) (d : VisualDot) (caret : Nat) : Prop :=
  DotWF buf caret → d.linewise = true →
    let first := buf.lineOf caret
    let last := min (first + d.extent.lines) (buf.lines.length - 1)
    repeatVisualWith p buf d caret =
      { op := d.op.planOp, linewise := true, range := buf.lineSpan first last, inserted := d.op.typed } ∧
    selectionRanges buf { anchor := caret, head := buf.lineStart last, kind := .visual .line } =
      some [(repeatVisualWith p buf d caret).range]

def VisualLineRepeatsLines (p : DotPolicy) : Prop :=
  ∀ buf d caret, LineRepeatCase p buf d caret

abbrev ReplaceRepeatCase (p : DotPolicy) (buf : BufferModel) (r : ReplaceDot) (caret : Nat) : Prop :=
  repeatReplaceWith p buf r caret =
    { op := .overwrite, linewise := false
      range := ⟨caret, extentEnd buf ⟨0, r.count * r.typed.length⟩ caret⟩
      inserted := r.count * r.typed.sum }

def ReplaceRepeatOverwrites (p : DotPolicy) : Prop :=
  ∀ buf r caret, ReplaceRepeatCase p buf r caret

abbrev ReplaceLineEndCase (p : DotPolicy) (buf : BufferModel) (r : ReplaceDot) (caret : Nat)
    (lb : LineBounds) (l : LineSpec) : Prop :=
  DotWF buf caret →
    buf.lineBounds[buf.lineOf caret]? = some lb →
    buf.lines[buf.lineOf caret]? = some l →
    repeatReplaceWith p buf r caret =
      { op := .overwrite, linewise := false
        range := ⟨caret, lb.start + widthBefore l.clusters
          (min (buf.graphemeColumn caret + r.count * r.typed.length) l.clusters.length)⟩
        inserted := r.count * r.typed.sum }

def ReplaceRepeatStopsAtLineEnd (p : DotPolicy) : Prop :=
  ∀ buf r caret lb l, ReplaceLineEndCase p buf r caret lb l

abbrev BackspaceAtStartCase (p : DotPolicy) (start : BufferModel) (s : ReplaceSession) : Prop :=
  s.units = [] → stepReplaceWith p start s .backspace = (s, [])

def ReplaceBackspaceStopsAtStart (p : DotPolicy) : Prop :=
  ∀ start s, BackspaceAtStartCase p start s

abbrev BackspaceUndoesCase (p : DotPolicy) (start : BufferModel) (s : ReplaceSession) (w : Nat) : Prop :=
  let typed := stepReplaceWith p start s (.type w)
  stepReplaceWith p start typed.1 .backspace =
    ({ s with keys := s.keys ++ [w] },
     [.restore ⟨s.caret, s.caret + w⟩ (typed.1.units.head?.bind (·.restores))])

def ReplaceBackspaceUndoesKey (p : DotPolicy) : Prop :=
  ∀ start s w, BackspaceUndoesCase p start s w

abbrev NetTextCase (p : DotPolicy) (start : BufferModel) (caret : Nat) (ks : List ReplaceKey) : Prop :=
  DotWF start caret → (runReplaceWith p start (.begin caret) ks).1.netWith p = netOf ks

def ReplaceRecordsNetText (p : DotPolicy) : Prop :=
  ∀ start caret ks, NetTextCase p start caret ks

abbrev ReplaceCountCase (p : DotPolicy) (buf : BufferModel) (r : ReplaceDot) (caret k : Nat) : Prop :=
  1 ≤ k →
    dotWith p buf (.replace r) caret (some k) =
      (repeatReplace buf { r with count := k } caret, .replace { r with count := k }) ∧
    dotWith p buf (.replace r) caret none = (repeatReplace buf r caret, .replace r)

def DotCountRepeatsReplace (p : DotPolicy) : Prop :=
  ∀ buf r caret k, ReplaceCountCase p buf r caret k

abbrev VisualCountCase (p : DotPolicy) (buf : BufferModel) (d : VisualDot) (caret : Nat)
    (count : Option Nat) : Prop :=
  dotWith p buf (.visual d) caret count = (repeatVisual buf d caret, .visual d)

def DotCountIgnoredForVisual (p : DotPolicy) : Prop :=
  ∀ buf d caret count, VisualCountCase p buf d caret count

abbrev CountedExitCase (p : DotPolicy) (after : BufferModel) (s : ReplaceSession) (count : Nat)
    (prev : Option DotRecord) : Prop :=
  1 ≤ count →
    replaceExitWith p after s count prev =
      if s.netWith .correct = [] then (none, prev)
      else
        (if count = 1 then none
         else some { op := .overwrite, linewise := false
                     range := ⟨s.caret, extentEnd after ⟨0, (count - 1) * (s.netWith .correct).length⟩ s.caret⟩
                     inserted := (count - 1) * (s.netWith .correct).sum },
         some (.replace { typed := s.netWith .correct, count := count }))

def CountedReplaceOverwrites (p : DotPolicy) : Prop :=
  ∀ after s count prev, CountedExitCase p after s count prev

end AnthologyVim
