import AnthologyVim.Types
import AnthologyVim.Modal
import AnthologyVim.Selection
import AnthologyVim.TextObjects
import AnthologyVim.UndoRepeat
import AnthologyVim.EscCaret

namespace AnthologyVim

def EscConfirmPriority (p : EscPolicy) : Prop :=
  ∀ cfg s,
    s.confirmActive = true →
    let res := stepEscWith p cfg s Key.esc
    res.consumed = true ∧
    res.state.confirmActive = false ∧
    res.state.mode = .normal ∧
    res.state.pending = .empty ∧
    res.state.searchHighlightActive = s.searchHighlightActive ∧
    res.state.undoSessionOpen = false ∧
    res.effects = (if s.undoSessionOpen then [.buffer .closeUndoSession] else [])

def EscPendingPriority (p : EscPolicy) : Prop :=
  ∀ cfg s,
    s.confirmActive = false →
    s.pending.isActive = true →
    let res := stepEscWith p cfg s Key.esc
    let expectedMode := match s.mode with | .operatorPending => .normal | m => m
    res.consumed = true ∧
    res.state.pending = .empty ∧
    res.state.mode = expectedMode ∧
    res.state.searchHighlightActive = s.searchHighlightActive ∧
    res.effects = []

def EscExitModePriority (p : EscPolicy) : Prop :=
  ∀ cfg s,
    s.confirmActive = false →
    s.pending.isActive = false →
    s.mode ≠ .normal →
    let res := stepEscWith p cfg s Key.esc
    res.consumed = true ∧
    res.state.mode = .normal ∧
    res.state.searchHighlightActive = s.searchHighlightActive ∧
    res.state.undoSessionOpen = false ∧
    res.effects = (if s.undoSessionOpen then [.buffer .closeUndoSession] else [])

def EscClearSearchPriority (p : EscPolicy) : Prop :=
  ∀ cfg s,
    s.confirmActive = false →
    s.pending.isActive = false →
    s.mode = .normal →
    cfg.clearSearchOnEsc = true →
    s.searchHighlightActive = true →
    let res := stepEscWith p cfg s Key.esc
    res.consumed = true ∧
    res.state.searchHighlightActive = false ∧
    res.effects = []

def EscUnconsumedForLevel7 (p : EscPolicy) : Prop :=
  ∀ cfg s,
    s.confirmActive = false →
    s.pending.isActive = false →
    s.mode = .normal →
    (cfg.clearSearchOnEsc = false ∨ s.searchHighlightActive = false) →
    let res := stepEscWith p cfg s Key.esc
    res.consumed = false ∧
    res.state = s ∧
    res.effects = []

def EscAliasesEquivalent (p : EscPolicy) : Prop :=
  ∀ cfg s,
    stepEscWith p cfg s Key.ctrlLeftBracket = stepEscWith p cfg s Key.esc ∧
    stepEscWith p cfg s Key.ctrlC = stepEscWith p cfg s Key.esc

def EscStrictlyDecreasesRank (p : EscPolicy) : Prop :=
  ∀ cfg s,
    escRank cfg s > 0 →
    let res := stepEscWith p cfg s Key.esc
    res.consumed = true ∧ escRank cfg res.state < escRank cfg s

def BoundariesIncludeEndpoints : Prop :=
  ∀ buf : BufferModel, buf.wf = true →
    buf.isGraphemeBoundary 0 = true ∧ buf.isGraphemeBoundary buf.len = true

def CrlfNeverSplit : Prop :=
  ∀ (buf : BufferModel) (i : Nat) (l : LineSpec) (lb : LineBounds),
    buf.wf = true →
    buf.lines[i]? = some l →
    buf.lineBounds[i]? = some lb →
    l.breakLen = 2 →
    buf.isGraphemeBoundary (lb.contentEnd + 1) = false

def SelectionRejectsNonBoundary (p : SelectionPolicy) : Prop :=
  ∀ buf sel,
    (buf.isGraphemeBoundary sel.anchor = false ∨ buf.isGraphemeBoundary sel.head = false) →
    selectionRangesWith p buf sel = none

def SelectionRangesWellFormed (p : SelectionPolicy) : Prop :=
  ∀ buf sel rs,
    buf.wf = true →
    selectionRangesWith p buf sel = some rs →
    (∀ r ∈ rs,
      r.start ≤ r.end_ ∧
      r.end_ ≤ buf.len ∧
      buf.isGraphemeBoundary r.start = true ∧
      buf.isGraphemeBoundary r.end_ = true) ∧
    rangesSortedNonOverlapping rs = true

def SelectionCharIncludesEndCluster (p : SelectionPolicy) : Prop :=
  ∀ buf anchor head,
    buf.wf = true →
    buf.isGraphemeBoundary anchor = true →
    buf.isGraphemeBoundary head = true →
    max anchor head < buf.len →
    ∃ r,
      selectionRangesWith p buf { anchor := anchor, head := head, kind := .visual .char } = some [r] ∧
      r.start = min anchor head ∧
      r.end_ = (buf.graphemeAfter (max anchor head)).end_ ∧
      max anchor head < r.end_

def SelectionBlockExcludesLineBreaksAndEmpty (p : SelectionPolicy) : Prop :=
  ∀ buf anchor head toLineEnd rs,
    buf.wf = true →
    selectionRangesWith p buf { anchor := anchor, head := head, kind := .visual (.block toLineEnd) } = some rs →
    ∀ r ∈ rs,
      r.start < r.end_ ∧
      ∃ lb ∈ buf.lineBounds, lb.start ≤ r.start ∧ r.end_ ≤ lb.contentEnd

def SelectionEmptyBuffer (p : SelectionPolicy) : Prop :=
  let emptyBuf : BufferModel := { lines := [{ clusters := [], breakLen := 0 }] }
  selectionRangesWith p emptyBuf (Selection.caret 0) = some [{ start := 0, end_ := 0 }] ∧
  selectionRangesWith p emptyBuf { anchor := 0, head := 0, kind := .visual .char } = some [{ start := 0, end_ := 0 }] ∧
  selectionRangesWith p emptyBuf { anchor := 0, head := 0, kind := .visual .line } = some [{ start := 0, end_ := 0 }] ∧
  ∀ b, selectionRangesWith p emptyBuf { anchor := 0, head := 0, kind := .visual (.block b) } = some []

def SnapBackIsBoundary : Prop :=
  ∀ (buf : BufferModel) (o : Nat),
    buf.wf = true →
    buf.isGraphemeBoundary (buf.snapToGraphemeBoundary o) = true ∧
    buf.snapToGraphemeBoundary o ≤ min o buf.len

def SectionPreambleIsNone (p : TextObjectPolicy) : Prop :=
  ∀ doc cursor scope,
    doc.wf = true →
    (∀ h ∈ doc.headings, cursor < h.start) →
    resolveSectionWith p doc scope cursor = none

def SectionInnerTrimsTrailingBlanks (p : TextObjectPolicy) : Prop :=
  ∀ doc cursor sec,
    doc.wf = true →
    doc.objectAt .section cursor = some sec →
    (∀ l ∈ doc.lines, sec.inner.start ≤ l.start → l.end_ ≤ sec.inner.end_ → l.isBlank = true) →
    resolveSectionWith p doc .inner cursor = none ∧
    resolveSectionWith p doc .around cursor = some sec.outer

def SectionInnerSubsetAround (p : TextObjectPolicy) : Prop :=
  ∀ doc cursor ri,
    doc.wf = true →
    resolveSectionWith p doc .inner cursor = some ri →
    ∃ ra,
      resolveSectionWith p doc .around cursor = some ra ∧
      ra.start ≤ ri.start ∧
      ri.start < ri.end_ ∧
      ri.end_ ≤ ra.end_

def InlineSeekStaysOnCurrentLine (p : TextObjectPolicy) : Prop :=
  ∀ doc kind scope cursor lineSpan r,
    doc.wf = true →
    (kind = .math ∨ kind = .link) →
    doc.objectAt kind cursor = none →
    doc.lineSpanAt cursor = some lineSpan →
    resolveInlineWith p doc kind scope cursor = some r →
    ∃ o ∈ doc.objectsOfKind kind,
      cursor ≤ o.outer.start ∧
      o.outer.start < lineSpan.end_ ∧
      r = (match scope with | .inner => o.inner | .around => o.outer)

def FencedCodeInnerSubsetOuter : Prop :=
  ∀ doc cursor,
    doc.wf = true →
    match resolveFencedCode doc .inner cursor, resolveFencedCode doc .around cursor with
    | none, none => True
    | some ri, some ra => ra.start ≤ ri.start ∧ ri.start ≤ ri.end_ ∧ ri.end_ ≤ ra.end_
    | _, _ => False

def StructuralJumpStrictlyMonotone (p : TextObjectPolicy) : Prop :=
  ∀ doc kind cursor target,
    (structuralJumpWith p doc kind .next cursor = some target → cursor < target) ∧
    (structuralJumpWith p doc kind .prev cursor = some target → target < cursor)

def ReadOnlyEmitsNoBufferEffects (p : EditPolicy) : Prop :=
  ∀ eng act,
    eng.mode = .normal →
    eng.undoSessionOpen = false →
    let res := stepEditWith p true eng act
    res.effects = [] ∧ res.engine.mode = .normal ∧ res.engine.undoSessionOpen = false

def InsertSessionSingleUndoStep (p : EditPolicy) : Prop :=
  ∀ (buf : UndoBuffer) (eng : EditEngine) (bs ps : List Nat),
    buf.sessionStart = none →
    eng.mode = .normal →
    eng.undoSessionOpen = false →
    (bs ++ ps) ≠ [] →
    let run := runEditActionsWith p false eng
      [.enterInsert, .typeBytes bs, .commitPickerBytes ps, .exitInsert]
    run.engine.mode = .normal ∧
    run.engine.undoSessionOpen = false ∧
    run.engine.lastChange = some (.insertText (bs ++ ps)) ∧
    ∃ buf',
      applyEditEffsWith p buf run.effects = .ok buf' ∧
      buf'.sessionStart = none ∧
      buf'.text = buf.text ++ bs ++ ps ∧
      buf'.undoStack = buf.text :: buf.undoStack ∧
      buf'.undo.text = buf.text

def EmptyInsertSessionPreservesRedo (p : EditPolicy) : Prop :=
  ∀ (buf : UndoBuffer) (eng : EditEngine),
    buf.sessionStart = none →
    eng.mode = .normal →
    eng.undoSessionOpen = false →
    let run := runEditActionsWith p false eng [.enterInsert, .exitInsert]
    run.engine.mode = .normal ∧
    run.engine.undoSessionOpen = false ∧
    run.engine.lastChange = eng.lastChange ∧
    applyEditEffsWith p buf run.effects = .ok buf

def NonMutatingPreservesLastChange (p : EditPolicy) : Prop :=
  ∀ readOnly eng op,
    let res := stepEditWith p readOnly eng (.nonMutating op)
    res.effects = [] ∧ res.engine.lastChange = eng.lastChange

def DotRepeatAtomicAndRepeatable (p : EditPolicy) : Prop :=
  ∀ (buf : UndoBuffer) (eng : EditEngine) (bs : List Nat),
    buf.sessionStart = none →
    eng.mode = .normal →
    eng.undoSessionOpen = false →
    eng.lastChange = some (.insertText bs) →
    bs ≠ [] →
    let res := stepEditWith p false eng .dotRepeat
    res.engine.mode = .normal ∧
    res.engine.undoSessionOpen = false ∧
    res.engine.lastChange = some (.insertText bs) ∧
    ∃ buf',
      applyEditEffsWith p buf res.effects = .ok buf' ∧
      buf'.sessionStart = none ∧
      buf'.text = buf.text ++ bs ∧
      buf'.undoStack = buf.text :: buf.undoStack ∧
      buf'.undo.text = buf.text

abbrev LandsOneClusterBackCase (p : EscCaretPolicy) (buf : BufferModel) (t : Nat) (lb : LineBounds) : Prop :=
  LandWF buf t lb → lb.start < t → t ≤ lb.contentEnd →
    let r := escLandWith p buf t
    buf.prevGraphemeBoundary t = some r ∧
    buf.isGraphemeBoundary r = true ∧
    buf.lineOf r = buf.lineOf t ∧
    buf.graphemeColumn r + (if buf.isGraphemeBoundary t then 1 else 0) = buf.graphemeColumn t

def EscLandsOneClusterBack (p : EscCaretPolicy) : Prop :=
  ∀ buf t lb, LandsOneClusterBackCase p buf t lb

abbrev StaysAtLineStartCase (p : EscCaretPolicy) (buf : BufferModel) (t : Nat) (lb : LineBounds) : Prop :=
  LandWF buf t lb → t = lb.start → escLandWith p buf t = t

def EscStaysAtLineStart (p : EscCaretPolicy) : Prop :=
  ∀ buf t lb, StaysAtLineStartCase p buf t lb

abbrev InLineBreakCase (p : EscCaretPolicy) (buf : BufferModel) (t : Nat) (lb : LineBounds) : Prop :=
  LandWF buf t lb → lb.contentEnd < t →
    escLandWith p buf t =
      if lb.start = lb.contentEnd then lb.start
      else (buf.prevGraphemeBoundary lb.contentEnd).getD lb.start

def EscInLineBreakLandsOnLastCluster (p : EscCaretPolicy) : Prop :=
  ∀ buf t lb, InLineBreakCase p buf t lb

abbrev ExitRepeatsCountCase (p : EscCaretPolicy) (cfg : VimConfig) (s : ModalState) (k : Key)
    (x : InsertExit) : Prop :=
  s.wf = true → x.wf = true → s.mode.isTyping = true → s.pending.isActive = false →
    isEscKey .correct k = true →
    let e := escExitWith p cfg s k x
    e.modal = stepEsc cfg s k ∧
    e.modal.state.mode = .normal ∧
    e.again =
      (if (x.count - 1) * x.typed = 0 then none
       else some
         { at_ := x.caret
           bytes := x.typed
           copies := x.count - 1
           overwrite := s.mode == .replace }) ∧
    e.target = some (x.caret + (x.count - 1) * x.typed)

def EscExitRepeatsCount (p : EscCaretPolicy) : Prop :=
  ∀ cfg s k x, ExitRepeatsCountCase p cfg s k x

abbrev ExitAliasesAgreeCase (p : EscCaretPolicy) (cfg : VimConfig) (s : ModalState)
    (x : InsertExit) : Prop :=
  escExitWith p cfg s Key.ctrlLeftBracket x = escExitWith p cfg s Key.esc x ∧
  escExitWith p cfg s Key.ctrlC x = escExitWith p cfg s Key.esc x

def EscExitAliasesAgree (p : EscCaretPolicy) : Prop :=
  ∀ cfg s x, ExitAliasesAgreeCase p cfg s x

abbrev ReplaceExitsAsInsertCase (p : EscCaretPolicy) (cfg : VimConfig) (s : ModalState) (k : Key)
    (x : InsertExit) : Prop :=
  let r := escExitWith p cfg { s with mode := .replace } k x
  let i := escExitWith p cfg { s with mode := .insert } k x
  r.again = i.again.map (fun a => { a with overwrite := true }) ∧ r.target = i.target

def EscReplaceExitsAsInsert (p : EscCaretPolicy) : Prop :=
  ∀ cfg s k x, ReplaceExitsAsInsertCase p cfg s k x

abbrev NoExitNoStepCase (p : EscCaretPolicy) (cfg : VimConfig) (s : ModalState) (k : Key)
    (x : InsertExit) : Prop :=
  s.wf = true →
    (s.mode.isTyping = false ∨ s.pending.isActive = true ∨ isEscKey .correct k = false) →
    let e := escExitWith p cfg s k x
    e.modal = stepEsc cfg s k ∧ e.again = none ∧ e.target = none

def EscNoExitNoStep (p : EscCaretPolicy) : Prop :=
  ∀ cfg s k x, NoExitNoStepCase p cfg s k x

end AnthologyVim
