import AnthologyVim.Types
import AnthologyVim.Modal
import AnthologyVim.Selection
import AnthologyVim.TextObjects
import AnthologyVim.UndoRepeat

namespace AnthologyVim

/-! ## Part A: Modal state machine & `Esc` priority stack (`SPEC.md:290`, Gate 0 C6) -/

/-- Level 1: active `:s/.../c` confirm prompt takes priority over pending state, mode exit,
    and search highlight clearing. Accepted replacements are kept (no undo effect emitted). -/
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

/-- Level 4: when confirm is inactive and pending state (count/operator/prefix/which-key) is active,
    `Esc` cancels the pending state and closes which-key, returning `OperatorPending` to `Normal`
    while keeping `Normal`/`Visual`/`Insert` unchanged. -/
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

/-- Level 5: when confirm and pending are inactive and mode is non-Normal,
    `Esc` exits to `Normal`, closes any open undo session, and does not clear search highlights. -/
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

/-- Level 6: in Normal mode with no confirm/pending, `clear_search_on_esc = true` and active
    search highlights, `Esc` clears search highlights and is consumed. -/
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

/-- Level 7 handoff: when no Vim-owned level applies, `Esc` leaves state unchanged, emits no
    effects, and returns `consumed = false` so the app may run **Back to current**. -/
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

/-- `Esc`, `Ctrl-[`, and `Ctrl-C` behave identically on every state and config (`SPEC.md:289`). -/
def EscAliasesEquivalent (p : EscPolicy) : Prop :=
  ∀ cfg s,
    stepEscWith p cfg s Key.ctrlLeftBracket = stepEscWith p cfg s Key.esc ∧
    stepEscWith p cfg s Key.ctrlC = stepEscWith p cfg s Key.esc

/-- Every consumed `Esc` strictly decreases `escRank`, guaranteeing termination in ≤ 4 presses. -/
def EscStrictlyDecreasesRank (p : EscPolicy) : Prop :=
  ∀ cfg s,
    escRank cfg s > 0 →
    let res := stepEscWith p cfg s Key.esc
    res.consumed = true ∧ escRank cfg res.state < escRank cfg s

/-! ## Part B: UTF-8 / grapheme-safe cursor & selection ranges (Gate 0 C1/C2) -/

/-- `0` and `buf.len` are always grapheme boundaries on a well-formed buffer (Gate 0 C1). -/
def BoundariesIncludeEndpoints : Prop :=
  ∀ buf : BufferModel, buf.wf = true →
    buf.isGraphemeBoundary 0 = true ∧ buf.isGraphemeBoundary buf.len = true

/-- The byte offset between CR and LF in a CRLF line break is never a grapheme boundary (C1). -/
def CrlfNeverSplit : Prop :=
  ∀ (buf : BufferModel) (i : Nat) (l : LineSpec) (lb : LineBounds),
    buf.wf = true →
    buf.lines[i]? = some l →
    buf.lineBounds[i]? = some lb →
    l.breakLen = 2 →
    buf.isGraphemeBoundary (lb.contentEnd + 1) = false

/-- `selectionRanges` refuses any selection whose `anchor` or `head` is not a grapheme boundary (C2). -/
def SelectionRejectsNonBoundary (p : SelectionPolicy) : Prop :=
  ∀ buf sel,
    (buf.isGraphemeBoundary sel.anchor = false ∨ buf.isGraphemeBoundary sel.head = false) →
    selectionRangesWith p buf sel = none

/-- Every range returned by `selectionRanges` is in-bounds, grapheme-aligned, sorted,
    and non-overlapping (Gate 0 C2). -/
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

/-- `Visual(Char)` includes the entire grapheme cluster at `max(anchor, head)` when not at EOF (C2). -/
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

/-- `Visual(Block)` returns strictly non-empty ranges that never include a line break (C2). -/
def SelectionBlockExcludesLineBreaksAndEmpty (p : SelectionPolicy) : Prop :=
  ∀ buf anchor head toLineEnd rs,
    buf.wf = true →
    selectionRangesWith p buf { anchor := anchor, head := head, kind := .visual (.block toLineEnd) } = some rs →
    ∀ r ∈ rs,
      r.start < r.end_ ∧
      ∃ lb ∈ buf.lineBounds, lb.start ≤ r.start ∧ r.end_ ≤ lb.contentEnd

/-- Empty buffer behavior (Gate 0 C2): `Exclusive`, `Char`, `Line` yield `[0..0]`; `Block` yields `[]`. -/
def SelectionEmptyBuffer (p : SelectionPolicy) : Prop :=
  let emptyBuf : BufferModel := { lines := [{ clusters := [], breakLen := 0 }] }
  selectionRangesWith p emptyBuf (Selection.caret 0) = some [{ start := 0, end_ := 0 }] ∧
  selectionRangesWith p emptyBuf { anchor := 0, head := 0, kind := .visual .char } = some [{ start := 0, end_ := 0 }] ∧
  selectionRangesWith p emptyBuf { anchor := 0, head := 0, kind := .visual .line } = some [{ start := 0, end_ := 0 }] ∧
  ∀ b, selectionRangesWith p emptyBuf { anchor := 0, head := 0, kind := .visual (.block b) } = some []

/-- Cursor snap-back after edit mapping always yields a grapheme boundary `≤ min o buf.len` (C3). -/
def SnapBackIsBoundary : Prop :=
  ∀ (buf : BufferModel) (o : Nat),
    buf.wf = true →
    buf.isGraphemeBoundary (buf.snapToGraphemeBoundary o) = true ∧
    buf.snapToGraphemeBoundary o ≤ min o buf.len

/-! ## Part C: Text-object span invariants (Gate 0 C4, `SPEC.md:307-308`) -/

/-- `ih` and `ah` are no-ops in preamble/frontmatter before the first heading (`SPEC.md:307`). -/
def SectionPreambleIsNone (p : TextObjectPolicy) : Prop :=
  ∀ doc cursor scope,
    doc.wf = true →
    (∀ h ∈ doc.headings, cursor < h.start) →
    resolveSectionWith p doc scope cursor = none

/-- `ih` trims trailing blank lines; if a heading has no non-blank body lines, `ih` is `none`
    while `ah` still returns `some` (`SPEC.md:307`). -/
def SectionInnerTrimsTrailingBlanks (p : TextObjectPolicy) : Prop :=
  ∀ doc cursor sec,
    doc.wf = true →
    doc.objectAt .section cursor = some sec →
    (∀ l ∈ doc.lines, sec.inner.start ≤ l.start → l.end_ ≤ sec.inner.end_ → l.isBlank = true) →
    resolveSectionWith p doc .inner cursor = none ∧
    resolveSectionWith p doc .around cursor = some sec.outer

/-- Whenever `ih` succeeds, `ah` succeeds and encloses `ih`, and `ih` is non-empty (`SPEC.md:307`). -/
def SectionInnerSubsetAround (p : TextObjectPolicy) : Prop :=
  ∀ doc cursor ri,
    doc.wf = true →
    resolveSectionWith p doc .inner cursor = some ri →
    ∃ ra,
      resolveSectionWith p doc .around cursor = some ra ∧
      ra.start ≤ ri.start ∧
      ri.start < ri.end_ ∧
      ri.end_ ≤ ra.end_

/-- Inline text objects (`i$`/`a$`, `il`/`al`) seek forward on the current line only (`SPEC.md:308`). -/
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

/-- Fenced code `ic` is contained in `ac` (Gate 0 C4). -/
def FencedCodeInnerSubsetOuter : Prop :=
  ∀ doc cursor,
    doc.wf = true →
    match resolveFencedCode doc .inner cursor, resolveFencedCode doc .around cursor with
    | none, none => True
    | some ri, some ra => ra.start ≤ ri.start ∧ ri.start ≤ ri.end_ ∧ ri.end_ ≤ ra.end_
    | _, _ => False

/-- Structural jumps (`]]`/`[[`, `]$`/`[$`, `]k`/`[k`, `]-`/`[-`) are strictly monotone (Gate 0 C4). -/
def StructuralJumpStrictlyMonotone (p : TextObjectPolicy) : Prop :=
  ∀ doc kind cursor target,
    (structuralJumpWith p doc kind .next cursor = some target → cursor < target) ∧
    (structuralJumpWith p doc kind .prev cursor = some target → target < cursor)

/-! ## Part D: Semantic dot-repeat & undo-session soundness (Gate 0 C3/C6, `SPEC.md:265, 281-284`) -/

/-- Read-only buffers emit zero buffer mutations and never enter Insert mode (C6, `SPEC.md:265`). -/
def ReadOnlyEmitsNoBufferEffects (p : EditPolicy) : Prop :=
  ∀ eng act,
    eng.mode = .normal →
    eng.undoSessionOpen = false →
    let res := stepEditWith p true eng act
    res.effects = [] ∧ res.engine.mode = .normal ∧ res.engine.undoSessionOpen = false

/-- An Insert session (enter → typed text + picker text → Esc) commits as a single undo step
    and undoing it restores the exact original buffer bytes (Gate 0 C3, `SPEC.md:282, 284`). -/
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

/-- An Insert session with no edits leaves no undo step and preserves the redo stack (Gate 0 C3). -/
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

/-- Non-mutating operations (`yank`, `motion`, `search`, `navigate`) emit no buffer effects
    and never overwrite `lastChange` (`SPEC.md:283`). -/
def NonMutatingPreservesLastChange (p : EditPolicy) : Prop :=
  ∀ readOnly eng op,
    let res := stepEditWith p readOnly eng (.nonMutating op)
    res.effects = [] ∧ res.engine.lastChange = eng.lastChange

/-- Dot-repeat (`.`) replays a recorded Insert change atomically as a single undo step,
    leaves the session closed in Normal mode, preserves `lastChange` for repeated `.`,
    and is cleanly undoable (Gate 0 C3, `SPEC.md:283-284`). -/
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

end AnthologyVim
