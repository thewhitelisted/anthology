import AnthologyVim.Spec

namespace AnthologyVim.Examples

/-! ## Concrete fixtures shared by `Witnesses.lean` and `Wrong.lean` -/

def cfgClear : VimConfig := { clearSearchOnEsc := true }
def cfgKeep : VimConfig := { clearSearchOnEsc := false }

def pendingPrefix : PendingState :=
  { prefixKeys := [{ code := .char 'g' }], whichKeyOpen := true }

def pendingOp : PendingState :=
  { count := some 2, hasOperator := true }

def confirmState : ModalState :=
  { mode := .commandLine
    confirmActive := true
    pending := pendingPrefix
    searchHighlightActive := true
    undoSessionOpen := true }

def visualPendingState : ModalState :=
  { mode := .visual .char
    confirmActive := false
    pending := pendingPrefix
    searchHighlightActive := true
    undoSessionOpen := false }

def insertActiveState : ModalState :=
  { mode := .insert
    confirmActive := false
    pending := .empty
    searchHighlightActive := true
    undoSessionOpen := true }

def normalSearchState : ModalState :=
  { mode := .normal
    confirmActive := false
    pending := .empty
    searchHighlightActive := true
    undoSessionOpen := false }

def normalIdleState : ModalState :=
  { mode := .normal
    confirmActive := false
    pending := .empty
    searchHighlightActive := false
    undoSessionOpen := false }

/-- Sample buffer with:
    - Line 0: 3-byte UTF-8 cluster + 1-byte ASCII + CRLF (`breakLen = 2`) → bytes `[0..6)`
      Boundaries on line 0: `0, 3, 4, 6` (`contentEnd = 4`, `5` is inside CRLF!)
    - Line 1: 1-byte ASCII + LF (`breakLen = 1`) → bytes `[6..8)`
      Boundaries on line 1: `6, 7, 8`
    - Line 2: empty last line (`breakLen = 0`) → bytes `[8..8)` -/
def sampleBuf : BufferModel :=
  { lines := [
      { clusters := [3, 1], breakLen := 2 },
      { clusters := [1], breakLen := 1 },
      { clusters := [], breakLen := 0 }
    ] }

/-- Sample document with:
    - Preamble line `[0..5)` (non-blank)
    - Heading 1 `# A\n` `[5..9)` (level 1)
    - Blank line `\n` `[9..10)` (blank)
    - Heading 2 `# B\n` `[10..14)` (level 1)
    - Body line `x $a$\n` `[14..20)` (non-blank), math `$a$` outer `[16..19)` inner `[17..18)`
    - Blank line `\n` `[20..21)` (blank)
    - Fenced code `[21..35)` outer, `[25..31)` inner -/
def sampleDoc : DocModel :=
  { len := 35
    lines := [
      { start := 0, end_ := 5, isBlank := false },
      { start := 5, end_ := 9, isBlank := false },
      { start := 9, end_ := 10, isBlank := true },
      { start := 10, end_ := 14, isBlank := false },
      { start := 14, end_ := 20, isBlank := false },
      { start := 20, end_ := 21, isBlank := true },
      { start := 21, end_ := 35, isBlank := false }
    ]
    headings := [
      { start := 5, end_ := 9, level := 1 },
      { start := 10, end_ := 14, level := 1 }
    ]
    objects := [
      { kind := .math, outer := { start := 16, end_ := 19 }, inner := { start := 17, end_ := 18 } },
      { kind := .fencedCode, outer := { start := 21, end_ := 35 }, inner := { start := 25, end_ := 31 } }
    ] }

def sampleUndoBuf : UndoBuffer :=
  { text := [97, 98], undoStack := [[97]], redoStack := [[97, 98, 99]], sessionStart := none }

def normalEngine : EditEngine :=
  { mode := .normal, undoSessionOpen := false, lastChange := some (.insertText [120, 121]) }

/-! ## Satisfiability witnesses for every theorem's hypotheses -/

theorem sat_esc_confirm_priority :
    confirmState.confirmActive = true ∧ confirmState.pending.isActive = true := by
  decide

theorem sat_esc_pending_priority :
    visualPendingState.confirmActive = false ∧ visualPendingState.pending.isActive = true := by
  decide

theorem sat_esc_exit_mode_priority :
    insertActiveState.confirmActive = false ∧
    insertActiveState.pending.isActive = false ∧
    insertActiveState.mode ≠ .normal := by
  decide

theorem sat_esc_clear_search_priority :
    normalSearchState.confirmActive = false ∧
    normalSearchState.pending.isActive = false ∧
    normalSearchState.mode = .normal ∧
    cfgClear.clearSearchOnEsc = true ∧
    normalSearchState.searchHighlightActive = true := by
  decide

theorem sat_esc_unconsumed_for_level7 :
    normalSearchState.confirmActive = false ∧
    normalSearchState.pending.isActive = false ∧
    normalSearchState.mode = .normal ∧
    (cfgKeep.clearSearchOnEsc = false ∨ normalSearchState.searchHighlightActive = false) := by
  decide

theorem sat_esc_strictly_decreases_rank :
    escRank cfgClear confirmState > 0 ∧
    escRank cfgClear visualPendingState > 0 ∧
    escRank cfgClear insertActiveState > 0 ∧
    escRank cfgClear normalSearchState > 0 := by
  decide

theorem sat_boundaries_include_endpoints :
    sampleBuf.wf = true := by
  decide

theorem sat_crlf_never_split :
    sampleBuf.wf = true ∧
    sampleBuf.lines[0]? = some { clusters := [3, 1], breakLen := 2 } ∧
    sampleBuf.lineBounds[0]? = some { start := 0, contentEnd := 4, end_ := 6 } ∧
    ({ clusters := [3, 1], breakLen := 2 } : LineSpec).breakLen = 2 := by
  decide

theorem sat_selection_rejects_non_boundary :
    sampleBuf.isGraphemeBoundary 1 = false ∨ sampleBuf.isGraphemeBoundary 5 = false := by
  decide

theorem sat_selection_ranges_well_formed :
    sampleBuf.wf = true ∧
    (selectionRanges sampleBuf { anchor := 0, head := 3, kind := .visual .char }).isSome = true := by
  decide

theorem sat_selection_char_includes_end_cluster :
    sampleBuf.wf = true ∧
    sampleBuf.isGraphemeBoundary 0 = true ∧
    sampleBuf.isGraphemeBoundary 3 = true ∧
    max 0 3 < sampleBuf.len := by
  decide

theorem sat_selection_block_excludes_line_breaks_and_empty :
    sampleBuf.wf = true ∧
    (selectionRanges sampleBuf
      { anchor := 0, head := 6, kind := .visual (.block true) }).isSome = true := by
  decide

theorem sat_snap_back_is_boundary :
    sampleBuf.wf = true ∧ sampleBuf.isGraphemeBoundary 5 = false := by
  decide

theorem sat_section_preamble_is_none :
    sampleDoc.wf = true ∧ ∀ h ∈ sampleDoc.headings, 2 < h.start := by
  decide

theorem sat_section_inner_trims_trailing_blanks :
    sampleDoc.wf = true ∧
    sampleDoc.objectAt .section 6 = some
      { kind := .section, outer := { start := 5, end_ := 10 }, inner := { start := 9, end_ := 10 } } ∧
    (∀ l ∈ sampleDoc.lines, 9 ≤ l.start → l.end_ ≤ 10 → l.isBlank = true) := by
  decide

theorem sat_section_inner_subset_around :
    sampleDoc.wf = true ∧
    resolveSection sampleDoc .inner 15 = some { start := 14, end_ := 35 } := by
  decide

theorem sat_inline_seek_stays_on_current_line :
    sampleDoc.wf = true ∧
    sampleDoc.objectAt .math 14 = none ∧
    sampleDoc.lineSpanAt 14 = some { start := 14, end_ := 20 } ∧
    resolveInline sampleDoc .math .around 14 = some { start := 16, end_ := 19 } := by
  decide

theorem sat_fenced_code_inner_subset_outer :
    sampleDoc.wf = true ∧
    resolveFencedCode sampleDoc .inner 25 = some { start := 25, end_ := 31 } := by
  decide

theorem sat_structural_jump_strictly_monotone :
    structuralJump sampleDoc .section .next 5 = some 10 ∧
    structuralJump sampleDoc .section .prev 10 = some 5 := by
  decide

theorem sat_read_only_emits_no_buffer_effects :
    normalEngine.mode = .normal ∧ normalEngine.undoSessionOpen = false := by
  decide

theorem sat_insert_session_single_undo_step :
    sampleUndoBuf.sessionStart = none ∧
    normalEngine.mode = .normal ∧
    normalEngine.undoSessionOpen = false ∧
    ([104, 105] ++ [33]) ≠ [] := by
  decide

theorem sat_empty_insert_session_preserves_redo :
    sampleUndoBuf.sessionStart = none ∧
    normalEngine.mode = .normal ∧
    normalEngine.undoSessionOpen = false ∧
    sampleUndoBuf.redoStack ≠ [] := by
  decide

theorem sat_dot_repeat_atomic_and_repeatable :
    sampleUndoBuf.sessionStart = none ∧
    normalEngine.mode = .normal ∧
    normalEngine.undoSessionOpen = false ∧
    normalEngine.lastChange = some (.insertText [120, 121]) ∧
    ([120, 121] : List Nat) ≠ [] := by
  decide

end AnthologyVim.Examples
