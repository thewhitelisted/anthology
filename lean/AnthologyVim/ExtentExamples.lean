import AnthologyVim.Extent

namespace AnthologyVim.Examples

def extBuf : BufferModel :=
  { lines := [{ clusters := [1, 1, 1], breakLen := 1 }, { clusters := [1, 1], breakLen := 0 }] }

def sampleChange : ExtentChange :=
  { extent := { lines := 0, lastClusters := 2 }, insertedLen := 4 }

theorem sat_extent_round_trip :
    extBuf.wf = true ∧ extBuf.isGraphemeBoundary 1 = true ∧ extBuf.isGraphemeBoundary 5 = true ∧
    1 ≤ 5 := by
  decide

theorem sat_extent_end_in_buffer :
    extBuf.wf = true ∧ extBuf.isGraphemeBoundary 1 = true := by
  decide

theorem sat_single_line_extent_is_clamped :
    extBuf.wf = true ∧ extBuf.isGraphemeBoundary 1 = true ∧
    ({ lines := 0, lastClusters := 5 } : ChangeExtent).lines = 0 ∧
    extBuf.lineBounds[extBuf.lineOf 1]? = some { start := 0, contentEnd := 3, end_ := 4 } ∧
    extBuf.lines[extBuf.lineOf 1]? = some { clusters := [1, 1, 1], breakLen := 1 } := by
  decide

theorem sat_multi_line_extent_lands_on_target_line :
    0 < ({ lines := 1, lastClusters := 5 } : ChangeExtent).lines ∧
    extBuf.lineBounds[extBuf.lineOf 1 + 1]? = some { start := 4, contentEnd := 6, end_ := 6 } ∧
    extBuf.lines[extBuf.lineOf 1 + 1]? = some { clusters := [1, 1], breakLen := 0 } := by
  decide

theorem sat_extent_clamps_at_buffer_end :
    0 < ({ lines := 5, lastClusters := 1 } : ChangeExtent).lines ∧
    extBuf.lines.length ≤ extBuf.lineOf 0 + 5 := by
  decide

theorem sat_type_over_selection_only_while_typing :
    Mode.normal ≠ .insert ∧ Mode.normal ≠ .replace := by
  decide

theorem extent_examples :
    extentEnd extBuf { lines := 0, lastClusters := 2 } 1 = 3 ∧
    extentEnd extBuf { lines := 0, lastClusters := 5 } 1 = 3 ∧
    extentEnd extBuf { lines := 1, lastClusters := 1 } 1 = 5 ∧
    extentEnd extBuf { lines := 1, lastClusters := 0 } 0 = 4 ∧
    extentEnd extBuf { lines := 3, lastClusters := 1 } 0 = 6 ∧
    recordExtent extBuf ⟨1, 5⟩ = { lines := 1, lastClusters := 1 } ∧
    recordExtent extBuf ⟨1, 3⟩ = { lines := 0, lastClusters := 2 } ∧
    typeOverSelectionWith .correct extBuf .replace ⟨1, 5⟩ 2 =
      some (.insert, { extent := { lines := 1, lastClusters := 1 }, insertedLen := 2 }) := by
  decide

theorem wrong_unclamped_single_line_breaks_is_clamped :
    ¬ SingleLineExtentIsClamped { clampsAtLineEnd := false } := by
  intro h
  have := h extBuf { lines := 0, lastClusters := 5 } 1 { start := 0, contentEnd := 3, end_ := 4 }
    { clusters := [1, 1, 1], breakLen := 1 } (by decide) (by decide) rfl (by decide) (by decide)
  revert this
  decide

theorem wrong_caret_on_overflow_breaks_is_clamped :
    ¬ SingleLineExtentIsClamped { overflowAdvances := false } := by
  intro h
  have := h extBuf { lines := 0, lastClusters := 5 } 1 { start := 0, contentEnd := 3, end_ := 4 }
    { clusters := [1, 1, 1], breakLen := 1 } (by decide) (by decide) rfl (by decide) (by decide)
  revert this
  decide

theorem wrong_spill_breaks_lands_on_target_line :
    ¬ MultiLineExtentLandsOnTargetLine { multiLineClamps := false } := by
  intro h
  have := h extBuf { lines := 1, lastClusters := 5 } 1 { start := 4, contentEnd := 6, end_ := 6 }
    { clusters := [1, 1], breakLen := 0 } (by decide) (by decide) (by decide)
  revert this
  decide

theorem wrong_caret_column_breaks_lands_on_target_line :
    ¬ MultiLineExtentLandsOnTargetLine { multiLineFromLineStart := false } := by
  intro h
  have := h extBuf { lines := 1, lastClusters := 1 } 1 { start := 4, contentEnd := 6, end_ := 6 }
    { clusters := [1, 1], breakLen := 0 } (by decide) (by decide) (by decide)
  revert this
  decide

theorem wrong_unclamped_single_line_breaks_end_in_buffer :
    ¬ ExtentEndInBuffer { clampsAtLineEnd := false } := by
  intro h
  have := (h extBuf { lines := 0, lastClusters := 9 } 1 (by decide) (by decide)).2.1
  revert this
  decide

theorem wrong_caret_column_breaks_round_trip :
    ¬ ExtentRoundTrip { multiLineFromLineStart := false } := by
  intro h
  have := h extBuf 1 5 (by decide) (by decide) (by decide) (by decide)
  revert this
  decide

theorem wrong_no_buffer_clamp_breaks_clamps_at_buffer_end :
    ¬ ExtentClampsAtBufferEnd { clampsAtBufferEnd := false } := by
  intro h
  have := h extBuf { lines := 5, lastClusters := 1 } 0 (by decide) (by decide)
  revert this
  decide

theorem wrong_keeps_replace_breaks_type_over_selection_is_insert :
    ¬ TypeOverSelectionIsInsert { replaceBecomesInsert := false } := by
  intro h
  have := (h extBuf ⟨1, 3⟩ 1).1
  revert this
  decide

theorem wrong_accepts_normal_breaks_type_over_selection_only_while_typing :
    ¬ TypeOverSelectionOnlyWhileTyping { acceptsOnlyTyping := false } := by
  intro h
  have := h extBuf .normal ⟨1, 3⟩ 1 (by decide) (by decide)
  revert this
  decide

theorem wrong_two_edits_break_repeat_is_one_edit :
    ¬ RepeatIsOneEdit { oneEdit := false } := by
  intro h
  have := h extBuf sampleChange 0
  revert this
  decide

end AnthologyVim.Examples
