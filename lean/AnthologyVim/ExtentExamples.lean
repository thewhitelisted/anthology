import AnthologyVim.Extent

namespace AnthologyVim.Examples

def extBuf : BufferModel :=
  { lines := [{ clusters := [1, 1, 1], breakLen := 1 }, { clusters := [1, 1], breakLen := 0 }] }

def sampleChange : ExtentChange :=
  { extent := { lines := 0, lastClusters := 2 }, insertedLen := 4, overwriteClusters := 1 }

theorem sat_extent_round_trip :
    extBuf.wf = true ∧ extBuf.isGraphemeBoundary 1 = true ∧ extBuf.isGraphemeBoundary 5 = true ∧
    1 ≤ 5 := by
  decide

theorem sat_extent_end_in_buffer :
    extBuf.wf = true ∧ extBuf.isGraphemeBoundary 1 = true := by
  decide

theorem sat_single_line_extent_stays_on_line :
    extBuf.wf = true ∧ extBuf.isGraphemeBoundary 1 = true ∧
    ({ lines := 0, lastClusters := 5 } : ChangeExtent).lines = 0 ∧
    extBuf.lineBounds[extBuf.lineOf 1]? = some { start := 0, contentEnd := 3, end_ := 4 } := by
  decide

theorem sat_extent_clamps_at_buffer_end :
    0 < ({ lines := 5, lastClusters := 1 } : ChangeExtent).lines ∧
    extBuf.lines.length ≤ extBuf.lineOf 0 + 5 := by
  decide

theorem sat_overwrite_stays_on_line :
    extBuf.wf = true ∧ extBuf.isGraphemeBoundary 2 = true ∧
    extBuf.lineBounds[extBuf.lineOf 2]? = some { start := 0, contentEnd := 3, end_ := 4 } := by
  decide

theorem extent_examples :
    extentEnd extBuf { lines := 0, lastClusters := 2 } 1 = 3 ∧
    extentEnd extBuf { lines := 0, lastClusters := 5 } 1 = 3 ∧
    extentEnd extBuf { lines := 1, lastClusters := 1 } 1 = 5 ∧
    extentEnd extBuf { lines := 1, lastClusters := 0 } 0 = 4 ∧
    extentEnd extBuf { lines := 3, lastClusters := 1 } 0 = 6 ∧
    recordExtent extBuf ⟨1, 5⟩ = { lines := 1, lastClusters := 1 } ∧
    recordExtent extBuf ⟨1, 3⟩ = { lines := 0, lastClusters := 2 } ∧
    overwriteEnd extBuf 1 5 = 3 ∧
    overwriteEnd extBuf 4 1 = 5 := by
  decide

theorem wrong_unclamped_single_line_breaks_stays_on_line :
    ¬ SingleLineExtentStaysOnLine { clampsAtLineEnd := false } := by
  intro h
  have := h extBuf { lines := 0, lastClusters := 5 } 1 { start := 0, contentEnd := 3, end_ := 4 }
    (by decide) (by decide) rfl (by decide)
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

theorem wrong_overwrite_crosses_line_breaks_overwrite_stays_on_line :
    ¬ OverwriteStaysOnLine { overwriteStaysOnLine := false } := by
  intro h
  have := (h extBuf 2 5 { start := 0, contentEnd := 3, end_ := 4 } (by decide) (by decide)
    (by decide)).2
  revert this
  decide

theorem wrong_two_edits_break_repeat_is_one_edit :
    ¬ RepeatIsOneEdit { oneEdit := false } := by
  intro h
  have := h extBuf sampleChange 0
  revert this
  decide

end AnthologyVim.Examples
