import AnthologyVim.DotRepeatExamples

namespace AnthologyVim.Examples

def wAbc : BufferModel := dotBuf "abc".toList
def wWide : BufferModel := dotBuf "日本".toList
def wTwo : BufferModel := dotBuf "a\nb".toList
def wSixes : BufferModel := dotBuf "abcdef".toList
def wSplit : BufferModel := dotBuf "abc\nde".toList

def wCharSel : Selection := { anchor := 0, head := 2, kind := .visual .char }
def wLineSel : Selection := { anchor := 0, head := 2, kind := .visual .line }

def wTypedSession : ReplaceSession :=
  { caret := 1, next := 1, units := [{ typed := 1, restores := some ⟨0, 1⟩ }], keys := [1] }

theorem sat_visual_char_records :
    DotWF wAbc 0 ∧ DotWF wAbc 2 ∧ wCharSel.kind = .visual .char ∧
    selectionRanges wAbc wCharSel = some [⟨0, 3⟩] := by
  decide

theorem sat_visual_line_records :
    DotWF wTwo 0 ∧ DotWF wTwo 2 ∧ wLineSel.kind = .visual .line := by
  decide

theorem sat_char_repeat_selection :
    DotWF wAbc 0 ∧ ({ op := .delete, linewise := false, extent := ⟨0, 2⟩ } : VisualDot).linewise = false ∧
    0 < extentEnd wAbc ⟨0, 2⟩ 0 := by
  decide

theorem sat_line_repeat :
    DotWF wTwo 0 ∧ ({ op := .delete, linewise := true, extent := ⟨1, 0⟩ } : VisualDot).linewise = true := by
  decide

theorem sat_replace_line_end :
    DotWF wTwo 0 ∧ wTwo.lineBounds[wTwo.lineOf 0]? = some { start := 0, contentEnd := 1, end_ := 2 } ∧
    wTwo.lines[wTwo.lineOf 0]? = some { clusters := [1], breakLen := 1 } := by
  decide

theorem sat_backspace_at_start : (ReplaceSession.begin 1).units = [] := by
  decide

theorem sat_net_text : DotWF wAbc 1 := by
  decide

theorem sat_counts : 1 ≤ 1 ∧ 1 ≤ 3 := by
  decide

theorem wrong_no_visual_record_breaks_char_records :
    ¬ VisualCharRecordsExtent { recordsVisual := false } := by
  intro h
  have := h wAbc wCharSel .delete .keyboard ⟨0, 3⟩ (by decide) (by decide) rfl (by decide)
  revert this
  decide

theorem wrong_mouse_unrecorded_breaks_ignores_origin :
    ¬ VisualRecordIgnoresOrigin { mouseRecords := false } := by
  intro h
  have := h wAbc wCharSel .delete
  revert this
  decide

theorem wrong_byte_count_breaks_char_records :
    ¬ VisualCharRecordsExtent { countsClusters := false } := by
  intro h
  have := h wWide { anchor := 0, head := 3, kind := .visual .char } .delete .keyboard ⟨0, 6⟩
    (by decide) (by decide) rfl (by decide)
  revert this
  decide

theorem wrong_drops_head_cluster_breaks_change_is_type_over :
    ¬ VisualChangeIsTypeOver { includesHeadCluster := false } := by
  intro h
  have := h wAbc wCharSel 1 .mouse ⟨0, 3⟩ (by decide) (by decide) rfl (by decide)
  revert this
  decide

theorem wrong_one_line_breaks_line_records :
    ¬ VisualLineRecordsLines { linewiseCountsSpan := false } := by
  intro h
  have := h wTwo wLineSel .delete .keyboard (by decide) (by decide) rfl
  revert this
  decide

theorem wrong_shift_one_line_breaks_line_records :
    ¬ VisualLineRecordsLines { shiftKeepsLines := false } := by
  intro h
  have := h wTwo wLineSel .indent .keyboard (by decide) (by decide) rfl
  revert this
  decide

theorem wrong_change_drops_text_breaks_char_repeat :
    ¬ VisualCharRepeatsExtent { changeKeepsText := false } := by
  intro h
  have := h wAbc { op := .change 1, linewise := false, extent := ⟨0, 1⟩ } 0 rfl
  revert this
  decide

theorem wrong_caret_column_breaks_char_repeat :
    ¬ VisualCharRepeatsExtent { extent := { multiLineFromLineStart := false } } := by
  intro h
  have := h wSplit { op := .delete, linewise := false, extent := ⟨1, 1⟩ } 1 rfl
  revert this
  decide

theorem wrong_past_line_end_breaks_char_repeat :
    ¬ VisualCharRepeatsExtent { extent := { clampsAtLineEnd := false } } := by
  intro h
  have := h wAbc { op := .delete, linewise := false, extent := ⟨0, 5⟩ } 0 rfl
  revert this
  decide

theorem wrong_no_buffer_end_breaks_char_repeat :
    ¬ VisualCharRepeatsExtent { extent := { clampsAtBufferEnd := false } } := by
  intro h
  have := h wAbc { op := .delete, linewise := false, extent := ⟨2, 1⟩ } 0 rfl
  revert this
  decide

theorem wrong_past_last_line_breaks_line_repeat :
    ¬ VisualLineRepeatsLines { linewiseClampsAtEnd := false } := by
  intro h
  have := (h wTwo { op := .delete, linewise := true, extent := ⟨2, 0⟩ } 0 (by decide) rfl).1
  revert this
  decide

theorem wrong_count_scales_visual_breaks_count_ignored :
    ¬ DotCountIgnoredForVisual { visualIgnoresCount := false } := by
  intro h
  have := h wSixes { op := .delete, linewise := false, extent := ⟨0, 1⟩ } 0 (some 2)
  revert this
  decide

theorem wrong_replace_inserts_breaks_overwrites :
    ¬ ReplaceRepeatOverwrites { replaceOverwrites := false } := by
  intro h
  have := h wAbc { typed := [1, 1], count := 1 } 0
  revert this
  decide

theorem wrong_spills_past_line_breaks_stops_at_line_end :
    ¬ ReplaceRepeatStopsAtLineEnd { overwriteStopsAtLineEnd := false } := by
  intro h
  have := h wTwo { typed := [1, 1], count := 1 } 0 { start := 0, contentEnd := 1, end_ := 2 }
    { clusters := [1], breakLen := 1 } (by decide) (by decide) (by decide)
  revert this
  decide

theorem wrong_counts_typed_bytes_breaks_overwrites :
    ¬ ReplaceRepeatOverwrites { replaceCountsClusters := false } := by
  intro h
  have := h wSixes { typed := [3], count := 1 } 0
  revert this
  decide

theorem wrong_backspace_past_start_breaks_stops_at_start :
    ¬ ReplaceBackspaceStopsAtStart { backspaceClamped := false } := by
  intro h
  have := h wAbc (.begin 1) rfl
  revert this
  decide

theorem wrong_backspace_only_moves_breaks_undoes_key :
    ¬ ReplaceBackspaceUndoesKey { backspaceRestores := false } := by
  intro h
  have := h wAbc (.begin 0) 1
  revert this
  decide

theorem wrong_records_every_key_breaks_net_text :
    ¬ ReplaceRecordsNetText { recordsNetText := false } := by
  intro h
  have := h wAbc 0 [.type 1, .backspace] (by decide)
  revert this
  decide

theorem wrong_count_ignored_breaks_count_repeats :
    ¬ DotCountRepeatsReplace { countRepeatsText := false } := by
  intro h
  have := (h wSixes { typed := [1], count := 1 } 0 2 (by decide)).1
  revert this
  decide

theorem wrong_count_forgotten_breaks_count_repeats :
    ¬ DotCountRepeatsReplace { countIsKept := false } := by
  intro h
  have := (h wSixes { typed := [1], count := 1 } 0 2 (by decide)).1
  revert this
  decide

theorem wrong_counted_session_inserts_breaks_counted_overwrites :
    ¬ CountedReplaceOverwrites { countedSessionOverwrites := false } := by
  intro h
  have := h wSixes wTypedSession 3 none (by decide)
  revert this
  decide

end AnthologyVim.Examples
