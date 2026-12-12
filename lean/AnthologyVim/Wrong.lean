import AnthologyVim.Witnesses

namespace AnthologyVim.Examples

/-! ## Part A: Wrong models failing each `Esc` priority theorem -/

theorem wrong_pending_before_confirm_breaks_confirm_priority :
    ¬ EscConfirmPriority { confirmBeforePending := false } := by
  intro h
  have := h cfgClear confirmState (by decide)
  revert this
  decide

theorem wrong_pending_exits_visual_breaks_pending_priority :
    ¬ EscPendingPriority { pendingKeepsMode := false } := by
  intro h
  have := h cfgClear visualPendingState (by decide) (by decide)
  revert this
  decide

theorem wrong_exit_mode_leaks_session_breaks_exit_mode_priority :
    ¬ EscExitModePriority { exitModeClosesSession := false } := by
  intro h
  have := h cfgClear insertActiveState (by decide) (by decide) (by decide)
  revert this
  decide

theorem wrong_exit_mode_clears_search_breaks_exit_mode_priority :
    ¬ EscExitModePriority { exitModePreservesSearch := false } := by
  intro h
  have := h cfgClear insertActiveState (by decide) (by decide) (by decide)
  revert this
  decide

theorem wrong_always_clears_search_breaks_unconsumed_level7 :
    ¬ EscUnconsumedForLevel7 { respectClearSearchFlag := false } := by
  intro h
  have := h cfgKeep normalSearchState (by decide) (by decide) (by decide) (Or.inl rfl)
  revert this
  decide

theorem wrong_consumes_idle_esc_breaks_unconsumed_level7 :
    ¬ EscUnconsumedForLevel7 { unconsumedWhenIdle := false } := by
  intro h
  have := h cfgClear normalIdleState (by decide) (by decide) (by decide) (Or.inr rfl)
  revert this
  decide

theorem wrong_ignores_ctrl_aliases_breaks_aliases_equivalent :
    ¬ EscAliasesEquivalent { aliasesMatchEsc := false } := by
  intro h
  have := h cfgClear insertActiveState
  revert this
  decide

/-! ## Part B: Wrong models failing each selection theorem -/

theorem wrong_no_boundary_check_breaks_rejects_non_boundary :
    ¬ SelectionRejectsNonBoundary { checkBoundaries := false } := by
  intro h
  have := h sampleBuf (Selection.caret 5) (Or.inl (by decide))
  revert this
  decide

theorem wrong_no_boundary_check_breaks_ranges_well_formed :
    ¬ SelectionRangesWellFormed { checkBoundaries := false } := by
  intro h
  have := (h sampleBuf (Selection.caret 5) [{ start := 5, end_ := 5 }] (by decide) (by decide)).1
    { start := 5, end_ := 5 } (by simp)
  revert this
  decide

theorem wrong_char_exclusive_end_breaks_char_includes_end_cluster :
    ¬ SelectionCharIncludesEndCluster { charIncludesEndCluster := false } := by
  intro h
  rcases h sampleBuf 0 3 (by decide) (by decide) (by decide) (by decide) with ⟨r, hr, _, _, hgt⟩
  have hr' : r = { start := 0, end_ := 3 } := by
    have : some [r] = some [{ start := 0, end_ := 3 }] := hr.symm.trans (by decide)
    exact List.cons.inj (Option.some.inj this) |>.1
  subst hr'
  simp at hgt

theorem wrong_block_includes_linebreak_breaks_block_excludes_linebreaks :
    ¬ SelectionBlockExcludesLineBreaksAndEmpty { blockExcludesLineBreak := false } := by
  intro h
  have hmem := h sampleBuf 0 6 true [{ start := 0, end_ := 6 }, { start := 6, end_ := 8 }]
    (by decide) (by decide) { start := 0, end_ := 6 } (by simp)
  revert hmem
  decide

theorem wrong_block_keeps_empty_lines_breaks_empty_buffer :
    ¬ SelectionEmptyBuffer { blockDropsEmptyLines := false } := by
  intro h
  have := h.2.2.2 false
  revert this
  decide

/-! ## Part C: Wrong models failing each text-object theorem -/

theorem wrong_no_trim_blanks_breaks_section_inner_trims_trailing_blanks :
    ¬ SectionInnerTrimsTrailingBlanks { trimInnerSectionBlanks := false } := by
  intro h
  have := (h sampleDoc 6
    { kind := .section, outer := { start := 5, end_ := 10 }, inner := { start := 9, end_ := 10 } }
    (by decide) (by decide) (by decide)).1
  revert this
  decide

theorem wrong_empty_inner_returns_some_breaks_section_inner_trims_trailing_blanks :
    ¬ SectionInnerTrimsTrailingBlanks { innerEmptyIsNone := false } := by
  intro h
  have := (h sampleDoc 6
    { kind := .section, outer := { start := 5, end_ := 10 }, inner := { start := 9, end_ := 10 } }
    (by decide) (by decide) (by decide)).1
  revert this
  decide

theorem wrong_inline_seeks_next_line_breaks_inline_seek_stays_on_current_line :
    ¬ InlineSeekStaysOnCurrentLine { inlineSeekSameLineOnly := false } := by
  intro h
  have := h sampleDoc .math .around 2 { start := 0, end_ := 5 } { start := 16, end_ := 19 }
    (by decide) (Or.inl rfl) (by decide) (by decide) (by decide)
  rcases this with ⟨o, _, _, hlt, heq⟩
  simp only at heq
  rw [← heq] at hlt
  simp at hlt

theorem wrong_non_strict_jump_breaks_structural_jump_strictly_monotone :
    ¬ StructuralJumpStrictlyMonotone { jumpStrictlyMonotone := false } := by
  intro h
  have := (h sampleDoc .section 5 5).1 (by decide)
  omega

/-! ## Part D: Wrong models failing each undo / dot-repeat theorem -/

theorem wrong_ignores_read_only_breaks_read_only_no_buffer_effects :
    ¬ ReadOnlyEmitsNoBufferEffects { enforceReadOnly := false } := by
  intro h
  have := h normalEngine .enterInsert (by decide) (by decide)
  revert this
  decide

theorem wrong_no_open_session_breaks_insert_single_undo_step :
    ¬ InsertSessionSingleUndoStep { openSessionOnEnter := false } := by
  intro h
  have := h sampleUndoBuf normalEngine [104] [105] (by decide) (by decide) (by decide) (by decide)
  rcases this.2.2.2 with ⟨buf', hok, _, _, hstack, _⟩
  have heval :
      applyEditEffsWith { openSessionOnEnter := false } sampleUndoBuf
        (runEditActionsWith { openSessionOnEnter := false } false normalEngine
          [.enterInsert, .typeBytes [104], .commitPickerBytes [105], .exitInsert]).effects =
      .ok { text := [97, 98, 104, 105], undoStack := [[97, 98, 104], [97, 98], [97]],
            redoStack := [], sessionStart := none } := rfl
  rw [heval] at hok
  injection hok with hbuf
  subst hbuf
  simp [sampleUndoBuf] at hstack

theorem wrong_no_close_session_breaks_insert_single_undo_step :
    ¬ InsertSessionSingleUndoStep { closeSessionOnExit := false } := by
  intro h
  have := h sampleUndoBuf normalEngine [104] [105] (by decide) (by decide) (by decide) (by decide)
  have hclosed := this.2.1
  revert hclosed
  decide

theorem wrong_empty_session_clears_redo_breaks_empty_insert_preserves_redo :
    ¬ EmptyInsertSessionPreservesRedo { emptySessionPreservesRedo := false } := by
  intro h
  have hok := (h sampleUndoBuf normalEngine (by decide) (by decide) (by decide)).2.2.2
  have heval :
      applyEditEffsWith { emptySessionPreservesRedo := false } sampleUndoBuf
        (runEditActionsWith { emptySessionPreservesRedo := false } false normalEngine
          [.enterInsert, .exitInsert]).effects =
      .ok { text := [97, 98], undoStack := [[97, 98], [97]], redoStack := [], sessionStart := none } := rfl
  rw [heval] at hok
  injection hok with hbuf
  simp [sampleUndoBuf] at hbuf

theorem wrong_yank_clobbers_last_change_breaks_non_mutating_preserves_last_change :
    ¬ NonMutatingPreservesLastChange { yankPreservesLastChange := false } := by
  intro h
  have := (h false normalEngine .yank).2
  revert this
  decide

theorem wrong_dot_clears_last_change_breaks_dot_repeat_atomic :
    ¬ DotRepeatAtomicAndRepeatable { dotPreservesLastChange := false } := by
  intro h
  have := (h sampleUndoBuf normalEngine [120, 121]
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.1
  revert this
  decide

theorem wrong_dot_leaks_session_breaks_dot_repeat_atomic :
    ¬ DotRepeatAtomicAndRepeatable { dotClosesSession := false } := by
  intro h
  have := (h sampleUndoBuf normalEngine [120, 121]
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.1
  revert this
  decide

end AnthologyVim.Examples
