import AnthologyVim.UnitWitnesses

namespace AnthologyVim.Examples

theorem wrong_word_before_emoji_breaks_emoji_presentation :
    ¬ EmojiPresentationIsEmoji { emojiBeforeWord := false } := by
  intro h
  have := h keycapF rfl rfl (Or.inr rfl)
  revert this
  decide

theorem wrong_marks_ignored_breaks_emoji_presentation :
    ¬ EmojiPresentationIsEmoji { marksMakeEmoji := false } := by
  intro h
  have := h keycapF rfl rfl (Or.inr rfl)
  revert this
  decide

theorem wrong_text_selector_ignored_breaks_text_presentation :
    ¬ TextPresentationKeepsScalarClass { textSelectorWins := false } := by
  intro h
  have := h faceTextF (Or.inr (Or.inl rfl))
  revert this
  decide

theorem wrong_merged_classes_break_word_run_uniform :
    ¬ WordRunUniform { splitNonWordClasses := false } := by
  intro h
  have := h [.space, .other] 0 .space 1 rfl (by decide) (by decide)
  revert this
  decide

theorem wrong_no_left_extension_breaks_word_run_maximal :
    ¬ WordRunMaximal { extendLeft := false } := by
  intro h
  have := (h [.word, .word] 1 .word rfl).1 0 (by decide)
  revert this
  decide

theorem wrong_no_right_extension_breaks_word_run_maximal :
    ¬ WordRunMaximal { extendRight := false } := by
  intro h
  have := (h [.word, .word] 0 .word rfl).2
  revert this
  decide

theorem wrong_end_counted_after_hit_breaks_word_run_contains_hit :
    ¬ WordRunContainsHit { endCountsFromHit := false } := by
  intro h
  have := (h [.word, .space] 0 .word rfl).2.1
  revert this
  decide

theorem wrong_no_boundary_check_breaks_units_reject_non_boundary :
    ¬ UnitsRejectNonBoundary { checksBoundary := false } := by
  intro h
  have := (h classedBuf 5 (by decide)).1
  revert this
  decide

theorem wrong_empty_at_line_end_breaks_word_at_covers_click :
    ¬ WordAtCoversClick { lineEndTakesLastCluster := false } := by
  intro h
  obtain ⟨r, lb, hr, hlb, h1, h2, h3, h4, hne, _, _⟩ := h classedBuf 15 (by decide) (by decide)
  have hw : classedBuf.wordAtWith { lineEndTakesLastCluster := false } 15 = some ⟨15, 15⟩ := by
    decide
  rw [hw] at hr
  cases hr
  have hlbs : classedBuf.toBuffer.lineBounds = [{ start := 0, contentEnd := 15, end_ := 16 },
      { start := 16, contentEnd := 16, end_ := 16 }] := by decide
  rw [hlbs] at hlb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlb
  rcases hlb with rfl | rfl
  · have := hne (by decide)
    simp at this
  · simp at h1

theorem wrong_content_only_breaks_line_at_is_containing_line :
    ¬ LineAtIsContainingLine { lineUnitKeepsBreak := false } := by
  intro h
  obtain ⟨lb, hlb, hr, _, _⟩ := h classedBuf 0 (by decide) (by decide)
  have hw : classedBuf.lineAtWith { lineUnitKeepsBreak := false } 0 = some ⟨0, 15⟩ := by
    decide
  rw [hw] at hr
  have hlbs : classedBuf.toBuffer.lineBounds = [{ start := 0, contentEnd := 15, end_ := 16 },
      { start := 16, contentEnd := 16, end_ := 16 }] := by decide
  rw [hlbs] at hlb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlb
  rcases hlb with rfl | rfl <;> simp at hr

theorem wrong_backward_anchor_breaks_span_covers :
    ¬ SpanCoversBothUnits { backwardAnchorsOriginEnd := false } := by
  intro h
  have := (h ⟨4, 8⟩ ⟨0, 3⟩ ⟨by decide, by decide, Or.inr (Or.inl ⟨by decide, by decide⟩)⟩).2.1
  revert this
  decide

theorem wrong_forward_anchor_breaks_span_covers :
    ¬ SpanCoversBothUnits { forwardAnchorsOriginStart := false } := by
  intro h
  have := (h ⟨0, 3⟩ ⟨4, 8⟩ ⟨by decide, by decide, Or.inr (Or.inr ⟨by decide, by decide⟩)⟩).1
  revert this
  decide

theorem wrong_forward_head_breaks_span_covers :
    ¬ SpanCoversBothUnits { forwardReachesTargetEnd := false } := by
  intro h
  have := (h ⟨0, 3⟩ ⟨4, 8⟩ ⟨by decide, by decide, Or.inr (Or.inr ⟨by decide, by decide⟩)⟩).2.1
  revert this
  decide

theorem wrong_swapped_ends_break_span_head_follows_target :
    ¬ SpanHeadFollowsTarget { headFollowsTarget := false } := by
  intro h
  have := (h ⟨4, 8⟩ ⟨0, 3⟩ ⟨by decide, by decide, Or.inr (Or.inl ⟨by decide, by decide⟩)⟩).1
    (by decide)
  revert this
  decide

theorem wrong_refuses_operator_pending_breaks_enter_visual :
    ¬ EnterVisualFromAllowedModes { acceptsOperatorPending := false } := by
  intro h
  have := h opPendingState .char sampleSel rfl (Or.inr (Or.inl rfl))
  revert this
  decide

theorem wrong_keeps_pending_breaks_enter_visual :
    ¬ EnterVisualFromAllowedModes { cancelsPending := false } := by
  intro h
  have := h opPendingState .char sampleSel rfl (Or.inr (Or.inl rfl))
  revert this
  decide

theorem wrong_keeps_old_kind_breaks_enter_visual :
    ¬ EnterVisualFromAllowedModes { setsChosenKind := false } := by
  intro h
  have := h visualLineState .char sampleSel rfl (Or.inr (Or.inr ⟨.line, rfl⟩))
  revert this
  decide

theorem wrong_collapses_selection_breaks_enter_visual :
    ¬ EnterVisualFromAllowedModes { keepsSelectionEnds := false } := by
  intro h
  have := h {} .char sampleSel rfl (Or.inl rfl)
  revert this
  decide

theorem wrong_accepts_insert_breaks_enter_visual_refusal :
    ¬ EnterVisualRefusesOtherModes { refusesInsert := false } := by
  intro h
  have := h insertState .char sampleSel (Or.inl (by rintro (h | h | ⟨k, h⟩) <;> cases h))
  revert this
  decide

theorem wrong_ignores_confirm_breaks_enter_visual_refusal :
    ¬ EnterVisualRefusesOtherModes { refusesConfirm := false } := by
  intro h
  have := h confirmNormalState .char sampleSel (Or.inr rfl)
  revert this
  decide

theorem wrong_keeps_pending_breaks_leave_visual :
    ¬ LeaveVisualReturnsToNormal { leaveClearsPending := false } := by
  intro h
  have := h visualPrefixState .char 5 rfl rfl
  revert this
  decide

theorem wrong_caret_at_start_breaks_leave_visual :
    ¬ LeaveVisualReturnsToNormal { leavePutsCaretAtClick := false } := by
  intro h
  have := h visualLineState .line 5 rfl rfl
  revert this
  decide

theorem wrong_accepts_normal_breaks_leave_visual_refusal :
    ¬ LeaveVisualRefusesOutsideVisual { leaveRefusesNormal := false } := by
  intro h
  have := h {} 5 (Or.inl (fun k hk => by cases hk))
  revert this
  decide

theorem wrong_cluster_before_click_breaks_word_at_is_click_run :
    ¬ WordAtIsClickRun { hitStartsAtClick := false } := by
  intro h
  obtain ⟨s, e, hr, hs, he, hel, _, _, _⟩ :=
    (h fooBarBuf 3 0 fooBarBounds fooBarLine (by decide) (by decide) (by decide) (by decide)
      (by decide)).2.2 3 .space (by decide) (Or.inl (by decide))
  have hw : fooBarBuf.wordAtWith { hitStartsAtClick := false } 3 = some ⟨0, 3⟩ := by decide
  rw [hw] at hr
  have key : ∀ s, s ≤ 3 → ∀ e, e ≤ 7 →
      (some ⟨0, 3⟩ : Option ByteRange) =
        some ⟨0 + widthBefore (fooBarLine.clusters.map (·.1)) s,
          0 + widthBefore (fooBarLine.clusters.map (·.1)) e⟩ → ¬ 3 < e := by decide
  exact key s hs e (Nat.le_trans hel (Nat.le_of_eq (by decide))) hr he

theorem wrong_hit_cluster_only_breaks_word_at_is_click_run :
    ¬ WordAtIsClickRun { extendLeft := false, extendRight := false } := by
  intro h
  obtain ⟨s, e, hr, hs, he, hel, _, hleft, _⟩ :=
    (h fooBarBuf 1 0 fooBarBounds fooBarLine (by decide) (by decide) (by decide) (by decide)
      (by decide)).2.2 1 .word (by decide) (Or.inl (by decide))
  have hw : fooBarBuf.wordAtWith { extendLeft := false, extendRight := false } 1 =
      some ⟨1, 2⟩ := by decide
  rw [hw] at hr
  have key : ∀ s, s ≤ 1 → ∀ e, e ≤ 7 →
      (some ⟨1, 2⟩ : Option ByteRange) =
        some ⟨0 + widthBefore (fooBarLine.clusters.map (·.1)) s,
          0 + widthBefore (fooBarLine.clusters.map (·.1)) e⟩ → s = 1 := by decide
  have hs1 := key s hs e (Nat.le_trans hel (Nat.le_of_eq (by decide))) hr
  exact hleft 0 hs1 (by decide)

end AnthologyVim.Examples
