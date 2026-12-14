import AnthologyTaskLine.Witnesses

namespace AnthologyTaskLine.Examples

open AnthologyTaskLine

theorem wrong_strip_keeps_bullet_breaks_plain_round_trip :
    ¬ PlainRoundTrip { stripToPlain := false } := by
  intro h
  have := h .task (bytes "foo") [] (bytes "foo") (by decide +kernel) (by intro e; cases e)
  revert this
  decide +kernel

theorem wrong_strip_keeps_bullet_breaks_toggle_twice_strips :
    ¬ ToggleTwiceStrips { stripToPlain := false } := by
  intro h
  have := h .task (bytes "- foo") (by decide +kernel) (by decide +kernel) (by intro e; cases e)
  revert this
  decide +kernel

theorem wrong_strip_keeps_bullet_breaks_strip_exact :
    ¬ StripExact { stripToPlain := false } := by
  intro h
  have := h .task (bytes "- [ ] foo") (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_strip_keeps_bullet_breaks_documented_examples :
    ¬ DocumentedExamples { stripToPlain := false } := by
  unfold DocumentedExamples
  decide +kernel

theorem wrong_drop_indent_breaks_set_kind_shape :
    ¬ SetKindShape { keepIndent := false } := by
  intro h
  have := h .task (bytes "  * foo") (by decide +kernel) (by decide +kernel) (by intro e; cases e)
  revert this
  decide +kernel

theorem wrong_drop_indent_breaks_documented_examples :
    ¬ DocumentedExamples { keepIndent := false } := by
  unfold DocumentedExamples
  decide +kernel

theorem wrong_dash_marker_breaks_set_kind_shape :
    ¬ SetKindShape { keepMarker := false } := by
  intro h
  have := h .task (bytes "* foo") (by decide +kernel) (by decide +kernel) (by intro e; cases e)
  revert this
  decide +kernel

theorem wrong_code_lines_convert_breaks_ineligible_untouched :
    ¬ IneligibleUntouched { respectZone := false } := by
  intro h
  have := h .task mixed 1 5 3 (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_numbered_convert_breaks_ineligible_untouched :
    ¬ IneligibleUntouched { skipNumbered := false } := by
  intro h
  have := h .task mixed 1 5 5 (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_blank_convert_breaks_ineligible_untouched :
    ¬ IneligibleUntouched { skipBlank := false } := by
  intro h
  have := h .task mixed 1 5 4 (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_blank_convert_breaks_no_op :
    ¬ NoOpIffNothingEligible { skipBlank := false } := by
  intro h
  have := (h .task nothingEligible 2 2).2 (by
    intro i hi lo up
    have : i = 2 := by omega
    subst this
    decide +kernel +revert)
  revert this
  decide +kernel

theorem wrong_span_past_end_breaks_only_spanned_change :
    ¬ OnlySpannedChange { extraLines := 1 } := by
  intro h
  have := (h .task mixed 1 5).2 6 (by decide) (Or.inr (by decide))
  revert this
  decide +kernel

theorem wrong_span_past_end_breaks_no_op :
    ¬ NoOpIffNothingEligible { extraLines := 1 } := by
  intro h
  have := (h .task nothingEligible 1 3).2 (by
    intro i hi lo up
    match i, lo, up with
    | 1, _, _ | 2, _, _ | 3, _, _ => decide +kernel +revert)
  revert this
  decide +kernel

theorem wrong_per_line_toggle_breaks_selection_alignment :
    ¬ SelectionAlignment { alignSelection := false } := by
  intro h
  have := (h .task mixed 1 5).1 sat_spanned_lacking.1 2 (by decide) (by decide) (by decide)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_per_line_toggle_breaks_second_press_strips :
    ¬ SecondPressStrips { alignSelection := false } := by
  intro h
  have := h .task mixed 1 5 (by intro _ _ _ e; cases e) sat_spanned_lacking.1 2 (by decide)
    (by decide) (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_undo_on_no_op_breaks_undo_steps :
    ¬ UndoSteps { noUndoOnNoop := false } := by
  intro h
  have := h .task nothingEligible 1 3
  revert this
  decide +kernel

theorem wrong_copy_box_breaks_continue_split :
    ¬ ContinueSplit { continueOpenBox := false } := by
  intro h
  have := (h (bytes "- [x] foo") 9 (by decide +kernel)).1 [] dash [space] [91, 120, 93] [space]
    (bytes "foo") (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_copy_box_breaks_continue_examples :
    ¬ ContinueExamples { continueOpenBox := false } := by
  unfold ContinueExamples
  decide +kernel

theorem wrong_continue_drops_indent_breaks_continue_split :
    ¬ ContinueSplit { continueKeepsIndent := false } := by
  intro h
  have := (h (bytes "\t+ foo") 4 (by decide +kernel)).2 [tab] 43 [space] (bytes "foo")
    (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_no_exit_breaks_continue_exit :
    ¬ ContinueExit { exitOnMarkerOnly := false } := by
  intro h
  have := h (bytes "- [ ] ") 6 (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_continue_in_code_breaks_continue_plain_elsewhere :
    ¬ ContinuePlainElsewhere { continueRespectsZone := false } := by
  intro h
  have := h (code (bytes "- [ ] foo")) 9 (Or.inl rfl)
  revert this
  decide +kernel

theorem wrong_split_after_caret_breaks_continue_utf8 :
    ¬ ContinueUtf8 { splitAtCaret := false } := by
  intro h
  have := h (prose accented) 2 (by decide +kernel) (by decide +kernel) (accented.take 3)
    (by decide +kernel)
  revert this
  decide +kernel

end AnthologyTaskLine.Examples
