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

theorem wrong_extra_separator_kept_breaks_set_kind_shape :
    ¬ SetKindShape { singleSpace := false } := by
  intro h
  have := h .task (bytes "-   foo") (by decide +kernel) (by decide +kernel) (by intro e; cases e)
  revert this
  decide +kernel

theorem wrong_extra_separator_kept_breaks_documented_examples :
    ¬ DocumentedExamples { singleSpace := false } := by
  unfold DocumentedExamples
  decide +kernel

theorem wrong_quote_prefix_lost_breaks_quote_prefix_kept :
    ¬ QuotePrefixKept { keepQuote := false } := by
  intro h
  have := h .task (quoted "> " "foo") (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_code_lines_toggle_breaks_ineligible_untouched :
    ¬ IneligibleUntouched { respectCode := false } := by
  intro h
  have := h (staticParser [fencedTask]) .task [fencedTask.text] 0 0 0 (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_headings_toggle_breaks_ineligible_untouched :
    ¬ IneligibleUntouched { respectBlocks := false } := by
  intro h
  have := h (staticParser [itemHeading]) .bullet [itemHeading.text] 0 0 0 (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_numbered_convert_breaks_ineligible_untouched :
    ¬ IneligibleUntouched { skipNumbered := false } := by
  intro h
  have := h (staticParser mixed) .task (mixed.map Line.text) 1 7 5 (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_blank_convert_breaks_ineligible_untouched :
    ¬ IneligibleUntouched { skipBlank := false } := by
  intro h
  have := h (staticParser mixed) .task (mixed.map Line.text) 1 7 4 (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_blank_convert_breaks_no_op :
    ¬ NoOpIffNothingEligible { skipBlank := false } := by
  intro h
  have := (h (staticParser nothingEligible) .task (nothingEligible.map Line.text) 2 2).2 (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_span_past_end_breaks_only_spanned_change :
    ¬ OnlySpannedChange { extraLines := 1 } := by
  intro h
  have := (h (staticParser mixed) .task (mixed.map Line.text) 1 7).2 8 (by decide) (Or.inr (by decide))
  revert this
  decide +kernel

theorem wrong_span_past_end_breaks_no_op :
    ¬ NoOpIffNothingEligible { extraLines := 1 } := by
  intro h
  have := (h (staticParser nothingEligible) .task (nothingEligible.map Line.text) 1 4).2 (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_per_line_toggle_breaks_selection_alignment :
    ¬ SelectionAlignment { alignSelection := false } := by
  intro h
  have := (h (staticParser mixed) .task (mixed.map Line.text) 1 7).1 sat_spanned_lacking.1 2
    (by decide) (by decide) (by decide)
  revert this
  decide +kernel

theorem wrong_per_line_toggle_breaks_second_press_strips :
    ¬ SecondPressStrips { alignSelection := false } := by
  intro h
  have := (h (staticParser mixed) (sat_static_parser_looks_up _) (sat_static_parser_keeps_above _)
    (sat_static_parser_sets_again_only_below_setext _)
    .task (mixed.map Line.text) 1 7 sat_spanned_lacking.1 (fun _ _ _ _ e => by cases e)
    (no_setext_skip_of_reads_prefix (sat_static_parser_reads_prefix _) _ _ _ _)).2 2 (by decide)
  revert this
  decide +kernel

theorem wrong_undo_on_no_op_breaks_undo_steps :
    ¬ UndoSteps { noUndoOnNoop := false } := by
  intro h
  have := h (staticParser nothingEligible) .task (nothingEligible.map Line.text) 1 4
  revert this
  decide +kernel

theorem wrong_copy_box_breaks_continue_split :
    ¬ ContinueSplit { continueOpenBox := false } := by
  intro h
  have := (h (prose (bytes "- [x] foo")) 9 rfl (by decide +kernel) (by decide) (by decide +kernel)).1 [] dash [space]
    [91, 120, 93] [space] (bytes "foo") (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_copy_box_breaks_continue_examples :
    ¬ ContinueExamples { continueOpenBox := false } := by
  unfold ContinueExamples
  decide +kernel

theorem wrong_continue_drops_indent_breaks_continue_split :
    ¬ ContinueSplit { continueKeepsIndent := false } := by
  intro h
  have := (h (prose (bytes "\t+ foo")) 4 rfl (by decide +kernel) (by decide) (by decide +kernel)).2 [tab] 43 [space] (bytes "foo")
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_leading_spaces_moved_breaks_continue_split :
    ¬ ContinueSplit { dropMovedSpaces := false } := by
  intro h
  have := (h (prose (bytes "- [ ] buy  milk")) 9 rfl (by decide +kernel) (by decide) (by decide +kernel)).1 [] dash [space]
    openBox [space] (bytes "buy  milk") (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_marker_before_text_breaks_continue_before_text :
    ¬ ContinueBeforeText { plainBeforeText := false } := by
  intro h
  have := h (prose (bytes "- [ ] foo")) 0 rfl (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_clear_nested_breaks_continue_outdent :
    ¬ ContinueOutdent { outdentNested := false } := by
  intro h
  have := h outdented 10 (bytes "  ") rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl
  revert this
  decide +kernel

theorem wrong_fixed_width_outdent_breaks_continue_outdent :
    ¬ ContinueOutdent { outdentToParent := false } := by
  intro h
  have := h (nested "   - " "") 5 [] rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl
  revert this
  decide +kernel

theorem wrong_no_exit_breaks_continue_exit :
    ¬ ContinueExit { exitOnMarkerOnly := false } := by
  intro h
  have := h (prose (bytes "- [ ] ")) 6 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl
  revert this
  decide +kernel

theorem wrong_quote_line_stays_breaks_continue_quote_exit :
    ¬ ContinueQuoteExit { exitQuoteLine := false } := by
  intro h
  have := (h (quoted "> " "") 2 (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).2
  revert this
  decide +kernel

theorem wrong_all_quote_levels_breaks_continue_quote_exit :
    ¬ ContinueQuoteExit { quoteOneLevel := false } := by
  intro h
  have := (h (quotedIn "> " "> " "") 4 (by decide +kernel) rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).2
  revert this
  decide +kernel

theorem wrong_quote_line_stays_breaks_continue_examples :
    ¬ ContinueExamples { exitQuoteLine := false } := by
  unfold ContinueExamples
  decide +kernel

theorem wrong_plain_after_quoted_line_breaks_continue_quote_text :
    ¬ ContinueQuoteText { continueQuote := false } := by
  intro h
  have := h (quoted "> " "some text") 11 rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_quote_exit_before_prefix_breaks_continue_quote_before_text :
    ¬ ContinueQuoteBeforeText { prefixCaretPlain := false } := by
  intro h
  have := (h (quoted "> " "") 1 (by decide +kernel)).2 (Or.inr ⟨rfl, by decide +kernel⟩)
  revert this
  decide +kernel

theorem wrong_drops_nested_level_breaks_continue_quote_text :
    ¬ ContinueQuoteText { quoteKeepsNested := false } := by
  intro h
  have := h (quotedIn "> " "> " "text") 8 rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_quoted_block_drops_quote_breaks_continue_quoted_block :
    ¬ ContinueQuotedBlock { quotedBlocksKeepQuote := false } := by
  intro h
  have := h { quoted "> " "# foo" with block := .heading } 7 (by decide) (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_quoted_block_drops_quote_breaks_continue_examples :
    ¬ ContinueExamples { quotedBlocksKeepQuote := false } := by
  unfold ContinueExamples
  decide +kernel

theorem wrong_caret_byte_unchanged_breaks_toggle_caret :
    ¬ ToggleCaret { caretFollowsText := false } := by
  intro h
  have := (h (staticParser [prose (bytes "foo")]) .task [(prose (bytes "foo")).text] 0 0 0 1 (prose (bytes "foo")).text rfl).2.2.1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_caret_byte_unchanged_breaks_toggle_caret_examples :
    ¬ ToggleCaretExamples { caretFollowsText := false } := by
  unfold ToggleCaretExamples
  decide +kernel

theorem wrong_caret_kept_in_quote_breaks_toggle_caret :
    ¬ ToggleCaret { quoteCaretToText := false } := by
  intro h
  have := (h (staticParser [quoted "> " "foo"]) .task [(quoted "> " "foo").text] 0 0 0 0 (quoted "> " "foo").text rfl).2.2.2.1
    (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_caret_kept_in_quote_breaks_toggle_caret_examples :
    ¬ ToggleCaretExamples { quoteCaretToText := false } := by
  unfold ToggleCaretExamples
  decide +kernel

theorem wrong_caret_kept_in_indent_breaks_toggle_caret :
    ¬ ToggleCaret { indentCaretToText := false } := by
  intro h
  have := (h (staticParser [prose (bytes "  - foo")]) .task [(prose (bytes "  - foo")).text] 0 0 0 1 (prose (bytes "  - foo")).text rfl).2.2.2.1
    (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_caret_kept_in_indent_breaks_toggle_caret_examples :
    ¬ ToggleCaretExamples { indentCaretToText := false } := by
  unfold ToggleCaretExamples
  decide +kernel

theorem wrong_quote_exit_before_prefix_breaks_continue_examples :
    ¬ ContinueExamples { prefixCaretPlain := false } := by
  unfold ContinueExamples
  decide +kernel

theorem wrong_empty_above_quoted_text_breaks_continue_quote_before_text :
    ¬ ContinueQuoteBeforeText { quoteAboveText := false } := by
  intro h
  have := (h (quoted "> " "some text") 1 (by decide +kernel)).1 (by decide +kernel)
    (Or.inr (by decide +kernel))
  revert this
  decide +kernel

theorem wrong_empty_above_quoted_text_breaks_continue_examples :
    ¬ ContinueExamples { quoteAboveText := false } := by
  unfold ContinueExamples
  decide +kernel

theorem wrong_empty_above_quoted_fence_breaks_continue_quote_before_text :
    ¬ ContinueQuoteBeforeText { blankAboveProseOnly := false } := by
  intro h
  have := (h { quoted "> " "" with block := .verbatim } 1 (by decide +kernel)).1
    (by decide +kernel) (Or.inl (by decide))
  revert this
  decide +kernel

theorem wrong_empty_above_quoted_fence_breaks_continue_examples :
    ¬ ContinueExamples { blankAboveProseOnly := false } := by
  unfold ContinueExamples
  decide +kernel

theorem wrong_quote_above_at_column_zero_breaks_continue_quote_before_text :
    ¬ ContinueQuoteBeforeText { emptyBeforeQuote := false } := by
  intro h
  have := (h (quoted "> " "some text") 0 (by decide +kernel)).2 (Or.inl (by decide +kernel))
  revert this
  decide +kernel

theorem wrong_quote_above_at_column_zero_breaks_continue_examples :
    ¬ ContinueExamples { emptyBeforeQuote := false } := by
  unfold ContinueExamples
  decide +kernel

theorem wrong_no_gap_after_box_breaks_set_kind_shape :
    ¬ SetKindShape { gapAfterBox := false } := by
  intro h
  have := h .task (bytes "-") (by decide +kernel) (by decide +kernel) (by intro e; cases e)
  revert this
  decide +kernel

theorem wrong_caret_at_text_start_plain_breaks_continue_split :
    ¬ ContinueSplit { beforeTextStrict := false } := by
  intro h
  have := (h (prose (bytes "- [ ] foo")) 6 rfl (by decide +kernel) (by decide) (by decide +kernel)).1 [] dash [space]
    openBox [space] (bytes "foo") (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_caret_at_text_start_plain_breaks_continue_examples :
    ¬ ContinueExamples { beforeTextStrict := false } := by
  unfold ContinueExamples
  decide +kernel

theorem wrong_continue_in_code_breaks_continue_plain_elsewhere :
    ¬ ContinuePlainElsewhere { continueRespectsBlock := false } := by
  intro h
  have := h { code (bytes "- [ ] foo") with parsedItem := true } 9 rfl (Or.inl (by decide))
  revert this
  decide +kernel

theorem wrong_split_after_caret_breaks_continue_utf8 :
    ¬ ContinueUtf8 { splitAtCaret := false } := by
  intro h
  have := h accented 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by intro _ e; cases e) (accented.text.take 5) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_continue_in_code_breaks_continue_quoted_block :
    ¬ ContinueQuotedBlock { continueRespectsBlock := false } := by
  intro h
  have := h { quoted "> " "  x = 1" with block := .verbatim } 3 (by decide) (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_toggle_trusts_shape_breaks_ineligible_untouched_on_lazy_star :
    ¬ IneligibleUntouched { parserGatesToggle := false } := by
  intro h
  have := h (staticParser lazyStar) .task (lazyStar.map Line.text) 1 1 1 (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_toggle_trusts_shape_breaks_ineligible_untouched_on_lazy_dash :
    ¬ IneligibleUntouched { parserGatesToggle := false } := by
  intro h
  have := h (staticParser lazyDash) .bullet (lazyDash.map Line.text) 1 1 1 (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_toggle_trusts_shape_breaks_ineligible_untouched_on_synth_unconvertible_split_task :
    ¬ IneligibleUntouched { parserGatesToggle := false } := by
  intro h
  have := h (staticParser synthUnconvertibleSplitTask) .task (synthUnconvertibleSplitTask.map Line.text) 0 0 0 (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_toggle_trusts_shape_breaks_disagreement_examples :
    ¬ DisagreementExamples { parserGatesToggle := false } := by
  unfold DisagreementExamples
  decide +kernel

theorem wrong_continue_trusts_shape_breaks_continue_unparsed_marker_on_lazy_star :
    ¬ ContinueUnparsedMarker { parserGatesContinue := false } := by
  intro h
  have := h (unparsed "* ") 2 rfl rfl (by decide +kernel) rfl
  revert this
  decide +kernel

theorem wrong_continue_trusts_shape_breaks_continue_unparsed_marker_on_lazy_dash :
    ¬ ContinueUnparsedMarker { parserGatesContinue := false } := by
  intro h
  have := h (unparsed "    - bar") 9 rfl rfl (by decide +kernel) rfl
  revert this
  decide +kernel

theorem wrong_continue_trusts_shape_breaks_continue_unparsed_marker_on_synth_unconvertible_split_task :
    ¬ ContinueUnparsedMarker { parserGatesContinue := false } := by
  intro h
  have := h (unparsed "+ ") 2 rfl rfl (by decide +kernel) rfl
  revert this
  decide +kernel

theorem wrong_continue_trusts_shape_breaks_disagreement_examples :
    ¬ DisagreementExamples { parserGatesContinue := false } := by
  unfold DisagreementExamples
  decide +kernel

theorem wrong_byte_indent_breaks_well_formed_parent :
    ¬ WellFormedParent { parentByColumn := false } := by
  intro h
  have := h (nested "\t- " "  ") (bytes "  ") rfl
  revert this
  decide +kernel

theorem wrong_byte_indent_breaks_well_formed_examples :
    ¬ WellFormedExamples { parentByColumn := false } := by
  unfold WellFormedExamples
  decide +kernel

theorem wrong_eight_column_tabs_breaks_well_formed_parent :
    ¬ WellFormedParent { tabStop := 8 } := by
  intro h
  have := h (nested "\t- " "     ") (bytes "     ") rfl
  revert this
  decide +kernel

theorem wrong_eight_column_tabs_breaks_well_formed_examples :
    ¬ WellFormedExamples { tabStop := 8 } := by
  unfold WellFormedExamples
  decide +kernel

theorem wrong_tabs_from_content_breaks_well_formed_parent :
    ¬ WellFormedParent { tabsFromLineStart := false } := by
  intro h
  have := h (nestedIn "> " "  \t- " "     ") (bytes "     ") rfl
  revert this
  decide +kernel

theorem wrong_tabs_from_content_breaks_well_formed_examples :
    ¬ WellFormedExamples { tabsFromLineStart := false } := by
  unfold WellFormedExamples
  decide +kernel

theorem wrong_fixed_width_outdent_breaks_tab_outdent_examples :
    ¬ TabOutdentExamples { outdentToParent := false } := by
  unfold TabOutdentExamples
  decide +kernel

theorem wrong_convert_unconvertible_breaks_converted_lines_are_prose_items :
    ¬ ConvertedLinesAreProseItems { parserGatesConversion := false } := by
  intro h
  have := h (staticParser synthUnconvertiblePlain) (sat_static_parser_keeps_above _) .task (synthUnconvertiblePlain.map Line.text)
    0 1 (by decide +kernel) 1 (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_convert_unconvertible_breaks_ineligible_untouched_on_synth_unconvertible_plain :
    ¬ IneligibleUntouched { parserGatesConversion := false } := by
  intro h
  have := h (staticParser synthUnconvertiblePlain) .task (synthUnconvertiblePlain.map Line.text) 1 1 1 (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_convert_unconvertible_breaks_ineligible_untouched_on_synth_unconvertible_split_task :
    ¬ IneligibleUntouched { parserGatesConversion := false } := by
  intro h
  have := h (staticParser synthUnconvertibleSplitTask) .bullet (synthUnconvertibleSplitTask.map Line.text) 1 1 1 (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_convert_unconvertible_breaks_no_op :
    ¬ NoOpIffNothingEligible { parserGatesConversion := false } := by
  intro h
  have := (h (staticParser synthUnconvertiblePlain) .task (synthUnconvertiblePlain.map Line.text) 1 1).2 (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_convert_unconvertible_breaks_disagreement_examples :
    ¬ DisagreementExamples { parserGatesConversion := false } := by
  unfold DisagreementExamples
  decide +kernel

theorem wrong_unparsed_quote_dropped_breaks_continue_quoted_unparsed_marker :
    ¬ ContinueQuotedUnparsedMarker { unparsedKeepsQuote := false } := by
  intro h
  have := h (unparsedIn "> " "* ") 4 rfl (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_unparsed_quote_dropped_breaks_disagreement_examples :
    ¬ DisagreementExamples { unparsedKeepsQuote := false } := by
  unfold DisagreementExamples
  decide +kernel

theorem wrong_quoted_unparsed_listed_breaks_continue_quoted_unparsed_marker :
    ¬ ContinueQuotedUnparsedMarker { parserGatesQuotedContinue := false } := by
  intro h
  have := h (unparsedIn "> " "    - bar") 11 rfl (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_quoted_unparsed_listed_breaks_disagreement_examples :
    ¬ DisagreementExamples { parserGatesQuotedContinue := false } := by
  unfold DisagreementExamples
  decide +kernel

theorem wrong_continue_trusts_shape_breaks_continue_quoted_unparsed_marker :
    ¬ ContinueQuotedUnparsedMarker { parserGatesContinue := false } := by
  intro h
  have := h (unparsedIn "> " "* ") 4 rfl (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_pre_edit_judgement_breaks_selection_alignment :
    ¬ SelectionAlignment { sequential := false } := by
  intro h
  have := (h recordedParser .task groceries 0 2).1 (by decide +kernel) 1 (by decide) (by decide)
    (by decide)
  revert this
  decide +kernel

theorem wrong_pre_edit_judgement_breaks_sequential_examples :
    ¬ SequentialExamples { sequential := false } := by
  unfold SequentialExamples
  decide +kernel

theorem wrong_pre_edit_judgement_breaks_strip_then_set_restores :
    ¬ StripThenSetRestores { sequential := false } := by
  intro h
  have := h recordedPrefixParser (sat_prefix_parser_looks_up _) .task tabTasks 0 2 (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_pre_edit_judgement_breaks_strip_then_set_restores_on_spaces :
    ¬ StripThenSetRestores { sequential := false } := by
  intro h
  have := h recordedPrefixParser (sat_prefix_parser_looks_up _) .task spaceTasks 0 2 (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_pre_edit_judgement_breaks_second_press_strips :
    ¬ SecondPressStrips { sequential := false } := by
  intro h
  have := (h recordedPrefixParser (sat_prefix_parser_looks_up _) (sat_prefix_parser_keeps_above _)
    (sat_prefix_parser_sets_again_only_below_setext _)
    .task groceries 0 2 (by decide +kernel) (fun _ _ _ _ e => by cases e)
    (no_setext_skip_of_reads_prefix (sat_prefix_parser_reads_prefix _) _ _ _ _)).2 1 (by decide)
  revert this
  decide +kernel

theorem wrong_bottom_up_breaks_selection_alignment :
    ¬ SelectionAlignment { topDown := false } := by
  intro h
  have := (h recordedParser .task groceries 0 2).1 (by decide +kernel) 1 (by decide) (by decide)
    (by decide)
  revert this
  decide +kernel

theorem wrong_bottom_up_breaks_sequential_examples :
    ¬ SequentialExamples { topDown := false } := by
  unfold SequentialExamples
  decide +kernel

theorem wrong_bottom_up_breaks_strip_then_set_restores :
    ¬ StripThenSetRestores { topDown := false } := by
  intro h
  have := h recordedPrefixParser (sat_prefix_parser_looks_up _) .task tabTasks 0 2 (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_convert_unparseable_breaks_selection_alignment :
    ¬ SelectionAlignment { parserGatesConversion := false } := by
  intro h
  have := (h recordedParser .bullet (docOf ["--", "a"]) 0 1).1 (by decide +kernel) 0 (by decide)
    (by decide) (by decide)
  revert this
  decide +kernel

theorem wrong_convert_unparseable_breaks_sequential_examples :
    ¬ SequentialExamples { parserGatesConversion := false } := by
  unfold SequentialExamples
  decide +kernel

theorem wrong_convert_unparseable_breaks_strip_then_set_restores :
    ¬ StripThenSetRestores { parserGatesConversion := false } := by
  intro h
  have := h recordedPrefixParser (sat_prefix_parser_looks_up _) .task orphan 0 1 (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_convert_unparseable_breaks_converted_lines_are_prose_items :
    ¬ ConvertedLinesAreProseItems { parserGatesConversion := false } := by
  intro h
  have := h recordedPrefixParser (sat_prefix_parser_keeps_above _) .bullet (docOf ["--", "a"]) 0 1
    (by decide +kernel) 0 (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_strip_spaces_before_text_breaks_continue_quoted_unparsed_marker :
    ¬ ContinueQuotedUnparsedMarker { quoteSpacesAbove := false } := by
  intro h
  have := h (unparsedIn "> " "    - bar") 2 rfl (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_strip_spaces_before_text_breaks_continue_quote_text :
    ¬ ContinueQuoteText { quoteSpacesAbove := false } := by
  intro h
  have := h (quoted "> " "  foo") 3 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_strip_spaces_before_text_breaks_disagreement_examples :
    ¬ DisagreementExamples { quoteSpacesAbove := false } := by
  unfold DisagreementExamples
  decide +kernel

theorem wrong_strip_spaces_before_text_breaks_continue_examples :
    ¬ ContinueExamples { quoteSpacesAbove := false } := by
  unfold ContinueExamples
  decide +kernel

theorem wrong_keep_moved_spaces_breaks_continue_quote_text :
    ¬ ContinueQuoteText { dropMovedSpaces := false } := by
  intro h
  have := h (quoted "> " "hello  world") 7 rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_keep_moved_spaces_breaks_continue_quoted_unparsed_marker :
    ¬ ContinueQuotedUnparsedMarker { dropMovedSpaces := false } := by
  intro h
  have := h (unparsedIn "> " "* a  b") 5 rfl (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_item_only_guard_breaks_second_press_strips :
    ¬ SecondPressStrips { guardKeepsProse := false } := by
  intro h
  have := (h recordedPrefixParser (sat_prefix_parser_looks_up _) (sat_prefix_parser_keeps_above _)
    (sat_prefix_parser_sets_again_only_below_setext _)
    .bullet spanHtml 0 1 (by decide +kernel) (by decide +kernel)
    (no_setext_skip_of_reads_prefix (sat_prefix_parser_reads_prefix _) _ _ _ _)).2 1 (by decide)
  revert this
  decide +kernel

theorem wrong_item_only_guard_breaks_converted_lines_are_prose_items :
    ¬ ConvertedLinesAreProseItems { guardKeepsProse := false } := by
  intro h
  have := h recordedPrefixParser (sat_prefix_parser_keeps_above _) .bullet spanHtml 0 1
    (by decide +kernel) 1 (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_item_only_guard_breaks_selection_alignment :
    ¬ SelectionAlignment { guardKeepsProse := false } := by
  intro h
  have := (h recordedParser .bullet spanHtml 0 1).1 (by decide +kernel) 1 (by decide) (by decide)
    (by decide)
  revert this
  decide +kernel

theorem wrong_item_only_guard_breaks_ineligible_untouched :
    ¬ IneligibleUntouched { guardKeepsProse := false } := by
  intro h
  have := h recordedParser .bullet spanHtml 1 1 1 (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_item_only_guard_breaks_no_op :
    ¬ NoOpIffNothingEligible { guardKeepsProse := false } := by
  intro h
  have := (h recordedParser .bullet (docOf ["- [ ] <div>"]) 0 0).2 (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_item_only_guard_breaks_guard_examples :
    ¬ GuardExamples { guardKeepsProse := false } := by
  unfold GuardExamples
  decide +kernel

theorem wrong_convert_unparseable_breaks_guard_examples :
    ¬ GuardExamples { parserGatesConversion := false } := by
  unfold GuardExamples
  decide +kernel

theorem wrong_pre_edit_judgement_breaks_guard_examples :
    ¬ GuardExamples { sequential := false } := by
  unfold GuardExamples
  decide +kernel

theorem wrong_strip_top_down_breaks_selection_alignment :
    ¬ SelectionAlignment { stripParallel := false } := by
  intro h
  have := (h recordedParser .bullet (docOf ["- a", "- "]) 0 1).2 (by decide +kernel) 1 (by decide)
    (by decide) (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_strip_top_down_breaks_strip_examples :
    ¬ StripExamples { stripParallel := false } := by
  unfold StripExamples
  decide +kernel

theorem wrong_caret_on_pre_edit_breaks_toggle_caret :
    ¬ ToggleCaret { caretOnTurn := false } := by
  intro h
  have := (h recordedParser .task (docOf ["foo", "    > a"]) 0 1 1 0 (bytes "    > a") rfl).2.2.2.1
    (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_caret_on_pre_edit_breaks_toggle_caret_examples :
    ¬ ToggleCaretExamples { caretOnTurn := false } := by
  unfold ToggleCaretExamples
  decide +kernel

theorem wrong_quote_guard_dropped_breaks_converted_lines_are_prose_items :
    ¬ ConvertedLinesAreProseItems { guardKeepsQuote := false } := by
  intro h
  have := h staticQuoteShiftParser (keeps_above_of_reads_prefix sat_static_quote_shift_parser_reads_prefix)
    .task (docOf ["b", "a"]) 0 1 (by decide +kernel) 1 (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_pre_edit_judgement_breaks_second_press_examples :
    ¬ SecondPressExamples { sequential := false } := by
  unfold SecondPressExamples
  decide +kernel

theorem wrong_bottom_up_breaks_second_press_examples :
    ¬ SecondPressExamples { topDown := false } := by
  unfold SecondPressExamples
  decide +kernel

end AnthologyTaskLine.Examples
