import AnthologyMathSpacing.Unique
import AnthologyMathSpacing.Witnesses

namespace AnthologyMathSpacing.Wrong

open AnthologyMathSpacing

theorem wrong_script_keeps_all_breaks_book :
    ¬ SpacingMatchesBook { scriptDrops := false } := by
  intro h
  have := h .ord .rel S
  revert this
  decide +kernel

theorem wrong_script_keeps_all_breaks_program :
    ¬ SpacingMatchesProgram { scriptDrops := false } := by
  intro h
  have := h .ord .rel S
  revert this
  decide +kernel

theorem wrong_script_keeps_all_breaks_script_spaces :
    ¬ ScriptKeepsOnlyOperatorSpaces { scriptDrops := false } := by
  intro h
  have := h .ord .bin .script false (Or.inl rfl)
  revert this
  decide +kernel

theorem wrong_script_drops_all_breaks_book :
    ¬ SpacingMatchesBook { scriptKeepsOps := false } := by
  intro h
  have := h .op .ord S
  revert this
  decide +kernel

theorem wrong_script_drops_all_breaks_script_spaces :
    ¬ ScriptKeepsOnlyOperatorSpaces { scriptKeepsOps := false } := by
  intro h
  have := h .op .ord .scriptScript true (Or.inr rfl)
  revert this
  decide +kernel

theorem wrong_cramped_drops_breaks_book :
    ¬ SpacingMatchesBook { crampedDrops := true } := by
  intro h
  have := h .ord .bin T'
  revert this
  decide +kernel

theorem wrong_swapped_sides_breaks_book :
    ¬ SpacingMatchesBook { leftThenRight := false } := by
  intro h
  have := h .punct .ord T
  revert this
  decide +kernel

theorem wrong_swapped_sides_breaks_program :
    ¬ SpacingMatchesProgram { leftThenRight := false } := by
  intro h
  have := h .ord .punct T
  revert this
  decide +kernel

theorem wrong_space_between_relations_breaks_book :
    ¬ SpacingMatchesBook { relRel := 5 } := by
  intro h
  have := h .rel .rel T
  revert this
  decide +kernel

theorem wrong_medium_as_thick_breaks_book :
    ¬ SpacingMatchesBook { medium := 5 } := by
  intro h
  have := h .ord .bin T
  revert this
  decide +kernel

theorem wrong_thick_of_six_breaks_range :
    ¬ SpacingRange { thick := 6 } := by
  intro h
  have := h .ord .rel T
  revert this
  decide +kernel

theorem wrong_start_kept_breaks_rule :
    ¬ DemotionRule { atStart := false } := by
  intro h
  have := h [.bin, .ord] 0
  revert this
  decide +kernel

theorem wrong_start_kept_breaks_tex_procedure :
    ¬ DemotionFollowsTex { atStart := false } := by
  intro h
  have := h [.bin, .ord]
  revert this
  decide +kernel

theorem wrong_end_kept_breaks_rule :
    ¬ DemotionRule { atEnd := false } := by
  intro h
  have := h [.ord, .bin] 1
  revert this
  decide +kernel

theorem wrong_end_kept_breaks_tex_procedure :
    ¬ DemotionFollowsTex { atEnd := false } := by
  intro h
  have := h [.ord, .bin]
  revert this
  decide +kernel

theorem wrong_raw_previous_breaks_rule :
    ¬ DemotionRule { resolvedPrevious := false } := by
  intro h
  have := h [.bin, .bin, .ord] 1
  revert this
  decide +kernel

theorem wrong_raw_previous_breaks_tex_procedure :
    ¬ DemotionFollowsTex { resolvedPrevious := false } := by
  intro h
  have := h [.bin, .bin, .ord]
  revert this
  decide +kernel

theorem wrong_first_only_breaks_rule :
    ¬ DemotionRule { everyBin := false } := by
  intro h
  have := h [.bin, .ord, .bin] 2
  revert this
  decide +kernel

theorem wrong_first_only_breaks_tex_procedure :
    ¬ DemotionFollowsTex { everyBin := false } := by
  intro h
  have := h [.bin, .ord, .bin]
  revert this
  decide +kernel

theorem wrong_first_only_breaks_idempotence :
    ¬ DemotionIdempotent { everyBin := false } := by
  intro h
  have := h [.bin, .ord, .bin]
  revert this
  decide +kernel

theorem wrong_missing_left_neighbour_breaks_impossible_pairs :
    ∀ c ∈ Policy.correct.after,
      ¬ NoImpossiblePair { after := Policy.correct.after.erase c } := by
  intro c hc h
  have := h [.ord, c, .bin, .ord] 1 c .bin
  clear h
  revert this
  revert c
  decide +kernel

theorem wrong_missing_right_neighbour_breaks_impossible_pairs :
    ∀ c ∈ Policy.correct.before,
      ¬ NoImpossiblePair { before := Policy.correct.before.erase c } := by
  intro c hc h
  have := h [.ord, .bin, c, .ord] 1 .bin c
  clear h
  revert this
  revert c
  decide +kernel

theorem wrong_demoted_after_closing_breaks_rule :
    ¬ DemotionRule { after := .closing :: Policy.correct.after } := by
  intro h
  have := h [.closing, .bin, .ord] 1
  revert this
  decide +kernel

theorem wrong_demoted_before_opening_breaks_rule :
    ¬ DemotionRule { before := .opening :: Policy.correct.before } := by
  intro h
  have := h [.ord, .bin, .opening] 1
  revert this
  decide +kernel

theorem wrong_display_numerator_in_script_breaks_styles :
    ¬ StylesMatchBook { displayNumIsText := false } := by
  intro h
  have := h .num
  revert this
  decide +kernel

theorem wrong_script_of_script_breaks_styles :
    ¬ StylesMatchBook { scriptShrinks := false } := by
  intro h
  have := h .sup
  revert this
  decide +kernel

theorem wrong_script_of_script_breaks_settling :
    ¬ StylesSettle { scriptShrinks := false } := by
  intro h
  have := h [.sup, .sup, .sup] T (Or.inl (by decide))
  revert this
  decide +kernel

theorem wrong_growing_floor_breaks_never_grow :
    ¬ StylesNeverGrow { floorHolds := false } := by
  intro h
  have := h [.sup] SS
  revert this
  decide +kernel

theorem wrong_growing_floor_breaks_settling :
    ¬ StylesSettle { floorHolds := false } := by
  intro h
  have := h [.sup, .sup, .sup] T (Or.inl (by decide))
  revert this
  decide +kernel

theorem wrong_radical_resets_size_breaks_never_grow :
    ¬ StylesNeverGrow { radicalKeepsSize := false } := by
  intro h
  have := h [.radical] S
  revert this
  decide +kernel

theorem wrong_superscript_uncramps_breaks_cramped_stays :
    ¬ CrampedStays { supKeepsCramped := false } := by
  intro h
  have := h [.sup] T' (by decide)
  revert this
  decide +kernel

theorem wrong_uncramped_part_breaks_cramped_stays :
    ∀ part ∈ Policy.correct.cramping,
      ¬ CrampedStays { cramping := Policy.correct.cramping.erase part } := by
  intro part hp h
  have := h [part] T (by clear h; revert part; decide)
  clear h
  revert this
  revert part
  decide +kernel

theorem wrong_uncramped_part_breaks_styles :
    ∀ part ∈ Policy.correct.cramping,
      ¬ StylesMatchBook { cramping := Policy.correct.cramping.erase part } := by
  intro part hp h
  have := h part
  clear h
  revert this
  revert part
  decide +kernel

theorem wrong_superscript_cramps_breaks_cramped_stays :
    ¬ CrampedStays { cramping := .sup :: Policy.correct.cramping } := by
  intro h
  have := h [.sup] T (by decide)
  revert this
  decide +kernel

theorem wrong_undemoted_row_breaks_classes :
    ¬ RowClassesResolved { demotesRow := false } := by
  intro h
  have := h sample T [unit .bin, unit .ord]
  revert this
  decide +kernel

theorem wrong_space_restarts_demotion_breaks_classes :
    ¬ RowClassesResolved { demotesAcrossSpace := false } := by
  intro h
  have := h sample T [unit .ord, .mu 3, unit .bin, unit .ord]
  revert this
  decide +kernel

theorem wrong_space_restarts_demotion_breaks_transparency :
    ¬ ExplicitSpaceIsTransparent { demotesAcrossSpace := false } := by
  intro h
  have := h sample T [unit .ord, .kern 3, unit .bin, unit .ord]
  revert this
  decide +kernel

theorem wrong_space_replaces_gap_breaks_transparency :
    ¬ ExplicitSpaceIsTransparent { gapAcrossSpace := false } := by
  intro h
  have := h sample T [unit .ord, .mu 3, unit .rel, unit .ord]
  revert this
  decide +kernel

theorem wrong_space_replaces_gap_breaks_gaps :
    ¬ GapsFollowBook { gapAcrossSpace := false } := by
  intro h
  have := h sample T [unit .ord, .mu 3, unit .rel, unit .ord] 0
    ⟨.ord, T, 0, 0, 100⟩ ⟨.rel, T, 0, 130, 100⟩ (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_gap_in_left_style_breaks_gaps :
    ¬ GapsFollowBook { gapUsesRightStyle := false } := by
  intro h
  have := h sample T [unit .ord, .style .script, unit .rel, unit .ord] 0
    ⟨.ord, T, 0, 0, 100⟩ ⟨.rel, S, 5, 135, 100⟩ (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_gap_in_row_size_breaks_width :
    ¬ WidthIsSum { gapMuFollowsStyle := false } := by
  intro h
  have := h sample T [.style .script, unit .op, unit .ord]
  revert this
  decide +kernel

theorem wrong_space_in_row_size_breaks_width :
    ¬ WidthIsSum { spaceMuFollowsStyle := false } := by
  intro h
  have := h sample T [.style .script, .mu 3]
  revert this
  decide +kernel

theorem wrong_trailing_space_breaks_width :
    ¬ WidthIsSum { trailing := 3 } := by
  intro h
  have := h sample T [unit .ord]
  revert this
  decide +kernel

theorem wrong_gap_in_row_size_breaks_positions :
    ¬ AtomsPlaced { gapMuFollowsStyle := false } := by
  intro h
  obtain ⟨a, ha, hs, _, hx⟩ := h sample T [.style .script, unit .op] .ord 100 []
  have e := congrArg (Option.map Placed.x) ha
  have w := e.trans (congrArg some hx)
  revert w
  decide +kernel

theorem wrong_space_in_row_size_breaks_positions :
    ¬ AtomsPlaced { spaceMuFollowsStyle := false } := by
  intro h
  obtain ⟨a, ha, hs, _, hx⟩ := h sample T [.style .script, .mu 3] .ord 100 []
  have e := congrArg (Option.map Placed.x) ha
  have w := e.trans (congrArg some hx)
  revert w
  decide +kernel

theorem wrong_style_change_keeps_cramped_breaks_positions :
    ¬ AtomsPlaced { switchUncramps := false } := by
  intro h
  obtain ⟨a, ha, hs, _, hx⟩ := h sample T' [.style .script] .ord 100 []
  have e := congrArg (Option.map Placed.style) ha
  have w := e.trans (congrArg some hs)
  revert w
  decide +kernel

theorem wrong_leading_space_breaks_outer_space :
    ¬ NoOuterSpace { leading := 3 } := by
  intro h
  have := h.1 sample T [unit .op] ⟨.op, T, 3, 30, 100⟩ (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_style_switch_as_atom_breaks_outer_space :
    ¬ NoOuterSpace { styleFillsStart := true } := by
  intro h
  have := h.1 sample T [.style .display, .atom .op 5] ⟨.op, D, 3, 30, 5⟩ (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_trailing_space_breaks_outer_space :
    ¬ NoOuterSpace { trailing := 3 } := by
  intro h
  obtain ⟨a, ha, hw⟩ := h.2.2 sample T [] .op 100
  have w := (congrArg (Option.map fun b => b.x + 100) ha).trans (congrArg some hw.symm)
  revert w
  decide +kernel

theorem wrong_start_kept_breaks_examples :
    ¬ DocumentedExamples { atStart := false } := by
  unfold DocumentedExamples
  decide +kernel

theorem wrong_raw_previous_breaks_examples :
    ¬ DocumentedExamples { resolvedPrevious := false } := by
  unfold DocumentedExamples
  decide +kernel

theorem wrong_script_keeps_all_breaks_examples :
    ¬ DocumentedExamples { scriptDrops := false } := by
  unfold DocumentedExamples
  decide +kernel

theorem wrong_display_numerator_in_script_breaks_examples :
    ¬ DocumentedExamples { displayNumIsText := false } := by
  unfold DocumentedExamples
  decide +kernel

theorem wrong_space_replaces_gap_breaks_examples :
    ¬ DocumentedExamples { gapAcrossSpace := false } := by
  unfold DocumentedExamples
  decide +kernel

theorem wrong_gap_in_left_style_breaks_examples :
    ¬ DocumentedExamples { gapUsesRightStyle := false } := by
  unfold DocumentedExamples
  decide +kernel

theorem wrong_space_in_row_size_breaks_examples :
    ¬ DocumentedExamples { spaceMuFollowsStyle := false } := by
  unfold DocumentedExamples
  decide +kernel

theorem wrong_trailing_space_breaks_examples :
    ¬ DocumentedExamples { trailing := 3 } := by
  unfold DocumentedExamples
  decide +kernel

theorem wrong_numerator_cramps_breaks_styles :
    ¬ StylesMatchBook { cramping := .num :: Policy.correct.cramping } := by
  intro h
  have := h .num
  revert this
  decide +kernel

theorem wrong_numerator_cramps_breaks_cramped_stays :
    ¬ CrampedStays { cramping := .num :: Policy.correct.cramping } := by
  intro h
  have := h [.num] T (by decide)
  revert this
  decide +kernel

theorem wrong_underline_cramps_breaks_styles :
    ¬ StylesMatchBook { cramping := .underline :: Policy.correct.cramping } := by
  intro h
  have := h .underline
  revert this
  decide +kernel

theorem wrong_underline_cramps_breaks_cramped_stays :
    ¬ CrampedStays { cramping := .underline :: Policy.correct.cramping } := by
  intro h
  have := h [.underline] T (by decide)
  revert this
  decide +kernel

theorem wrong_root_index_keeps_cramped_breaks_styles :
    ¬ StylesMatchBook { rootIndexUncramps := false } := by
  intro h
  have := h .rootIndex
  revert this
  decide +kernel

theorem wrong_root_index_keeps_cramped_breaks_root_index :
    ¬ RootIndexStartsAfresh { rootIndexUncramps := false } := by
  intro h
  have := h [] [] T'
  revert this
  decide +kernel

theorem wrong_root_index_cramps_breaks_styles :
    ¬ StylesMatchBook { cramping := .rootIndex :: Policy.correct.cramping } := by
  intro h
  have := h .rootIndex
  revert this
  decide +kernel

theorem wrong_root_index_cramps_breaks_root_index :
    ¬ RootIndexStartsAfresh { cramping := .rootIndex :: Policy.correct.cramping } := by
  intro h
  have := h [] [] T
  revert this
  decide +kernel

theorem wrong_root_index_one_size_down_breaks_styles :
    ¬ StylesMatchBook { rootIndexSmallest := false } := by
  intro h
  have := h .rootIndex
  revert this
  decide +kernel

theorem wrong_root_index_one_size_down_breaks_root_index :
    ¬ RootIndexStartsAfresh { rootIndexSmallest := false } := by
  intro h
  have := h [] [] T
  revert this
  decide +kernel

theorem wrong_root_index_one_size_down_breaks_settling :
    ¬ StylesSettle { rootIndexSmallest := false } := by
  intro h
  have := h [.rootIndex] T (Or.inr (by decide))
  revert this
  decide +kernel

theorem wrong_style_switch_as_atom_breaks_examples :
    ¬ DocumentedExamples { styleFillsStart := true } := by
  unfold DocumentedExamples
  decide +kernel

theorem wrong_style_switch_as_atom_does_not_determine_row :
    ¬ DeterminesRow (row { styleFillsStart := true }) := by
  intro h
  have := h.first sample T [.style .display, .atom .op 5] ⟨.op, D, 3, 30, 5⟩ (by decide +kernel)
  revert this
  decide +kernel

end AnthologyMathSpacing.Wrong
