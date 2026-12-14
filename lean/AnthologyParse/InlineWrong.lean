import AnthologyParse.InlineWitnesses

namespace AnthologyParse.Inline.Examples

theorem wrong_off_by_one_stop_breaks_in_bounds :
    ¬ InlineSpansInBounds { exactCloseStop := false } := by
  intro h
  have hmem :
      { kind := .emphasis, span := ⟨0, 4⟩, content := ⟨1, 2⟩, marker := some .star } ∈
        scanInlinesWith { exactCloseStop := false } true exStarEmph := by
    decide
  have hres := h true exStarEmph _ hmem
  have hle : 4 ≤ exStarEmph.length := hres.2.1
  revert hle
  decide

theorem wrong_off_by_one_stop_breaks_delimiter_fidelity :
    ¬ DelimiterFidelity { exactCloseStop := false } := by
  intro h
  have hmem :
      { kind := .emphasis, span := ⟨0, 4⟩, content := ⟨1, 2⟩, marker := some .star } ∈
        scanInlinesWith { exactCloseStop := false } true exStarEmph := by
    decide
  obtain ⟨m, hm, hk⟩ := h true exStarEmph _ hmem rfl
  have h3 := hk 3 (Or.inr ⟨by decide, by decide⟩)
  have hnone : exStarEmph[3]? = none := rfl
  rw [hnone] at h3
  cases h3

theorem wrong_empty_run_breaks_non_empty :
    ¬ EmphasisNonEmptyAndDelimiterWidth { nonEmptyOnly := false } := by
  intro h
  have hmem :
      { kind := .emphasis, span := ⟨0, 2⟩, content := ⟨1, 1⟩, marker := some .star } ∈
        scanInlinesWith { nonEmptyOnly := false } true exEmptyRun := by
    decide
  have hres := (h true exEmptyRun _ hmem).1 rfl
  have hlt : 1 < 1 := hres.2.1
  omega

theorem wrong_keep_inner_delims_breaks_well_nested :
    ¬ InlineSpansWellNested { dropInnerDelims := false } := by
  intro h
  have hx :
      { kind := .emphasis, span := ⟨0, 6⟩, content := ⟨1, 5⟩, marker := some .star } ∈
        scanInlinesWith { dropInnerDelims := false } true exNestedCross := by
    decide
  have hy :
      { kind := .emphasis, span := ⟨3, 9⟩, content := ⟨4, 8⟩, marker := some .underscore } ∈
        scanInlinesWith { dropInnerDelims := false } true exNestedCross := by
    decide
  have hres := (h true exNestedCross _ _ hx hy).1
  revert hres
  decide

theorem wrong_unsorted_output_breaks_sorted :
    ¬ InlineSpansSorted { sortOutput := false } := by
  intro h
  have hres := h true exEmphWrappingCode
  revert hres
  decide

theorem wrong_no_flanking_breaks_star_flanking :
    ¬ StarFlankingRule { checkFlanking := false } := by
  intro h
  have hres := (h none (some ' ')).1
  revert hres
  decide

theorem wrong_no_intraword_underscore_breaks_underscore_rule :
    ¬ UnderscoreIntrawordRule { enforceIntrawordUnderscore := false } := by
  intro h
  have hres := (h (some 'o') (some 'b')).1
  revert hres
  decide

theorem wrong_no_rule_of_three_breaks_rule_of_three :
    ¬ RuleOfThree { enforceRuleOfThree := false } := by
  intro h
  have hres := (h sampleRuleOfThreeOpener sampleCloser2).mp rfl
  exact hres ⟨Or.inl rfl, by decide, Or.inl (by decide)⟩

theorem wrong_no_prefer_strong_breaks_strong_before_emphasis :
    ¬ StrongBeforeEmphasis { preferStrong := false } := by
  intro h
  rcases h .star sampleStrongOpener sampleStrongCloser
    (Or.inl rfl) rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) with ⟨rest, hEq⟩
  have hEval : (processEmphasisWith { preferStrong := false } [sampleStrongOpener, sampleStrongCloser]).2 =
      [{ kind := .emphasis, span := ⟨1, 4⟩, content := ⟨2, 3⟩, marker := some .star },
       { kind := .emphasis, span := ⟨0, 5⟩, content := ⟨1, 4⟩, marker := some .star }] := by
    decide
  rw [hEval] at hEq
  cases hEq

theorem wrong_no_atomic_precedence_breaks_atomic_precedence :
    ¬ AtomicPrecedence { respectAtomicPrecedence := false } := by
  intro h
  have ha :
      { kind := .code, span := ⟨0, 5⟩, content := ⟨1, 4⟩, marker := none } ∈
        scanInlinesWith { respectAtomicPrecedence := false } true exCodeWithStar := by
    decide
  have he :
      { kind := .emphasis, span := ⟨1, 4⟩, content := ⟨2, 3⟩, marker := some .star } ∈
        scanInlinesWith { respectAtomicPrecedence := false } true exCodeWithStar := by
    decide
  have hres := (h true exCodeWithStar _ _ ha he rfl rfl).2.2
  exact hres ⟨by decide, by decide⟩

theorem wrong_no_escapes_breaks_escape_precedence :
    ¬ EscapePrecedence { respectEscapes := false } := by
  intro h
  have hmem :
      { kind := .emphasis, span := ⟨1, 4⟩, content := ⟨2, 3⟩, marker := some .star } ∈
        scanInlinesWith { respectEscapes := false } true (['\\', '*'] ++ ['a'] ++ ['*']) := by
    decide
  have hres := h true .star ['a'] (Or.inl rfl) (by decide)
    (fun c hc => by simp at hc; subst hc; decide) _ hmem
  revert hres
  decide

theorem wrong_no_link_scoping_breaks_link_label_scoping :
    ¬ LinkLabelScoping { scopeLinkLabels := false } := by
  intro h
  have hl :
      { kind := .link, span := ⟨0, 7⟩, content := ⟨1, 3⟩, marker := none } ∈
        scanInlinesWith { scopeLinkLabels := false } true exLinkStraddleAttempt := by
    decide
  have he :
      { kind := .emphasis, span := ⟨1, 10⟩, content := ⟨2, 9⟩, marker := some .star } ∈
        scanInlinesWith { scopeLinkLabels := false } true exLinkStraddleAttempt := by
    decide
  have hres := h true exLinkStraddleAttempt _ _ hl he rfl rfl (by decide) (by decide)
  revert hres
  decide

theorem wrong_allow_strikethrough_breaks_no_strikethrough :
    ¬ NoStrikethrough { allowStrikethrough := true } := by
  intro h
  have hmem :
      { kind := .strong, span := ⟨0, 5⟩, content := ⟨2, 3⟩, marker := some .tilde } ∈
        scanInlinesWith { allowStrikethrough := true } true exStrikethrough := by
    decide
  exact h true exStrikethrough _ hmem rfl

theorem wrong_over_blocking_breaks_rule_of_three :
    ¬ RuleOfThree { ruleOfThreeOverBlocks := true } := by
  intro h
  have hres := (h sampleRuleOfThreeOpener sampleRuleOfThreeOpener).mpr (by decide)
  revert hres
  decide

theorem wrong_drop_emphasis_breaks_parametric_completeness :
    ¬ ParametricCompleteness { keepEmphasis := false } := by
  intro h
  have hres := (h true .star ['a'] ['a'] ['a'] (Or.inl rfl) plainWord_a plainWord_a plainWord_a).1
  revert hres
  decide

theorem wrong_after_neighbour_breaks_flanking_soundness :
    ¬ FlankingSoundness { afterAtRunEnd := false } := by
  intro h
  have hmem : emSpan .strong .star 2 8 2 ∈
      scanInlinesWith { afterAtRunEnd := false } true exWrongAfter := by
    decide
  have hres := (h true exWrongAfter _ .star hmem rfl rfl).1
  revert hres
  decide

theorem wrong_star_flanking_for_underscore_breaks_parametric_completeness :
    ¬ ParametricCompleteness { enforceIntrawordUnderscore := false } := by
  intro h
  have hres := (h true .star ['a'] ['a'] ['a'] (Or.inl rfl) plainWord_a plainWord_a plainWord_a).2.2.2.2.1
  revert hres
  decide

theorem wrong_star_flanking_for_underscore_breaks_flanking_soundness :
    ¬ FlankingSoundness { enforceIntrawordUnderscore := false } := by
  intro h
  have hmem : emSpan .emphasis .underscore 1 4 1 ∈
      scanInlinesWith { enforceIntrawordUnderscore := false } true ['a', '_', 'a', '_', 'a'] := by
    decide
  have hres := (h true ['a', '_', 'a', '_', 'a'] _ .underscore hmem rfl rfl).1
  revert hres
  decide

theorem wrong_find_skips_rule_of_three_breaks_rule_of_three_on_output :
    ¬ RuleOfThreeOnOutput { findChecksRuleOfThree := false } := by
  intro h
  have hmem : emSpan .emphasis .star 0 3 1 ∈
      scanInlinesWith { findChecksRuleOfThree := false } true exRuleOfThreeMid := by
    decide
  have hres := h true exRuleOfThreeMid _ .star hmem rfl rfl
  revert hres
  decide

theorem wrong_lowest_opener_breaks_parametric_completeness :
    ¬ ParametricCompleteness { nearestOpener := false } := by
  intro h
  have hres := (h true .star ['a'] ['a'] ['a'] (Or.inl rfl) plainWord_a plainWord_a plainWord_a).2.2.2.1
  revert hres
  decide

theorem wrong_over_blocking_breaks_parametric_completeness :
    ¬ ParametricCompleteness { ruleOfThreeOverBlocks := true } := by
  intro h
  have hres := (h true .star ['a'] ['a'] ['a'] (Or.inl rfl) plainWord_a plainWord_a plainWord_a).2.2.2.2.2
  revert hres
  decide

theorem wrong_prev_char_escape_breaks_escapes_both_ways :
    ¬ EscapesBothWays { escapeByPrevChar := true } := by
  intro h
  have hres := (h true .star [] ['a'] (Or.inl rfl) plainText_nil plainWord_a).2
  revert hres
  decide

theorem wrong_resume_inside_destination_breaks_link_destination_opaque :
    ¬ LinkDestinationOpaque { resumeAtDestEnd := false } := by
  intro h
  have hl : { kind := .link, span := ⟨0, 8⟩, content := ⟨1, 2⟩, marker := none } ∈
      scanInlinesWith { resumeAtDestEnd := false } true exLinkDestEmph := by
    decide
  have he : emSpan .emphasis .star 4 7 1 ∈
      scanInlinesWith { resumeAtDestEnd := false } true exLinkDestEmph := by
    decide
  exact h true exLinkDestEmph _ _ hl he rfl rfl 4 (Or.inl ⟨by decide, by decide⟩)
    ⟨by decide, by decide⟩

theorem wrong_keep_trailing_underscore_breaks_tag_trailing :
    ¬ TagTrailingUnderscore { tagTrailing := .keep } := by
  intro h
  have hres := h.1
  revert hres
  decide

theorem wrong_drop_trailing_underscore_breaks_tag_trailing :
    ¬ TagTrailingUnderscore { tagTrailing := .drop } := by
  intro h
  have hres := h.2.1
  revert hres
  decide

theorem wrong_any_opener_breaks_tag_trailing :
    ¬ TagTrailingUnderscore { tagTrailing := .anyOpener } := by
  intro h
  have hres := h.2.2.2.1
  revert hres
  decide

theorem wrong_no_boundary_skip_breaks_tokens_inside_emphasis :
    ¬ TokensInsideEmphasis { boundarySkipsDelims := false } := by
  intro h
  have hres := h.1
  revert hres
  decide

theorem wrong_counting_breaks_tag_trailing :
    ¬ TagTrailingUnderscore { tagTrailing := .counting } := by
  intro h
  have hres := h.2.2.2.2.2.2
  revert hres
  decide

theorem wrong_counting_keeps_owner_examples :
    let p : EmphasisPolicy := { tagTrailing := .counting }
    scanInlinesWith p true ['_', 's', 'e', 'e', ' ', '#', 'f', 'o', 'o', '_'] =
      [emSpan .emphasis .underscore 0 10 1, tagSpan 5 9] ∧
    scanInlinesWith p true ['#', '_', '_', 'i', 'n', 'i', 't', '_', '_'] =
      [tagSpan 0 9] ∧
    scanInlinesWith p true ['_', 'a', '_', ' ', '#', '_', '_', 'i', 'n', 'i', 't', '_', '_'] =
      [emSpan .emphasis .underscore 0 3 1, tagSpan 4 13] ∧
    scanInlinesWith p true ['_', 'a', '_', ' ', '#', 'f', 'o', 'o', '_'] =
      [emSpan .emphasis .underscore 0 3 1, tagSpan 4 9] ∧
    scanInlinesWith p true ['_', '_', 's', 'e', 'e', ' ', '#', 'f', 'o', 'o', '_', '_'] =
      [emSpan .strong .underscore 0 12 2, tagSpan 6 10] ∧
    scanInlinesWith p true ['*', 's', 'e', 'e', ' ', '#', 'f', 'o', 'o', '_', '*'] =
      [emSpan .emphasis .star 0 11 1, tagSpan 5 10] := by
  decide

theorem wrong_counting_breaks_tag_trailing_sound :
    ¬ TagTrailingSound { tagTrailing := .counting } := by
  intro h
  have hmem : tagSpan 5 9 ∈ scanInlinesWith { tagTrailing := .counting } true exStarUnderFoo := by
    decide
  have hres := h true exStarUnderFoo _ hmem (Or.inl rfl) (by decide)
  revert hres
  decide

theorem wrong_drop_breaks_tag_trailing_sound :
    ¬ TagTrailingSound { tagTrailing := .drop } := by
  intro h
  have hmem : tagSpan 0 7 ∈ scanInlinesWith { tagTrailing := .drop } true exInit := by
    decide
  have hres := h true exInit _ hmem (Or.inl rfl) (by decide)
  revert hres
  decide

theorem wrong_any_opener_breaks_tag_trailing_sound :
    ¬ TagTrailingSound { tagTrailing := .anyOpener } := by
  intro h
  have hmem : tagSpan 4 8 ∈ scanInlinesWith { tagTrailing := .anyOpener } true exAFoo := by
    decide
  have hres := h true exAFoo _ hmem (Or.inl rfl) (by decide)
  revert hres
  decide

theorem wrong_plain_email_breaks_email_autolink_examples :
    ¬ EmailAutolinkExamples { emailAutolinks := false } := by
  intro h
  have hres := h.1
  revert hres
  decide

theorem wrong_plain_email_breaks_email_autolink_recognised :
    ¬ EmailAutolinkRecognised { emailAutolinks := false } := by
  intro h
  have hres := h true ['a'] plainWord_a
  revert hres
  decide

theorem wrong_no_atomic_precedence_breaks_atomic_precedence_on_email :
    ¬ AtomicPrecedence { respectAtomicPrecedence := false } := by
  intro h
  have ha : emailSpan 0 9 ∈
      scanInlinesWith { respectAtomicPrecedence := false } true exStarsInEmail := by
    decide
  have he : emSpan .emphasis .star 1 4 1 ∈
      scanInlinesWith { respectAtomicPrecedence := false } true exStarsInEmail := by
    decide
  have hres := (h true exStarsInEmail _ _ ha he rfl rfl).2.2
  exact hres ⟨by decide, by decide⟩

theorem wrong_unicode_dest_space_breaks_bare_destination :
    ¬ BareDestinationAsciiSpace { unicodeDestSpace := true } := by
  intro h
  have hres := (h true ['a'] ['a'] plainWord_a plainWord_a).1
  revert hres
  decide

theorem wrong_unicode_dest_space_breaks_link_destination_examples :
    ¬ LinkDestinationExamples { unicodeDestSpace := true } := by
  intro h
  have hres := h.1
  revert hres
  decide

end AnthologyParse.Inline.Examples
