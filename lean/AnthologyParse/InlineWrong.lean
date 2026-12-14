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
  have hres := h sampleRuleOfThreeOpener sampleCloser2
    (Or.inl rfl) (by decide) (Or.inl (by decide))
  revert hres
  decide

theorem wrong_no_prefer_strong_breaks_strong_before_emphasis :
    ¬ StrongBeforeEmphasis { preferStrong := false } := by
  intro h
  rcases h .star sampleStrongOpener sampleStrongCloser
    (Or.inl rfl) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) with ⟨rest, hEq⟩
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

theorem wrong_no_shift_breaks_incremental_shift :
    ¬ IncrementalShiftAgreement { shiftUsesBase := false } := by
  intro h
  have hres := h true 10 exStarEmph
  revert hres
  decide

end AnthologyParse.Inline.Examples
