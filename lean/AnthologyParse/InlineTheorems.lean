import AnthologyParse.InlineSpec
import AnthologyParse.InlineProof
import AnthologyParse.InlineTail

namespace AnthologyParse.Inline

theorem star_flanking_rule : StarFlankingRule .correct := by
  intro before after
  simp [canOpenWith, canCloseWith, EmphasisPolicy.correct]

theorem underscore_intraword_rule : UnderscoreIntrawordRule .correct := by
  intro before after
  simp [canOpenWith, canCloseWith, EmphasisPolicy.correct]

theorem rule_of_three : RuleOfThree .correct := by
  intro opener closer
  unfold ruleOfThreeAllowsWith
  simp only [EmphasisPolicy.correct, Bool.not_true, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
  cases hc : opener.canClose <;> cases ho : closer.canOpen <;>
    by_cases h1 : opener.origLen % 3 = 0 <;> by_cases h2 : closer.origLen % 3 = 0 <;>
    by_cases h3 : (opener.origLen + closer.origLen) % 3 = 0 <;>
    simp [h1, h2, h3]

theorem strong_before_emphasis : StrongBeforeEmphasis .correct := by
  intro dch opener closer _ hopCh hclCh hopOpen hopTail hclClose hopLen hclLen _ hro3
  unfold processEmphasisWith
  have hfuel : ∃ k, (totalDelimChars [opener, closer] + 1) * ([opener, closer].length + 1) = k + 2 := by
    simp only [totalDelimChars, List.length_cons, List.length_nil]
    refine ⟨(opener.len + closer.len + 1) * 3 - 2, ?_⟩
    omega
  rcases hfuel with ⟨k, hfuel⟩
  rw [hfuel]
  have hstep0 :
      processEmphasisFuel .correct (k + 2) [opener, closer] 0 [] =
      processEmphasisFuel .correct (k + 1) [opener, closer] 1 [] := by
    conv => lhs; unfold processEmphasisFuel
    simp only [List.getElem?_cons_zero]
    split <;> simp [findOpenerIdx, findNearestOpenerIdx, EmphasisPolicy.correct]
  rw [hstep0]
  have hstep1 :
      processEmphasisFuel .correct (k + 1) [opener, closer] 1 [] =
      processEmphasisFuel .correct k
        ([] ++ (if opener.len > 2 then [{ opener with len := opener.len - 2 }] else []) ++ [] ++
          (if closer.len > 2 then [{ closer with start := closer.start + 2, len := closer.len - 2, tail := false }] else []) ++ [])
        (0 + (if opener.len > 2 then [{ opener with len := opener.len - 2 }] else []).length + 0)
        [{ kind := .strong
           span := ⟨opener.start + opener.len - 2, closer.start + 2⟩
           content := ⟨opener.start + opener.len, closer.start⟩
           marker := some dch }] := by
    conv => lhs; unfold processEmphasisFuel
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hclCond : (closer.canClose && decide (closer.len > 0)) = true := by
      simp [hclClose]
      omega
    simp only [hclCond, ↓reduceIte]
    have hfind : findOpenerIdx .correct [opener, closer] closer 1 = some 0 := by
      have hcond : openerMatches .correct opener closer = true := by
        simp [openerMatches, hopOpen, hopTail, hopCh, hclCh, hro3] <;> omega
      have hunf : findOpenerIdx .correct [opener, closer] closer 1 =
          if openerMatches .correct opener closer = true then some 0 else none := rfl
      rw [hunf]; simp [hcond]
    rw [hfind]
    simp only [List.getElem?_cons_zero, EmphasisPolicy.correct]
    have huse : (true && decide (opener.len ≥ 2) && decide (closer.len ≥ 2)) = true := by
      simp [hopLen, hclLen]
    simp only [huse, ↓reduceIte, beq_self_eq_true, hopCh, List.take_zero, List.drop_succ_cons,
      List.drop_zero, List.length_nil]
  rw [hstep1]
  suffices ∀ fuel stack idx acc,
      ∃ rest, (processEmphasisFuel .correct fuel stack idx (acc ++ [{ kind := .strong, span := ⟨opener.start + opener.len - 2, closer.start + 2⟩, content := ⟨opener.start + opener.len, closer.start⟩, marker := some dch }])).2 =
        { kind := .strong, span := ⟨opener.start + opener.len - 2, closer.start + 2⟩, content := ⟨opener.start + opener.len, closer.start⟩, marker := some dch } :: rest by
    exact this k _ _ []
  intro fuel
  induction fuel with
  | zero =>
    intro stack idx acc
    refine ⟨acc.reverse, ?_⟩
    simp [processEmphasisFuel]
  | succ f ih =>
    intro stack idx acc
    unfold processEmphasisFuel
    cases stack[idx]? with
    | none =>
      refine ⟨acc.reverse, ?_⟩
      simp
    | some c =>
      dsimp only
      split
      · cases findOpenerIdx .correct stack c idx with
        | none => exact ih stack (idx + 1) acc
        | some oi =>
          dsimp only
          cases stack[oi]? with
          | none => exact ih stack (idx + 1) acc
          | some op =>
            dsimp only
            exact ih _ _ ( _ :: acc)
      · exact ih stack (idx + 1) acc

private theorem inlineLt_imp_le {a b : InlineSpan} (h : inlineLt a b = true) :
    inlineLe a b = true := by
  unfold inlineLt at h
  unfold inlineLe
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
  rcases h with hlt | ⟨heq, hstop⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, Nat.le_of_lt hstop⟩

private theorem inlineLt_false_imp_le {a b : InlineSpan} (h : inlineLt a b = false) :
    inlineLe b a = true := by
  unfold inlineLt at h
  unfold inlineLe
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rcases h with ⟨h1, h2⟩
  by_cases heq : b.span.start = a.span.start
  · rcases h2 with hne | hns
    · exact absurd heq.symm hne
    · exact Or.inr ⟨heq, by omega⟩
  · exact Or.inl (by omega)

private theorem insertInlineSorted_sorted (x : InlineSpan) (xs : List InlineSpan)
    (h : inlinesSorted xs = true) : inlinesSorted (insertInlineSorted x xs) = true := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold insertInlineSorted
    cases hlt : inlineLt x y with
    | true =>
      simp only [↓reduceIte, inlinesSorted, Bool.and_eq_true]
      exact ⟨inlineLt_imp_le hlt, h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases ys with
      | nil =>
        simp only [insertInlineSorted, inlinesSorted, Bool.and_true]
        exact inlineLt_false_imp_le hlt
      | cons z zs =>
        simp only [inlinesSorted, Bool.and_eq_true] at h
        have ih' := ih h.2
        unfold insertInlineSorted at ih' ⊢
        cases hxz : inlineLt x z with
        | true =>
          simp only [hxz, ↓reduceIte, inlinesSorted, Bool.and_eq_true] at ih' ⊢
          exact ⟨inlineLt_false_imp_le hlt, ih'⟩
        | false =>
          simp only [hxz, Bool.false_eq_true, ↓reduceIte, inlinesSorted, Bool.and_eq_true] at ih' ⊢
          exact ⟨h.1, ih'⟩

private theorem sortInlines_sorted (xs : List InlineSpan) :
    inlinesSorted (sortInlines xs) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact insertInlineSorted_sorted x (sortInlines xs) ih

private theorem scanLoopFuel_sorted (tokens : Bool) (chars : List Char)
    (fuel i : Nat) (brackets : List BracketOpener) (delims : List DelimRun)
    (out : List InlineSpan) :
    inlinesSorted (scanLoopFuel .correct tokens chars fuel i brackets delims out) = true := by
  fun_induction scanLoopFuel .correct tokens chars fuel i brackets delims out <;>
    first | assumption | simp [finishScan, EmphasisPolicy.correct, sortInlines_sorted]

theorem inline_spans_sorted : InlineSpansSorted .correct := by
  intro tokens chars
  exact scanLoopFuel_sorted tokens chars (chars.length + 1) 0 [] [] []

private theorem mem_insertInlineSorted {x y : InlineSpan} {xs : List InlineSpan} :
    x ∈ insertInlineSorted y xs ↔ x = y ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertInlineSorted]
  | cons z zs ih =>
    unfold insertInlineSorted
    split
    · simp
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

private theorem mem_sortInlines {x : InlineSpan} {xs : List InlineSpan} :
    x ∈ sortInlines xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sortInlines]
  | cons y ys ih =>
    simp only [sortInlines, mem_insertInlineSorted, List.mem_cons, ih]

private theorem mem_ite_singleton {α : Type} {P : Prop} [Decidable P] {x y : α}
    (h : x ∈ if P then [y] else []) : x = y := by
  by_cases hP : P
  · simp [hP] at h; exact h
  · simp [hP] at h

private theorem mem_ite_append_singleton {α : Type} {b : Bool} {xs : List α} {x y : α}
    (h : x ∈ if b then xs ++ [y] else xs) : x ∈ xs ∨ x = y := by
  cases b <;> simp at h
  · exact Or.inl h
  · exact h

private theorem mem_ite_false {α : Type} {b : Bool} {xs : List α} {x : α}
    (hb : b = false) (h : x ∈ if b = true then xs else []) : False := by
  simp [hb] at h

private theorem processEmphasisFuel_no_tilde :
    ∀ fuel stack idx acc,
      (∀ d ∈ stack, d.ch ≠ .tilde) →
      (∀ x ∈ acc, x.marker ≠ some .tilde) →
      ∀ x ∈ (processEmphasisFuel .correct fuel stack idx acc).2, x.marker ≠ some .tilde := by
  intro fuel
  induction fuel with
  | zero =>
    intro stack idx acc _ hacc x hx
    simp [processEmphasisFuel] at hx
    exact hacc x hx
  | succ f ih =>
    intro stack idx acc hstack hacc x hx
    unfold processEmphasisFuel at hx
    cases hc : stack[idx]? with
    | none =>
      simp [hc] at hx
      exact hacc x hx
    | some closer =>
      simp only [hc] at hx
      split at hx
      · cases hf : findOpenerIdx .correct stack closer idx with
        | none =>
          simp only [hf] at hx
          exact ih stack (idx + 1) acc hstack hacc x hx
        | some openIdx =>
          simp only [hf] at hx
          cases ho : stack[openIdx]? with
          | none =>
            simp only [ho] at hx
            exact ih stack (idx + 1) acc hstack hacc x hx
          | some opener =>
            simp only [ho] at hx
            have hopMem : opener ∈ stack := List.mem_of_getElem? ho
            have hclMem : closer ∈ stack := List.mem_of_getElem? hc
            apply ih _ _ _ _ _ x hx
            · intro d hd
              simp only [EmphasisPolicy.correct, ↓reduceIte, List.append_nil, List.mem_append] at hd
              rcases hd with ((h1 | h2) | h3) | h4
              · exact hstack d (List.mem_of_mem_take h1)
              · have heq := mem_ite_singleton h2
                subst heq
                exact hstack opener hopMem
              · have heq := mem_ite_singleton h3
                subst heq
                exact hstack closer hclMem
              · exact hstack d (List.mem_of_mem_drop h4)
            · intro y hy
              simp only [List.mem_cons] at hy
              rcases hy with rfl | hy
              · intro heq
                injection heq with heq
                exact hstack opener hopMem heq
              · exact hacc y hy
      · exact ih stack (idx + 1) acc hstack hacc x hx

private theorem scanLoopFuel_no_tilde (tokens : Bool) (chars : List Char)
    (fuel i : Nat) (brackets : List BracketOpener) (delims : List DelimRun)
    (out : List InlineSpan) :
    (∀ d ∈ delims, d.ch ≠ .tilde) →
    (∀ x ∈ out, x.marker ≠ some .tilde) →
    ∀ x ∈ scanLoopFuel .correct tokens chars fuel i brackets delims out, x.marker ≠ some .tilde := by
  fun_induction scanLoopFuel .correct tokens chars fuel i brackets delims out
  all_goals intro hdel hout
  · intro x hx
    simp only [finishScan, EmphasisPolicy.correct, ↓reduceIte, mem_sortInlines,
      List.mem_append, List.mem_reverse] at hx
    rcases hx with hx | hx
    · exact hout x hx
    · exact processEmphasisFuel_no_tilde _ _ 0 [] hdel (by simp) x hx
  · intro x hx
    simp only [finishScan, EmphasisPolicy.correct, ↓reduceIte, mem_sortInlines,
      List.mem_append, List.mem_reverse] at hx
    rcases hx with hx | hx
    · exact hout x hx
    · exact processEmphasisFuel_no_tilde _ _ 0 [] hdel (by simp) x hx
  all_goals
    first
    | exact ‹(∀ d : DelimRun, d ∈ _ → d.ch ≠ .tilde) → (∀ x : InlineSpan, x ∈ _ → x.marker ≠ some .tilde) → _› hdel hout
    | (apply ‹(∀ d : DelimRun, d ∈ _ → d.ch ≠ .tilde) → (∀ x : InlineSpan, x ∈ _ → x.marker ≠ some .tilde) → _› hdel
       intro y hy; simp only [List.mem_cons] at hy; rcases hy with rfl | hy
       · simp
       · exact hout y hy)
    | (apply ‹(∀ d : DelimRun, d ∈ _ → d.ch ≠ .tilde) → (∀ x : InlineSpan, x ∈ _ → x.marker ≠ some .tilde) → _›
       · intro d hd; exact hdel d (List.mem_of_mem_take hd)
       · intro y hy
         simp only [List.mem_append, List.mem_cons] at hy
         rcases hy with hy | rfl | hy
         · exact processEmphasisFuel_no_tilde _ _ 0 []
             (fun d hd => hdel d (List.mem_of_mem_drop hd)) (by simp) y hy
         · simp
         · exact hout y hy)
    | (apply ‹(∀ d : DelimRun, d ∈ _ → d.ch ≠ .tilde) → (∀ x : InlineSpan, x ∈ _ → x.marker ≠ some .tilde) → _›
       · intro d hd
         rcases mem_ite_append_singleton hd with hd | rfl
         · exact hdel d hd
         · simp only [EmphasisPolicy.correct, Bool.false_and, Bool.or_false,
             Bool.or_eq_true, beq_iff_eq] at *
           rcases ‹_ = '*' ∨ _ = '_'› with heq | heq <;> (subst heq; decide)
       · intro y hy
         simp only [List.mem_append] at hy
         rcases hy with hy | hy
         · exact False.elim (mem_ite_false (by simp [EmphasisPolicy.correct]) hy)
         · exact hout y hy)

theorem no_strikethrough : NoStrikethrough .correct := by
  intro tokens chars x hx
  exact scanLoopFuel_no_tilde tokens chars (chars.length + 1) 0 [] [] []
    (by simp) (by simp) x hx

theorem inline_spans_in_bounds : InlineSpansInBounds .correct :=
  inline_spans_in_bounds_proof

theorem emphasis_non_empty_and_delimiter_width : EmphasisNonEmptyAndDelimiterWidth .correct :=
  emphasis_non_empty_and_delimiter_width_proof

theorem inline_spans_well_nested : InlineSpansWellNested .correct :=
  inline_spans_well_nested_proof

theorem atomic_precedence : AtomicPrecedence .correct :=
  atomic_precedence_proof

theorem escape_precedence : EscapePrecedence .correct :=
  escape_precedence_proof

theorem link_label_scoping : LinkLabelScoping .correct :=
  link_label_scoping_proof

theorem tag_trailing_underscore : TagTrailingUnderscore .correct := by
  unfold TagTrailingUnderscore
  decide

theorem email_autolink_examples : EmailAutolinkExamples .correct := by
  unfold EmailAutolinkExamples
  decide

theorem link_destination_examples : LinkDestinationExamples .correct := by
  unfold LinkDestinationExamples
  decide

theorem tokens_inside_emphasis : TokensInsideEmphasis .correct := by
  unfold TokensInsideEmphasis
  decide

theorem delimiter_fidelity : DelimiterFidelity .correct :=
  delimiter_fidelity_proof

theorem flanking_soundness : FlankingSoundness .correct :=
  flanking_soundness_proof

theorem rule_of_three_on_output : RuleOfThreeOnOutput .correct :=
  rule_of_three_on_output_proof

theorem parametric_completeness : ParametricCompleteness .correct :=
  parametric_completeness_proof

theorem escapes_both_ways : EscapesBothWays .correct :=
  escapes_both_ways_proof

theorem link_destination_opaque : LinkDestinationOpaque .correct :=
  link_destination_opaque_proof

theorem tag_trailing_sound : TagTrailingSound .correct :=
  tag_trailing_sound_proof

theorem email_autolink_recognised : EmailAutolinkRecognised .correct :=
  email_autolink_recognised_proof

theorem bare_destination_ascii_space : BareDestinationAsciiSpace .correct :=
  bare_destination_ascii_space_proof

end AnthologyParse.Inline
