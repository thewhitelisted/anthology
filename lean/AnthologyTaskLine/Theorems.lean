import AnthologyTaskLine.Spec

namespace AnthologyTaskLine

theorem documented_examples : DocumentedExamples .correct := by
  unfold DocumentedExamples
  decide +kernel

theorem continue_examples : ContinueExamples .correct := by
  unfold ContinueExamples
  decide +kernel

theorem toggle_caret_examples : ToggleCaretExamples .correct := by
  unfold ToggleCaretExamples
  decide +kernel

theorem undo_steps : UndoSteps .correct := by
  intro k lines lo hi
  simp only [toggleWith, Policy.correct, Bool.true_and]
  split <;> simp_all

theorem only_spanned_change : OnlySpannedChange .correct := by
  intro k lines lo hi
  refine ⟨by simp [toggleWith], fun i h hout => ?_⟩
  have hspan : inSpan .correct lo hi i = false := by
    have hz : Policy.correct.extraLines = 0 := rfl
    simp only [inSpan, hz, Nat.add_zero, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  simp [toggleWith, List.getElem?_mapIdx, List.getElem?_eq_getElem h, hspan]

theorem effectiveShape_of_ineligible {l : Line} (h : eligible l = false) :
    effectiveShape .correct l = none := by
  unfold eligible at h
  unfold effectiveShape
  have hc : contentWith .correct l = l.content := rfl
  rw [hc]
  cases hb : l.block <;> simp [hb, Policy.correct] at h ⊢
  cases hs : classify l.content <;> simp_all [Shape.isEligible]

theorem ineligible_untouched : IneligibleUntouched .correct := by
  intro k lines lo hi i h he
  simp [toggleWith, List.getElem?_mapIdx, List.getElem?_eq_getElem h, rewriteLine,
    effectiveShape_of_ineligible he]

theorem strip_exact : StripExact .correct := by
  intro k t hk
  simp only [pressOnceWith, pressLineWith, toggleWith, spannedLacking, prose, List.mapIdx_cons,
    List.mapIdx_nil, inSpan, rewriteLine, effectiveShape, contentWith, quoteWith, Line.quote,
    Line.content, Policy.correct]
  cases hc : classify t <;> cases k <;> simp_all [Shape.kind?, lacks, stripWith, keptIndent, stripped,
    Shape.indent, Shape.body]

theorem continue_split : ContinueSplit .correct := by
  intro l c hb hq _
  refine ⟨fun i m sep box gap body hc hne hc' => ?_, fun i m sep body hc hne hc' => ?_⟩ <;>
    simp [continueWith, Policy.correct, hb, hc, hne, bodyStart, Shape.body, taskPrefix,
      bulletPrefix, Nat.not_lt.2 hc', Nat.not_lt.2 hq, Shape.isBlank]

theorem quoteLen_lt_of_kind {l : Line} (hk : (classify l.content).kind?.isSome = true) :
    l.quoteLen < l.text.length := by
  apply Nat.lt_of_not_le
  intro h
  have : l.content = [] := List.drop_eq_nil_of_le h
  rw [this] at hk
  exact absurd hk (by decide)

theorem continue_before_text : ContinueBeforeText .correct := by
  intro l c hb hq hk hc
  simp only [continueWith, Policy.correct, hb, Nat.not_lt.2 hq]
  cases hs : classify l.content <;> simp_all [Shape.kind?, Shape.body, bodyStart, Shape.isBlank]

theorem continue_outdent : ContinueOutdent .correct := by
  intro l c parent hb hk he hc hp
  have hq := Nat.not_lt.2 (Nat.le_trans (Nat.le_of_lt (quoteLen_lt_of_kind hk)) hc)
  simp only [continueWith, Policy.correct, hb, hq]
  cases hs : classify l.content <;>
    simp_all [Shape.kind?, Shape.body, Shape.indent, bodyStart, endMarkerOnly, Shape.isBlank]

theorem continue_exit : ContinueExit .correct := by
  intro l c hb hk he hc hp
  have hq := Nat.not_lt.2 (Nat.le_trans (Nat.le_of_lt (quoteLen_lt_of_kind hk)) hc)
  simp only [continueWith, Policy.correct, hb, hq]
  cases hs : classify l.content <;>
    simp_all [Shape.kind?, Shape.body, bodyStart, endMarkerOnly, Shape.isBlank]

theorem continue_quote_exit : ContinueQuoteExit .correct := by
  intro l c hw hb hq hs hc
  refine ⟨?_, by simp [continueWith, Policy.correct, hb, hq, hs, Nat.not_lt.2 hc]⟩
  simp [wellFormed, Nat.ne_of_gt hq] at hw
  simp only [Line.quote, List.length_take]
  omega

theorem continue_quoted_block : ContinueQuotedBlock .correct := by
  intro l c hb hq hc
  have hne : (l.block != Block.prose) = true := by simpa using hb
  simp [continueWith, Policy.correct, hne, hq, Nat.not_lt.2 hc]

theorem continue_quote_text : ContinueQuoteText .correct := by
  intro l c hb hq hk hs hc
  simp only [continueWith, Policy.correct, hb]
  cases h : classify l.content <;> simp_all [Shape.kind?, Shape.isBlank, Nat.not_lt.2 hc]

theorem continue_quote_before_text : ContinueQuoteBeforeText .correct := by
  intro l c hc
  refine ⟨fun h => ?_, fun hp hb => by simp [continueWith, Policy.correct, hc, hp, hb]⟩
  rcases h with hp | hb
  · simp [continueWith, Policy.correct, hc, hp]
  · simp [continueWith, Policy.correct, hc, hb]

theorem continue_plain_elsewhere : ContinuePlainElsewhere .correct := by
  intro l c hq h
  simp only [continueWith, Policy.correct]
  rcases h with hb | hk
  · simp [hb, hq]
  · cases hs : classify l.content <;> simp_all [Shape.kind?, Shape.isBlank]

theorem quote_prefix_kept : QuotePrefixKept .correct := by
  intro k l he
  unfold eligible at he
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨hb, hs⟩ := he
  simp only [pressOnceWith, pressLineWith, toggleWith, spannedLacking, prose, List.mapIdx_cons,
    List.mapIdx_nil, inSpan, rewriteLine, effectiveShape, contentWith, quoteWith, Line.quote,
    Line.content, Policy.correct, hb]
  cases h : classify (List.drop l.quoteLen l.text) <;> simp_all [Shape.isEligible, Line.content]

end AnthologyTaskLine
