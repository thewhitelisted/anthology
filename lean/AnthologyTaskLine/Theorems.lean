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

theorem disagreement_examples : DisagreementExamples .correct := by
  unfold DisagreementExamples
  decide +kernel

theorem well_formed_examples : WellFormedExamples .correct := by
  unfold WellFormedExamples
  decide +kernel

theorem tab_outdent_examples : TabOutdentExamples .correct := by
  unfold TabOutdentExamples
  decide +kernel

theorem classifyRest_body_suffix (i r : Bytes) : (classifyRest i r).body <:+ r := by
  cases r with
  | nil => simp [classifyRest, Shape.body]
  | cons m am =>
    simp only [classifyRest]
    split
    · split
      · exact ((List.dropWhile_suffix _).trans (List.drop_suffix _ _)).trans
          ((List.dropWhile_suffix _).trans (List.suffix_cons _ _))
      · exact (List.dropWhile_suffix _).trans (List.suffix_cons _ _)
    · split <;> exact List.suffix_refl _

theorem classify_body_suffix (t : Bytes) : (classify t).body <:+ t :=
  (classifyRest_body_suffix _ _).trans (List.dropWhile_suffix _)

theorem body_suffix_text (l : Line) : (classify l.content).body <:+ l.text :=
  (classify_body_suffix _).trans (List.drop_suffix _ _)

theorem effectiveShape_correct {k : Kind} {l : Line} {s : Shape}
    (h : effectiveShape .correct k l = some s) :
    s = classify l.content := by
  unfold effectiveShape at h
  have hc : contentWith .correct l = l.content := rfl
  rw [hc] at h
  simp only [Policy.correct, Bool.true_and, Bool.or_eq_true, beq_iff_eq] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h <;> simp_all

theorem body_suffix_rewrite (k : Kind) (setAll : Bool) (l : Line) :
    (classify l.content).body <:+ rewriteLine .correct k setAll l := by
  unfold rewriteLine
  split
  · exact body_suffix_text l
  · rename_i s hs
    have := effectiveShape_correct hs
    subst this
    refine List.IsSuffix.trans ?_ (List.suffix_append _ _)
    simp only [Policy.correct, ite_true]
    have hc : contentWith {} l = l.content := rfl
    rw [hc]
    have hb := classify_body_suffix l.content
    split
    · split
      · cases h : classify l.content <;> cases k <;>
          simp_all only [setKindWith, Shape.body, lacks, Shape.kind?] <;>
          (try simp only [← List.cons_append, ← List.append_assoc]) <;>
          exact List.suffix_append _ _
      · exact hb
    · cases h : classify l.content <;>
        simp_all [stripWith, Shape.body, List.suffix_append]

theorem caretAfter_correct (l : Line) (X Y : Bytes) (col : Nat)
    (hY : Y ++ (classify l.content).body = l.text)
    (hne : X ++ (classify l.content).body ≠ l.text) :
    caretAfter .correct l (X ++ (classify l.content).body) col =
      if Y.length ≤ col then col - Y.length + X.length else X.length := by
  have hl : l.text.length - (classify l.content).body.length = Y.length := by
    rw [← hY, List.length_append]; omega
  simp only [caretAfter, Policy.correct, Bool.not_true, Bool.false_or, hl, List.length_append]
  have : (X ++ (classify l.content).body == l.text) = false := by simpa using hne
  simp only [this, Bool.false_eq_true, ite_false]
  split <;> simp <;> omega

theorem toggle_caret : ToggleCaret .correct := by
  intro k lines lo hi line col l hl
  have ht : (toggleWith .correct k lines lo hi (line, col)).texts[line]? =
      some (if inSpan .correct lo hi line then
        rewriteLine .correct k (spannedLacking .correct k lo hi lines) l else l.text) := by
    simp [toggleWith, List.getElem?_mapIdx, hl]
  have hsuf : (classify l.content).body <:+
      (if inSpan .correct lo hi line then
        rewriteLine .correct k (spannedLacking .correct k lo hi lines) l else l.text) := by
    split
    · exact body_suffix_rewrite _ _ _
    · exact body_suffix_text l
  generalize hT : (if inSpan .correct lo hi line then
      rewriteLine .correct k (spannedLacking .correct k lo hi lines) l else l.text) = T at ht hsuf
  have hcaret : (toggleWith .correct k lines lo hi (line, col)).caret =
      (line, caretAfter .correct l T col) := by
    have : (toggleWith .correct k lines lo hi (line, col)).texts =
        lines.mapIdx fun i l => if inSpan .correct lo hi i then
          rewriteLine .correct k (spannedLacking .correct k lo hi lines) l else l.text := rfl
    rw [this] at ht
    simp only [toggleWith, hl, ht]
  have hgetD : (toggleWith .correct k lines lo hi (line, col)).texts.getD line [] = T := by
    simp [List.getD_eq_getElem?_getD, ht]
  simp only [hcaret, hgetD]
  obtain ⟨X, rfl⟩ := hsuf
  obtain ⟨Y, hY⟩ := body_suffix_text l
  refine ⟨trivial, fun h => by simp [caretAfter, h], fun hne hs hc => ?_, fun hne hs => ?_⟩
  · rw [caretAfter_correct l X Y col hY hne]
    rw [← hY] at hs hc ⊢
    generalize (classify l.content).body = b at hs hc ⊢
    simp only [List.length_append] at hs hc ⊢
    have h1 : Y.length ≤ col := by omega
    simp only [h1, ↓reduceIte]
    refine ⟨by omega, ?_⟩
    simp only [List.drop_append]
    rw [List.drop_eq_nil_of_le (by omega : X.length ≤ col - Y.length + X.length),
      List.drop_eq_nil_of_le (by omega : Y.length ≤ col)]
    simp only [List.nil_append]
    congr 1
    omega
  · rw [caretAfter_correct l X Y col hY hne]
    rw [← hY] at hs
    generalize (classify l.content).body = b at hs ⊢
    simp only [List.length_append] at hs ⊢
    have h1 : ¬ Y.length ≤ col := by omega
    simp only [h1, ↓reduceIte]
    exact ⟨by omega, by simp⟩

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

theorem effectiveShape_of_ineligible {k : Kind} {l : Line} (h : eligible k l = false) :
    effectiveShape .correct k l = none := by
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
    Shape.indent, Shape.body, unparsedMarker, unconvertible, looksListed, Line.content]

theorem continue_split : ContinueSplit .correct := by
  intro l c hb hi hq _
  refine ⟨fun i m sep box gap body hc hne hc' => ?_, fun i m sep body hc hne hc' => ?_⟩ <;>
    simp [continueWith, Policy.correct, hb, hi, hc, hne, bodyStart, Shape.body, taskPrefix,
      bulletPrefix, Nat.not_lt.2 hc', Nat.not_lt.2 hq, Shape.isBlank]

theorem quoteLen_lt_of_kind {l : Line} (hk : (classify l.content).kind?.isSome = true) :
    l.quoteLen < l.text.length := by
  apply Nat.lt_of_not_le
  intro h
  have : l.content = [] := List.drop_eq_nil_of_le h
  rw [this] at hk
  exact absurd hk (by decide)

theorem continue_before_text : ContinueBeforeText .correct := by
  intro l c hb hi hq hk hc
  simp only [continueWith, Policy.correct, hb, hi, Nat.not_lt.2 hq]
  cases hs : classify l.content <;> simp_all [Shape.kind?, Shape.body, bodyStart, Shape.isBlank]

theorem continue_outdent : ContinueOutdent .correct := by
  intro l c parent hb hi hk he hc hp
  have hq := Nat.not_lt.2 (Nat.le_trans (Nat.le_of_lt (quoteLen_lt_of_kind hk)) hc)
  simp only [continueWith, Policy.correct, hb, hi, hq]
  cases hs : classify l.content <;>
    simp_all [Shape.kind?, Shape.body, Shape.indent, bodyStart, endMarkerOnly, Shape.isBlank]

theorem continue_exit : ContinueExit .correct := by
  intro l c hb hi hk he hc hp
  have hq := Nat.not_lt.2 (Nat.le_trans (Nat.le_of_lt (quoteLen_lt_of_kind hk)) hc)
  simp only [continueWith, Policy.correct, hb, hi, hq]
  cases hs : classify l.content <;>
    simp_all [Shape.kind?, Shape.body, bodyStart, endMarkerOnly, Shape.isBlank]

theorem continue_quote_exit : ContinueQuoteExit .correct := by
  intro l c hw hb hq hs hc
  refine ⟨?_, by simp [continueWith, Policy.correct, hb, hq, hs, Nat.not_lt.2 hc]⟩
  simp [wellFormed, wellFormedWith, quoteWellFormed, Nat.ne_of_gt hq] at hw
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
  refine ⟨fun hm h => ?_, fun h => ?_⟩
  · have hq : beforeQuote l c = false := by simp [beforeQuote, hm]
    rcases h with hp | hb
    · simp [continueWith, Policy.correct, hc, hp, hq]
    · simp [continueWith, Policy.correct, hc, hb, hq]
  · rcases h with hm | ⟨hp, hb⟩
    · have hq : beforeQuote l c = true := by simp [beforeQuote, hm]
      simp [continueWith, Policy.correct, hc, hq]
    · simp [continueWith, Policy.correct, hc, hp, hb]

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
  obtain ⟨⟨⟨hb, hs⟩, hu⟩, hv⟩ := he
  simp only [pressOnceWith, pressLineWith, toggleWith, spannedLacking, prose, List.mapIdx_cons,
    List.mapIdx_nil, inSpan, rewriteLine, effectiveShape, contentWith, quoteWith, Line.quote,
    Line.content, Policy.correct, hb]
  cases k <;> cases h : classify (List.drop l.quoteLen l.text) <;>
    simp_all [Shape.isEligible, Line.content, unparsedMarker, unconvertible, looksListed, Shape.kind?,
      lacks]

end AnthologyTaskLine
