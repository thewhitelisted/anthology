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

theorem sequential_examples : SequentialExamples .correct := by
  unfold SequentialExamples
  decide +kernel

theorem guard_examples : GuardExamples .correct := by
  unfold GuardExamples
  decide +kernel

theorem outline_examples : OutlineExamples .correct := by
  unfold OutlineExamples
  decide +kernel

theorem second_press_examples : SecondPressExamples .correct := by
  unfold SecondPressExamples
  decide +kernel

theorem strip_examples : StripExamples .correct := by
  unfold StripExamples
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

theorem undo_steps : UndoSteps .correct := by
  intro P k doc lo hi
  have h : (toggleWith .correct P k doc lo hi).undoSteps =
      if Policy.correct.noUndoOnNoop && (toggleWith .correct P k doc lo hi).texts == doc then 0
      else 1 := rfl
  show (toggleWith .correct P k doc lo hi).undoSteps = _
  rw [h]
  cases hT : (toggleWith .correct P k doc lo hi).texts == doc <;> simp_all [Policy.correct]

theorem setStep_length (p : Policy) (P : Parser) (k : Kind) (lo hi : Nat) (doc W : List Bytes)
    (i : Nat) : (setStep p P k lo hi doc W i).length = W.length := by
  unfold setStep
  split
  · split <;> simp
  · rfl

theorem setStep_get_out {p : Policy} {P : Parser} {k : Kind} {lo hi : Nat} {doc W : List Bytes}
    {i m : Nat} (hm : inSpan p lo hi m = false) :
    (setStep p P k lo hi doc W i)[m]? = W[m]? := by
  unfold setStep
  split
  · rename_i hin
    split
    · rw [List.getElem?_set]
      split
      · subst_vars
        simp_all
      · rfl
    · rfl
  · rfl

theorem foldl_setStep_length (p : Policy) (P : Parser) (k : Kind) (lo hi : Nat) (doc : List Bytes)
    (L : List Nat) (W : List Bytes) : (L.foldl (setStep p P k lo hi doc) W).length = W.length := by
  induction L generalizing W with
  | nil => rfl
  | cons i L ih => simp [List.foldl_cons, ih, setStep_length]

theorem foldl_setStep_get_out {p : Policy} {P : Parser} {k : Kind} {lo hi : Nat} {doc : List Bytes}
    {m : Nat} (hm : inSpan p lo hi m = false) (L : List Nat) (W : List Bytes) :
    (L.foldl (setStep p P k lo hi doc) W)[m]? = W[m]? := by
  induction L generalizing W with
  | nil => rfl
  | cons i L ih => simp only [List.foldl_cons, ih, setStep_get_out hm]

theorem only_spanned_change : OnlySpannedChange .correct := by
  intro P k doc lo hi
  have hT : (toggleWith .correct P k doc lo hi).texts =
      if spannedLacking .correct P k lo hi doc then setLines .correct P k lo hi doc
      else doc.mapIdx fun i t => if inSpan .correct lo hi i then stripAt .correct P k doc i else t := rfl
  rw [hT]
  refine ⟨?_, fun i h hout => ?_⟩
  · split
    · exact foldl_setStep_length _ _ _ _ _ _ _ _
    · simp
  · have hspan : inSpan .correct lo hi i = false := by
      have hz : Policy.correct.extraLines = 0 := rfl
      simp only [inSpan, hz, Nat.add_zero, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    split
    · rw [setLines, foldl_setStep_get_out hspan, List.getElem?_eq_getElem h]
    · simp [List.getElem?_mapIdx, List.getElem?_eq_getElem h, hspan]

theorem strip_exact : StripExact .correct := by
  intro k t hk
  simp only [pressOnceWith, pressLineWith, toggleLinesWith, toggleWith, spannedLacking, prose,
    List.map_cons, List.map_nil, convertAt, stripAt,
    lineAt, staticParser, effectiveShape, contentWith, quoteWith, Line.quote, Line.content,
    Policy.correct, inSpan, List.mapIdx_cons, List.mapIdx_nil]
  cases hc : classify t <;> cases k <;> simp_all [Shape.kind?, lacks, stripWith, keptIndent, stripped,
    Shape.indent, Shape.body, unparsedMarker, looksListed]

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
  simp only [continueWith, Policy.correct, hb, quotedTextSplit]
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

theorem setext_skip_free_keeps_old_premise {P : Parser} {k : Kind} {doc : List Bytes} {lo hi : Nat}
    (hP : SetsAgainOnlyBelowSetext P) (hs : SpannedLacking P k doc lo hi)
    (hn : ∀ i, ¬ SetextSkip P k doc lo hi i) :
    let r := (toggle P k doc lo hi).texts
    ∀ i (h : i < doc.length), lo ≤ i → i ≤ hi → r[i]? = some doc[i] →
      convertAt .correct P k r i = convertAt .correct P k (turnDoc r doc i) i := by
  intro r i h hlo hhi hr
  have hr' : r[i]? = doc[i]? := by rw [hr, List.getElem?_eq_getElem h]
  apply Classical.byContradiction
  intro hne
  exact hn i ⟨hlo, hhi, h, hr', hne, hP k doc lo hi i hs hlo hhi h hr' hne⟩

end AnthologyTaskLine
