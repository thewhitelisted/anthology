import AnthologyTaskLine.Spec

namespace AnthologyTaskLine

theorem documented_examples : DocumentedExamples .correct := by
  unfold DocumentedExamples
  decide +kernel

theorem continue_examples : ContinueExamples .correct := by
  unfold ContinueExamples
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
  cases hz : l.zone with
  | code => simp [Policy.correct]
  | prose =>
    rw [hz] at h
    cases hc : classify l.text <;> simp_all [Shape.isEligible, Policy.correct]

theorem ineligible_untouched : IneligibleUntouched .correct := by
  intro k lines lo hi i h he
  simp [toggleWith, List.getElem?_mapIdx, List.getElem?_eq_getElem h, rewriteLine,
    effectiveShape_of_ineligible he]

theorem strip_exact : StripExact .correct := by
  intro k t hk
  simp only [pressOnceWith, toggleWith, spannedLacking, prose, List.mapIdx_cons, List.mapIdx_nil,
    inSpan, rewriteLine, effectiveShape, Policy.correct]
  cases hc : classify t <;> simp_all [Shape.kind?, lacks, stripWith, keptIndent, stripped,
    Shape.indent, Shape.body] <;> cases k <;> simp_all

theorem continue_split : ContinueSplit .correct := by
  intro t c _
  refine ⟨fun i m sep box gap body hc hb => ?_, fun i m sep body hc hb => ?_⟩ <;>
    simp [continueWith, Policy.correct, prose, hc, hb, taskPrefix, bulletPrefix]

theorem continue_exit : ContinueExit .correct := by
  intro t c hk hb
  simp only [continueWith, Policy.correct, prose]
  cases hc : classify t <;> simp_all [Shape.kind?, Shape.body]

theorem continue_plain_elsewhere : ContinuePlainElsewhere .correct := by
  intro l c h
  simp only [continueWith, Policy.correct]
  rcases h with hz | hk
  · simp [hz]
  · cases hc : classify l.text <;> simp_all [Shape.kind?]

end AnthologyTaskLine
