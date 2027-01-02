import AnthologyMathPlacement.Spec

namespace AnthologyMathPlacement

local macro "bounds" : tactic =>
  `(tactic| ((repeat' first | apply And.intro | intro _) <;> first | trivial | rfl | omega))

theorem sup_is_as_low_as_allowed : SupIsAsLowAsAllowed .correct := by
  intro c cramped b sup
  cases cramped <;> cases h : b.glyph <;>
    simp [IsLeast, SupHighEnough, supRise, atLeastIf, dropsWithBase, Policy.correct, h] <;> bounds

theorem lone_sub_is_as_high_as_allowed : LoneSubIsAsHighAsAllowed .correct := by
  intro c b sub
  cases h : b.glyph <;>
    simp [IsLeast, LoneSubLowEnough, SubLowEnough, subFall, subStart, atLeastIf, dropsWithBase,
      Policy.correct, h] <;> bounds

theorem sub_start_is_least (c : ScriptConstants) (b : Base) :
    IsLeast (SubLowEnough c b) (subStart .correct c b) := by
  cases h : b.glyph <;>
    simp [IsLeast, SubLowEnough, subStart, atLeastIf, dropsWithBase, Policy.correct, h] <;> bounds

theorem IsLeast.unique {ok : Int → Prop} {a b : Int} (ha : IsLeast ok a) (hb : IsLeast ok b) :
    a = b := by
  have := ha.2 b hb.1
  have := hb.2 a ha.1
  omega

theorem pair_shifts_correct (c : ScriptConstants) (cramped : Bool) (b : Base) (sup sub : Extent) :
    pairShifts .correct c cramped b sup sub =
      let up := supRise .correct c cramped b sup
      let down := subStart .correct c b
      let lack := c.gapMin - ((up - sup.depth) - (sub.height - down))
      let lift := max 0 (c.supBottomMaxWithSub - (up - sup.depth))
      if 0 < lack then ⟨up + lift, down + lack - lift⟩ else ⟨up, down⟩ := by
  simp [pairShifts, Policy.correct]

theorem pair_follows_rule : PairFollowsRule .correct := by
  intro c cramped b sup sub up₀ down₀ hup hdown
  obtain rfl := (sup_is_as_low_as_allowed c cramped b sup).unique hup
  obtain rfl := (sub_start_is_least c b).unique hdown
  rw [pair_shifts_correct]
  dsimp only
  constructor
  · intro h
    rw [ite_eq_right (by omega)]
  · intro h
    rw [ite_eq_left (by omega)]
    dsimp only
    omega
  · intro h
    rw [ite_eq_left (by omega)]
    refine ⟨⟨?_, ?_⟩, fun w hw => ?_⟩ <;> dsimp only at * <;> omega

theorem pair_rule_unique {c : ScriptConstants} {sup sub : Extent} {up₀ down₀ : Int}
    {s t : Shifts} (hs : PairRule c sup sub up₀ down₀ s) (ht : PairRule c sup sub up₀ down₀ t) :
    s = t := by
  by_cases h : c.gapMin ≤ (up₀ - sup.depth) - (sub.height - down₀)
  · rw [hs.kept h, ht.kept h]
  · have h := Int.not_le.mp h
    have hl := (hs.lift h).unique (ht.lift h)
    have hg := hs.gap h
    have hg' := ht.gap h
    obtain ⟨su, sd⟩ := s
    obtain ⟨tu, td⟩ := t
    simp only [Shifts.mk.injEq] at *
    omega

theorem pair_never_too_close : PairNeverTooClose .correct := by
  intro c cramped b sup sub
  have r := pair_follows_rule c cramped b sup sub _ _ (sup_is_as_low_as_allowed c cramped b sup)
    (sub_start_is_least c b)
  by_cases h : c.gapMin ≤ (supRise .correct c cramped b sup - sup.depth) -
      (sub.height - subStart .correct c b)
  · rw [r.kept h]
    exact h
  · rw [r.gap (Int.not_le.mp h)]
    exact Int.le_refl _

theorem glyph_height_is_ignored : GlyphHeightIsIgnored .correct := by
  intro c cramped b b' sup sub h h'
  simp [supRise, subFall, subStart, pairShifts, atLeastIf, dropsWithBase, Policy.correct, h, h']

theorem climb_eq (hs ks : List Int) (v : Int) (sorted : hs.Pairwise (· < ·))
    (len : ks.length = hs.length + 1) :
    climb .correct hs ks v = ks[(hs.filter (· ≤ v)).length]?.getD 0 := by
  induction hs generalizing ks with
  | nil => cases ks <;> simp [climb]
  | cons h hs ih =>
    cases ks with
    | nil => simp at len
    | cons k ks =>
      rw [List.pairwise_cons] at sorted
      by_cases hv : v < h
      · have none : hs.filter (· ≤ v) = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha
          have := sorted.1 a ha
          simp
          omega
        have : ¬ h ≤ v := by omega
        simp [climb, hv, this, none]
      · have le : h ≤ v := by omega
        have := ih ks sorted.2 (by simpa using len)
        simp [climb, hv, le, Policy.correct] at this ⊢
        exact this

theorem at_eq_step (s : Staircase) (v : Int) (wf : s.WellFormed) : s.at .correct v = step s v := by
  obtain ⟨sorted, len | rfl⟩ := wf
  · exact climb_eq _ _ _ sorted len
  · simp [Staircase.at, climb, step]

theorem filter_length_of_step (hs : List Int) (v : Int) (i : Nat) (sorted : hs.Pairwise (· < ·))
    (below : ∀ j h, j < i → hs[j]? = some h → h ≤ v) (above : ∀ h, hs[i]? = some h → v < h)
    (le : i ≤ hs.length) : (hs.filter (· ≤ v)).length = i := by
  induction hs generalizing i with
  | nil => simp at le ⊢; omega
  | cons h hs ih =>
    rw [List.pairwise_cons] at sorted
    cases i with
    | zero =>
      have hv := above h (by simp)
      have none : hs.filter (· ≤ v) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        have := sorted.1 a ha
        simp
        omega
      have : ¬ h ≤ v := by omega
      simp [this, none]
    | succ i =>
      have hv := below 0 h (by omega) (by simp)
      have := ih i sorted.2 (fun j a hj ha => below (j + 1) a (by omega) (by simpa using ha))
        (fun a ha => above a (by simpa using ha)) (by simpa using le)
      simp [hv, this]

theorem staircase_follows_spec : StaircaseFollowsSpec .correct := by
  intro s v i wf ⟨below, above, le⟩
  rw [at_eq_step s v wf, step, filter_length_of_step _ v i wf.1 below above le]

theorem min_is_smaller (a b : Int) : IsSmallerOf a b (min a b) := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem sup_kern_follows_spec : SupKernFollowsSpec .correct := by
  intro b box corners g up h wf wf'
  have e : supKern .correct b ⟨box, some g⟩ up =
      min (corners.topRight.at .correct (up - g.depth) +
          g.corners.bottomLeft.at .correct (up - g.depth - up))
        (corners.topRight.at .correct b.box.height +
          g.corners.bottomLeft.at .correct (b.box.height - up)) := by
    simp [supKern, h, kernGlyph, cornerKern, Policy.correct]
  rw [e, at_eq_step _ _ wf, at_eq_step _ _ wf, at_eq_step _ _ wf', at_eq_step _ _ wf',
    show up - g.depth - up = -g.depth by omega]
  exact min_is_smaller _ _

theorem sub_kern_follows_spec : SubKernFollowsSpec .correct := by
  intro b box corners g down h wf wf'
  have e : subKern .correct b ⟨box, some g⟩ down =
      min (corners.bottomRight.at .correct (g.height - down) +
          g.corners.topLeft.at .correct (g.height - down - -down))
        (corners.bottomRight.at .correct (-b.box.depth) +
          g.corners.topLeft.at .correct (-b.box.depth - -down)) := by
    simp [subKern, h, kernGlyph, cornerKern, Policy.correct]
  rw [e, at_eq_step _ _ wf, at_eq_step _ _ wf, at_eq_step _ _ wf', at_eq_step _ _ wf',
    show g.height - down - -down = g.height by omega,
    show -b.box.depth - -down = down - b.box.depth by omega]
  exact min_is_smaller _ _

theorem boxes_have_no_kern : BoxesHaveNoKern .correct := by
  intro b s shift h
  rcases h with h | h
  · simp [supKern, subKern, h]
  · cases hb : b.glyph <;> simp [supKern, subKern, kernGlyph, Policy.correct, h, hb]

theorem scripts_start_after_base : ScriptsStartAfterBase .correct := by
  intro c cramped b sup sub
  cases sup <;> cases sub <;> simp [scripts, supX, subX, Policy.correct]

theorem scripts_use_shifts : ScriptsUseShifts .correct := by
  intro c cramped b sup sub
  simp [scripts, Policy.correct]

theorem scripts_extent_is_tight : ScriptsExtentIsTight .correct := by
  intro c cramped b sup sub
  cases sup <;> cases sub <;>
    simp [scripts, placedParts, EndsAfterWidest, CoversHeights, IsLeast, covering, spaceOf,
      atLeastIf, Policy.correct] <;>
     bounds

theorem rule_sits_on_axis : RuleSitsOnAxis .correct := by
  intro c display num den
  simp only [fraction, HalfUp, Policy.correct, ite_true]
  omega

theorem pick_correct (display : Bool) (v : ByStyle) : pick .correct display v = styled display v := by
  simp [pick, styled, Policy.correct]

theorem fraction_parts_are_close : FractionPartsAreClose .correct := by
  intro c display num den
  simp only [fraction, IsLeast, IsGreatest, pick_correct]
  simp only [Policy.correct, ite_true]
  refine ⟨⟨?_, fun w hw => ?_⟩, ⟨?_, fun w hw => ?_⟩⟩ <;> omega

theorem fraction_is_centred : FractionIsCentred .correct := by
  intro c display num den
  simp only [fraction, IsLeast, HalfUp, centred, pick_correct]
  simp only [Policy.correct, ite_true, Extent.mk.injEq]
  refine ⟨trivial, ⟨?_, fun w hw => ?_⟩, ?_, ?_, ?_⟩ <;> bounds

theorem radical_rule_meets_surd : RadicalRuleMeetsSurd .correct := by
  intro c display surd body degree
  cases degree <;> simp [radical, Policy.correct] <;> bounds

theorem radical_clears_body : RadicalClearsBody .correct := by
  intro c display surd body degree
  cases degree <;> simp only [radical, surdNeeded, HalfUp, pick_correct] <;>
    simp only [Policy.correct, ite_true] <;>
    refine ⟨?_, fun h => ?_, fun h => ?_⟩ <;> omega

theorem radical_surd_reaches_body : RadicalSurdReachesBody .correct := by
  intro c display surd body degree h
  cases degree <;> simp only [radical, surdNeeded, pick_correct] <;>
    simp only [Policy.correct, ite_true] <;> omega

theorem radical_degree_rule : RadicalDegreeRule .correct := by
  intro c display surd body d
  refine ⟨_, rfl, rfl, ?_, ?_⟩
  · simp only [radical, Policy.correct, ite_true]
    generalize (surd.height + surd.depth) * c.raisePercent = share
    omega
  · simp only [radical, Policy.correct, ite_true, IsLeast]
    refine ⟨?_, fun w hw => ?_⟩ <;> omega

theorem radical_without_degree : RadicalWithoutDegree .correct := by
  intro c display surd body
  exact ⟨rfl, rfl⟩

theorem radical_extent_is_tight : RadicalExtentIsTight .correct := by
  intro c display surd body degree
  cases degree with
  | none =>
    simp [radical, placedParts, CoversHeights, IsLeast, Policy.correct]
    bounds
  | some d =>
    simp only [radical, placedParts, CoversHeights, IsLeast, Policy.correct, ite_true,
      List.append_nil, List.mem_singleton, forall_eq]
    generalize (surd.height + surd.depth) * c.raisePercent / 100 = raise
    refine ⟨trivial, ⟨?_, fun w hw => ?_⟩, ⟨?_, fun w hw => ?_⟩⟩ <;> omega

theorem limits_are_close : LimitsAreClose .correct := by
  intro c op italic sup sub
  cases sup <;> cases sub <;>
    simp [limits, limitGap, IsLeast, IsGreatest, Policy.correct] <;>  bounds

theorem limits_are_centred : LimitsAreCentred .correct := by
  intro c op italic sup sub
  refine ⟨?_, ?_, italic / 2, ?_, ?_, ?_⟩ <;> cases sup <;> cases sub <;>
    simp [limits, centred, IsLeast, HalfUp, Policy.correct] <;>  bounds

theorem limits_extent : LimitsExtent .correct := by
  intro c op italic sup sub
  cases sup <;> cases sub <;> simp [limits, Policy.correct] <;> bounds

end AnthologyMathPlacement
