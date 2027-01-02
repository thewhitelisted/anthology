import AnthologyMathPlacement.Witnesses

namespace AnthologyMathPlacement.Wrong

open AnthologyMathPlacement Examples

instance (c : ScriptConstants) (r : Bool) (b : Base) (s : Extent) (v : Int) :
    Decidable (SupHighEnough c r b s v) := by unfold SupHighEnough; infer_instance

instance (c : ScriptConstants) (b : Base) (v : Int) : Decidable (SubLowEnough c b v) := by
  unfold SubLowEnough; infer_instance

instance (c : ScriptConstants) (b : Base) (s : Extent) (v : Int) :
    Decidable (LoneSubLowEnough c b s v) := by unfold LoneSubLowEnough; infer_instance

instance (a b : Int) : Decidable (HalfUp a b) := by unfold HalfUp; infer_instance

instance (a b v : Int) : Decidable (IsSmallerOf a b v) := by unfold IsSmallerOf; infer_instance

local macro "refute " t:term : tactic => `(tactic| exact absurd $t (by decide +kernel))

theorem wrong_cramped_ignored :
    ¬ SupIsAsLowAsAllowed { crampedLowers := false } := by
  intro h
  refute (h stix true letterA two.box).2 252 (by decide +kernel)

theorem wrong_sup_bottom_ignored :
    ¬ SupIsAsLowAsAllowed { supKeepsBottomMin := false } := by
  intro h
  refute (h stix true letterA ⟨400, 300, 250⟩).1

theorem wrong_box_base_ignored_by_sup :
    ¬ SupIsAsLowAsAllowed { boxBaseDrops := false } := by
  intro h
  refute (h stix false tall two.box).1

theorem wrong_box_base_ignored_by_sub :
    ¬ LoneSubIsAsHighAsAllowed { boxBaseDrops := false } := by
  intro h
  refute (h stix tall iota.box).1

theorem wrong_glyph_base_drops_sup :
    ¬ SupIsAsLowAsAllowed { glyphBaseDrops := true } := by
  intro h
  refute (h stix false eff two.box).2 360 (by decide +kernel)

theorem wrong_glyph_base_height_counts :
    ¬ GlyphHeightIsIgnored { glyphBaseDrops := true } := by
  intro h
  refute (h stix false eff letterA two.box iota.box rfl rfl).1

theorem wrong_sub_top_ignored :
    ¬ LoneSubIsAsHighAsAllowed { subKeepsTopMax := false } := by
  intro h
  refute (h stix eff ⟨400, 600, 0⟩).1

theorem pair_of (p : Policy) (h : PairFollowsRule p) (r : Bool) (b : Base) (sup sub : Extent) :
    PairRule stix sup sub (supRise .correct stix r b sup) (subStart .correct stix b)
      (pairShifts p stix r b sup sub) :=
  h stix r b sup sub _ _ (sup_is_as_low_as_allowed stix r b sup) (sub_start_is_least stix b)

theorem wrong_top_max_beside_sup :
    ¬ PairFollowsRule { topMaxBesideSup := true } := by
  intro h
  refute (pair_of _ h false ⟨⟨900, 1400, 0⟩, 0, none⟩ two.box ⟨400, 700, 0⟩).kept
    (by decide +kernel)

theorem wrong_pair_gap_ignored :
    ¬ PairFollowsRule { pairKeepsGap := false } := by
  intro h
  refute (pair_of _ h false eff two.box iota.box).gap (by decide +kernel)

theorem wrong_pair_may_touch :
    ¬ PairNeverTooClose { pairKeepsGap := false } := by
  intro h
  refute h stix false eff two.box iota.box

theorem wrong_sup_never_lifted :
    ¬ PairFollowsRule { pairLiftsSup := false } := by
  intro h
  refute ((pair_of _ h false eff two.box iota.box).lift (by decide +kernel)).1

theorem wrong_lift_stops_at_gap :
    ¬ PairFollowsRule { liftStopsAtGap := true } := by
  intro h
  refute ((pair_of _ h true eff two.box ⟨192, 320, 0⟩).lift (by decide +kernel)).1

theorem wrong_step_excludes_height :
    ¬ StaircaseFollowsSpec { stepIncludesHeight := false } := by
  intro h
  refute h capA.topRight 213 1 sat_well_formed.1 sat_every_step.2.1

theorem wrong_sup_kern_takes_most :
    ¬ SupKernFollowsSpec { kernTakesLeast := false } := by
  intro h
  refute h letterA two.box capA ⟨451, 0, {}⟩ 252 rfl sat_well_formed.1 sat_well_formed.2.2.2.2

theorem wrong_sub_kern_takes_most :
    ¬ SubKernFollowsSpec { kernTakesLeast := false } := by
  intro h
  refute h eff iota.box effCorners ⟨466, 6, {}⟩ 210 rfl sat_well_formed.2.1
    sat_well_formed.2.2.2.2

theorem wrong_sup_kern_only_at_script :
    ¬ SupKernFollowsSpec { kernAtBaseEdge := false } := by
  intro h
  refute h letterA two.box capA ⟨451, 0, {}⟩ 252 rfl sat_well_formed.1 sat_well_formed.2.2.2.2

theorem wrong_sub_kern_only_at_script :
    ¬ SubKernFollowsSpec { kernAtBaseEdge := false } := by
  intro h
  refute h eff iota.box effCorners ⟨466, 6, {}⟩ 210 rfl sat_well_formed.2.1
    sat_well_formed.2.2.2.2

theorem wrong_sup_kern_only_at_base :
    ¬ SupKernFollowsSpec { kernAtScriptEdge := false } := by
  intro h
  refute h { eff with glyph := some { topRight := ⟨[300], [-50, 10]⟩ } } two.box { topRight := ⟨[300], [-50, 10]⟩ } ⟨451, 0, {}⟩ 252 rfl (by
    simp [Staircase.WellFormed]) sat_well_formed.2.2.2.2

theorem wrong_sub_kern_only_at_base :
    ¬ SubKernFollowsSpec { kernAtScriptEdge := false } := by
  intro h
  refute h eff smallB.box effCorners ⟨460, 0, bee⟩ 210 rfl sat_well_formed.2.1
    sat_well_formed.2.2.1

theorem wrong_kern_heights_not_translated :
    ¬ SubKernFollowsSpec { kernTranslates := false } := by
  intro h
  refute h ⟨⟨398, 657, 12⟩, 60, some {}⟩ smallB.box {} ⟨200, 0, bee⟩ 210 rfl
    sat_well_formed.2.2.2.2 sat_well_formed.2.2.1

theorem wrong_boxes_kern :
    ¬ BoxesHaveNoKern { boxesKern := true } := by
  intro h
  refute (h eff row 210 (Or.inr rfl)).2

theorem wrong_sup_without_italic :
    ¬ ScriptsStartAfterBase { supAfterItalic := false } := by
  intro h
  obtain ⟨s, hs, hx⟩ := (h stix false eff (some two) none).1 _ rfl
  cases hs
  refute hx

theorem wrong_sub_with_italic :
    ¬ ScriptsStartAfterBase { subAfterItalic := true } := by
  intro h
  obtain ⟨s, hs, hx⟩ := (h stix false eff none (some iota)).2 _ rfl
  cases hs
  refute hx

theorem wrong_pair_moves_apart :
    ¬ ScriptsUseShifts { pairMovesTogether := false } := by
  intro h
  refute (h stix false eff two iota).2.2.2.2.2.2.2.1

theorem wrong_no_space_after :
    ¬ ScriptsExtentIsTight { spaceAfter := false } := by
  intro h
  refute ((h stix false eff (some two) none).1 (by decide +kernel)).1
    (⟨597, 360⟩, two.box) (by decide +kernel)

theorem wrong_advance_ignores_sub :
    ¬ ScriptsExtentIsTight { advanceCoversSub := false } := by
  intro h
  refute ((h stix false letterA (some two) (some row)).1 (by decide +kernel)).1
    (⟨681, -236⟩, row.box) (by decide +kernel)

theorem wrong_extent_ignores_scripts :
    ¬ ScriptsExtentIsTight { extentCoversScripts := false } := by
  intro h
  refute (h stix false eff (some two) none).2.1.1.2 (⟨597, 360⟩, two.box) (by decide +kernel)

theorem wrong_rule_on_top_of_axis :
    ¬ RuleSitsOnAxis { ruleOnAxis := false } := by
  intro h
  refute (h stixFraction false two.box two.box).2

theorem wrong_fraction_constants :
    ¬ FractionPartsAreClose { displayConstants := false } := by
  intro h
  refute (h stixFraction true ⟨388, 335, 8⟩ ⟨362, 494, 8⟩).1.1

theorem wrong_gap_from_axis :
    ¬ FractionPartsAreClose { gapFromRule := false } := by
  intro h
  refute (h stixFraction false ⟨388, 335, 300⟩ ⟨362, 494, 8⟩).1.1

theorem wrong_fraction_not_centred :
    ¬ FractionIsCentred { partsCentred := false } := by
  intro h
  refute (h stixFraction false ⟨388, 335, 8⟩ ⟨362, 494, 8⟩).2.2.2.1

theorem wrong_fraction_not_padded :
    ¬ FractionIsCentred { fractionPads := false } := by
  intro h
  refute (h stixFraction false ⟨388, 335, 8⟩ ⟨362, 494, 8⟩).1

theorem wrong_surd_meets_rule_bottom :
    ¬ RadicalRuleMeetsSurd { surdMeetsRule := false } := by
  intro h
  refute (h stixRadical false ⟨794, 922, 265⟩ ⟨559, 479, 10⟩ none).1

theorem wrong_surplus_below :
    ¬ RadicalClearsBody { surplusIsHalved := false } := by
  intro h
  refute (h stixRadical false ⟨794, 922, 265⟩ ⟨559, 479, 10⟩ none).2.2 (by decide +kernel)

theorem wrong_radical_constants :
    ¬ RadicalClearsBody { displayConstants := false } := by
  intro h
  refute (h stixRadical true ⟨794, 600, 50⟩ ⟨559, 479, 10⟩ none).1

theorem wrong_surd_stops_above_body :
    ¬ RadicalSurdReachesBody { displayConstants := false } := by
  intro h
  refute h { stixRadical with gap := ⟨0, 100⟩ } true ⟨794, 500, 57⟩ ⟨559, 479, 10⟩ none
    (by decide +kernel)

theorem wrong_no_extra_ascender :
    ¬ RadicalExtentIsTight { radicalExtra := false } := by
  intro h
  refute (h stixRadical false ⟨794, 922, 265⟩ ⟨559, 479, 10⟩ none).2.1.1.1

theorem wrong_kerns_without_degree :
    ¬ RadicalWithoutDegree { kernsWithoutDegree := true } := by
  intro h
  refute (h stixRadical false ⟨794, 922, 265⟩ ⟨559, 479, 10⟩).2

theorem wrong_degree_sticks_out :
    ¬ RadicalDegreeRule { degreeStaysInside := false } := by
  intro h
  obtain ⟨_, _, _, _, hx⟩ := h stixRadical false ⟨794, 922, 265⟩ ⟨559, 479, 10⟩ ⟨100, 263, 5⟩
  refute hx.1

theorem wrong_degree_from_baseline :
    ¬ RadicalDegreeRule { degreeFromSurdBottom := false } := by
  intro h
  obtain ⟨spot, hs, _, hy, _⟩ :=
    h stixRadical false ⟨794, 922, 265⟩ ⟨559, 479, 10⟩ ⟨311, 263, 5⟩
  cases hs
  refute hy

theorem wrong_limit_gap_ignored :
    ¬ LimitsAreClose { limitKeepsGap := false } := by
  intro h
  refute ((h stixLimits ⟨1032, 1131, 641⟩ 540 (some ⟨400, 300, 250⟩) none).2.1 _ _ rfl rfl).1

theorem wrong_limit_rise_ignored :
    ¬ LimitsAreClose { limitKeepsRise := false } := by
  intro h
  refute ((h stixLimits ⟨1032, 1131, 641⟩ 540 (some two.box) none).2.1 _ _ rfl rfl).1

theorem wrong_limits_ignore_italic :
    ¬ LimitsAreCentred { limitFollowsItalic := false } := by
  intro h
  obtain ⟨_, _, lean, hl, hs, _⟩ := h stixLimits ⟨1032, 1131, 641⟩ 540 (some two.box) none
  have := hs _ _ rfl rfl
  simp [limits, centred, HalfUp, two] at hl this
  omega

theorem wrong_limits_stick_out :
    ¬ LimitsAreCentred { limitsWiden := false } := by
  intro h
  refute (h stixLimits ⟨100, 1131, 641⟩ 0 (some two.box) none).1.1.2.1 _ rfl

theorem wrong_limits_outside_box :
    ¬ LimitsExtent { limitsExtendBox := false } := by
  intro h
  refute (h stixLimits ⟨1032, 1131, 641⟩ 540 (some two.box) none).2.2.1 _ _ rfl rfl

end AnthologyMathPlacement.Wrong
