import AnthologyMathPlacement.Theorems

namespace AnthologyMathPlacement.Examples

open AnthologyMathPlacement

def stix : ScriptConstants := ⟨360, 252, 120, 230, 210, 368, 160, 150, 380, 40⟩
def stixFraction : FractionConstants :=
  ⟨⟨640, 585⟩, ⟨640, 585⟩, ⟨150, 68⟩, ⟨150, 68⟩, 68, 258, 120⟩
def stixRadical : RadicalConstants := ⟨⟨170, 85⟩, 68, 78, 65, -335, 55⟩
def stixLimits : LimitConstants := ⟨135, 300, 135, 670⟩

def capA : Corners := { topRight := ⟨[213, 350], [58, -58, -70]⟩ }
def effCorners : Corners := { bottomRight := ⟨[156, 283], [-199, -148, 16]⟩ }
def bee : Corners := { topLeft := ⟨[123], [57, -35]⟩, bottomLeft := ⟨[], [53]⟩ }

def eff : Base := ⟨⟨577, 711, 225⟩, 20, some effCorners⟩
def letterA : Base := ⟨⟨681, 661, 0⟩, 0, some capA⟩
def tall : Base := ⟨⟨900, 900, 400⟩, 0, none⟩

def iota : Script := ⟨⟨192, 466, 6⟩, some ⟨466, 6, {}⟩⟩
def smallB : Script := ⟨⟨415, 460, 0⟩, some ⟨460, 0, bee⟩⟩
def two : Script := ⟨⟨346, 451, 0⟩, some ⟨451, 0, {}⟩⟩
def row : Script := ⟨⟨500, 466, 158⟩, none⟩

theorem sat_sup_bounds :
    SupHighEnough stix false letterA two.box 360 ∧ SupHighEnough stix false tall two.box 670 ∧
      ¬ SupHighEnough stix false tall two.box 360 := by
  simp [SupHighEnough, stix, letterA, tall, two]

theorem sat_sub_bounds :
    LoneSubLowEnough stix eff iota.box 210 ∧ LoneSubLowEnough stix tall iota.box 560 ∧
      ¬ LoneSubLowEnough stix tall iota.box 210 := by
  simp [LoneSubLowEnough, SubLowEnough, stix, eff, tall, iota]

theorem sat_pair_kept :
    stix.gapMin ≤ (supRise .correct stix false tall two.box - two.box.depth) -
        (iota.box.height - subStart .correct stix tall) ∧
      pairShifts .correct stix false tall two.box iota.box = ⟨670, 560⟩ := by
  decide +kernel

theorem sat_pair_moves :
    (supRise .correct stix false eff two.box - two.box.depth) -
        (iota.box.height - subStart .correct stix eff) < stix.gapMin ∧
      pairShifts .correct stix false eff two.box iota.box = ⟨380, 236⟩ := by
  decide +kernel

theorem lift_can_raise_the_sub :
    subStart .correct stix eff = 210 ∧
      pairShifts .correct stix true eff two.box ⟨192, 320, 0⟩ = ⟨380, 90⟩ := by
  decide +kernel

theorem sat_glyph_bases : eff.glyph.isSome = true ∧ letterA.glyph.isSome = true ∧
    eff.box.height ≠ letterA.box.height := by
  decide +kernel

theorem sat_well_formed :
    capA.topRight.WellFormed ∧ effCorners.bottomRight.WellFormed ∧ bee.topLeft.WellFormed ∧
      bee.bottomLeft.WellFormed ∧ (({} : Corners).topRight).WellFormed := by
  simp [Staircase.WellFormed, capA, effCorners, bee]

theorem step_cases {s : Staircase} {v : Int} {i : Nat}
    (h : (s.heights.take i).all (· ≤ v) = true ∧ (s.heights[i]?.all (v < ·)) = true ∧
      i ≤ s.heights.length) : StepHolds s v i := by
  obtain ⟨below, above, le⟩ := h
  refine ⟨fun j a hj ha => ?_, fun a ha => ?_, le⟩
  · rw [List.all_eq_true] at below
    have : a ∈ s.heights.take i := by
      apply List.mem_of_getElem? (i := j)
      rw [List.getElem?_take_of_lt hj]
      exact ha
    simpa using below a this
  · simpa [ha] using above

theorem sat_every_step :
    StepHolds capA.topRight 212 0 ∧ StepHolds capA.topRight 213 1 ∧
      StepHolds capA.topRight 350 2 ∧ StepHolds bee.bottomLeft 7 0 := by
  refine ⟨step_cases ?_, step_cases ?_, step_cases ?_, step_cases ?_⟩ <;> decide +kernel

theorem sat_kerns :
    subKern .correct eff iota 210 = -199 ∧ subKern .correct eff smallB 210 = -183 ∧
      supKern .correct letterA smallB 360 = -17 := by
  decide +kernel

theorem sat_no_kern : tall.glyph = none ∧ row.first = none ∧ eff.glyph ≠ none ∧
    iota.first ≠ none := by
  decide +kernel

theorem sat_pair_of_parts :
    placedParts (some two.box) (some iota.box) (scripts .correct stix false eff two iota).sup
        (scripts .correct stix false eff two iota).sub =
      [(⟨597, 380⟩, two.box), (⟨378, -236⟩, iota.box)] ∧
      (scripts .correct stix false eff two iota).extent = ⟨983, 831, 242⟩ := by
  decide +kernel

theorem sat_surd_too_big :
    (479 : Int) + 10 + styled true stixRadical.gap + stixRadical.rule ≤ 922 + 265 ∧
      (radical .correct stixRadical true ⟨794, 922, 265⟩ ⟨559, 479, 10⟩ none).ruleBottom = 879 := by
  decide +kernel

theorem sat_surd_just_fits :
    (922 : Int) + 265 ≤ 900 + 134 + styled false stixRadical.gap + stixRadical.rule ∧
      900 + 134 + styled false stixRadical.gap + stixRadical.rule ≤ 922 + 265 ∧
      (radical .correct stixRadical false ⟨794, 922, 265⟩ ⟨559, 900, 134⟩ none).ruleBottom = 985 := by
  decide +kernel

theorem sat_degree :
    (radical .correct stixRadical false ⟨794, 922, 265⟩ ⟨559, 479, 10⟩
      (some ⟨311, 263, 5⟩)).degree = some ⟨65, 369⟩ := by
  decide +kernel

theorem sat_limits :
    limits .correct stixLimits ⟨1032, 1131, 641⟩ 540 (some two.box) (some iota.box) =
      ⟨0, some ⟨613, 1431⟩, some ⟨150, -1311⟩, ⟨1032, 1882, 1317⟩⟩ := by
  decide +kernel

theorem sat_fraction :
    fraction .correct stixFraction false ⟨388, 335, 8⟩ ⟨362, 494, 8⟩ =
      ⟨⟨120, 585⟩, ⟨133, -585⟩, 120, 388, 224, 292, ⟨628, 920, 593⟩⟩ := by
  decide +kernel

end AnthologyMathPlacement.Examples
