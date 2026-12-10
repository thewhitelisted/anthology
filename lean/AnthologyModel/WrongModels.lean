import AnthologyModel.Invariants

namespace Anthology

def stepsFloor (p : Date) (iv : Interval) (today : Date) : Int :=
  match iv.unit with
  | .day | .week => max 1 ((toDays today - toDays p) / dayStep iv)
  | .month | .year => stepsToReach p iv today

def stepsNoCorrection (p : Date) (iv : Interval) (today : Date) : Int :=
  match iv.unit with
  | .day | .week => stepsToReach p iv today
  | .month | .year => atLeastOneCeil (monthIndex today - monthIndex p) (monthStep iv)

def stepsOvershoot (p : Date) (iv : Interval) (today : Date) : Int :=
  stepsToReach p iv today + 1

def advanceIndependent (dates : TaskDates) (iv : Interval) (today : Date) : TaskDates :=
  ⟨dates.sched.map (fun s => jump s iv (stepsToReach s iv today)),
   dates.due.map (fun d => jump d iv (stepsToReach d iv today))⟩

set_option maxRecDepth 20000 in
theorem wrong_floor_fails_reaches_today :
    ¬ ∀ (p today : Date) (iv : Interval), IsDayUnit iv.unit → 0 < iv.count →
      InRange p → InRange today →
      toDays p + stepsFloor p iv today * dayStep iv ≤ toDays maxDate →
      before (iterateStep iv (stepsFloor p iv today).toNat p) today = false := by
  intro h
  have := h ⟨2026, 11, 2⟩ ⟨2026, 12, 1⟩ ⟨1, .week⟩ (Or.inr rfl) (by decide) (by decide)
    (by decide) (by decide)
  revert this
  decide

theorem wrong_no_correction_fails_reaches_today :
    ¬ ∀ (p today : Date) (iv : Interval), IsMonthUnit iv.unit → 0 < iv.count →
      1 ≤ today.m ∧ today.m ≤ 12 →
      before (iterateStep iv (stepsNoCorrection p iv today).toNat p) today = false := by
  intro h
  have := h ⟨2026, 1, 10⟩ ⟨2026, 3, 20⟩ ⟨1, .month⟩ (Or.inl rfl) (by decide) (by decide)
  revert this
  decide

set_option maxRecDepth 20000 in
theorem wrong_overshoot_fails_first_step_days :
    ¬ ∀ (p today : Date) (iv : Interval), IsDayUnit iv.unit → 0 < iv.count →
      InRange p → InRange today →
      toDays p + stepsOvershoot p iv today * dayStep iv ≤ toDays maxDate →
      (stepsOvershoot p iv today).toNat = 1 ∨
        before (iterateStep iv ((stepsOvershoot p iv today).toNat - 1) p) today = true := by
  intro h
  have := h ⟨2026, 11, 3⟩ ⟨2026, 12, 1⟩ ⟨1, .week⟩ (Or.inr rfl) (by decide) (by decide)
    (by decide) (by decide)
  revert this
  decide

theorem wrong_overshoot_fails_first_step_months :
    ¬ ∀ (p today : Date) (iv : Interval), IsMonthUnit iv.unit → 0 < iv.count →
      1 ≤ today.m ∧ today.m ≤ 12 →
      (stepsOvershoot p iv today).toNat = 1 ∨
        before (iterateStep iv ((stepsOvershoot p iv today).toNat - 1) p) today = true := by
  intro h
  have := h ⟨2026, 3, 31⟩ ⟨2026, 4, 30⟩ ⟨1, .month⟩ (Or.inl rfl) (by decide) (by decide)
  revert this
  decide

theorem wrong_independent_fails_gap :
    ¬ ∀ (s d today : Date) (iv : Interval) s' d',
      advanceIndependent ⟨some s, some d⟩ iv today = ⟨some s', some d'⟩ → InRange s' →
        toDays s' + max 0 (toDays d - toDays s) ≤ toDays maxDate →
        before d' s' = false ∧ toDays d' - toDays s' = max 0 (toDays d - toDays s) := by
  intro h
  have := h ⟨2026, 11, 30⟩ ⟨2026, 11, 20⟩ ⟨2026, 12, 1⟩ ⟨1, .week⟩
    ⟨2026, 12, 7⟩ ⟨2026, 12, 4⟩ (by decide) (by decide) (by decide)
  revert this
  decide

def placeSigned (dates : TaskDates) (placement : Date) : TaskDates :=
  match dates.sched, dates.due with
  | some sched, some due => ⟨some placement, some (addDays placement (toDays due - toDays sched))⟩
  | none, some _ => ⟨none, some placement⟩
  | _, none => ⟨some placement, none⟩

def advanceSigned (dates : TaskDates) (rule : Rule) (today : Date) : TaskDates :=
  placeSigned dates (newPlacement dates rule today)

theorem wrong_signed_gap_fails_gap :
    ¬ ∀ (s d today : Date) (rule : Rule) s' d',
      advanceSigned ⟨some s, some d⟩ rule today = ⟨some s', some d'⟩ → InRange s' →
        toDays s' + max 0 (toDays d - toDays s) ≤ toDays maxDate →
        before d' s' = false ∧ toDays d' - toDays s' = max 0 (toDays d - toDays s) := by
  intro h
  have := h ⟨2026, 11, 30⟩ ⟨2026, 11, 20⟩ ⟨2026, 12, 1⟩ (.every ⟨1, .week⟩)
    ⟨2026, 12, 7⟩ ⟨2026, 11, 27⟩ (by decide) (by decide) (by decide)
  revert this
  decide

def jumpDirectClamp (date : Date) (iv : Interval) (steps : Int) : Date :=
  let target := monthIndex date + steps * monthStep iv
  ⟨target / 12, target % 12 + 1, min date.d (daysInMonth target)⟩

theorem wrong_direct_clamp_fails_iterate :
    ¬ ∀ (p : Date) (iv : Interval) (k : Nat), IsMonthUnit iv.unit → InRange p →
      jumpDirectClamp p iv k = iterateStep iv k p := by
  intro h
  have := h ⟨2026, 1, 31⟩ ⟨1, .month⟩ 2 (Or.inl rfl) (by decide)
  revert this
  decide

def jumpWithBound (bound : Int) (date : Date) (iv : Interval) (steps : Int) : Date :=
  let step := monthStep iv
  let target := monthIndex date + steps * step
  ⟨target / 12, target % 12 + 1,
    min date.d (capScan (monthIndex date) step date.d 1 (min steps bound).toNat)⟩

set_option maxRecDepth 20000 in
theorem wrong_bound_48_fails_iterate :
    ¬ ∀ (p : Date) (iv : Interval) (k : Nat), IsMonthUnit iv.unit → InRange p →
      jumpWithBound 48 p iv k = iterateStep iv k p := by
  intro h
  have := h ⟨2304, 2, 29⟩ ⟨4, .year⟩ 51 (Or.inr rfl) (by decide)
  revert this
  decide

set_option maxRecDepth 20000 in
theorem real_bound_matches_iterate_there :
    jump ⟨2304, 2, 29⟩ ⟨4, .year⟩ 51 = ⟨2508, 2, 28⟩ ∧
      iterateStep ⟨4, .year⟩ 51 ⟨2304, 2, 29⟩ = ⟨2508, 2, 28⟩ := by
  decide

def ofDaysNoEraLastDay (z : Int) : Date :=
  let z' := z + 719468
  let era := z' / 146097
  let doe := z' - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524) / 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  ⟨if m ≤ 2 then y + 1 else y, m, d⟩

def toDaysNoShift (date : Date) : Int :=
  let y' := date.y
  let era := y' / 400
  let yoe := y' - era * 400
  let mp := (date.m + 9) % 12
  let doy := (153 * mp + 2) / 5 + date.d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

def nextDayJulian (date : Date) : Date :=
  let dim :=
    if date.m = 2 then (if date.y % 4 == 0 then 29 else 28)
    else if date.m = 4 ∨ date.m = 6 ∨ date.m = 9 ∨ date.m = 11 then 30
    else 31
  if date.d < dim then ⟨date.y, date.m, date.d + 1⟩
  else if date.m < 12 then ⟨date.y, date.m + 1, 1⟩
  else ⟨date.y + 1, 1, 1⟩

theorem wrong_ofDays_no_era_last_day_fails_round_trip :
    ¬ ∀ date : Date, InRange date → ofDaysNoEraLastDay (toDays date) = date := by
  intro h
  have := h ⟨2000, 2, 29⟩ (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_toDays_no_shift_fails_strict_mono :
    ¬ ∀ a b : Date, InRange a → InRange b → before a b = true →
      toDaysNoShift a < toDaysNoShift b := by
  intro h
  have := h ⟨2026, 2, 28⟩ ⟨2026, 3, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_nextDay_julian_fails_walk_step :
    ¬ ∀ z : Int, toDays minDate ≤ z → z < toDays maxDate →
      ofDays (z + 1) = nextDayJulian (ofDays z) := by
  intro h
  have := h (toDays ⟨1900, 2, 28⟩) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem witness_calendar_round_trip :
    (InRange minDate ∧ ofDays (toDays minDate) = minDate) ∧
      (InRange ⟨1900, 2, 28⟩ ∧ ofDays (toDays ⟨1900, 2, 28⟩) = ⟨1900, 2, 28⟩) ∧
      (InRange ⟨2000, 2, 29⟩ ∧ ofDays (toDays ⟨2000, 2, 29⟩) = ⟨2000, 2, 29⟩) ∧
      (InRange maxDate ∧ ofDays (toDays maxDate) = maxDate) := by
  decide +kernel

theorem witness_calendar_strict_mono :
    (InRange ⟨1900, 2, 28⟩ ∧ InRange ⟨1900, 3, 1⟩ ∧
        before ⟨1900, 2, 28⟩ ⟨1900, 3, 1⟩ = true ∧
        toDays ⟨1900, 2, 28⟩ < toDays ⟨1900, 3, 1⟩) ∧
      (InRange ⟨2000, 2, 28⟩ ∧ InRange ⟨2000, 2, 29⟩ ∧
        before ⟨2000, 2, 28⟩ ⟨2000, 2, 29⟩ = true ∧
        toDays ⟨2000, 2, 28⟩ < toDays ⟨2000, 2, 29⟩) ∧
      (InRange minDate ∧ InRange maxDate ∧
        before minDate maxDate = true ∧
        toDays minDate < toDays maxDate) := by
  decide +kernel

theorem witness_calendar_walk_step :
    (toDays minDate ≤ toDays ⟨1900, 2, 28⟩ ∧ toDays ⟨1900, 2, 28⟩ < toDays maxDate ∧
        ofDays (toDays ⟨1900, 2, 28⟩ + 1) = nextDay (ofDays (toDays ⟨1900, 2, 28⟩))) ∧
      (toDays minDate ≤ toDays ⟨2000, 2, 28⟩ ∧ toDays ⟨2000, 2, 28⟩ < toDays maxDate ∧
        ofDays (toDays ⟨2000, 2, 28⟩ + 1) = nextDay (ofDays (toDays ⟨2000, 2, 28⟩))) ∧
      (toDays minDate ≤ toDays ⟨2000, 2, 29⟩ ∧ toDays ⟨2000, 2, 29⟩ < toDays maxDate ∧
        ofDays (toDays ⟨2000, 2, 29⟩ + 1) = nextDay (ofDays (toDays ⟨2000, 2, 29⟩))) ∧
      (toDays minDate ≤ toDays ⟨2026, 12, 31⟩ ∧ toDays ⟨2026, 12, 31⟩ < toDays maxDate ∧
        ofDays (toDays ⟨2026, 12, 31⟩ + 1) = nextDay (ofDays (toDays ⟨2026, 12, 31⟩))) := by
  decide +kernel

end Anthology
