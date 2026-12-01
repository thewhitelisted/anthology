import StrataModel.Calendar

namespace Strata

inductive TimeUnit where
  | day
  | week
  | month
  | year
deriving DecidableEq, Repr

structure Interval where
  count : Int
  unit : TimeUnit
deriving DecidableEq, Repr

inductive Rule where
  | every (iv : Interval)
  | after (iv : Interval)
deriving DecidableEq, Repr

structure TaskDates where
  sched : Option Date
  due : Option Date
deriving DecidableEq, Repr

def TaskDates.placement (dates : TaskDates) : Option Date :=
  dates.sched.or dates.due

def clampPeriodMonths : Int := 4800

def daysPerUnit : TimeUnit → Int
  | .week => 7
  | _ => 1

def monthsPerUnit : TimeUnit → Int
  | .year => 12
  | _ => 1

def capScan (start step cap j : Int) : Nat → Int
  | 0 => cap
  | fuel + 1 =>
    if cap > 28 then capScan start step (min cap (daysInMonth (start + j * step))) (j + 1) fuel
    else cap

def clampCap (date : Date) (step steps : Int) : Int :=
  capScan (monthIndex date) step date.d 1 (min steps clampPeriodMonths).toNat

def jump (date : Date) (iv : Interval) (steps : Int) : Date :=
  match iv.unit with
  | .day | .week => addDays date (steps * (iv.count * daysPerUnit iv.unit))
  | .month | .year =>
    let step := iv.count * monthsPerUnit iv.unit
    let target := monthIndex date + steps * step
    ⟨target / 12, target % 12 + 1, min date.d (clampCap date step steps)⟩

def atLeastOneCeil (behind step : Int) : Int :=
  if behind ≤ 0 then 1 else (behind + step - 1) / step

def stepsToReach (placement : Date) (iv : Interval) (today : Date) : Int :=
  match iv.unit with
  | .day | .week =>
    atLeastOneCeil (toDays today - toDays placement) (iv.count * daysPerUnit iv.unit)
  | .month | .year =>
    let step := iv.count * monthsPerUnit iv.unit
    let steps := atLeastOneCeil (monthIndex today - monthIndex placement) step
    if before (jump placement iv steps) today then steps + 1 else steps

def fromCompletion (dates : TaskDates) (iv : Interval) (completed : Date) : TaskDates :=
  let placement := jump completed iv 1
  match dates.sched, dates.due with
  | some sched, some due => ⟨some placement, some (addDays placement (toDays due - toDays sched))⟩
  | none, some _ => ⟨none, some placement⟩
  | _, none => ⟨some placement, none⟩

def advance (dates : TaskDates) (rule : Rule) (today : Date) : TaskDates :=
  match rule, dates.placement with
  | .every iv, some placement =>
    let steps := stepsToReach placement iv today
    ⟨dates.sched.map (jump · iv steps), dates.due.map (jump · iv steps)⟩
  | .every iv, none => fromCompletion dates iv today
  | .after iv, _ => fromCompletion dates iv today

def IsDayUnit (u : TimeUnit) : Prop := u = .day ∨ u = .week

def IsMonthUnit (u : TimeUnit) : Prop := u = .month ∨ u = .year

def dayStep (iv : Interval) : Int := iv.count * daysPerUnit iv.unit

def monthStep (iv : Interval) : Int := iv.count * monthsPerUnit iv.unit

theorem dayStep_pos (iv : Interval) (hc : 0 < iv.count) : 0 < dayStep iv := by
  unfold dayStep daysPerUnit
  split <;> omega

theorem monthStep_pos (iv : Interval) (hc : 0 < iv.count) : 0 < monthStep iv := by
  unfold monthStep monthsPerUnit
  split <;> omega

theorem ceil_facts (behind step : Int) (hs : 0 < step) :
    1 ≤ atLeastOneCeil behind step ∧
      behind ≤ atLeastOneCeil behind step * step ∧
      (atLeastOneCeil behind step = 1 ∨ (atLeastOneCeil behind step - 1) * step < behind) := by
  unfold atLeastOneCeil
  split
  · omega
  · rename_i hb
    have hq := Int.mul_ediv_add_emod (behind + step - 1) step
    have hr0 := Int.emod_nonneg (behind + step - 1) (b := step) (by omega)
    have hr1 := Int.emod_lt_of_pos (behind + step - 1) hs
    generalize (behind + step - 1) / step = q at *
    generalize (behind + step - 1) % step = r at *
    rw [Int.mul_comm] at hq
    have hq1 : 1 ≤ q := by
      by_cases h : q < 1
      · have : q * step ≤ 0 * step := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      · omega
    rw [Int.sub_mul]
    omega

theorem advance_every_placement (dates : TaskDates) (iv : Interval) (today p : Date)
    (hp : dates.placement = some p) :
    (advance dates (.every iv) today).placement = some (jump p iv (stepsToReach p iv today)) := by
  unfold advance
  rw [hp]
  simp only [TaskDates.placement] at hp ⊢
  cases hs : dates.sched <;> cases hd : dates.due <;> simp_all [Option.or]

theorem advance_every_shifts_both (dates : TaskDates) (iv : Interval) (today p : Date)
    (hp : dates.placement = some p) :
    advance dates (.every iv) today =
      ⟨dates.sched.map (jump · iv (stepsToReach p iv today)),
       dates.due.map (jump · iv (stepsToReach p iv today))⟩ := by
  unfold advance
  rw [hp]

theorem steps_at_least_one (p : Date) (iv : Interval) (today : Date) (hc : 0 < iv.count) :
    1 ≤ stepsToReach p iv today := by
  have hd := (ceil_facts (toDays today - toDays p) _ (dayStep_pos iv hc)).1
  have hm := (ceil_facts (monthIndex today - monthIndex p) _ (monthStep_pos iv hc)).1
  simp only [dayStep, monthStep] at hd hm
  unfold stepsToReach
  split
  · exact hd
  · exact hd
  · dsimp only
    split <;> omega
  · dsimp only
    split <;> omega

theorem jump_day (date : Date) (iv : Interval) (k : Int) (hu : IsDayUnit iv.unit) :
    jump date iv k = ofDays (toDays date + k * dayStep iv) := by
  rcases hu with hu | hu <;> simp [jump, hu, addDays, dayStep]

theorem jump_month_index (date : Date) (iv : Interval) (k : Int) (hu : IsMonthUnit iv.unit) :
    monthIndex (jump date iv k) = monthIndex date + k * monthStep iv ∧
      1 ≤ (jump date iv k).m ∧ (jump date iv k).m ≤ 12 := by
  rcases hu with hu | hu <;>
    (simp only [jump, hu, monthStep, monthIndex]; omega)

theorem day_reaches_today (p : Date) (iv : Interval) (today : Date)
    (hu : IsDayUnit iv.unit) (hc : 0 < iv.count) :
    toDays today ≤ toDays p + stepsToReach p iv today * dayStep iv := by
  have hk : stepsToReach p iv today = atLeastOneCeil (toDays today - toDays p) (dayStep iv) := by
    rcases hu with hu | hu <;> simp [stepsToReach, hu, dayStep]
  have := (ceil_facts (toDays today - toDays p) _ (dayStep_pos iv hc)).2.1
  rw [hk]
  omega

theorem day_first_step (p : Date) (iv : Interval) (today : Date)
    (hu : IsDayUnit iv.unit) (hc : 0 < iv.count) :
    stepsToReach p iv today = 1 ∨
      toDays p + (stepsToReach p iv today - 1) * dayStep iv < toDays today := by
  have hk : stepsToReach p iv today = atLeastOneCeil (toDays today - toDays p) (dayStep iv) := by
    rcases hu with hu | hu <;> simp [stepsToReach, hu, dayStep]
  have := (ceil_facts (toDays today - toDays p) _ (dayStep_pos iv hc)).2.2
  rw [hk]
  omega

theorem month_steps_cases (p : Date) (iv : Interval) (today : Date) (hu : IsMonthUnit iv.unit) :
    let k0 := atLeastOneCeil (monthIndex today - monthIndex p) (monthStep iv)
    (before (jump p iv k0) today = true ∧ stepsToReach p iv today = k0 + 1) ∨
      (before (jump p iv k0) today = false ∧ stepsToReach p iv today = k0) := by
  intro k0
  have hk : stepsToReach p iv today =
      if before (jump p iv k0) today then k0 + 1 else k0 := by
    rcases hu with hu | hu <;> simp [stepsToReach, hu, k0, monthStep]
  cases hb : before (jump p iv k0) today <;> simp_all

theorem month_reaches_today (p : Date) (iv : Interval) (today : Date)
    (hu : IsMonthUnit iv.unit) (hc : 0 < iv.count) (ht : 1 ≤ today.m ∧ today.m ≤ 12) :
    before (jump p iv (stepsToReach p iv today)) today = false := by
  have hs := monthStep_pos iv hc
  have hceil := ceil_facts (monthIndex today - monthIndex p) _ hs
  rcases month_steps_cases p iv today hu with ⟨hb, hk⟩ | ⟨hb, hk⟩
  · rw [hk]
    generalize hk0 : atLeastOneCeil (monthIndex today - monthIndex p) (monthStep iv) = k0 at *
    have h0 := jump_month_index p iv k0 hu
    have h1 := jump_month_index p iv (k0 + 1) hu
    have hle := index_le_of_before _ _ ⟨h0.2.1, h0.2.2⟩ ht hb
    apply not_before_of_index_gt _ _ ⟨h1.2.1, h1.2.2⟩ ht
    rw [h1.1, Int.add_mul, Int.one_mul]
    omega
  · rw [hk]
    exact hb

theorem month_first_step (p : Date) (iv : Interval) (today : Date)
    (hu : IsMonthUnit iv.unit) (hc : 0 < iv.count) (ht : 1 ≤ today.m ∧ today.m ≤ 12) :
    stepsToReach p iv today = 1 ∨
      before (jump p iv (stepsToReach p iv today - 1)) today = true := by
  have hs := monthStep_pos iv hc
  have hceil := ceil_facts (monthIndex today - monthIndex p) _ hs
  rcases month_steps_cases p iv today hu with ⟨hb, hk⟩ | ⟨hb, hk⟩
  · right
    rw [hk]
    simpa using hb
  · rw [hk]
    generalize hk0 : atLeastOneCeil (monthIndex today - monthIndex p) (monthStep iv) = k0 at *
    rcases hceil.2.2 with h1 | h1
    · left
      exact h1
    · right
      have hj := jump_month_index p iv (k0 - 1) hu
      apply before_of_index_lt _ _ ⟨hj.2.1, hj.2.2⟩ ht
      rw [hj.1]
      omega

theorem day_gap_preserved (dates : TaskDates) (iv : Interval) (today s d : Date)
    (hu : IsDayUnit iv.unit) (hs : dates.sched = some s) (hd : dates.due = some d) :
    let k := stepsToReach s iv today
    advance dates (.every iv) today =
        ⟨some (ofDays (toDays s + k * dayStep iv)), some (ofDays (toDays d + k * dayStep iv))⟩ ∧
      (toDays d + k * dayStep iv) - (toDays s + k * dayStep iv) = toDays d - toDays s := by
  intro k
  have hp : dates.placement = some s := by simp [TaskDates.placement, hs, Option.or]
  refine ⟨?_, by omega⟩
  rw [advance_every_shifts_both dates iv today s hp, hs, hd]
  simp [jump_day _ _ _ hu, k]

theorem month_gap_in_months_preserved (dates : TaskDates) (iv : Interval) (today s d : Date)
    (hu : IsMonthUnit iv.unit) (hs : dates.sched = some s) (hd : dates.due = some d)
    (s' d' : Date) (hr : advance dates (.every iv) today = ⟨some s', some d'⟩) :
    monthIndex d' - monthIndex s' = monthIndex d - monthIndex s ∧
      s'.d ≤ s.d ∧ d'.d ≤ d.d := by
  have hp : dates.placement = some s := by simp [TaskDates.placement, hs, Option.or]
  rw [advance_every_shifts_both dates iv today s hp, hs, hd] at hr
  simp only [Option.map_some, TaskDates.mk.injEq, Option.some.injEq] at hr
  rcases hr with ⟨rfl, rfl⟩
  have h1 := jump_month_index s iv (stepsToReach s iv today) hu
  have h2 := jump_month_index d iv (stepsToReach s iv today) hu
  refine ⟨by omega, ?_, ?_⟩ <;>
    rcases hu with hu | hu <;> simp only [jump, hu] <;> exact Int.min_le_left _ _

theorem month_day_gap_not_preserved :
    advance ⟨some ⟨2026, 1, 30⟩, some ⟨2026, 1, 31⟩⟩ (.every ⟨1, .month⟩) ⟨2026, 1, 30⟩ =
      ⟨some ⟨2026, 2, 28⟩, some ⟨2026, 2, 28⟩⟩ := by
  decide

theorem after_takes_one_step (dates : TaskDates) (iv : Interval) (today : Date) :
    (advance dates (.after iv) today).placement = some (jump today iv 1) := by
  unfold advance fromCompletion
  cases dates.sched <;> cases dates.due <;> simp [TaskDates.placement, Option.or]

theorem after_reaches_today (iv : Interval) (today : Date) (hc : 0 < iv.count)
    (ht : 1 ≤ today.m ∧ today.m ≤ 12) :
    (IsDayUnit iv.unit → jump today iv 1 = ofDays (toDays today + dayStep iv) ∧
        toDays today < toDays today + dayStep iv) ∧
      (IsMonthUnit iv.unit → before (jump today iv 1) today = false) := by
  refine ⟨fun hu => ⟨by rw [jump_day _ _ _ hu, Int.one_mul], by have := dayStep_pos iv hc; omega⟩,
    fun hu => ?_⟩
  have hj := jump_month_index today iv 1 hu
  have := monthStep_pos iv hc
  apply not_before_of_index_gt _ _ ⟨hj.2.1, hj.2.2⟩ ht
  omega

theorem after_gap_preserved (dates : TaskDates) (iv : Interval) (today s d : Date)
    (hs : dates.sched = some s) (hd : dates.due = some d) :
    advance dates (.after iv) today =
      ⟨some (jump today iv 1), some (addDays (jump today iv 1) (toDays d - toDays s))⟩ := by
  simp [advance, fromCompletion, hs, hd]

theorem every_without_dates (dates : TaskDates) (iv : Interval) (today : Date)
    (hs : dates.sched = none) (hd : dates.due = none) :
    advance dates (.every iv) today = ⟨some (jump today iv 1), none⟩ := by
  simp [advance, fromCompletion, TaskDates.placement, hs, hd, Option.or]

end Strata
