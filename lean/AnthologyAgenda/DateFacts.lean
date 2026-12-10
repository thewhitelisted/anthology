import AnthologyModel.Invariants

namespace AnthologyAgenda

open Anthology

def IsALeapYear (leap : Int → Bool) : Prop :=
  ∀ year : Int, leap year = true ↔ ((year % 4 = 0 ∧ year % 100 ≠ 0) ∨ year % 400 = 0)

theorem isLeap_is_a_leap_year : IsALeapYear isLeap := isLeap_iff

def NumbersTheMonths (index : Date → Int) : Prop := ∀ t d : Int, index ⟨t / 12, t % 12 + 1, d⟩ = t

theorem monthIndex_numbers_the_months : NumbersTheMonths monthIndex := monthIndex_mk

def GivesTheLengthOfTheMonth (days : Int → Int) : Prop :=
  ∀ y m d : Int, 1 ≤ m ∧ m ≤ 12 → days (monthIndex ⟨y, m, d⟩) =
    if m = 2 then (if isLeap y then 29 else 28)
    else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

theorem daysInMonth_gives_the_length : GivesTheLengthOfTheMonth daysInMonth := daysInMonth_monthIndex

def ComparesYearMonthDay (earlier : Date → Date → Bool) : Prop :=
  ∀ a b : Date, earlier a b = true ↔
    (a.y < b.y ∨ (a.y = b.y ∧ (a.m < b.m ∨ (a.m = b.m ∧ a.d < b.d))))

theorem before_compares_year_month_day : ComparesYearMonthDay before := before_iff

def IsARealDate (valid : Date → Prop) : Prop :=
  ∀ y m d : Int, valid ⟨y, m, d⟩ ↔ 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧
    d ≤ if m = 2 then (if isLeap y then 29 else 28)
      else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

theorem valid_is_a_real_date : IsARealDate Date.Valid := by
  intro y m d
  unfold Date.Valid
  constructor
  · rintro ⟨a, b, c, e⟩
    exact ⟨a, b, c, by rwa [daysInMonth_monthIndex y m d ⟨a, b⟩] at e⟩
  · rintro ⟨a, b, c, e⟩
    exact ⟨a, b, c, by rwa [daysInMonth_monthIndex y m d ⟨a, b⟩]⟩

def IsTheLastDate (last : Date) : Prop :=
  InRange last ∧ ∀ date : Date, InRange date → before last date = false

theorem maxDate_is_the_last_date : IsTheLastDate maxDate := by
  refine ⟨by decide, fun date h => ?_⟩
  have days := (round_trip_of_in_range date h).2.2
  rw [Bool.eq_false_iff]
  intro later
  have := toDays_strict_mono maxDate date (by decide) h.1 later
  omega

def IsTheDayAfter (next : Date → Date) : Prop :=
  ∀ date : Date, date.Valid → (next date).Valid ∧ before date (next date) = true ∧
    ∀ other : Date, other.Valid → before date other = true → before other (next date) = false

theorem nextDay_is_the_day_after : IsTheDayAfter nextDay := by
  intro date valid
  refine ⟨nextDay_valid date valid, before_nextDay date, fun other ok later => ?_⟩
  rw [Bool.eq_false_iff]
  intro between
  have a := toDays_strict_mono date other valid ok later
  have b := toDays_strict_mono other (nextDay date) ok (nextDay_valid date valid) between
  rw [toDays_nextDay date valid] at b
  omega

def CountsDaysFrom1970 (days : Date → Int) : Prop :=
  days ⟨1970, 1, 1⟩ = 0 ∧ ∀ date : Date, date.Valid → days (nextDay date) = days date + 1

theorem toDays_counts_days : CountsDaysFrom1970 toDays := ⟨by decide, toDays_nextDay⟩

def ReadsTheDayNumberBack (date : Int → Date) : Prop :=
  ∀ x : Date, x.Valid → date (toDays x) = x

theorem ofDays_reads_the_day_number_back : ReadsTheDayNumberBack ofDays := ofDays_toDays

def AddsDays (add : Date → Int → Date) : Prop :=
  ∀ date : Date, date.Valid → add date 0 = date ∧
    ∀ n : Int, (add date n).Valid ∧ add date (n + 1) = nextDay (add date n)

theorem addDays_adds_days : AddsDays addDays := by
  intro date valid
  refine ⟨by simp [addDays, ofDays_toDays date valid], fun n => ⟨ofDays_valid _, ?_⟩⟩
  unfold addDays
  rw [← ofDays_succ, Int.add_assoc]

def DaysOfAUnit (days : TimeUnit → Int) : Prop := days .day = 1 ∧ days .week = 7

theorem daysPerUnit_days_of_a_unit : DaysOfAUnit daysPerUnit := ⟨rfl, rfl⟩

def MonthsOfAUnit (months : TimeUnit → Int) : Prop := months .month = 1 ∧ months .year = 12

theorem monthsPerUnit_months_of_a_unit : MonthsOfAUnit monthsPerUnit := ⟨rfl, rfl⟩

def IsMonthsLater (date : Date) (step : Int) (k : Nat) (to : Date) : Prop :=
  1 ≤ to.m ∧ to.m ≤ 12 ∧ monthIndex to = monthIndex date + k * step ∧
    (to.d = date.d ∨ ∃ i : Nat, 1 ≤ i ∧ i ≤ k ∧ to.d = daysInMonth (monthIndex date + i * step)) ∧
    to.d ≤ date.d ∧
    ∀ i : Nat, 1 ≤ i → i ≤ k → to.d ≤ daysInMonth (monthIndex date + i * step)

def StepsByTheUnit (jump : Date → Interval → Int → Date) : Prop :=
  ∀ (date : Date) (count : Int) (k : Nat),
    jump date ⟨count, .day⟩ k = addDays date (k * count) ∧
    jump date ⟨count, .week⟩ k = addDays date (k * (7 * count)) ∧
    IsMonthsLater date count k (jump date ⟨count, .month⟩ k) ∧
    IsMonthsLater date (12 * count) k (jump date ⟨count, .year⟩ k)

theorem prefixMin_attained (start step cap : Int) (n : Nat) : prefixMin start step cap n = cap ∨
    ∃ i : Nat, 1 ≤ i ∧ i ≤ n ∧ prefixMin start step cap n = daysInMonth (start + i * step) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    simp only [prefixMin]
    by_cases h : prefixMin start step cap n ≤ daysInMonth (start + ((n : Int) + 1) * step)
    · rw [Int.min_eq_left h]
      exact ih.imp id (fun ⟨i, one, le, eq⟩ => ⟨i, one, by omega, eq⟩)
    · rw [Int.min_eq_right (by omega)]
      exact Or.inr ⟨n + 1, by omega, by omega, rfl⟩

theorem jump_is_months_later (date : Date) (iv : Interval) (k : Nat) (hu : IsMonthUnit iv.unit) :
    IsMonthsLater date (monthStep iv) k (jump date iv k) := by
  obtain ⟨index, low, high⟩ := jump_month_index date iv k hu
  have day : (jump date iv k).d = prefixMin (monthIndex date) (monthStep iv) date.d k := by
    rw [jump_month_nat date iv k hu]
  refine ⟨low, high, index, ?_, ?_, fun i one le => ?_⟩
  · rw [day]; exact prefixMin_attained _ _ _ _
  · rw [day]; exact prefixMin_le_cap _ _ _ _
  · rw [day]; exact prefixMin_le _ _ _ _ _ one le

theorem jump_steps_by_the_unit : StepsByTheUnit jump := by
  intro date count k
  refine ⟨by simp [jump, daysPerUnit], ?_, ?_, ?_⟩
  · simp [jump, daysPerUnit, Int.mul_comm count 7]
  · have := jump_is_months_later date ⟨count, .month⟩ k (Or.inl rfl)
    rwa [show monthStep ⟨count, .month⟩ = count by simp [monthStep, monthsPerUnit]] at this
  · have := jump_is_months_later date ⟨count, .year⟩ k (Or.inr rfl)
    rwa [show monthStep ⟨count, .year⟩ = 12 * count by
      simp [monthStep, monthsPerUnit, Int.mul_comm]] at this

def CountsStepsToToday (steps : Date → Interval → Date → Int) : Prop :=
  ∀ (placed : Date) (iv : Interval) (today : Date), 0 < iv.count → placed.Valid → today.Valid →
    ∃ k : Nat, steps placed iv today = k ∧ 1 ≤ k ∧ before (jump placed iv k) today = false ∧
      ∀ j : Nat, 1 ≤ j → j < k → before (jump placed iv j) today = true

theorem stepsToReach_counts_steps : CountsStepsToToday stepsToReach := by
  intro placed iv today count _ valid
  have one := steps_at_least_one placed iv today count
  have nat : stepsToReach placed iv today = (stepsToReach placed iv today).toNat :=
    (Int.toNat_of_nonneg (by omega)).symm
  have months : 1 ≤ today.m ∧ today.m ≤ 12 := ⟨valid.1, valid.2.1⟩
  have back := ofDays_toDays today valid
  refine ⟨_, nat, by omega, ?_, fun j hj less => ?_⟩
  · rw [← nat]
    rcases unit_cases iv.unit with hu | hu
    · have reach := day_reaches_today placed iv today hu count
      rw [jump_day _ _ _ hu]
      by_cases same : toDays today = toDays placed + stepsToReach placed iv today * dayStep iv
      · rw [← same, back]; exact before_irrefl _
      · have later := ofDays_strict_mono_all (toDays today)
          (toDays placed + stepsToReach placed iv today * dayStep iv) (by omega)
        rw [back] at later
        exact before_asymm _ _ later
    · exact month_reaches_today placed iv today hu count months
  · rcases unit_cases iv.unit with hu | hu
    · have pos := dayStep_pos iv count
      rcases day_first_step placed iv today hu count with only | short
      · omega
      · have mul : (j : Int) * dayStep iv ≤ (stepsToReach placed iv today - 1) * dayStep iv :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        rw [jump_day _ _ _ hu]
        have := ofDays_strict_mono_all (toDays placed + j * dayStep iv) (toDays today) (by omega)
        rwa [back] at this
    · have pos := monthStep_pos iv count
      rcases month_first_step placed iv today hu count months with only | short
      · omega
      · by_cases last : (j : Int) = stepsToReach placed iv today - 1
        · rw [last]; exact short
        · obtain ⟨index, low, high⟩ := jump_month_index placed iv j hu
          obtain ⟨index', low', high'⟩ :=
            jump_month_index placed iv (stepsToReach placed iv today - 1) hu
          have le := index_le_of_before _ _ ⟨low', high'⟩ months short
          have mul : ((j : Int) + 1) * monthStep iv ≤
              (stepsToReach placed iv today - 1) * monthStep iv :=
            Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          rw [Int.add_mul, Int.one_mul] at mul
          exact before_of_index_lt _ _ ⟨low, high⟩ months (by omega)

def AdvancesByTheRule (advance : TaskDates → Rule → Date → TaskDates) : Prop :=
  ∀ (dates : TaskDates) (rule : Rule) (today : Date), ∃ placed : Date,
    (∀ iv, rule = .after iv → placed = jump today iv 1) ∧
    (∀ iv, rule = .every iv → dates.sched = none → dates.due = none → placed = jump today iv 1) ∧
    (∀ iv first, rule = .every iv →
      (dates.sched = some first ∨ dates.sched = none ∧ dates.due = some first) →
      placed = jump first iv (stepsToReach first iv today)) ∧
    (dates.due = none → advance dates rule today = ⟨some placed, none⟩) ∧
    (dates.sched = none → dates.due ≠ none → advance dates rule today = ⟨none, some placed⟩) ∧
    (∀ sched due, dates.sched = some sched → dates.due = some due → advance dates rule today =
      ⟨some placed, some (addDays placed (max 0 (toDays due - toDays sched)))⟩)

theorem advance_advances_by_the_rule : AdvancesByTheRule advance := by
  rintro ⟨sched, due⟩ rule today
  refine ⟨newPlacement ⟨sched, due⟩ rule today, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro iv rfl; rfl
  · rintro iv rfl rfl rfl; rfl
  · rintro iv first rfl (rfl | ⟨rfl, rfl⟩) <;> rfl
  · rintro rfl; cases sched <;> rfl
  · rintro rfl some_
    cases due with
    | none => exact absurd rfl some_
    | some due => rfl
  · rintro s d rfl rfl; rfl

end AnthologyAgenda
