import StrataModel.Invariants
import StrataModel.Agenda

namespace Strata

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

def agendaOverlap (tasks : List Task) (today : Date) : Agenda :=
  let at_ (i : Nat) : Task := tasks.getD i ⟨.done, none, none⟩
  let placedByToday (t : Task) : Bool :=
    decide (t.state = .open_) && (match t.placement with
      | some p => !before today p
      | none => false)
  { agenda tasks today with
    today := ((List.range tasks.length).filter (fun i => placedByToday (at_ i))).map
      (fun i => (i, daysAgoOf (at_ i) today)) }

theorem wrong_overlap_fails_partition :
    ¬ ∀ (tasks : List Task) (today : Date) (i : Nat) (h : i < tasks.length),
      sectionCount (agendaOverlap tasks today) i = if tasks[i].state = .open_ then 1 else 0 := by
  intro h
  have := h [⟨.open_, none, some ⟨2026, 11, 30⟩⟩] ⟨2026, 12, 1⟩ 0 (by decide)
  revert this
  decide

def classifyLenient (task : Task) (today : Date) : Option Section :=
  if task.state ≠ .open_ then none
  else if (task.due.map (fun due => !before today due)).getD false then some .overdue
  else classify task today

def overdueLenient (tasks : List Task) (today : Date) : List Nat :=
  (List.range tasks.length).filter
    (fun i => isOverdue (classifyLenient (tasks.getD i ⟨.done, none, none⟩) today))

theorem wrong_lenient_fails_overdue_iff :
    ¬ ∀ (tasks : List Task) (today : Date) (i : Nat),
      i ∈ overdueLenient tasks today ↔
        ∃ h : i < tasks.length, tasks[i].state = .open_ ∧
          ∃ due, tasks[i].due = some due ∧ before due today = true := by
  intro h
  have := (h [⟨.open_, none, some ⟨2026, 12, 1⟩⟩] ⟨2026, 12, 1⟩ 0).1 (by decide)
  obtain ⟨_, _, due, hd, hb⟩ := this
  simp only [List.getElem_cons_zero, Option.some.injEq] at hd
  subst hd
  revert hb
  decide

end Strata
