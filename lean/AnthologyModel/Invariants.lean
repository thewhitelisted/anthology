import AnthologyModel.Steps

namespace Anthology

theorem every_day_first_iterate (dates : TaskDates) (iv : Interval) (today p : Date)
    (hu : IsDayUnit iv.unit) (hc : 0 < iv.count) (hp : dates.placement = some p)
    (hpr : InRange p) (ht : InRange today)
    (hhi : toDays p + stepsToReach p iv today * dayStep iv ≤ toDays maxDate) :
    let k := (stepsToReach p iv today).toNat
    1 ≤ k ∧
      (advance dates (.every iv) today).placement = some (iterateStep iv k p) ∧
      before (iterateStep iv k p) today = false ∧
      (k = 1 ∨ before (iterateStep iv (k - 1) p) today = true) := by
  intro k
  have hK := steps_at_least_one p iv today hc
  have hkK : (k : Int) = stepsToReach p iv today := Int.toNat_of_nonneg (by omega)
  have hs := dayStep_pos iv hc
  have rp := round_trip_of_in_range p hpr
  have heq : jump p iv (stepsToReach p iv today) = iterateStep iv k p := by
    rw [← hkK]
    exact jump_day_eq_iterate p iv hu hc k (by omega) (by omega) (by rw [hkK]; exact hhi)
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [advance_every_placement dates iv today p hp, heq]
  · rw [← heq, jump_day _ _ _ hu]
    exact not_before_of_days today _ ht (day_reaches_today p iv today hu hc) hhi
  · rcases day_first_step p iv today hu hc with h | h
    · left
      omega
    · by_cases h1 : k = 1
      · left
        exact h1
      · right
        have hk1 : ((k - 1 : Nat) : Int) = stepsToReach p iv today - 1 := by omega
        have hmul : 1 * dayStep iv ≤ (stepsToReach p iv today - 1) * dayStep iv :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have hle : (stepsToReach p iv today - 1) * dayStep iv ≤
            stepsToReach p iv today * dayStep iv := by
          rw [Int.sub_mul]
          omega
        have hj := jump_day_eq_iterate p iv hu hc (k - 1) (by omega) (by omega)
          (by rw [hk1]; omega)
        rw [← hj, jump_day _ _ _ hu, hk1]
        exact before_of_days today _ ht h (by omega)

theorem every_month_first_iterate (dates : TaskDates) (iv : Interval) (today p : Date)
    (hu : IsMonthUnit iv.unit) (hc : 0 < iv.count) (hp : dates.placement = some p)
    (hpm : 1 ≤ p.m ∧ p.m ≤ 12) (htm : 1 ≤ today.m ∧ today.m ≤ 12) :
    let k := (stepsToReach p iv today).toNat
    1 ≤ k ∧
      (advance dates (.every iv) today).placement = some (iterateStep iv k p) ∧
      before (iterateStep iv k p) today = false ∧
      (k = 1 ∨ before (iterateStep iv (k - 1) p) today = true) := by
  intro k
  have hK := steps_at_least_one p iv today hc
  have hkK : (k : Int) = stepsToReach p iv today := Int.toNat_of_nonneg (by omega)
  have heq : jump p iv (stepsToReach p iv today) = iterateStep iv k p := by
    rw [← hkK]
    exact jump_month_eq_iterate p iv hu hpm k
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [advance_every_placement dates iv today p hp, heq]
  · rw [← heq]
    exact month_reaches_today p iv today hu hc htm
  · rcases month_first_step p iv today hu hc htm with h | h
    · left
      omega
    · right
      have hk1 : ((k - 1 : Nat) : Int) = stepsToReach p iv today - 1 := by omega
      rw [← jump_month_eq_iterate p iv hu hpm (k - 1), hk1]
      exact h

theorem due_not_before_sched (dates : TaskDates) (rule : Rule) (today s d s' d' : Date)
    (hs : dates.sched = some s) (hd : dates.due = some d)
    (hr : advance dates rule today = ⟨some s', some d'⟩) (hs' : InRange s')
    (hhi : toDays s' + max 0 (toDays d - toDays s) ≤ toDays maxDate) :
    before d' s' = false ∧ toDays d' - toDays s' = max 0 (toDays d - toDays s) := by
  have hg := gap_clamped dates rule today s d hs hd
  rw [hg.1] at hr
  simp only [TaskDates.mk.injEq, Option.some.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  have r := round_trip_of_in_range _ hs'
  refine ⟨not_before_of_days _ _ hs' (by omega) hhi, ?_⟩
  simp only [addDays]
  rw [toDays_ofDays_in_range _ ⟨by omega, hhi⟩]
  omega

theorem every_day_invariant_calendar (dates : TaskDates) (iv : Interval) (today s d s' d' : Date)
    (hu : IsDayUnit iv.unit) (hc : 0 < iv.count)
    (hs : dates.sched = some s) (hd : dates.due = some d)
    (hsr : InRange s) (ht : InRange today)
    (hr : advance dates (.every iv) today = ⟨some s', some d'⟩)
    (hhi : toDays s + stepsToReach s iv today * dayStep iv + max 0 (toDays d - toDays s) ≤
      toDays maxDate) :
    before s' today = false ∧ before d' s' = false ∧
      toDays d' - toDays s' = max 0 (toDays d - toDays s) := by
  have hp : dates.placement = some s := by simp [TaskDates.placement, hs, Option.or]
  have hpl := advance_every_placement dates iv today s hp
  rw [hr] at hpl
  simp only [TaskDates.placement, Option.some_or, Option.some.injEq] at hpl
  have hs0 := dayStep_pos iv hc
  have hK := steps_at_least_one s iv today hc
  have hmul : 1 * dayStep iv ≤ stepsToReach s iv today * dayStep iv :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have rs := round_trip_of_in_range s hsr
  have hx : toDays minDate ≤ toDays s + stepsToReach s iv today * dayStep iv ∧
      toDays s + stepsToReach s iv today * dayStep iv ≤ toDays maxDate := ⟨by omega, by omega⟩
  have hsv : s' = ofDays (toDays s + stepsToReach s iv today * dayStep iv) := by
    rw [hpl, jump_day _ _ _ hu]
  have hin : InRange s' := by rw [hsv]; exact ofDays_in_range _ hx
  have hts : toDays s' = toDays s + stepsToReach s iv today * dayStep iv := by
    rw [hsv]; exact toDays_ofDays_in_range _ hx
  have hgap := due_not_before_sched dates (.every iv) today s d s' d' hs hd hr hin (by omega)
  refine ⟨?_, hgap⟩
  rw [hsv]
  exact not_before_of_days today _ ht (day_reaches_today s iv today hu hc) hx.2

theorem every_month_invariant_calendar (dates : TaskDates) (iv : Interval)
    (today s d s' d' : Date) (hu : IsMonthUnit iv.unit) (hc : 0 < iv.count)
    (hs : dates.sched = some s) (hd : dates.due = some d)
    (hsr : InRange s) (htm : 1 ≤ today.m ∧ today.m ≤ 12)
    (hr : advance dates (.every iv) today = ⟨some s', some d'⟩)
    (hy : s'.y ≤ 9999)
    (hhi : toDays s' + max 0 (toDays d - toDays s) ≤ toDays maxDate) :
    before s' today = false ∧ before d' s' = false ∧
      toDays d' - toDays s' = max 0 (toDays d - toDays s) := by
  have hp : dates.placement = some s := by simp [TaskDates.placement, hs, Option.or]
  have hpl := advance_every_placement dates iv today s hp
  rw [hr] at hpl
  simp only [TaskDates.placement, Option.some_or, Option.some.injEq] at hpl
  have hK := steps_at_least_one s iv today hc
  have hkK : (((stepsToReach s iv today).toNat : Nat) : Int) = stepsToReach s iv today :=
    Int.toNat_of_nonneg (by omega)
  have hin : InRange s' := by
    rw [hpl, ← hkK]
    rw [hpl, ← hkK] at hy
    exact jump_month_in_range s iv hu hsr _ (by omega) hc hy
  have hgap := due_not_before_sched dates (.every iv) today s d s' d' hs hd hr hin hhi
  refine ⟨?_, hgap⟩
  rw [hpl]
  exact month_reaches_today s iv today hu hc htm

theorem unit_cases (u : TimeUnit) : IsDayUnit u ∨ IsMonthUnit u := by
  cases u
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem after_invariant_calendar (dates : TaskDates) (iv : Interval) (today s d s' d' : Date)
    (hc : 0 < iv.count) (hs : dates.sched = some s) (hd : dates.due = some d)
    (ht : InRange today) (hr : advance dates (.after iv) today = ⟨some s', some d'⟩)
    (hday : IsDayUnit iv.unit → toDays today + dayStep iv ≤ toDays maxDate)
    (hmon : IsMonthUnit iv.unit → s'.y ≤ 9999)
    (hhi : toDays s' + max 0 (toDays d - toDays s) ≤ toDays maxDate) :
    s' = iterateStep iv 1 today ∧ before s' today = false ∧ before d' s' = false ∧
      toDays d' - toDays s' = max 0 (toDays d - toDays s) := by
  have hpl := after_takes_one_step dates iv today
  rw [hr] at hpl
  simp only [TaskDates.placement, Option.some_or, Option.some.injEq] at hpl
  have rt := round_trip_of_in_range today ht
  have hreach := after_reaches_today iv today hc ⟨ht.1.1, ht.1.2.1⟩
  have hboth : InRange s' ∧ before s' today = false := by
    rcases unit_cases iv.unit with hu | hu
    · have hs0 := dayStep_pos iv hc
      have hle := hday hu
      rw [hpl, (hreach.1 hu).1]
      exact ⟨ofDays_in_range _ ⟨by omega, hle⟩,
        not_before_of_days today _ ht (by omega) hle⟩
    · have hy := hmon hu
      rw [hpl] at hy ⊢
      exact ⟨jump_month_in_range today iv hu ht 1 (Nat.le_refl _) hc hy, hreach.2 hu⟩
  have hgap := due_not_before_sched dates (.after iv) today s d s' d' hs hd hr hboth.1 hhi
  exact ⟨by rw [hpl]; rfl, hboth.2, hgap⟩

end Anthology
