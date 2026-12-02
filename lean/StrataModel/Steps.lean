import StrataModel.Repeat

namespace Strata

def stepOnce (iv : Interval) (date : Date) : Date :=
  jump date iv 1

def iterateStep (iv : Interval) : Nat → Date → Date
  | 0, date => date
  | k + 1, date => stepOnce iv (iterateStep iv k date)

def prefixMin (start step cap : Int) : Nat → Int
  | 0 => cap
  | n + 1 => min (prefixMin start step cap n) (daysInMonth (start + ((n : Int) + 1) * step))

theorem daysInMonth_ge_28 (i : Int) : 28 ≤ daysInMonth i := by
  unfold daysInMonth
  dsimp only
  split
  · split <;> omega
  · split <;> omega

theorem isLeap_periodic (y t : Int) : isLeap (y + 400 * t) = isLeap y := by
  have h4 : (y + 400 * t) % 4 = y % 4 := by omega
  have h100 : (y + 400 * t) % 100 = y % 100 := by omega
  have h400 : (y + 400 * t) % 400 = y % 400 := by omega
  simp only [isLeap, h4, h100, h400]

theorem daysInMonth_periodic (x t : Int) : daysInMonth (x + 4800 * t) = daysInMonth x := by
  have hy : (x + 4800 * t) / 12 = x / 12 + 400 * t := by omega
  have hm : (x + 4800 * t) % 12 = x % 12 := by omega
  simp only [daysInMonth, hy, hm, isLeap_periodic]

theorem capScan_succ (start step c j : Int) (n : Nat) :
    capScan start step c j (n + 1) =
      min (capScan start step c j n) (daysInMonth (start + (j + n) * step)) := by
  induction n generalizing c j with
  | zero =>
    have h28 := daysInMonth_ge_28 (start + j * step)
    have e0 : j + ((0 : Nat) : Int) = j := by omega
    rw [e0]
    simp only [capScan]
    split <;> omega
  | succ n ih =>
    have h28 := daysInMonth_ge_28 (start + (j + ((n + 1 : Nat) : Int)) * step)
    by_cases hc : c > 28
    · have e : capScan start step c j (n + 1 + 1) =
          capScan start step (min c (daysInMonth (start + j * step))) (j + 1) (n + 1) := by
        simp only [capScan, hc, ite_true]
      have e2 : capScan start step c j (n + 1) =
          capScan start step (min c (daysInMonth (start + j * step))) (j + 1) n := by
        simp only [capScan, hc, ite_true]
      rw [e, e2, ih]
      have : j + 1 + (n : Int) = j + ((n + 1 : Nat) : Int) := by omega
      rw [this]
    · have e : capScan start step c j (n + 1 + 1) = c := by simp only [capScan, hc, ite_false]
      have e2 : capScan start step c j (n + 1) = c := by simp only [capScan, hc, ite_false]
      rw [e, e2]
      omega

theorem capScan_one (start step c : Int) (n : Nat) :
    capScan start step c 1 n = prefixMin start step c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [capScan_succ, ih, prefixMin]
    have : (1 : Int) + n = (n : Int) + 1 := by omega
    rw [this]

theorem prefixMin_le_cap (start step c : Int) (n : Nat) : prefixMin start step c n ≤ c := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => simp only [prefixMin]; omega

theorem prefixMin_ge (start step c : Int) (n : Nat) : min c 28 ≤ prefixMin start step c n := by
  induction n with
  | zero => simp only [prefixMin]; omega
  | succ n ih =>
    have := daysInMonth_ge_28 (start + ((n : Int) + 1) * step)
    simp only [prefixMin]
    omega

theorem prefixMin_le (start step c : Int) (n i : Nat) (hi : 1 ≤ i) (hin : i ≤ n) :
    prefixMin start step c n ≤ daysInMonth (start + (i : Int) * step) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [prefixMin]
    by_cases h : i ≤ n
    · have := ih h
      omega
    · have : i = n + 1 := by omega
      subst this
      have e : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [e]
      omega

theorem prefixMin_stable (start step c : Int) (n : Nat) (hn : clampPeriodMonths.toNat ≤ n) :
    prefixMin start step c (n + 1) = prefixMin start step c n := by
  have hp : clampPeriodMonths = 4800 := rfl
  rw [hp] at hn
  simp only [prefixMin]
  have hle := prefixMin_le start step c n (n + 1 - 4800) (by omega) (by omega)
  have e : start + ((n : Int) + 1) * step =
      start + (((n + 1 - 4800 : Nat) : Int)) * step + 4800 * step := by
    have : ((n : Int) + 1) = ((n + 1 - 4800 : Nat) : Int) + 4800 := by omega
    rw [this, Int.add_mul]
    omega
  rw [e, daysInMonth_periodic]
  omega

theorem prefixMin_cut (start step c : Int) (k : Nat) :
    prefixMin start step c (min k clampPeriodMonths.toNat) = prefixMin start step c k := by
  by_cases hk : k ≤ clampPeriodMonths.toNat
  · rw [Nat.min_eq_left hk]
  · rw [Nat.min_eq_right (by omega)]
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk' : k ≤ clampPeriodMonths.toNat
      · have : k = clampPeriodMonths.toNat := by
          have hp : clampPeriodMonths = 4800 := rfl
          rw [hp] at hk hk' ⊢
          omega
        subst this
        rw [prefixMin_stable _ _ _ _ (Nat.le_refl _)]
      · rw [ih hk', prefixMin_stable _ _ _ _ (by omega)]

theorem jump_month_form (date : Date) (iv : Interval) (k : Int) (hu : IsMonthUnit iv.unit) :
    jump date iv k =
      ⟨(monthIndex date + k * monthStep iv) / 12, (monthIndex date + k * monthStep iv) % 12 + 1,
        min date.d (clampCap date (monthStep iv) k)⟩ := by
  rcases hu with hu | hu <;> simp only [jump, hu, monthStep]

theorem clampCap_nat (date : Date) (step : Int) (k : Nat) :
    clampCap date step k = prefixMin (monthIndex date) step date.d k := by
  unfold clampCap
  have : (min (k : Int) clampPeriodMonths).toNat = min k clampPeriodMonths.toNat := by
    have hp : clampPeriodMonths = 4800 := rfl
    rw [hp]
    omega
  rw [this, capScan_one, prefixMin_cut]

theorem jump_month_nat (date : Date) (iv : Interval) (k : Nat) (hu : IsMonthUnit iv.unit) :
    jump date iv k =
      ⟨(monthIndex date + k * monthStep iv) / 12, (monthIndex date + k * monthStep iv) % 12 + 1,
        prefixMin (monthIndex date) (monthStep iv) date.d k⟩ := by
  rw [jump_month_form _ _ _ hu, clampCap_nat]
  have := prefixMin_le_cap (monthIndex date) (monthStep iv) date.d k
  simp only [Date.mk.injEq, true_and]
  omega

theorem monthIndex_mk (t d : Int) : monthIndex ⟨t / 12, t % 12 + 1, d⟩ = t := by
  simp only [monthIndex]
  omega

theorem iterate_month_form (p : Date) (iv : Interval) (hu : IsMonthUnit iv.unit)
    (hp : 1 ≤ p.m ∧ p.m ≤ 12) (k : Nat) :
    iterateStep iv k p =
      ⟨(monthIndex p + k * monthStep iv) / 12, (monthIndex p + k * monthStep iv) % 12 + 1,
        prefixMin (monthIndex p) (monthStep iv) p.d k⟩ := by
  induction k with
  | zero =>
    rcases p with ⟨y, m, d⟩
    have e0 : ((0 : Nat) : Int) = 0 := rfl
    simp only [iterateStep, prefixMin, monthIndex, e0, Int.zero_mul, Int.add_zero,
      Date.mk.injEq, and_true] at hp ⊢
    omega
  | succ k ih =>
    simp only [iterateStep, stepOnce]
    rw [ih]
    have h1 := jump_month_nat ⟨(monthIndex p + k * monthStep iv) / 12,
      (monthIndex p + k * monthStep iv) % 12 + 1,
      prefixMin (monthIndex p) (monthStep iv) p.d k⟩ iv 1 hu
    rw [show ((1 : Nat) : Int) = 1 from rfl] at h1
    rw [h1, monthIndex_mk]
    have hk1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    have hx : monthIndex p + (k : Int) * monthStep iv + 1 * monthStep iv =
        monthIndex p + ((k + 1 : Nat) : Int) * monthStep iv := by
      rw [hk1, Int.add_mul]
      omega
    have hx2 : monthIndex p + (k : Int) * monthStep iv + (((0 : Nat) : Int) + 1) * monthStep iv =
        monthIndex p + ((k : Int) + 1) * monthStep iv := by
      rw [Int.add_mul, Int.add_mul]
      omega
    rw [hx]
    simp only [Date.mk.injEq, true_and]
    simp only [prefixMin]
    rw [hx2]

theorem jump_month_eq_iterate (p : Date) (iv : Interval) (hu : IsMonthUnit iv.unit)
    (hp : 1 ≤ p.m ∧ p.m ≤ 12) (k : Nat) :
    jump p iv k = iterateStep iv k p := by
  rw [jump_month_nat _ _ _ hu, iterate_month_form _ _ hu hp]

theorem jump_month_in_range (p : Date) (iv : Interval) (hu : IsMonthUnit iv.unit)
    (hp : InRange p) (k : Nat) (hk : 1 ≤ k) (hc : 0 < iv.count)
    (hy : (jump p iv k).y ≤ 9999) : InRange (jump p iv k) := by
  obtain ⟨⟨hm1, hm2, hd1, hd2⟩, hy0, _⟩ := hp
  have hs := monthStep_pos iv hc
  have hge := prefixMin_ge (monthIndex p) (monthStep iv) p.d k
  have hle := prefixMin_le (monthIndex p) (monthStep iv) p.d k k hk (Nat.le_refl _)
  have hkpos : (0 : Int) ≤ (k : Int) * monthStep iv := Int.mul_nonneg (by omega) (by omega)
  have hmi : 0 ≤ monthIndex p := by simp only [monthIndex]; omega
  rw [jump_month_nat _ _ _ hu] at hy ⊢
  simp only at hy
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, hy⟩
  · simp only; omega
  · simp only; omega
  · simp only; omega
  · rw [monthIndex_mk]
    exact hle
  · simp only
    omega

theorem jump_day_eq_iterate (p : Date) (iv : Interval) (hu : IsDayUnit iv.unit)
    (hc : 0 < iv.count) (k : Nat) (hk : 1 ≤ k)
    (hlo : toDays minDate ≤ toDays p + dayStep iv)
    (hhi : toDays p + k * dayStep iv ≤ toDays maxDate) :
    jump p iv k = iterateStep iv k p := by
  have hs := dayStep_pos iv hc
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      rfl
    · have hkk : (k : Int) * dayStep iv ≤ ((k + 1 : Nat) : Int) * dayStep iv := by
        have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
        rw [this, Int.add_mul, Int.one_mul]
        omega
      have hk1 : 1 * dayStep iv ≤ (k : Int) * dayStep iv :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have ih' := ih (by omega) (by omega)
      simp only [iterateStep, stepOnce]
      rw [← ih', jump_day _ _ _ hu, jump_day _ _ _ hu, jump_day _ _ _ hu,
        toDays_ofDays_in_range _ ⟨by omega, by omega⟩]
      have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [this, Int.add_mul, Int.one_mul, Int.add_assoc]

end Strata
