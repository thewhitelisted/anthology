namespace Strata

structure Date where
  y : Int
  m : Int
  d : Int
deriving DecidableEq, Repr

def isLeap (year : Int) : Bool :=
  (year % 4 == 0 && year % 100 != 0) || year % 400 == 0

def daysInMonth (index : Int) : Int :=
  let year := index / 12
  let month := index % 12 + 1
  if month = 2 then (if isLeap year then 29 else 28)
  else if month = 4 ∨ month = 6 ∨ month = 9 ∨ month = 11 then 30
  else 31

def monthIndex (date : Date) : Int :=
  date.y * 12 + date.m - 1

def Date.Valid (date : Date) : Prop :=
  1 ≤ date.m ∧ date.m ≤ 12 ∧ 1 ≤ date.d ∧ date.d ≤ daysInMonth (monthIndex date)

def InRange (date : Date) : Prop :=
  date.Valid ∧ 0 ≤ date.y ∧ date.y ≤ 9999

instance (date : Date) : Decidable (InRange date) := by
  unfold InRange Date.Valid
  infer_instance

def before (a b : Date) : Bool :=
  decide (a.y < b.y ∨ (a.y = b.y ∧ (a.m < b.m ∨ (a.m = b.m ∧ a.d < b.d))))

def toDays (date : Date) : Int :=
  let y' := if date.m ≤ 2 then date.y - 1 else date.y
  let era := y' / 400
  let yoe := y' - era * 400
  let mp := (date.m + 9) % 12
  let doy := (153 * mp + 2) / 5 + date.d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

def ofDays (z : Int) : Date :=
  let z' := z + 719468
  let era := z' / 146097
  let doe := z' - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  ⟨if m ≤ 2 then y + 1 else y, m, d⟩

def addDays (date : Date) (n : Int) : Date :=
  ofDays (toDays date + n)

def nextDay (date : Date) : Date :=
  if date.d < daysInMonth (monthIndex date) then ⟨date.y, date.m, date.d + 1⟩
  else if date.m < 12 then ⟨date.y, date.m + 1, 1⟩
  else ⟨date.y + 1, 1, 1⟩

def calendarWalk (z : Int) : Nat → Bool
  | 0 => true
  | n + 1 =>
    let date := ofDays z
    if toDays date = z ∧ ofDays (z + 1) = nextDay date ∧ InRange date then calendarWalk (z + 1) n
    else false

def minDate : Date := ⟨0, 1, 1⟩

def maxDate : Date := ⟨9999, 12, 31⟩

theorem bounded_calendar_walk :
    ofDays (toDays minDate) = minDate ∧
      calendarWalk (toDays minDate) (toDays maxDate - toDays minDate + 1).toNat = true := by
  native_decide

theorem calendarWalk_sound (z : Int) (n : Nat) (h : calendarWalk z n = true) :
    ∀ i : Nat, i < n → toDays (ofDays (z + i)) = z + i := by
  induction n generalizing z with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    unfold calendarWalk at h
    dsimp only at h
    split at h
    · rename_i hc
      cases i with
      | zero => simpa using hc.1
      | succ j =>
        have := ih (z + 1) h j (by omega)
        have he : z + ((j + 1 : Nat) : Int) = z + 1 + (j : Int) := by omega
        rw [he]
        exact this
    · cases h

theorem calendarWalk_in_range (z : Int) (n : Nat) (h : calendarWalk z n = true) :
    ∀ i : Nat, i < n → InRange (ofDays (z + i)) := by
  induction n generalizing z with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    unfold calendarWalk at h
    dsimp only at h
    split at h
    · rename_i hc
      cases i with
      | zero => simpa using hc.2.2
      | succ j =>
        have := ih (z + 1) h j (by omega)
        have he : z + ((j + 1 : Nat) : Int) = z + 1 + (j : Int) := by omega
        rw [he]
        exact this
    · cases h

theorem ofDays_in_range (z : Int) (h : toDays minDate ≤ z ∧ z ≤ toDays maxDate) :
    InRange (ofDays z) := by
  have hw := calendarWalk_in_range _ _ bounded_calendar_walk.2 (z - toDays minDate).toNat (by omega)
  have he : toDays minDate + ((z - toDays minDate).toNat : Int) = z := by omega
  rw [he] at hw
  exact hw

theorem toDays_ofDays_in_range (z : Int) (h : toDays minDate ≤ z ∧ z ≤ toDays maxDate) :
    toDays (ofDays z) = z := by
  have hw := calendarWalk_sound _ _ bounded_calendar_walk.2 (z - toDays minDate).toNat (by omega)
  have he : toDays minDate + ((z - toDays minDate).toNat : Int) = z := by omega
  rw [he] at hw
  exact hw

theorem monthIndex_of_index (t : Int) :
    monthIndex ⟨t / 12, t % 12 + 1, 0⟩ = t := by
  simp only [monthIndex]
  omega

theorem before_iff (a b : Date) :
    before a b = true ↔ (a.y < b.y ∨ (a.y = b.y ∧ (a.m < b.m ∨ (a.m = b.m ∧ a.d < b.d)))) := by
  simp [before]

theorem before_of_index_lt (a b : Date) (ha : 1 ≤ a.m ∧ a.m ≤ 12) (hb : 1 ≤ b.m ∧ b.m ≤ 12)
    (h : monthIndex a < monthIndex b) : before a b = true := by
  rw [before_iff]
  simp only [monthIndex] at h
  omega

theorem not_before_of_index_gt (a b : Date) (ha : 1 ≤ a.m ∧ a.m ≤ 12) (hb : 1 ≤ b.m ∧ b.m ≤ 12)
    (h : monthIndex b < monthIndex a) : before a b = false := by
  have hn : ¬ (before a b = true) := by
    rw [before_iff]
    simp only [monthIndex] at h
    omega
  simpa using hn

theorem index_le_of_before (a b : Date) (ha : 1 ≤ a.m ∧ a.m ≤ 12) (hb : 1 ≤ b.m ∧ b.m ≤ 12)
    (h : before a b = true) : monthIndex a ≤ monthIndex b := by
  rw [before_iff] at h
  simp only [monthIndex]
  omega

theorem calendarWalk_next (z : Int) (n : Nat) (h : calendarWalk z n = true) :
    ∀ i : Nat, i < n → ofDays (z + i + 1) = nextDay (ofDays (z + i)) := by
  induction n generalizing z with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    unfold calendarWalk at h
    dsimp only at h
    split at h
    · rename_i hc
      cases i with
      | zero => simpa using hc.2.1
      | succ j =>
        have := ih (z + 1) h j (by omega)
        have he : z + ((j + 1 : Nat) : Int) = z + 1 + (j : Int) := by omega
        rw [he]
        exact this
    · cases h

theorem before_nextDay (a : Date) : before a (nextDay a) = true := by
  rw [before_iff]
  unfold nextDay
  split
  · exact Or.inr ⟨rfl, Or.inr ⟨rfl, show a.d < a.d + 1 by omega⟩⟩
  · split
    · exact Or.inr ⟨rfl, Or.inl (show a.m < a.m + 1 by omega)⟩
    · exact Or.inl (show a.y < a.y + 1 by omega)

theorem before_trans (a b c : Date) (hab : before a b = true) (hbc : before b c = true) :
    before a c = true := by
  rw [before_iff] at *
  omega

theorem before_irrefl (a : Date) : before a a = false := by
  have : ¬ before a a = true := by rw [before_iff]; omega
  simpa using this

theorem before_asymm (a b : Date) (h : before a b = true) : before b a = false := by
  have : ¬ before b a = true := by rw [before_iff] at *; omega
  simpa using this

def dayCount : Nat := (toDays maxDate - toDays minDate + 1).toNat

theorem dayCount_eq : (dayCount : Int) = toDays maxDate - toDays minDate + 1 := by
  unfold dayCount
  have : 0 ≤ toDays maxDate - toDays minDate + 1 := by decide
  omega

theorem ofDays_strict_mono_walk (i j : Nat) (hij : i < j) (hj : j ≤ dayCount) :
    before (ofDays (toDays minDate + i)) (ofDays (toDays minDate + j)) = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep := calendarWalk_next _ _ bounded_calendar_walk.2 j (by unfold dayCount at hj; omega)
    have he : toDays minDate + ((j + 1 : Nat) : Int) = toDays minDate + (j : Int) + 1 := by omega
    rw [he, hstep]
    by_cases hlt : i < j
    · exact before_trans _ _ _ (ih hlt (by omega)) (before_nextDay _)
    · have : i = j := by omega
      subst this
      exact before_nextDay _

theorem in_range_index (z : Int) (h : toDays minDate ≤ z ∧ z ≤ toDays maxDate) :
    toDays minDate + ((z - toDays minDate).toNat : Int) = z ∧
      (z - toDays minDate).toNat < dayCount := by
  have := dayCount_eq
  omega

theorem ofDays_strict_mono (z1 z2 : Int) (h1 : toDays minDate ≤ z1) (h12 : z1 < z2)
    (h2 : z2 ≤ toDays maxDate) : before (ofDays z1) (ofDays z2) = true := by
  have a := in_range_index z1 ⟨h1, by omega⟩
  have b := in_range_index z2 ⟨by omega, h2⟩
  have := ofDays_strict_mono_walk (z1 - toDays minDate).toNat (z2 - toDays minDate).toNat
    (by omega) (by omega)
  rw [a.1, b.1] at this
  exact this

theorem ofDays_mono (z1 z2 : Int) (h1 : toDays minDate ≤ z1) (h12 : z1 ≤ z2)
    (h2 : z2 ≤ toDays maxDate) : before (ofDays z2) (ofDays z1) = false := by
  by_cases he : z1 = z2
  · rw [he]
    exact before_irrefl _
  · exact before_asymm _ _ (ofDays_strict_mono z1 z2 h1 (by omega) h2)

def dateRoundTrips (y m d : Nat) : Bool :=
  let date : Date := ⟨y, m + 1, d + 1⟩
  !decide (date.d ≤ daysInMonth (monthIndex date)) ||
    decide (ofDays (toDays date) = date ∧ toDays minDate ≤ toDays date ∧
      toDays date ≤ toDays maxDate)

theorem bounded_every_date_round_trips :
    (List.range 10000).all (fun y => (List.range 12).all (fun m =>
      (List.range 31).all (fun d => dateRoundTrips y m d))) = true := by
  native_decide

theorem daysInMonth_le_31 (i : Int) : daysInMonth i ≤ 31 := by
  unfold daysInMonth
  dsimp only
  split
  · split <;> omega
  · split <;> omega

theorem round_trip_of_in_range (date : Date) (h : InRange date) :
    ofDays (toDays date) = date ∧ toDays minDate ≤ toDays date ∧ toDays date ≤ toDays maxDate := by
  rcases date with ⟨y, m, d⟩
  obtain ⟨⟨hm1, hm2, hd1, hd2⟩, hy1, hy2⟩ := h
  simp only at hm1 hm2 hd1 hd2 hy1 hy2
  have hdim := daysInMonth_le_31 (monthIndex ⟨y, m, d⟩)
  obtain ⟨yn, rfl⟩ : ∃ n : Nat, y = n := ⟨y.toNat, by omega⟩
  obtain ⟨mn, rfl⟩ : ∃ n : Nat, m = n + 1 := ⟨(m - 1).toNat, by omega⟩
  obtain ⟨dn, rfl⟩ : ∃ n : Nat, d = n + 1 := ⟨(d - 1).toNat, by omega⟩
  have hall := bounded_every_date_round_trips
  simp only [List.all_eq_true, List.mem_range] at hall
  have := hall yn (by omega) mn (by omega) dn (by omega)
  simp only [dateRoundTrips, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at this
  rcases this with h | h
  · exact absurd hd2 h
  · exact h

theorem not_before_of_days (a : Date) (z : Int) (ha : InRange a) (hz : toDays a ≤ z)
    (hz2 : z ≤ toDays maxDate) : before (ofDays z) a = false := by
  have r := round_trip_of_in_range a ha
  have := ofDays_mono (toDays a) z r.2.1 hz hz2
  rw [r.1] at this
  exact this

theorem before_of_days (a : Date) (z : Int) (ha : InRange a) (hz : z < toDays a)
    (hz1 : toDays minDate ≤ z) : before (ofDays z) a = true := by
  have r := round_trip_of_in_range a ha
  have := ofDays_strict_mono z (toDays a) hz1 hz r.2.2
  rw [r.1] at this
  exact this

end Strata
