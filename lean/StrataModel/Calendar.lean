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
    if toDays date = z ∧ ofDays (z + 1) = nextDay date then calendarWalk (z + 1) n else false

def minDate : Date := ⟨0, 1, 1⟩

def maxDate : Date := ⟨9999, 12, 31⟩

theorem bounded_calendar_walk :
    ofDays (toDays minDate) = minDate ∧
      calendarWalk (toDays minDate) (toDays maxDate - toDays minDate).toNat = true := by
  native_decide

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

end Strata
