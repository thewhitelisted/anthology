namespace Anthology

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

instance (date : Date) : Decidable (date.Valid) := by
  unfold Date.Valid
  infer_instance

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

def minDate : Date := ⟨0, 1, 1⟩

def maxDate : Date := ⟨9999, 12, 31⟩

theorem isLeap_iff (year : Int) :
    isLeap year = true ↔ ((year % 4 = 0 ∧ year % 100 ≠ 0) ∨ year % 400 = 0) := by
  unfold isLeap
  simp [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]

theorem isLeap_congr (a b : Int) (h : a % 400 = b % 400) : isLeap a = isLeap b := by
  apply Bool.eq_iff_iff.mpr
  rw [isLeap_iff, isLeap_iff]
  omega

theorem daysInMonth_monthIndex (y m d : Int) (hm : 1 ≤ m ∧ m ≤ 12) :
    daysInMonth (monthIndex ⟨y, m, d⟩) =
      if m = 2 then (if isLeap y then 29 else 28)
      else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30
      else 31 := by
  unfold daysInMonth monthIndex
  have hdiv : (y * 12 + m - 1) / 12 = y := by omega
  have hmod : (y * 12 + m - 1) % 12 + 1 = m := by omega
  simp only [hdiv, hmod]

theorem daysInMonth_le_31 (i : Int) : daysInMonth i ≤ 31 := by
  unfold daysInMonth
  dsimp only
  split
  · split <;> omega
  · split <;> omega

theorem daysInMonth_ge_28 (i : Int) : 28 ≤ daysInMonth i := by
  unfold daysInMonth
  dsimp only
  split
  · split <;> omega
  · split <;> omega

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

theorem before_trichotomy (a b : Date) :
    before a b = true ∨ a = b ∨ before b a = true := by
  rcases a with ⟨ay, am, ad⟩
  rcases b with ⟨by_, bm, bd⟩
  simp only [before_iff, Date.mk.injEq]
  omega

private def yearStart (yoe : Int) : Int :=
  365 * yoe + yoe / 4 - yoe / 100

private theorem yearStart_step (yoe : Int) (h : 0 ≤ yoe ∧ yoe ≤ 398) :
    yearStart (yoe + 1) - yearStart yoe = if isLeap (yoe + 1) then 366 else 365 := by
  unfold yearStart
  cases hleap : isLeap (yoe + 1)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hnl : ¬ (((yoe + 1) % 4 = 0 ∧ (yoe + 1) % 100 ≠ 0) ∨ (yoe + 1) % 400 = 0) := by
      rw [← isLeap_iff]; simp [hleap]
    omega
  · simp only [↓reduceIte]
    have hl : ((yoe + 1) % 4 = 0 ∧ (yoe + 1) % 100 ≠ 0) ∨ (yoe + 1) % 400 = 0 := by
      rw [← isLeap_iff]; exact hleap
    omega

private theorem yoe_of_doe (yoe doy : Int) (hyoe : 0 ≤ yoe ∧ yoe ≤ 399) (hdoy0 : 0 ≤ doy)
    (hdoy : doy < if isLeap (yoe + 1) then 366 else 365) :
    let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
    0 ≤ doe ∧ doe ≤ 146096 ∧
      (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365 = yoe := by
  intro doe
  have hleap_ub : doy ≤ 365 := by
    cases h : isLeap (yoe + 1) <;> simp [h] at hdoy <;> omega
  have hleap_doy : doy = 365 → ((yoe + 1) % 4 = 0 ∧ (yoe + 1) % 100 ≠ 0) ∨ (yoe + 1) % 400 = 0 := by
    intro h365
    cases h : isLeap (yoe + 1)
    · simp [h] at hdoy; omega
    · exact (isLeap_iff (yoe + 1)).mp h
  have hdoe_bounds : 0 ≤ doe ∧ doe ≤ 146096 := by
    have h4 : yoe / 4 ≤ 99 := by omega
    have h100 : yoe / 100 ≤ 3 := by omega
    omega
  have hcent : doe / 36524 - doe / 146096 = yoe / 100 := by
    have hnot_cent : doy = 365 → yoe ≠ 99 ∧ yoe ≠ 199 ∧ yoe ≠ 299 := by
      intro h365
      have := hleap_doy h365
      omega
    have hc : yoe / 100 = 0 ∨ yoe / 100 = 1 ∨ yoe / 100 = 2 ∨ yoe / 100 = 3 := by omega
    rcases hc with h | h | h | h
    · have : 0 ≤ doe ∧ doe < 36524 := by omega
      omega
    · have : 36524 ≤ doe ∧ doe < 73048 := by omega
      omega
    · have : 73048 ≤ doe ∧ doe < 109572 := by omega
      omega
    · by_cases hmax : doe = 146096
      · omega
      · have : 109572 ≤ doe ∧ doe < 146096 := by omega
        omega
  have h1460_lo : yoe / 4 ≤ doe / 1460 := by
    have : 1460 * (yoe / 4) ≤ doe := by omega
    omega
  have h1460_hi : doe / 1460 ≤ yoe / 4 + 1 := by
    have : doe < 1460 * (yoe / 4 + 2) := by omega
    omega
  have h1460_eq : doe / 1460 = yoe / 4 + 1 → 1 ≤ doy := by
    intro hq1
    have : 1460 * (yoe / 4 + 1) ≤ doe := by omega
    omega
  have h1460_365 : doy = 365 → doe / 1460 = yoe / 4 + 1 := by
    intro h365
    have h4 := hleap_doy h365
    have : 1460 * (yoe / 4 + 1) ≤ doe := by omega
    omega
  refine ⟨hdoe_bounds.1, hdoe_bounds.2, ?_⟩
  omega

private theorem exists_yoe_doy_aux : ∀ (n : Nat), n ≤ 400 → ∀ (doe : Int),
    0 ≤ doe → doe < (if n = 400 then 146097 else yearStart n) →
    ∃ yoe doy : Int, 0 ≤ yoe ∧ yoe < n ∧ 0 ≤ doy ∧
      doy < (if isLeap (yoe + 1) then 366 else 365) ∧
      doe = yearStart yoe + doy
  | 0, _, doe, h0, hlt => by
    simp [yearStart] at hlt
    omega
  | n + 1, hn, doe, h0, hlt => by
    by_cases hprev : doe < yearStart n
    · have hn' : n ≠ 400 := by omega
      have hlt' : doe < if n = 400 then 146097 else yearStart n := by simp [hn', hprev]
      obtain ⟨yoe, doy, h1, h2, h3, h4, h5⟩ := exists_yoe_doy_aux n (by omega) doe h0 hlt'
      exact ⟨yoe, doy, h1, by omega, h3, h4, h5⟩
    · refine ⟨n, doe - yearStart n, by omega, by omega, by omega, ?_, by omega⟩
      by_cases h400 : n + 1 = 400
      · have hn399 : n = 399 := by omega
        subst hn399
        simp only [↓reduceIte] at hlt
        have hl : isLeap (((399 : Nat) : Int) + 1) = true := by decide
        have hys : yearStart ((399 : Nat) : Int) = 145731 := by decide
        rw [hl]
        simp only [↓reduceIte]
        omega
      · simp only [h400, ↓reduceIte] at hlt
        have hstep := yearStart_step n (by omega)
        have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
        rw [hcast] at hlt
        omega

private theorem doy_bounds_of_doe (doe : Int) (hdoe : 0 ≤ doe ∧ doe ≤ 146096) :
    let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
    let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
    0 ≤ yoe ∧ yoe ≤ 399 ∧ 0 ≤ doy ∧ doy < if isLeap (yoe + 1) then 366 else 365 := by
  obtain ⟨yoe, doy, hy0, hy1, hd0, hd1, hdeq⟩ :=
    exists_yoe_doy_aux 400 (Nat.le_refl _) doe hdoe.1 (by simp; omega)
  have hrec := yoe_of_doe yoe doy (by omega) hd0 hd1
  have hdoe_eq : doe = yoe * 365 + yoe / 4 - yoe / 100 + doy := by
    unfold yearStart at hdeq
    omega
  dsimp only
  rw [hdoe_eq]
  have hy_eq : (yoe * 365 + yoe / 4 - yoe / 100 + doy -
      (yoe * 365 + yoe / 4 - yoe / 100 + doy) / 1460 +
      (yoe * 365 + yoe / 4 - yoe / 100 + doy) / 36524 -
      (yoe * 365 + yoe / 4 - yoe / 100 + doy) / 146096) / 365 = yoe := hrec.2.2
  rw [hy_eq]
  refine ⟨hy0, by omega, by omega, ?_⟩
  have : yoe * 365 + yoe / 4 - yoe / 100 + doy - (365 * yoe + yoe / 4 - yoe / 100) = doy := by omega
  rw [this]
  exact hd1

private theorem mp_d_of_doy (m d : Int) (leap : Bool) (hm : 1 ≤ m ∧ m ≤ 12) (hd1 : 1 ≤ d)
    (hd2 : d ≤ if m = 2 then (if leap then 29 else 28)
      else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31) :
    let mp := (m + 9) % 12
    let doy := (153 * mp + 2) / 5 + d - 1
    0 ≤ doy ∧ doy < (if leap then 366 else 365) ∧
      (5 * doy + 2) / 153 = mp ∧
      doy - (153 * mp + 2) / 5 + 1 = d ∧
      (if mp < 10 then mp + 3 else mp - 9) = m := by
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
      m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases leap <;> simp at hd2 ⊢ <;> omega

private theorem exists_m_d_of_doy (doy : Int) (leap : Bool) (hdoy0 : 0 ≤ doy)
    (hdoy : doy < if leap then 366 else 365) :
    ∃ m d : Int, (1 ≤ m ∧ m ≤ 12) ∧ 1 ≤ d ∧
      (d ≤ if m = 2 then (if leap then 29 else 28)
        else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31) ∧
      (153 * ((m + 9) % 12) + 2) / 5 + d - 1 = doy := by
  by_cases h1 : doy < 31
  · exact ⟨3, doy + 1, by omega, by omega, by simp; omega, by omega⟩
  by_cases h2 : doy < 61
  · exact ⟨4, doy - 30, by omega, by omega, by simp; omega, by omega⟩
  by_cases h3 : doy < 92
  · exact ⟨5, doy - 60, by omega, by omega, by simp; omega, by omega⟩
  by_cases h4 : doy < 122
  · exact ⟨6, doy - 91, by omega, by omega, by simp; omega, by omega⟩
  by_cases h5 : doy < 153
  · exact ⟨7, doy - 121, by omega, by omega, by simp; omega, by omega⟩
  by_cases h6 : doy < 184
  · exact ⟨8, doy - 152, by omega, by omega, by simp; omega, by omega⟩
  by_cases h7 : doy < 214
  · exact ⟨9, doy - 183, by omega, by omega, by simp; omega, by omega⟩
  by_cases h8 : doy < 245
  · exact ⟨10, doy - 213, by omega, by omega, by simp; omega, by omega⟩
  by_cases h9 : doy < 275
  · exact ⟨11, doy - 244, by omega, by omega, by simp; omega, by omega⟩
  by_cases h10 : doy < 306
  · exact ⟨12, doy - 274, by omega, by omega, by simp; omega, by omega⟩
  by_cases h11 : doy < 337
  · exact ⟨1, doy - 305, by omega, by omega, by simp; omega, by omega⟩
  · refine ⟨2, doy - 336, by omega, by omega, ?_, by omega⟩
    cases leap <;> simp at hdoy ⊢ <;> omega

private theorem doy_to_mp_d (doy : Int) (leap : Bool) (hdoy0 : 0 ≤ doy)
    (hdoy : doy < if leap then 366 else 365) :
    let mp := (5 * doy + 2) / 153
    let d := doy - (153 * mp + 2) / 5 + 1
    let m := if mp < 10 then mp + 3 else mp - 9
    0 ≤ mp ∧ mp ≤ 11 ∧ 1 ≤ m ∧ m ≤ 12 ∧ (m + 9) % 12 = mp ∧
      1 ≤ d ∧ d ≤ (if m = 2 then (if leap then 29 else 28)
        else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31) := by
  obtain ⟨m, d, hm, hd1, hd2, hdoy_eq⟩ := exists_m_d_of_doy doy leap hdoy0 hdoy
  have hrec := mp_d_of_doy m d leap hm hd1 hd2
  dsimp only
  rw [← hdoy_eq]
  rw [hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2]
  exact ⟨by omega, by omega, hm.1, hm.2, rfl, hd1, hd2⟩

theorem ofDays_toDays (date : Date) (h : date.Valid) : ofDays (toDays date) = date := by
  rcases date with ⟨y, m, d⟩
  obtain ⟨hm1, hm2, hd1, hd2⟩ := h
  simp only at hm1 hm2 hd1 hd2
  rw [daysInMonth_monthIndex y m d ⟨hm1, hm2⟩] at hd2
  unfold ofDays toDays
  dsimp only
  let y' := if m ≤ 2 then y - 1 else y
  let era := y' / 400
  let yoe := y' - era * 400
  have hyoe : 0 ≤ yoe ∧ yoe ≤ 399 := by omega
  have hleap_eq : m = 2 → isLeap y = isLeap (yoe + 1) := by
    intro hm
    apply isLeap_congr
    have hy' : y' = y - 1 := by simp [y', hm]
    omega
  have hd2' : d ≤ if m = 2 then (if isLeap (yoe + 1) then 29 else 28)
      else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31 := by
    by_cases hm : m = 2
    · rw [← hleap_eq hm]; exact hd2
    · simp only [hm, ↓reduceIte] at hd2 ⊢; exact hd2
  have hmpd := mp_d_of_doy m d (isLeap (yoe + 1)) ⟨hm1, hm2⟩ hd1 hd2'
  let mp := (m + 9) % 12
  let doy := (153 * mp + 2) / 5 + d - 1
  have hyoe_rec := yoe_of_doe yoe doy hyoe hmpd.1 hmpd.2.1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  have hz' : era * 146097 + doe - 719468 + 719468 = era * 146097 + doe := by omega
  have hera_rec : (era * 146097 + doe) / 146097 = era := by omega
  have hdoe_rec : era * 146097 + doe - era * 146097 = doe := by omega
  have hdoy_rec : doe - (365 * yoe + yoe / 4 - yoe / 100) = doy := by omega
  have hmp_rec : (5 * doy + 2) / 153 = mp := hmpd.2.2.1
  have hd_rec : doy - (153 * mp + 2) / 5 + 1 = d := hmpd.2.2.2.1
  have hm_rec : (if mp < 10 then mp + 3 else mp - 9) = m := hmpd.2.2.2.2
  have hy_rec : (if m ≤ 2 then yoe + era * 400 + 1 else yoe + era * 400) = y := by
    by_cases hm : m ≤ 2
    · have : y' = y - 1 := by simp [y', hm]
      simp [hm]; omega
    · have : y' = y := by simp [y', hm]
      simp [hm]; omega
  change (let z' := era * 146097 + doe - 719468 + 719468
    let era' := z' / 146097
    let doe' := z' - era' * 146097
    let yoe' := (doe' - doe' / 1460 + doe' / 36524 - doe' / 146096) / 365
    let y1 := yoe' + era' * 400
    let doy' := doe' - (365 * yoe' + yoe' / 4 - yoe' / 100)
    let mp' := (5 * doy' + 2) / 153
    let d' := doy' - (153 * mp' + 2) / 5 + 1
    let m' := if mp' < 10 then mp' + 3 else mp' - 9
    Date.mk (if m' ≤ 2 then y1 + 1 else y1) m' d') = ⟨y, m, d⟩
  dsimp only
  rw [hz', hera_rec, hdoe_rec, hyoe_rec.2.2, hdoy_rec, hmp_rec, hd_rec, hm_rec, hy_rec]

theorem ofDays_valid (z : Int) : (ofDays z).Valid := by
  unfold ofDays Date.Valid
  dsimp only
  let z' := z + 719468
  let era := z' / 146097
  let doe := z' - era * 146097
  have hdoe : 0 ≤ doe ∧ doe ≤ 146096 := by omega
  have hb := doy_bounds_of_doe doe hdoe
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  have hmd := doy_to_mp_d doy (isLeap (yoe + 1)) hb.2.2.1 hb.2.2.2
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let y := if m ≤ 2 then yoe + era * 400 + 1 else yoe + era * 400
  change 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ daysInMonth (monthIndex ⟨y, m, d⟩)
  refine ⟨hmd.2.2.1, hmd.2.2.2.1, hmd.2.2.2.2.2.1, ?_⟩
  rw [daysInMonth_monthIndex y m d ⟨hmd.2.2.1, hmd.2.2.2.1⟩]
  by_cases hm : m = 2
  · have hleap : isLeap y = isLeap (yoe + 1) := by
      apply isLeap_congr
      have hy : y = yoe + era * 400 + 1 := by simp [y, hm]
      omega
    rw [hleap]
    exact hmd.2.2.2.2.2.2
  · have hd2 : d ≤ if m = 2 then (if isLeap (yoe + 1) then 29 else 28)
        else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31 := hmd.2.2.2.2.2.2
    simp only [hm, ↓reduceIte] at hd2 ⊢
    exact hd2

theorem toDays_ofDays (z : Int) : toDays (ofDays z) = z := by
  unfold toDays ofDays
  dsimp only
  let z' := z + 719468
  let era := z' / 146097
  let doe := z' - era * 146097
  have hdoe : 0 ≤ doe ∧ doe ≤ 146096 := by omega
  have hb := doy_bounds_of_doe doe hdoe
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  have hmd := doy_to_mp_d doy (isLeap (yoe + 1)) hb.2.2.1 hb.2.2.2
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let y := if m ≤ 2 then yoe + era * 400 + 1 else yoe + era * 400
  have hy' : (if m ≤ 2 then y - 1 else y) = yoe + era * 400 := by
    by_cases hm : m ≤ 2 <;> simp [y, hm]
  have hera : (yoe + era * 400) / 400 = era := by omega
  have hyoe_eq : yoe + era * 400 - era * 400 = yoe := by omega
  have hmp_eq : (m + 9) % 12 = mp := hmd.2.2.2.2.1
  have hdoy_eq : (153 * mp + 2) / 5 + d - 1 = doy := by omega
  have hdoe_eq : yoe * 365 + yoe / 4 - yoe / 100 + doy = doe := by omega
  change (let y' := if m ≤ 2 then y - 1 else y
    let era' := y' / 400
    let yoe' := y' - era' * 400
    let mp' := (m + 9) % 12
    let doy' := (153 * mp' + 2) / 5 + d - 1
    let doe' := yoe' * 365 + yoe' / 4 - yoe' / 100 + doy'
    era' * 146097 + doe' - 719468) = z
  dsimp only
  rw [hy', hera, hyoe_eq, hmp_eq, hdoy_eq, hdoe_eq]
  omega

private theorem doe_strict_mono (yoe1 doy1 yoe2 doy2 : Int)
    (hy1 : 0 ≤ yoe1 ∧ yoe1 ≤ 399) (hy2 : 0 ≤ yoe2 ∧ yoe2 ≤ 399)
    (hd1a : 0 ≤ doy1) (hd1b : doy1 < if isLeap (yoe1 + 1) then 366 else 365)
    (hd2a : 0 ≤ doy2) (hd2b : doy2 < if isLeap (yoe2 + 1) then 366 else 365)
    (h : yoe1 < yoe2 ∨ (yoe1 = yoe2 ∧ doy1 < doy2)) :
    yoe1 * 365 + yoe1 / 4 - yoe1 / 100 + doy1 <
      yoe2 * 365 + yoe2 / 4 - yoe2 / 100 + doy2 := by
  cases h1 : isLeap (yoe1 + 1) <;> cases h2 : isLeap (yoe2 + 1) <;> simp [h1, h2] at hd1b hd2b
  · have : ¬ (((yoe1 + 1) % 4 = 0 ∧ (yoe1 + 1) % 100 ≠ 0) ∨ (yoe1 + 1) % 400 = 0) := by
      rw [← isLeap_iff]; simp [h1]
    omega
  · have : ¬ (((yoe1 + 1) % 4 = 0 ∧ (yoe1 + 1) % 100 ≠ 0) ∨ (yoe1 + 1) % 400 = 0) := by
      rw [← isLeap_iff]; simp [h1]
    omega
  · have : ((yoe1 + 1) % 4 = 0 ∧ (yoe1 + 1) % 100 ≠ 0) ∨ (yoe1 + 1) % 400 = 0 := by
      rw [← isLeap_iff]; exact h1
    omega
  · have : ((yoe1 + 1) % 4 = 0 ∧ (yoe1 + 1) % 100 ≠ 0) ∨ (yoe1 + 1) % 400 = 0 := by
      rw [← isLeap_iff]; exact h1
    omega

private theorem shifted_lex (ay am ad by_ bm bd : Int)
    (ham : 1 ≤ am ∧ am ≤ 12) (hbm : 1 ≤ bm ∧ bm ≤ 12)
    (h : ay < by_ ∨ (ay = by_ ∧ (am < bm ∨ (am = bm ∧ ad < bd)))) :
    let ay' := if am ≤ 2 then ay - 1 else ay
    let by' := if bm ≤ 2 then by_ - 1 else by_
    let amp := (am + 9) % 12
    let bmp := (bm + 9) % 12
    ay' < by' ∨ (ay' = by' ∧ (amp < bmp ∨ (amp = bmp ∧ ad < bd))) := by
  dsimp only
  by_cases ha2 : am ≤ 2 <;> by_cases hb2 : bm ≤ 2 <;> simp only [ha2, hb2, ↓reduceIte] <;> omega

theorem toDays_strict_mono (a b : Date) (ha : a.Valid) (hb : b.Valid) (h : before a b = true) :
    toDays a < toDays b := by
  rcases a with ⟨ay, am, ad⟩
  rcases b with ⟨by_, bm, bd⟩
  rw [before_iff] at h
  obtain ⟨ham1, ham2, had1, had2⟩ := ha
  obtain ⟨hbm1, hbm2, hbd1, hbd2⟩ := hb
  simp only at h ham1 ham2 had1 had2 hbm1 hbm2 hbd1 hbd2
  rw [daysInMonth_monthIndex ay am ad ⟨ham1, ham2⟩] at had2
  rw [daysInMonth_monthIndex by_ bm bd ⟨hbm1, hbm2⟩] at hbd2
  unfold toDays
  dsimp only
  generalize hay' : (if am ≤ 2 then ay - 1 else ay) = ay'
  generalize hby' : (if bm ≤ 2 then by_ - 1 else by_) = by'
  generalize haera : ay' / 400 = aera
  generalize hbera : by' / 400 = bera
  generalize hayoe : ay' - aera * 400 = ayoe
  generalize hbyoe : by' - bera * 400 = byoe
  generalize hamp_def : (am + 9) % 12 = amp
  generalize hbmp_def : (bm + 9) % 12 = bmp
  generalize hadoy : (153 * amp + 2) / 5 + ad - 1 = adoy
  generalize hbdoy : (153 * bmp + 2) / 5 + bd - 1 = bdoy
  have had2' : ad ≤ if am = 2 then (if isLeap (ayoe + 1) then 29 else 28)
      else if am = 4 ∨ am = 6 ∨ am = 9 ∨ am = 11 then 30 else 31 := by
    by_cases hm : am = 2
    · have hl : isLeap ay = isLeap (ayoe + 1) := by
        apply isLeap_congr
        have : ay' = ay - 1 := by rw [← hay']; simp [hm]
        omega
      rw [← hl]; exact had2
    · simp only [hm, ↓reduceIte] at had2 ⊢; exact had2
  have hbd2' : bd ≤ if bm = 2 then (if isLeap (byoe + 1) then 29 else 28)
      else if bm = 4 ∨ bm = 6 ∨ bm = 9 ∨ bm = 11 then 30 else 31 := by
    by_cases hm : bm = 2
    · have hl : isLeap by_ = isLeap (byoe + 1) := by
        apply isLeap_congr
        have : by' = by_ - 1 := by rw [← hby']; simp [hm]
        omega
      rw [← hl]; exact hbd2
    · simp only [hm, ↓reduceIte] at hbd2 ⊢; exact hbd2
  have hlex : ay' < by' ∨ (ay' = by' ∧ (amp < bmp ∨ (amp = bmp ∧ ad < bd))) := by
    have := shifted_lex ay am ad by_ bm bd ⟨ham1, ham2⟩ ⟨hbm1, hbm2⟩ h
    dsimp only at this
    rwa [hay', hby', hamp_def, hbmp_def] at this
  have hamp := mp_d_of_doy am ad (isLeap (ayoe + 1)) ⟨ham1, ham2⟩ had1 had2'
  have hbmp := mp_d_of_doy bm bd (isLeap (byoe + 1)) ⟨hbm1, hbm2⟩ hbd1 hbd2'
  dsimp only at hamp hbmp
  rw [hamp_def, hadoy] at hamp
  rw [hbmp_def, hbdoy] at hbmp
  have hadoe_b : 0 ≤ ayoe * 365 + ayoe / 4 - ayoe / 100 + adoy ∧
      ayoe * 365 + ayoe / 4 - ayoe / 100 + adoy ≤ 146096 :=
    ⟨(yoe_of_doe ayoe adoy (by omega) hamp.1 hamp.2.1).1,
     (yoe_of_doe ayoe adoy (by omega) hamp.1 hamp.2.1).2.1⟩
  have hbdoe_b : 0 ≤ byoe * 365 + byoe / 4 - byoe / 100 + bdoy ∧
      byoe * 365 + byoe / 4 - byoe / 100 + bdoy ≤ 146096 :=
    ⟨(yoe_of_doe byoe bdoy (by omega) hbmp.1 hbmp.2.1).1,
     (yoe_of_doe byoe bdoy (by omega) hbmp.1 hbmp.2.1).2.1⟩
  rcases hlex with hy_lt | ⟨hy_eq, hmd_lt⟩
  · by_cases hera : aera < bera
    · omega
    · have hera_eq : aera = bera := by omega
      have hdoe_lt := doe_strict_mono ayoe adoy byoe bdoy (by omega) (by omega)
        hamp.1 hamp.2.1 hbmp.1 hbmp.2.1 (Or.inl (by omega))
      omega
  · have hera_eq : aera = bera := by omega
    have hyoe_eq : ayoe = byoe := by omega
    have hdoy_lt : adoy < bdoy := by
      rcases hmd_lt with hmp_lt | ⟨hmp_eq, hd_lt⟩
      · have ham_cases : am = 1 ∨ am = 2 ∨ am = 3 ∨ am = 4 ∨ am = 5 ∨ am = 6 ∨
            am = 7 ∨ am = 8 ∨ am = 9 ∨ am = 10 ∨ am = 11 ∨ am = 12 := by omega
        rcases ham_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (try cases isLeap (ayoe + 1)) <;> simp at had2' <;> omega
      · omega
    have hdoe_lt := doe_strict_mono ayoe adoy byoe bdoy (by omega) (by omega)
      hamp.1 hamp.2.1 hbmp.1 hbmp.2.1 (Or.inr ⟨hyoe_eq, hdoy_lt⟩)
    omega

theorem nextDay_valid (date : Date) (h : date.Valid) : (nextDay date).Valid := by
  rcases date with ⟨y, m, d⟩
  obtain ⟨hm1, hm2, hd1, hd2⟩ := h
  simp only at hm1 hm2 hd1 hd2
  unfold nextDay Date.Valid
  dsimp only
  split
  · dsimp only
    have hmi : monthIndex ⟨y, m, d + 1⟩ = monthIndex ⟨y, m, d⟩ := rfl
    rw [hmi]
    exact ⟨hm1, hm2, by omega, by omega⟩
  · split
    · dsimp only
      have h28 := daysInMonth_ge_28 (monthIndex ⟨y, m + 1, 1⟩)
      exact ⟨by omega, by omega, by omega, by omega⟩
    · dsimp only
      have h28 := daysInMonth_ge_28 (monthIndex ⟨y + 1, 1, 1⟩)
      exact ⟨by omega, by omega, by omega, by omega⟩

theorem toDays_nextDay (date : Date) (h : date.Valid) :
    toDays (nextDay date) = toDays date + 1 := by
  rcases date with ⟨y, m, d⟩
  obtain ⟨hm1, hm2, hd1, hd2⟩ := h
  simp only at hm1 hm2 hd1 hd2
  rw [daysInMonth_monthIndex y m d ⟨hm1, hm2⟩] at hd2
  unfold nextDay
  dsimp only
  rw [daysInMonth_monthIndex y m d ⟨hm1, hm2⟩]
  by_cases hlt : d < if m = 2 then (if isLeap y then 29 else 28)
      else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31
  · simp only [hlt, ↓reduceIte]
    unfold toDays
    dsimp only
    omega
  · simp only [hlt, ↓reduceIte]
    have hd_eq : d = if m = 2 then (if isLeap y then 29 else 28)
        else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31 := by omega
    by_cases hm_lt : m < 12
    · simp only [hm_lt, ↓reduceIte]
      unfold toDays
      dsimp only
      by_cases hm2_eq : m = 2
      · subst hm2_eq
        simp at hd_eq ⊢
        cases hleap : isLeap y <;> simp [hleap] at hd_eq
        · have hnl : ¬ ((y % 4 = 0 ∧ y % 100 ≠ 0) ∨ y % 400 = 0) := by
            rw [← isLeap_iff]; simp [hleap]
          omega
        · have hl : (y % 4 = 0 ∧ y % 100 ≠ 0) ∨ y % 400 = 0 := by
            rw [← isLeap_iff]; exact hleap
          omega
      · by_cases hm1_eq : m = 1
        · subst hm1_eq
          simp at hd_eq ⊢
          omega
        · have hm_cases : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨
              m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by omega
          rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp at hd_eq ⊢ <;> omega
    · simp only [hm_lt, ↓reduceIte]
      have hm12 : m = 12 := by omega
      subst hm12
      simp at hd_eq
      unfold toDays
      dsimp only
      omega

theorem ofDays_succ (z : Int) : ofDays (z + 1) = nextDay (ofDays z) := by
  have hv := ofDays_valid z
  have h1 : toDays (nextDay (ofDays z)) = z + 1 := by
    rw [toDays_nextDay _ hv, toDays_ofDays]
  rw [← h1, ofDays_toDays _ (nextDay_valid _ hv)]

theorem ofDays_strict_mono_all (z1 z2 : Int) (h12 : z1 < z2) :
    before (ofDays z1) (ofDays z2) = true := by
  rcases before_trichotomy (ofDays z1) (ofDays z2) with h | heq | hgt
  · exact h
  · have : toDays (ofDays z1) = toDays (ofDays z2) := congrArg toDays heq
    rw [toDays_ofDays, toDays_ofDays] at this
    omega
  · have := toDays_strict_mono _ _ (ofDays_valid z2) (ofDays_valid z1) hgt
    rw [toDays_ofDays, toDays_ofDays] at this
    omega

theorem ofDays_strict_mono (z1 z2 : Int) (_h1 : toDays minDate ≤ z1) (h12 : z1 < z2)
    (_h2 : z2 ≤ toDays maxDate) : before (ofDays z1) (ofDays z2) = true :=
  ofDays_strict_mono_all z1 z2 h12

theorem ofDays_mono (z1 z2 : Int) (h1 : toDays minDate ≤ z1) (h12 : z1 ≤ z2)
    (h2 : z2 ≤ toDays maxDate) : before (ofDays z2) (ofDays z1) = false := by
  by_cases he : z1 = z2
  · rw [he]
    exact before_irrefl _
  · exact before_asymm _ _ (ofDays_strict_mono z1 z2 h1 (by omega) h2)

theorem toDays_ofDays_in_range (z : Int) (_h : toDays minDate ≤ z ∧ z ≤ toDays maxDate) :
    toDays (ofDays z) = z :=
  toDays_ofDays z

theorem ofDays_in_range (z : Int) (h : toDays minDate ≤ z ∧ z ≤ toDays maxDate) :
    InRange (ofDays z) := by
  have hv := ofDays_valid z
  refine ⟨hv, ?_, ?_⟩
  · have hmin : before (ofDays z) minDate = false := by
      have hmin_r : ofDays (toDays minDate) = minDate := ofDays_toDays minDate (by decide)
      have := ofDays_mono (toDays minDate) z (Int.le_refl _) h.1 h.2
      rw [hmin_r] at this
      exact this
    have hnot : ¬ (before (ofDays z) minDate = true) := by simp [hmin]
    rw [before_iff] at hnot
    unfold minDate at hnot
    dsimp only at hnot
    obtain ⟨hm1, _, hd1, _⟩ := hv
    omega
  · have hmax : before maxDate (ofDays z) = false := by
      have hmax_r : ofDays (toDays maxDate) = maxDate := ofDays_toDays maxDate (by decide)
      have := ofDays_mono z (toDays maxDate) h.1 h.2 (Int.le_refl _)
      rw [hmax_r] at this
      exact this
    have hnot : ¬ (before maxDate (ofDays z) = true) := by simp [hmax]
    rw [before_iff] at hnot
    unfold maxDate at hnot
    dsimp only at hnot
    obtain ⟨_, hm2, _, hd2⟩ := hv
    have hle31 := daysInMonth_le_31 (monthIndex (ofDays z))
    omega

theorem round_trip_of_in_range (date : Date) (h : InRange date) :
    ofDays (toDays date) = date ∧ toDays minDate ≤ toDays date ∧ toDays date ≤ toDays maxDate := by
  refine ⟨ofDays_toDays date h.1, ?_, ?_⟩
  · by_cases heq : minDate = date
    · rw [heq]; exact Int.le_refl _
    · have hb : before minDate date = true := by
        rw [before_iff]
        rcases date with ⟨y, m, d⟩
        obtain ⟨⟨hm1, _, hd1, _⟩, hy1, _⟩ := h
        unfold minDate at heq ⊢
        simp only [Date.mk.injEq] at heq
        dsimp only at hm1 hd1 hy1 ⊢
        omega
      have := toDays_strict_mono minDate date (by decide) h.1 hb
      omega
  · by_cases heq : date = maxDate
    · rw [heq]; exact Int.le_refl _
    · have hb : before date maxDate = true := by
        rw [before_iff]
        rcases date with ⟨y, m, d⟩
        obtain ⟨⟨_, hm2, _, hd2⟩, _, hy2⟩ := h
        have hle31 := daysInMonth_le_31 (monthIndex ⟨y, m, d⟩)
        unfold maxDate at heq ⊢
        simp only [Date.mk.injEq] at heq
        dsimp only at hm2 hd2 hy2 ⊢
        omega
      have := toDays_strict_mono date maxDate h.1 (by decide) hb
      omega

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

end Anthology
