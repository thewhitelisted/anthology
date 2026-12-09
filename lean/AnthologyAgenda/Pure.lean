import AnthologyAgenda.Sorting
import AnthologyAgenda.Spec

namespace AnthologyAgenda

open Anthology

theorem date_eq_iff (a b : Date) : a = b ↔ a.y = b.y ∧ a.m = b.m ∧ a.d = b.d := by
  cases a
  cases b
  simp

theorem date_beq_iff (a b : Date) : (a == b) = true ↔ a.y = b.y ∧ a.m = b.m ∧ a.d = b.d := by
  rw [beq_iff_eq, date_eq_iff]

theorem before_false_iff (a b : Date) :
    before a b = false ↔ ¬ (a.y < b.y ∨ (a.y = b.y ∧ (a.m < b.m ∨ (a.m = b.m ∧ a.d < b.d)))) := by
  rw [← before_iff]
  simp

theorem rank_eq_iff (a b : Priority) : a.rank = b.rank ↔ a = b := by
  cases a <;> cases b <;> simp [Priority.rank]

theorem rank_lt_four (a : Priority) : a.rank < 4 := by
  cases a <;> simp [Priority.rank]

def secKey : Section → Task → List Int
  | .overdue => overdueKey
  | .today => todayFullKey
  | .upcoming => upcomingKey
  | .inbox => inboxKey

theorem secKey_loc (s : Section) : LocSuffix (secKey s) := by
  cases s
  · exact overdueKey_loc
  · exact todayFullKey_loc
  · exact upcomingKey_loc
  · exact inboxKey_loc

def secList (a : Agenda) : Section → List Task
  | .overdue => a.overdue
  | .today => a.today
  | .upcoming => a.upcoming
  | .inbox => a.inbox

def secFlagged (a : Agenda) : Section → Nat
  | .overdue => a.overdueFlagged
  | .today => a.todayFlagged
  | .upcoming => a.upcomingFlagged
  | .inbox => a.inboxFlagged

theorem agenda_secList (tasks : List Task) (today : Date) (s : Section) :
    secList (agenda tasks today) s = sortBy (secKey s) (pick tasks today s) := by
  cases s <;> rfl

theorem agenda_secFlagged (tasks : List Task) (today : Date) (s : Section) :
    secFlagged (agenda tasks today) s = flaggedIn tasks today s := by
  cases s <;> rfl

theorem pick_locs {tasks : List Task} (h : nodupLocs tasks = true) (today : Date) (s : Section) :
    (pick tasks today s).Pairwise (fun a b => a.loc ≠ b.loc) :=
  (pairwise_loc_of_nodupLocs h).filter _

theorem agenda_perm {tasks : List Task} (h : nodupLocs tasks = true) (today : Date) (s : Section) :
    (secList (agenda tasks today) s).Perm (pick tasks today s) := by
  rw [agenda_secList]
  exact sortBy_perm (keys_distinct (secKey_loc s) (pick_locs h today s))

theorem agenda_sorted_keys (tasks : List Task) (today : Date) (s : Section) :
    (secList (agenda tasks today) s).Pairwise (KeyLt (secKey s)) := by
  rw [agenda_secList]
  exact sortBy_sorted _ _

theorem mem_pick {tasks : List Task} {today : Date} {s : Section} {t : Task} :
    t ∈ pick tasks today s ↔ t ∈ tasks ∧ classify today t = some s := by
  simp [pick, inSection]

theorem mem_agenda {tasks : List Task} (h : nodupLocs tasks = true) (today : Date) (s : Section)
    (t : Task) : t ∈ secList (agenda tasks today) s ↔ t ∈ tasks ∧ classify today t = some s := by
  rw [(agenda_perm h today s).mem_iff, mem_pick]

theorem flagged_secList {tasks : List Task} (h : nodupLocs tasks = true) (today : Date)
    (s : Section) : secFlagged (agenda tasks today) s = countFlagged (secList (agenda tasks today) s) := by
  rw [agenda_secFlagged, flaggedIn, countFlagged]
  exact ((agenda_perm h today s).filter _).length_eq.symm

theorem classify_none_iff (today : Date) (t : Task) :
    classify today t = none ↔ t.status ≠ .open_ := by
  unfold classify
  by_cases hs : t.status = .open_
  · simp only [hs, ne_eq, not_true_eq_false, ite_false]
    split
    · simp
    · split
      · simp
      · split <;> (try split) <;> simp
  · simp [hs]

theorem count_pick {tasks : List Task} {today : Date} {s : Section} (t : Task) :
    (pick tasks today s).count t = if classify today t = some s then tasks.count t else 0 := by
  split
  · rename_i hc
    exact List.count_filter (by simp [inSection, hc])
  · rename_i hc
    rw [List.count_eq_zero]
    intro hm
    exact hc (mem_pick.mp hm).2

theorem sections_count {tasks : List Task} (h : nodupLocs tasks = true) (today : Date) (t : Task) :
    (sections (agenda tasks today)).count t =
      if classify today t = none then 0 else tasks.count t := by
  have e : sections (agenda tasks today) =
      secList (agenda tasks today) .overdue ++ secList (agenda tasks today) .today ++
        secList (agenda tasks today) .upcoming ++ secList (agenda tasks today) .inbox := rfl
  rw [e]
  simp only [List.count_append]
  rw [(agenda_perm h today .overdue).count_eq, (agenda_perm h today .today).count_eq,
    (agenda_perm h today .upcoming).count_eq, (agenda_perm h today .inbox).count_eq]
  simp only [count_pick]
  rcases hc : classify today t with _ | s
  · simp
  · cases s <;> simp

theorem count_of_nodup {l : List Task} (h : l.Nodup) (t : Task) :
    l.count t = if t ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.count_cons, ih h.2]
    by_cases hx : t = x
    · subst hx
      simp [h.1]
    · have : (x == t) = false := by simp; exact fun e => hx e.symm
      simp [hx, this]

theorem agenda_partition_proof : Partition agenda := by
  intro tasks today t h
  rw [sections_count h, count_of_nodup (nodup_of_locs (pairwise_loc_of_nodupLocs h))]
  by_cases hs : t.status = .open_ <;> by_cases hm : t ∈ tasks <;> simp [hs, hm, classify_none_iff]

macro "date_brute" : tactic =>
  `(tactic| ((repeat' split) <;>
    simp_all [before_iff, before_false_iff, date_eq_iff, date_beq_iff, monotoneStep, stage,
      dueBetween, placedBetween, earlier, later] <;> omega))

theorem classify_overdue_iff (today : Date) (t : Task) :
    classify today t = some .overdue ↔
      t.status = .open_ ∧ ∃ d, t.due = some d ∧ before d today = true := by
  obtain ⟨loc, st, pr, sc, du, ru, inv, pm⟩ := t
  cases st <;> cases du <;> cases sc <;>
    simp [classify, pastDue, dueOn, Task.placement, Option.or] <;> date_brute

theorem classify_today_iff (today : Date) (t : Task) :
    classify today t = some .today ↔
      t.status = .open_ ∧ (∀ d, t.due = some d → before d today = false) ∧
        (t.due = some today ∨
          ∃ p, (t.sched = some p ∨ (t.sched = none ∧ t.due = some p)) ∧ before today p = false) := by
  obtain ⟨loc, st, pr, sc, du, ru, inv, pm⟩ := t
  cases st <;> cases du <;> cases sc <;>
    simp [classify, pastDue, dueOn, Task.placement, Option.or] <;> date_brute

theorem classify_upcoming_iff (today : Date) (t : Task) :
    classify today t = some .upcoming ↔
      t.status = .open_ ∧ (∀ d, t.due = some d → before today d = true) ∧
        ∃ p, (t.sched = some p ∨ (t.sched = none ∧ t.due = some p)) ∧ before today p = true := by
  obtain ⟨loc, st, pr, sc, du, ru, inv, pm⟩ := t
  cases st <;> cases du <;> cases sc <;>
    simp [classify, pastDue, dueOn, Task.placement, Option.or] <;> date_brute

theorem classify_inbox_iff (today : Date) (t : Task) :
    classify today t = some .inbox ↔ t.status = .open_ ∧ t.sched = none ∧ t.due = none := by
  obtain ⟨loc, st, pr, sc, du, ru, inv, pm⟩ := t
  cases st <;> cases du <;> cases sc <;>
    simp [classify, pastDue, dueOn, Task.placement, Option.or] <;> date_brute

theorem classify_placed (today : Date) (t : Task)
    (h : classify today t = some .today ∨ classify today t = some .upcoming) :
    ∃ p, t.placement = some p := by
  obtain ⟨loc, st, pr, sc, du, ru, inv, pm⟩ := t
  cases st <;> cases du <;> cases sc <;>
    simp_all [classify, pastDue, dueOn, Task.placement, Option.or] <;> date_brute

theorem agenda_section_rules_proof : SectionRules agenda := by
  intro tasks today t h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (agenda tasks today).overdue = secList (agenda tasks today) .overdue from rfl,
      mem_agenda h, classify_overdue_iff]
  · rw [show (agenda tasks today).today = secList (agenda tasks today) .today from rfl,
      mem_agenda h, classify_today_iff]
  · rw [show (agenda tasks today).upcoming = secList (agenda tasks today) .upcoming from rfl,
      mem_agenda h, classify_upcoming_iff]
  · rw [show (agenda tasks today).inbox = secList (agenda tasks today) .inbox from rfl,
      mem_agenda h, classify_inbox_iff]
  · exact flagged_secList h today .overdue
  · exact flagged_secList h today .today
  · exact flagged_secList h today .upcoming
  · exact flagged_secList h today .inbox

theorem overdue_prec {a b : Task} {da db : Date} (ha : a.due = some da) (hb : b.due = some db)
    (h : KeyLt overdueKey a b) : overduePrecedes a b = true := by
  unfold KeyLt at h
  rw [overdueKey, overdueKey, ha, hb] at h
  simp only [overduePrecedes, ha, hb]
  simp only [dateKey, rankKey, locKey, Option.getD_some, List.cons_append, List.nil_append,
    lexLt_cons, lexLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.or_false, Bool.and_false] at h
  simp only [higher, locBefore, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    before_iff, date_eq_iff, ← rank_eq_iff]
  omega

theorem today_prec {a b : Task} {pa pb : Date} (ha : a.placement = some pa)
    (hb : b.placement = some pb) (h : KeyLt todayFullKey a b) : todayPrecedes a b = true := by
  unfold KeyLt at h
  rw [todayFullKey, todayFullKey, ha, hb] at h
  simp only [todayPrecedes, ha, hb]
  simp only [dateKey, rankKey, locKey, Option.getD_some, List.cons_append, List.nil_append,
    lexLt_cons, lexLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.or_false, Bool.and_false] at h
  simp only [higher, locBefore, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    before_iff, date_eq_iff, ← rank_eq_iff]
  omega

theorem upcoming_prec {a b : Task} {pa pb : Date} (ha : a.placement = some pa)
    (hb : b.placement = some pb) (h : KeyLt upcomingKey a b) : upcomingPrecedes a b = true := by
  unfold KeyLt at h
  rw [upcomingKey, upcomingKey, ha, hb] at h
  simp only [upcomingPrecedes, ha, hb]
  simp only [dateKey, rankKey, locKey, Option.getD_some, List.cons_append, List.nil_append,
    lexLt_cons, lexLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.or_false, Bool.and_false] at h
  simp only [higher, locBefore, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    before_iff, date_eq_iff, ← rank_eq_iff]
  omega

theorem inbox_prec {a b : Task} (h : KeyLt inboxKey a b) : inboxPrecedes a b = true := by
  unfold KeyLt at h
  rw [inboxKey, inboxKey] at h
  simp only [inboxPrecedes]
  simp only [rankKey, locKey, List.cons_append, List.nil_append,
    lexLt_cons, lexLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.or_false, Bool.and_false] at h
  simp only [higher, locBefore, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    ← rank_eq_iff]
  omega

theorem agenda_sorted_proof : Sorted agenda := by
  intro tasks today h
  have mem := fun s t => mem_agenda h today s t
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (agenda_sorted_keys tasks today .overdue).imp_of_mem (fun ha hb hab => ?_)
    obtain ⟨_, da, hda, _⟩ := (classify_overdue_iff today _).mp ((mem .overdue _).mp ha).2
    obtain ⟨_, db, hdb, _⟩ := (classify_overdue_iff today _).mp ((mem .overdue _).mp hb).2
    exact overdue_prec hda hdb hab
  · refine (agenda_sorted_keys tasks today .today).imp_of_mem (fun ha hb hab => ?_)
    obtain ⟨pa, hpa⟩ := classify_placed today _ (Or.inl ((mem .today _).mp ha).2)
    obtain ⟨pb, hpb⟩ := classify_placed today _ (Or.inl ((mem .today _).mp hb).2)
    exact today_prec hpa hpb hab
  · refine (agenda_sorted_keys tasks today .upcoming).imp_of_mem (fun ha hb hab => ?_)
    obtain ⟨pa, hpa⟩ := classify_placed today _ (Or.inr ((mem .upcoming _).mp ha).2)
    obtain ⟨pb, hpb⟩ := classify_placed today _ (Or.inr ((mem .upcoming _).mp hb).2)
    exact upcoming_prec hpa hpb hab
  · exact (agenda_sorted_keys tasks today .inbox).imp (fun hab => inbox_prec hab)

theorem nodupLocs_perm {tasks tasks' : List Task} (h : nodupLocs tasks = true)
    (hp : tasks.Perm tasks') : nodupLocs tasks' = true :=
  nodupLocs_of_pairwise ((pairwise_loc_of_nodupLocs h).perm hp (fun e => fun e' => e e'.symm))

theorem agenda_perm_invariant_proof : PermInvariant agenda := by
  intro tasks tasks' today h hp
  have h' := nodupLocs_perm h hp
  have hl : ∀ s, secList (agenda tasks today) s = secList (agenda tasks' today) s := fun s =>
    eq_of_sorted_mem (agenda_sorted_keys _ _ s) (agenda_sorted_keys _ _ s)
      (fun z => by rw [mem_agenda h, mem_agenda h', hp.mem_iff])
  have hf : ∀ s, flaggedIn tasks today s = flaggedIn tasks' today s := fun s =>
    ((hp.filter _).filter _).length_eq
  show Agenda.mk _ _ _ _ _ _ _ _ = Agenda.mk _ _ _ _ _ _ _ _
  congr 1
  · exact hl .overdue
  · exact hl .today
  · exact hl .upcoming
  · exact hl .inbox
  · exact hf .overdue
  · exact hf .today
  · exact hf .upcoming
  · exact hf .inbox

theorem sectionOf_agenda {tasks : List Task} (h : nodupLocs tasks = true) (today : Date)
    (t : Task) : sectionOf (agenda tasks today) t = if t ∈ tasks then classify today t else none := by
  have e1 : t ∈ (agenda tasks today).overdue ↔ t ∈ tasks ∧ classify today t = some .overdue :=
    mem_agenda h today .overdue t
  have e2 : t ∈ (agenda tasks today).today ↔ t ∈ tasks ∧ classify today t = some .today :=
    mem_agenda h today .today t
  have e3 : t ∈ (agenda tasks today).upcoming ↔ t ∈ tasks ∧ classify today t = some .upcoming :=
    mem_agenda h today .upcoming t
  have e4 : t ∈ (agenda tasks today).inbox ↔ t ∈ tasks ∧ classify today t = some .inbox :=
    mem_agenda h today .inbox t
  unfold sectionOf
  simp only [e1, e2, e3, e4]
  by_cases ht : t ∈ tasks
  · rcases hc : classify today t with _ | s
    · simp
    · cases s <;> simp [ht]
  · simp [ht]

def placedBy (d : Date) (t : Task) : Bool :=
  match t.placement with
  | some p => !before d p
  | none => false

def reached (d : Date) (t : Task) : Bool := pastDue d t || dueOn d t || placedBy d t

theorem classify_open_eq (d : Date) (t : Task) (h : t.status = .open_) :
    classify d t =
      if pastDue d t then some .overdue
      else if reached d t then some .today
      else if t.placement.isSome then some .upcoming
      else some .inbox := by
  unfold classify reached placedBy
  simp only [h, ne_eq, not_true_eq_false, ite_false]
  cases hp : pastDue d t
  · cases hd : dueOn d t
    · cases hpl : t.placement with
      | none => simp
      | some p => cases hb : before d p <;> simp [hb]
    · simp
  · simp

theorem lt_of_lt_le {a b c : Date} (h1 : before a b = true) (h2 : before c b = false) :
    before a c = true := by
  rw [before_false_iff] at h2
  rw [before_iff] at *
  omega

theorem le_of_le_le {a b c : Date} (h1 : before b a = false) (h2 : before c b = false) :
    before c a = false := by
  rw [before_false_iff] at *
  omega

theorem eq_or_lt_of_le {a b : Date} (h : before b a = false) : a = b ∨ before a b = true := by
  rw [before_false_iff] at h
  rw [before_iff, date_eq_iff]
  omega

theorem pastDue_mono {d1 d2 : Date} {t : Task} (hle : before d2 d1 = false)
    (h : pastDue d1 t = true) : pastDue d2 t = true := by
  unfold pastDue at *
  cases hd : t.due with
  | none => simp [hd] at h
  | some due =>
    simp only [hd] at h ⊢
    exact lt_of_lt_le h hle

theorem reached_mono {d1 d2 : Date} {t : Task} (hle : before d2 d1 = false)
    (h : reached d1 t = true) : reached d2 t = true := by
  unfold reached at *
  simp only [Bool.or_eq_true] at *
  rcases h with (h | h) | h
  · exact Or.inl (Or.inl (pastDue_mono hle h))
  · unfold dueOn at h
    have hd : t.due = some d1 := by simpa using h
    rcases eq_or_lt_of_le hle with e | e
    · subst e
      exact Or.inl (Or.inr (by simp [dueOn, hd]))
    · exact Or.inl (Or.inl (by simp [pastDue, hd, e]))
  · unfold placedBy at *
    cases hp : t.placement with
    | none => simp [hp] at h
    | some p =>
      simp only [hp, Bool.not_eq_true'] at h
      exact Or.inr (by simp [le_of_le_le h hle])

theorem none_placement {d : Date} {t : Task} (h : t.placement = none) :
    pastDue d t = false ∧ reached d t = false := by
  unfold Task.placement at h
  have hs : t.sched = none := by cases e : t.sched <;> simp_all [Option.or]
  have hd : t.due = none := by cases e : t.due <;> simp_all [Option.or]
  unfold reached pastDue dueOn placedBy Task.placement
  simp [hd, hs]

theorem classify_forward (d1 d2 : Date) (t : Task) (hs : t.status = .open_)
    (hb : before d2 d1 = false) : monotoneStep (classify d1 t) (classify d2 t) = true := by
  rw [classify_open_eq d1 t hs, classify_open_eq d2 t hs]
  cases hpl : t.placement with
  | none =>
    obtain ⟨a1, b1⟩ := none_placement (d := d1) hpl
    obtain ⟨a2, b2⟩ := none_placement (d := d2) hpl
    simp only [a1, b1, a2, b2, Bool.false_eq_true, ite_false, Option.isSome_none]
    decide
  | some p =>
    have m1 := pastDue_mono (t := t) hb
    have m2 := reached_mono (t := t) hb
    simp only [Option.isSome_some, ite_true]
    cases h1 : pastDue d1 t <;> cases h2 : pastDue d2 t <;> cases r1 : reached d1 t <;>
      cases r2 : reached d2 t
    all_goals first
      | (simp only [Bool.false_eq_true, ite_false, ite_true]; decide)
      | (exact absurd (m1 h1) (by simp [h2]))
      | (exact absurd (m2 r1) (by simp [r2]))

theorem pastDue_cross {lo hi : Date} {t : Task} (h1 : pastDue lo t = false)
    (h2 : pastDue hi t = true) : dueBetween lo hi t = true := by
  unfold pastDue dueBetween at *
  cases hd : t.due with
  | none => simp [hd] at h2
  | some due =>
    simp only [hd] at *
    simp only [h1, Bool.not_false, Bool.true_and, Bool.not_eq_true']
    rw [before_false_iff] at *
    rw [before_iff] at h2
    omega

theorem reached_cross {lo hi : Date} {t : Task}
    (h1 : reached lo t = false) (h2 : reached hi t = true) :
    dueBetween lo hi t = true ∨ placedBetween lo hi t = true := by
  unfold reached at *
  simp only [Bool.or_eq_true, Bool.or_eq_false_iff] at *
  obtain ⟨⟨p1, d1⟩, q1⟩ := h1
  rcases h2 with (h | h) | h
  · exact Or.inl (pastDue_cross p1 h)
  · left
    unfold dueOn at h
    have hd : t.due = some hi := by simpa using h
    simp only [dueBetween, hd, before_irrefl, Bool.not_false, Bool.and_true, Bool.not_eq_true']
    unfold pastDue at p1
    simpa [hd] using p1
  · right
    unfold placedBy at h q1
    unfold placedBetween
    cases hp : t.placement with
    | none => simp [hp] at h
    | some p =>
      simp only [hp, Bool.not_eq_true', Bool.not_eq_false'] at h q1 ⊢
      simp [h, q1]

theorem classify_ordered (lo hi : Date) (t : Task) (hle : before hi lo = false)
    (hne : classify lo t ≠ classify hi t) :
    dueBetween lo hi t = true ∨ (pastDue lo t = false ∧ pastDue hi t = false ∧
      reached lo t = false ∧ reached hi t = true ∧ placedBetween lo hi t = true) := by
  by_cases hs : t.status = .open_
  · rw [classify_open_eq lo t hs, classify_open_eq hi t hs] at hne
    cases hpl : t.placement with
    | none =>
      obtain ⟨a1, b1⟩ := none_placement (d := lo) hpl
      obtain ⟨a2, b2⟩ := none_placement (d := hi) hpl
      simp [a1, b1, a2, b2, hpl] at hne
    | some p =>
      have m1 := pastDue_mono (t := t) hle
      have m2 := reached_mono (t := t) hle
      cases h1 : pastDue lo t <;> cases h2 : pastDue hi t
      · cases r1 : reached lo t <;> cases r2 : reached hi t
        · simp [h1, h2, r1, r2] at hne
        · rcases reached_cross r1 r2 with h | h
          · exact Or.inl h
          · exact Or.inr ⟨rfl, rfl, rfl, rfl, h⟩
        · exact absurd (m2 r1) (by simp [r2])
        · simp [h1, h2, r1, r2] at hne
      · exact Or.inl (pastDue_cross h1 h2)
      · exact absurd (m1 h1) (by simp [h2])
      · simp [h1, h2] at hne
  · exact absurd (((classify_none_iff lo t).mpr hs).trans ((classify_none_iff hi t).mpr hs).symm) hne

theorem earlier_later (d1 d2 : Date) :
    before (later d1 d2) (earlier d1 d2) = false ∧
      ((earlier d1 d2 = d1 ∧ later d1 d2 = d2) ∨ (earlier d1 d2 = d2 ∧ later d1 d2 = d1)) := by
  unfold earlier later
  by_cases h : before d2 d1 = true
  · simp [h, before_asymm _ _ h]
  · simp only [Bool.not_eq_true] at h
    simp [h]

theorem classify_moves (d1 d2 : Date) (t : Task) (hne : classify d1 t ≠ classify d2 t) :
    dueBetween (earlier d1 d2) (later d1 d2) t = true ∨
      placedBetween (earlier d1 d2) (later d1 d2) t = true := by
  obtain ⟨hle, e⟩ := earlier_later d1 d2
  have hne' : classify (earlier d1 d2) t ≠ classify (later d1 d2) t := by
    rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact hne
    · exact fun h => hne h.symm
  rcases classify_ordered _ _ t hle hne' with h | ⟨_, _, _, _, h⟩
  · exact Or.inl h
  · exact Or.inr h

theorem agenda_forward_monotone_proof : ForwardMonotone agenda := by
  intro tasks d1 d2 t h ht hs hb
  rw [sectionOf_agenda h, sectionOf_agenda h]
  simp only [ht, ite_true]
  exact classify_forward d1 d2 t hs hb

theorem agenda_moves_only_proof : MovesOnlyAcrossBoundary agenda := by
  intro tasks d1 d2 t h ht hne
  rw [sectionOf_agenda h, sectionOf_agenda h] at hne
  simp only [ht, ite_true] at hne
  exact classify_moves d1 d2 t hne

end AnthologyAgenda
