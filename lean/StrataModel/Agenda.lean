import StrataModel.Calendar

namespace Strata

inductive TaskState where
  | open_
  | done
  | cancelled
deriving DecidableEq, Repr

structure Task where
  state : TaskState
  sched : Option Date
  due : Option Date
deriving DecidableEq, Repr

inductive Section where
  | overdue
  | today (daysAgo : Int)
  | upcoming (date : Date)
  | inbox
deriving DecidableEq, Repr

def Task.placement (task : Task) : Option Date :=
  task.sched.or task.due

def classify (task : Task) (today : Date) : Option Section :=
  if task.state ≠ .open_ then none
  else if (task.due.map (fun due => before due today)).getD false then some .overdue
  else
    match task.placement with
    | none => some .inbox
    | some placement =>
      if before today placement then some (.upcoming placement)
      else some (.today (toDays today - toDays placement))

def isOverdue : Option Section → Bool
  | some .overdue => true
  | _ => false

def isToday : Option Section → Bool
  | some (.today _) => true
  | _ => false

def isUpcoming : Option Section → Bool
  | some (.upcoming _) => true
  | _ => false

def isInbox : Option Section → Bool
  | some .inbox => true
  | _ => false

structure Agenda where
  overdue : List Nat
  today : List (Nat × Int)
  upcoming : List (Nat × Date)
  inbox : List Nat

def daysAgoOf (task : Task) (today : Date) : Int :=
  match task.placement with
  | some placement => toDays today - toDays placement
  | none => 0

def dateOf (task : Task) : Date :=
  task.placement.getD ⟨0, 0, 0⟩

def agenda (tasks : List Task) (today : Date) : Agenda :=
  let at_ (i : Nat) : Task := tasks.getD i ⟨.done, none, none⟩
  let indices := List.range tasks.length
  let pick (p : Option Section → Bool) := indices.filter (fun i => p (classify (at_ i) today))
  { overdue := pick isOverdue
    today := (pick isToday).map (fun i => (i, daysAgoOf (at_ i) today))
    upcoming := (pick isUpcoming).map (fun i => (i, dateOf (at_ i)))
    inbox := pick isInbox }

def sectionCount (a : Agenda) (i : Nat) : Nat :=
  a.overdue.count i + (a.today.map Prod.fst).count i + (a.upcoming.map Prod.fst).count i +
    a.inbox.count i

theorem classify_cases (task : Task) (today : Date) :
    (task.state ≠ .open_ ∧ classify task today = none) ∨
    (task.state = .open_ ∧ (∃ due, task.due = some due ∧ before due today = true) ∧
      classify task today = some .overdue) ∨
    (task.state = .open_ ∧ (∀ due, task.due = some due → before due today = false) ∧
      ((task.placement = none ∧ classify task today = some .inbox) ∨
       (∃ p, task.placement = some p ∧ before today p = true ∧
          classify task today = some (.upcoming p)) ∨
       (∃ p, task.placement = some p ∧ before today p = false ∧
          classify task today = some (.today (toDays today - toDays p))))) := by
  rcases task with ⟨st, s, d⟩
  cases st
  · cases d with
    | none =>
      cases s with
      | none => simp [classify, Task.placement, Option.or]
      | some p =>
        cases hp : before today p <;> simp [classify, Task.placement, Option.or, hp]
    | some due =>
      cases hb : before due today
      · cases s with
        | none =>
          cases hp : before today due <;> simp [classify, Task.placement, Option.or, hp, hb]
        | some p =>
          cases hp : before today p <;> simp [classify, Task.placement, Option.or, hp, hb]
      · simp [classify, hb]
  · simp [classify]
  · simp [classify]

theorem classify_none_iff (task : Task) (today : Date) :
    classify task today = none ↔ task.state ≠ .open_ := by
  rcases classify_cases task today with
    ⟨h1, h2⟩ | ⟨h1, _, h2⟩ | ⟨h1, _, ⟨_, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩⟩ <;> simp_all

theorem overdue_iff_task (task : Task) (today : Date) :
    isOverdue (classify task today) = true ↔
      task.state = .open_ ∧ ∃ due, task.due = some due ∧ before due today = true := by
  rcases classify_cases task today with
    ⟨h1, h2⟩ | ⟨h1, h3, h2⟩ | ⟨h1, h3, ⟨_, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩⟩
  · simp_all [isOverdue]
  · simp_all [isOverdue]
  all_goals
    simp only [h2, isOverdue, h1, true_and, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro due hd
    simp [h3 due hd]

theorem upcoming_iff (task : Task) (today date : Date) :
    classify task today = some (.upcoming date) ↔
      task.state = .open_ ∧ (∀ due, task.due = some due → before due today = false) ∧
        task.placement = some date ∧ before today date = true := by
  rcases classify_cases task today with
    ⟨h1, h2⟩ | ⟨h1, ⟨due, hd, hb⟩, h2⟩ | ⟨h1, h3, ⟨hp, h2⟩ | ⟨p, hp, hb, h2⟩ | ⟨p, hp, hb, h2⟩⟩
  · rw [h2]
    constructor
    · intro h
      cases h
    · rintro ⟨h, _⟩
      exact absurd h h1
  · rw [h2]
    constructor
    · intro h
      cases h
    · rintro ⟨_, h, _⟩
      simp [h due hd] at hb
  · rw [h2]
    constructor
    · intro h
      cases h
    · rintro ⟨_, _, hp', _⟩
      rw [hp] at hp'
      cases hp'
  · rw [h2]
    constructor
    · intro h
      cases h
      exact ⟨h1, h3, hp, hb⟩
    · rintro ⟨_, _, hp', _⟩
      rw [hp] at hp'
      cases hp'
      rfl
  · rw [h2]
    constructor
    · intro h
      cases h
    · rintro ⟨_, _, hp', hb'⟩
      rw [hp] at hp'
      cases hp'
      simp [hb] at hb'

theorem today_iff (task : Task) (today : Date) (n : Int) :
    classify task today = some (.today n) ↔
      task.state = .open_ ∧ (∀ due, task.due = some due → before due today = false) ∧
        ∃ p, task.placement = some p ∧ before today p = false ∧ n = toDays today - toDays p := by
  rcases classify_cases task today with
    ⟨h1, h2⟩ | ⟨h1, ⟨due, hd, hb⟩, h2⟩ | ⟨h1, h3, ⟨hp, h2⟩ | ⟨p, hp, hb, h2⟩ | ⟨p, hp, hb, h2⟩⟩
  · rw [h2]
    constructor
    · intro h
      cases h
    · rintro ⟨h, _⟩
      exact absurd h h1
  · rw [h2]
    constructor
    · intro h
      cases h
    · rintro ⟨_, h, _⟩
      simp [h due hd] at hb
  · rw [h2]
    constructor
    · intro h
      cases h
    · rintro ⟨_, _, p', hp', _⟩
      rw [hp] at hp'
      cases hp'
  · rw [h2]
    constructor
    · intro h
      cases h
    · rintro ⟨_, _, p', hp', hb', _⟩
      rw [hp] at hp'
      cases hp'
      simp [hb] at hb'
  · rw [h2]
    constructor
    · intro h
      cases h
      exact ⟨h1, h3, p, hp, hb, rfl⟩
    · rintro ⟨_, _, p', hp', _, rfl⟩
      rw [hp] at hp'
      cases hp'
      rfl

theorem inbox_iff (task : Task) (today : Date) :
    classify task today = some .inbox ↔
      task.state = .open_ ∧ task.sched = none ∧ task.due = none := by
  rcases classify_cases task today with
    ⟨h1, h2⟩ | ⟨h1, ⟨due, hd, hb⟩, h2⟩ | ⟨h1, h3, ⟨hp, h2⟩ | ⟨p, hp, hb, h2⟩ | ⟨p, hp, hb, h2⟩⟩ <;>
    simp_all [Task.placement, Option.or] <;>
    (rcases task with ⟨st, s, d⟩; cases s <;> cases d <;> simp_all)

theorem count_filter_range (n i : Nat) (p : Nat → Bool) (hi : i < n) :
    ((List.range n).filter p).count i = if p i then 1 else 0 := by
  rw [List.Nodup.count (List.nodup_range.filter p)]
  simp [List.mem_filter, hi]

theorem map_fst_pairs {α : Type} (l : List Nat) (f : Nat → α) :
    (l.map (fun i => (i, f i))).map Prod.fst = l := by
  simp [List.map_map, Function.comp_def]

theorem getD_of_lt (tasks : List Task) (i : Nat) (hi : i < tasks.length) :
    tasks.getD i ⟨.done, none, none⟩ = tasks[i] := by
  simp [List.getD, hi]

theorem every_open_task_in_exactly_one_section (tasks : List Task) (today : Date) (i : Nat)
    (hi : i < tasks.length) :
    sectionCount (agenda tasks today) i = if tasks[i].state = .open_ then 1 else 0 := by
  simp only [sectionCount, agenda, map_fst_pairs]
  rw [count_filter_range _ _ _ hi, count_filter_range _ _ _ hi,
    count_filter_range _ _ _ hi, count_filter_range _ _ _ hi, getD_of_lt _ _ hi]
  by_cases ho : tasks[i].state = .open_
  · have hsome : classify tasks[i] today ≠ none := by
      rw [ne_eq, classify_none_iff]
      simpa using ho
    simp only [ho, ite_true]
    cases hc : classify tasks[i] today with
    | none => exact absurd hc hsome
    | some s => cases s <;> simp [isOverdue, isToday, isUpcoming, isInbox]
  · have hnone : classify tasks[i] today = none := (classify_none_iff _ _).2 ho
    simp [ho, hnone, isOverdue, isToday, isUpcoming, isInbox]

theorem out_of_range_index_in_no_section (tasks : List Task) (today : Date) (i : Nat)
    (hi : tasks.length ≤ i) : sectionCount (agenda tasks today) i = 0 := by
  simp only [sectionCount, agenda, map_fst_pairs]
  simp [List.count_eq_zero_of_not_mem, List.mem_filter, List.mem_range, Nat.not_lt.2 hi]

theorem overdue_iff (tasks : List Task) (today : Date) (i : Nat) :
    i ∈ (agenda tasks today).overdue ↔
      ∃ h : i < tasks.length, tasks[i].state = .open_ ∧
        ∃ due, tasks[i].due = some due ∧ before due today = true := by
  simp only [agenda, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hi, hc⟩
    rw [getD_of_lt _ _ hi, overdue_iff_task] at hc
    exact ⟨hi, hc⟩
  · rintro ⟨hi, hc⟩
    rw [getD_of_lt _ _ hi, overdue_iff_task]
    exact ⟨hi, hc⟩

theorem today_section_iff (tasks : List Task) (today : Date) (i : Nat) (n : Int) :
    (i, n) ∈ (agenda tasks today).today ↔
      ∃ h : i < tasks.length, classify tasks[i] today = some (.today n) := by
  simp only [agenda, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, ⟨hj, hc⟩, rfl, rfl⟩
    rw [getD_of_lt _ _ hj] at hc ⊢
    refine ⟨hj, ?_⟩
    cases h : classify tasks[j] today with
    | none => simp [h, isToday] at hc
    | some s =>
      cases s <;> simp [h, isToday] at hc
      rename_i k
      have := (today_iff _ _ _).1 h
      obtain ⟨_, _, p, hp, _, rfl⟩ := this
      simp [daysAgoOf, hp]
  · rintro ⟨hi, hc⟩
    refine ⟨i, ⟨hi, ?_⟩, rfl, ?_⟩
    · rw [getD_of_lt _ _ hi, hc]
      rfl
    · rw [getD_of_lt _ _ hi]
      obtain ⟨_, _, p, hp, _, rfl⟩ := (today_iff _ _ _).1 hc
      simp [daysAgoOf, hp]

theorem upcoming_section_iff (tasks : List Task) (today : Date) (i : Nat) (date : Date) :
    (i, date) ∈ (agenda tasks today).upcoming ↔
      ∃ h : i < tasks.length, classify tasks[i] today = some (.upcoming date) := by
  simp only [agenda, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, ⟨hj, hc⟩, rfl, rfl⟩
    rw [getD_of_lt _ _ hj] at hc ⊢
    refine ⟨hj, ?_⟩
    cases h : classify tasks[j] today with
    | none => simp [h, isUpcoming] at hc
    | some s =>
      cases s <;> simp [h, isUpcoming] at hc
      rename_i k
      obtain ⟨_, _, hp, _⟩ := (upcoming_iff _ _ _).1 h
      simp [dateOf, hp]
  · rintro ⟨hi, hc⟩
    refine ⟨i, ⟨hi, ?_⟩, rfl, ?_⟩
    · rw [getD_of_lt _ _ hi, hc]
      rfl
    · rw [getD_of_lt _ _ hi]
      obtain ⟨_, _, hp, _⟩ := (upcoming_iff _ _ _).1 hc
      simp [dateOf, hp]

theorem inbox_section_iff (tasks : List Task) (today : Date) (i : Nat) :
    i ∈ (agenda tasks today).inbox ↔
      ∃ h : i < tasks.length, classify tasks[i] today = some .inbox := by
  simp only [agenda, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hi, hc⟩
    rw [getD_of_lt _ _ hi] at hc
    refine ⟨hi, ?_⟩
    cases h : classify tasks[i] today with
    | none => simp [h, isInbox] at hc
    | some s => cases s <;> simp_all [isInbox]
  · rintro ⟨hi, hc⟩
    rw [getD_of_lt _ _ hi, hc]
    exact ⟨hi, rfl⟩

end Strata
