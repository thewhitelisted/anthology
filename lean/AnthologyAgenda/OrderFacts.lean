import AnthologyAgenda.DateFacts
import AnthologyAgenda.Pure

namespace AnthologyAgenda

open Anthology

def RanksFromHighToLow (rank : Priority → Nat) : Prop :=
  rank .high < rank .med ∧ rank .med < rank .none_ ∧ rank .none_ < rank .low

theorem rank_from_high_to_low : RanksFromHighToLow Priority.rank := by
  unfold RanksFromHighToLow
  decide

def ListsEachPriorityByRank (order : List Priority) : Prop :=
  (∀ p, p ∈ order) ∧ order.Pairwise (fun a b => a.rank < b.rank)

theorem rankOrder_lists_each_priority : ListsEachPriorityByRank rankOrder := by
  refine ⟨fun p => ?_, by decide⟩
  cases p <;> decide

def HasOneSetPerPriority (set : Index → Priority → List Task) : Prop :=
  ∀ i : Index, set i .high = i.todayHigh ∧ set i .med = i.todayMed ∧ set i .none_ = i.todayNone ∧
    set i .low = i.todayLow

theorem todaySet_has_one_set_per_priority : HasOneSetPerPriority Index.todaySet := fun _ =>
  ⟨rfl, rfl, rfl, rfl⟩

def ShowsTheSetsFromHighToLow (view : Index → Agenda) : Prop :=
  ∀ i : Index, view i = ⟨i.overdue, i.todayHigh ++ i.todayMed ++ i.todayNone ++ i.todayLow, i.upcoming,
    i.inbox, i.overdueFlagged, i.todayFlagged, i.upcomingFlagged, i.inboxFlagged⟩

theorem view_shows_the_sets : ShowsTheSetsFromHighToLow Index.view := fun i => by
  simp [Index.view, rankOrder, Index.todaySet]

def HasAnInvalidTokenOrRepeatPastMax (flagged : Task → Bool) : Prop :=
  ∀ t : Task, flagged t = true ↔ 0 < t.invalid ∨ t.pastMax = true

theorem flagged_has_an_invalid_token_or_repeat_past_max :
    HasAnInvalidTokenOrRepeatPastMax Task.flagged := by
  intro t
  simp [Task.flagged, Nat.pos_iff_ne_zero]

def IsSchedOrElseDue (placement : Task → Option Date) : Prop :=
  ∀ t : Task, (∀ date, t.sched = some date → placement t = some date) ∧
    (t.sched = none → placement t = t.due)

theorem placement_is_sched_or_else_due : IsSchedOrElseDue Task.placement := by
  intro t
  exact ⟨fun _ h => by simp [Task.placement, h], fun h => by simp [Task.placement, h]⟩

def WasDueBeforeToday (past : Date → Task → Bool) : Prop :=
  ∀ (today : Date) (t : Task), past today t = true ↔ ∃ date, t.due = some date ∧ before date today = true

theorem pastDue_was_due_before_today : WasDueBeforeToday pastDue := by
  intro today t
  cases h : t.due <;> simp [pastDue, h]

def IsDueToday (due : Date → Task → Bool) : Prop :=
  ∀ (today : Date) (t : Task), due today t = true ↔ t.due = some today

theorem dueOn_is_due_today : IsDueToday dueOn := fun _ _ => by simp [dueOn]

def PutsATaskInItsSection (section_ : Date → Task → Option Section) : Prop :=
  ∀ (today : Date) (t : Task),
    (section_ today t = none ↔ t.status ≠ .open_) ∧
    (section_ today t = some .overdue ↔
      t.status = .open_ ∧ ∃ date, t.due = some date ∧ before date today = true) ∧
    (section_ today t = some .today ↔
      t.status = .open_ ∧ (∀ date, t.due = some date → before date today = false) ∧
        (t.due = some today ∨
          ∃ p, (t.sched = some p ∨ (t.sched = none ∧ t.due = some p)) ∧ before today p = false)) ∧
    (section_ today t = some .upcoming ↔
      t.status = .open_ ∧ (∀ date, t.due = some date → before today date = true) ∧
        ∃ p, (t.sched = some p ∨ (t.sched = none ∧ t.due = some p)) ∧ before today p = true) ∧
    (section_ today t = some .inbox ↔ t.status = .open_ ∧ t.sched = none ∧ t.due = none)

theorem classify_puts_a_task_in_its_section : PutsATaskInItsSection classify := fun today t =>
  ⟨classify_none_iff today t, classify_overdue_iff today t, classify_today_iff today t,
    classify_upcoming_iff today t, classify_inbox_iff today t⟩

def ComparesTheFirstDifference (less : List Int → List Int → Bool) : Prop :=
  ∀ a b : List Int, less a b = true ↔ (∃ more, more ≠ [] ∧ b = a ++ more) ∨
    ∃ same x y as bs, a = same ++ x :: as ∧ b = same ++ y :: bs ∧ x < y

theorem lexLt_compares_the_first_difference : ComparesTheFirstDifference lexLt := by
  intro a b
  constructor
  · intro h
    induction a generalizing b with
    | nil =>
      cases b with
      | nil => cases h
      | cons y bs => exact .inl ⟨y :: bs, by simp, rfl⟩
    | cons x as ih =>
      cases b with
      | nil => cases h
      | cons y bs =>
        simp only [lexLt_cons, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with less | ⟨rfl, rest⟩
        · exact .inr ⟨[], x, y, as, bs, rfl, rfl, less⟩
        · rcases ih _ rest with ⟨more, some_, rfl⟩ | ⟨same, u, v, us, vs, rfl, rfl, less⟩
          · exact .inl ⟨more, some_, rfl⟩
          · exact .inr ⟨x :: same, u, v, us, vs, rfl, rfl, less⟩
  · rintro (⟨more, some_, rfl⟩ | ⟨same, x, y, as, bs, rfl, rfl, less⟩)
    · have := lexLt_append_same a [] more
      rw [List.append_nil] at this
      rw [this]
      cases more with
      | nil => exact absurd rfl some_
      | cons _ _ => rfl
    · simp [lexLt_append_same, lexLt_cons, less]

def IsAllZero (date : Date) : Prop := date.y = 0 ∧ date.m = 0 ∧ date.d = 0

theorem noDate_is_all_zero : IsAllZero noDate := ⟨rfl, rfl, rfl⟩

def SortsFirst {α : Type} (less same : α → α → Prop) (key : α → List Int) : Prop :=
  ∀ a b restOfA restOfB, lexLt (key a ++ restOfA) (key b ++ restOfB) = true ↔
    less a b ∨ (same a b ∧ lexLt restOfA restOfB = true)

def SortsByDate (key : Date → List Int) : Prop := SortsFirst (fun a b => before a b = true) Eq key

theorem dateKey_sorts_by_date : SortsByDate dateKey := by
  intro a b r s
  simp only [dateKey, List.cons_append, List.nil_append, lexLt_cons, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, before_iff, date_eq_iff]
  by_cases h : lexLt r s = true <;> simp [h] <;> omega

def SortsByPathThenOffset (key : Loc → List Int) : Prop :=
  SortsFirst (fun a b => a.path < b.path ∨ (a.path = b.path ∧ a.offset < b.offset)) Eq key

theorem locKey_sorts_by_path_then_offset : SortsByPathThenOffset locKey := by
  rintro ⟨p, o⟩ ⟨q, u⟩ r s
  simp only [locKey, List.cons_append, List.nil_append, lexLt_cons, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Loc.mk.injEq]
  by_cases h : lexLt r s = true <;> simp [h] <;> omega

def SortsByPriority (key : Task → List Int) : Prop :=
  SortsFirst (fun a b => a.prio.rank < b.prio.rank) (fun a b => a.prio = b.prio) key

theorem rankKey_sorts_by_priority : SortsByPriority rankKey := by
  intro a b r s
  simp only [rankKey, List.cons_append, List.nil_append, lexLt_cons, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ← rank_eq_iff]
  by_cases h : lexLt r s = true <;> simp [h] <;> omega

def SortsTheOverdue (key : Task → List Int) : Prop :=
  ∀ a b : Task, a.due.isSome → b.due.isSome → lexLt (key a) (key b) = overduePrecedes a b

theorem overdueKey_sorts_the_overdue : SortsTheOverdue overdueKey := by
  intro a b ha hb
  obtain ⟨da, ha⟩ := Option.isSome_iff_exists.1 ha
  obtain ⟨db, hb⟩ := Option.isSome_iff_exists.1 hb
  rw [Bool.eq_iff_iff]
  simp only [overdueKey, ha, hb, overduePrecedes, dateKey, rankKey, locKey, Option.getD_some,
    List.cons_append, List.nil_append, lexLt_cons, lexLt, Bool.or_false, Bool.and_false, higher,
    locBefore, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, before_iff,
    date_eq_iff, ← rank_eq_iff]
  omega

def SortsTheUpcoming (key : Task → List Int) : Prop :=
  ∀ a b : Task, a.placement.isSome → b.placement.isSome →
    lexLt (key a) (key b) = upcomingPrecedes a b

theorem upcomingKey_sorts_the_upcoming : SortsTheUpcoming upcomingKey := by
  intro a b ha hb
  obtain ⟨da, ha⟩ := Option.isSome_iff_exists.1 ha
  obtain ⟨db, hb⟩ := Option.isSome_iff_exists.1 hb
  rw [Bool.eq_iff_iff]
  simp only [upcomingKey, ha, hb, upcomingPrecedes, dateKey, rankKey, locKey, Option.getD_some,
    List.cons_append, List.nil_append, lexLt_cons, lexLt, Bool.or_false, Bool.and_false, higher,
    locBefore, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, before_iff,
    date_eq_iff, ← rank_eq_iff]
  omega

def SortsTheInbox (key : Task → List Int) : Prop :=
  ∀ a b : Task, lexLt (key a) (key b) = inboxPrecedes a b

theorem inboxKey_sorts_the_inbox : SortsTheInbox inboxKey := by
  intro a b
  rw [Bool.eq_iff_iff]
  simp only [inboxKey, inboxPrecedes, rankKey, locKey, List.cons_append, List.nil_append, lexLt_cons,
    lexLt, Bool.or_false, Bool.and_false, higher, locBefore, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, ← rank_eq_iff]
  omega

def InsertsBeforeTheFirstLater
    (insert : (Task → List Int) → Task → List Task → List Task) : Prop :=
  ∀ (key : Task → List Int) (t : Task) (earlier : List Task),
    (∀ x ∈ earlier, lexLt (key t) (key x) = false ∧ key t ≠ key x) →
    insert key t earlier = earlier ++ [t] ∧ ∀ x later,
      (lexLt (key t) (key x) = true →
        insert key t (earlier ++ x :: later) = earlier ++ t :: x :: later) ∧
      (key t = key x → insert key t (earlier ++ x :: later) = earlier ++ t :: later)

theorem insertBy_inserts_before_the_first_later : InsertsBeforeTheFirstLater insertBy := by
  intro key t earlier before_
  induction earlier with
  | nil =>
    refine ⟨rfl, fun x later => ⟨fun h => by simp [insertBy, h], fun h => ?_⟩⟩
    simp [insertBy, h, lexLt_irrefl]
  | cons y ys ih =>
    obtain ⟨no, other⟩ := before_ y (by simp)
    obtain ⟨last, rest⟩ := ih (fun x hx => before_ x (by simp [hx]))
    refine ⟨by simp [insertBy, no, other, last], fun x later => ⟨fun h => ?_, fun h => ?_⟩⟩
    · simp [insertBy, no, other, (rest x later).1 h]
    · simp [insertBy, no, other, (rest x later).2 h]

def IsTheAgenda (f : AgendaFn) : Prop := Partition f ∧ SectionRules f ∧ Sorted f

theorem agenda_is_the_agenda : IsTheAgenda agenda :=
  ⟨agenda_partition_proof, agenda_section_rules_proof, agenda_sorted_proof⟩

end AnthologyAgenda
