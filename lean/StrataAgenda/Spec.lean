import StrataAgenda.Model

namespace StrataAgenda

open Strata

abbrev AgendaFn := List Task → Date → Agenda

def sections (a : Agenda) : List Task := a.overdue ++ a.today ++ a.upcoming ++ a.inbox

def sectionOf (a : Agenda) (t : Task) : Option Section :=
  if t ∈ a.overdue then some .overdue
  else if t ∈ a.today then some .today
  else if t ∈ a.upcoming then some .upcoming
  else if t ∈ a.inbox then some .inbox
  else none

def higher (a b : Priority) : Bool := a.rank < b.rank

def locBefore (a b : Loc) : Bool := a.path < b.path || (a.path == b.path && a.offset < b.offset)

def overduePrecedes (a b : Task) : Bool :=
  match a.due, b.due with
  | some da, some db =>
    before da db || (da == db && (higher a.prio b.prio ||
      (a.prio == b.prio && locBefore a.loc b.loc)))
  | _, _ => false

def todayPrecedes (a b : Task) : Bool :=
  match a.placement, b.placement with
  | some pa, some pb =>
    higher a.prio b.prio || (a.prio == b.prio && (before pa pb ||
      (pa == pb && locBefore a.loc b.loc)))
  | _, _ => false

def upcomingPrecedes (a b : Task) : Bool :=
  match a.placement, b.placement with
  | some pa, some pb =>
    before pa pb || (pa == pb && (higher a.prio b.prio ||
      (a.prio == b.prio && locBefore a.loc b.loc)))
  | _, _ => false

def inboxPrecedes (a b : Task) : Bool :=
  higher a.prio b.prio || (a.prio == b.prio && locBefore a.loc b.loc)

def stage : Section → Nat
  | .upcoming => 0
  | .today => 1
  | .overdue => 2
  | .inbox => 3

def dueBetween (lo hi : Date) (t : Task) : Bool :=
  match t.due with
  | some d => !before d lo && before d hi
  | none => false

def placedBetween (lo hi : Date) (t : Task) : Bool :=
  match t.placement with
  | some p => before lo p && !before hi p
  | none => false

def earlier (a b : Date) : Date := if before b a then b else a

def later (a b : Date) : Date := if before b a then a else b

def Partition (f : AgendaFn) : Prop :=
  ∀ (tasks : List Task) (today : Date) (t : Task), nodupLocs tasks = true →
    (sections (f tasks today)).count t = if t ∈ tasks ∧ t.status = .open_ then 1 else 0

def SectionRules (f : AgendaFn) : Prop :=
  ∀ (tasks : List Task) (today : Date) (t : Task), nodupLocs tasks = true →
    (t ∈ (f tasks today).overdue ↔
      t ∈ tasks ∧ t.status = .open_ ∧ ∃ d, t.due = some d ∧ before d today = true) ∧
    (t ∈ (f tasks today).today ↔
      t ∈ tasks ∧ t.status = .open_ ∧ (∀ d, t.due = some d → before d today = false) ∧
        ∃ p, (t.sched = some p ∨ (t.sched = none ∧ t.due = some p)) ∧ before today p = false) ∧
    (t ∈ (f tasks today).upcoming ↔
      t ∈ tasks ∧ t.status = .open_ ∧ (∀ d, t.due = some d → before d today = false) ∧
        ∃ p, (t.sched = some p ∨ (t.sched = none ∧ t.due = some p)) ∧ before today p = true) ∧
    (t ∈ (f tasks today).inbox ↔
      t ∈ tasks ∧ t.status = .open_ ∧ t.sched = none ∧ t.due = none) ∧
    (f tasks today).inboxFlagged = ((f tasks today).inbox.filter (·.flagged)).length

def Sorted (f : AgendaFn) : Prop :=
  ∀ (tasks : List Task) (today : Date), nodupLocs tasks = true →
    (f tasks today).overdue.Pairwise (fun a b => overduePrecedes a b = true) ∧
    (f tasks today).today.Pairwise (fun a b => todayPrecedes a b = true) ∧
    (f tasks today).upcoming.Pairwise (fun a b => upcomingPrecedes a b = true) ∧
    (f tasks today).inbox.Pairwise (fun a b => inboxPrecedes a b = true)

def PermInvariant (f : AgendaFn) : Prop :=
  ∀ (tasks tasks' : List Task) (today : Date), nodupLocs tasks = true →
    tasks.Perm tasks' → f tasks today = f tasks' today

def monotoneStep : Option Section → Option Section → Bool
  | some s1, some s2 => (s1 == .inbox) == (s2 == .inbox) && decide (stage s1 ≤ stage s2)
  | _, _ => false

def ForwardMonotone (f : AgendaFn) : Prop :=
  ∀ (tasks : List Task) (d1 d2 : Date) (t : Task), nodupLocs tasks = true → t ∈ tasks →
    t.status = .open_ → before d2 d1 = false →
    monotoneStep (sectionOf (f tasks d1) t) (sectionOf (f tasks d2) t) = true

def MovesOnlyAcrossBoundary (f : AgendaFn) : Prop :=
  ∀ (tasks : List Task) (d1 d2 : Date) (t : Task), nodupLocs tasks = true → t ∈ tasks →
    sectionOf (f tasks d1) t ≠ sectionOf (f tasks d2) t →
    dueBetween (earlier d1 d2) (later d1 d2) t = true ∨
      placedBetween (earlier d1 d2) (later d1 d2) t = true

def IndexCorrect (cfg : Config) : Prop :=
  ∀ (init : List Task) (t0 : Date) (ops : List Op), wf init ops = true →
    (run cfg init t0 ops).view = agenda (specRun init t0 ops).1 (specRun init t0 ops).2 ∧
    (run cfg init t0 ops).store = (specRun init t0 ops).1 ∧
    (run cfg init t0 ops).today = (specRun init t0 ops).2

def RefusalExact (cfg : Config) : Prop :=
  ∀ (init : List Task) (t0 : Date) (ops : List Op) (loc : Loc) (a : Action),
    wf init ops = true →
    (((run cfg init t0 ops).optimistic cfg loc a).refusal = some .repeatPastMax ↔
      ∃ t ∈ (specRun init t0 ops).1, t.loc = loc ∧ t.status = .open_ ∧ a = .done ∧
        ∃ r, t.rule = some r ∧
          (overflows (advance ⟨t.sched, t.due⟩ r (specRun init t0 ops).2).sched = true ∨
           overflows (advance ⟨t.sched, t.due⟩ r (specRun init t0 ops).2).due = true))

def SuccessView (cfg : Config) : Prop :=
  ∀ (init : List Task) (t0 : Date) (ops : List Op) (loc : Loc) (a : Action) (i' : Index)
    (prior : Task), wf init ops = true →
    (run cfg init t0 ops).optimistic cfg loc a = .applied i' prior →
    prior ∈ (specRun init t0 ops).1 ∧ prior.loc = loc ∧
    i'.store = (specStep (specRun init t0 ops) (.act loc a true)).1 ∧
    i'.view = agenda (specStep (specRun init t0 ops) (.act loc a true)).1 (specRun init t0 ops).2

def FailRevertExact (cfg : Config) : Prop :=
  ∀ (init : List Task) (t0 : Date) (ops : List Op) (loc : Loc) (a : Action) (i' : Index)
    (prior : Task), wf init ops = true →
    (run cfg init t0 ops).optimistic cfg loc a = .applied i' prior →
    (i'.revert cfg prior).store = (run cfg init t0 ops).store ∧
    (i'.revert cfg prior).view = agenda (specRun init t0 ops).1 (specRun init t0 ops).2

def FailRevertAfterDate (cfg : Config) : Prop :=
  ∀ (init : List Task) (t0 : Date) (ops : List Op) (loc : Loc) (a : Action) (i' : Index)
    (prior : Task) (d : Date), wf init ops = true →
    (run cfg init t0 ops).optimistic cfg loc a = .applied i' prior →
    ((i'.setToday cfg d).revert cfg prior).store = (run cfg init t0 ops).store ∧
    ((i'.setToday cfg d).revert cfg prior).view = agenda (specRun init t0 ops).1 d

end StrataAgenda
