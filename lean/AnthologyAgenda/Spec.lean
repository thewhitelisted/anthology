import AnthologyAgenda.Model

namespace AnthologyAgenda

open Anthology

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
  | some d => !before d lo && !before hi d
  | none => false

def placedBetween (lo hi : Date) (t : Task) : Bool :=
  match t.placement with
  | some p => before lo p && !before hi p
  | none => false

def earlier (a b : Date) : Date := if before b a then b else a

def later (a b : Date) : Date := if before b a then a else b

def countFlagged (l : List Task) : Nat := (l.filter (·.flagged)).length

def Partition (f : AgendaFn) : Prop :=
  ∀ (tasks : List Task) (today : Date) (t : Task), nodupLocs tasks = true →
    (sections (f tasks today)).count t = if t ∈ tasks ∧ t.status = .open_ then 1 else 0

def SectionRules (f : AgendaFn) : Prop :=
  ∀ (tasks : List Task) (today : Date) (t : Task), nodupLocs tasks = true →
    (t ∈ (f tasks today).overdue ↔
      t ∈ tasks ∧ t.status = .open_ ∧ ∃ d, t.due = some d ∧ before d today = true) ∧
    (t ∈ (f tasks today).today ↔
      t ∈ tasks ∧ t.status = .open_ ∧ (∀ d, t.due = some d → before d today = false) ∧
        (t.due = some today ∨
          ∃ p, (t.sched = some p ∨ (t.sched = none ∧ t.due = some p)) ∧ before today p = false)) ∧
    (t ∈ (f tasks today).upcoming ↔
      t ∈ tasks ∧ t.status = .open_ ∧ (∀ d, t.due = some d → before today d = true) ∧
        ∃ p, (t.sched = some p ∨ (t.sched = none ∧ t.due = some p)) ∧ before today p = true) ∧
    (t ∈ (f tasks today).inbox ↔
      t ∈ tasks ∧ t.status = .open_ ∧ t.sched = none ∧ t.due = none) ∧
    (f tasks today).overdueFlagged = countFlagged (f tasks today).overdue ∧
    (f tasks today).todayFlagged = countFlagged (f tasks today).today ∧
    (f tasks today).upcomingFlagged = countFlagged (f tasks today).upcoming ∧
    (f tasks today).inboxFlagged = countFlagged (f tasks today).inbox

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
    (run cfg init t0 ops).view =
      agenda (specRun init t0 ops).display (specRun init t0 ops).today ∧
    (run cfg init t0 ops).store = (specRun init t0 ops).display ∧
    (run cfg init t0 ops).today = (specRun init t0 ops).today

def RefusalExact (cfg : Config) : Prop :=
  ∀ (init : List Task) (t0 : Date) (ops : List Op) (loc : Loc) (a : Action),
    wf init ops = true →
    (((run cfg init t0 ops).optimistic cfg loc a).refusal = some .repeatPastMax ↔
      ∃ t ∈ (specRun init t0 ops).display, t.loc = loc ∧ t.status = .open_ ∧ a = .done ∧
        ∃ r, t.rule = some r ∧
          (overflows (advance ⟨t.sched, t.due⟩ r (specRun init t0 ops).today).sched = true ∨
           overflows (advance ⟨t.sched, t.due⟩ r (specRun init t0 ops).today).due = true)) ∧
    (((run cfg init t0 ops).optimistic cfg loc a).refusal = some .deferPastMax ↔
      ∃ t ∈ (specRun init t0 ops).display, t.loc = loc ∧ t.status = .open_ ∧ a = .deferDay ∧
        overflows (some (nextDay (deferBase (specRun init t0 ops).today t))) = true)

def SuccessView (cfg : Config) : Prop :=
  ∀ (init : List Task) (t0 : Date) (ops : List Op) (loc : Loc) (a : Action) (t' : Task),
    wf init ops = true →
    actOn true true (specRun init t0 ops).display (specRun init t0 ops).today loc a = .updated t' →
    ((run cfg init t0 ops).optimistic cfg loc a).isApplied = true ∧
    (run cfg init t0 (ops ++ [.act loc a])).store =
      replaceLoc (specRun init t0 ops).display t' ∧
    (run cfg init t0 (ops ++ [.act loc a])).view =
      agenda (replaceLoc (specRun init t0 ops).display t') (specRun init t0 ops).today

def ownSuccessDisplay (s : State) (f : Nat) (ts : List Task) (e : Edit) : List Task :=
  (s.disk.filter (fun x => x.loc.path != f) ++ ts).map
    (fun x => replayAt (s.pending.filterMap (remapPending f e ts)) x.loc x)

def SuccessReparse (cfg : Config) : Prop :=
  ∀ (init : List Task) (t0 : Date) (ops mid : List Op) (loc : Loc) (a : Action) (t' : Task)
    (f : Nat) (ts : List Task) (e : Edit),
    wf init (ops ++ mid ++ [.file f ts]) = true → mid.all Op.isFileOrDate = true →
    actOn true true (specRun init t0 ops).display (specRun init t0 ops).today loc a = .updated t' →
    f = loc.path →
    (run cfg init t0
        (ops ++ .act loc a :: mid ++ [.resolve (specRun init t0 ops).nextId (.ok f ts e)])).view =
      agenda (ownSuccessDisplay (specRun init t0 (ops ++ mid)) f ts e)
        (specRun init t0 (ops ++ mid)).today ∧
    (run cfg init t0
        (ops ++ .act loc a :: mid ++ [.resolve (specRun init t0 ops).nextId (.ok f ts e)])).store =
      ownSuccessDisplay (specRun init t0 (ops ++ mid)) f ts e

def SucceedWrongPathNoOp (cfg : Config) : Prop :=
  ∀ (init : List Task) (t0 : Date) (ops mid : List Op) (loc : Loc) (a : Action) (t' : Task)
    (f : Nat) (ts : List Task) (e : Edit),
    wf init (ops ++ mid ++ [.file f ts]) = true → mid.all Op.isFileOrDate = true →
    actOn true true (specRun init t0 ops).display (specRun init t0 ops).today loc a = .updated t' →
    f ≠ loc.path →
    let beforeRun := run cfg init t0 (ops ++ .act loc a :: mid)
    let afterRun := run cfg init t0
      (ops ++ .act loc a :: mid ++ [.resolve (specRun init t0 ops).nextId (.ok f ts e)])
    afterRun.view = beforeRun.view ∧
    afterRun.store = beforeRun.store ∧
    afterRun.today = beforeRun.today

def RemapTextGuard (rp : Nat → Edit → List Task → Pending → Option Pending) : Prop :=
  ∀ (f : Nat) (e : Edit) (ts : List Task) (p : Pending) (o : Nat) (x : Task),
    fileWF f ts = true → p.loc.path = f → e.remap p.loc.offset = some o →
    x ∈ ts → x.loc = ⟨f, o⟩ → x.text ≠ p.text →
    rp f e ts p = none

def SuccessDropsTextMismatch (cfg : Config) : Prop :=
  ∀ (init : List Task) (t0 : Date) (loc1 loc2 : Loc) (a1 a2 : Action) (t1' t2' x : Task)
    (ts : List Task) (e : Edit) (o : Nat),
    wf init [.file loc1.path ts] = true →
    loc1.path = loc2.path → loc1 ≠ loc2 →
    actOn true true (specRun init t0 []).display t0 loc1 a1 = .updated t1' →
    actOn true true (specRun init t0 [.act loc1 a1]).display t0 loc2 a2 = .updated t2' →
    e.remap loc2.offset = some o →
    x ∈ ts → x.loc = ⟨loc1.path, o⟩ → x.text ≠ t2'.text →
    (run cfg init t0 [.act loc1 a1, .act loc2 a2, .resolve 0 (.ok loc1.path ts e)]).store.find?
      (fun y => y.loc == x.loc) = some x

def RemapStrictMono (rm : Edit → Nat → Option Nat) : Prop :=
  ∀ (e : Edit) (o1 o2 r1 r2 : Nat),
    rm e o1 = some r1 → rm e o2 = some r2 → o1 < o2 → r1 < r2

def RemapInjective (rm : Edit → Nat → Option Nat) : Prop :=
  ∀ (e : Edit) (o1 o2 r : Nat),
    rm e o1 = some r → rm e o2 = some r → o1 = o2

def RemapDeletedSpan (rm : Edit → Nat → Option Nat) : Prop :=
  ∀ (e : Edit) (o : Nat),
    e.newLen = 0 → e.start ≤ o → o < e.start + e.oldLen → rm e o = none

def FailRevertExact (cfg : Config) : Prop :=
  ∀ (init : List Task) (t0 : Date) (ops mid : List Op) (stack : List Action) (loc : Loc) (a : Action)
    (t' : Task),
    wf init (ops ++ mid) = true → mid.all Op.isFileOrDate = true →
    actOn true true (specRun init t0 ops).display (specRun init t0 ops).today loc a = .updated t' →
    (run cfg init t0 (ops ++ .act loc a :: stack.map (Op.act loc) ++ mid ++
        [.resolve (specRun init t0 ops).nextId .fail])).view =
      agenda (specRun init t0 (ops ++ mid)).display (specRun init t0 (ops ++ mid)).today ∧
    (run cfg init t0 (ops ++ .act loc a :: stack.map (Op.act loc) ++ mid ++
        [.resolve (specRun init t0 ops).nextId .fail])).store =
      (specRun init t0 (ops ++ mid)).display

def FailRevertAfterDate (cfg : Config) : Prop :=
  ∀ (init : List Task) (t0 : Date) (ops : List Op) (loc : Loc) (a : Action) (t' : Task) (d : Date),
    wf init ops = true →
    actOn true true (specRun init t0 ops).display (specRun init t0 ops).today loc a = .updated t' →
    (run cfg init t0
        (ops ++ [.act loc a, .date d, .resolve (specRun init t0 ops).nextId .fail])).store =
      (specRun init t0 ops).display ∧
    (run cfg init t0
        (ops ++ [.act loc a, .date d, .resolve (specRun init t0 ops).nextId .fail])).view =
      agenda (specRun init t0 ops).display d

abbrev ActionFn := Date → Task → Action → Local

def DeferOneDay (app : ActionFn) : Prop :=
  ∀ (today : Date) (t : Task),
    let next := nextDay (later (t.sched.getD today) today)
    (app today t .deferDay = .refused .deferPastMax ↔ before maxDate next = true) ∧
    (before maxDate next = false → app today t .deferDay = .updated { t with sched := some next })

def TokenRemoval (app : ActionFn) : Prop :=
  ∀ (today : Date) (t : Task),
    (t.invalid = 0 → app today t .removeInvalid = .refused .noSuchToken) ∧
    (t.invalid ≠ 0 → app today t .removeInvalid = .updated { t with invalid := t.invalid - 1 }) ∧
    (t.pastMax = false → app today t .removeRepeat = .refused .noSuchToken) ∧
    (t.pastMax = true → app today t .removeRepeat = .updated { t with rule := none, pastMax := false }) ∧
    (∀ a t', (a = .removeInvalid ∨ a = .removeRepeat) → app today t a = .updated t' →
      classify today t' = classify today t)

end AnthologyAgenda
