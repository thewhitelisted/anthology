import StrataModel.Repeat

namespace StrataAgenda

open Strata

inductive Status where
  | open_
  | done
  | cancelled
deriving DecidableEq, Repr

inductive Priority where
  | high
  | med
  | none_
  | low
deriving DecidableEq, Repr

def Priority.rank : Priority → Nat
  | .high => 0
  | .med => 1
  | .none_ => 2
  | .low => 3

def rankOrder : List Priority := [.high, .med, .none_, .low]

structure Loc where
  path : Nat
  offset : Nat
deriving DecidableEq, Repr

structure Task where
  loc : Loc
  status : Status
  prio : Priority
  sched : Option Date
  due : Option Date
  rule : Option Rule
  flagged : Bool
deriving DecidableEq, Repr

def Task.placement (t : Task) : Option Date := t.sched.or t.due

inductive Section where
  | overdue
  | today
  | upcoming
  | inbox
deriving DecidableEq, Repr

def pastDue (today : Date) (t : Task) : Bool :=
  match t.due with
  | some d => before d today
  | none => false

def classify (today : Date) (t : Task) : Option Section :=
  if t.status ≠ .open_ then none
  else if pastDue today t then some .overdue
  else match t.placement with
    | none => some .inbox
    | some p => if before today p then some .upcoming else some .today

def inSection (today : Date) (s : Section) (t : Task) : Bool := classify today t == some s

def dateKey (d : Date) : List Int := [d.y, d.m, d.d]

def locKey (l : Loc) : List Int := [l.path, l.offset]

def rankKey (t : Task) : List Int := [t.prio.rank]

def noDate : Date := ⟨0, 0, 0⟩

def overdueKey (t : Task) : List Int :=
  dateKey (t.due.getD noDate) ++ rankKey t ++ locKey t.loc

def todayFullKey (t : Task) : List Int :=
  rankKey t ++ dateKey (t.placement.getD noDate) ++ locKey t.loc

def todayRankKey (t : Task) : List Int :=
  dateKey (t.placement.getD noDate) ++ locKey t.loc

def upcomingKey (t : Task) : List Int :=
  dateKey (t.placement.getD noDate) ++ rankKey t ++ locKey t.loc

def inboxKey (t : Task) : List Int := rankKey t ++ locKey t.loc

def dueAuxKey (t : Task) : List Int := dateKey (t.due.getD noDate) ++ locKey t.loc

def lexLt : List Int → List Int → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && lexLt as bs)

def insertBy (key : Task → List Int) (t : Task) : List Task → List Task
  | [] => [t]
  | x :: xs =>
    if lexLt (key t) (key x) then t :: x :: xs
    else if key t == key x then t :: xs
    else x :: insertBy key t xs

def sortBy (key : Task → List Int) (l : List Task) : List Task := l.foldr (insertBy key) []

def eraseLoc (l : Loc) (xs : List Task) : List Task := xs.filter (fun x => x.loc != l)

structure Agenda where
  overdue : List Task
  today : List Task
  upcoming : List Task
  inbox : List Task
  inboxFlagged : Nat
deriving DecidableEq, Repr

def agenda (tasks : List Task) (today : Date) : Agenda :=
  let pick (s : Section) := tasks.filter (inSection today s)
  { overdue := sortBy overdueKey (pick .overdue)
    today := sortBy todayFullKey (pick .today)
    upcoming := sortBy upcomingKey (pick .upcoming)
    inbox := sortBy inboxKey (pick .inbox)
    inboxFlagged := ((pick .inbox).filter (·.flagged)).length }

inductive Action where
  | done
  | defer (to : Date)
  | cancel
deriving DecidableEq, Repr

inductive Refusal where
  | notOnAgenda
  | repeatPastMax
deriving DecidableEq, Repr

inductive Local where
  | refused (r : Refusal)
  | updated (t : Task)
deriving DecidableEq, Repr

def overflows : Option Date → Bool
  | some d => before maxDate d
  | none => false

def applyAction (checkDue : Bool) (today : Date) (t : Task) : Action → Local
  | .done =>
    match t.rule with
    | none => .updated { t with status := .done }
    | some r =>
      let next := advance ⟨t.sched, t.due⟩ r today
      if overflows next.sched || (checkDue && overflows next.due) then .refused .repeatPastMax
      else .updated { t with sched := next.sched, due := next.due }
  | .defer d => .updated { t with sched := some d }
  | .cancel => .updated { t with status := .cancelled }

def replaceLoc (tasks : List Task) (t : Task) : List Task :=
  tasks.map (fun x => if x.loc = t.loc then t else x)

def actOn (checkDue : Bool) (tasks : List Task) (today : Date) (loc : Loc) (a : Action) : Local :=
  match tasks.find? (fun x => x.loc == loc) with
  | none => .refused .notOnAgenda
  | some t => if t.status ≠ .open_ then .refused .notOnAgenda else applyAction checkDue today t a

inductive Op where
  | file (path : Nat) (tasks : List Task)
  | date (today : Date)
  | act (loc : Loc) (a : Action) (writeOk : Bool)
deriving Repr

def specStep (s : List Task × Date) : Op → List Task × Date
  | .file f ts => (s.1.filter (fun x => x.loc.path != f) ++ ts, s.2)
  | .date d => (s.1, d)
  | .act loc a ok =>
    match actOn true s.1 s.2 loc a with
    | .updated t => if ok then (replaceLoc s.1 t, s.2) else s
    | .refused _ => s

def specRun (tasks : List Task) (today : Date) (ops : List Op) : List Task × Date :=
  ops.foldl specStep (tasks, today)

def nodupLocs (tasks : List Task) : Bool := decide ((tasks.map (·.loc)).Nodup)

def opWF : Op → Bool
  | .file f ts => ts.all (fun x => x.loc.path == f) && nodupLocs ts
  | .date _ => true
  | .act _ _ _ => true

def wf (tasks : List Task) (ops : List Op) : Bool := nodupLocs tasks && ops.all opWF

inductive UpcomingOrder where
  | dateFirst
  | rankFirst
deriving DecidableEq, Repr

inductive DueRange where
  | closedOpen
  | openClosed
deriving DecidableEq, Repr

inductive Revert where
  | full
  | storeOnly
  | keep
deriving DecidableEq, Repr

structure Config where
  backward : Bool := true
  eraseRemoved : Bool := true
  upcomingOrder : UpcomingOrder := .dateFirst
  dueRange : DueRange := .closedOpen
  revert : Revert := .full
  checkDue : Bool := true
  rowErasesOld : Bool := true
deriving DecidableEq, Repr

def Config.upcomingKey (cfg : Config) (t : Task) : List Int :=
  match cfg.upcomingOrder with
  | .dateFirst => StrataAgenda.upcomingKey t
  | .rankFirst => rankKey t ++ dateKey (t.placement.getD noDate) ++ locKey t.loc

structure Index where
  today : Date
  store : List Task
  overdue : List Task
  todayHigh : List Task
  todayMed : List Task
  todayNone : List Task
  todayLow : List Task
  upcoming : List Task
  inbox : List Task
  inboxFlagged : Nat
  dueAux : List Task

def Index.empty (today : Date) : Index := ⟨today, [], [], [], [], [], [], [], [], 0, []⟩

def Index.todaySet (i : Index) : Priority → List Task
  | .high => i.todayHigh
  | .med => i.todayMed
  | .none_ => i.todayNone
  | .low => i.todayLow

def Index.setTodaySet (i : Index) (p : Priority) (l : List Task) : Index :=
  match p with
  | .high => { i with todayHigh := l }
  | .med => { i with todayMed := l }
  | .none_ => { i with todayNone := l }
  | .low => { i with todayLow := l }

def Index.view (i : Index) : Agenda :=
  { overdue := i.overdue
    today := rankOrder.flatMap i.todaySet
    upcoming := i.upcoming
    inbox := i.inbox
    inboxFlagged := i.inboxFlagged }

def flagCount (t : Task) : Nat := if t.flagged then 1 else 0

def Index.placeSection (cfg : Config) (i : Index) (t : Task) : Index :=
  match classify i.today t with
  | none => i
  | some .overdue => { i with overdue := insertBy overdueKey t i.overdue }
  | some .today => i.setTodaySet t.prio (insertBy todayRankKey t (i.todaySet t.prio))
  | some .upcoming => { i with upcoming := insertBy cfg.upcomingKey t i.upcoming }
  | some .inbox =>
    { i with inbox := insertBy inboxKey t i.inbox, inboxFlagged := i.inboxFlagged + flagCount t }

def Index.unplaceSection (i : Index) (t : Task) : Index :=
  match classify i.today t with
  | none => i
  | some .overdue => { i with overdue := eraseLoc t.loc i.overdue }
  | some .today => i.setTodaySet t.prio (eraseLoc t.loc (i.todaySet t.prio))
  | some .upcoming => { i with upcoming := eraseLoc t.loc i.upcoming }
  | some .inbox =>
    { i with inbox := eraseLoc t.loc i.inbox, inboxFlagged := i.inboxFlagged - flagCount t }

def hasAux (t : Task) : Bool := t.status == .open_ && t.due.isSome

def Index.addTask (cfg : Config) (i : Index) (t : Task) : Index :=
  let i := i.placeSection cfg t
  if hasAux t then { i with dueAux := insertBy dueAuxKey t i.dueAux } else i

def Index.removeTask (i : Index) (t : Task) : Index :=
  let i := i.unplaceSection t
  if hasAux t then { i with dueAux := eraseLoc t.loc i.dueAux } else i

def Index.applyFile (cfg : Config) (i : Index) (f : Nat) (new : List Task) : Index :=
  let old := i.store.filter (fun x => x.loc.path == f)
  let removed := old.filter (fun x => !new.contains x)
  let added := new.filter (fun x => !old.contains x)
  let i := if cfg.eraseRemoved then removed.foldl Index.removeTask i else i
  let i := added.foldl (Index.addTask cfg) i
  { i with store := i.store.filter (fun x => x.loc.path != f) ++ new }

def dueHit (cfg : Config) (lo hi : Date) (t : Task) : Bool :=
  match t.due with
  | none => false
  | some d =>
    match cfg.dueRange with
    | .closedOpen => !before d lo && before d hi
    | .openClosed => before lo d && !before hi d

def placementHit (lo hi : Date) (t : Task) : Bool :=
  match t.placement with
  | none => false
  | some p => before lo p && !before hi p

def Index.movers (cfg : Config) (i : Index) (new : Date) : List Task :=
  let back := before new i.today
  let lo := if back then new else i.today
  let hi := if back then i.today else new
  i.dueAux.filter (dueHit cfg lo hi) ++
    (rankOrder.flatMap i.todaySet ++ i.upcoming).filter (placementHit lo hi)

def Index.setToday (cfg : Config) (i : Index) (new : Date) : Index :=
  if !cfg.backward && before new i.today then { i with today := new }
  else
    let ms := i.movers cfg new
    let i := ms.foldl Index.unplaceSection i
    ms.foldl (Index.placeSection cfg) { i with today := new }

def Index.replaceRow (cfg : Config) (i : Index) (old new : Task) : Index :=
  let i := if cfg.rowErasesOld then i.removeTask old else i
  let i := i.addTask cfg new
  { i with store := replaceLoc i.store new }

inductive WriteBack where
  | refused (r : Refusal)
  | applied (i : Index) (prior : Task)

def WriteBack.isApplied : WriteBack → Bool
  | .applied _ _ => true
  | .refused _ => false

def WriteBack.refusal : WriteBack → Option Refusal
  | .applied _ _ => none
  | .refused r => some r

def Index.optimistic (cfg : Config) (i : Index) (loc : Loc) (a : Action) : WriteBack :=
  match i.store.find? (fun x => x.loc == loc) with
  | none => .refused .notOnAgenda
  | some t =>
    if t.status ≠ .open_ then .refused .notOnAgenda
    else
      match applyAction cfg.checkDue i.today t a with
      | .refused r => .refused r
      | .updated t' => .applied (i.replaceRow cfg t t') t

def Index.revert (cfg : Config) (i : Index) (prior : Task) : Index :=
  match i.store.find? (fun x => x.loc == prior.loc) with
  | none => i
  | some cur =>
    match cfg.revert with
    | .full => i.replaceRow cfg cur prior
    | .storeOnly => { i with store := replaceLoc i.store prior }
    | .keep => i

def Index.act (cfg : Config) (i : Index) (loc : Loc) (a : Action) (ok : Bool) : Index :=
  match i.optimistic cfg loc a with
  | .refused _ => i
  | .applied i' prior => if ok then i' else i'.revert cfg prior

def build (cfg : Config) (tasks : List Task) (today : Date) : Index :=
  { tasks.foldl (Index.addTask cfg) (Index.empty today) with store := tasks }

def Index.step (cfg : Config) (i : Index) : Op → Index
  | .file f ts => i.applyFile cfg f ts
  | .date d => i.setToday cfg d
  | .act loc a ok => i.act cfg loc a ok

def run (cfg : Config) (tasks : List Task) (today : Date) (ops : List Op) : Index :=
  ops.foldl (Index.step cfg) (build cfg tasks today)

end StrataAgenda
