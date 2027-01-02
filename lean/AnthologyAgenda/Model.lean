import AnthologyModel.Repeat

namespace AnthologyAgenda

open Anthology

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
  invalid : Nat
  pastMax : Bool
  text : Nat := 0
deriving DecidableEq, Repr

def Task.flagged (t : Task) : Bool := t.invalid != 0 || t.pastMax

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

def dueOn (today : Date) (t : Task) : Bool := t.due == some today

def classify (today : Date) (t : Task) : Option Section :=
  if t.status ≠ .open_ then none
  else if pastDue today t then some .overdue
  else if dueOn today t then some .today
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
  overdueFlagged : Nat
  todayFlagged : Nat
  upcomingFlagged : Nat
  inboxFlagged : Nat
deriving DecidableEq, Repr

def pick (tasks : List Task) (today : Date) (s : Section) : List Task :=
  tasks.filter (inSection today s)

def flaggedIn (tasks : List Task) (today : Date) (s : Section) : Nat :=
  ((pick tasks today s).filter (·.flagged)).length

def agenda (tasks : List Task) (today : Date) : Agenda :=
  { overdue := sortBy overdueKey (pick tasks today .overdue)
    today := sortBy todayFullKey (pick tasks today .today)
    upcoming := sortBy upcomingKey (pick tasks today .upcoming)
    inbox := sortBy inboxKey (pick tasks today .inbox)
    overdueFlagged := flaggedIn tasks today .overdue
    todayFlagged := flaggedIn tasks today .today
    upcomingFlagged := flaggedIn tasks today .upcoming
    inboxFlagged := flaggedIn tasks today .inbox }

inductive Action where
  | done
  | defer (to : Date)
  | deferDay
  | cancel
  | removeInvalid
  | removeRepeat
  | setRepeat (rule : Rule) (sched : Option Date)
  | setDue (date : Date)
deriving DecidableEq, Repr

inductive Refusal where
  | notOnAgenda
  | repeatPastMax
  | deferPastMax
  | noSuchToken
deriving DecidableEq, Repr

inductive Local where
  | refused (r : Refusal)
  | updated (t : Task)
deriving DecidableEq, Repr

def Local.refusal : Local → Option Refusal
  | .refused r => some r
  | .updated _ => none

def overflows : Option Date → Bool
  | some d => before maxDate d
  | none => false

def deferBase (today : Date) (t : Task) : Date :=
  match t.sched with
  | some s => if before s today then today else s
  | none => today

def applyAction (checkDue checkDefer : Bool) (today : Date) (t : Task) : Action → Local
  | .done =>
    match t.rule with
    | none => .updated { t with status := .done }
    | some r =>
      let next := advance ⟨t.sched, t.due⟩ r today
      if overflows next.sched || (checkDue && overflows next.due) then .refused .repeatPastMax
      else .updated { t with sched := next.sched, due := next.due }
  | .defer d => .updated { t with sched := some d }
  | .deferDay =>
    let next := nextDay (deferBase today t)
    if checkDefer && overflows (some next) then .refused .deferPastMax
    else .updated { t with sched := some next }
  | .cancel => .updated { t with status := .cancelled }
  | .removeInvalid =>
    if t.invalid = 0 then .refused .noSuchToken else .updated { t with invalid := t.invalid - 1 }
  | .removeRepeat =>
    if t.pastMax then .updated { t with rule := none, pastMax := false }
    else .refused .noSuchToken
  | .setRepeat rule sched => .updated { t with rule := some rule, sched := sched.or t.sched }
  | .setDue d => .updated { t with due := some d }

def replaceLoc (tasks : List Task) (t : Task) : List Task :=
  tasks.map (fun x => if x.loc = t.loc then t else x)

def actOn (checkDue checkDefer : Bool) (tasks : List Task) (today : Date) (loc : Loc) (a : Action) :
    Local :=
  match tasks.find? (fun x => x.loc == loc) with
  | none => .refused .notOnAgenda
  | some t =>
    if t.status ≠ .open_ then .refused .notOnAgenda else applyAction checkDue checkDefer today t a

structure Edit where
  start : Nat
  oldLen : Nat
  newLen : Nat
deriving DecidableEq, Repr

def Edit.remap (e : Edit) (o : Nat) : Option Nat :=
  if o < e.start then some o
  else if o == e.start && (e.oldLen == 0 || e.newLen > 0) then some o
  else if o < e.start + e.oldLen then none
  else some (o + e.newLen - e.oldLen)

def Edit.remapLegacy (e : Edit) (o : Nat) : Option Nat :=
  if o ≤ e.start then some o
  else if o < e.start + e.oldLen then none
  else some (o + e.newLen - e.oldLen)

inductive Outcome where
  | ok (path : Nat) (tasks : List Task) (edit : Edit)
  | fail
deriving Repr

inductive Op where
  | file (path : Nat) (tasks : List Task)
  | date (today : Date)
  | act (loc : Loc) (a : Action)
  | resolve (id : Nat) (o : Outcome)
deriving Repr

def Op.isFileOrDate : Op → Bool
  | .file _ _ => true
  | .date _ => true
  | _ => false

structure Pending where
  id : Nat
  loc : Loc
  action : Action
  today : Date
  text : Nat
deriving DecidableEq, Repr

def replayOne (p : Pending) (t : Task) : Task :=
  if t.status ≠ .open_ then t
  else
    match applyAction true true p.today t p.action with
    | .updated t' => t'
    | .refused _ => t

def replayAt (ps : List Pending) (l : Loc) (x : Task) : Task :=
  ps.foldl (fun acc p => if p.loc = l then replayOne p acc else acc) x

def remapPendingWith (rm : Edit → Nat → Option Nat) (checkText : Bool)
    (f : Nat) (e : Edit) (ts : List Task) (p : Pending) : Option Pending :=
  if p.loc.path ≠ f then some p
  else
    match rm e p.loc.offset with
    | none => none
    | some o =>
      match ts.find? (fun x => x.loc == ⟨f, o⟩) with
      | none => none
      | some x =>
        if !checkText || x.text == p.text then some { p with loc := ⟨f, o⟩ } else none

def remapPending (f : Nat) (e : Edit) (ts : List Task) (p : Pending) : Option Pending :=
  remapPendingWith Edit.remap true f e ts p

def ticketPathOk (tickets : List (Nat × Nat)) (k f : Nat) : Bool :=
  match tickets.find? (fun t => t.1 == k) with
  | none => true
  | some (_, p) => p == f

def dropFrom (ps : List Pending) (k : Nat) : List Pending :=
  match ps.find? (fun p => p.id == k) with
  | none => ps
  | some p => ps.filter (fun q => !(q.loc == p.loc && decide (k ≤ q.id)))

structure State where
  disk : List Task
  today : Date
  pending : List Pending
  tickets : List (Nat × Nat)
  nextId : Nat

def State.display (s : State) : List Task := s.disk.map (fun x => replayAt s.pending x.loc x)

def State.applyFile (s : State) (f : Nat) (ts : List Task) : State :=
  { s with
    disk := s.disk.filter (fun x => x.loc.path != f) ++ ts
    pending := s.pending.filter (fun p => p.loc.path != f) }

def State.applyOwn (s : State) (f : Nat) (ts : List Task) (e : Edit) : State :=
  { s with
    disk := s.disk.filter (fun x => x.loc.path != f) ++ ts
    pending := s.pending.filterMap (remapPending f e ts) }

def specStep (s : State) : Op → State
  | .file f ts => s.applyFile f ts
  | .date d => { s with today := d }
  | .act loc a =>
    match actOn true true s.display s.today loc a with
    | .updated t' =>
      { s with
        pending := s.pending ++ [⟨s.nextId, loc, a, s.today, t'.text⟩]
        tickets := s.tickets ++ [(s.nextId, loc.path)]
        nextId := s.nextId + 1 }
    | .refused _ => s
  | .resolve k .fail => { s with pending := dropFrom s.pending k }
  | .resolve k (.ok f ts e) =>
    if ticketPathOk s.tickets k f then
      ({ s with pending := s.pending.filter (fun p => p.id != k) } : State).applyOwn f ts e
    else s

def initState (tasks : List Task) (today : Date) : State := ⟨tasks, today, [], [], 0⟩

def specRun (tasks : List Task) (today : Date) (ops : List Op) : State :=
  ops.foldl specStep (initState tasks today)

def nodupLocs (tasks : List Task) : Bool := decide ((tasks.map (·.loc)).Nodup)

def fileWF (f : Nat) (ts : List Task) : Bool := ts.all (fun x => x.loc.path == f) && nodupLocs ts

def opWF : Op → Bool
  | .file f ts => fileWF f ts
  | .resolve _ (.ok f ts _) => fileWF f ts
  | _ => true

def wf (tasks : List Task) (ops : List Op) : Bool := nodupLocs tasks && ops.all opWF

inductive UpcomingOrder where
  | dateFirst
  | rankFirst
deriving DecidableEq, Repr

inductive DueRange where
  | closed
  | closedOpen
  | openClosed
deriving DecidableEq, Repr

inductive Revert where
  | truth
  | keep
  | storeOnly
  | laterOverlay
  | dropOnly
deriving DecidableEq, Repr

inductive Success where
  | remap
  | remapNoText
  | remapAliasZero
  | dropAll
  | stale
deriving DecidableEq, Repr

structure Config where
  backward : Bool := true
  eraseRemoved : Bool := true
  upcomingOrder : UpcomingOrder := .dateFirst
  dueRange : DueRange := .closed
  dedupeMovers : Bool := true
  revert : Revert := .truth
  checkDue : Bool := true
  checkDefer : Bool := true
  rowErasesOld : Bool := true
  reparse : Bool := true
  success : Success := .remap
  externalKeeps : Bool := false
  checkSucceedPath : Bool := true
deriving DecidableEq, Repr

def Config.upcomingKey (cfg : Config) (t : Task) : List Int :=
  match cfg.upcomingOrder with
  | .dateFirst => AnthologyAgenda.upcomingKey t
  | .rankFirst => rankKey t ++ dateKey (t.placement.getD noDate) ++ locKey t.loc

structure Writes where
  actions : List Pending
  base : List Task
  tickets : List (Nat × Nat)
deriving DecidableEq, Repr

def Writes.baseRow (w : Writes) (l : Loc) (d : Task) : Task :=
  (w.base.find? (fun x => x.loc == l)).getD d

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
  overdueFlagged : Nat
  todayFlagged : Nat
  upcomingFlagged : Nat
  inboxFlagged : Nat
  dueAux : List Task
  pending : Writes
  nextId : Nat

def Index.empty (today : Date) : Index :=
  ⟨today, [], [], [], [], [], [], [], [], 0, 0, 0, 0, [], ⟨[], [], []⟩, 0⟩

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
    overdueFlagged := i.overdueFlagged
    todayFlagged := i.todayFlagged
    upcomingFlagged := i.upcomingFlagged
    inboxFlagged := i.inboxFlagged }

def flagCount (t : Task) : Nat := if t.flagged then 1 else 0

def Index.placeSection (cfg : Config) (i : Index) (t : Task) : Index :=
  match classify i.today t with
  | none => i
  | some .overdue =>
    { i with overdue := insertBy overdueKey t i.overdue,
             overdueFlagged := i.overdueFlagged + flagCount t }
  | some .today =>
    { i.setTodaySet t.prio (insertBy todayRankKey t (i.todaySet t.prio)) with
      todayFlagged := i.todayFlagged + flagCount t }
  | some .upcoming =>
    { i with upcoming := insertBy cfg.upcomingKey t i.upcoming,
             upcomingFlagged := i.upcomingFlagged + flagCount t }
  | some .inbox =>
    { i with inbox := insertBy inboxKey t i.inbox, inboxFlagged := i.inboxFlagged + flagCount t }

def Index.unplaceSection (i : Index) (t : Task) : Index :=
  match classify i.today t with
  | none => i
  | some .overdue =>
    { i with overdue := eraseLoc t.loc i.overdue,
             overdueFlagged := i.overdueFlagged - flagCount t }
  | some .today =>
    { i.setTodaySet t.prio (eraseLoc t.loc (i.todaySet t.prio)) with
      todayFlagged := i.todayFlagged - flagCount t }
  | some .upcoming =>
    { i with upcoming := eraseLoc t.loc i.upcoming,
             upcomingFlagged := i.upcomingFlagged - flagCount t }
  | some .inbox =>
    { i with inbox := eraseLoc t.loc i.inbox, inboxFlagged := i.inboxFlagged - flagCount t }

def hasAux (t : Task) : Bool := t.status == .open_ && t.due.isSome

def Index.addTask (cfg : Config) (i : Index) (t : Task) : Index :=
  let i := i.placeSection cfg t
  if hasAux t then { i with dueAux := insertBy dueAuxKey t i.dueAux } else i

def Index.removeTask (i : Index) (t : Task) : Index :=
  let i := i.unplaceSection t
  if hasAux t then { i with dueAux := eraseLoc t.loc i.dueAux } else i

def Index.applyRows (cfg : Config) (i : Index) (f : Nat) (new : List Task) : Index :=
  let old := i.store.filter (fun x => x.loc.path == f)
  let removed := old.filter (fun x => !new.contains x)
  let added := new.filter (fun x => !old.contains x)
  let i := if cfg.eraseRemoved then removed.foldl Index.removeTask i else i
  let i := added.foldl (Index.addTask cfg) i
  { i with store := i.store.filter (fun x => x.loc.path != f) ++ new }

def Index.applyFile (cfg : Config) (i : Index) (f : Nat) (ts : List Task) : Index :=
  if cfg.externalKeeps then
    i.applyRows cfg f (ts.map (fun x => replayAt i.pending.actions x.loc x))
  else
    { i.applyRows cfg f ts with
      pending := ⟨i.pending.actions.filter (fun p => p.loc.path != f),
        i.pending.base.filter (fun x => x.loc.path != f), i.pending.tickets⟩ }

def dueHit (cfg : Config) (lo hi : Date) (t : Task) : Bool :=
  match t.due with
  | none => false
  | some d =>
    match cfg.dueRange with
    | .closed => !before d lo && !before hi d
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
  let placed := (rankOrder.flatMap i.todaySet ++ i.upcoming).filter (placementHit lo hi)
  i.dueAux.filter (dueHit cfg lo hi) ++
    (if cfg.dedupeMovers then placed.filter (fun t => !dueHit cfg lo hi t) else placed)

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
  | applied (i : Index) (id : Nat)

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
      match applyAction cfg.checkDue cfg.checkDefer i.today t a with
      | .refused r => .refused r
      | .updated t' =>
        let base := if i.pending.actions.any (fun p => p.loc == loc) then i.pending.base
          else t :: i.pending.base
        .applied { i.replaceRow cfg t t' with
                   pending := ⟨i.pending.actions ++ [⟨i.nextId, loc, a, i.today, t'.text⟩], base,
                     i.pending.tickets ++ [(i.nextId, loc.path)]⟩,
                   nextId := i.nextId + 1 }
          i.nextId

def Index.reshow (cfg : Config) (i : Index) (acts : List Pending) (l : Loc) : Index :=
  let i' := { i with pending := { i.pending with actions := acts } }
  match i.store.find? (fun x => x.loc == l) with
  | none => i'
  | some cur => i'.replaceRow cfg cur (replayAt acts l (i.pending.baseRow l cur))

def Index.fail (cfg : Config) (i : Index) (k : Nat) : Index :=
  match i.pending.actions.find? (fun p => p.id == k) with
  | none => i
  | some p =>
    let rest := i.pending.actions.filter (fun q => q.id != k)
    match cfg.revert with
    | .truth => i.reshow cfg (dropFrom i.pending.actions k) p.loc
    | .dropOnly => i.reshow cfg rest p.loc
    | .laterOverlay =>
      if rest.any (fun q => q.loc == p.loc && decide (k < q.id)) then
        { i with pending := { i.pending with actions := rest } }
      else i.reshow cfg rest p.loc
    | .keep => { i with pending := { i.pending with actions := dropFrom i.pending.actions k } }
    | .storeOnly =>
      let acts := dropFrom i.pending.actions k
      match i.store.find? (fun x => x.loc == p.loc) with
      | none => { i with pending := { i.pending with actions := acts } }
      | some cur =>
        { i with pending := { i.pending with actions := acts },
                 store := replaceLoc i.store (replayAt acts p.loc (i.pending.baseRow p.loc cur)) }

def Index.dropOne (cfg : Config) (i : Index) (k : Nat) : Index :=
  match i.pending.actions.find? (fun p => p.id == k) with
  | none => i
  | some p => i.reshow cfg (i.pending.actions.filter (fun q => q.id != k)) p.loc

def Index.applyOwn (cfg : Config) (i : Index) (f : Nat) (ts : List Task) (e : Edit) : Index :=
  let acts := match cfg.success with
    | .remap => i.pending.actions.filterMap (remapPending f e ts)
    | .remapNoText => i.pending.actions.filterMap (remapPendingWith Edit.remap false f e ts)
    | .remapAliasZero => i.pending.actions.filterMap (remapPendingWith Edit.remapLegacy true f e ts)
    | .dropAll => i.pending.actions.filter (fun p => p.loc.path != f)
    | .stale =>
      i.pending.actions.filter (fun p => p.loc.path != f || ts.any (fun x => x.loc == p.loc))
  { i.applyRows cfg f (ts.map (fun x => replayAt acts x.loc x)) with
    pending := ⟨acts, i.pending.base.filter (fun x => x.loc.path != f) ++ ts, i.pending.tickets⟩ }

def Index.succeed (cfg : Config) (i : Index) (k f : Nat) (ts : List Task) (e : Edit) : Index :=
  if cfg.checkSucceedPath && !ticketPathOk i.pending.tickets k f then i
  else if cfg.reparse then (i.dropOne cfg k).applyOwn cfg f ts e
  else { i with pending := { i.pending with actions := i.pending.actions.filter (fun q => q.id != k) } }

def build (cfg : Config) (tasks : List Task) (today : Date) : Index :=
  { tasks.foldl (Index.addTask cfg) (Index.empty today) with store := tasks }

def Index.step (cfg : Config) (i : Index) : Op → Index
  | .file f ts => i.applyFile cfg f ts
  | .date d => i.setToday cfg d
  | .act loc a =>
    match i.optimistic cfg loc a with
    | .refused _ => i
    | .applied i' _ => i'
  | .resolve k .fail => i.fail cfg k
  | .resolve k (.ok f ts e) => i.succeed cfg k f ts e

def run (cfg : Config) (tasks : List Task) (today : Date) (ops : List Op) : Index :=
  ops.foldl (Index.step cfg) (build cfg tasks today)

end AnthologyAgenda
