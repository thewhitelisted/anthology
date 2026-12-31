namespace AnthologyVersions

structure Config where
  interval : Nat := 300000
  gap : Nat := 1800000
  deriving DecidableEq, Repr

inductive Cause
  | idle
  | blur
  | tabSwitch
  | quit
  | windowClose
  | beforeRestore
  | beforeReplace
  | manual
  deriving DecidableEq, Repr

def Cause.forced : Cause → Bool
  | .idle | .blur | .tabSwitch => false
  | .quit | .windowClose | .beforeRestore | .beforeReplace | .manual => true

inductive Kind
  | edit
  | trigger (cause : Cause)
  | tick
  deriving DecidableEq, Repr

inductive Result
  | wrote
  | unchanged
  | failed
  deriving DecidableEq, Repr

structure Event where
  kind : Kind
  now : Nat
  result : Result := .wrote
  deriving DecidableEq, Repr

inductive Clock
  | accumulated
  | sinceSnapshot
  | backwardIsDue
  deriving DecidableEq, Repr

structure Policy where
  skipClean : Bool := true
  forcedAtOnce : Bool := true
  holdsInterval : Bool := true
  remembers : Bool := true
  remembersOnlyDirty : Bool := true
  tickNeedsReason : Bool := true
  ages : Bool := true
  ageFromFirstEdit : Bool := true
  keepsFailed : Bool := true
  failureRestartsInterval : Bool := true
  readsLastVersion : Bool := true
  wakeSubtractsElapsed : Bool := true
  clock : Clock := .accumulated
  keepsAllVersions : Bool := true
  splitsOnGap : Bool := true
  splitsOnDay : Bool := true
  splitsAtRestorePoint : Bool := true
  restorePointAtTop : Bool := true
  gapFromOldest : Bool := false
  baselineIsOldestShown : Bool := false
  deriving DecidableEq, Repr

def Policy.correct : Policy := {}

structure State where
  dirty : Bool := false
  wanted : Bool := false
  waited : Nat
  age : Nat := 0
  seen : Nat
  mark : Nat
  deriving DecidableEq, Repr

def startWith (p : Policy) (c : Config) (now : Nat) (last : Option Nat) : State :=
  { waited := if p.readsLastVersion then (last.map (now - ·)).getD c.interval else c.interval
    seen := now
    mark := (last.getD now) }

def advance (p : Policy) (c : Config) (s : State) (now : Nat) : State :=
  { s with
    waited := match p.clock with
      | .accumulated => s.waited + (now - s.seen)
      | .sinceSnapshot => now - s.mark
      | .backwardIsDue => if now < s.seen then c.interval else s.waited + (now - s.seen)
    age := if s.dirty then s.age + (now - s.seen) else 0
    seen := now }

def ripe (p : Policy) (c : Config) (s : State) : Bool :=
  !p.holdsInterval || decide (c.interval ≤ s.waited)

def due (p : Policy) (c : Config) (s : State) : Kind → Bool
  | .edit => false
  | .trigger cause =>
    (s.dirty || !p.skipClean) && ((cause.forced && p.forcedAtOnce) || ripe p c s)
  | .tick =>
    s.dirty && ripe p c s &&
      (s.wanted || !p.tickNeedsReason || (p.ages && decide (c.interval ≤ s.age)))

def taken (p : Policy) (c : Config) (s : State) (e : Event) : Bool :=
  due p c (advance p c s e.now) e.kind

def settle (p : Policy) (s : State) : Result → State
  | .wrote => { s with dirty := false, wanted := false, waited := 0, age := 0, mark := s.seen }
  | .unchanged => { s with dirty := false, wanted := false, age := 0 }
  | .failed =>
    { s with
      dirty := s.dirty && p.keepsFailed
      wanted := s.wanted && p.keepsFailed
      waited := if p.failureRestartsInterval then 0 else s.waited
      mark := if p.failureRestartsInterval then s.seen else s.mark }

def note (p : Policy) (s : State) : Kind → State
  | .edit => { s with dirty := true, age := if p.ageFromFirstEdit then s.age else 0 }
  | .trigger _ =>
    { s with wanted := s.wanted || (p.remembers && (s.dirty || !p.remembersOnlyDirty)) }
  | .tick => s

def stepWith (p : Policy) (c : Config) (s : State) (e : Event) : State :=
  if taken p c s e then settle p (advance p c s e.now) e.result
  else note p (advance p c s e.now) e.kind

def runWith (p : Policy) (c : Config) (s : State) (es : List Event) : State :=
  es.foldl (stepWith p c) s

structure Entry where
  event : Event
  taken : Bool
  deriving DecidableEq, Repr

def logWith (p : Policy) (c : Config) : State → List Event → List Entry
  | _, [] => []
  | s, e :: es => ⟨e, taken p c s e⟩ :: logWith p c (stepWith p c s e) es

def wakeWith (p : Policy) (c : Config) (s : State) : Option Nat :=
  if s.dirty then
    let waited := if p.wakeSubtractsElapsed then s.waited else 0
    some (if s.wanted then c.interval - waited
      else max (c.interval - waited) (c.interval - s.age))
  else none

structure Version where
  id : Nat
  time : Nat
  day : Nat
  restorePoint : Bool := false
  deriving DecidableEq, Repr

structure Session where
  versions : List Version
  baseline : Option Version
  deriving DecidableEq, Repr

def joinsWith (p : Policy) (c : Config) (newer older : Version) : Bool :=
  (!p.splitsOnGap || (decide (newer.time ≤ older.time + c.gap) &&
    decide (older.time ≤ newer.time + c.gap))) &&
  (!p.splitsOnDay || newer.day == older.day) &&
  (!p.splitsAtRestorePoint ||
    !(if p.restorePointAtTop then older else newer).restorePoint)

def sessionsWith (p : Policy) (c : Config) : List Version → List Session
  | [] => []
  | v :: vs =>
    let alone := if p.baselineIsOldestShown then some v else vs.head?
    match sessionsWith p c vs with
    | [] => [⟨[v], alone⟩]
    | s :: rest =>
      let neighbour := if p.gapFromOldest then s.versions.getLast? else s.versions.head?
      if neighbour.any (joinsWith p c v) then
        ⟨if p.keepsAllVersions then v :: s.versions else v :: s.versions.drop 1, s.baseline⟩ :: rest
      else ⟨[v], alone⟩ :: s :: rest

def Session.shown (s : Session) : Option Version := s.versions.head?

def start := startWith .correct
def step := stepWith .correct
def wake := wakeWith .correct
def sessions := sessionsWith .correct

end AnthologyVersions
