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

inductive Outcome
  | treeChanged
  | treeSame
  | error
  deriving DecidableEq, Repr

inductive Kind
  | edit
  | trigger (cause : Cause)
  | tick
  | finished (outcome : Outcome)
  deriving DecidableEq, Repr

structure Event where
  kind : Kind
  now : Nat
  deriving DecidableEq, Repr

inductive Purpose
  | changes
  | restorePoint
  deriving DecidableEq, Repr

inductive Result
  | wrote
  | unchanged
  | failed
  deriving DecidableEq, Repr

inductive Clock
  | accumulated
  | sinceSnapshot
  | backwardIsDue
  deriving DecidableEq, Repr

inductive AtLaunch
  | fromLastVersion
  | alwaysDue
  | alwaysWaits
  deriving DecidableEq, Repr

structure Policy where
  skipClean : Bool := true
  forcedAtOnce : Bool := true
  holdsInterval : Bool := true
  remembers : Bool := true
  remembersOnlyDirty : Bool := true
  remembersInFlight : Bool := true
  tickNeedsReason : Bool := true
  ages : Bool := true
  ageFromFirstEdit : Bool := true
  keepsFailed : Bool := true
  failureRestartsInterval : Bool := true
  unchangedKeepsInterval : Bool := true
  atLaunch : AtLaunch := .fromLastVersion
  wakeSubtractsElapsed : Bool := true
  clock : Clock := .accumulated
  takesDueTrigger : Bool := true
  editsNeverTake : Bool := true
  oneAtATime : Bool := true
  keepsEditsInFlight : Bool := true
  servesForcedAfterFlight : Bool := true
  restoresWhenClean : Bool := true
  restoreWritesSameTree : Bool := true
  marksRestorePoint : Bool := true
  marksOnlyRestores : Bool := true
  skipsSameTree : Bool := true
  restoreNeedsVersion : Bool := true
  keepsAllVersions : Bool := true
  splitsOnGap : Bool := true
  splitsOnDay : Bool := true
  splitsAtRestorePoint : Bool := true
  restorePointAtTop : Bool := true
  gapFromOldest : Bool := false
  baselineIsOldestShown : Bool := false
  knowsMoreHistory : Bool := true
  deriving DecidableEq, Repr

def Policy.correct : Policy := {}

structure Flight where
  purpose : Purpose
  dirty : Bool
  age : Nat
  waited : Nat
  deriving DecidableEq, Repr

structure State where
  dirty : Bool := false
  wanted : Bool := false
  owed : Bool := false
  owedRestore : Bool := false
  waited : Nat
  age : Nat := 0
  seen : Nat
  flight : Option Flight := none
  mark : Nat := 0
  settled : Bool := false
  deriving DecidableEq, Repr

structure Launch where
  now : Nat
  last : Option Nat
  deriving DecidableEq, Repr

def startWith (p : Policy) (c : Config) (l : Launch) : State :=
  { waited := match p.atLaunch with
      | .fromLastVersion => (l.last.map (l.now - ·)).getD c.interval
      | .alwaysDue => c.interval
      | .alwaysWaits => 0
    seen := l.now
    mark := l.last.getD l.now }

def advance (p : Policy) (c : Config) (s : State) (now : Nat) : State :=
  { s with
    waited := match p.clock with
      | .accumulated => s.waited + (now - s.seen)
      | .sinceSnapshot => now - s.mark
      | .backwardIsDue => if now < s.seen then c.interval else s.waited + (now - s.seen)
    age := if s.dirty then s.age + (now - s.seen) else 0
    seen := now }

def resultOf (p : Policy) : Purpose → Outcome → Result
  | _, .treeChanged => .wrote
  | .restorePoint, .treeSame => if p.restoreWritesSameTree then .wrote else .unchanged
  | .changes, .treeSame => if p.skipsSameTree then .unchanged else .wrote
  | _, .error => .failed

def settle (p : Policy) (s : State) (f : Flight) : Result → State
  | .wrote => { s with flight := none, dirty := s.dirty && p.keepsEditsInFlight, settled := true }
  | .unchanged =>
    { s with
      flight := none
      dirty := s.dirty && p.keepsEditsInFlight
      waited := if p.unchangedKeepsInterval then f.waited + s.waited else s.waited }
  | .failed =>
    { s with
      flight := none
      dirty := s.dirty || (f.dirty && p.keepsFailed)
      age := if f.dirty && p.keepsFailed then f.age + s.waited else s.age
      waited := if p.failureRestartsInterval then s.waited else f.waited + s.waited
      settled := true }

def note (p : Policy) (s : State) : Kind → State
  | .edit => { s with dirty := true, age := if p.ageFromFirstEdit then s.age else 0 }
  | .trigger cause =>
    if cause.forced then
      if s.flight.isSome && p.servesForcedAfterFlight then
        { s with owed := true, owedRestore := s.owedRestore || cause == .beforeRestore }
      else s
    else
      { s with
        wanted := s.wanted || (p.remembers && (s.dirty || !p.remembersOnlyDirty) &&
          (s.flight.isNone || p.remembersInFlight)) }
  | .tick => s
  | .finished outcome =>
    match s.flight with
    | none => s
    | some f => settle p s f (resultOf p f.purpose outcome)

def arrive (p : Policy) (c : Config) (s : State) (e : Event) : State :=
  note p (advance p c s e.now) e.kind

def ripe (p : Policy) (c : Config) (s : State) : Bool :=
  !p.holdsInterval || decide (c.interval ≤ s.waited)

def needed (p : Policy) (c : Config) (s : State) : Bool :=
  s.dirty && ripe p c s && (s.wanted || !p.tickNeedsReason || (p.ages && decide (c.interval ≤ s.age)))

def restorePurpose (p : Policy) : Purpose := if p.marksRestorePoint then .restorePoint else .changes

def beginsWith (p : Policy) (c : Config) (s : State) (k : Kind) : Option Purpose :=
  if s.flight.isSome && p.oneAtATime then none
  else match k with
    | .edit => if !p.editsNeverTake && !s.settled then some .changes else none
    | .trigger cause =>
      if cause = .beforeRestore && (s.dirty || p.restoresWhenClean) then some (restorePurpose p)
      else if (s.dirty || !p.skipClean) &&
        ((cause.forced && p.forcedAtOnce) || (ripe p c s && (cause.forced || p.takesDueTrigger))) then
        some (if p.marksOnlyRestores then .changes else .restorePoint)
      else none
    | .tick => if needed p c s then some .changes else none
    | .finished _ =>
      if s.owedRestore then some (restorePurpose p)
      else if (s.owed && s.dirty) || needed p c s then some .changes
      else none

def launchFlight (s : State) (purpose : Purpose) : State :=
  { s with
    dirty := false
    wanted := false
    waited := 0
    age := 0
    mark := s.seen
    flight := some ⟨purpose, s.dirty, s.age, s.waited⟩ }

def clearOwed (s : State) : Kind → State
  | .finished _ => { s with owed := false, owedRestore := false }
  | _ => s

def proceed (s : State) (k : Kind) (begun : Option Purpose) : State :=
  match begun with
  | none => clearOwed s k
  | some purpose => clearOwed (launchFlight s purpose) k

def stepWith (p : Policy) (c : Config) (s : State) (e : Event) : State :=
  proceed (arrive p c s e) e.kind (beginsWith p c (arrive p c s e) e.kind)

def recordedWith (p : Policy) (s : State) : Kind → Option Purpose
  | .finished outcome =>
    match s.flight with
    | none => none
    | some f => if resultOf p f.purpose outcome = .wrote then some f.purpose else none
  | _ => none

def mayRestoreWith (p : Policy) (s : State) : Kind → Bool
  | .finished outcome =>
    match s.flight with
    | none => false
    | some f => f.purpose == .restorePoint &&
        (resultOf p f.purpose outcome == .wrote || !p.restoreNeedsVersion)
  | _ => false

structure Entry where
  event : Event
  began : Option Purpose := none
  recorded : Option Purpose := none
  mayRestore : Bool := false
  deriving DecidableEq, Repr

def entryWith (p : Policy) (c : Config) (s : State) (e : Event) : Entry :=
  { event := e
    began := beginsWith p c (arrive p c s e) e.kind
    recorded := recordedWith p s e.kind
    mayRestore := mayRestoreWith p s e.kind }

def logWith (p : Policy) (c : Config) : State → List Event → List Entry
  | _, [] => []
  | s, e :: es => entryWith p c s e :: logWith p c (stepWith p c s e) es

def wakeWith (p : Policy) (c : Config) (s : State) : Option Nat :=
  if s.dirty && s.flight.isNone then
    let waited := if p.wakeSubtractsElapsed then s.waited else 0
    some (if s.wanted then c.interval - waited
      else max (c.interval - waited) (c.interval - s.age))
  else none

def perWindowLog (c : Config) : State → State → List (Bool × Event) → List Entry
  | _, _, [] => []
  | s, t, (true, e) :: es =>
    entryWith .correct c s e :: perWindowLog c (stepWith .correct c s e) t es
  | s, t, (false, e) :: es =>
    entryWith .correct c t e :: perWindowLog c s (stepWith .correct c t e) es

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

inductive Baseline
  | version (v : Version)
  | beginning
  | notLoaded
  deriving DecidableEq, Repr

def baselineWith (p : Policy) (more : Bool) (s : Session) : Baseline :=
  match s.baseline with
  | some v => .version v
  | none => if more && p.knowsMoreHistory then .notLoaded else .beginning

def pageWith (p : Policy) (c : Config) (more : Bool) (vs : List Version) :
    List (List Version × Baseline) :=
  (sessionsWith p c vs).map fun s => (s.versions, baselineWith p more s)

def historyOf (time day : Nat → Nat) (t : List Entry) : List Version :=
  (t.zipIdx.filterMap fun (x, i) => x.recorded.map fun purpose =>
    { id := i, time := time i, day := day i, restorePoint := purpose == .restorePoint }).reverse

def start := startWith .correct
def step := stepWith .correct
def wake := wakeWith .correct
def sessions := sessionsWith .correct

end AnthologyVersions
