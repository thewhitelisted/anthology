import AnthologyVersions.Model

namespace AnthologyVersions

def Kind.notices : Kind → Bool
  | .trigger cause => !cause.forced
  | _ => false

def Kind.isForced : Kind → Bool
  | .trigger cause => cause.forced
  | _ => false

def Kind.outcome? : Kind → Option Outcome
  | .finished outcome => some outcome
  | _ => none

def Entry.now (x : Entry) : Nat := x.event.now

def Entry.kind (x : Entry) : Kind := x.event.kind

def readings (l : List Entry) : List Nat := l.map Entry.now

def travel : Nat → List Nat → Nat
  | _, [] => 0
  | t, u :: us => (u - t) + travel u us

def Steady (ts : List Nat) : Prop := ts.Pairwise (· ≤ ·)

instance (ts : List Nat) : Decidable (Steady ts) := by
  unfold Steady
  infer_instance

def outcomeOf (after : List Entry) : Option Outcome := after.findSome? fun z => z.kind.outcome?

def inFlightStep (f : Option Purpose) (z : Entry) : Option Purpose :=
  z.began.or (if z.kind.outcome?.isSome then none else f)

def inFlight (l : List Entry) : Option Purpose := l.foldl inFlightStep none

inductive Fate
  | unsaved
  | held
  | saved
  deriving DecidableEq, Repr

def Fate.finish : Fate → Option Outcome → Fate
  | .held, some .error => .unsaved
  | .held, some _ => .saved
  | f, _ => f

def Fate.begin : Fate → Option Purpose → Fate
  | .unsaved, some _ => .held
  | f, _ => f

def fateStep (f : Fate) (z : Entry) : Fate := (f.finish z.kind.outcome?).begin z.began

def fate (after : List Entry) : Fate := after.foldl fateStep .unsaved

def SomeSplit (l : List Entry) (P : List Entry → Entry → List Entry → Prop) : Prop :=
  ∃ a x m, l = a ++ x :: m ∧ P a x m

def EverySplit (l : List Entry) (P : List Entry → Entry → List Entry → Prop) : Prop :=
  ∀ a x m, l = a ++ x :: m → P a x m

def splits : List Entry → List (List Entry × Entry × List Entry)
  | [] => []
  | x :: l => ([], x, l) :: (splits l).map fun s => (x :: s.1, s.2)

theorem mem_splits {l a : List Entry} {x : Entry} {m : List Entry} :
    (a, x, m) ∈ splits l ↔ l = a ++ x :: m := by
  induction l generalizing a with
  | nil => simp [splits]
  | cons y l ih =>
    cases a with
    | nil => simp [splits, eq_comm]
    | cons b a =>
      simp only [splits, List.mem_cons, List.mem_map, List.cons_append, List.cons.injEq]
      constructor
      · rintro (h | ⟨⟨a', x', m'⟩, h, e⟩)
        · simp at h
        · simp at e
          obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := e
          exact ⟨rfl, ih.1 h⟩
      · rintro ⟨rfl, h⟩
        exact .inr ⟨(a, x, m), ih.2 h, rfl⟩

instance (l : List Entry) (P : List Entry → Entry → List Entry → Prop)
    [∀ a x m, Decidable (P a x m)] : Decidable (SomeSplit l P) :=
  decidable_of_iff (∃ s ∈ splits l, P s.1 s.2.1 s.2.2) (by simp [SomeSplit, mem_splits])

instance (l : List Entry) (P : List Entry → Entry → List Entry → Prop)
    [∀ a x m, Decidable (P a x m)] : Decidable (EverySplit l P) :=
  decidable_of_iff (∀ s ∈ splits l, P s.1 s.2.1 s.2.2) (by simp [EverySplit, mem_splits])

def arrived (pre : List Entry) (y : Entry) : List Entry := pre ++ [{ event := y.event }]

def Unsaved (l : List Entry) : Prop :=
  SomeSplit l fun _ x m => x.kind = .edit ∧ fate m = .unsaved

def Reason (c : Config) (l : List Entry) : Prop :=
  SomeSplit l fun _ x m => x.kind = .edit ∧ fate m = .unsaved ∧
    ((∃ w ∈ m, w.kind.notices = true) ∨ c.interval ≤ travel x.now (readings m))

def Counted (x : Entry) (after : List Entry) : Prop :=
  x.began ≠ none ∧ ∃ o ∈ outcomeOf after, ¬ (x.began = some .changes ∧ o = .treeSame)

def RestedSinceAttempts (c : Config) (l : List Entry) : Prop :=
  EverySplit l fun _ x m => Counted x m → c.interval ≤ travel x.now (readings m)

def RestedSinceLaunch (c : Config) (a : Launch) (l : List Entry) : Prop :=
  ∀ last ∈ a.last, c.interval ≤ (a.now - last) + travel a.now (readings l)

def Owed (pre : List Entry) : Prop :=
  SomeSplit pre fun a w m => w.kind.isForced = true ∧ inFlight a ≠ none ∧ outcomeOf m = none

def RestoreOwed (pre : List Entry) : Prop :=
  SomeSplit pre fun a w m => w.kind = .trigger .beforeRestore ∧ inFlight a ≠ none ∧
    outcomeOf m = none

instance (l : List Entry) : Decidable (Unsaved l) := by unfold Unsaved; infer_instance

instance (c : Config) (l : List Entry) : Decidable (Reason c l) := by unfold Reason; infer_instance

instance (x : Entry) (l : List Entry) : Decidable (Counted x l) := by unfold Counted; infer_instance

instance (c : Config) (l : List Entry) : Decidable (RestedSinceAttempts c l) := by
  unfold RestedSinceAttempts
  infer_instance

instance (c : Config) (a : Launch) (l : List Entry) : Decidable (RestedSinceLaunch c a l) := by
  unfold RestedSinceLaunch
  infer_instance

instance (l : List Entry) : Decidable (Owed l) := by unfold Owed; infer_instance

instance (l : List Entry) : Decidable (RestoreOwed l) := by unfold RestoreOwed; infer_instance

abbrev Rule := Config → Launch → List Entry → Entry → Prop

def EditsNeverTake : Rule := fun _ _ _ y => y.kind = .edit → y.began = none

def OneAtATime : Rule := fun _ _ pre y => inFlight (arrived pre y) ≠ none → y.began = none

def OnlyUnsavedChanges : Rule := fun _ _ pre y =>
  y.began = some .changes → Unsaved (arrived pre y)

def Unforced (pre : List Entry) (y : Entry) : Prop :=
  y.began = some .changes ∧ y.kind.isForced = false ∧ (y.kind.outcome? ≠ none → ¬ Owed pre)

def AutomaticSpacing : Rule := fun c _ pre y =>
  Unforced pre y → RestedSinceAttempts c (arrived pre y)

def LaunchSpacing : Rule := fun c a pre y =>
  Unforced pre y → RestedSinceLaunch c a (arrived pre y)

def TickNeedsReason : Rule := fun c _ pre y =>
  Unforced pre y → y.kind.notices = false → Reason c (arrived pre y)

def ForcedAlways : Rule := fun _ _ pre y =>
  y.kind.isForced = true → inFlight pre = none → Unsaved (arrived pre y) → y.began ≠ none

def DueTriggerTakenAtOnce : Rule := fun c a pre y =>
  y.kind.notices = true → inFlight pre = none → Unsaved (arrived pre y) →
    RestedSinceAttempts c (arrived pre y) → RestedSinceLaunch c a (arrived pre y) →
    y.began ≠ none

def NeedServedWhenDue : Rule := fun c a pre y =>
  y.kind = .tick ∨ y.kind.outcome? ≠ none → inFlight (arrived pre y) = none →
    Reason c (arrived pre y) →
    RestedSinceAttempts c (arrived pre y) → RestedSinceLaunch c a (arrived pre y) →
    y.began ≠ none

def ForcedServedAfterFlight : Rule := fun _ _ pre y =>
  y.kind.outcome? ≠ none → Owed pre → Unsaved (arrived pre y) → y.began ≠ none

def RestoreAlwaysRecorded : Rule := fun _ _ pre y =>
  (y.kind = .trigger .beforeRestore → inFlight pre = none → y.began = some .restorePoint) ∧
  (y.kind.outcome? ≠ none → RestoreOwed pre → y.began = some .restorePoint) ∧
  (inFlight pre = some .restorePoint → ∀ o ∈ y.kind.outcome?, o ≠ .error →
    y.recorded = some .restorePoint)

def OnlyRestoresMark : Rule := fun _ _ pre y =>
  y.began = some .restorePoint →
    y.kind = .trigger .beforeRestore ∨ (y.kind.outcome? ≠ none ∧ RestoreOwed pre)

def VersionsRecorded : Rule := fun _ _ pre y =>
  (inFlight pre = some .changes → (y.recorded = some .changes ↔ y.kind = .finished .treeChanged)) ∧
  (∀ purpose ∈ y.recorded, inFlight pre = some purpose ∧ ∃ o ∈ y.kind.outcome?, o ≠ .error)

def RestoreNeedsVersion : Rule := fun _ _ _ y =>
  y.mayRestore = true ↔ y.recorded = some .restorePoint

def Always (r : Rule) (c : Config) (a : Launch) (t : List Entry) : Prop :=
  EverySplit t fun pre y _ => r c a pre y

def Keeps (p : Policy) (r : Rule) : Prop :=
  ∀ c a es, Always r c a (logWith p c (startWith p c a) es)

def Obeys (c : Config) (a : Launch) (pre : List Entry) (y : Entry) : Prop :=
  EditsNeverTake c a pre y ∧ OneAtATime c a pre y ∧ OnlyUnsavedChanges c a pre y ∧
  AutomaticSpacing c a pre y ∧ LaunchSpacing c a pre y ∧ TickNeedsReason c a pre y ∧
  ForcedAlways c a pre y ∧ DueTriggerTakenAtOnce c a pre y ∧ NeedServedWhenDue c a pre y ∧
  ForcedServedAfterFlight c a pre y ∧ RestoreAlwaysRecorded c a pre y ∧
  OnlyRestoresMark c a pre y ∧ VersionsRecorded c a pre y ∧ RestoreNeedsVersion c a pre y

instance (pre : List Entry) (y : Entry) : Decidable (Unforced pre y) := by
  unfold Unforced
  infer_instance

instance (c : Config) (a : Launch) (pre : List Entry) (y : Entry) :
    Decidable (EditsNeverTake c a pre y) := by
  unfold EditsNeverTake
  infer_instance

instance (c : Config) (a : Launch) (pre : List Entry) (y : Entry) :
    Decidable (OneAtATime c a pre y) := by
  unfold OneAtATime
  infer_instance

instance (c : Config) (a : Launch) (pre : List Entry) (y : Entry) :
    Decidable (OnlyUnsavedChanges c a pre y) := by
  unfold OnlyUnsavedChanges
  infer_instance

instance (c : Config) (a : Launch) (pre : List Entry) (y : Entry) :
    Decidable (AutomaticSpacing c a pre y) := by
  unfold AutomaticSpacing
  infer_instance

instance (c : Config) (a : Launch) (pre : List Entry) (y : Entry) :
    Decidable (LaunchSpacing c a pre y) := by
  unfold LaunchSpacing
  infer_instance

instance (c : Config) (a : Launch) (pre : List Entry) (y : Entry) :
    Decidable (TickNeedsReason c a pre y) := by
  unfold TickNeedsReason
  infer_instance

instance (c : Config) (a : Launch) (pre : List Entry) (y : Entry) :
    Decidable (ForcedAlways c a pre y) := by
  unfold ForcedAlways
  infer_instance

instance (c : Config) (a : Launch) (pre : List Entry) (y : Entry) :
    Decidable (DueTriggerTakenAtOnce c a pre y) := by
  unfold DueTriggerTakenAtOnce
  infer_instance

instance (c : Config) (a : Launch) (pre : List Entry) (y : Entry) :
    Decidable (NeedServedWhenDue c a pre y) := by
  unfold NeedServedWhenDue
  infer_instance

instance (c : Config) (a : Launch) (pre : List Entry) (y : Entry) :
    Decidable (ForcedServedAfterFlight c a pre y) := by
  unfold ForcedServedAfterFlight
  infer_instance

instance (c : Config) (a : Launch) (pre : List Entry) (y : Entry) :
    Decidable (RestoreAlwaysRecorded c a pre y) := by
  unfold RestoreAlwaysRecorded
  infer_instance

instance (c : Config) (a : Launch) (pre : List Entry) (y : Entry) :
    Decidable (OnlyRestoresMark c a pre y) := by
  unfold OnlyRestoresMark
  infer_instance

instance (c : Config) (a : Launch) (pre : List Entry) (y : Entry) :
    Decidable (VersionsRecorded c a pre y) := by
  unfold VersionsRecorded
  infer_instance

instance (c : Config) (a : Launch) (pre : List Entry) (y : Entry) :
    Decidable (RestoreNeedsVersion c a pre y) := by
  unfold RestoreNeedsVersion
  infer_instance

instance (c : Config) (a : Launch) (pre : List Entry) (y : Entry) :
    Decidable (Obeys c a pre y) := by
  unfold Obeys
  infer_instance

instance (r : Rule) [∀ c a pre y, Decidable (r c a pre y)] (c : Config) (a : Launch)
    (t : List Entry) : Decidable (Always r c a t) := by
  unfold Always
  infer_instance

def RulesFixTheLog : Prop :=
  ∀ c a t, Always Obeys c a t ↔
    t = logWith .correct c (startWith .correct c a) (t.map Entry.event)

def Quiet (l : List Entry) : Prop := ∀ z ∈ l, z.began = none

instance (l : List Entry) : Decidable (Quiet l) := by unfold Quiet; infer_instance

def SteadySpacing (p : Policy) : Prop :=
  ∀ c a es pre x mid y post,
    logWith p c (startWith p c a) es = pre ++ x :: (mid ++ y :: post) →
    Steady (readings (x :: (mid ++ [y]))) → Counted x (mid ++ [{ event := y.event }]) →
    Unforced (pre ++ x :: mid) y → x.now + c.interval ≤ y.now

def ChangeBound (p : Policy) : Prop :=
  ∀ c a es pre x mid y post,
    logWith p c (startWith p c a) es = pre ++ x :: (mid ++ y :: post) →
    x.kind = .edit → y.kind ≠ .edit → inFlight (arrived (pre ++ x :: mid) y) = none →
    c.interval ≤ travel x.now (readings (mid ++ [y])) → ¬ Quiet (mid ++ [y])

def StepCannotBlock (p : Policy) : Prop :=
  ∀ c a es pre x before b later y post,
    logWith p c (startWith p c a) es = pre ++ x :: (before ++ b :: (later ++ y :: post)) →
    x.kind = .edit → y.kind ≠ .edit →
    inFlight (arrived (pre ++ x :: (before ++ b :: later)) y) = none →
    Steady (readings (b :: (later ++ [y]))) → b.now + c.interval ≤ y.now →
    ¬ Quiet (before ++ b :: (later ++ [y]))

def TriggerServed (p : Policy) : Prop :=
  ∀ c a es pre x m1 w m2 y post,
    logWith p c (startWith p c a) es = pre ++ x :: (m1 ++ w :: (m2 ++ y :: post)) →
    x.kind = .edit → w.kind.notices = true → y.kind = .tick →
    inFlight (arrived (pre ++ x :: (m1 ++ w :: m2)) y) = none →
    RestedSinceAttempts c (arrived (pre ++ x :: (m1 ++ w :: m2)) y) →
    RestedSinceLaunch c a (arrived (pre ++ x :: (m1 ++ w :: m2)) y) →
    ¬ Quiet (m1 ++ w :: (m2 ++ [y]))

def FailureRetried (p : Policy) : Prop :=
  ∀ c a es pre x mid y post,
    logWith p c (startWith p c a) es = pre ++ x :: (mid ++ y :: post) →
    x.began ≠ none → Unsaved (arrived pre x) →
    outcomeOf (mid ++ [y]) = some .error → y.kind ≠ .edit →
    c.interval ≤ travel x.now (readings (mid ++ [y])) → ¬ Quiet (mid ++ [y])

def EditDuringFlightKept (p : Policy) : Prop :=
  ∀ c a es pre x m1 e m2 f m3 y post,
    logWith p c (startWith p c a) es =
      pre ++ x :: (m1 ++ e :: (m2 ++ f :: (m3 ++ y :: post))) →
    x.began ≠ none → outcomeOf (m1 ++ e :: m2) = none → e.kind = .edit →
    f.kind.outcome? ≠ none → y.kind.isForced = true → ¬ Quiet (f :: (m3 ++ [y]))

def FailedFlightKeepsOldEdits (p : Policy) : Prop :=
  ∀ c a es pre x mid f m3 y post,
    logWith p c (startWith p c a) es = pre ++ x :: (mid ++ f :: (m3 ++ y :: post)) →
    x.began ≠ none → Unsaved (arrived pre x) →
    outcomeOf mid = none → f.kind = .finished .error →
    y.kind.isForced = true → ¬ Quiet (f :: (m3 ++ [y]))

def RestoreVersionsShown (p : Policy) : Prop :=
  ∀ c a es time day,
    let t := logWith p c (startWith p c a) es
    ∀ i (h : i < t.length), t[i].mayRestore = true →
      ∃ s ∈ sessionsWith p c (historyOf time day t), s.shown = some ⟨i, time i, day i, true⟩

def WakeExact (p : Policy) : Prop :=
  ∀ c s, s.flight = none → match wakeWith p c s with
    | none => ∀ now, (entryWith p c s ⟨.tick, now⟩).began = none
    | some d => ∀ wait, (entryWith p c s ⟨.tick, s.seen + wait⟩).began ≠ none ↔ d ≤ wait

def Together (c : Config) (newer older : Version) : Prop :=
  newer.time ≤ older.time + c.gap ∧ older.time ≤ newer.time + c.gap ∧
    newer.day = older.day ∧ older.restorePoint = false

instance (c : Config) (a b : Version) : Decidable (Together c a b) := by
  unfold Together
  infer_instance

def listed (ss : List Session) : List Version := ss.flatMap Session.versions

def Inside (c : Config) (gs : List (List Version)) : Prop :=
  ∀ g ∈ gs, ∀ l a b r, g = l ++ a :: b :: r → Together c a b

def Apart (c : Config) (gs : List (List Version)) : Prop :=
  ∀ l g h r a b, gs = l ++ g :: h :: r → g.getLast? = some a → h.head? = some b →
    ¬ Together c a b

def NothingLost (p : Policy) : Prop :=
  ∀ c vs, listed (sessionsWith p c vs) = vs ∧ ∀ s ∈ sessionsWith p c vs, s.versions ≠ []

def SessionsHoldTogether (p : Policy) : Prop :=
  ∀ c vs, Inside c ((sessionsWith p c vs).map Session.versions)

def SessionsAreMaximal (p : Policy) : Prop :=
  ∀ c vs, Apart c ((sessionsWith p c vs).map Session.versions)

def OnlyGrouping (p : Policy) : Prop :=
  ∀ c vs gs, gs.flatten = vs → (∀ g ∈ gs, g ≠ []) → Inside c gs → Apart c gs →
    (sessionsWith p c vs).map Session.versions = gs

def OneDay (p : Policy) : Prop :=
  ∀ c vs, ∀ s ∈ sessionsWith p c vs, ∀ a ∈ s.versions, ∀ b ∈ s.versions, a.day = b.day

def BaselineIsVersionBefore (p : Policy) : Prop :=
  ∀ c vs l s r, sessionsWith p c vs = l ++ s :: r →
    s.baseline = vs[(listed (l ++ [s])).length]?

def RestorePointsShown (p : Policy) : Prop :=
  ∀ c vs, ∀ v ∈ vs, v.restorePoint = true → ∃ s ∈ sessionsWith p c vs, s.shown = some v

def OnlyNewestChanges (p : Policy) : Prop :=
  ∀ c v vs,
    sessionsWith p c (v :: vs) = ⟨[v], vs.head?⟩ :: sessionsWith p c vs ∨
    ∃ s rest, sessionsWith p c vs = s :: rest ∧
      sessionsWith p c (v :: vs) = ⟨v :: s.versions, s.baseline⟩ :: rest

def MarkingNewestKeepsSessions (p : Policy) : Prop :=
  ∀ c v vs, ∃ below baseline rest,
    sessionsWith p c (v :: vs) = ⟨v :: below, baseline⟩ :: rest ∧
    sessionsWith p c ({ v with restorePoint := true } :: vs) =
      ⟨{ v with restorePoint := true } :: below, baseline⟩ :: rest

def OlderPageKeepsSessions (p : Policy) : Prop :=
  ∀ c vs older, (sessionsWith p c vs).dropLast <+: sessionsWith p c (vs ++ older)

def BaselineNeverGuessed (p : Policy) : Prop :=
  ∀ c vs older l versions baseline r,
    pageWith p c (!older.isEmpty) vs = l ++ (versions, baseline) :: r →
    (baseline = .beginning ↔ r = [] ∧ older = []) ∧
    (baseline = .notLoaded ↔ r = [] ∧ older ≠ []) ∧
    (∀ v, baseline = .version v →
      ∃ s ∈ sessionsWith p c (vs ++ older), s.versions = versions ∧ s.baseline = some v)

end AnthologyVersions
