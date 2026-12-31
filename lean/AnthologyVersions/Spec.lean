import AnthologyVersions.Model

namespace AnthologyVersions

def Kind.automatic : Kind → Bool
  | .edit => false
  | .trigger cause => !cause.forced
  | .tick => true

def Kind.notices : Kind → Bool
  | .trigger cause => !cause.forced
  | _ => false

def Kind.isForced : Kind → Bool
  | .trigger cause => cause.forced
  | _ => false

def Entry.now (x : Entry) : Nat := x.event.now

def Entry.kind (x : Entry) : Kind := x.event.kind

def Entry.result (x : Entry) : Result := x.event.result

def readings (l : List Entry) : List Nat := l.map Entry.now

def travel : Nat → List Nat → Nat
  | _, [] => 0
  | t, u :: us => (u - t) + travel u us

def Steady (ts : List Nat) : Prop := ts.Pairwise (· ≤ ·)

def LogOf (p : Policy) (c : Config) (t : List Entry) : Prop :=
  ∃ now last es, t = logWith p c (startWith p c now last) es

def Uncaptured (l : List Entry) : Prop := ∀ z ∈ l, z.taken = true → z.result = .failed

def Unsaved (pre : List Entry) : Prop :=
  ∃ a x m, pre = a ++ x :: m ∧ x.kind = .edit ∧ Uncaptured m

def AutomaticSpacing (p : Policy) : Prop :=
  ∀ c t pre x mid y post, LogOf p c t → t = pre ++ x :: (mid ++ y :: post) →
    x.taken = true → x.result ≠ .unchanged → y.taken = true → y.kind.automatic = true →
    c.interval ≤ travel x.now (readings (mid ++ [y]))

def SteadySpacing (p : Policy) : Prop :=
  ∀ c t pre x mid y post, LogOf p c t → t = pre ++ x :: (mid ++ y :: post) →
    Steady (readings t) →
    x.taken = true → x.result ≠ .unchanged → y.taken = true → y.kind.automatic = true →
    x.now + c.interval ≤ y.now

def LaunchSpacing (p : Policy) : Prop :=
  ∀ c now last es pre y post,
    logWith p c (startWith p c now (some last)) es = pre ++ y :: post →
    Steady (last :: now :: readings (pre ++ y :: post)) →
    y.taken = true → y.kind.automatic = true → last + c.interval ≤ y.now

def OnlyUnsavedChanges (p : Policy) : Prop :=
  ∀ c t pre y post, LogOf p c t → t = pre ++ y :: post → y.taken = true → Unsaved pre

def ForcedAlways (p : Policy) : Prop :=
  ∀ c t pre y post, LogOf p c t → t = pre ++ y :: post →
    y.kind.isForced = true → Unsaved pre → y.taken = true

def ChangeBound (p : Policy) : Prop :=
  ∀ c t pre x mid y post, LogOf p c t → t = pre ++ x :: (mid ++ y :: post) →
    x.kind = .edit → y.kind ≠ .edit → c.interval ≤ travel x.now (readings (mid ++ [y])) →
    ∃ z ∈ mid ++ [y], z.taken = true

def StepCannotBlock (p : Policy) : Prop :=
  ∀ c t pre x before b after y post, LogOf p c t →
    t = pre ++ x :: (before ++ b :: (after ++ y :: post)) →
    x.kind = .edit → y.kind ≠ .edit → Steady (readings (b :: (after ++ [y]))) →
    b.now + c.interval ≤ y.now →
    ∃ z ∈ before ++ b :: (after ++ [y]), z.taken = true

def FailureRetried (p : Policy) : Prop :=
  ∀ c t pre x mid y post, LogOf p c t → t = pre ++ x :: (mid ++ y :: post) →
    x.taken = true → x.result = .failed → y.kind ≠ .edit →
    c.interval ≤ travel x.now (readings (mid ++ [y])) →
    ∃ z ∈ mid ++ [y], z.taken = true

def TriggerServed (p : Policy) : Prop :=
  ∀ c t pre h m0 e m1 x m2 y post, LogOf p c t →
    t = pre ++ h :: (m0 ++ e :: (m1 ++ x :: (m2 ++ y :: post))) →
    h.taken = true → h.result ≠ .unchanged →
    (∀ z ∈ m0, z.taken = true → z.result = .unchanged) →
    e.kind = .edit → x.kind.notices = true → y.kind ≠ .edit →
    c.interval ≤ travel h.now (readings (m0 ++ e :: (m1 ++ x :: (m2 ++ [y])))) →
    ∃ z ∈ m1 ++ x :: (m2 ++ [y]), z.taken = true

def TickNeedsReason (p : Policy) : Prop :=
  ∀ c t pre y post, LogOf p c t → t = pre ++ y :: post → y.kind = .tick → y.taken = true →
    ∃ a x m, pre = a ++ x :: m ∧ x.kind = .edit ∧ Uncaptured m ∧
      ((∃ w ∈ m, w.kind.notices = true) ∨
        c.interval ≤ travel x.now (readings (m ++ [y])))

def WakeExact (p : Policy) : Prop :=
  ∀ c s, match wakeWith p c s with
    | none => ∀ now r, taken p c s ⟨.tick, now, r⟩ = false
    | some d => ∀ wait r, taken p c s ⟨.tick, s.seen + wait, r⟩ = true ↔ d ≤ wait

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

end AnthologyVersions
