import AnthologyWatch.LockModel
import AnthologyWatch.RunSpec

namespace AnthologyWatch

def VaultOK (v : Vault) : Prop :=
  diskWF v.entries = true ∧ LocateSound v.world.fs ∧ v.locked.Nodup ∧
    ∀ u ∈ v.locked, wanted u = true ∧ present v u = true

def WatchOK (w : Watching) : Prop :=
  shadowWF w.state.table = true ∧ w.unreadable.Nodup ∧ ∀ u ∈ w.unreadable, wanted u = true

def agreesOutside (hidden : List Path) (sh d : Table) : Bool := (diffPaths sh d).all (within hidden)

def related (a b : Path) : Bool := a.isPrefixOf b || b.isPrefixOf a

def refreshes (s : Sent) (t : Table) (p : Path) : Bool :=
  s.rescanned.any (·.isPrefixOf p) && isKind .file (find t p)

def SetSurvivesUnrelatedBatches (k : Locking) : Prop :=
  ∀ (w : Watching) (bs : List (Vault × Batch)), WatchOK w → (∀ vb ∈ bs, VaultOK vb.1) →
    (∀ vb ∈ bs, ∀ u ∈ w.unreadable, reaches vb.2 u = false) →
    (∀ vb ∈ bs, ∀ l ∈ vb.1.locked, reaches vb.2 l = false) →
    (handleBatches k w bs).unreadable = w.unreadable ∧
      ∀ p, within w.unreadable p = true → find (handleBatches k w bs).state.table p = find w.state.table p

def SetLearnsReached (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault) (b : Batch), WatchOK w → VaultOK v →
    (∀ u ∈ w.unreadable, reaches b u = true → u ∈ v.locked) →
    (handleWith k w v b).1.unreadable.Nodup ∧
      (∀ u, u ∈ (handleWith k w v b).1.unreadable ↔ u ∈ w.unreadable ∨ (u ∈ v.locked ∧ reaches b u = true)) ∧
      ∀ p, within (w.unreadable ++ v.locked) p = true →
        find (handleWith k w v b).1.state.table p = find w.state.table p

def EveryBatchSendsTheSet (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault) (b : Batch),
    (handleWith k w v b).2.unreadable = (handleWith k w v b).1.unreadable ∧
      (recheckWith k w v).2.unreadable = (recheckWith k w v).1.unreadable

def RecheckRevives (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault) (u : Path) (rest : List Path), WatchOK w → VaultOK v →
    w.unreadable = u :: rest → u ∉ v.locked → present v u = true → (∀ r ∈ rest, r ∈ v.locked) →
    (∀ l ∈ v.locked, related u l = false) →
    agreesOutside (w.unreadable ++ v.locked) w.state.table v.entries = true →
    (recheckWith k w v).1.unreadable = rest ∧ (recheckWith k w v).2.rescanned = [u] ∧
      (∀ p, find (recheckWith k w v).1.state.table p =
        if u.isPrefixOf p && wanted p then find v.entries p else find w.state.table p) ∧
      ∀ p, refreshes (recheckWith k w v).2 (recheckWith k w v).1.state.table p = true ↔
        (u.isPrefixOf p && wanted p && isKind .file (find v.entries p)) = true

def RecheckDropsGone (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault) (u : Path) (rest : List Path), WatchOK w → VaultOK v →
    w.unreadable = u :: rest → find v.entries u = none → (∀ r ∈ rest, r ∈ v.locked) →
    (∀ l ∈ v.locked, related u l = false) →
    agreesOutside (w.unreadable ++ v.locked) w.state.table v.entries = true →
    (recheckWith k w v).1.unreadable = rest ∧ (recheckWith k w v).2.rescanned = [] ∧
      (∀ p, find (recheckWith k w v).1.state.table p =
        if u.isPrefixOf p then none else find w.state.table p) ∧
      ∀ e, e ∈ (recheckWith k w v).2.events ↔
        ∃ p m, find w.state.table p = some m ∧ u.isPrefixOf p = true ∧ e = .removed p m.kind

def TimerFollowsSet (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault) (beat : Beat), w.timer = !w.unreadable.isEmpty →
    (beatWith k w v beat).1.timer = !(beatWith k w v beat).1.unreadable.isEmpty

def IdleTickIsSilent (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault), w.timer = false → beatWith k w v .tick = (w, v, none)

def ArmedTickRechecks (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault), w.timer = true →
    beatWith k w v .tick = ((recheckWith k w v).1, v, some (recheckWith k w v).2)

def ownStaysOut (hidden : List Path) (sh d : Table) (op : Own) : Bool :=
  (keys sh ++ keys d).all (fun x => !(touchedBy sh op x || touchedBy d op x) || !within hidden x) &&
    (ownPaths op).all (fun p => !within hidden p)

def OwnThenRecheck (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault) (op : Own) (c : Nat → Nat) (t : Table), WatchOK w → VaultOK v →
    w.state.doubted = [] →
    agreesOutside (w.unreadable ++ v.locked) w.state.table v.entries = true →
    ownFits v.entries op = true → ownStaysOut (w.unreadable ++ v.locked) w.state.table v.entries op = true →
    applyOwn op v.entries c = some t → diskWF t = true →
    let s := beatWith k w v (.own op c)
    s.1.unreadable = w.unreadable ∧ s.1.timer = w.timer ∧ s.2.2 = none ∧
      (recheckWith k s.1 s.2.1).1.unreadable = (recheckWith k w v).1.unreadable ∧
      (recheckWith k s.1 s.2.1).2.rescanned = (recheckWith k w v).2.rescanned ∧
      ∀ e, e ∈ (recheckWith k s.1 s.2.1).2.events ↔ e ∈ (recheckWith k w v).2.events

end AnthologyWatch
