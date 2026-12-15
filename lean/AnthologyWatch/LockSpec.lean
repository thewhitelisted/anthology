import AnthologyWatch.LockModel
import AnthologyWatch.RunSpec

namespace AnthologyWatch

def VaultOK (v : Vault) : Prop :=
  diskWF v.entries = true ∧ LocateSound v.world.fs ∧ v.locked.Nodup ∧
    ∀ u ∈ v.locked, wanted u = true ∧
      (isKind .dir (find v.entries u) || isKind .file (find v.entries u)) = true

def WatchOK (w : Watching) : Prop :=
  shadowWF w.state.table = true ∧ w.unreadable.Nodup ∧ ∀ u ∈ w.unreadable, wanted u = true

def agreesOutside (hidden : List Path) (sh d : Table) : Bool := (diffPaths sh d).all (within hidden)

def related (a b : Path) : Bool := a.isPrefixOf b || b.isPrefixOf a

def refreshes (s : Sent) (t : Table) (p : Path) : Bool :=
  s.rescanned.any (·.isPrefixOf p) && !within s.unreadable p && isKind .file (find t p)

def freedOf (w : Watching) (v : Vault) : List Path := w.unreadable.filter (fun u => !v.locked.contains u)

def eventPaths (e : Event) : List Path := [preSubject e, postSubject e].filterMap id

def FreedApart (w : Watching) (v : Vault) : Prop :=
  (freedOf w v).Pairwise (fun a b => related a b = false) ∧
    ∀ l ∈ v.locked, ∀ u ∈ freedOf w v, related u l = true → strictUnder u l = true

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

def RecheckFrees (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault), WatchOK w → VaultOK v → FreedApart w v →
    agreesOutside (w.unreadable ++ v.locked) w.state.table v.entries = true →
    let r := recheckWith k w v
    r.1.unreadable.Nodup ∧
      (∀ x, x ∈ r.1.unreadable ↔
        (x ∈ w.unreadable ∧ x ∈ v.locked) ∨
          (x ∈ v.locked ∧ ∃ u ∈ freedOf w v, strictUnder u x = true)) ∧
      r.2.rescanned = (freedOf w v).filter (present v) ∧
      (∀ p, find r.1.state.table p =
        if within (freedOf w v) p && !within v.locked p && wanted p then find v.entries p
        else find w.state.table p) ∧
      ∀ p, refreshes r.2 r.1.state.table p = true ↔
        (within ((freedOf w v).filter (present v)) p && !within v.locked p && wanted p &&
          isKind .file (find v.entries p)) = true

def RecheckEvents (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault), WatchOK w → VaultOK v → FreedApart w v →
    agreesOutside (w.unreadable ++ v.locked) w.state.table v.entries = true →
    (∀ e ∈ w.state.table, within ((freedOf w v).filter (fun u => !present v u)) e.1 = true →
      ∀ f ∈ v.entries, within ((freedOf w v).filter (present v)) f.1 = true → f.2.ino ≠ e.2.ino) →
    let r := recheckWith k w v
    (∀ e ∈ r.2.events, ∀ p ∈ eventPaths e, within (freedOf w v) p = true ∧ within v.locked p = false) ∧
      (∃ t, replay (kinds w.state.table) r.2.events = some t ∧
        ∀ p, findK t p = (find r.1.state.table p).map (·.kind)) ∧
      ∀ e, (e ∈ r.2.events ∧
          (eventPaths e).any (within ((freedOf w v).filter (fun u => !present v u))) = true) ↔
        ∃ p m, find w.state.table p = some m ∧
          within ((freedOf w v).filter (fun u => !present v u)) p = true ∧ e = .removed p m.kind

def BatchFreesLikeRecheck (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault) (b : Batch), WatchOK w → VaultOK v → FreedApart w v →
    agreesOutside (w.unreadable ++ v.locked) w.state.table v.entries = true →
    (∀ u ∈ freedOf w v, reaches b u = true) → (∀ t ∈ b.touched ++ b.rescan, within (freedOf w v) t = true) →
    let h := handleWith k w v b
    let r := recheckWith k w v
    h.1.unreadable = r.1.unreadable ∧ h.1.timer = r.1.timer ∧ h.2.unreadable = r.2.unreadable ∧
      h.2.rescanned = b.rescan ++ r.2.rescanned ∧
      (∀ p, find h.1.state.table p = find r.1.state.table p) ∧
      ∀ e, e ∈ h.2.events ↔ e ∈ r.2.events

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
