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

def FreedApart (w : Watching) (v : Vault) : Prop :=
  ∀ l ∈ v.locked, ∀ u ∈ freedOf w v, related u l = true → strictUnder u l = true

def NoLockedMove (w : Watching) (v : Vault) : Prop :=
  ∀ u ∈ freedOf w v, present v u = false → ∀ l ∈ v.locked,
    sameObject correct (find w.state.table u) (find v.entries l) = false

def NoReadableMove (w : Watching) (v : Vault) : Prop :=
  ∀ u ∈ keys w.state.table, present v u = false → within (w.unreadable ++ v.locked) u = false →
    ∀ l ∈ v.locked, sameObject correct (find w.state.table u) (find v.entries l) = false

def movedInto (w : Watching) (v : Vault) (l : Path) : Bool :=
  (keys w.state.table).any (fun u => !present v u && sameObject correct (find w.state.table u) (find v.entries l))

def shownDisk (hidden : List Path) (sh : Table) (w : World) : World := seenFrom true hidden [] [] sh w

def insideOf (us : List Path) (b : Batch) : Batch := ⟨b.touched.filter (within us), b.rescan.filter (within us)⟩

def outsideOf (us : List Path) (b : Batch) : Batch :=
  ⟨b.touched.filter (fun t => !within us t), b.rescan.filter (fun t => !within us t)⟩

def LockedRename (w : Watching) (v : Vault) (b : Batch) (u l : Path) : Prop :=
  WatchOK w ∧ VaultOK v ∧ present v u = false ∧ l ∈ v.locked ∧
    sameObject correct (find w.state.table u) (find v.entries l) = true ∧
    (∀ t ∈ b.touched ++ b.rescan, t = u ∨ t = l) ∧ u ∈ b.touched ∧ l ∈ b.touched ∧
    (∀ x ∈ w.unreadable, x ≠ u → related x u = false ∧ related x l = false) ∧
    (∀ x ∈ v.locked, x ≠ l → related x u = false ∧ related x l = false) ∧
    (∀ e ∈ w.state.table, l.isPrefixOf e.1 = false) ∧
    ((w.state.table.filter (fun e => u.isPrefixOf e.1)).map (·.2.ino)).Nodup ∧
    agreesOutside (u :: w.unreadable ++ v.locked) w.state.table v.entries = true

def renamesOf (sh : Table) (u l : Path) : List Event :=
  (sh.filter (fun e => u.isPrefixOf e.1)).map (fun e => .renamed e.1 (moveUnder u l e.1) e.2.kind false)

def PlainWhenNothingLocked (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault) (b : Batch), w.unreadable = [] → v.locked = [] →
    let h := handleWith k w v b
    h.1.state = settle w.state v.world b ∧ h.1.unreadable = [] ∧ h.1.timer = false ∧
      h.2 = ⟨(normalise w.state.table v.world.fs (widen fixed w.state v.world b)).events,
        (normalise w.state.table v.world.fs (widen fixed w.state v.world b)).rescanned, []⟩

def BatchHidesTheSet (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault) (b : Batch), WatchOK w → VaultOK v →
    let h := handleWith k w v b
    ∀ e ∈ h.2.events, ∀ p ∈ eventPaths e, within (h.1.unreadable ++ v.locked) p = true →
      ∃ l ∈ v.locked, l.isPrefixOf p = true ∧ movedInto w v l = true

def SetSurvivesUnrelatedBatches (k : Locking) : Prop :=
  ∀ (w : Watching) (bs : List (Vault × Batch)), WatchOK w → (∀ vb ∈ bs, VaultOK vb.1) →
    (∀ vb ∈ bs, ∀ u ∈ w.unreadable, reaches vb.2 u = false) →
    (∀ vb ∈ bs, ∀ l ∈ vb.1.locked, reaches vb.2 l = false) →
    (handleBatches k w bs).unreadable = w.unreadable ∧
      ∀ p, within w.unreadable p = true → find (handleBatches k w bs).state.table p = find w.state.table p

def SetLearnsReached (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault) (b : Batch), WatchOK w → VaultOK v → NoReadableMove w v →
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
  ∀ (w : Watching) (v : Vault), WatchOK w → VaultOK v → FreedApart w v → NoLockedMove w v →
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
  ∀ (w : Watching) (v : Vault), WatchOK w → VaultOK v → FreedApart w v → NoLockedMove w v →
    agreesOutside (w.unreadable ++ v.locked) w.state.table v.entries = true →
    let r := recheckWith k w v
    let shown := shownDisk (r.1.unreadable ++ v.locked) w.state.table v.world
    let b : Batch := ⟨(freedOf w v).filter (fun u => !present v u), (freedOf w v).filter (present v)⟩
    r.2.events = (normalise w.state.table shown.fs (widen fixed w.state shown b)).events ∧
      ∀ e ∈ r.2.events, ∀ p ∈ eventPaths e, within (freedOf w v) p = true ∧ within v.locked p = false

def BatchFreesLikeRecheck (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault) (b : Batch), WatchOK w → VaultOK v → FreedApart w v →
    agreesOutside (w.unreadable ++ v.locked) w.state.table v.entries = true →
    (∀ u ∈ freedOf w v, reaches b u = true) → (∀ t ∈ b.touched ++ b.rescan, within (freedOf w v) t = true) →
    let h := handleWith k w v b
    let r := recheckWith k w v
    h.1.unreadable = r.1.unreadable ∧ h.1.timer = r.1.timer ∧ h.2.unreadable = r.2.unreadable ∧
      h.2.rescanned = b.rescan ++ r.2.rescanned ∧
      (∀ p, find h.1.state.table p = find r.1.state.table p) ∧ h.2.events.Perm r.2.events

def MixedBatchComposes (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault) (b : Batch), WatchOK w → VaultOK v → FreedApart w v → NoLockedMove w v →
    (∀ u ∈ freedOf w v, reaches b u = true) →
    let o := outsideOf (freedOf w v) b
    (∀ t ∈ o.touched ++ o.rescan, ∀ x ∈ w.unreadable ++ v.locked, related t x = false) →
    agreesOutside (w.unreadable ++ v.locked ++ o.touched ++ o.rescan) w.state.table v.entries = true →
    (∀ e ∈ w.state.table ++ v.entries, ∀ f ∈ w.state.table ++ v.entries, within (freedOf w v) e.1 = true →
      within (o.touched ++ o.rescan) f.1 = true → e.2.ino ≠ f.2.ino) →
    let h := handleWith k w v b
    let h1 := handleWith k w v (insideOf (freedOf w v) b)
    let h2 := handleWith k h1.1 v o
    h.1.unreadable = h2.1.unreadable ∧ h.1.timer = h2.1.timer ∧
      (∀ p, find h.1.state.table p = find h2.1.state.table p) ∧
      h.2.events.Perm (h1.2.events ++ h2.2.events) ∧ h.2.rescanned.Perm (h1.2.rescanned ++ h2.2.rescanned)

def LockedRenameMoves (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault) (b : Batch) (u l : Path), LockedRename w v b u l →
    let h := handleWith k w v b
    h.1.unreadable.Nodup ∧ (∀ x, x ∈ h.1.unreadable ↔ (x ∈ w.unreadable ∧ x ≠ u) ∨ x = l) ∧
      (∀ p, find h.1.state.table p =
        if l.isPrefixOf p then find w.state.table (moveUnder l u p)
        else if u.isPrefixOf p then none else find w.state.table p) ∧
      h.2.events.Perm (renamesOf w.state.table u l)

def MovedRefreshesOnUnlock (k : Locking) : Prop :=
  ∀ (w : Watching) (v v' : Vault) (b : Batch) (u l : Path), LockedRename w v b u l →
    (∀ x ∈ w.unreadable, x ≠ u → x ∈ v.locked) → v'.world = v.world → v'.locked = v.locked.erase l →
    (∀ p ∈ keys v.entries ++ (keys w.state.table).map (moveUnder u l), l.isPrefixOf p = true →
      (find v.entries p).map (fun n => (n.ino, n.kind)) =
        (find w.state.table (moveUnder l u p)).map (fun n => (n.ino, n.kind))) →
    let r := recheckWith k (handleWith k w v b).1 v'
    (∀ x, x ∈ r.1.unreadable ↔ x ∈ w.unreadable ∧ x ≠ u) ∧
      (∀ p, l.isPrefixOf p = true → find r.1.state.table p = find v.entries p) ∧
      r.2.events.Nodup ∧
      ∀ ev, ev ∈ r.2.events ↔ ∃ p n o, l.isPrefixOf p = true ∧ find v.entries p = some n ∧
        find w.state.table (moveUnder l u p) = some o ∧ n.kind ≠ .dir ∧
        (o.stamp ≠ n.stamp ∨ o.cstamp ≠ n.cstamp) ∧ ev = .changed p n.kind

def OldPathIsFree (k : Locking) : Prop :=
  ∀ (w : Watching) (v v' : Vault) (b : Batch) (u l : Path), LockedRename w v b u l → VaultOK v' →
    v'.locked = v.locked →
    (∀ p ∈ keys v.entries ++ keys v'.entries, u.isPrefixOf p = false → find v'.entries p = find v.entries p) →
    (∀ f ∈ v'.entries, u.isPrefixOf f.1 = true → ∀ e ∈ w.state.table, e.2.ino ≠ f.2.ino) →
    let h := handleWith k w v b
    let h' := handleWith k h.1 v' ⟨[u], []⟩
    h'.1.unreadable = h.1.unreadable ∧
      (∀ p, find h'.1.state.table p =
        if u.isPrefixOf p then find (view v'.entries) p else find h.1.state.table p) ∧
      h'.2.events.Perm (((view v'.entries).filter (fun f => u.isPrefixOf f.1)).map (fun f => .created f.1 f.2.kind))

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
