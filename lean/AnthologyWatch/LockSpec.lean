import AnthologyWatch.LockModel
import AnthologyWatch.RunSpec

namespace AnthologyWatch

def VaultOK (v : Vault) : Prop :=
  diskWF v.entries = true ∧ LocateSound v.world.fs ∧ v.locked.Nodup ∧
    ∀ u ∈ v.locked, wanted u = true ∧
      (isKind .dir (find v.entries u) || isKind .file (find v.entries u)) = true

def WatchOK (w : Watching) : Prop :=
  shadowWF w.state.table = true ∧ w.unreadable.Nodup ∧ (∀ u ∈ w.unreadable, wanted u = true) ∧
    w.pending.Nodup ∧ ∀ u ∈ w.pending, u ∈ w.unreadable

def agreesOutside (hidden : List Path) (sh d : Table) : Bool := (diffPaths sh d).all (within hidden)

def related (a b : Path) : Bool := a.isPrefixOf b || b.isPrefixOf a

def refreshes (s : Sent) (t : Table) (p : Path) : Bool :=
  s.rescanned.any (·.isPrefixOf p) && !within s.unreadable p && isKind .file (find t p)

def freedOf (w : Watching) (v : Vault) : List Path := w.unreadable.filter (fun u => !v.locked.contains u)

def heldPaths (w : Watching) (v : Vault) : List Path :=
  (freedOf w v).filter (fun u => !present v u && !w.pending.contains u && !(freedOf w v).any (strictUnder · u))

def releasedOf (w : Watching) (v : Vault) : List Path :=
  (freedOf w v).filter (fun u => !within (heldPaths w v) u)

def FreedApart (w : Watching) (v : Vault) : Prop :=
  ∀ l ∈ v.locked, ∀ u ∈ freedOf w v, related u l = true → strictUnder u l = true

def NoLockedMove (w : Watching) (v : Vault) : Prop :=
  ∀ u ∈ freedOf w v, present v u = false → ∀ l ∈ v.locked,
    sameObject correct (find w.state.table u) (find v.entries l) = false

def NoMoveIntoReached (w : Watching) (v : Vault) (b : Batch) : Prop :=
  ∀ u ∈ keys w.state.table, present v u = false →
    (reaches b u = true ∧ within (w.unreadable ++ v.locked) u = false) ∨ u ∈ w.pending →
    ∀ l ∈ v.locked, reaches b l = true → sameObject correct (find w.state.table u) (find v.entries l) = false

def reachedThrough (w : Watching) (b : Batch) (l : Path) : Bool :=
  reaches b l || (w.unreadable.filter (reaches b)).any (·.isPrefixOf l)

def shownDisk (hidden : List Path) (sh : Table) (w : World) : World := seenFrom true hidden [] [] sh w

def insideOf (us : List Path) (b : Batch) : Batch := ⟨b.touched.filter (within us), b.rescan.filter (within us)⟩

def outsideOf (us : List Path) (b : Batch) : Batch :=
  ⟨b.touched.filter (fun t => !within us t), b.rescan.filter (fun t => !within us t)⟩

def RenameCore (w : Watching) (v : Vault) (u l : Path) : Prop :=
  WatchOK w ∧ VaultOK v ∧ present v u = false ∧ l ∈ v.locked ∧
    sameObject correct (find w.state.table u) (find v.entries l) = true ∧
    (∀ x ∈ w.unreadable, u.isPrefixOf x = false → related x u = false ∧ related x l = false) ∧
    (∀ x ∈ v.locked, x ≠ l → related x u = false ∧ related x l = false) ∧
    (∀ e ∈ w.state.table, l.isPrefixOf e.1 = false) ∧
    ((w.state.table.filter (fun e => u.isPrefixOf e.1)).map (·.2.ino)).Nodup ∧
    (∀ x ∈ w.pending, x ≠ u → sameObject correct (find w.state.table x) (find v.entries l) = false) ∧
    (diffPaths w.state.table v.entries).all (fun p =>
      within (u :: w.unreadable ++ v.locked) p || (!related p u && !related p l &&
        !(w.state.table ++ v.entries).any (fun e => related e.1 p && (w.state.doubted.contains e.2.ino ||
          (w.state.table ++ v.entries).any (fun f => (related f.1 u || related f.1 l) && f.2.ino == e.2.ino))))) = true

def RenameBatch (b : Batch) (u l : Path) : Prop :=
  (∀ t ∈ b.touched ++ b.rescan, t = u ∨ t = l) ∧ l ∈ b.touched

def LockedRename (w : Watching) (v : Vault) (b : Batch) (u l : Path) : Prop :=
  RenameCore w v u l ∧ RenameBatch b u l ∧ u ∈ b.touched

def renamesOf (sh : Table) (u l : Path) : List Event :=
  (sh.filter (fun e => u.isPrefixOf e.1)).map (fun e => .renamed e.1 (moveUnder u l e.1) e.2.kind false)

def PlainWhenNothingLocked (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault) (b : Batch), w.unreadable = [] → v.locked = [] →
    let h := handleWith k w v b
    h.1.state = settle w.state v.world b ∧ h.1.unreadable = [] ∧ h.1.timer = false ∧ h.1.pending = [] ∧
      h.2 = ⟨(normalise w.state.table v.world.fs (widen fixed w.state v.world b)).events,
        (normalise w.state.table v.world.fs (widen fixed w.state v.world b)).rescanned, []⟩

def BatchHidesTheSet (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault) (b : Batch), WatchOK w → VaultOK v →
    let h := handleWith k w v b
    ∀ e ∈ h.2.events, ∀ p ∈ eventPaths e, within (h.1.unreadable ++ v.locked) p = true →
      ∃ l ∈ v.locked, l.isPrefixOf p = true ∧ reachedThrough w b l = true ∧ movedInto w.state.table v l = true

def SetSurvivesUnrelatedBatches (k : Locking) : Prop :=
  ∀ (w : Watching) (bs : List (Vault × Batch)), WatchOK w → (∀ vb ∈ bs, VaultOK vb.1) →
    (∀ vb ∈ bs, ∀ u ∈ w.unreadable, reaches vb.2 u = false) →
    (∀ vb ∈ bs, ∀ l ∈ vb.1.locked, reaches vb.2 l = false) →
    (handleBatches k w bs).unreadable = w.unreadable ∧ (handleBatches k w bs).pending = w.pending ∧
      ∀ p, within w.unreadable p = true → find (handleBatches k w bs).state.table p = find w.state.table p

def SetLearnsReached (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault) (b : Batch), WatchOK w → VaultOK v → NoMoveIntoReached w v b →
    (∀ u ∈ w.unreadable, reaches b u = true → u ∈ v.locked) →
    (handleWith k w v b).1.unreadable.Nodup ∧
      (∀ u, u ∈ (handleWith k w v b).1.unreadable ↔ u ∈ w.unreadable ∨ (u ∈ v.locked ∧ reaches b u = true)) ∧
      (handleWith k w v b).1.pending = w.pending.filter (fun u => reaches b u = false) ∧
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
        (x ∈ w.unreadable ∧ (x ∈ v.locked ∨ within (heldPaths w v) x = true)) ∨
          (x ∈ v.locked ∧ ∃ u ∈ releasedOf w v, strictUnder u x = true)) ∧
      r.1.pending = heldPaths w v ++
        w.pending.filter (fun x => within (heldPaths w v) x && !(heldPaths w v).contains x) ∧
      r.2.rescanned = (freedOf w v).filter (present v) ∧
      (∀ p, find r.1.state.table p =
        if within (releasedOf w v) p && !within v.locked p && wanted p then find v.entries p
        else find w.state.table p) ∧
      ∀ p, refreshes r.2 r.1.state.table p = true ↔
        (within ((freedOf w v).filter (present v)) p && !within v.locked p && wanted p &&
          isKind .file (find v.entries p)) = true

def RecheckEvents (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault), WatchOK w → VaultOK v → FreedApart w v → NoLockedMove w v →
    agreesOutside (w.unreadable ++ v.locked) w.state.table v.entries = true →
    let r := recheckWith k w v
    let shown := shownDisk (r.1.unreadable ++ v.locked) w.state.table v.world
    let b : Batch := ⟨(releasedOf w v).filter (fun u => !present v u), (freedOf w v).filter (present v)⟩
    r.2.events = (normalise w.state.table shown.fs (widen fixed w.state shown b)).events ∧
      ∀ e ∈ r.2.events, ∀ p ∈ eventPaths e, within (releasedOf w v) p = true ∧ within v.locked p = false

def BatchFreesLikeRecheck (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault) (b : Batch), WatchOK w → VaultOK v → FreedApart w v →
    agreesOutside (w.unreadable ++ v.locked) w.state.table v.entries = true →
    (∀ u ∈ freedOf w v, reaches b u = true) → (∀ t ∈ b.touched ++ b.rescan, within (freedOf w v) t = true) →
    let h := handleWith k w v b
    let r := recheckWith k w v
    h.1.unreadable = r.1.unreadable ∧ h.1.timer = r.1.timer ∧ h.2.unreadable = r.2.unreadable ∧
      h.1.pending = heldPaths w v ++ w.pending.filter (fun u =>
        (within (heldPaths w v) u || !reaches b u) && !(heldPaths w v).contains u) ∧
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
    h.1.unreadable = h2.1.unreadable ∧ h.1.pending = h2.1.pending ∧ h.1.timer = h2.1.timer ∧
      (∀ p, find h.1.state.table p = find h2.1.state.table p) ∧
      h.2.events.Perm (h1.2.events ++ h2.2.events) ∧ h.2.rescanned.Perm (h1.2.rescanned ++ h2.2.rescanned)

def movedTable (sh : Table) (u l p : Path) : Option Meta :=
  if l.isPrefixOf p then find sh (moveUnder l u p) else if u.isPrefixOf p then none else find sh p

def LockedRenameMoves (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault) (b : Batch) (u l : Path), LockedRename w v b u l →
    let h := handleWith k w v b
    h.1.unreadable.Nodup ∧ (∀ x, x ∈ h.1.unreadable ↔ (x ∈ w.unreadable ∧ u.isPrefixOf x = false) ∨ x = l) ∧
      h.1.pending = w.pending.filter (fun x => !u.isPrefixOf x) ∧
      (∀ p, find h.1.state.table p = movedTable w.state.table u l p) ∧
      h.2.events.Perm (renamesOf w.state.table u l)

def OutsideOf (w : Watching) (v : Vault) (o : Batch) (u l : Path) : Prop :=
  (∀ t ∈ o.touched ++ o.rescan, ∀ x ∈ u :: l :: w.unreadable ++ v.locked, related t x = false) ∧
    ∀ e ∈ w.state.table ++ v.entries, ∀ f ∈ w.state.table ++ v.entries, (related e.1 u || related e.1 l) = true →
      within (o.touched ++ o.rescan) f.1 = true → e.2.ino ≠ f.2.ino

def LockedRenameComposes (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault) (b o : Batch) (u l : Path), LockedRename w v b u l → OutsideOf w v o u l →
    let h := handleWith k w v ⟨b.touched ++ o.touched, b.rescan ++ o.rescan⟩
    let h1 := handleWith k w v b
    let h2 := handleWith k h1.1 v o
    h.1.unreadable = h2.1.unreadable ∧ h.1.pending = h2.1.pending ∧ h.1.timer = h2.1.timer ∧
      (∀ p, find h.1.state.table p = find h2.1.state.table p) ∧
      h.2.events.Perm (h1.2.events ++ h2.2.events) ∧ h.2.rescanned.Perm (h1.2.rescanned ++ h2.2.rescanned)

def RootRescanMoves (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault) (u l : Path), RenameCore w v u l →
    (∀ x ∈ w.unreadable, u.isPrefixOf x = false → x ∈ v.locked) → (∀ x ∈ v.locked, x ≠ l → x ∈ w.unreadable) →
    (∀ x ∈ v.locked, x ≠ l → sameObject correct (find w.state.table u) (find v.entries x) = false) →
    agreesOutside (u :: w.unreadable ++ v.locked) w.state.table v.entries = true →
    let h := handleWith k w v wholeVault
    h.1.unreadable.Nodup ∧ (∀ x, x ∈ h.1.unreadable ↔ (x ∈ w.unreadable ∧ u.isPrefixOf x = false) ∨ x = l) ∧
      h.1.pending = [] ∧ h.2.rescanned = [[]] ∧
      (∀ p, find h.1.state.table p = movedTable w.state.table u l p) ∧
      h.2.events.Perm (renamesOf w.state.table u l)

def HeldRename (w : Watching) (v : Vault) (u l : Path) : Prop :=
  RenameCore w v u l ∧ u ∈ w.unreadable ∧ u ∉ w.pending ∧ ∀ x ∈ w.unreadable, u.isPrefixOf x = false → x ∈ v.locked

def RecheckThenRenameMoves (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault) (b : Batch) (u l : Path), HeldRename w v u l → RenameBatch b u l →
    let r := recheckWith k w v
    let h := handleWith k r.1 v b
    r.1.unreadable = w.unreadable ∧ r.1.pending = u :: w.pending.filter (u.isPrefixOf ·) ∧ r.1.timer = true ∧
      (∀ p, find r.1.state.table p = find w.state.table p) ∧ r.2.events = [] ∧ r.2.rescanned = [] ∧
      h.1.unreadable.Nodup ∧ (∀ x, x ∈ h.1.unreadable ↔ (x ∈ w.unreadable ∧ u.isPrefixOf x = false) ∨ x = l) ∧
      h.1.pending = [] ∧ (∀ p, find h.1.state.table p = movedTable w.state.table u l p) ∧
      h.2.events.Perm (renamesOf w.state.table u l)

def RecheckThenRenameComposes (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault) (b o : Batch) (u l : Path), HeldRename w v u l → RenameBatch b u l →
    OutsideOf w v o u l →
    let r := recheckWith k w v
    let h := handleWith k r.1 v ⟨b.touched ++ o.touched, b.rescan ++ o.rescan⟩
    let h1 := handleWith k r.1 v b
    let h2 := handleWith k h1.1 v o
    h.1.unreadable = h2.1.unreadable ∧ h.1.pending = h2.1.pending ∧ h.1.timer = h2.1.timer ∧
      (∀ p, find h.1.state.table p = find h2.1.state.table p) ∧
      h.2.events.Perm (h1.2.events ++ h2.2.events) ∧ h.2.rescanned.Perm (h1.2.rescanned ++ h2.2.rescanned)

def OldPathBatch (b : Batch) (u : Path) : Prop := (∀ t ∈ b.touched ++ b.rescan, u.isPrefixOf t = true) ∧ u ∈ b.touched

def SplitRenameMoves (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault) (b b' : Batch) (u l : Path), HeldRename w v u l → OldPathBatch b u →
    RenameBatch b' u l → u ∉ b'.touched →
    let h := handleWith k w v b
    let h' := handleWith k h.1 v b'
    h.1.unreadable = w.unreadable ∧ h.1.pending = u :: w.pending ∧ h.1.timer = true ∧
      (∀ p, find h.1.state.table p = find w.state.table p) ∧ h.2.events = [] ∧
      h'.1.unreadable.Nodup ∧ (∀ x, x ∈ h'.1.unreadable ↔ (x ∈ w.unreadable ∧ u.isPrefixOf x = false) ∨ x = l) ∧
      h'.1.pending = w.pending.filter (fun x => !u.isPrefixOf x) ∧
      (∀ p, find h'.1.state.table p = movedTable w.state.table u l p) ∧
      h'.2.events.Perm (renamesOf w.state.table u l)

def removalsOf (sh : Table) (u : Path) : List Event :=
  (sh.filter (fun e => u.isPrefixOf e.1)).map (fun e => .removed e.1 e.2.kind)

def UnseenMoveIsRemoved (k : Locking) : Prop :=
  ∀ (w : Watching) (v : Vault) (u l : Path), RenameCore w v u l → u ∈ w.pending →
    (∀ x ∈ w.unreadable, u.isPrefixOf x = false → x ∈ v.locked) →
    let r := recheckWith k w v
    (∀ x, x ∈ r.1.unreadable ↔ x ∈ w.unreadable ∧ u.isPrefixOf x = false) ∧ r.1.pending = [] ∧
      (∀ p, find r.1.state.table p = if u.isPrefixOf p then none else find w.state.table p) ∧
      r.2.events.Perm (removalsOf w.state.table u)

def MovedRefreshesOnUnlock (k : Locking) : Prop :=
  ∀ (w : Watching) (v v' : Vault) (b : Batch) (u l : Path), LockedRename w v b u l →
    (∀ x ∈ w.unreadable, u.isPrefixOf x = false → x ∈ v.locked) → v'.world = v.world → v'.locked = v.locked.erase l →
    (∀ p ∈ keys v.entries ++ (keys w.state.table).map (moveUnder u l), l.isPrefixOf p = true →
      (find v.entries p).map (fun n => (n.ino, n.kind)) =
        (find w.state.table (moveUnder l u p)).map (fun n => (n.ino, n.kind))) →
    let r := recheckWith k (handleWith k w v b).1 v'
    (∀ x, x ∈ r.1.unreadable ↔ x ∈ w.unreadable ∧ u.isPrefixOf x = false) ∧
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
    (∀ u ∈ w.pending, u ∈ w.unreadable) →
    (beatWith k w v beat).1.timer = !(beatWith k w v beat).1.unreadable.isEmpty ∧
      ∀ u ∈ (beatWith k w v beat).1.pending, u ∈ (beatWith k w v beat).1.unreadable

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
    s.1.unreadable = w.unreadable ∧ s.1.pending = w.pending ∧ s.1.timer = w.timer ∧ s.2.2 = none ∧
      (recheckWith k s.1 s.2.1).1.unreadable = (recheckWith k w v).1.unreadable ∧
      (recheckWith k s.1 s.2.1).1.pending = (recheckWith k w v).1.pending ∧
      (recheckWith k s.1 s.2.1).2.rescanned = (recheckWith k w v).2.rescanned ∧
      (recheckWith k s.1 s.2.1).2.events.Perm (recheckWith k w v).2.events

end AnthologyWatch
