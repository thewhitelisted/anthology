import AnthologyWatch.RunModel

namespace AnthologyWatch

structure Vault where
  world : World
  locked : List Path

def Vault.entries (v : Vault) : Table := v.world.fs.entries

structure Watching where
  state : WatchState
  unreadable : List Path
  timer : Bool

structure Sent where
  events : List Event
  rescanned : List Path
  unreadable : List Path

def within (us : List Path) (p : Path) : Bool := us.any (fun u => u.isPrefixOf p)

def reaches (b : Batch) (u : Path) : Bool :=
  (b.touched ++ b.rescan).any (fun t => t.isPrefixOf u || u.isPrefixOf t)

def present (v : Vault) (u : Path) : Bool := (find v.entries u).isSome

def frozen (keep : Bool) (hidden erased : List Path) (sh d : Table) : Table :=
  d.filter (fun e => !within hidden e.1 && !within erased e.1) ++
    (if keep then sh.filter (fun e => within hidden e.1) else [])

def seenFrom (keep : Bool) (hidden erased : List Path) (sh : Table) (w : World) : World :=
  ⟨{ w.fs with
      entries := frozen keep hidden erased sh w.fs.entries
      locate := w.fs.locate.map (fun f i => (f i).filter (fun p => !within hidden p && !within erased p)) },
    w.outside⟩

structure Locking where
  keepsSet : Bool := true
  dedups : Bool := true
  learns : Bool := true
  learnsWidened : Bool := true
  reportsWhole : Bool := true
  revives : Bool := true
  dropsGone : Bool := true
  touchesGone : Bool := true
  freezesLocked : Bool := true
  settlesSeen : Bool := true
  rechecksAll : Bool := true
  batchesProbe : Bool := true
  disarms : Bool := true
  idleTicksQuiet : Bool := true
  ticksRecheck : Bool := true
  recordsOwn : Bool := true

def locking : Locking := {}

def passWith (k : Locking) (w : Watching) (v : Vault) (b : Batch) (probe : List Path) : Watching × Sent :=
  let freed := probe.filter (fun u => !v.locked.contains u)
  let back := freed.filter (fun u => present v u && k.revives)
  let gone := freed.filter (fun u => !(present v u && k.revives))
  let rescans := back ++ (if k.dropsGone then [] else gone)
  let b' : Batch := ⟨b.touched ++ (if k.touchesGone then gone else []), b.rescan ++ rescans⟩
  let found := if k.learns then v.locked.filter (reaches (if k.learnsWidened then b' else b)) else []
  let kept := w.unreadable.filter (fun u => !freed.contains u)
  let set := (if k.dedups then dedup else id) ((if k.keepsSet then kept else []) ++ found)
  let hidden := kept ++ found ++ v.locked
  let seen := seenFrom k.freezesLocked hidden (gone.filter (present v)) w.state.table v.world
  let out := normalise w.state.table seen.fs (widen fixed w.state seen b')
  (⟨settleWith fixed w.state (if k.settlesSeen then seen else v.world) b', set,
      if k.disarms then !set.isEmpty else w.timer || !set.isEmpty⟩,
    ⟨out.events, out.rescanned, if k.reportsWhole then set else found⟩)

def handleWith (k : Locking) (w : Watching) (v : Vault) (b : Batch) : Watching × Sent :=
  passWith k w v b (if k.batchesProbe then w.unreadable.filter (reaches b) else [])

def recheckWith (k : Locking) (w : Watching) (v : Vault) : Watching × Sent :=
  passWith k w v ⟨[], []⟩ (if k.rechecksAll then w.unreadable else w.unreadable.take 1)

def ownPaths : Own → List Path
  | .wrote p _ => [p]
  | .renamed src dst => [src, dst]
  | .removed p => [p]
  | .wroteAll ws => ws.map (·.1)

inductive Beat where
  | batch (b : Batch)
  | tick
  | own (op : Own) (c : Nat → Nat)

def onEntries (v : Vault) (t : Table) : Vault :=
  { v with world := { v.world with fs := { v.world.fs with entries := t } } }

def beatWith (k : Locking) (w : Watching) (v : Vault) : Beat → Watching × Vault × Option Sent
  | .batch b => let r := handleWith k w v b; (r.1, v, some r.2)
  | .tick =>
    if (w.timer || !k.idleTicksQuiet) && k.ticksRecheck then let r := recheckWith k w v; (r.1, v, some r.2)
    else (w, v, none)
  | .own op c =>
    if (ownPaths op).any (within v.locked) then (w, v, none)
    else match applyOwn op v.entries c with
      | none => (w, v, none)
      | some t =>
        (⟨⟨if k.recordsOwn then record w.state.table t op else w.state.table,
            w.state.doubted ++ ownInos w.state.table op⟩, w.unreadable, w.timer⟩, onEntries v t, none)

def handleBatches (k : Locking) (w : Watching) : List (Vault × Batch) → Watching
  | [] => w
  | vb :: rest => handleBatches k (handleWith k w vb.1 vb.2).1 rest

end AnthologyWatch
