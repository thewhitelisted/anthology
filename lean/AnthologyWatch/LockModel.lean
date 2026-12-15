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
  pending : List Path

structure Sent where
  events : List Event
  rescanned : List Path
  unreadable : List Path

def within (us : List Path) (p : Path) : Bool := us.any (fun u => u.isPrefixOf p)

def reaches (b : Batch) (u : Path) : Bool :=
  (b.touched ++ b.rescan).any (fun t => t.isPrefixOf u || u.isPrefixOf t)

def eventPaths (e : Event) : List Path := [preSubject e, postSubject e].filterMap id

def present (v : Vault) (u : Path) : Bool := (find v.entries u).isSome

def movedEntries (mv : List (Path × Path)) (sh : Table) : Table :=
  mv.flatMap (fun m => (sh.filter (fun e => m.1.isPrefixOf e.1)).map (fun e => (moveUnder m.1 m.2 e.1, e.2)))

def frozen (keep : Bool) (hidden erased : List Path) (mv : List (Path × Path)) (sh d : Table) : Table :=
  d.filter (fun e => !within hidden e.1 && !within erased e.1) ++
    (if keep then sh.filter (fun e => within hidden e.1 && !within (mv.map (·.2)) e.1) ++ movedEntries mv sh
      else [])

def seenFrom (keep : Bool) (hidden erased : List Path) (mv : List (Path × Path)) (sh : Table) (w : World) : World :=
  ⟨{ w.fs with
      entries := frozen keep hidden erased mv sh w.fs.entries
      locate := w.fs.locate.map (fun f i => (f i).filter (fun p => !within hidden p && !within erased p)) },
    w.outside⟩

def movedInto (sh : Table) (v : Vault) (l : Path) : Bool :=
  (keys sh).any (fun u => !present v u && sameObject correct (find sh u) (find v.entries l))

def movesOf (sh : Table) (v : Vault) (srcs : List (Path × List Path)) : List (Path × Path) :=
  let pairs := srcs.filterMap (fun s =>
    match s.2.filter (fun l => sameObject correct (find sh s.1) (find v.entries l)) with
    | [l] => some (s.1, l)
    | _ => none)
  pairs.filter (fun p => !pairs.any (fun q => strictUnder q.1 p.1) && (pairs.filter (·.2 == p.2)).length == 1)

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
  plainWhenNothingFreed : Bool := true
  eventsSeen : Bool := true
  reportsReread : Bool := true
  quietUnchanged : Bool := true
  keepsIdentity : Bool := true
  keepsOutsideEdits : Bool := true
  movesLocked : Bool := true
  movesReadable : Bool := true
  dropsMovedSource : Bool := true
  keepsRevivedShadow : Bool := true
  movesInBusyBatches : Bool := true
  hidesUnreached : Bool := true
  defersGone : Bool := true
  removesPending : Bool := true
  movesPending : Bool := true
  holdsInSet : Bool := true
  holdsTopmost : Bool := true
  dropsNestedMoved : Bool := true
  defersGoneInBatches : Bool := true
  movesPendingInBusyBatches : Bool := true
  removesUnseenMatch : Bool := true

def locking : Locking := {}

def reshaped (k : Locking) (back : List Path) (seen : Table) (evs : List Event) : List Event :=
  let evs := if k.reportsReread then evs else evs.filter (fun
    | .changed p _ => !within back p
    | _ => true)
  let evs := if k.quietUnchanged then evs else evs ++ (seen.filter (fun e =>
    within back e.1 && isKind .file (some e.2) && !evs.any (fun x => eventPaths x |>.contains e.1))).map
      (fun e => Event.changed e.1 e.2.kind)
  if k.keepsIdentity then evs else evs.flatMap (fun
    | .changed p kd => [.removed p kd, .created p kd]
    | .renamed p q kd _ => [.removed p kd, .created q kd]
    | x => [x])

def passWith (k : Locking) (w : Watching) (v : Vault) (b : Batch) (probe held : List Path) : Watching × Sent :=
  let freed := probe.filter (fun u => !v.locked.contains u)
  let back := freed.filter (fun u => present v u && k.revives)
  let gone := freed.filter (fun u => !(present v u && k.revives))
  let rescans := back ++ (if k.dropsGone then [] else gone)
  let b0 : Batch := if k.keepsOutsideEdits || freed.isEmpty then b
    else ⟨b.touched.filter (within freed), b.rescan.filter (within freed)⟩
  let b' : Batch := ⟨b0.touched ++ (if k.touchesGone then gone else []), b0.rescan ++ rescans⟩
  let found := if k.learns then v.locked.filter (reaches (if k.learnsWidened then b' else b)) else []
  let lost := if k.movesReadable then (keys w.state.table).filter (fun x =>
      !present v x && !within (w.unreadable ++ v.locked) x && reaches b' x) else []
  let fresh := found.filter (fun l => !w.unreadable.contains l)
  let pend := if k.movesPending then w.pending.filter (fun u =>
      !probe.contains u && !held.contains u && !present v u && !v.locked.contains u) else []
  let goneSrcs := (gone.filter (fun u => !present v u)).filter (fun u => k.movesPending || !w.pending.contains u)
  let mv0 := if k.movesLocked then movesOf w.state.table v
      ((goneSrcs ++ pend ++ held).map (·, found) ++ lost.map (·, fresh)) else []
  let busy := (b.touched ++ b.rescan).any (fun t => !within freed t && !within held t &&
    !mv0.any (fun m => t.isPrefixOf m.1 || m.1.isPrefixOf t || t.isPrefixOf m.2 || m.2.isPrefixOf t))
  let mv1 := if !k.movesInBusyBatches && busy then [] else mv0
  let mv := if !k.movesPendingInBusyBatches && busy && freed.isEmpty then mv1.filter (fun m => !pend.contains m.1)
    else mv1
  let movedSrc := fun (u : Path) => mv.any (fun m => if k.dropsNestedMoved then m.1.isPrefixOf u else m.1 == u)
  let held' := held.filter (fun u => !movedSrc u)
  let kept := w.unreadable.filter (fun u =>
    (if movedSrc u then !k.dropsMovedSource else !freed.contains u) && (k.holdsInSet || !held'.contains u))
  let set := (if k.dedups then dedup else id) ((if k.keepsSet then kept else []) ++ found)
  let pending := held' ++ w.pending.filter (fun u => set.contains u && !probe.contains u && !held.contains u)
  let hidden := kept ++ found ++
    (if k.hidesUnreached then v.locked
      else v.locked.filter (fun l => found.contains l || !movedInto w.state.table v l))
  let seen := seenFrom k.freezesLocked hidden (gone.filter (present v)) mv w.state.table v.world
  let b'' : Batch :=
    ⟨b'.touched ++ mv.map (·.2) ++ (mv.map (·.1)).filter (fun u => pend.contains u || held.contains u), b'.rescan⟩
  let sh := if k.keepsRevivedShadow then w.state.table else w.state.table.filter (fun e => !within back e.1)
  let shown := if k.eventsSeen then seen else v.world
  let out := normalise sh shown.fs (widen fixed w.state shown b'')
  let evs := reshaped k back seen.fs.entries out.events
  (⟨settleWith fixed w.state (if k.settlesSeen then seen else v.world) b'', set,
      if k.disarms then !set.isEmpty else w.timer || !set.isEmpty, pending⟩,
    ⟨if !k.plainWhenNothingFreed && freed.isEmpty then [] else evs, out.rescanned,
      if k.reportsWhole then set else found⟩)

def heldOf (k : Locking) (w : Watching) (v : Vault) (cs : List Path) : List Path :=
  if k.defersGone then cs.filter (fun u =>
    !v.locked.contains u && !present v u &&
      (!k.removesPending || !w.pending.contains u ||
        (!k.removesUnseenMatch && v.locked.any (fun l => sameObject correct (find w.state.table u) (find v.entries l)))) &&
      !w.unreadable.any (fun x => !v.locked.contains x && strictUnder x u &&
        (k.holdsTopmost || present v x || (k.removesPending && w.pending.contains x))))
  else []

def handleWith (k : Locking) (w : Watching) (v : Vault) (b : Batch) : Watching × Sent :=
  let reached := if k.batchesProbe then w.unreadable.filter (reaches b) else []
  let held := if k.defersGoneInBatches then heldOf k w v reached else []
  passWith k w v b (reached.filter (fun u => !within held u)) held

def recheckWith (k : Locking) (w : Watching) (v : Vault) : Watching × Sent :=
  passWith k w v ⟨[], []⟩
    ((if k.rechecksAll then w.unreadable else w.unreadable.take 1).filter (fun u => !within (heldOf k w v w.unreadable) u))
    (heldOf k w v w.unreadable)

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
        ({ w with state := ⟨if k.recordsOwn then record w.state.table t op else w.state.table,
            w.state.doubted ++ ownInos w.state.table op⟩ }, onEntries v t, none)

def handleBatches (k : Locking) (w : Watching) : List (Vault × Batch) → Watching
  | [] => w
  | vb :: rest => handleBatches k (handleWith k w vb.1 vb.2).1 rest

end AnthologyWatch
