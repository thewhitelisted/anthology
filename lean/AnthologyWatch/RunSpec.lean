import AnthologyWatch.Spec
import AnthologyWatch.RunModel

namespace AnthologyWatch

def announced (before after : Table) (r : Batch) (p : Path) : Bool :=
  r.touched.any (fun t => t.isPrefixOf p) || r.rescan.any (fun x => x.isPrefixOf p) ||
    match find before p, find after p with
    | some m, some n => m.ino == n.ino && r.touched.any (fun t => wanted t &&
        (inoAt before t == some m.ino || inoAt after t == some m.ino))
    | _, _ => false

def linksAnnounced (before after : Table) (r : Batch) : Bool :=
  (view after).all (fun e => e.2.kind == .dir || inoAt before e.1 == some e.2.ino ||
    (view before).all (fun s => s.2.ino != e.2.ino) ||
    (view before).any (fun s => s.2.ino == e.2.ino &&
      r.touched.any (fun t => t.isPrefixOf s.1 || t == s.1.dropLast)))

def explained (before after : Table) (r : Batch) : Bool :=
  (diffPaths (comparableTable (view before)) (comparableTable after)).all (announced before after r) &&
    linksAnnounced before after r

def worlds (d : World) : List Moment → List World
  | [] => [d]
  | m :: ms => d :: worlds (m.world d) ms

def explainedSteps (d : World) : List Moment → Bool
  | [] => true
  | m :: ms => explained d.fs.entries (m.world d).fs.entries m.sent && explainedSteps (m.world d) ms

def handles (m : Moment) (b : Batch → Bool) : Bool :=
  match m with
  | .handle h => b h
  | _ => false

def handledLater : List Moment → Bool
  | [] => true
  | m :: ms =>
    m.sent.touched.all (fun t => ms.any (fun n => handles n (fun h => h.touched.contains t))) &&
    m.sent.rescan.all (fun r => ms.any (fun n => handles n (fun h => h.rescan.contains r))) &&
    handledLater ms

def WorldOK (d0 d : World) : Prop :=
  diskWF d.fs.entries = true ∧ LocateSound d.fs ∧ d.fs.fold = d0.fs.fold

def Converges (S : Settler) (R : Recorder) : Prop :=
  ∀ (d0 : World) (ms : List Moment),
    (∀ d ∈ worlds d0 ms, WorldOK d0 d) →
    explainedSteps d0 ms = true →
    handledLater ms = true →
    SameTable (comparableTable (runWith S R (S ⟨[], []⟩ d0 wholeVault, d0) ms).1.table)
      (comparableTable (view (runWith S R (S ⟨[], []⟩ d0 wholeVault, d0) ms).2.fs.entries))

def contentOf (m : Meta) : Nat × Kind × Nat := ((comparable m).ino, (comparable m).kind, (comparable m).stamp)

def contentAt (t : Table) (x : Path) : Option (Nat × Kind × Nat) := (find t x).map contentOf

def sameAt (a b : Table) (x : Path) : Bool := (find a x).map comparable == (find b x).map comparable

def writeFits (d : Table) (p : Path) (m : Meta) : Bool :=
  wanted p && decide (m.kind ≠ .dir) && !isKind .dir (find d p) && newInode d p m &&
    (p.length == 1 || isKind .dir (find d p.dropLast))

def ownFits (d : Table) : Own → Bool
  | .wrote p m => writeFits d p m
  | .renamed src dst =>
    wanted src && wanted dst && (find d src).isSome && !below src dst && !below dst src &&
      (dst.length == 1 || isKind .dir (find d dst.dropLast)) &&
      match find d src, find d dst with
      | some m, some n => decide (m.kind ≠ .dir) && decide (n.kind ≠ .dir) && m.ino != n.ino
      | _, none => true
      | _, _ => false
  | .removed p => wanted p && (find d p).isSome
  | .wroteAll ws => ws.all (fun w => writeFits d w.1 w.2) &&
    ws.all (fun w => ws.all (fun v => w.2.ino != v.2.ino || w.1 == v.1))

def OwnRecordsOnlyWhatAnthologyDid (R : Recorder) : Prop :=
  ∀ (sh d d' : Table) (op : Own) (x : Path), recordable d op = true → recordable d' op = true →
    contentAt (R sh d op) x = contentAt (R sh d' op) x

def OwnFailsLikeTheDisk (R : Recorder) : Prop :=
  ∀ (sh d : Table) (op : Own), recordable d op = false → R sh d op = sh

def OwnAloneIsQuiet (R : Recorder) : Prop :=
  ∀ (sh d d' : Table) (op : Own) (c : Nat → Nat), shadowWF sh = true → diskWF d = true →
    SameTable (comparableTable sh) (comparableTable (view d)) → ownFits d op = true →
    applyOwn op d c = some d' → diskWF d' = true →
    SameTable (comparableTable (R sh d' op)) (comparableTable (view d'))

def eventNames (e : Event) (x : Path) : Bool := preSubject e == some x || postSubject e == some x

def OwnLeavesOutsideChanges (R : Recorder) : Prop :=
  ∀ (sh d0 d1 d0' d1' d3 : Table) (op : Own) (c : Nat → Nat) (x : Path),
    shadowWF sh = true → diskWF d0 = true → diskWF d1 = true → diskWF d3 = true →
    SameTable (comparableTable sh) (comparableTable (view d0)) → ownFits d0 op = true →
    ownFits d1 op = true → applyOwn op d0 c = some d0' → applyOwn op d1 c = some d1' →
    wanted x = true → contentAt d0' x ≠ contentAt d3 x →
    (normalise (R sh d1' op) ⟨d3, none, id⟩ wholeVault).events.any (fun e => eventNames e x) = true

def OwnReportsOnlyOutsideChanges (R : Recorder) : Prop :=
  ∀ (sh d0 d1 d0' d1' d3 : Table) (op : Own) (c : Nat → Nat) (e : Event),
    shadowWF sh = true → diskWF d0 = true → diskWF d1 = true → diskWF d3 = true →
    SameTable (comparableTable sh) (comparableTable (view d0)) → ownFits d0 op = true →
    ownFits d1 op = true → applyOwn op d0 c = some d0' → applyOwn op d1 c = some d1' →
    e ∈ (normalise (R sh d1' op) ⟨d3, none, id⟩ wholeVault).events →
    ∃ x, eventNames e x = true ∧ (sameAt d0' d1' x = false ∨ sameAt d1' d3 x = false)

def touchedByWrite (sh : Table) (p : Path) (m : Meta) (x : Path) : Bool :=
  x == p || inoAt sh x == some m.ino || (inoAt sh x).isSome && inoAt sh x == inoAt sh p

def touchedBy (sh : Table) : Own → Path → Bool
  | .wrote p m, x => touchedByWrite sh p m x
  | .renamed src dst, x => below src x || below dst x ||
    (inoAt sh x).any (fun i => (sh.filter (fun e => below src e.1 || below dst e.1)).any (·.2.ino == i))
  | .removed p, x => below p x || (inoAt sh x).any (fun i => (sh.filter (fun e => below p e.1)).any (·.2.ino == i))
  | .wroteAll ws, x => ws.any (fun w => touchedByWrite sh w.1 w.2 x)

def OwnLeavesOthersAlone (R : Recorder) : Prop :=
  ∀ (sh d : Table) (op : Own) (x : Path), touchedBy sh op x = false → find (R sh d op) x = find sh x

def BatchIsOneAfterAnother (R : Recorder) : Prop :=
  ∀ (sh d : Table) (ws : List (Path × Meta)), recordable d (.wroteAll ws) = true →
    SameTable (R sh d (.wroteAll ws)) (ws.foldl (fun t w => R t d (.wrote w.1 w.2)) sh)

def NeededBy (sh : Table) (ws : List (Path × Meta)) (x : Path) : Prop :=
  (∃ w ∈ ws, w.1 = x) ∨
    ∃ m, (x, m) ∈ sh ∧ ∃ w ∈ ws, m.ino = w.2.ino ∨ inoAt sh w.1 = some m.ino

def ListsEachFolderOnce (R : Recorder) (F : Table → List (Path × Meta) → List Path) : Prop :=
  ∀ (sh : Table) (ws : List (Path × Meta)),
    (F sh ws).Nodup ∧
    (∀ f ∈ F sh ws, ∃ x, NeededBy sh ws x ∧ folderOf x = f) ∧
    ∀ d d', d.filter (fun e => (F sh ws).contains (folderOf e.1)) =
        d'.filter (fun e => (F sh ws).contains (folderOf e.1)) →
      R sh d (.wroteAll ws) = R sh d' (.wroteAll ws)

def WidenIsBounded (W : WatchState → World → Batch → Batch) : Prop :=
  ∀ (w : WatchState) (d : World) (b : Batch),
    (b.touched.contains [] = false → (W w d b).rescan = b.rescan) ∧
    ∀ x ∈ (W w d b).touched, x ∈ b.touched ∨
      (∃ m, (x, m) ∈ w.table ∧ m.ino ∈ w.doubted) ∧ find w.table x ≠ find d.fs.entries x

def DoubtsOnlyMissingLinks (S : Settler) : Prop :=
  ∀ (w : WatchState) (d : World) (b : Batch) (i : Nat), i ∈ (S w d b).doubted →
    ∃ x m, (x, m) ∈ (S w d b).table ∧ m.ino = i ∧
      ((S w d b).table.filter (fun e => e.2.ino == i)).length <
        (d.fs.entries.filter (fun e => e.2.ino == i)).length + d.outside i

end AnthologyWatch
