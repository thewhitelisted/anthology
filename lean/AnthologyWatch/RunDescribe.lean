import AnthologyWatch.RunModel
import AnthologyWatch.Describe

namespace AnthologyWatch

def SameMetaComparesInodes (f : Variant → Meta → Meta → Bool) : Prop :=
  ∀ v o n, f v o n = true ↔ o.ino = n.ino ∧ (v.kindIdentity = true → o.kind = n.kind)

def BelowIsAPrefix (f : Path → Path → Bool) : Prop :=
  ∀ p x, f p x = true ↔ ∃ s, x = p ++ s

def FolderOfDropsTheName (f : Path → Path) : Prop :=
  f [] = [] ∧ ∀ p n, f (p ++ [n]) = p

def MoveUnderSwapsThePrefix (f : Path → Path → Path → Path) : Prop :=
  ∀ src dst s, f src dst (src ++ s) = dst ++ s

def StampAllStampsTheInodes (f : Table → List Nat → (Nat → Nat) → Table) : Prop :=
  ∀ t inos c, (f t inos c).map (·.1) = t.map (·.1) ∧
    ∀ x, find (f t inos c) x = (find t x).map (fun n => if n.ino ∈ inos then { n with cstamp := c n.ino } else n)

def ParentIsFolderReadsTheParent (f : Table → Path → Bool) : Prop :=
  ∀ d p, f d p = true ↔ p.length = 1 ∨ ∃ m, find d p.dropLast = some m ∧ m.kind = .dir

def EmptyFolderHasNothingBelow (f : Table → Path → Bool) : Prop :=
  ∀ d p, f d p = true ↔ (∃ m, find d p = some m ∧ m.kind = .dir) ∧ ∀ e ∈ d, ¬ StrictlyBelow p e.1

def NewInodeIsFreshOrInPlace (f : Table → Path → Meta → Bool) : Prop :=
  ∀ d p m, f d p m = true ↔ inoAt d p = some m.ino ∨ ∀ e ∈ d, e.2.ino ≠ m.ino

def WriteWorksLikeTheDisk (f : Table → Path → Meta → Bool) : Prop :=
  ∀ d p m, f d p m = true ↔ p ≠ [] ∧ parentIsFolder d p = true ∧ (∀ n, find d p = some n → n.kind ≠ .dir) ∧
    m.kind ≠ .dir ∧ newInode d p m = true

def RenameWorksLikeTheDisk (f : Table → Path → Path → Bool) : Prop :=
  ∀ d src dst, f d src dst = true ↔ ¬ StrictlyBelow src dst ∧ ∃ m, find d src = some m ∧
    (find d dst = none → dst ≠ [] ∧ parentIsFolder d dst = true) ∧
    ∀ n, find d dst = some n → m.ino = n.ino ∨
      ((m.kind = .dir → n.kind = .dir ∧ emptyFolder d dst = true) ∧ (m.kind ≠ .dir → n.kind ≠ .dir))

def WriteOnWritesEveryLink (f : Table → Path → Meta → (Nat → Nat) → Table) : Prop :=
  ∀ t p m c, find (f t p m c) p = some { m with cstamp := c m.ino } ∧
    ∀ x, x ≠ p → find (f t p m c) x = (find t x).map (fun n =>
      if n.ino = m.ino then { m with cstamp := c m.ino }
      else if inoAt t p = some n.ino then { n with cstamp := c n.ino } else n)

def RenameOnMovesTheTree (f : Table → Path → Path → Meta → (Nat → Nat) → Table) : Prop :=
  ∀ t src dst m c,
    ((find t src).isSome = true → find (f t src dst m c) dst = some { m with cstamp := c m.ino }) ∧
    (∀ s, s ≠ [] → find (f t src dst m c) (dst ++ s) = find t (src ++ s)) ∧
    (∀ x, below src x = true → below dst x = false → find (f t src dst m c) x = none) ∧
    ∀ x, below src x = false → below dst x = false → find (f t src dst m c) x = (find t x).map (fun n =>
      if n.ino = m.ino ∨ t.any (fun e => below dst e.1 && !below src e.1 && e.2.ino == n.ino) then
        { n with cstamp := c n.ino } else n)

def RemoveOnRemovesTheTree (f : Table → Path → (Nat → Nat) → Table) : Prop :=
  ∀ t p c x, (below p x = true → find (f t p c) x = none) ∧
    (below p x = false → find (f t p c) x = (find t x).map (fun n =>
      if t.any (fun e => below p e.1 && e.2.ino == n.ino) then { n with cstamp := c n.ino } else n))

def ApplyWriteWritesWhenItWorks (f : (Nat → Nat) → Table → Path × Meta → Option Table) : Prop :=
  ∀ c d w, f c d w = if writeWorks d w.1 w.2 then some (writeOn d w.1 w.2 c) else none

def HoldersAreThePathsOfAnInode (f : Table → Nat → List Path) : Prop :=
  ∀ t i, (f t i).length = (t.filter (fun e => e.2.ino == i)).length ∧
    ∀ p, p ∈ f t i ↔ ∃ m, (p, m) ∈ t ∧ m.ino = i

def WidenAddsStaleDoubtedLinks (W : WatchState → World → Batch → Batch) : Prop :=
  ∀ (w : WatchState) (d : World) (b : Batch),
    (W w d b).rescan = b.rescan ++ (if b.touched.contains [] then [[]] else []) ∧
    ∀ x, x ∈ (W w d b).touched ↔ x ∈ b.touched ∨
      (∃ m, (x, m) ∈ w.table ∧ m.ino ∈ w.doubted) ∧ find w.table x ≠ find d.fs.entries x

def NlinkCountsEveryLink (f : World → Nat → Nat) : Prop :=
  ∀ w i, f w i = (w.fs.entries.filter (fun e => e.2.ino == i)).length + w.outside i

def ComparableForgetsFolderStamps (f : Meta → Meta) : Prop :=
  ∀ m, (f m).ino = m.ino ∧ (f m).kind = m.kind ∧ (m.kind ≠ .dir → f m = m) ∧
    (m.kind = .dir → (f m).stamp = 0 ∧ (f m).cstamp = 0)

def ComparableTableComparesEveryEntry (f : Table → Table) : Prop :=
  ∀ t p, find (f t) p = (find t p).map comparable

def RecordableIsWhatTheDiskShows (f : Table → Own → Bool) : Prop :=
  (∀ d p m, f d (.wrote p m) = true ↔ ∃ n, find d p = some n) ∧
  (∀ d src dst, f d (.renamed src dst) = true ↔ (∃ n, find d dst = some n) ∧ find d src = none) ∧
  (∀ d p, f d (.removed p) = true) ∧
  (∀ d ws, f d (.wroteAll ws) = true ↔ ∀ w ∈ ws, ∃ n, find d w.1 = some n)

def ApplyOwnFollowsTheDisk (f : Own → Table → (Nat → Nat) → Option Table) : Prop :=
  (∀ d p m c, f (.wrote p m) d c = applyWrite c d (p, m)) ∧
  (∀ d src dst c, f (.renamed src dst) d c =
    if renameWorks d src dst then
      (find d src).map (fun m => if inoAt d dst = some m.ino then d else renameOn d src dst m c)
    else none) ∧
  (∀ d p c, f (.removed p) d c = if (find d p).isSome then some (removeOn d p c) else none) ∧
  (∀ d ws c, f (.wroteAll ws) d c = ws.foldlM (applyWrite c) d)

def OwnInosAreTheTouchedInodes (f : Table → Own → List Nat) : Prop :=
  ∀ sh i,
    (∀ p m, i ∈ f sh (.wrote p m) ↔ i = m.ino ∨ inoAt sh p = some i) ∧
    (∀ src dst, i ∈ f sh (.renamed src dst) ↔ ∃ e ∈ sh, e.2.ino = i ∧ (below src e.1 = true ∨ below dst e.1 = true)) ∧
    (∀ p, i ∈ f sh (.removed p) ↔ ∃ e ∈ sh, e.2.ino = i ∧ below p e.1 = true) ∧
    (∀ ws, i ∈ f sh (.wroteAll ws) ↔ ∃ w ∈ ws, i = w.2.ino ∨ inoAt sh w.1 = some i)

def InosOfListsEveryInode (f : Table → List Nat) : Prop :=
  ∀ t, f t = t.map (·.2.ino)

def FreeAtIsAnEmptySpot (f : Table → Path → Bool) : Prop :=
  ∀ d p, f d p = true ↔ p ≠ [] ∧ find d p = none ∧ parentIsFolder d p = true

def MetaOfReadsALink (f : Table → Nat → Meta → Meta) : Prop :=
  ∀ d i m, (∃ e ∈ d, e.2.ino = i ∧ f d i m = e.2) ∨ ((∀ e ∈ d, e.2.ino ≠ i) ∧ f d i m = m)

def CountInCountsTheFileLinks (f : Table → Nat → Nat) : Prop :=
  ∀ t i, f t i = t.countP (fun e => e.2.kind != .dir && e.2.ino == i)

def OnDiskReplacesTheEntries (f : World → Table → (Nat → Nat) → World) : Prop :=
  ∀ w t o, (f w t o).fs.entries = t ∧ (f w t o).fs.locate = w.fs.locate ∧ (f w t o).fs.fold = w.fs.fold ∧
    (f w t o).outside = o

def ApplyOpChangesTheDisk (f : DiskOp → World → Option World) : Prop :=
  ∀ w : World,
    (∀ p m, f (.create p m) w =
      if freeAt w.fs.entries p = true ∧ m.ino ∉ inosOf w.fs.entries ∧ w.outside m.ino = 0 then
        some (onDisk w (w.fs.entries ++ [(p, m)]) w.outside) else none) ∧
    (∀ i content k, f (.write i content k) w =
      if ∃ e ∈ w.fs.entries, e.2.ino = i ∧ e.2.kind = .dir then none
      else some (onDisk w (w.fs.entries.map (fun e => if e.2.ino = i then
        (e.1, { e.2 with stamp := if content then k else e.2.stamp, cstamp := k }) else e)) w.outside)) ∧
    (∀ p k, f (.chmod p k) w =
      (find w.fs.entries p).map (fun m => onDisk w (stampAll w.fs.entries [m.ino] (fun _ => k)) w.outside)) ∧
    (∀ p k, f (.remove p k) w = (find w.fs.entries p).bind (fun m =>
      if m.kind = .dir ∧ ∃ e ∈ w.fs.entries, strictUnder p e.1 = true then none
      else some (onDisk w (stampAll (w.fs.entries.filter (fun e => e.1 != p)) [m.ino] (fun _ => k)) w.outside))) ∧
    (∀ src dst k, f (.link src dst k) w = (find w.fs.entries src).bind (fun m =>
      if m.kind = .dir ∨ freeAt w.fs.entries dst = false then none
      else some (onDisk w (stampAll w.fs.entries [m.ino] (fun _ => k) ++ [(dst, { m with cstamp := k })])
        w.outside))) ∧
    (∀ src k, f (.linkOut src k) w = (find w.fs.entries src).bind (fun m =>
      if m.kind = .dir then none
      else some (onDisk w (stampAll w.fs.entries [m.ino] (fun _ => k))
        (fun j => if j = m.ino then w.outside j + 1 else w.outside j)))) ∧
    (∀ dst m k, f (.linkIn dst m k) w =
      if (metaOf w.fs.entries m.ino m).kind = .dir ∨ freeAt w.fs.entries dst = false ∨ w.outside m.ino = 0 then none
      else some (onDisk w (stampAll w.fs.entries [m.ino] (fun _ => k) ++
        [(dst, { metaOf w.fs.entries m.ino m with cstamp := k })]) w.outside)) ∧
    (∀ src dst k, f (.move src dst k) w =
      (applyOwn (.renamed src dst) w.fs.entries (fun _ => k)).map (fun t => onDisk w t w.outside)) ∧
    (∀ p k, f (.moveOut p k) w = (find w.fs.entries p).map (fun m =>
      onDisk w (stampAll (w.fs.entries.filter (fun e => !below p e.1)) [m.ino] (fun _ => k))
        (fun j => w.outside j + countIn (w.fs.entries.filter (fun e => below p e.1)) j))) ∧
    (∀ dst t k, f (.moveIn dst t k) w = (find t []).bind (fun m =>
      if freeAt w.fs.entries dst = false ∨ ∃ e ∈ t, w.outside e.2.ino < countIn t e.2.ino then none
      else some (onDisk w (stampAll w.fs.entries [m.ino] (fun _ => k) ++ t.map (fun e =>
          (dst ++ e.1, if e.1 = [] then { metaOf w.fs.entries e.2.ino e.2 with cstamp := k }
            else metaOf w.fs.entries e.2.ino e.2)))
        (fun j => w.outside j - countIn t j)))) ∧
    f .touchRoot w = some w ∧
    (∀ i n k, f (.unseen i n k) w =
      if w.outside i = 0 then none
      else some (onDisk w (stampAll w.fs.entries [i] (fun _ => k)) (fun j => if j = i then n else w.outside j)))

def MomentWorldIsTheDiskAfter (f : World → Moment → World) : Prop :=
  (∀ d op look r w, applyOp op d = some w →
    f d (.change op look r) = { w with fs := { w.fs with locate := look } }) ∧
  (∀ d op look r, applyOp op d = none → f d (.change op look r) = d) ∧
  (∀ d b, f d (.handle b) = d) ∧
  (∀ d op c look r t, applyOwn op d.fs.entries c = some t →
    f d (.own op c look r) = { d with fs := { d.fs with entries := t, locate := look } }) ∧
  (∀ d op c look r, applyOwn op d.fs.entries c = none → f d (.own op c look r) = d)

def StepWithFollowsTheMoment
    (f : Settler → Recorder → WatchState × World → Moment → WatchState × World) : Prop :=
  ∀ S R s,
    (∀ b, f S R s (.handle b) = (S s.1 s.2 b, s.2)) ∧
    (∀ op look r, f S R s (.change op look r) = (s.1, Moment.world s.2 (.change op look r))) ∧
    (∀ op c look r t, applyOwn op s.2.fs.entries c = some t →
      f S R s (.own op c look r) =
        (⟨R s.1.table t op, s.1.doubted ++ ownInos s.1.table op⟩, Moment.world s.2 (.own op c look r))) ∧
    (∀ op c look r, applyOwn op s.2.fs.entries c = none → f S R s (.own op c look r) = s)

def WorldsListEveryDisk (f : World → List Moment → List World) : Prop :=
  ∀ d, f d [] = [d] ∧ ∀ m ms, f d (m :: ms) = d :: f (m.world d) ms

def RunWithTakesTheMomentsInOrder
    (f : Settler → Recorder → WatchState × World → List Moment → WatchState × World) : Prop :=
  ∀ S R s, f S R s [] = s ∧ ∀ m ms, f S R s (m :: ms) = f S R (stepWith S R s m) ms

end AnthologyWatch
