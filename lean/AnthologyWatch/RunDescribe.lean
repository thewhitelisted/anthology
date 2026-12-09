import AnthologyWatch.RunModel

namespace AnthologyWatch

def BelowIsAPrefix (f : Path → Path → Bool) : Prop :=
  ∀ p x, f p x = true ↔ ∃ s, x = p ++ s

def FolderOfDropsTheName (f : Path → Path) : Prop :=
  f [] = [] ∧ ∀ p n, f (p ++ [n]) = p

def MoveUnderSwapsThePrefix (f : Path → Path → Path → Path) : Prop :=
  ∀ src dst s, f src dst (src ++ s) = dst ++ s

def HoldersAreThePathsOfAnInode (f : Table → Nat → List Path) : Prop :=
  ∀ t i, (f t i).length = (t.filter (fun e => e.2.ino == i)).length ∧
    ∀ p, p ∈ f t i ↔ ∃ m, (p, m) ∈ t ∧ m.ino = i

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
  (∀ d p m c, (f (.wrote p m) d c).isSome = writeWorks d p m) ∧
  (∀ d p m c t, f (.wrote p m) d c = some t →
    find t p = some { m with cstamp := c m.ino } ∧ ∀ x, x ≠ p → inoAt t x = inoAt d x) ∧
  (∀ d src dst c, (f (.renamed src dst) d c).isSome = renameWorks d src dst) ∧
  (∀ d src dst c t m, f (.renamed src dst) d c = some t → find d src = some m → inoAt d dst ≠ some m.ino →
    find t dst = some { m with cstamp := c m.ino } ∧ find t src = none ∧
    (∀ s, s ≠ [] → find t (dst ++ s) = find d (src ++ s)) ∧
    ∀ x, below src x = false → below dst x = false → inoAt t x = inoAt d x) ∧
  (∀ d src dst c m, find d src = some m → inoAt d dst = some m.ino → renameWorks d src dst = true →
    f (.renamed src dst) d c = some d) ∧
  (∀ d p c, (f (.removed p) d c).isSome = (find d p).isSome) ∧
  (∀ d p c t, f (.removed p) d c = some t →
    ∀ x, (below p x = true → find t x = none) ∧ (below p x = false → inoAt t x = inoAt d x)) ∧
  (∀ d ws c, f (.wroteAll ws) d c = ws.foldlM (fun t w => f (.wrote w.1 w.2) t c) d)

def MomentWorldIsTheDiskAfter (f : World → Moment → World) : Prop :=
  (∀ d after r, f d (.change after r) = after) ∧
  (∀ d b, f d (.handle b) = d) ∧
  (∀ d op c r t, applyOwn op d.fs.entries c = some t → f d (.own op c r) = { d with fs := { d.fs with entries := t } }) ∧
  (∀ d op c r, applyOwn op d.fs.entries c = none → f d (.own op c r) = d)

def WorldsListEveryDisk (f : World → List Moment → List World) : Prop :=
  ∀ d, f d [] = [d] ∧ ∀ m ms, f d (m :: ms) = d :: f (m.world d) ms

def RunWithTakesTheMomentsInOrder
    (f : Settler → Recorder → WatchState × World → List Moment → WatchState × World) : Prop :=
  ∀ S R s, f S R s [] = s ∧ ∀ m ms, f S R s (m :: ms) = f S R (stepWith S R s m) ms

end AnthologyWatch
