import AnthologyWatch.Spec

namespace AnthologyWatch

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, a => a
  | n + 1, a => iter f n (f a)

def StrictlyBelow (a p : Path) : Prop := ∃ s, s ≠ [] ∧ p = a ++ s

def BelowAs (v : Variant) (fs : Fs) (r p : Path) : Prop :=
  ∃ q s, p = q ++ s ∧ if v.foldWalks then q.map fs.fold = r.map fs.fold else q = r

def Outermost (b : Batch) (t : Path) : Prop :=
  ¬ ∃ a ∈ b.touched, wanted a = true ∧ StrictlyBelow a t

def ProperAncestorsAreTheFoldersAbove (f : Path → List Path) : Prop :=
  ∀ p, (f p).Nodup ∧ ∀ x, x ∈ f p ↔ x ≠ [] ∧ StrictlyBelow x p

def SeedsAreTheSeeded (f : Variant → Table → Fs → Batch → List Path) : Prop :=
  ∀ v sh fs b, (f v sh fs b).Nodup ∧ ∀ x, x ∈ f v sh fs b ↔ seeded v sh fs b x = true

def FixpointStopsWhenNothingGrows (fp : (List Path → List Path) → Nat → List Path → List Path) : Prop :=
  ∀ f n s, ∃ k, k ≤ n ∧ fp f n s = iter f k s ∧
    (∀ j, j < k → (f (iter f j s)).length ≠ (iter f j s).length) ∧
    (k < n → (f (iter f k s)).length = (iter f k s).length)

def ScopeConditions (sh : Table) (fs : Fs) : Prop :=
  LocateSound fs ∧
    ((treeClosed sh = true ∧ treeClosed fs.entries = true) ∨ ∀ x y, fs.fold x = fs.fold y → x = y)

def FuelSuffices (fu : Table → Fs → List Path → Nat) : Prop :=
  ∀ v sh fs b, ScopeConditions sh fs →
    ∀ x, x ∈ grow v sh fs (fixpoint (grow v sh fs) (fu sh fs (seeds v sh fs b)) (seeds v sh fs b)) ↔
      x ∈ fixpoint (grow v sh fs) (fu sh fs (seeds v sh fs b)) (seeds v sh fs b)

def IsKindReadsTheKind (f : Kind → Option Meta → Bool) : Prop :=
  ∀ k m, f k m = true ↔ ∃ x, m = some x ∧ x.kind = k

def StrictUnderIsStrictlyBelow (f : Path → Path → Bool) : Prop :=
  ∀ a p, f a p = true ↔ StrictlyBelow a p

def FoldedUnderInAnySpelling (f : Fs → Path → Path → Bool) : Prop :=
  ∀ fs r p, f fs r p = true ↔ ∃ q s, p = q ++ s ∧ q.map fs.fold = r.map fs.fold

def WalkUnderFollowsTheSetting (f : Variant → Fs → Path → Path → Bool) : Prop :=
  ∀ v fs r p, f v fs r p = true ↔ BelowAs v fs r p

def MaximalTouchedIsOutermost (f : Batch → List Path) : Prop :=
  ∀ b x, x ∈ f b ↔ x ∈ b.touched ∧ wanted x = true ∧ Outermost b x

def WalkRootsFollowTheSetting (f : Variant → Batch → List Path) : Prop :=
  ∀ v b x, x ∈ f v b ↔ x ∈ b.touched ∧ wanted x = true ∧ (v.walkEvery = false → Outermost b x)

def SeededIsWhatTheBatchNames (f : Variant → Table → Fs → Batch → Path → Bool) : Prop :=
  ∀ v sh fs b x, f v sh fs b x = true ↔ wanted x = true ∧
    (x ∈ b.touched ∨ x ∈ b.rescan ∨
      ((x ∈ keys fs.entries ∨ x ∈ keys sh) ∧
        ((v.rescanSeeds = true ∧ ∃ r ∈ b.rescan, BelowAs v fs r x) ∨
         (v.walkTouched = true ∧ ∃ t ∈ b.touched, wanted t = true ∧
            (v.walkEvery = true ∨ Outermost b t) ∧ BelowAs v fs t x))))

def SameObjectComparesInodes (f : Variant → Option Meta → Option Meta → Bool) : Prop :=
  ∀ v a b, f v a b = true ↔
    ∃ x y, a = some x ∧ b = some y ∧ x.ino = y.ino ∧ (v.kindIdentity = true → x.kind = y.kind)

def Grows (v : Variant) (sh : Table) (fs : Fs) (s : List Path) (x : Path) : Prop :=
  (v.ancestors = true ∧ ∃ p ∈ s, x ≠ [] ∧ StrictlyBelow x p) ∨
  (v.dirRule = true ∧ ∃ p ∈ s,
    ¬ (∃ o n, find sh p = some o ∧ find fs.entries p = some n ∧ o.ino = n.ino ∧
        (v.kindIdentity = true → o.kind = n.kind)) ∧
    StrictlyBelow p x ∧
    ((∃ n, find fs.entries p = some n ∧ n.kind = .dir) ∧ x ∈ keys fs.entries ∨
     (∃ o, find sh p = some o ∧ o.kind = .dir) ∧ x ∈ keys sh)) ∨
  (v.useLocate = true ∧ ∃ f, fs.locate = some f ∧ ∃ p ∈ s, ∃ m, find sh p = some m ∧
    (¬ ∃ q ∈ s, inoAt fs.entries q = some m.ino) ∧ f m.ino = some x) ∨
  (v.siblings = true ∧ ∃ p ∈ s, ∃ m, (find sh p = some m ∨ find fs.entries p = some m) ∧
    (v.fileSiblingsOnly = false ∨ m.kind = .file) ∧ ∃ e ∈ sh, e.1 = x ∧ e.2.ino = m.ino) ∨
  (v.spellings = true ∧ ∃ p ∈ s, x ≠ p ∧ x.map fs.fold = p.map fs.fold ∧
    (x ∈ keys fs.entries ∨ (v.shadowSpellings = true ∧ x ∈ keys sh)))

def GrowAddsWhatTheRulesName (f : Variant → Table → Fs → List Path → List Path) : Prop :=
  ∀ v sh fs s, (f v sh fs s).Nodup ∧ ∀ x, x ∈ f v sh fs s ↔ wanted x = true ∧ (x ∈ s ∨ Grows v sh fs s x)

def ScopeIsTheGrownSeeds (sc : Variant → Table → Fs → Batch → List Path) : Prop :=
  ∀ v sh fs b, ScopeConditions sh fs → ∃ k, sc v sh fs b = iter (grow v sh fs) k (seeds v sh fs b) ∧
    ∀ x, x ∈ grow v sh fs (sc v sh fs b) ↔ x ∈ sc v sh fs b

def CorrectIsTheWatcher (v : Variant) : Prop :=
  v.dirRule = true ∧ v.siblings = true ∧ v.ancestors = true ∧ v.rescanSeeds = true ∧
  v.useLocate = true ∧ v.detectRenames = true ∧ v.goneNeedsVacate = true ∧
  v.acceptance = .fixpoint ∧ v.foldReplace = true ∧ v.ctimeCounts = true ∧
  v.keepUnchangedQuiet = true ∧ v.dropVanished = true ∧ v.kindIdentity = true ∧
  v.walkTouched = true ∧ v.walkEvery = false ∧ v.spellings = true ∧ v.fileSiblingsOnly = false ∧
  v.shadowSpellings = true ∧ v.foldWalks = true

end AnthologyWatch
