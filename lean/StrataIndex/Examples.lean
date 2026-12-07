import StrataIndex.Spec

namespace StrataIndex.Examples

open StrataWatch (Name Path Meta Table Event)

def upName : Nat := 1
def a : Name := 10
def b : Name := 11
def c : Name := 12
def s : Name := 13
def ss : Name := 14
def sharp : Name := 24
def A : Name := 20
def x : Name := 35
def d : Name := 40
def D : Name := 50
def h : Name := 60
def gi : Name := 61

def toyFold (n : Name) : Name :=
  if n = A then a else if n = D then d else if n = sharp then ss else n

def toyIgnored (rs : Rules) (p : Path) : Bool :=
  rs.any (fun r => StrataWatch.strictUnder r.1 p && (p.drop r.1.length).contains r.2)

def taskAt (offset text : Nat) : Task :=
  ⟨⟨0, offset⟩, .open_, .none_, none, none, none, 0, false, text⟩

def plain : Content := 100
def oneTask : Content := 101
def twoTasks : Content := 102
def toA : Content := 103
def toLowerA : Content := 104
def toB : Content := 105
def toSharp : Content := 106
def toX : Content := 107

def toyParse (n : Content) : Parsed :=
  if n = oneTask then ⟨[], [taskAt 0 1]⟩
  else if n = twoTasks then ⟨[], [taskAt 0 1, taskAt 20 2]⟩
  else if n = toA then ⟨[[A]], []⟩
  else if n = toLowerA then ⟨[[a]], []⟩
  else if n = toB then ⟨[[b], [upName, a]], [taskAt 5 3]⟩
  else if n = toSharp then ⟨[[sharp]], []⟩
  else if n = toX then ⟨[[x]], []⟩
  else ⟨[], []⟩

def toyTarget (src : Path) (l : Link) : Path :=
  l.foldl (fun acc n => if n = upName then acc.dropLast else acc ++ [n]) src.dropLast

def leastPath : List Path → Option Path
  | [] => none
  | p :: ps =>
    match leastPath ps with
    | none => some p
    | some q => if p ≤ q then some p else some q

def toyResolve (ps : List Path) (src : Path) (l : Link) : Option Path :=
  if ps.contains (toyTarget src l) then some (toyTarget src l)
  else leastPath (ps.filter (fun p => p.map toyFold == (toyTarget src l).map toyFold))

def toyPathId (p : Path) : Nat := p.foldr (fun n acc => 2 ^ n * (2 * acc + 1)) 0

def toy : Env where
  fold := toyFold
  hidden n := 60 ≤ n && n < 70
  note n := 10 ≤ n && n < 30
  ignoreName := gi
  ignored := toyIgnored
  mtime m := m.stamp
  onlineOnly m := m.cstamp % 2 == 1
  parse := toyParse
  linkKey src l := (toyTarget src l).map toyFold
  resolve := toyResolve
  pathId := toyPathId

theorem leastPath_isSome {ps : List Path} {p : Path} (hp : p ∈ ps) : ∃ m, leastPath ps = some m := by
  cases ps with
  | nil => cases hp
  | cons q qs =>
    unfold leastPath
    split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩

theorem leastPath_spec : ∀ {ps : List Path} {m : Path}, leastPath ps = some m →
    m ∈ ps ∧ ∀ p ∈ ps, m ≤ p := by
  intro ps
  induction ps with
  | nil => intro m hm; cases hm
  | cons q qs ih =>
    intro m hm
    unfold leastPath at hm
    split at hm
    · rename_i hn
      cases hm
      cases qs with
      | nil => exact ⟨List.mem_cons_self, fun p hp => by
          rcases List.mem_cons.1 hp with rfl | hp
          · exact List.le_refl _
          · cases hp⟩
      | cons r rs =>
        obtain ⟨m, h⟩ := leastPath_isSome (ps := r :: rs) List.mem_cons_self
        rw [hn] at h
        cases h
    · rename_i n hn
      obtain ⟨hmem, hle⟩ := ih hn
      split at hm
      · rename_i hqn
        cases hm
        refine ⟨List.mem_cons_self, fun p hp => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · exact List.le_refl _
        · exact List.le_trans hqn (hle p hp)
      · rename_i hqn
        cases hm
        refine ⟨List.mem_cons_of_mem _ hmem, fun p hp => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · exact (List.le_total _ _).resolve_left hqn
        · exact hle p hp

theorem leastPath_congr {ps qs : List Path} (hpq : ∀ p, p ∈ ps ↔ p ∈ qs) :
    leastPath ps = leastPath qs := by
  cases hp : leastPath ps with
  | none =>
    cases hq : leastPath qs with
    | none => rfl
    | some m =>
      obtain ⟨n, hn⟩ := leastPath_isSome ((hpq m).2 (leastPath_spec hq).1)
      rw [hp] at hn
      cases hn
  | some m =>
    obtain ⟨n, hn⟩ := leastPath_isSome ((hpq m).1 (leastPath_spec hp).1)
    rw [hn]
    obtain ⟨hm, hml⟩ := leastPath_spec hp
    obtain ⟨hnm, hnl⟩ := leastPath_spec hn
    rw [List.le_antisymm (hml n ((hpq n).2 hnm)) (hnl m ((hpq m).1 hm))]

theorem toyResolve_by_key (ps qs : List Path) (src : Path) (l : Link)
    (hk : ∀ p, toy.foldPath p = toy.linkKey src l → (p ∈ ps ↔ p ∈ qs)) :
    toyResolve ps src l = toyResolve qs src l := by
  have hc : ps.contains (toyTarget src l) = qs.contains (toyTarget src l) := by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    exact hk _ rfl
  have hl : leastPath (ps.filter (fun p => p.map toyFold == (toyTarget src l).map toyFold)) =
      leastPath (qs.filter (fun p => p.map toyFold == (toyTarget src l).map toyFold)) := by
    apply leastPath_congr
    intro p
    rw [List.mem_filter, List.mem_filter]
    constructor <;> rintro ⟨hm, hf⟩ <;> refine ⟨?_, hf⟩
    · exact (hk p (eq_of_beq hf)).1 hm
    · exact (hk p (eq_of_beq hf)).2 hm
  unfold toyResolve
  rw [hc, hl]

theorem toyResolve_has_key (ps : List Path) (src : Path) (l : Link) (p : Path)
    (hr : toyResolve ps src l = some p) : toy.foldPath p = toy.linkKey src l := by
  unfold toyResolve at hr
  split at hr
  · cases hr
    rfl
  · exact eq_of_beq (List.mem_filter.1 (leastPath_spec hr).1).2

theorem toyIgnored_by_folder (rs rs' : Rules) (p : Path)
    (hr : ∀ f n, StrataWatch.strictUnder f p = true → ((f, n) ∈ rs ↔ (f, n) ∈ rs')) :
    toyIgnored rs p = toyIgnored rs' p := by
  unfold toyIgnored
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor <;> rintro ⟨⟨f, n⟩, hm, ht⟩ <;> refine ⟨(f, n), ?_, ht⟩ <;>
    rw [Bool.and_eq_true] at ht
  · exact (hr f n ht.1).1 hm
  · exact (hr f n ht.1).2 hm

theorem toyParse_offsets (n : Content) : ((toyParse n).tasks.map (·.loc.offset)).Nodup := by
  unfold toyParse
  repeat' split
  all_goals simp [taskAt]

theorem pow_odd_inj : ∀ (m n i j : Nat), 2 ^ m * (2 * i + 1) = 2 ^ n * (2 * j + 1) → m = n ∧ i = j
  | 0, 0, i, j, hm => by simp at hm; omega
  | 0, n + 1, i, j, hm => by
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm] at hm
    omega
  | m + 1, 0, i, j, hm => by
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm] at hm
    omega
  | m + 1, n + 1, i, j, hm => by
    have := pow_odd_inj m n i j (by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm,
        Nat.mul_left_comm (2 ^ n)] at hm
      exact Nat.eq_of_mul_eq_mul_left (by decide) hm)
    omega

theorem toyPathId_pos (n : Name) (p : Path) : 0 < toyPathId (n :: p) :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)

theorem toyPathId_injective : ∀ p q : Path, toyPathId p = toyPathId q → p = q
  | [], [], _ => rfl
  | [], n :: q, hp => absurd hp (Nat.ne_of_lt (toyPathId_pos n q))
  | n :: p, [], hp => absurd hp.symm (Nat.ne_of_lt (toyPathId_pos n p))
  | m :: p, n :: q, hp => by
    obtain ⟨hn, ht⟩ := pow_odd_inj m n (toyPathId p) (toyPathId q) hp
    rw [hn, toyPathId_injective p q ht]

theorem toyLaws : Laws toy :=
  ⟨toyResolve_by_key, toyResolve_has_key, toyIgnored_by_folder, toyParse_offsets,
    toyPathId_injective⟩

def file (ino time : Nat) (n : Content) (changed : Nat := time) : Entry :=
  ⟨⟨ino, .file, time, 2 * changed⟩, n⟩

def evicted (ino time : Nat) (n : Content) (changed : Nat := time) : Entry :=
  ⟨⟨ino, .file, time, 2 * changed + 1⟩, n⟩

def folder (ino : Nat) : Entry := ⟨⟨ino, .dir, 1, 2⟩, 0⟩

def symlink (ino : Nat) (n : Content) : Entry := ⟨⟨ino, .symlink, 1, 2⟩, n⟩

def scan (v : Disk) (now : Nat) : Step := ⟨.startup (stats v) [], v, now⟩

def late (evs : List Event) (seen view : Disk) (now : Nat) : Step :=
  ⟨.batch (evs.map (report (stats seen))) [] [], view, now⟩

def event (ev : Event) (v : Disk) (now : Nat) : Step := late [ev] v v now

def tick (v : Disk) (now : Nat) : Step := ⟨.tick, v, now⟩

def seen (v : Disk) (touched : List Path) (unreadable : List Path := []) : Emission :=
  ⟨stats v, none, ⟨touched, []⟩, unreadable⟩

def started (seenDisk view : Disk) (now : Nat) : Handled := ⟨.started (seen seenDisk []), view, now⟩

def settled (seenDisk : Disk) (touched : List Path) (view : Disk) (now : Nat) : Handled :=
  ⟨.settled (seen seenDisk touched), view, now⟩

def idle (view : Disk) (now : Nat) : Handled := ⟨.idle, view, now⟩

def vault : Disk :=
  [([a], file 1 1 oneTask), ([b], file 2 1 twoTasks), ([d], folder 3), ([d, c], file 4 1 toB),
    ([d, b], file 5 1 plain)]

def readA : Disk := [([a], file 1 1 oneTask)]
def editedA : Disk := [([a], file 1 12 twoTasks)]
def recreatedA : Disk := [([a], file 2 15 twoTasks)]
def swappedA : Disk := [([a], file 9 2 twoTasks)]
def keptMtimeA : Disk := [([a], file 1 1 twoTasks 12)]
def touchedA : Disk := [([a], file 1 1 oneTask 12)]
def evictedA : Disk := [([a], evicted 1 1 twoTasks)]
def evictedB : Disk := [([b], evicted 1 1 twoTasks 13)]
def evictedC : Disk := [([c], evicted 1 1 twoTasks 14)]
def evictedX : Disk := [([x], evicted 1 1 twoTasks 13)]
def downloadedA : Disk := [([a], file 1 1 twoTasks 15)]

def tickA : Disk := [([a], file 1 10 oneTask)]
def sameTickA : Disk := [([a], file 1 10 twoTasks)]

def gitEnv : Env := { toy with ignoreName := StrataWatch.gitName }

def visibleNote : Disk := [([a], file 1 1 oneTask), ([d], folder 3), ([d, c], file 4 1 plain)]
def ignoresC : Disk := visibleNote ++ [([gi], file 8 1 c)]
def ignoresCOnline : Disk := visibleNote ++ [([gi], evicted 8 1 c 12)]
def gitHoldsC : Disk := visibleNote ++ [([StrataWatch.gitName], file 8 1 c)]

def leftoverRow : List Handled :=
  [started readA readA 10, settled [] [[a]] recreatedA 20, settled [] [[a]] [] 30, idle [] 40]

def leftoverAtLaunch : List Handled :=
  [started [] readA 10, settled [] [[a]] [] 20, idle [] 30]

def linked1 : Disk := [([a], file 7 1 oneTask), ([b], file 7 1 oneTask)]
def linked2 : Disk := [([a], file 7 12 twoTasks), ([b], file 7 12 twoTasks)]

def wroteLinked : Happening := .wrote (stats linked2) (some ⟨[a], twoTasks, 13, none⟩)
def linkedWrite : List Handled :=
  [started linked1 linked1 10, ⟨wroteLinked, linked2, 14⟩, idle linked2 20]

def replacedA : Disk := [([a], evicted 7 12 twoTasks)]
def replacedMovedB : Disk := [([b], evicted 7 12 twoTasks 13)]

def replacedThenMoved : List Step :=
  [scan readA 10, scan replacedA 20, event (.renamed [a] [b] .file false) replacedMovedB 30]

def newB : Disk := [([a], file 1 1 oneTask), ([b], file 5 11 plain)]
def movedOverB : Disk := [([b], file 1 12 twoTasks 13)]
def movedOverBEvicted : Disk := [([b], evicted 1 12 twoTasks 14)]
def movedOverBRenamed : Disk := [([c], evicted 1 12 twoTasks 15)]

def overB (view : Disk) : List Step :=
  [scan readA 10, late [.created [b] .file] newB movedOverB 20,
    late [.removed [a] .file, .changed [b] .file] movedOverB view 30,
    event (.changed [b] .file) movedOverBEvicted 35,
    event (.renamed [b] [c] .file false) movedOverBRenamed 40]

def twoNotes : Disk := [([a], file 1 1 oneTask), ([b], file 2 1 plain)]
def twoNotesLater : Disk := [([a], file 1 1 oneTask), ([b], file 2 12 twoTasks)]
def bothReplaced : Disk := [([a], evicted 7 22 toB), ([b], evicted 7 22 toB)]

def linkedReplacement : List Step :=
  [scan twoNotes 10, event (.changed [b] .file) twoNotesLater 20, scan bothReplaced 30]

def readAB : Disk := [([a], file 1 1 oneTask), ([b], evicted 2 1 twoTasks)]
def movedOntoA : Disk := [([a], evicted 2 1 twoTasks 12), ([x], file 1 1 oneTask 12)]

def throughAttachment : List Step :=
  [event (.renamed [a] [x] .file false) evictedX 20, event (.renamed [x] [b] .file false) evictedB 30]

def missedEdit : List Step :=
  [scan readA 10, late [.changed [a] .file] editedA [] 20]

def spellingsBoth : Disk :=
  [([a], file 1 1 plain), ([A], file 2 1 plain), ([s], file 3 1 toA)]
def onlyLower : Disk := [([a], file 1 1 plain), ([s], file 3 1 toA)]
def onlyUpper : Disk := [([A], file 2 1 plain), ([s], file 3 1 toA)]

def lowerThenUpper : List Step := [scan onlyLower 10]
def upperThenLower : List Step := [scan onlyUpper 10]
def addUpper : Step := event (.created [A] .file) spellingsBoth 20
def addLower : Step := event (.created [a] .file) spellingsBoth 20

def sharpIgnored : Disk :=
  [([ss], file 1 1 plain), ([sharp], file 2 1 plain), ([s], file 3 1 toSharp), ([gi], file 8 1 sharp)]
def sharpAbsent : Disk :=
  [([ss], file 1 1 plain), ([s], file 3 1 toSharp), ([gi], file 8 1 sharp)]

def toAttachment : Disk := [([x], file 1 1 plain), ([s], file 3 1 toX)]

def linkedPair : Disk := [([a], file 1 1 plain), ([b], symlink 2 twoTasks)]
def turnedSymlink : Disk := [([a], symlink 9 plain)]
def hiddenNote : Disk := [([h], folder 6), ([h, a], file 21 1 oneTask), ([x], file 22 1 oneTask)]

def inFolder : Disk := [([d], folder 3), ([d, c], file 4 1 oneTask)]
def folderTick : Disk := [([d], folder 3), ([d, c], file 4 10 oneTask)]
def folderSameTick : Disk := [([d], folder 3), ([d, c], file 4 10 twoTasks)]
def emptyFolder : Disk := [([d], folder 3)]

def lockedAtLaunch : List Handled :=
  [⟨.started (seen inFolder [] [[d]]), [], 20⟩, settled emptyFolder [[d]] emptyFolder 30]

def lockedWhileRunning : List Handled :=
  [started inFolder inFolder 10, ⟨.settled (seen inFolder [[d]] [[d]]), [], 20⟩,
    settled inFolder [[d]] inFolder 30]

def savedB : Disk := vault.map (fun y => if y.1 = [b] then ([b], file 2 12 oneTask) else y)

def oneByte : StrataAgenda.Edit := ⟨3, 1, 1⟩

end StrataIndex.Examples
