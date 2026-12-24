import AnthologyIndex.WrongModels
import AnthologyIndex.Theorems

namespace AnthologyIndex.Bounded

open AnthologyWatch (Path Meta Table Event find keys inoAt)
open AnthologyIndex.Examples

structure Family where
  name : String
  paths : List Path
  folders : List Path
  rescans : List Path
  cycle : List Content

def Family.next (f : Family) (n : Content) : Content :=
  match f.cycle.dropWhile (· != n) with
  | _ :: m :: _ => m
  | _ => f.cycle.headD n

structure World where
  family : Family
  disk : Disk
  seen : Table
  locked : List Path
  fresh : Nat

def place (w : World) (dk : Disk) (p : Path) (e : Option Entry) : Disk :=
  w.family.paths.filterMap (fun q => if q = p then e.map ((q, ·)) else (lookup dk q).map ((q, ·)))

def isDir (dk : Disk) (p : Path) : Bool := (lookup dk p).any (fun e => decide (e.stat.kind = .dir))

def parentOk (dk : Disk) (p : Path) : Bool := p.length ≤ 1 || isDir dk p.dropLast

def lockedIn (w : World) (dk : Disk) : List Path := w.locked.filter (isDir dk)

def inside (root p : Path) : Bool := root.isPrefixOf p && p != root

def observe (w : World) (dk : Disk) : Table :=
  w.family.paths.filterMap (fun q =>
    if (lockedIn w dk).any (inside · q) then (find w.seen q).map ((q, ·))
    else (lookup dk q).map ((q, ·.stat)))

def blind (w : World) (dk : Disk) (p : Path) : Bool :=
  (lockedIn w dk).any (fun f => under toy f p && toy.foldPath f != toy.foldPath p)

def unreadableOf (w : World) : List Path := (lockedIn w w.disk).filter (fun f => !blind w w.disk f)

def reached (w : World) (dk : Disk) (root : Path) : List Path :=
  if blind w dk root then []
  else ([] :: w.family.paths).filter (fun q =>
    under toy root q && (q == [] || isDir dk q) && !blind w dk q)

structure Pass where
  unreadable : List Path
  listed : List Path

def pass (w : World) (dk : Disk) (touched : List Path) : Pass :=
  let roots := AnthologyWatch.dedup touched
  let walked := AnthologyWatch.dedup (roots.flatMap (reached w dk))
  ⟨AnthologyWatch.dedup (roots.filter (blind w dk) ++ walked.filter (lockedIn w dk).contains),
    walked.filter (fun q => !(lockedIn w dk).contains q)⟩

def batchOf (w : World) (dk : Disk) (reports : List Report) (touched rescanned : List Path)
    (view : Disk) (now : Nat) : Step :=
  let rs := reports.filter (fun r => !(subjects [r]).any (blind w dk))
  let found := pass w dk (touched ++ subjects rs ++ rescanned)
  ⟨.batch rs rescanned found.unreadable found.listed, view, now⟩

def fileAt (dk : Disk) (p : Path) : Option Entry :=
  (lookup dk p).filter (fun e => decide (e.stat.kind = .file))

def writable (w : World) (p : Path) : Bool := !(lockedIn w w.disk).any (inside · p)

def fileStat (ino stamp : Nat) : Meta := ⟨ino, .file, stamp, 2 * stamp⟩

def between (w : World) (seen : Table) : List Report := reportsBetween w.seen seen

def changed (w : World) (dk : Disk) (now : Nat) (reported : Table → List Report) (touched : List Path)
    (edited : Option Path := none) : List (Step × World) :=
  let w' : World := { w with disk := dk, locked := lockedIn w dk }
  let seen := observe w' dk
  let reports := reported seen
  [(batchOf w' dk reports touched [] dk now, { w' with seen := seen }),
   (⟨.startup seen (unreadableOf w'), dk, now⟩, { w' with seen := seen }),
   (⟨.tick, dk, now⟩, w')] ++
  edited.toList.flatMap (fun p =>
    (batchOf w' dk reports touched [] [] now, { w' with seen := seen }) ::
      (w.family.rescans.filter (fun r => under toy r p)).map (fun r =>
        (batchOf w' dk [] [] [r] dk now, { w' with seen := seen })))

def touching (w : World) (p : Path) (seen : Table) : List Report :=
  let rs := between w seen
  if rs.any (fun r => AnthologyWatch.postSubject r.event == some p) then rs
  else rs ++ [report seen (.changed p .file)]

def files (w : World) : List (Path × Entry) :=
  w.family.paths.filterMap (fun p => (fileAt w.disk p).map ((p, ·)))

def edits (w : World) (now : Nat) : List (Step × World) :=
  (files w).flatMap (fun (p, e) =>
    let n := w.family.next e.content
    let put (m : Meta) := changed w (place w w.disk p (some ⟨m, n⟩)) now (touching w p) [p] (some p)
    put (fileStat e.stat.ino (now - 5)) ++ put (fileStat e.stat.ino now) ++ put e.stat ++
      put { e.stat with cstamp := 2 * now } ++
      changed { w with fresh := w.fresh + 1 } (place w w.disk p (some ⟨fileStat w.fresh (now - 5), n⟩)) now
        (between w) [p])

def creates (w : World) (now : Nat) : List (Step × World) :=
  w.family.paths.flatMap (fun p =>
    if (lookup w.disk p).isNone && parentOk w.disk p && p != [] then
      changed { w with fresh := w.fresh + 1 }
        (place w w.disk p (some ⟨fileStat w.fresh (now - 5), w.family.cycle.headD 0⟩)) now (between w) [p]
    else [])

def removes (w : World) (now : Nat) : List (Step × World) :=
  w.family.paths.flatMap (fun p =>
    match lookup w.disk p with
    | some _ => changed w ((place w w.disk p none).filter (fun e => !inside p e.1)) now (between w) [p]
    | none => [])

def moves (w : World) (now : Nat) : List (Step × World) :=
  (files w).flatMap (fun (p, e) => w.family.paths.flatMap (fun q =>
    if q == p || !parentOk w.disk q || isDir w.disk q || q == [] then []
    else
      changed w (place w (place w w.disk p none) q (some e)) now
          (fun seen => [report seen (.renamed p q .file false)]) [p, q] ++
        (if (lookup w.disk q).isNone then
          changed w (place w w.disk q (some e)) now (between w) [q] ++
          changed { w with fresh := w.fresh + 1 } (place w (place w w.disk q (some e)) p
            (some ⟨⟨w.fresh, .file, now - 5, 2 * (now - 5) + 1⟩, w.family.next e.content⟩)) now (between w)
            [p, q]
        else [])))

def evictions (w : World) (now : Nat) : List (Step × World) :=
  (files w).flatMap (fun (p, e) =>
    let cstamp := if e.stat.cstamp % 2 = 1 then 2 * now else 2 * now + 1
    changed w (place w w.disk p (some { e with stat := { e.stat with cstamp := cstamp } })) now (between w)
      [p])

def locks (w : World) (now : Nat) : List (Step × World) :=
  w.family.folders.flatMap (fun f =>
    if !isDir w.disk f || blind w w.disk f then []
    else if w.locked.contains f then
      let w' := { w with locked := w.locked.erase f }
      let seen := observe w' w.disk
      let rs := between w seen
      [(batchOf w' w.disk rs [f] [] w.disk now, { w' with seen := seen }),
       (batchOf w' w.disk rs [] [f] w.disk now, { w' with seen := seen }),
       (batchOf w' w.disk rs [] [[]] w.disk now, { w' with seen := seen }),
       (⟨.tick, w.disk, now⟩, w')]
    else
      let w' := { w with locked := f :: w.locked }
      [(batchOf w' w.disk [] [f] [] w.disk now, w')])

def ownWrites (w : World) (now : Nat) : List (Step × World) :=
  (files w).flatMap (fun (p, e) =>
    match find w.seen p with
    | some m =>
      if writable w p && m == e.stat then
        let next := w.family.next e.content
        let wrote (t : Nat) (what : Wrote) : Step × World :=
          let m' := fileStat e.stat.ino t
          let dk := w.disk.map (fun f => if f.2.stat.ino = e.stat.ino then (f.1, ⟨m', (Written.content ⟨p, what, now⟩)⟩) else f)
          let seen := w.seen.map (fun f => if f.2.ino = e.stat.ino then (f.1, m') else f)
          let rs := (seen.filter (fun f => f.2.ino = e.stat.ino)).map (fun f => ⟨.changed f.1 .file, some m'⟩)
          (⟨.own rs (some ⟨p, what, now⟩), dk, now⟩, { w with disk := dk, seen := seen })
        let rs := (w.seen.filter (fun f => f.2.ino = e.stat.ino)).map (fun f => ⟨.changed f.1 .file, some m⟩)
        [wrote (now - 5) (.saved next), wrote now (.saved next),
         wrote (now - 5) (.edited 0 e.content next ⟨0, 1, 1⟩),
         wrote (now - 5) (.edited 0 e.content e.content ⟨0, 1, 1⟩),
         (⟨.own rs (some ⟨p, .stopped 0 e.content, now⟩), w.disk, now⟩, w)] ++
        w.family.paths.filterMap (fun q =>
          if (lookup w.disk q).isNone && parentOk w.disk q && writable w q && q != [] then
            let dk := place w (place w w.disk p none) q (some e)
            let seen := observe w dk
            some (⟨.own [report seen (.renamed p q .file false)] none, dk, now⟩, { w with disk := dk, seen := seen })
          else none)
      else []
    | none => [])

def quiet (w : World) (now : Nat) : List (Step × World) :=
  let seen := observe w w.disk
  [(⟨.startup seen (unreadableOf w), w.disk, now⟩, { w with seen := seen }),
   (⟨.startup w.seen (unreadableOf w), w.disk, now⟩, w),
   (⟨.tick, w.disk, now⟩, w),
   (⟨.rootLost, w.disk, now⟩, w)] ++
  ([] :: w.family.rescans).map (fun r =>
    (batchOf w w.disk (between w seen) [] [r] w.disk now, { w with seen := seen }))

def moves' (w : World) (now : Nat) : List (Step × World) :=
  quiet w now ++ edits w now ++ creates w now ++ removes w now ++ moves w now ++ evictions w now ++
    locks w now ++ ownWrites w now

def core : Family := ⟨"core", [[a], [d], [d, c]], [[d]], [[D]], [oneTask, twoTasks, toB]⟩
def spellings : Family := ⟨"spellings", [[a], [A], [s]], [], [], [plain, toA, oneTask]⟩
def lookalikes : Family := ⟨"lookalikes", [[s], [ss], [sharp], [lookalike]], [], [], [plain, toSharp, toLookalike]⟩
def outside : Family := ⟨"outside", [[a], [b], [h], [h, a], [s], [x]], [[h]], [], [plain, oneTask, toHidden, toX]⟩
def temps : Family := ⟨"temps", [[a], [b], [x]], [], [], [oneTask, twoTasks, toB]⟩
def drafts : Family :=
  ⟨"drafts", [[gi], [d], [d, s], [d, ss], [d, sharp]], [[d]], [[D]], [oneTask, toSharp, plain]⟩
def nested : Family :=
  ⟨"nested", [[a], [d], [d, c], [d, e], [d, e, c]], [[d], [d, e]], [[D], [D, e]],
    [oneTask, twoTasks, toB]⟩

def start (f : Family) (dk : Disk) (seen : Table := stats dk) (locked : List Path := []) : World :=
  ⟨f, dk, seen, locked, 30⟩

def worlds : List World :=
  [start core [], start core [([a], file 1 1 oneTask)], start core [([a], file 1 10 oneTask)],
   start core [([a], file 9 2 twoTasks)] (stats readA),
   start core [([a], file 1 1 oneTask), ([d], folder 3), ([d, c], file 2 1 twoTasks)],
   start core [([a], file 1 1 oneTask), ([d], folder 3), ([d, c], file 1 1 oneTask)],
   start core [([a], evicted 1 1 twoTasks), ([d], folder 3), ([d, c], file 2 1 toB)],
   start core [([a], file 1 10 oneTask), ([d], folder 3), ([d, c], file 4 10 oneTask)],
   start core [([d], folder 3), ([d, c], file 4 10 oneTask)],
   start spellings onlyLower, start spellings onlyUpper,
   start lookalikes sharpAbsent, start lookalikes lookalikeAbsent,
   start outside toHiddenNote, start outside hiddenNote, start outside toAttachment, start outside linkedPair,
   start temps readA, start temps readAB, start temps twoNotes, start temps tempBesideA,
   start drafts draftsIgnored,
   start nested (readA ++ nestedFolders) (locked := [[d], [d, e]]),
   start nested (readA ++ nestedFolders) (locked := [[d, e]])]

def scannedFirst : List World :=
  [start core [([a], file 1 1 oneTask)], start core [([a], file 1 10 oneTask)],
   start core [([d], folder 3), ([d, c], file 4 10 oneTask)],
   start temps readA, start temps twoNotes, start temps tempBesideA,
   start nested (readA ++ nestedFolders) (locked := [[d], [d, e]])]

def launch (w : World) : Step × World :=
  let seen := observe w w.disk
  (⟨.startup seen (unreadableOf w), w.disk, 10⟩, { w with seen := seen })

def nowAt (k : Nat) : Nat := 10 * (k + 1)

structure Case where
  steps : List Step
  world : World

def stepPaths (s : Step) : List Path :=
  keys (stats s.view) ++
    match s.msg with
    | .startup t u => keys t ++ u
    | .batch rs r u l => subjects rs ++ r ++ u ++ l
    | .own rs w => subjects rs ++ (w.map (·.path)).toList
    | _ => []

def pathsIn (h : List Step) (dk : Disk := []) : List Path :=
  AnthologyWatch.dedup ([] :: keys (stats dk) ++ h.flatMap stepPaths)

def inosIn (h : List Step) : List Nat :=
  let found := AnthologyWatch.dedupNat (h.flatMap (fun s => (stats s.view).map (·.2.ino) ++
    match s.msg with
    | .startup t _ => t.map (·.2.ino)
    | .batch rs _ _ _ => rs.filterMap (·.stat.map (·.ino))
    | .own rs _ => rs.filterMap (·.stat.map (·.ino))
    | _ => []))
  found ++ [found.foldl max 0 + 1]

instance (cfg : Config) (env : Env) (steps : List Step) (s : Step) :
    Decidable (CaughtUp cfg env steps s) :=
  decidable_of_iff (s.msg ≠ .rootLost ∧ diskOK s.view = true ∧
      editsShow env (sights cfg env .empty (steps ++ [s])) ∧
      sameFiles (run cfg env (steps ++ [s])).table (stats s.view) = true ∧
      (run cfg env (steps ++ [s])).unreadable = [] ∧ noSilentEdits cfg env steps s = true)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
      fun h => ⟨h.awake, h.disk_ok, h.edits_show, h.table_current, h.all_readable, h.no_silent_edits⟩⟩

abbrev sameRowsOn (ps : List Path) (i : Index) (rows : List FileRow) : Prop := ∀ p ∈ ps, i.rowAt p = rowIn rows p

structure Check where
  hyp : Bool
  holds : Bool

def check (hyp : Prop) [Decidable hyp] (concl : Prop) [Decidable concl] : Check :=
  ⟨decide hyp, decide (hyp → concl)⟩

def tracksVault (cfg : Config) (steps : List Step) (s : Step) : List Check :=
  let paths := pathsIn (steps ++ [s])
  [check (CaughtUp cfg toy steps s)
    (sameRowsOn paths (run cfg toy (steps ++ [s])) (rebuild toy (lastKnown cfg toy (steps ++ [s])) s.view))]

def tracksDiskAlone (cfg : Config) (steps : List Step) (s : Step) : List Check :=
  let paths := pathsIn (steps ++ [s])
  [check (CaughtUp cfg toy steps s ∧ nothingOnlineOnly toy s.view = true)
    (sameRowsOn paths (run cfg toy (steps ++ [s])) (rebuild toy (fun _ => none) s.view))]

def perms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (fun ys => (List.range (ys.length + 1)).map (fun k => ys.take k ++ x :: ys.drop k))

def rotations {α : Type} (xs : List α) : List (List α) :=
  (List.range xs.length).map (fun k => xs.drop k ++ xs.take k)

def orders {α : Type} (xs : List α) : List (List α) :=
  if xs.length ≤ 4 then perms xs else rotations xs ++ rotations xs.reverse

def walkOrderFree (cfg : Config) (steps : List Step) (s : Step) : List Check :=
  let paths := pathsIn (steps ++ [s])
  let known := (inosIn (steps ++ [s])).map (fun n => (n, lastKnown cfg toy (steps ++ [s]) n))
  let recalled (n : Nat) : Option Content := (known.find? (·.1 == n)).bind (·.2)
  [recalled, fun _ => none].flatMap (fun last =>
    (orders s.view).map (fun d' =>
      check (diskOK s.view = true ∧ s.view.Perm d')
        (∀ p ∈ paths, rowIn (rebuildWith cfg toy last s.view) p = rowIn (rebuildWith cfg toy last d') p)))

def startupIsRebuild (cfg : Config) (steps : List Step) (s : Step) : List Check :=
  let paths := pathsIn (steps ++ [s])
  match s.msg with
  | .startup t [] =>
    let s' : Step := ⟨.startup t [], s.view, s.now⟩
    [check (diskOK s.view = true ∧ sameFiles t (stats s.view) = true ∧
        editsShow toy (sights cfg toy .empty (steps ++ [s'])))
      (sameRowsOn paths (run cfg toy (steps ++ [s'])) (rebuild toy (lastKnown cfg toy (steps ++ [s'])) s.view))]
  | _ => []

def readableFileIsCurrent (cfg : Config) (steps : List Step) (s : Step) : List Check :=
  let paths := pathsIn (steps ++ [s])
  let j := run cfg toy (steps ++ [s])
  paths.flatMap (fun p => (lookup s.view p).toList.map (fun e =>
    check (s.msg ≠ .rootLost ∧ editsShow toy (sights cfg toy .empty (steps ++ [s])) ∧
        noSilentEdit cfg toy steps s e = true ∧
        find j.table p = some e.stat ∧ lookup s.view p = some e ∧
        (∀ f ∈ s.view, f.2.stat = e.stat → f.2.content = e.content) ∧
        (∀ f ∈ j.table, f.2.ino = e.stat.ino → f.2 = e.stat ∨ blocked j.unreadable f.1 = true) ∧
        toy.onlineOnly e.stat = false ∧ blocked j.unreadable p = false ∧ eligible toy p = true)
      (∃ r ∈ (j.rowAt p).toList, r.content = some e.content ∧ r.stale = false)))

def settledIsCurrent (cfg : Config) (steps : List Step) (dk : Disk) (now : Nat) : List Check :=
  let paths := pathsIn steps dk
  let i := run cfg toy steps
  [check (diskOK dk = true ∧ editsShow toy (sights cfg toy .empty steps ++ sightsOf toy now dk) ∧
      sameFiles i.table (stats dk) = true ∧ i.unreadable = [] ∧
      (∀ e ∈ i.table, mustKnow toy i e = true → settledAs toy i e.2 = true))
    (sameRowsOn paths i (rebuild toy (lastKnown cfg toy steps) dk))]

def rowsAreEligibleFiles (cfg : Config) (steps : List Step) : List Check :=
  let paths := pathsIn steps
  let i := run cfg toy steps
  paths.map (fun p => check True
    ((i.rowAt p).isSome = ((find i.table p).any (fun m => decide (m.kind = .file)) && eligible toy p)))

def rowsShowLastKnown (cfg : Config) (steps : List Step) : List Check :=
  let paths := pathsIn steps
  let i := run cfg toy steps
  paths.flatMap (fun p => (i.rowAt p).toList.map (fun r => check True
    (∃ m ∈ (find i.table p).toList, r.content = contentOf i m.ino ∧
      (r.stale = false ↔ toy.onlineOnly m = false ∧ blocked i.unreadable p = false ∧
        ∃ k ∈ (knownOf i.memory m.ino).toList, k.stat = some m))))

def linksMatchVault (cfg : Config) (steps : List Step) : List Check :=
  let paths := pathsIn steps
  let i := run cfg toy steps
  paths.flatMap (fun p => (i.rowAt p).toList.map (fun r => check True
    (r.links = (parsedLinks toy r.content).map (fun l =>
      (l, (toy.resolve (visibleFiles toy i.table) p l).filter (fun q => (i.rowAt q).isSome))))))

def remembersLastRead (cfg : Config) (steps : List Step) : List Check :=
  let inos := inosIn steps
  inos.map (fun n => check True (contentOf (run cfg toy steps) n = lastKnown cfg toy steps n))

def knownContentFollowsFile (cfg : Config) (steps later : List Step) : List Check :=
  let paths := pathsIn (steps ++ later)
  let inos := inosIn (steps ++ later)
  let i := run cfg toy steps
  let j := run cfg toy (steps ++ later)
  inos.flatMap (fun n => (contentOf i n).toList.map (fun cn =>
    check (∀ m ∈ moments cfg toy i later,
        holds m.table n = true ∧ (∀ l ∈ m.learned, l.stat.ino ≠ n) ∧
          (borrowedBy i n = false ∨ onlineOnlyIn toy m.table n = false))
      (∀ p ∈ paths, ∀ r ∈ (j.rowAt p).toList, inoAt j.table p = some n → r.content = some cn)))

def replacementInherits (cfg : Config) (steps : List Step) (s : Step) : List Check :=
  let paths := pathsIn (steps ++ [s])
  let i := run cfg toy steps
  let j := run cfg toy (steps ++ [s])
  paths.flatMap (fun q => (inoAt i.table q).toList.flatMap (fun old =>
    (contentOf i old).toList.flatMap (fun cn => (inoAt j.table q).toList.map (fun n =>
      check ((∀ e ∈ j.table, e.2.ino = n → e.1 = q) ∧ mayTakeOver toy i j old n = true ∧
          bringsNothing toy i j n = true ∧ learns s (stepWith cfg toy i s) n = false)
        (contentOf j n = some cn)))))

def neverIndexedIsNameOnly (cfg : Config) (steps : List Step) (s : Step) : List Check :=
  let paths := pathsIn (steps ++ [s])
  let i := run cfg toy steps
  let j := run cfg toy (steps ++ [s])
  paths.flatMap (fun q => (inoAt j.table q).toList.flatMap (fun n => (j.rowAt q).toList.map (fun r =>
    check (bringsNothing toy i j n = true ∧ learns s (stepWith cfg toy i s) n = false ∧
        (∀ e ∈ j.table, e.2.ino = n → (inoAt i.table e.1).all (fun old =>
          !mayTakeOver toy i j old n || (contentOf i old).isNone) = true))
      (r = ⟨q, none, true, []⟩))))

def unreadableIsKept (cfg : Config) (steps : List Step) (s : Step) : List Check :=
  let paths := pathsIn (steps ++ [s])
  let i := run cfg toy steps
  let j := run cfg toy (steps ++ [s])
  paths.flatMap (fun p => (find i.table p).toList.map (fun m =>
    check (leavesAlone s.msg p m = true)
      (find j.table p = some m ∧
        (bringsNothing toy i j m.ino = false → learns s (stepWith cfg toy i s) m.ino = false →
          contentOf j m.ino = contentOf i m.ino) ∧
        (blocked j.unreadable p = true → (j.rowAt p).all (·.stale) = true))))

def ownWriteReachesLinks (cfg : Config) (steps : List Step) (s : Step) : List Check :=
  let paths := pathsIn (steps ++ [s])
  match s.msg with
  | .own rs (some w) =>
    let i := run cfg toy steps
    let j := run cfg toy (steps ++ [⟨.own rs (some w), s.view, s.now⟩])
    (rs.head?.bind (·.stat)).toList.flatMap (fun m => paths.flatMap (fun q => (j.rowAt q).toList.map (fun r =>
      check (inoAt i.table w.path = some m.ino ∧ m.kind = .file ∧
          rs.all (fun r => r.stat == some m && onlyChanged r.event) = true ∧
          (∀ e ∈ i.table, e.2.ino = m.ino → (⟨.changed e.1 .file, some m⟩ : Report) ∈ rs) ∧
          (∀ f ∈ s.view, f.2.stat = m → f.2.content = w.content) ∧ inoAt i.table q = some m.ino)
        (r.content = some w.content ∧
          (toy.onlineOnly m = false → blocked j.unreadable q = false →
            toy.mtime m < w.since ∨ readableAs s.view (q, m) = true → r.stale = false)))))
  | _ => []

def rootLostInert (cfg : Config) (steps : List Step) (s : Step) : List Check :=
  let i := run cfg toy steps
  [check True (stepWith cfg toy i ⟨.rootLost, s.view, s.now⟩ = ⟨i, [], [], []⟩)]

def readsOnlyNeeded (cfg : Config) (steps : List Step) (s : Step) : List Check :=
  let i := run cfg toy steps
  let out := stepWith cfg toy i s
  [check True (out.reads.Nodup ∧
    (linksAgree out.index.table = true → (out.reads.map (inoAt out.index.table)).Nodup) ∧
    (∀ p ∈ out.reads, ∃ m ∈ (find out.index.table p).toList,
      mustKnow toy out.index (p, m) = true ∧ readableAs s.view (p, m) = true ∧
      (linksAgree out.index.table = true → unsettled toy i out.index s.msg m = true)) ∧
    (s.msg ≠ .rootLost → ∀ e ∈ out.index.table, mustKnow toy out.index e = true →
      readableAs s.view e = true → unsettled toy i out.index s.msg e.2 = true →
      learns s out e.2.ino = true))]

def neverReadsOnlineOnly (cfg : Config) (steps : List Step) (s : Step) : List Check :=
  let out := stepWith cfg toy (run cfg toy steps) s
  [check True (∀ p ∈ out.reads, blocked out.index.unreadable p = false ∧
    ∃ e ∈ (lookup s.view p).toList, toy.onlineOnly e.stat = false)]

def writesOnlyNeeded (cfg : Config) (steps : List Step) (s : Step) : List Check :=
  let out := stepWith cfg toy (run cfg toy steps) s
  [check True ((out.writes.map Write.subject).Nodup ∧
    ∀ w ∈ out.writes, needed (run cfg toy steps) (run cfg toy (steps ++ [s])) w = true)]

def writesAreEnough (cfg : Config) (steps : List Step) (s : Step) : List Check :=
  let paths := pathsIn (steps ++ [s])
  let i := run cfg toy steps
  let out := stepWith cfg toy i s
  [check True (out.index.paths.Nodup ∧ ∀ p ∈ paths, out.writes.foldl stored i.rowAt p = out.index.rowAt p)]

def oneFileUpdate (cfg : Config) (steps : List Step) (s : Step) : List Check :=
  let paths := pathsIn (steps ++ [s])
  let i := run cfg toy steps
  let out := stepWith cfg toy i s
  paths.map (fun p =>
    check (savesOnly toy s.msg p i.unreadable = true ∧
        (i.rowAt p).isSome = true ∧ (out.index.rowAt p).isSome = true ∧
        (∀ e ∈ i.table ++ out.index.table, e.1 ≠ p → some e.2.ino ≠ inoAt i.table p ∧
          some e.2.ino ≠ inoAt out.index.table p) ∧
        (∀ e ∈ i.table, e.1 ≠ p → mustKnow toy i e = true →
          (knownOf i.memory e.2.ino).any (fun k => k.stat == some e.2) = true))
      ((out.reads = [] ∨ out.reads = [p]) ∧
        (out.writes = [] ∨ ∃ w ∈ out.writes, out.writes = [w] ∧ w.path = p) ∧
        (∀ cg ∈ out.agenda, cg.path = p) ∧
        (∀ q ∈ paths, q ≠ p → out.index.rowAt q = i.rowAt q) ∧
        (∀ e ∈ i.table, e.1 ≠ p → knownOf out.index.memory e.2.ino = knownOf i.memory e.2.ino)))

def quietStartup (cfg : Config) (steps : List Step) (dk : Disk) (now : Nat) : List Check :=
  let i := run cfg toy steps
  [i.table, i.table.reverse, stats dk].map (fun t =>
    let out := stepWith cfg toy i ⟨.startup t i.unreadable, dk, now⟩
    check (sameFiles t i.table = true ∧
        (∀ e ∈ i.table, (knownOf i.memory e.2.ino).all (fun k => !racy toy k) = true ∧
          (mustKnow toy i e = true → settledAs toy i e.2 = true)))
      (out.reads = [] ∧ out.writes = [] ∧ out.agenda = [] ∧ out.index.rows = i.rows ∧
        ∀ e ∈ i.table, knownOf out.index.memory e.2.ino = knownOf i.memory e.2.ino))

def agendaChangesExact (cfg : Config) (steps : List Step) (s : Step) : List Check :=
  let paths := pathsIn (steps ++ [s])
  let i := run cfg toy steps
  let out := stepWith cfg toy i s
  paths.map (fun p => check True (out.agenda.filter (fun cg => cg.path == p) = changesAt toy s.msg i out.index p))

def userOps (i : Index) : List AnthologyAgenda.Op :=
  (i.tasks toy).map (fun t => .act t.loc .done) ++ [.date ⟨2026, 12, 8⟩, .resolve 0 .fail]

def lives (i : Index) (later : List Step) : List (List Life) :=
  let plain := later.map Life.step
  plain :: (userOps i).map (fun op => .user op :: plain)

def agendaFollowsIndex (cfg : Config) (steps later : List Step) : List Check :=
  let paths := pathsIn (steps ++ later)
  let i := run cfg toy steps
  (lives i later).map (fun life =>
    let j := run cfg toy (steps ++ Life.steps life)
    let st := AnthologyAgenda.specRun (i.tasks toy) today (agendaOps cfg toy i life)
    check (life.all Life.fair = true ∧
        ticketsFit cfg toy i (AnthologyAgenda.initState (i.tasks toy) today) life = true)
      ((AnthologyAgenda.run {} (i.tasks toy) today (agendaOps cfg toy i life)).view =
          AnthologyAgenda.agenda ((j.tasks toy).map (fun x => AnthologyAgenda.replayAt st.pending x.loc x))
            st.today ∧
        ∀ p ∈ paths, st.disk.filter (fun x => x.loc.path == toy.pathId p) = j.tasksAt toy p))

def agendaStates (i : Index) : List AnthologyAgenda.State :=
  let s0 := AnthologyAgenda.initState (i.tasks toy) today
  let once := (userOps i).map (AnthologyAgenda.specStep s0)
  s0 :: once ++ once.flatMap (fun st => (userOps i).map (AnthologyAgenda.specStep st))

def pendingActionsExact (cfg : Config) (steps : List Step) (s : Step) : List Check :=
  let paths := pathsIn (steps ++ [s])
  let i := run cfg toy steps
  let out := stepWith cfg toy i s
  let j := out.index
  (agendaStates i).flatMap (fun st => paths.map (fun p =>
    let after := (out.agenda.map (Change.op toy)).foldl AnthologyAgenda.specStep st
    let here := pendingAt toy st.pending p
    check (ticketFits st toy s.msg = true)
      (((∀ b ∈ (writeBack s.msg).toList, b.path ≠ p) →
          pendingAt toy after.pending p = if i.contentAt p = j.contentAt p then here else []) ∧
        ∀ b ∈ (writeBack s.msg).toList, b.path = p →
          pendingAt toy after.pending p =
            if i.contentAt p = shownAs j p b.base ∧ j.contentAt p = shownAs j p b.content then
              match b.edit with
              | some e => (here.filter (fun x => x.id != b.id)).filterMap
                  (AnthologyAgenda.remapPending (toy.pathId p) e (j.tasksAt toy p))
              | none => AnthologyAgenda.dropFrom here b.id
            else [])))

def followsMessages (cfg : Config) (steps : List Step) (s : Step) : List Check :=
  let paths := pathsIn (steps ++ [s])
  let i := run cfg toy steps
  let j := run cfg toy (steps ++ [s])
  paths.map (fun p =>
    let is (kind : AnthologyWatch.Kind) (m : Meta) : Bool := AnthologyWatch.wanted p && decide (m.kind = kind)
    check True ((keys j.table).Nodup ∧ (j.folders.map (·.1)).Nodup ∧
      find j.table p = (told s.msg p).elim (find i.table p) (·.filter (is .file)) ∧
      j.folderInoAt p = (told s.msg p).elim (i.folderInoAt p) (fun m => (m.filter (is .dir)).map (·.ino)) ∧
      (j.unreadable = match s.msg with
        | .startup _ u => u
        | .batch rs rescanned u listed =>
          i.unreadable.filter (fun x => !covers toy rs rescanned u listed x) ++ u
        | _ => i.unreadable) ∧
      ∀ u ∈ j.unreadable, u <+: p → (j.rowAt p).all (·.stale) = true))

def namedNoteIsCurrent (cfg : Config) (steps : List Step) (s : Step) : List Check :=
  let paths := pathsIn (steps ++ [s])
  let j := run cfg toy (steps ++ [s])
  paths.flatMap (fun p => (lookup s.view p).toList.map (fun e =>
    check (editsShow toy (sights cfg toy .empty (steps ++ [s])) ∧
        ((told s.msg p).isSome = true ∨ (∃ f ∈ rescannedBy s.msg, toy.foldPath f <+: toy.foldPath p)) ∧
        find j.table p = some e.stat ∧ lookup s.view p = some e ∧
        (∀ f ∈ s.view, f.2.stat = e.stat → f.2.content = e.content) ∧
        (∀ f ∈ j.table, f.2.ino = e.stat.ino → f.2 = e.stat) ∧
        toy.onlineOnly e.stat = false ∧ (∀ u ∈ j.unreadable, ¬ u <+: p) ∧ eligible toy p = true)
      (∃ r ∈ (j.rowAt p).toList, r.content = some e.content ∧ r.stale = false)))

def splits (h : List Step) : List (List Step × List Step) :=
  (List.range (h.length + 1)).map (fun k => (h.take k, h.drop k))

def statements (cfg : Config) : List (String × (Case → List Check)) :=
  let last (f : List Step → Step → List Check) (x : Case) : List Check :=
    match x.steps.getLast? with
    | some s => f x.steps.dropLast s
    | none => []
  let all (f : List Step → List Step → List Check) (x : Case) : List Check :=
    (splits x.steps).flatMap (fun y => f y.1 y.2)
  [("tracks_vault", last (tracksVault cfg)),
   ("tracks_disk_alone", last (tracksDiskAlone cfg)),
   ("walk_order_free", last (walkOrderFree cfg)),
   ("startup_is_rebuild", last (startupIsRebuild cfg)),
   ("settled_is_current", fun x => settledIsCurrent cfg x.steps x.world.disk (nowAt x.steps.length)),
   ("readable_file_is_current", last (readableFileIsCurrent cfg)),
   ("rows_are_eligible_files", fun x => rowsAreEligibleFiles cfg x.steps),
   ("rows_show_last_known", fun x => rowsShowLastKnown cfg x.steps),
   ("links_match_vault", fun x => linksMatchVault cfg x.steps),
   ("remembers_last_read", fun x => remembersLastRead cfg x.steps),
   ("known_content_follows_file", all (knownContentFollowsFile cfg)),
   ("replacement_inherits", last (replacementInherits cfg)),
   ("never_indexed_is_name_only", last (neverIndexedIsNameOnly cfg)),
   ("unreadable_is_kept", last (unreadableIsKept cfg)),
   ("own_write_reaches_links", last (ownWriteReachesLinks cfg)),
   ("root_lost_inert", last (rootLostInert cfg)),
   ("reads_only_needed", last (readsOnlyNeeded cfg)),
   ("never_reads_online_only", last (neverReadsOnlineOnly cfg)),
   ("writes_only_needed", last (writesOnlyNeeded cfg)),
   ("writes_are_enough", last (writesAreEnough cfg)),
   ("one_file_update", last (oneFileUpdate cfg)),
   ("quiet_startup", fun x => quietStartup cfg x.steps x.world.disk (nowAt x.steps.length)),
   ("agenda_changes_exact", last (agendaChangesExact cfg)),
   ("agenda_follows_index", all (agendaFollowsIndex cfg)),
   ("pending_actions_exact", last (pendingActionsExact cfg)),
   ("follows_messages", last (followsMessages cfg)),
   ("named_note_is_current", last (namedNoteIsCurrent cfg))]

structure Caught where
  view : List (Path × Entry)
  rows : List FileRow
  steps : List Step

def arrivalCandidates (cfg : Config) (xs : List Case) : List Caught :=
  xs.filterMap (fun x => match x.steps.getLast? with
    | some s =>
      if decide (CaughtUp cfg toy x.steps.dropLast s) && nothingOnlineOnly toy s.view then
        some ⟨s.view, (run cfg toy x.steps).rows, x.steps⟩
      else none
    | none => none)

def rowsAgree (x y : Caught) : Bool :=
  (pathsIn (x.steps ++ y.steps)).all (fun p => rowIn x.rows p == rowIn y.rows p)

def arrivalClash (xs : List Caught) : Option (Caught × Caught) :=
  let distinct := xs.foldl (fun acc x =>
    if acc.any (fun y => y.view == x.view && y.rows == x.rows) then acc else acc ++ [x]) []
  distinct.findSome? (fun x => (distinct.find? (fun y =>
    decide (x.view.Perm y.view) && !rowsAgree x y)).map ((x, ·)))

def wrongs : List (String × Config) :=
  [("tracks_vault", sqliteToday), ("tracks_vault", { retries := false }),
   ("tracks_vault", { trustsView := true }), ("tracks_vault", { racyClean := false }),
   ("tracks_vault", { doubtSticks := false }), ("tracks_vault", { rescanFolds := false }),
   ("tracks_vault", gitignoreHonoured),
   ("tracks_disk_alone", { trustsView := true }),
   ("arrival_order_free", { linkChoice := .firstListed }),
   ("walk_order_free", { linkChoice := .firstListed }),
   ("startup_is_rebuild", { skip := .sameStamp }),
   ("settled_is_current", { trustsView := true }),
   ("readable_file_is_current", { retries := false }),
   ("rows_are_eligible_files", { indexesSymlinks := true }),
   ("rows_are_eligible_files", { skipsHidden := false }),
   ("rows_are_eligible_files", gitignoreHonoured),
   ("rows_show_last_known", { nameOnlyAsEmpty := true }),
   ("links_match_vault", { among := .indexed }), ("links_match_vault", { relink := .rowsOnly }),
   ("links_match_vault", { skipsHidden := false }),
   ("links_match_vault", { keepsUnindexedTargets := true }),
   ("links_match_vault", { relink := .unresolvedOnly }), ("links_match_vault", gitignoreHonoured),
   ("remembers_last_read", { newestWins := false }),
   ("known_content_follows_file", { carry := .whileInPlace }),
   ("known_content_follows_file", { carry := .pathOnly }),
   ("known_content_follows_file", { forgetsUnindexed := true }),
   ("replacement_inherits", { carry := .inodeOnly }),
   ("replacement_inherits", { takeOver := .alwaysCareful }),
   ("never_indexed_is_name_only", { takeOver := .evenIfOldRemains }),
   ("never_indexed_is_name_only", { takeOver := .evenIfNewWasHere }),
   ("never_indexed_is_name_only", { evictedKeepsBorrowed := true }),
   ("unreadable_is_kept", { unreadableIsGone := true }),
   ("unreadable_is_kept", { missingIsGone := true }),
   ("own_write_reaches_links", { ownLinks := false }),
   ("root_lost_inert", { rootLostClears := true }),
   ("reads_only_needed", { skip := .never }), ("reads_only_needed", { skipsHidden := false }),
   ("reads_only_needed", gitignoreHonoured),
   ("never_reads_online_only", { readsOnlineOnly := true }),
   ("writes_only_needed", { rewritesTouched := true }),
   ("writes_are_enough", { leavesOut := some .drop }), ("writes_are_enough", { leavesOut := some .newRow }),
   ("writes_are_enough", { leavesOut := some .newContent }),
   ("writes_are_enough", { leavesOut := some .markStale }),
   ("writes_are_enough", { leavesOut := some .clearStale }),
   ("writes_are_enough", { leavesOut := some .setLink }),
   ("writes_are_enough", { leavesOut := some .clearLink }),
   ("writes_are_enough", { keepsReplacedRows := true }),
   ("one_file_update", { relink := .everything }),
   ("quiet_startup", { skip := .never }),
   ("agenda_changes_exact", { feed := .touched }), ("agenda_changes_exact", { baseIsHeld := true }),
   ("agenda_changes_exact", { stoppedIsSilent := true }),
   ("agenda_follows_index", { feed := .presentOnly }),
   ("pending_actions_exact", { ownIsExternal := true }), ("pending_actions_exact", { baseIsHeld := true }),
   ("pending_actions_exact", { stoppedIsSilent := true }),
   ("follows_messages", { followsDisk := true }), ("follows_messages", { onlineOnlyIsGone := true }),
   ("follows_messages", { unreadableSticks := true }), ("follows_messages", { dropsFolders := true }),
   ("follows_messages", { ignoresCtime := true }), ("follows_messages", { unreadableIsFresh := true }),
   ("follows_messages", { unreadableListIsWhole := true }),
   ("follows_messages", { rescanForgetsUnreadable := true }),
   ("follows_messages", { removedStaysUnreadable := true }),
   ("follows_messages", { listedIgnored := true }), ("follows_messages", { listedClearsRefused := true }),
   ("follows_messages", { reportsKeepCase := true }), ("one_file_update", { unreadableListIsWhole := true }),
   ("named_note_is_current", { rescanFolds := false }), ("named_note_is_current", { racyClean := false })]

structure KnownMiss where
  name : String
  cfg : Config
  statement : Config → Prop
  refuted : ¬ statement cfg
  theorem_ : Lean.Name

def knownMisses : List KnownMiss :=
  [⟨"tracks_disk_alone", { trustsView := true }, TracksDiskAlone,
      wrong_storing_whatever_is_there_breaks_tracks_disk_alone,
      ``wrong_storing_whatever_is_there_breaks_tracks_disk_alone⟩,
   ⟨"remembers_last_read", { newestWins := false }, RemembersLastRead,
      wrong_smallest_path_wins_breaks_remembers_last_read,
      ``wrong_smallest_path_wins_breaks_remembers_last_read⟩,
   ⟨"known_content_follows_file", { forgetsUnindexed := true }, KnownContentFollowsFile,
      wrong_forgetting_unindexed_files_breaks_known_content_follows_file,
      ``wrong_forgetting_unindexed_files_breaks_known_content_follows_file⟩,
   ⟨"never_indexed_is_name_only", { evictedKeepsBorrowed := true }, NeverIndexedIsNameOnly,
      wrong_keeping_borrowed_content_after_eviction_breaks_never_indexed,
      ``wrong_keeping_borrowed_content_after_eviction_breaks_never_indexed⟩]

def knownMiss (name : String) (cfg : Config) : Option KnownMiss :=
  knownMisses.find? (fun k => k.name == name && k.cfg == cfg)

end AnthologyIndex.Bounded
