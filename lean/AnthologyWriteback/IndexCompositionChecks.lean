import AnthologyIndex.Examples
import AnthologyWriteback.IndexComposition
import AnthologyWriteback.Examples

namespace AnthologyWriteback.Examples

open Anthology AnthologyAgenda AnthologyWriteback

def notePath : AnthologyWatch.Path := [1]

def notePathId : Nat := AnthologyIndex.Examples.toyPathId notePath

def noteStat (stamp : Nat) : AnthologyWatch.Meta := ⟨10, .file, stamp, stamp⟩

def compositionDocs : List Bytes :=
  [three, threeMoved, b "# Week\n- [ ] Gym\n- [ ] Gym\n- [ ] Run\n- [x] Plan\n",
    b "- [x] Plan\n- [ ] Gym\n- [ ] Gym\n", oneGymLeft,
    b "- [ ] Plan\n- [ ] Gym\n- [x] Gym\n",
    b "- [ ] Plan\n- [ ] Gym\n- [ ] Run\n",
    b "- [x] Plan\n- [ ] Gym\n- [ ] Run\n"]

def encodeDoc (bs : Bytes) : AnthologyIndex.Content :=
  (compositionDocs.idxOf? bs).getD 99

def decodeDoc (c : AnthologyIndex.Content) : Bytes := compositionDocs.getD c []

def compositionEnv : AnthologyIndex.Env where
  fold := id
  hidden := fun _ => false
  note := fun _ => true
  ignoreName := 999
  ignores := fun _ _ => false
  mtime := fun m => m.stamp
  onlineOnly := fun _ => false
  parse := fun c => ⟨[], AnthologyWriteback.tasksOf Examples.parse notePathId (decodeDoc c)⟩
  linkKey := fun _ _ => []
  resolve := fun _ _ _ => none
  pathId := AnthologyIndex.Examples.toyPathId

theorem compositionEnv_laws : AnthologyIndex.Laws compositionEnv where
  resolve_by_key := fun _ _ _ _ _ => rfl
  resolve_has_key := fun _ _ _ _ h => by simp [compositionEnv] at h
  offsets_distinct := by
    intro c
    match c with
    | 0 => decide +kernel
    | 1 => decide +kernel
    | 2 => decide +kernel
    | 3 => decide +kernel
    | 4 => decide +kernel
    | 5 => decide +kernel
    | 6 => decide +kernel
    | 7 => decide +kernel
    | n + 8 =>
      have h : decodeDoc (n + 8) = [] := by
        simp [decodeDoc, compositionDocs]
      simp [compositionEnv, h]
      decide +kernel
  pathId_injective := AnthologyIndex.Examples.toyPathId_injective

def startupStep (doc : Bytes) : AnthologyIndex.Step :=
  ⟨.startup [(notePath, noteStat 1)] [], [(notePath, ⟨noteStat 1, encodeDoc doc⟩)], 2⟩

def ownStep (w : RunFn) (report : ReportFn) (id : Nat) (file : Bytes) (q : Request) :
    AnthologyIndex.Step :=
  let r := w Examples.parse notePathId file q
  let st := noteStat 3
  ⟨.own [⟨.changed notePath .file, some st⟩] (some ⟨notePath, report encodeDoc id r, 4⟩),
    [(notePath, ⟨st, encodeDoc r.file⟩)], 5⟩

def clickState (held : Bytes) (offsets : List Nat) (a : Action) : State :=
  let start := initState (AnthologyWriteback.tasksOf Examples.parse notePathId held) today
  offsets.foldl (fun st off => specStep st (.act ⟨notePathId, off⟩ a)) start

theorem sat_composition_outside_edit_lands_unambiguous_tick :
    let held := three
    let file := threeMoved
    let q := Request.act (storedAt held 0) today .done
    let r := run Examples.parse notePathId file q
    let i := AnthologyIndex.run AnthologyIndex.correct compositionEnv [startupStep held]
    let s := ownStep run wroteOf 0 file q
    let out := AnthologyIndex.stepWith AnthologyIndex.correct compositionEnv i s
    let st := clickState held [0, 11] .done
    let after := (out.agenda.map (AnthologyIndex.Change.op compositionEnv)).foldl specStep st
    i.contentAt notePath = some (encodeDoc held) ∧
    out.index.contentAt notePath = some (encodeDoc r.file) ∧
    held ≠ file ∧ encodeDoc file ≠ encodeDoc held ∧
    AnthologyIndex.ticketFits st compositionEnv s.msg = true ∧
    (AnthologyIndex.pendingAt compositionEnv st.pending notePath).length = 2 ∧
    r.verdict.isWritten = true ∧
    r.file = b "# Week\n- [ ] Gym\n- [ ] Gym\n- [ ] Run\n- [x] Plan\n" ∧
    AnthologyIndex.pendingAt compositionEnv after.pending notePath = [] ∧
    after.disk.filter (fun t => t.loc.path == notePathId) =
      AnthologyWriteback.tasksOf Examples.parse notePathId r.file ∧
    after.display.filter (fun t => t.loc.path == notePathId) =
      AnthologyWriteback.tasksOf Examples.parse notePathId r.file := by
  decide +kernel

theorem sat_composition_outside_edit_ambiguous_aborts_and_refreshes :
    let held := three
    let file := oneGymLeft
    let q := Request.act (storedAt held 21) today .done
    let r := run Examples.parse notePathId file q
    let i := AnthologyIndex.run AnthologyIndex.correct compositionEnv [startupStep held]
    let s := ownStep run wroteOf 0 file q
    let out := AnthologyIndex.stepWith AnthologyIndex.correct compositionEnv i s
    let st := clickState held [21, 0] .done
    let after := (out.agenda.map (AnthologyIndex.Change.op compositionEnv)).foldl specStep st
    i.contentAt notePath = some (encodeDoc held) ∧
    out.index.contentAt notePath = some (encodeDoc r.file) ∧
    held ≠ file ∧
    AnthologyIndex.ticketFits st compositionEnv s.msg = true ∧
    r.verdict = .aborted .ambiguous ∧
    AnthologyIndex.pendingAt compositionEnv after.pending notePath = [] ∧
    after.disk.filter (fun t => t.loc.path == notePathId) =
      AnthologyWriteback.tasksOf Examples.parse notePathId file ∧
    after.display.filter (fun t => t.loc.path == notePathId) =
      AnthologyWriteback.tasksOf Examples.parse notePathId file := by
  decide +kernel

theorem sat_composition_unchanged_remaps_sibling_pending :
    let held := three
    let file := three
    let q := Request.act (storedAt held 0) today .done
    let r := run Examples.parse notePathId file q
    let i := AnthologyIndex.run AnthologyIndex.correct compositionEnv [startupStep held]
    let s := ownStep run wroteOf 0 file q
    let out := AnthologyIndex.stepWith AnthologyIndex.correct compositionEnv i s
    let st := clickState held [0, 11] .done
    let after := (out.agenda.map (AnthologyIndex.Change.op compositionEnv)).foldl specStep st
    i.contentAt notePath = some (encodeDoc held) ∧
    out.index.contentAt notePath = some (encodeDoc r.file) ∧
    AnthologyIndex.ticketFits st compositionEnv s.msg = true ∧
    r.verdict.isWritten = true ∧
    (AnthologyIndex.pendingAt compositionEnv after.pending notePath).map (·.id) = [1] ∧
    after.disk.filter (fun t => t.loc.path == notePathId) =
      AnthologyWriteback.tasksOf Examples.parse notePathId r.file := by
  decide +kernel

def reportAsSaved : ReportFn := fun encode _ r => .saved (encode r.file)

def reportFileAsBase : ReportFn := fun encode id r =>
  match r.verdict with
  | .written w => .edited id (encode r.file) (encode r.file) w.edit
  | _ => .stopped id (encode r.file)

def reportAlwaysStopped : ReportFn := fun encode id r => .stopped id (encode r.base)

def runStaleBase : RunFn := fun parse path file q =>
  let r := run parse path file q
  match q with
  | .act s _ _ => { r with base := s.seen.file }
  | .undo _ => r

def runDropsWrite : RunFn := fun parse path file q =>
  let r := run parse path file q
  { r with file := file }

theorem wrong_report_as_saved_fails_composition :
    ¬ ComposesWithIndexPending run reportAsSaved := by
  intro h
  have h1 := h Examples.parse compositionEnv encodeDoc [startupStep three]
    [⟨.changed notePath .file, some (noteStat 3)⟩]
    [(notePath, ⟨noteStat 3, encodeDoc (b "- [x] Plan\n- [ ] Gym\n- [ ] Gym\n")⟩)]
    5 4 0 notePath three three (.act (storedAt three 0) today .done)
    (clickState three [0, 11] .done) compositionEnv_laws
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact absurd (h1.2.2 rfl) (by decide +kernel)

theorem wrong_report_file_as_base_fails_composition :
    ¬ ComposesWithIndexPending run reportFileAsBase := by
  intro h
  have h1 := h Examples.parse compositionEnv encodeDoc [startupStep three]
    [⟨.changed notePath .file, some (noteStat 3)⟩]
    [(notePath, ⟨noteStat 3, encodeDoc (b "- [x] Plan\n- [ ] Gym\n- [ ] Gym\n")⟩)]
    5 4 0 notePath three three (.act (storedAt three 0) today .done)
    (clickState three [0, 11] .done) compositionEnv_laws
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact absurd (h1.2.2 rfl) (by decide +kernel)

theorem wrong_report_always_stopped_fails_composition :
    ¬ ComposesWithIndexPending run reportAlwaysStopped := by
  intro h
  have h1 := h Examples.parse compositionEnv encodeDoc [startupStep three]
    [⟨.changed notePath .file, some (noteStat 3)⟩]
    [(notePath, ⟨noteStat 3, encodeDoc (b "- [x] Plan\n- [ ] Gym\n- [ ] Gym\n")⟩)]
    5 2 0 notePath three three (.act (storedAt three 0) today .done)
    (clickState three [0, 11] .done) compositionEnv_laws
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact absurd (h1.2.2 rfl) (by decide +kernel)

theorem wrong_run_stale_base_fails_composition :
    ¬ ComposesWithIndexPending runStaleBase wroteOf := by
  intro h
  have h1 := h Examples.parse compositionEnv encodeDoc [startupStep three]
    [⟨.changed notePath .file, some (noteStat 3)⟩]
    [(notePath, ⟨noteStat 3, encodeDoc (b "- [x] Plan\n- [ ] Gym\n- [ ] Run\n")⟩)]
    5 4 0 notePath three (b "- [ ] Plan\n- [ ] Gym\n- [ ] Run\n")
    (.act (storedAt three 0) today .done)
    (clickState three [0, 11] .done) compositionEnv_laws
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact absurd (h1.2.1 (by decide +kernel)).1 (by decide +kernel)

theorem wrong_run_drops_write_fails_composition :
    ¬ ComposesWithIndexPending runDropsWrite wroteOf := by
  intro h
  have h1 := h Examples.parse compositionEnv encodeDoc [startupStep three]
    [⟨.changed notePath .file, some (noteStat 3)⟩]
    [(notePath, ⟨noteStat 3, encodeDoc threeMoved⟩)]
    5 4 0 notePath three threeMoved (.act (storedAt three 0) today .done)
    (clickState three [0, 11] .done) compositionEnv_laws
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have h2 := (h1.2.1 (by decide +kernel)).2.2 (storedAt three 0) today .done
    (writtenOf (run Examples.parse notePathId threeMoved (.act (storedAt three 0) today .done)).verdict)
    rfl (by decide +kernel)
  exact absurd h2 (by decide +kernel)

end AnthologyWriteback.Examples
