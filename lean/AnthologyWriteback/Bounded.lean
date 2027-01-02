import AnthologyWriteback.IndexCompositionChecks
import AnthologyWriteback.SetWitnesses

namespace AnthologyWriteback.Bounded

open Anthology AnthologyAgenda AnthologyWriteback AnthologyWriteback.Examples

def boundedDocs : List Bytes :=
  [three, threeMoved, oneGymLeft, threeGyms, planTwice, planDone, planCopied,
    taskThenFenced, b "```\n" ++ taskThenFenced, rent, twoDates, twoInvalid,
    twoRepeats, twoTasks, twoTasksNotUtf8]

def boundedActions : List Action :=
  [.done, .cancel, .deferDay, .defer (d 2026 12 20), .removeInvalid, .removeRepeat,
    .setRepeat (.after ⟨2, .day⟩) none, .setRepeat (.every ⟨1, .week⟩) (some (d 2026 12 20)),
    .setDue (d 2026 12 20)]

def setActions : List Action :=
  boundedActions.filter setsTokens ++
    [.setRepeat (.every ⟨1, .week⟩) none, .setRepeat (.after ⟨2, .day⟩) (some (d 2026 12 20))]

def setDocs : List Bytes :=
  boundedDocs ++ [hardBreak, unclosed, splitLink, boxThenRepeat, gluedTag, linkedDate]

def checkSetOne (file : Bytes) (a : Action) (e : Entry) : Bool :=
  let text := bodyOf file
  let r := run Examples.parse 1 file (.act (storedAt file e.offset) today a)
  let next := bodyOf r.file
  decide (ReadsTheEditAlone Examples.parse 1 text e today a) &&
    (!r.verdict.isWritten || (entriesOf Examples.parse 1 next).any (fun after =>
      after.offset == e.offset && (asked a).all (fun m =>
        (validTokens next after.source m).length == max 1 (validTokens text e.source m).length)))

def setAllPass : Bool :=
  setDocs.all (fun file => (entriesOf Examples.parse 1 (bodyOf file)).all (fun e =>
    setActions.all (fun a => checkSetOne file a e)))

def checkLocateOne (held file : Bytes) (offset : Nat) : Bool :=
  let s := storedAt held offset
  let es := entriesOf Examples.parse 1 (bodyOf file)
  match locate file es s with
  | .found e => decide (IsStoredTask file es s e)
  | .notFound => es.all (fun e => !decide (Candidate file s e))
  | .ambiguous =>
    es.any (fun e => decide (Candidate file s e)) &&
      es.all (fun e => !decide (IsStoredTask file es s e))

def checkRunOne (held file : Bytes) (offset : Nat) (a : Action) : Bool :=
  let s := storedAt held offset
  let q := Request.act s today a
  let r := run Examples.parse 1 file q
  let baseOk := r.base == file
  match r.verdict with
  | .written w =>
    let back := run Examples.parse 1 r.file (.undo w.receipt)
    let undoOk := back.verdict.isWritten && back.file == file
    let es := entriesOf Examples.parse 1 (bodyOf file)
    let targetOk := es.any (fun e =>
      decide (IsStoredTask file es s e) && decide (OnlyLineChanges file r.file e.offset s.line))
    let bomOk := bomOf file != [] ||
      run Examples.parse 1 (bom ++ file) (underBom q) ==
        ⟨bom ++ file, bom ++ r.file, r.verdict⟩
    baseOk && undoOk && targetOk && bomOk
  | _ => baseOk && r.file == file

def checkFeedOne (held file : Bytes) (offset : Nat) (a : Action) : Bool :=
  let s := storedAt held offset
  let q := Request.act s today a
  let r := run Examples.parse 1 file q
  let st0 := initState (AnthologyWriteback.tasksOf Examples.parse 1 held) today
  let st := specStep st0 (.act ⟨1, offset⟩ a)
  let ops := feed Examples.parse 1 held 0 r
  let st' := ops.foldl specStep st
  let diskOk := st'.disk.filter (fun t => t.loc.path == 1) ==
    AnthologyWriteback.tasksOf Examples.parse 1 r.file
  let pendingOk :=
    if held != file then st'.pending.all (fun p => p.loc.path != 1)
    else st'.pending == match r.verdict with
      | .written x =>
        (st.pending.filter (fun p => p.id != 0)).filterMap
          (remapPending 1 x.edit (x.after.map (·.task)))
      | _ => dropFrom st.pending 0
  diskOk && pendingOk && ops.filterMap reported == [(0, r.verdict.isWritten)]

def compositionPool : List Bytes :=
  [three, threeMoved, oneGymLeft, planDone, twoTasks]

def checkCompositionOne (held file : Bytes) (offset : Nat) (a : Action) : Bool :=
  let s := storedAt held offset
  let q := Request.act s today a
  let r := run Examples.parse notePathId file q
  let pool := [held, file, r.file]
  let enc := fun bs => (pool.idxOf? bs).getD 99
  let env : AnthologyIndex.Env := { compositionEnv with
    parse := fun c => ⟨[], AnthologyWriteback.tasksOf Examples.parse notePathId (pool.getD c [])⟩ }
  let i := AnthologyIndex.run AnthologyIndex.correct env
    [⟨.startup [(notePath, noteStat 1)] [], [(notePath, ⟨noteStat 1, enc held⟩)], 2⟩]
  let st := (entriesOf Examples.parse notePathId (bodyOf held)).foldl
    (fun acc e => specStep acc (.act e.task.loc a))
    (initState (AnthologyWriteback.tasksOf Examples.parse notePathId held) today)
  let id := (st.pending.find? (fun p => p.loc.offset == offset)).map (·.id) |>.getD st.nextId
  let step : AnthologyIndex.Step :=
    ⟨.own [⟨.changed notePath .file, some (noteStat 3)⟩]
      (some ⟨notePath, wroteOf enc id r, 4⟩),
      [(notePath, ⟨noteStat 3, enc r.file⟩)], 5⟩
  let out := AnthologyIndex.stepWith AnthologyIndex.correct env i step
  let after := (out.agenda.map (AnthologyIndex.Change.op env)).foldl specStep st
  let here := AnthologyIndex.pendingAt env st.pending notePath
  let diskOk := after.disk.filter (fun t => t.loc.path == notePathId) ==
    AnthologyWriteback.tasksOf Examples.parse notePathId r.file
  let pendingOk :=
    if held != file then
      AnthologyIndex.pendingAt env after.pending notePath == [] &&
      after.display.filter (fun t => t.loc.path == notePathId) ==
        AnthologyWriteback.tasksOf Examples.parse notePathId r.file
    else
      AnthologyIndex.pendingAt env after.pending notePath == match r.verdict with
        | .written x =>
          (here.filter (fun o => o.id != id)).filterMap
            (remapPending notePathId x.edit (AnthologyWriteback.tasksOf Examples.parse notePathId r.file))
        | _ => dropFrom here id
  diskOk && pendingOk

def locateAllPass : Bool :=
  boundedDocs.all (fun held =>
    let offs := (entriesOf Examples.parse 1 (bodyOf held)).map (·.offset)
    boundedDocs.all (fun file => offs.all (checkLocateOne held file)))

def runAllPass : Bool :=
  boundedDocs.all (fun held =>
    let offs := (entriesOf Examples.parse 1 (bodyOf held)).map (·.offset)
    boundedDocs.all (fun file =>
      offs.all (fun off => boundedActions.all (checkRunOne held file off))))

def feedAllPass : Bool :=
  boundedDocs.all (fun held =>
    let offs := (entriesOf Examples.parse 1 (bodyOf held)).map (·.offset)
    boundedDocs.all (fun file =>
      offs.all (fun off => boundedActions.all (checkFeedOne held file off))))

def compositionAllPass : Bool :=
  compositionPool.all (fun held =>
    let offs := (entriesOf Examples.parse notePathId (bodyOf held)).map (·.offset)
    compositionPool.all (fun file =>
      offs.all (fun off => boundedActions.all (checkCompositionOne held file off))))

#guard locateAllPass == true
#guard runAllPass == true
#guard setAllPass == true
#guard feedAllPass == true
#guard compositionAllPass == true

end AnthologyWriteback.Bounded
