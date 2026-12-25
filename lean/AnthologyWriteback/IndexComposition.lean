import AnthologyIndex.Spec
import AnthologyWriteback.Spec

namespace AnthologyWriteback

open Anthology AnthologyAgenda

def wroteOf (encode : Bytes → AnthologyIndex.Content) (id : Nat) (r : Result) :
    AnthologyIndex.Wrote :=
  match r.verdict with
  | .written w => .edited id (encode r.base) (encode r.file) w.edit
  | _ => .stopped id (encode r.base)

abbrev ReportFn := (Bytes → AnthologyIndex.Content) → Nat → Result → AnthologyIndex.Wrote

def ComposesWithIndexPending (w : RunFn) (report : ReportFn) : Prop :=
  ∀ (parse : Parser) (env : AnthologyIndex.Env) (encode : Bytes → AnthologyIndex.Content)
    (steps : List AnthologyIndex.Step) (rs : List AnthologyIndex.Report) (view : AnthologyIndex.Disk)
    (now since id : Nat) (p : AnthologyWatch.Path) (held file : Bytes) (q : Request)
    (st : State),
    AnthologyIndex.Laws env →
    let path := env.pathId p
    let i := AnthologyIndex.run AnthologyIndex.correct env steps
    let r := w parse path file q
    let s : AnthologyIndex.Step := ⟨.own rs (some ⟨p, report encode id r, since⟩), view, now⟩
    let out := AnthologyIndex.stepWith AnthologyIndex.correct env i s
    let j := out.index
    let after := (out.agenda.map (AnthologyIndex.Change.op env)).foldl specStep st
    let here := AnthologyIndex.pendingAt env st.pending p
    i.contentAt p = some (encode held) →
    j.contentAt p = some (encode r.file) →
    (encode file = encode held ↔ file = held) →
    (env.parse (encode held)).tasks = tasksOf parse path held →
    (env.parse (encode file)).tasks = tasksOf parse path file →
    (env.parse (encode r.file)).tasks = tasksOf parse path r.file →
    st.disk.filter (fun t => t.loc.path == path) = tasksOf parse path held →
    AnthologyIndex.ticketFits st env s.msg = true →
    after.disk.filter (fun t => t.loc.path == path) = tasksOf parse path r.file ∧
    (held ≠ file →
      AnthologyIndex.pendingAt env after.pending p = [] ∧
      after.display.filter (fun t => t.loc.path == path) = tasksOf parse path r.file ∧
      ∀ (stored : Stored) (today : Date) (a : Action) (x : Written),
        q = .act stored today a → r.verdict = .written x →
        ∃ e ∈ entriesOf parse path (bodyOf file),
          IsStoredTask file (entriesOf parse path (bodyOf file)) stored e ∧
          ∃ new ∈ outcomes e today a,
            ∃ t ∈ after.display.filter (fun t => t.loc.path == path),
              t = reflag new ∧ t.loc.offset = e.offset) ∧
    (held = file →
      AnthologyIndex.pendingAt env after.pending p = match r.verdict with
        | .written x =>
          (here.filter (fun o => o.id != id)).filterMap
            (remapPending path x.edit (tasksOf parse path r.file))
        | _ => dropFrom here id)

end AnthologyWriteback
