import StrataAgenda.WrongModels

namespace StrataAgenda.Examples

open Strata StrataAgenda

def indexMatchesSpec (cfg : Config) (init : List Task) (t0 : Date) (ops : List Op) : Bool :=
  (List.range (ops.length + 1)).all (fun k =>
    let s := specRun init t0 (ops.take k)
    let i := run cfg init t0 (ops.take k)
    i.view == agenda s.1 s.2 && i.store == s.1 && i.today == s.2)

def afterRevert (cfg : Config) (i : Index) (loc : Loc) (a : Action) (d : Option Date) :
    Option (List Task × Agenda) :=
  match i.optimistic cfg loc a with
  | .applied i' prior =>
    let j := match d with
      | some day => i'.setToday cfg day
      | none => i'
    some ((j.revert cfg prior).store, (j.revert cfg prior).view)
  | .refused _ => none

def agendaShapeHolds (tasks : List Task) (today : Date) : Bool :=
  let a := agenda tasks today
  tasks.all (fun t => (sections a).count t == if t.status == .open_ then 1 else 0) &&
    a.overdue.Pairwise (fun x y => overduePrecedes x y = true) &&
    a.today.Pairwise (fun x y => todayPrecedes x y = true) &&
    a.upcoming.Pairwise (fun x y => upcomingPrecedes x y = true) &&
    a.inbox.Pairwise (fun x y => inboxPrecedes x y = true) &&
    a == agenda tasks.reverse today

theorem bounded_index_matches_spec_on_scenario : indexMatchesSpec {} vault dec5 scenario = true := by
  decide +kernel

theorem bounded_index_matches_spec_on_wrong_model_inputs :
    indexMatchesSpec {} [overMed] dec5 [.date (d 2026 12 2)] = true ∧
      indexMatchesSpec {} [inboxFlagged] dec5 [.file 1 []] = true ∧
      indexMatchesSpec {} [upHigh, upDeferredPastDue] dec5 [] = true ∧
      indexMatchesSpec {} [dueToday] dec5 [.date (d 2026 12 6)] = true ∧
      indexMatchesSpec {} [schedToday] dec5 [.act schedToday.loc .done false] = true ∧
      indexMatchesSpec {} [schedToday] dec5 [.act schedToday.loc (.defer (d 2026 12 8)) true] =
        true := by
  decide +kernel

theorem bounded_agenda_shape :
    agendaShapeHolds vault dec5 = true ∧ agendaShapeHolds vault (d 2026 12 2) = true ∧
      agendaShapeHolds vault (d 2026 12 9) = true ∧ agendaShapeHolds vault (d 2026 12 13) = true := by
  decide +kernel

theorem bounded_revert_exact :
    afterRevert {} (run {} small dec5 []) weekly.loc .done none =
        some ((run {} small dec5 []).store, agenda small dec5) ∧
      afterRevert {} (run {} small dec5 []) schedToday.loc (.defer (d 2026 12 8)) none =
        some ((run {} small dec5 []).store, agenda small dec5) ∧
      afterRevert {} (run {} small dec5 []) overMed.loc .cancel (some (d 2026 12 1)) =
        some ((run {} small dec5 []).store, agenda small (d 2026 12 1)) := by
  decide +kernel

theorem bounded_refused_on_overflow :
    ((run {} vault dec5 scenario).optimistic {} nearMax.loc .done).refusal =
      some .repeatPastMax := by
  decide +kernel

end StrataAgenda.Examples
