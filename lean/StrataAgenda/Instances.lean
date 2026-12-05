import StrataAgenda.WrongModels

namespace StrataAgenda.Examples

open Strata StrataAgenda

def indexMatchesSpec (cfg : Config) (init : List Task) (t0 : Date) (ops : List Op) : Bool :=
  (List.range (ops.length + 1)).all (fun k =>
    let s := specRun init t0 (ops.take k)
    let i := run cfg init t0 (ops.take k)
    i.view == agenda s.display s.today && i.store == s.display && i.today == s.today)

theorem bounded_index_matches_spec_on_scenario : indexMatchesSpec {} vault dec5 scenario = true := by
  decide +kernel

theorem bounded_index_matches_spec_on_wrong_model_inputs :
    indexMatchesSpec {} [overMed] dec5 [.date (d 2026 12 2)] = true ∧
      indexMatchesSpec {} [inboxFlagged] dec5 [.file 1 []] = true ∧
      indexMatchesSpec {} [upHigh, dueTomorrowOnly] dec5 [] = true ∧
      indexMatchesSpec {} [dueToday] dec5 [.date (d 2026 12 6)] = true ∧
      indexMatchesSpec {} [schedLaterDueSoon] dec5 [.date (d 2026 12 6)] = true ∧
      indexMatchesSpec {} [bothCross] dec5 [.date (d 2026 12 6)] = true ∧
      indexMatchesSpec {} [schedToday] dec5 [.act schedToday.loc .done, .resolve 0 .fail] = true ∧
      indexMatchesSpec {} small dec5
        [.act schedToday.loc .done, .file 1 smallEdited, .resolve 0 .fail] = true ∧
      indexMatchesSpec {} [schedToday] dec5 [.act schedToday.loc (.defer (d 2026 12 8))] = true ∧
      indexMatchesSpec {} small dec5
        [.act schedToday.loc .done,
         .resolve 0 (.ok 1 [{ schedToday with status := .done }, weekly, overMed, inboxFlagged,
           dueTodayShifted])] = true := by
  decide +kernel

end StrataAgenda.Examples
