import AnthologyAgenda.WrongModels

namespace AnthologyAgenda.Examples

open Anthology AnthologyAgenda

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
           dueTodayShifted] ⟨20, 5, 6⟩)] = true ∧
      indexMatchesSpec {} small dec5
        [.act schedToday.loc .deferDay, .act schedToday.loc .deferDay, .resolve 0 .fail] = true ∧
      indexMatchesSpec {} [rowA, rowB] dec5
        [.act rowA.loc .done, .act rowB.loc .done,
         .resolve 0 (.ok 3 [rowADone, rowB] (sameSize 0)), .resolve 1 .fail] = true ∧
      indexMatchesSpec {} [inboxA, rowB] dec5
        [.act inboxA.loc (.defer (d 2026 12 8)), .act rowB.loc .done,
         .resolve 0 (.ok 3 [inboxADeferred, rowBShifted] insertSched), .resolve 1 .fail] = true ∧
      indexMatchesSpec {} [inboxA, rowB] dec5
        [.act rowB.loc .done,
         .resolve 7 (.ok 3 [{ inboxA with loc := ⟨3, 20⟩ }, rowBShifted] insertSched)] = true ∧
      indexMatchesSpec {} [inboxAText, rowBText] dec5
        [.act inboxAText.loc (.defer (d 2026 12 8)), .act rowBText.loc .done,
         .resolve 0 (.ok 3 [inboxATextDeferred, otherTextAt37] insertSched)] = true ∧
      indexMatchesSpec {} [rowA, overMed] dec5
        [.act rowA.loc .done, .resolve 0 (.ok 1 [] (sameSize 0))] = true ∧
      indexMatchesSpec {} [rowA, rowB] dec5
        [.act rowA.loc .done, .act rowB.loc .cancel,
         .resolve 1 (.ok 3 [rowBAt0] deleteRowA)] = true := by
  decide +kernel

end AnthologyAgenda.Examples
