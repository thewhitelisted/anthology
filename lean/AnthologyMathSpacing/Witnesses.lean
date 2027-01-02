import AnthologyMathSpacing.Theorems

namespace AnthologyMathSpacing.Examples

open AnthologyMathSpacing

def sumRow : List Item := [unit .ord, .mu 3, unit .bin, .style .script, .kern 2, unit .ord]

theorem sat_adjacent_after_demotion :
    (demote .correct [.ord, .bin, .bin, .rel])[0]? = some .ord ∧
    (demote .correct [.ord, .bin, .bin, .rel])[1]? = some .bin := by
  decide +kernel

theorem sat_script_style :
    S.size = .script ∧ SS'.size = .scriptScript ∧
    spacing .correct .ord .op S = 3 ∧ spacing .correct .ord .rel S = 0 := by
  decide +kernel

theorem sat_three_shrinking_parts :
    3 ≤ [Part.num, .accent, .num, .sup].countP shrinks ∧
    (descend .correct [.num, .accent, .num, .sup] D).size = .scriptScript := by
  decide +kernel

theorem sat_root_index_part :
    Part.rootIndex ∈ [Part.radical, .rootIndex] ∧
    descend .correct [.radical, .rootIndex] D' = SS ∧
    descend .correct [.rootIndex, .sub] D = SS' := by
  decide +kernel

theorem sat_no_root_index :
    Part.rootIndex ∉ [Part.sub, .underline, .sup] ∧
    descend .correct [.sub, .underline, .sup] T = SS' := by
  decide +kernel

theorem sat_first_atom_after_style_switch :
    (row .correct sample T [.style .display, .atom .op 5]).placed.head? =
      some ⟨.op, D, 0, 0, 5⟩ ∧
    (row .correct sample T [.style .display, .atom .op 5]).width = 5 := by
  decide +kernel

theorem two_shrinking_parts_are_not_enough :
    [Part.num, .num].countP shrinks = 2 ∧
    (descend .correct [.num, .num] D).size = .script := by
  decide +kernel

theorem sat_adjacent_in_row :
    ((row .correct sample T sumRow).placed[0]?).isSome = true ∧
    ((row .correct sample T sumRow).placed[1]?).isSome = true := by
  decide +kernel

theorem sum_row_mixes_every_item :
    row .correct sample T sumRow =
      { placed := [⟨.ord, T, 0, 0, 100⟩, ⟨.bin, T, 4, 170, 100⟩, ⟨.ord, S, 0, 272, 100⟩]
        width := 372 } := by
  decide +kernel

theorem every_impossible_pair_is_demoted :
    ∀ l ∈ everyCls, ∀ r ∈ everyCls, bookCell l r = .impossible →
      demote .correct [.ord, l, r, .ord] ≠ [.ord, l, r, .ord] := by
  decide +kernel

theorem eight_impossible_pairs :
    ((everyCls.flatMap fun l => everyCls.map (bookCell l)).filter (· = .impossible)).length = 8 := by
  decide +kernel

end AnthologyMathSpacing.Examples
