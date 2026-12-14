import AnthologyTaskLine.Spec

namespace AnthologyTaskLine.Examples

open AnthologyTaskLine

def code (t : Bytes) : Line := { text := t, zone := .code }

def mixed : List Line :=
  [prose (bytes "before"), prose (bytes "foo"), prose (bytes "- [ ] bar"), code (bytes "- baz"),
    prose (bytes ""), prose (bytes "2. qux"), prose (bytes "after")]

def allTasks : List Line :=
  [prose (bytes "- [ ] foo"), prose (bytes "  * [x] bar"), code (bytes "plain")]

def nothingEligible : List Line :=
  [prose (bytes "foo"), code (bytes "- [ ] a"), prose (bytes "  "), prose (bytes "3) b"),
    prose (bytes "bar")]

def accented : Bytes := bytes "- é"

theorem sat_plain_round_trip :
    classify (bytes "foo") = .plain [] (bytes "foo") ∧
    startsWithBox (classify (bytes "foo")).body = false := by
  decide +kernel

theorem sat_toggle_twice_strips :
    (classify (bytes "- foo")).isEligible = true ∧ lacks .task (classify (bytes "- foo")) = true ∧
    (classify (bytes "- [x] foo")).isEligible = true ∧
    lacks .bullet (classify (bytes "- [x] foo")) = true ∧
    startsWithBox (classify (bytes "- [x] foo")).body = false ∧
    stripped (classify (bytes "- foo")) ≠ bytes "- foo" := by
  decide +kernel

theorem sat_box_safe_excludes :
    (classify (bytes "[ ] foo")).isEligible = true ∧
    startsWithBox (classify (bytes "[ ] foo")).body = true ∧
    pressOnceWith .correct .bullet (bytes "[ ] foo") = bytes "- [ ] foo" ∧
    (classify (bytes "- [ ] foo")).kind? = some .task := by
  decide +kernel

theorem sat_strip_exact :
    (classify (bytes "  * [x] foo")).kind? = some .task ∧
    (classify (bytes "+ foo")).kind? = some .bullet := by
  decide +kernel

theorem sat_ineligible_untouched :
    mixed.length = 7 ∧ eligible (code (bytes "- baz")) = false ∧
    eligible (prose (bytes "")) = false ∧ eligible (prose (bytes "2. qux")) = false ∧
    mixed[3]? = some (code (bytes "- baz")) ∧ mixed[4]? = some (prose (bytes "")) ∧
    mixed[5]? = some (prose (bytes "2. qux")) := by
  decide +kernel

theorem sat_only_spanned_change :
    mixed.length = 7 ∧ eligible (prose (bytes "before")) = true ∧
    eligible (prose (bytes "after")) = true := by
  decide +kernel

theorem sat_spanned_lacking :
    SpannedLacking .task mixed 1 5 ∧ SpannedLacking .bullet mixed 1 5 ∧
    ¬ SpannedLacking .task allTasks 0 2 ∧ eligible (prose (bytes "- [ ] foo")) = true := by
  refine ⟨⟨1, by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩,
    ⟨1, by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩, ?_, by decide +kernel⟩
  rintro ⟨i, h, _, _, he, hl⟩
  have : i < 3 := h
  match i, this with
  | 0, _ => revert hl; decide +kernel +revert
  | 1, _ => revert hl; decide +kernel +revert
  | 2, _ => revert he; decide +kernel +revert

theorem sat_box_safe_mixed :
    ∀ i (h : i < mixed.length), eligible mixed[i] = true → boxSafe .bullet (classify mixed[i].text) := by
  intro i h he hk
  have : i < 7 := h
  match i, this with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => revert he; decide +kernel +revert

theorem sat_no_op_both_sides :
    (toggle .task nothingEligible 1 3).texts = nothingEligible.map Line.text ∧
    (toggle .task mixed 1 5).texts ≠ mixed.map Line.text := by
  decide +kernel

theorem sat_continue_split :
    classify (bytes "- [x] foo") = .task [] dash [space] [91, 120, 93] [space] (bytes "foo") ∧
    classify (bytes "\t+ foo") = .bullet [tab] 43 [space] (bytes "foo") := by
  decide +kernel

theorem sat_continue_exit :
    (classify (bytes "- [ ] ")).kind?.isSome = true ∧ (classify (bytes "- [ ] ")).body = [] ∧
    (classify (bytes "  - ")).kind?.isSome = true ∧ (classify (bytes "  - ")).body = [] := by
  decide +kernel

theorem sat_continue_plain_elsewhere :
    (code (bytes "- [ ] foo")).zone = .code ∧ (classify (bytes "1. foo")).kind? = none ∧
    (classify (bytes "foo")).kind? = none := by
  decide +kernel

theorem sat_continue_utf8 :
    isUtf8 (accented.take 2) = true ∧ isUtf8 (accented.drop 2) = true ∧
    isUtf8 (accented.take 3) = false := by
  decide +kernel

end AnthologyTaskLine.Examples
