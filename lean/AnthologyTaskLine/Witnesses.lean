import AnthologyTaskLine.Spec

namespace AnthologyTaskLine.Examples

open AnthologyTaskLine

def code (t : Bytes) : Line := { text := t, block := .verbatim }

def heading (t : Bytes) : Line := { text := t, block := .heading }

def mixed : List Line :=
  [prose (bytes "before"), prose (bytes "foo"), prose (bytes "- [ ] bar"), code (bytes "- baz"),
    prose (bytes ""), prose (bytes "2. qux"), heading (bytes "# head"), quoted "> " "- [ ] q",
    prose (bytes "after")]

def allTasks : List Line :=
  [prose (bytes "- [ ] foo"), prose (bytes "  * [x] bar"), code (bytes "plain")]

def nothingEligible : List Line :=
  [prose (bytes "foo"), code (bytes "- [ ] a"), prose (bytes "  "), prose (bytes "3) b"),
    heading (bytes "# h"), prose (bytes "bar")]

def accented : Line := quoted "> " "- é"

def outdented : Line := nested "    - [ ] " "  "

theorem sat_second_press_unparsed :
    (toggle .task (converted lazyStar (toggle .task lazyStar 0 1).texts) 0 1).texts =
      [bytes "foo", bytes "* "] ∧
    eligible .task lazyStar[0] = true ∧ eligible .task lazyStar[1] = false ∧
    lazyStar[1].parsedItem = false ∧ SpannedLacking .task lazyStar 0 1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl,
    ⟨0, by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩⟩

theorem sat_second_press_unconverted :
    (toggle .task (converted lazyPlain (toggle .task lazyPlain 0 1).texts) 0 1).texts =
      [bytes "foo", bytes "    bar"] ∧
    (converted lazyPlain (toggle .task lazyPlain 0 1).texts)[0]?.map Line.parsedItem = some true ∧
    eligible .task lazyPlain[0] = true ∧ eligible .task lazyPlain[1] = false ∧
    SpannedLacking .task lazyPlain 0 1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨0, by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩⟩

theorem sat_converted_lines_are_items :
    SpannedLacking .task lazyPlain 0 1 ∧ SpannedLacking .bullet mixed 1 7 ∧
    (toggle .task lazyPlain 0 1).texts[0]? ≠ some lazyPlain[0].text ∧
    (toggle .task lazyPlain 0 1).texts[1]? = some lazyPlain[1].text ∧
    lacks .task (classify lazyPlain[1].content) = true ∧ lazyPlain[1].convertsToItem = false ∧
    (classify lazyPlain[1].content).isEligible = true ∧ lazyPlain[1].parsedItem = false ∧
    unparsedMarker lazyPlain[1] = false := by
  refine ⟨⟨0, by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩,
    ⟨1, by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩, ?_⟩
  decide +kernel

theorem sat_unconverted_strips :
    eligible .task { unconverted "- [ ] foo" with parsedItem := true } = true ∧
    eligible .bullet { unconverted "- [ ] foo" with parsedItem := true } = false ∧
    eligible .bullet { unconverted "- foo" with parsedItem := true } = true ∧
    eligible .task (unconverted "foo") = false ∧ eligible .bullet (unconverted "foo") = false := by
  decide +kernel

theorem sat_continue_quoted_unparsed_marker :
    (unparsedIn "> " "* ").block = .prose ∧ 0 < (unparsedIn "> " "* ").quoteLen ∧
    (classify (unparsedIn "> " "* ").content).kind?.isSome = true ∧
    (unparsedIn "> " "* ").parsedItem = false ∧ (unparsedIn "> " "* ").quoteLen ≤ 4 ∧
    0 < (unparsedIn "> " "    - bar").quoteLen ∧
    (classify (unparsedIn "> " "    - bar").content).kind?.isSome = true ∧
    (unparsedIn "> " "    - bar").parsedItem = false ∧ (unparsedIn "> " "    - bar").quoteLen ≤ 9 ∧
    eligible .task (unparsedIn "> " "* ") = false ∧
    wellFormed (unparsedIn "> " "* ") = true := by
  decide +kernel

theorem sat_continue_unparsed_marker :
    (unparsed "* ").quoteLen = 0 ∧ (classify (unparsed "* ").content).kind?.isSome = true ∧
    (unparsed "* ").parsedItem = false ∧ eligible .task (unparsed "* ") = false ∧
    (unparsed "    - bar").quoteLen = 0 ∧
    (classify (unparsed "    - bar").content).kind?.isSome = true ∧
    (unparsed "    - bar").parsedItem = false ∧ eligible .task (unparsed "    - bar") = false ∧
    (unparsed "+ ").quoteLen = 0 ∧ (classify (unparsed "+ ").content).kind?.isSome = true ∧
    (unparsed "+ ").parsedItem = false ∧ eligible .task (unparsed "+ ") = false ∧
    eligible .task { unparsed "* " with parsedItem := true } = true ∧
    eligible .task (unparsed "foo") = true ∧ eligible .task (unparsed "  [x] a") = true ∧
    eligible .task (unconverted "  [x] a") = false := by
  decide +kernel

theorem sat_ineligible_unparsed :
    lazyStar[1]? = some (unparsed "* ") ∧ lazyDash[1]? = some (unparsed "    - bar") ∧
    splitTask[0]? = some (unparsed "+ ") ∧ splitTask[1]? = some (unconverted "  [x] a") ∧
    lazyPlain[1]? = some (unconverted "    bar") := by
  decide +kernel

theorem sat_well_formed_parent :
    (nested "\t- " "  ").parentIndent = some (bytes "  ") ∧
    quoteWellFormed (nested "\t- " "  ") = true ∧
    width (bytes "  ") < width (bytes "\t") ∧
    (nested "  - " "\t").parentIndent = some (bytes "\t") ∧
    ¬ width (bytes "\t") < width (bytes "  ") ∧
    (nestedIn "> " "  \t- " "     ").parentIndent = some (bytes "     ") ∧
    quoteWellFormed (nestedIn "> " "  \t- " "     ") = true ∧
    width (bytes ">      ") < width (bytes ">   \t") ∧
    quoteWellFormed { text := bytes "a" ++ [13], parentIndent := some [] } = false := by
  decide +kernel

theorem sat_plain_round_trip :
    classify (bytes "foo") = .plain [] (bytes "foo") ∧
    startsWithBox (classify (bytes "foo")).body = false := by
  decide +kernel

theorem sat_toggle_twice_strips :
    (classify (bytes "-   foo")).isEligible = true ∧ lacks .task (classify (bytes "-   foo")) = true ∧
    (classify (bytes "- [x] foo")).isEligible = true ∧
    lacks .bullet (classify (bytes "- [x] foo")) = true ∧
    startsWithBox (classify (bytes "- [x] foo")).body = false ∧
    stripped (classify (bytes "-   foo")) ≠ bytes "-   foo" := by
  decide +kernel

theorem sat_box_safe_excludes :
    (classify (bytes "[ ] foo")).isEligible = true ∧
    startsWithBox (classify (bytes "[ ] foo")).body = true ∧
    pressOnceWith .correct .bullet (bytes "[ ] foo") = bytes "- [ ] foo" ∧
    (classify (bytes "- [ ] foo")).kind? = some .task := by
  decide +kernel

theorem sat_strip_exact :
    (classify (bytes "  * [x] foo")).kind? = some .task ∧
    (classify (bytes "+ - foo")).kind? = some .bullet := by
  decide +kernel

theorem sat_quote_prefix_kept :
    eligible .task (quoted "> " "foo") = true ∧ (quoted "> " "foo").quote = bytes "> " ∧
    eligible .task (quoted "> > " "- [x] a") = true := by
  decide +kernel

theorem sat_ineligible_untouched :
    mixed.length = 9 ∧ eligible .task (code (bytes "- baz")) = false ∧
    eligible .task (prose (bytes "")) = false ∧ eligible .task (prose (bytes "2. qux")) = false ∧
    eligible .task (heading (bytes "# head")) = false ∧
    mixed[3]? = some (code (bytes "- baz")) ∧ mixed[4]? = some (prose (bytes "")) ∧
    mixed[5]? = some (prose (bytes "2. qux")) ∧ mixed[6]? = some (heading (bytes "# head")) := by
  decide +kernel

theorem sat_only_spanned_change :
    eligible .task (prose (bytes "before")) = true ∧ eligible .task (prose (bytes "after")) = true := by
  decide +kernel

theorem sat_spanned_lacking :
    SpannedLacking .task mixed 1 7 ∧ SpannedLacking .bullet mixed 1 7 ∧
    ¬ SpannedLacking .task allTasks 0 2 ∧ eligible .task (prose (bytes "- [ ] foo")) = true := by
  refine ⟨⟨1, by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩,
    ⟨1, by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩, ?_, by decide +kernel⟩
  rintro ⟨i, h, _, _, he, hl⟩
  have : i < 3 := h
  match i, this with
  | 0, _ => revert hl; decide +kernel +revert
  | 1, _ => revert hl; decide +kernel +revert
  | 2, _ => revert he; decide +kernel +revert

theorem sat_second_press_premise :
    ∀ k i (h : i < mixed.length), eligible k mixed[i] = true →
      wellFormed mixed[i] = true ∧ boxSafe k (classify mixed[i].content) := by
  intro k i h he
  have : i < 9 := h
  refine ⟨?_, fun _ => ?_⟩ <;> cases k <;>
  match i, this with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => revert he; decide +kernel +revert

theorem sat_no_op_both_sides :
    (toggle .task nothingEligible 1 4).texts = nothingEligible.map Line.text ∧
    (toggle .task mixed 1 7).texts ≠ mixed.map Line.text ∧
    (toggle .task lazyPlain 1 1).texts = lazyPlain.map Line.text ∧
    (toggle .bullet splitTask 0 1).texts = splitTask.map Line.text := by
  decide +kernel

theorem sat_continue_split :
    (prose (bytes "- [x] foo")).parsedItem = true ∧ (prose (bytes "\t+ foo")).parsedItem = true ∧
    classify (bytes "- [x] foo") = .task [] dash [space] [91, 120, 93] [space] (bytes "foo") ∧
    classify (bytes "\t+ foo") = .bullet [tab] 43 [space] (bytes "foo") ∧
    (bytes "- [x] foo").length - (bytes "foo").length ≤ 9 ∧
    (bytes "\t+ foo").length - (bytes "foo").length ≤ 4 := by
  decide +kernel

theorem sat_continue_before_text :
    (prose (bytes "- [ ] foo")).parsedItem = true ∧ (prose (bytes "  - ")).parsedItem = true ∧
    (classify (bytes "- [ ] foo")).kind?.isSome = true ∧
    0 < (bytes "- [ ] foo").length - (classify (bytes "- [ ] foo")).body.length ∧
    (classify (bytes "  - ")).kind?.isSome = true ∧
    1 < (bytes "  - ").length - (classify (bytes "  - ")).body.length := by
  decide +kernel

theorem sat_continue_outdent :
    outdented.parsedItem = true ∧ (nested "\t- " "  ").parsedItem = true ∧
    (classify outdented.content).kind?.isSome = true ∧ (classify outdented.content).body = [] ∧
    outdented.text.length ≤ 10 ∧ outdented.parentIndent = some (bytes "  ") := by
  decide +kernel

theorem sat_continue_exit :
    (prose (bytes "- [ ] ")).parsedItem = true ∧ (quoted "> " "  - ").parsedItem = true ∧
    (classify (bytes "- [ ] ")).kind?.isSome = true ∧ (classify (bytes "- [ ] ")).body = [] ∧
    (classify (quoted "> " "  - ").content).kind?.isSome = true ∧
    (classify (quoted "> " "  - ").content).body = [] := by
  decide +kernel

theorem sat_continue_quote_exit :
    0 < (quoted "> " "").quoteLen ∧ (classify (quoted "> " "").content).isBlank = true ∧
    0 < (quotedIn "> " "> " " ").quoteLen ∧
    (classify (quotedIn "> " "> " " ").content).isBlank = true := by
  decide +kernel

theorem sat_continue_quote_text :
    (classify (quoted "> " "some text").content).kind? = none ∧
    (classify (quoted "> " "some text").content).isBlank = false ∧
    (quoted "> " "some text").quoteLen = 2 ∧
    (classify (quotedIn "> " "> " "text").content).kind? = none ∧
    (quotedIn "> " "> " "text").quoteLen = 4 := by
  decide +kernel

theorem sat_well_formed :
    mixed.all wellFormed = true ∧ wellFormed outdented = true ∧
    wellFormed (quotedIn "> " "> " "") = true ∧
    wellFormed { text := bytes "a" ++ [13] } = false ∧
    wellFormed { text := bytes "> a", quoteLen := 2, quoteOuterLen := 2 } = false ∧
    wellFormed (nested "  - a" "  ") = false ∧
    wellFormed (nested "\t- a" "  ") = true ∧ wellFormed (nested "  - a" "\t") = false := by
  decide +kernel

theorem sat_continue_quoted_block :
    ({ quoted "> " "# foo" with block := .heading } : Line).block ≠ .prose ∧
    (quoted "> " "# foo").quoteLen = 2 ∧ 2 ≤ 7 ∧ 0 < (quoted "> " "").quoteLen := by
  decide +kernel

theorem sat_continue_quote_before_text :
    1 < (quoted "> " "some text").quoteLen ∧
    quoteMark ∈ (quoted "> " "some text").text.take 1 ∧
    quoteMark ∉ (quoted "> " "some text").text.take 0 ∧
    quoteMark ∉ (quoted " > " "foo").text.take 1 ∧
    quoteMark ∈ ({ quoted "> " "" with block := .verbatim } : Line).text.take 1 ∧
    (classify (quoted "> " "some text").content).isBlank = false ∧
    0 < (quoted "> " "").quoteLen ∧ (classify (quoted "> " "").content).isBlank = true ∧
    ({ quoted "> " "" with block := .verbatim } : Line).block ≠ .prose := by
  decide +kernel

theorem sat_toggle_caret :
    [prose (bytes "  - foo")][0]? = some (prose (bytes "  - foo")) ∧
    (toggle .task [prose (bytes "  - foo")] 0 0 (0, 1)).texts ≠ [bytes "  - foo"] ∧
    1 < (bytes "  - foo").length - (classify (bytes "  - foo")).body.length ∧
    [prose (bytes "foo")][0]? = some (prose (bytes "foo")) ∧
    (toggle .task [prose (bytes "foo")] 0 0 (0, 1)).texts ≠ [bytes "foo"] ∧
    (toggle .task [quoted "> " "foo"] 0 0 (0, 0)).texts ≠ [bytes "> foo"] ∧
    0 < (bytes "> foo").length - (classify (quoted "> " "foo").content).body.length ∧
    (toggle .task [prose (bytes "- [ ] foo")] 0 0 (0, 2)).texts ≠ [bytes "- [ ] foo"] ∧
    2 < (bytes "- [ ] foo").length - (classify (bytes "- [ ] foo")).body.length ∧
    (bytes "- [ ] foo").length - (classify (bytes "- [ ] foo")).body.length ≤ 7 ∧
    (toggle .task [prose (bytes "- [ ] ")] 0 0 (0, 6)).texts ≠ [bytes "- [ ] "] ∧
    (bytes "- [ ] ").length - (classify (bytes "- [ ] ")).body.length ≤ 6 ∧
    (toggle .task [prose []] 0 0 (0, 0)).texts = [[]] := by
  decide +kernel

theorem sat_continue_plain_elsewhere :
    (code (bytes "- [ ] foo")).block ≠ .prose ∧ (classify (bytes "1. foo")).kind? = none ∧
    (prose (bytes "1. foo")).quoteLen = 0 ∧
    (classify (bytes "foo")).kind? = none := by
  decide +kernel

theorem sat_continue_utf8 :
    isUtf8 (accented.text.take 4) = true ∧ isUtf8 (accented.text.drop 4) = true ∧
    isUtf8 accented.quote = true ∧ isUtf8 accented.content = true ∧
    isUtf8 (accented.text.take accented.quoteOuterLen) = true ∧
    isUtf8 (accented.text.take 5) = false := by
  decide +kernel

end AnthologyTaskLine.Examples
