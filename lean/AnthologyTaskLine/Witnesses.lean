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

def fencedTask : Line := { code (bytes "- [ ] x") with parsedItem := true }

def itemHeading : Line := { heading (bytes "- # foo") with parsedItem := true }

theorem sat_second_press_unparsed :
    (toggle (staticParser lazyStar) .task (toggleLines .task lazyStar 0 1).texts 0 1).texts =
      [bytes "foo", bytes "* "] ∧
    eligible .task lazyStar[0] = true ∧ eligible .task lazyStar[1] = false ∧
    lazyStar[1].parsedItem = false ∧ SpannedLacking (staticParser lazyStar) .task (lazyStar.map Line.text) 0 1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl,
    by decide +kernel⟩

theorem sat_second_press_unconverted :
    (toggle (staticParser lazyPlain) .task (toggleLines .task lazyPlain 0 1).texts 0 1).texts =
      [bytes "foo", bytes "    bar"] ∧
    (lineAt (staticParser lazyPlain) (toggleLines .task lazyPlain 0 1).texts 0).parsedItem = true ∧
    eligible .task lazyPlain[0] = true ∧ eligible .task lazyPlain[1] = false ∧
    SpannedLacking (staticParser lazyPlain) .task (lazyPlain.map Line.text) 0 1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

theorem sat_converted_lines_are_prose_items :
    SpannedLacking (staticParser lazyPlain) .task (lazyPlain.map Line.text) 0 1 ∧ SpannedLacking (staticParser mixed) .bullet (mixed.map Line.text) 1 7 ∧
    (toggleLines .task lazyPlain 0 1).texts[0]? ≠ some lazyPlain[0].text ∧
    (toggleLines .task lazyPlain 0 1).texts[1]? = some lazyPlain[1].text ∧
    lacks .task (classify lazyPlain[1].content) = true ∧ lazyPlain[1].convertsToItem = false ∧
    (classify lazyPlain[1].content).isEligible = true ∧ lazyPlain[1].parsedItem = false ∧
    unparsedMarker lazyPlain[1] = false := by
  refine ⟨by decide +kernel,
    by decide +kernel, ?_⟩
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

theorem sat_block_flags_only_gate_strip :
    eligible .task fencedTask = false ∧ eligible .bullet itemHeading = false ∧
    pressLineWith { respectCode := false } .task fencedTask = bytes "x" ∧
    pressLineWith { respectBlocks := false } .bullet itemHeading = bytes "# foo" ∧
    pressLineWith { respectCode := false } .task (code (bytes "x = 1")) = bytes "x = 1" ∧
    pressLineWith { respectBlocks := false } .task (heading (bytes "# head")) = bytes "# head" := by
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
    SpannedLacking (staticParser mixed) .task (mixed.map Line.text) 1 7 ∧
    SpannedLacking (staticParser mixed) .bullet (mixed.map Line.text) 1 7 ∧
    ¬ SpannedLacking (staticParser allTasks) .task (allTasks.map Line.text) 0 2 ∧
    eligible .task (prose (bytes "- [ ] foo")) = true := by
  decide +kernel

theorem take_set_succ_of_lt {d : List Bytes} {i j : Nat} (c : Bytes) (h : i < j) :
    (d.set j c).take (i + 1) = d.take (i + 1) := by
  apply List.ext_getElem?
  intro n
  simp only [List.getElem?_take]
  split
  · rw [List.getElem?_set]
    split <;> first | rfl | omega
  · rfl

theorem getD_of_take_eq {d e : List Bytes} {i : Nat} (h : d.take (i + 1) = e.take (i + 1)) :
    d.getD i [] = e.getD i [] := by
  have hd : d[i]? = (d.take (i + 1))[i]? := by simp
  have he : e[i]? = (e.take (i + 1))[i]? := by simp
  simp only [List.getD_eq_getElem?_getD, hd, he, h]

theorem sat_prefix_parser_looks_up (records : List (List Bytes × List Line)) :
    ItemVerdictLooksUp (prefixParser records) := by
  intro d e i h
  simp only [lineAt, prefixParser, h]

theorem sat_prefix_parser_keeps_above (records : List (List Bytes × List Line)) :
    AcceptedConversionKeepsAbove (prefixParser records) := by
  intro k d j c _ i hij
  have ht := take_set_succ_of_lt (d := d) c hij
  have hg : (d.set j c).getD i [] = d.getD i [] := getD_of_take_eq ht
  simp only [lineAt, prefixParser, ht, hg]

theorem sat_static_parser_looks_up (lines : List Line) : ItemVerdictLooksUp (staticParser lines) := by
  intro d e i h
  simp only [lineAt, staticParser, getD_of_take_eq h]

theorem sat_static_parser_keeps_above (lines : List Line) :
    AcceptedConversionKeepsAbove (staticParser lines) := by
  intro k d j c _ i hij
  simp only [lineAt, staticParser, getD_of_take_eq (take_set_succ_of_lt (d := d) c hij)]

def groceries : List Bytes := docOf ["Groceries", "\tMilk", "\tEggs"]

def tabTasks : List Bytes := docOf ["- [ ] a", "\t- [ ] b", "\t\t- [ ] c"]

def spaceTasks : List Bytes := docOf ["- [ ] a", "  - [ ] b", "    - [ ] c"]

def orphan : List Bytes := docOf ["- [ ] foo", "        bar"]

def spanHtml : List Bytes := docOf ["foo", "<span x>"]

theorem sat_second_press_strips :
    ItemVerdictLooksUp recordedPrefixParser ∧ AcceptedConversionKeepsAbove recordedPrefixParser ∧
    SpannedLacking recordedPrefixParser .task groceries 0 2 ∧
    (let r := (toggle recordedPrefixParser .task groceries 0 2).texts
     (∀ i, i < 3 → r[i]? ≠ groceries[i]?) ∧
     (toggle recordedPrefixParser .task r 0 2).texts = groceries) ∧
    SpannedLacking recordedPrefixParser .bullet spanHtml 0 1 ∧
    (let r := (toggle recordedPrefixParser .bullet spanHtml 0 1).texts
     r = docOf ["- foo", "<span x>"] ∧ r[1]? = spanHtml[1]? ∧
     convertAt .correct recordedPrefixParser .bullet r 1 =
       convertAt .correct recordedPrefixParser .bullet (turnDoc r spanHtml 1) 1 ∧
     (toggle recordedPrefixParser .bullet r 0 1).texts = spanHtml) ∧
    SpannedLacking recordedPrefixParser .bullet (docOf ["foo", "    - bar"]) 0 1 ∧
    startsWithBox (classify (bytes "foo")).body = false ∧
    startsWithBox (classify (bytes "    - bar")).body = false := by
  refine ⟨sat_prefix_parser_looks_up _, sat_prefix_parser_keeps_above _, ?_⟩
  decide +kernel

theorem sat_guard_rejects_block_change :
    (lineAt recordedParser (docOf ["foo", "- <span x>"]) 1).parsedItem = true ∧
    ¬ KeepsReading (lineAt recordedParser spanHtml 1) (lineAt recordedParser (docOf ["foo", "- <span x>"]) 1) ∧
    accepts { guardKeepsProse := false } (lineAt recordedParser spanHtml 1)
      (lineAt recordedParser (docOf ["foo", "- <span x>"]) 1) = true ∧
    ¬ SpannedLacking recordedParser .bullet spanHtml 1 1 ∧
    (lineAt recordedParser (docOf ["- <div>"]) 0).parsedItem = true ∧
    ¬ KeepsReading (lineAt recordedParser (docOf ["- [ ] <div>"]) 0)
      (lineAt recordedParser (docOf ["- <div>"]) 0) ∧
    (lineAt recordedParser (docOf ["- [ ] ", "  ==="]) 0).parsedItem = true ∧
    ¬ KeepsReading (lineAt recordedParser (docOf ["- ", "  ==="]) 0)
      (lineAt recordedParser (docOf ["- [ ] ", "  ==="]) 0) ∧
    (lineAt recordedParser (docOf ["foo", "", "      bar"]) 2).block = .verbatim ∧
    (lineAt recordedParser (docOf ["- [ ] foo", "", "      bar"]) 2).block = .verbatim := by
  decide +kernel

theorem sat_candidate_rejection_lifts :
    let doc := docOf ["- ", "  ==="]
    let r := (toggle recordedParser .task doc 0 1).texts
    r = docOf ["- ", "  - [ ] ==="] ∧ r[0]? = doc[0]? ∧
    convertAt .correct recordedParser .task (turnDoc r doc 0) 0 = none ∧
    convertAt .correct recordedParser .task r 0 = some (bytes "- [ ] ") ∧
    SpannedLacking recordedParser .task r 0 1 ∧
    (toggle recordedParser .task r 0 1).texts = docOf ["- [ ] ", "  - [ ] ==="] := by
  decide +kernel

theorem sat_strip_then_set_restores :
    ¬ SpannedLacking recordedPrefixParser .task tabTasks 0 2 ∧
    (let r := (toggle recordedPrefixParser .task tabTasks 0 2).texts
     ∀ i, i < 3 → hasKindAt recordedPrefixParser .task tabTasks i = true ∧
       Restores .task (lineAt recordedPrefixParser tabTasks i) (lineAt recordedPrefixParser (turnDoc tabTasks r i) i) ∧
       KeepsReading (lineAt recordedPrefixParser (turnDoc tabTasks r i) i)
         (lineAt recordedPrefixParser (turnDoc tabTasks r (i + 1)) i)) ∧
    ¬ SpannedLacking recordedPrefixParser .task spaceTasks 0 2 ∧
    (let r := (toggle recordedPrefixParser .task spaceTasks 0 2).texts
     ∀ i, i < 3 → hasKindAt recordedPrefixParser .task spaceTasks i = true ∧
       Restores .task (lineAt recordedPrefixParser spaceTasks i)
         (lineAt recordedPrefixParser (turnDoc spaceTasks r i) i) ∧
       KeepsReading (lineAt recordedPrefixParser (turnDoc spaceTasks r i) i)
         (lineAt recordedPrefixParser (turnDoc spaceTasks r (i + 1)) i)) ∧
    ¬ SpannedLacking recordedPrefixParser .task orphan 0 1 ∧
    (let r := (toggle recordedPrefixParser .task orphan 0 1).texts
     hasKindAt recordedPrefixParser .task orphan 0 = true ∧
     Restores .task (lineAt recordedPrefixParser orphan 0) (lineAt recordedPrefixParser (turnDoc orphan r 0) 0) ∧
     KeepsReading (lineAt recordedPrefixParser (turnDoc orphan r 0) 0)
       (lineAt recordedPrefixParser (turnDoc orphan r 1) 0) ∧
     hasKindAt recordedPrefixParser .task orphan 1 = false ∧
     lineAt recordedPrefixParser (turnDoc orphan r 1) 1 = lineAt recordedPrefixParser orphan 1) := by
  decide +kernel

theorem sat_restores_excludes :
    hasKindAt recordedParser .task (docOf ["- [ ] a", "- [ ] ---"]) 0 = true ∧
    hasKindAt recordedParser .task (docOf ["- [ ] a", "- [ ] ---"]) 1 = true ∧
    (toggle recordedParser .task (docOf ["- [ ] a", "- [ ] ---"]) 0 1).texts = docOf ["a", "---"] ∧
    ¬ Restores .task (lineAt recordedParser (docOf ["- [ ] a", "- [ ] ---"]) 0)
      (lineAt recordedParser (docOf ["a", "---"]) 0) ∧
    (toggle recordedParser .task (docOf ["a", "---"]) 0 1).texts = docOf ["a", "---"] ∧
    (toggle recordedParser .task (docOf ["- [ ] # foo", "\t- [ ] b"]) 0 1).texts =
      docOf ["# foo", "\tb"] ∧
    ¬ Restores .task (lineAt recordedParser (docOf ["- [ ] # foo", "\t- [ ] b"]) 0)
      (lineAt recordedParser (docOf ["# foo", "\tb"]) 0) ∧
    (toggle recordedParser .task (docOf ["# foo", "\tb"]) 0 1).texts = docOf ["# foo", "\tb"] := by
  decide +kernel

theorem sat_no_op_both_sides :
    (toggleLines .task nothingEligible 1 4).texts = nothingEligible.map Line.text ∧
    (toggleLines .task mixed 1 7).texts ≠ mixed.map Line.text ∧
    (toggleLines .task lazyPlain 1 1).texts = lazyPlain.map Line.text ∧
    (toggleLines .bullet splitTask 0 1).texts = splitTask.map Line.text := by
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
    (toggleLines .task [prose (bytes "  - foo")] 0 0 (0, 1)).texts ≠ [bytes "  - foo"] ∧
    1 < (bytes "  - foo").length - (classify (bytes "  - foo")).body.length ∧
    [prose (bytes "foo")][0]? = some (prose (bytes "foo")) ∧
    (toggleLines .task [prose (bytes "foo")] 0 0 (0, 1)).texts ≠ [bytes "foo"] ∧
    (toggleLines .task [quoted "> " "foo"] 0 0 (0, 0)).texts ≠ [bytes "> foo"] ∧
    0 < (bytes "> foo").length - (classify (quoted "> " "foo").content).body.length ∧
    (toggleLines .task [prose (bytes "- [ ] foo")] 0 0 (0, 2)).texts ≠ [bytes "- [ ] foo"] ∧
    2 < (bytes "- [ ] foo").length - (classify (bytes "- [ ] foo")).body.length ∧
    (bytes "- [ ] foo").length - (classify (bytes "- [ ] foo")).body.length ≤ 7 ∧
    (toggleLines .task [prose (bytes "- [ ] ")] 0 0 (0, 6)).texts ≠ [bytes "- [ ] "] ∧
    (bytes "- [ ] ").length - (classify (bytes "- [ ] ")).body.length ≤ 6 ∧
    (toggleLines .task [prose []] 0 0 (0, 0)).texts = [[]] := by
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
