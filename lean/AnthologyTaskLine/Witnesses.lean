import AnthologyTaskLine.Theorems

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
    (toggle (staticParser synthUnconvertiblePlain) .task (toggleLines .task synthUnconvertiblePlain 0 1).texts 0 1).texts =
      [bytes "foo", bytes "    bar"] ∧
    (lineAt (staticParser synthUnconvertiblePlain) (toggleLines .task synthUnconvertiblePlain 0 1).texts 0).parsedItem = true ∧
    eligible .task synthUnconvertiblePlain[0] = true ∧ eligible .task synthUnconvertiblePlain[1] = false ∧
    SpannedLacking (staticParser synthUnconvertiblePlain) .task (synthUnconvertiblePlain.map Line.text) 0 1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

theorem sat_converted_lines_are_prose_items :
    SpannedLacking (staticParser synthUnconvertiblePlain) .task (synthUnconvertiblePlain.map Line.text) 0 1 ∧
    SpannedLacking (staticParser mixed) .bullet (mixed.map Line.text) 1 7 ∧
    (toggleLines .task synthUnconvertiblePlain 0 1).texts[0]? ≠ some synthUnconvertiblePlain[0].text ∧
    (toggleLines .task synthUnconvertiblePlain 0 1).texts[1]? = some synthUnconvertiblePlain[1].text ∧
    lacks .task (classify synthUnconvertiblePlain[1].content) = true ∧ synthUnconvertiblePlain[1].convertsToItem = false ∧
    (classify synthUnconvertiblePlain[1].content).isEligible = true ∧ synthUnconvertiblePlain[1].parsedItem = false ∧
    unparsedMarker synthUnconvertiblePlain[1] = false := by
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
    synthUnconvertibleSplitTask[0]? = some (unparsed "+ ") ∧ synthUnconvertibleSplitTask[1]? = some (unconverted "  [x] a") ∧
    synthUnconvertiblePlain[1]? = some (unconverted "    bar") := by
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

def ReadsPrefix (P : Parser) : Prop :=
  ∀ d e i, d.take (i + 1) = e.take (i + 1) → lineAt P d i = lineAt P e i

theorem looks_up_of_reads_prefix {P : Parser} (hP : ReadsPrefix P) : ItemVerdictLooksUp P := by
  intro d e i h _ _
  rw [hP d e i h]

theorem keeps_above_of_reads_prefix {P : Parser} (hP : ReadsPrefix P) :
    AcceptedConversionKeepsAbove P := by
  intro k d j c _ i hij
  exact hP _ _ _ (take_set_succ_of_lt c hij)

theorem convertAt_of_reads_prefix {P : Parser} (hP : ReadsPrefix P) (p : Policy) (k : Kind)
    {d e : List Bytes} {i : Nat} (h : d.take (i + 1) = e.take (i + 1)) :
    convertAt p P k d i = convertAt p P k e i := by
  have h1 := hP d e i h
  have h2 : ∀ c, lineAt P (d.set i c) i = lineAt P (e.set i c) i := fun c =>
    hP _ _ _ (by rw [List.take_set, List.take_set, h])
  simp only [convertAt, h1, h2]

theorem turnDoc_take {r doc : List Bytes} {i : Nat} (hlen : r.length = doc.length)
    (hi : i < doc.length) (hr : r[i]? = doc[i]?) : (turnDoc r doc i).take (i + 1) = r.take (i + 1) := by
  apply List.ext_getElem?
  intro n
  simp only [turnDoc, List.getElem?_take]
  split
  · by_cases hn : n < i
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take]
      simp [hn]
    · rw [List.getElem?_append_right (by simp; omega)]
      have hn' : n = i := by omega
      subst hn'
      have hm : min n r.length = n := by omega
      simp [List.length_take, hm, hr]
  · rfl

theorem sets_again_of_reads_prefix {P : Parser} (hP : ReadsPrefix P) : SetsAgainOnlyBelowSetext P := by
  intro k doc lo hi i _ _ _ hi' _ hr hne
  exact absurd (convertAt_of_reads_prefix hP .correct k
    (turnDoc_take ((only_spanned_change P k doc lo hi).1) hi' hr).symm) hne

theorem no_setext_skip_of_reads_prefix {P : Parser} (hP : ReadsPrefix P) (k : Kind)
    (doc : List Bytes) (lo hi i : Nat) : ¬ SetextSkip P k doc lo hi i := by
  intro ⟨_, _, hi', hr, hne, _⟩
  exact hne (convertAt_of_reads_prefix hP .correct k
    (turnDoc_take ((only_spanned_change P k doc lo hi).1) hi' hr).symm)

theorem setextSkip_lt {P : Parser} {k : Kind} {doc : List Bytes} {lo hi i : Nat}
    (h : SetextSkip P k doc lo hi i) : i < doc.length := h.2.2.1

theorem sat_prefix_parser_reads_prefix (records : List (List Bytes × List Line)) :
    ReadsPrefix (prefixParser records) := by
  intro d e i h
  simp only [lineAt, prefixParser, h, getD_of_take_eq h]

theorem sat_static_parser_reads_prefix (lines : List Line) : ReadsPrefix (staticParser lines) := by
  intro d e i h
  simp only [lineAt, staticParser, getD_of_take_eq h]

theorem sat_prefix_parser_looks_up (records : List (List Bytes × List Line)) :
    ItemVerdictLooksUp (prefixParser records) :=
  looks_up_of_reads_prefix (sat_prefix_parser_reads_prefix records)

theorem sat_prefix_parser_keeps_above (records : List (List Bytes × List Line)) :
    AcceptedConversionKeepsAbove (prefixParser records) :=
  keeps_above_of_reads_prefix (sat_prefix_parser_reads_prefix records)

theorem sat_prefix_parser_sets_again_only_below_setext (records : List (List Bytes × List Line)) :
    SetsAgainOnlyBelowSetext (prefixParser records) :=
  sets_again_of_reads_prefix (sat_prefix_parser_reads_prefix records)

theorem sat_static_parser_looks_up (lines : List Line) : ItemVerdictLooksUp (staticParser lines) :=
  looks_up_of_reads_prefix (sat_static_parser_reads_prefix lines)

theorem sat_static_parser_keeps_above (lines : List Line) :
    AcceptedConversionKeepsAbove (staticParser lines) :=
  keeps_above_of_reads_prefix (sat_static_parser_reads_prefix lines)

theorem sat_static_parser_sets_again_only_below_setext (lines : List Line) :
    SetsAgainOnlyBelowSetext (staticParser lines) :=
  sets_again_of_reads_prefix (sat_static_parser_reads_prefix lines)

def groceries : List Bytes := docOf ["Groceries", "\tMilk", "\tEggs"]

def tabTasks : List Bytes := docOf ["- [ ] a", "\t- [ ] b", "\t\t- [ ] c"]

def spaceTasks : List Bytes := docOf ["- [ ] a", "  - [ ] b", "    - [ ] c"]

def orphan : List Bytes := docOf ["- [ ] foo", "        bar"]

def spanHtml : List Bytes := docOf ["foo", "<span x>"]

theorem sat_second_press_strips :
    ItemVerdictLooksUp recordedPrefixParser ∧ AcceptedConversionKeepsAbove recordedPrefixParser ∧
    SetsAgainOnlyBelowSetext recordedPrefixParser ∧
    (∀ i, ¬ SetextSkip recordedPrefixParser .task groceries 0 2 i) ∧
    (∀ i, ¬ SetextSkip recordedPrefixParser .bullet spanHtml 0 1 i) ∧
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
  refine ⟨sat_prefix_parser_looks_up _, sat_prefix_parser_keeps_above _,
    sat_prefix_parser_sets_again_only_below_setext _,
    no_setext_skip_of_reads_prefix (sat_prefix_parser_reads_prefix _) _ _ _ _,
    no_setext_skip_of_reads_prefix (sat_prefix_parser_reads_prefix _) _ _ _ _, ?_⟩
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
     convertAt .correct recordedPrefixParser .task (turnDoc orphan r 1) 1 = none) ∧
    (toggle recordedPrefixParser .task (toggle recordedPrefixParser .task tabTasks 0 2).texts 0 2).texts =
      tabTasks ∧
    (toggle recordedPrefixParser .task (toggle recordedPrefixParser .task spaceTasks 0 2).texts 0 2).texts =
      spaceTasks ∧
    (toggle recordedPrefixParser .task (toggle recordedPrefixParser .task orphan 0 1).texts 0 1).texts =
      orphan := by
  decide +kernel

def flipParser : Parser := fun doc i =>
  { text := [], parsedItem := looksListed (doc.getD i [])
    block := if i = 0 && doc == docOf ["- [ ] a", "- [ ] b"] then .heading else .prose }

theorem sat_flip_parser_looks_up : ItemVerdictLooksUp flipParser := by
  intro d e i h _ _
  simp only [lineAt, flipParser, getD_of_take_eq h]

theorem sat_strip_then_set_needs_unconverted_lines :
    let d := docOf ["a", "- [ ] b"]
    let r := (toggle flipParser .task d 0 1).texts
    ¬ SpannedLacking flipParser .task d 0 1 ∧ r = docOf ["a", "b"] ∧
    (toggle flipParser .task r 0 1).texts = docOf ["- [ ] a", "- [ ] b"] ∧
    hasKindAt flipParser .task d 0 = false ∧
    convertAt .correct flipParser .task (turnDoc d r 0) 0 = some (bytes "- [ ] a") := by
  decide +kernel

theorem sat_looks_up_needs_prose :
    (lineAt recordedParser (docOf ["---", "- a"]) 1).parsedItem = true ∧
    (lineAt recordedParser (docOf ["---", "- a", "---"]) 1).parsedItem = false ∧
    (lineAt recordedParser (docOf ["---", "- a"]) 1).block = .prose ∧
    (lineAt recordedParser (docOf ["---", "- a", "---"]) 1).block = .verbatim ∧
    (docOf ["---", "- a"]).take 2 = (docOf ["---", "- a", "---"]).take 2 := by
  decide +kernel

theorem sat_setext_like :
    setextLike (bytes "===") = true ∧ setextLike (bytes "  ===") = true ∧
    setextLike (bytes "-") = true ∧ setextLike (bytes "  - ") = true ∧
    setextLike (bytes ">   - ") = true ∧ setextLike (bytes "> > ---\t") = true ∧
    setextLike (bytes "  *") = false ∧ setextLike (bytes "- a") = false ∧
    setextLike (bytes "=-") = false ∧ setextLike (bytes "> ") = false ∧ setextLike [] = false ∧
    blankAfterQuote (bytes "> ") = true ∧ blankAfterQuote (bytes "\ta") = false := by
  decide +kernel

theorem sat_setext_skip :
    SetextSkip recordedParser .bullet (docOf ["  - [ ] ", "a", "  ==="]) 1 2 1 ∧
    SetextSkip recordedParser .task (docOf ["  - ", "a", "  - "]) 0 2 1 ∧
    SetextSkip recordedParser .task (docOf ["  - ", "<span x>", "  - "]) 0 2 1 ∧
    SetextSkip recordedParser .task (docOf ["- ", "  - "]) 0 1 0 ∧
    SetextSkip recordedParser .task (docOf ["- ", "  ==="]) 0 1 0 ∧
    SetextSkip recordedParser .task (docOf ["- ", "  *", "  - "]) 0 1 0 ∧
    SetextSkip recordedParser .task (docOf ["> - ", "a", ">   - "]) 0 1 0 ∧
    SetextSkip recordedParser .task (docOf ["> - ", "\ta", ">   - "]) 0 2 0 ∧
    SetextSkip recordedParser .task (docOf ["> - ", "a", "  ===", ">   - "]) 0 3 0 ∧
    ¬ SetextSkip recordedParser .task (docOf ["> - ", "a", "  ===", ">   - "]) 0 3 2 ∧
    ¬ SetextSkip recordedParser .task (docOf ["> - ", "a", "  ===", ">   - "]) 0 3 1 ∧
    SetextSkip recordedParser .task (docOf ["> - ", "a", "b", ">   - "]) 0 2 0 ∧
    (∀ i, i < 3 → ¬ SetextSkip recordedParser .task (docOf ["  - ", "> a", "  - "]) 0 2 i) ∧
    convertAt .correct recordedParser .task (docOf ["- ", "  ==="]) 0 = none ∧
    convertAt .correct recordedParser .task (docOf ["- ", "  - [ ] ==="]) 0 = some (bytes "- [ ] ") := by
  decide +kernel

def setsAgainOnlyBelowSetextOn (P : Parser) (k : Kind) (doc : List Bytes) (lo hi : Nat) : Bool :=
  let r := (toggle P k doc lo hi).texts
  !decide (SpannedLacking P k doc lo hi) || (List.range doc.length).all fun i =>
    !decide (lo ≤ i ∧ i ≤ hi ∧ r[i]? = doc[i]? ∧
      convertAt .correct P k r i ≠ convertAt .correct P k (turnDoc r doc i) i) || belowSetext doc r i

def pinnedSecondPresses : List (Kind × List String × Nat × Nat) :=
  [(.bullet, ["  - [ ] ", "a", "  ==="], 1, 2), (.task, ["  - ", "a", "  - "], 0, 2),
    (.task, ["  - ", "<span x>", "  - "], 0, 2), (.task, ["- ", "  - "], 0, 1),
    (.task, ["- ", "  ==="], 0, 1), (.task, ["- ", "  *", "  - "], 0, 1),
    (.task, ["> - ", "a", ">   - "], 0, 1), (.task, ["> - ", "\ta", ">   - "], 0, 2),
    (.task, ["> - ", "a", "  ===", ">   - "], 0, 3), (.task, ["> - ", "a", "b", ">   - "], 0, 2),
    (.task, ["  - ", "> a", "  - "], 0, 2), (.task, ["foo", "    > a"], 0, 1)]

theorem bounded_sets_again_only_below_setext_on_pinned :
    pinnedSecondPresses.all (fun (k, ls, lo, hi) =>
      setsAgainOnlyBelowSetextOn recordedParser k (docOf ls) lo hi) = true := by
  decide +kernel

theorem sat_second_press_in_scope :
    let P := recordedParser
    let doc := docOf ["  - ", "> a", "  - "]
    let r := (toggle P .task doc 0 2).texts
    SpannedLacking P .task doc 0 2 ∧ ¬ SpannedLacking P .task r 0 2 ∧
    (∀ i (h : i < doc.length),
      (toggle P .task r 0 2).texts[i]? = some
        (if 0 ≤ i ∧ i ≤ 2 then
          (if r[i]? = some doc[i] then stripAt .correct P .task r i
          else strippedLine (lineAt P (turnDoc r doc i) i))
        else doc[i])) := by
  decide +kernel

theorem sat_strip_changes_block :
    let P := recordedParser
    (lineAt P (docOf ["a", "- "]) 0).block = .heading ∧
    ¬ Restores .task (lineAt P (docOf ["- [ ] a", "- "]) 0) (lineAt P (docOf ["a", "- "]) 0) ∧
    (lineAt P (docOf ["> a", "- "]) 0).quoteLen = 2 ∧
    ¬ Restores .task (lineAt P (docOf ["- [ ] > a", "- "]) 0) (lineAt P (docOf ["> a", "- "]) 0) ∧
    (lineAt P (docOf ["```", "- "]) 0).block = .verbatim ∧
    ¬ Restores .task (lineAt P (docOf ["- [ ] ```", "- "]) 0) (lineAt P (docOf ["```", "- "]) 0) ∧
    (lineAt P (docOf ["[x] a", "- "]) 0).block = .heading ∧
    ¬ Restores .task (lineAt P (docOf ["- [ ] [x] a", "- "]) 0) (lineAt P (docOf ["[x] a", "- "]) 0) ∧
    ¬ SpannedLacking P .task (docOf ["- [ ] a", "- "]) 0 0 ∧
    hasKindAt P .task (docOf ["- [ ] a", "- "]) 0 = true := by
  decide +kernel

def staticQuoteShiftParser : Parser := fun doc i =>
  let t := doc.getD i []
  { text := t, parsedItem := looksListed t, quoteLen := if t == bytes "- [ ] a" then 1 else 0 }

theorem sat_static_quote_shift_parser_reads_prefix : ReadsPrefix staticQuoteShiftParser := by
  intro d e i h
  simp only [lineAt, staticQuoteShiftParser, getD_of_take_eq h]

theorem sat_quote_guard_static_witness :
    let P := staticQuoteShiftParser
    let doc := docOf ["b", "a"]
    SpannedLacking P .task doc 0 1 ∧ (toggle P .task doc 0 1).texts = docOf ["- [ ] b", "a"] ∧
    (lineAt P (docOf ["- [ ] b", "- [ ] a"]) 1).block = .prose ∧
    (lineAt P (docOf ["- [ ] b", "- [ ] a"]) 1).parsedItem = true ∧
    ¬ KeepsReading (lineAt P (docOf ["- [ ] b", "a"]) 1) (lineAt P (docOf ["- [ ] b", "- [ ] a"]) 1) ∧
    (toggleWith { guardKeepsQuote := false } P .task doc 0 1).texts = docOf ["- [ ] b", "- [ ] a"] := by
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
    (toggleLines .task synthUnconvertiblePlain 1 1).texts = synthUnconvertiblePlain.map Line.text ∧
    (toggleLines .bullet synthUnconvertibleSplitTask 0 1).texts = synthUnconvertibleSplitTask.map Line.text := by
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
