import AnthologyVim.EmphasisWordExamples


namespace AnthologyVim.Examples

def keepsDelimiters : EmphasisWordPolicy := { source := .ignored }
def splitsUnderscores : EmphasisWordPolicy := { source := .everyUnderscore }
def pairsUnderscores : EmphasisWordPolicy := { source := .pairedUnderscores }
def outermostOnly : EmphasisWordPolicy := { nestedSpansCount := false }
def eatsContentStart : EmphasisWordPolicy := { contentStartIsDelimiter := true }
def masksAsSpace : EmphasisWordPolicy := { maskFacts := { firstSpace := true } }
def lineRelative : EmphasisWordPolicy := { absoluteOffsets := false }
def masksByIndex : EmphasisWordPolicy := { masksByClusterIndex := true }
def skipsBoundary : EmphasisWordPolicy := { checksBoundary := false }

theorem refute_emphasis_click_run (p : EmphasisWordPolicy) (sc : Scenario) (at_ k h : Nat)
    (lb : LineBounds) (cl : ClassedLine) (c : WordClass) (r : ByteRange)
    (hwf : sc.buf.toBuffer.wf = true)
    (hb : sc.buf.toBuffer.isGraphemeBoundary at_ = true)
    (hl : sc.buf.toBuffer.lineOf at_ = k)
    (hlb : sc.buf.toBuffer.lineBounds[k]? = some lb)
    (hcl : sc.buf.lines[k]? = some cl)
    (hc : (emphasisClasses sc.spans lb.start cl)[h]? = some c)
    (hk : ClickCluster (cl.clusters.map (·.1)) (emphasisClasses sc.spans lb.start cl).length
      lb.start at_ h)
    (hr : sc.wordWith p at_ = some r)
    (key : ∀ s, s < (emphasisClasses sc.spans lb.start cl).length + 1 →
      ∀ e, e < (emphasisClasses sc.spans lb.start cl).length + 1 →
      ¬ (s < e ∧
        r = ⟨lb.start + widthBefore (cl.clusters.map (·.1)) s,
          lb.start + widthBefore (cl.clusters.map (·.1)) e⟩ ∧
        (emphasisClasses sc.spans lb.start cl)[s]? = some c ∧
        (emphasisClasses sc.spans lb.start cl)[e - 1]? = some c ∧
        (s = 0 ∨ (emphasisClasses sc.spans lb.start cl)[s - 1]? ≠ some c) ∧
        (emphasisClasses sc.spans lb.start cl)[e]? ≠ some c)) :
    ¬ EmphasisWordIsClickRun p := by
  intro H
  obtain ⟨s, e, hres, hs, he, hel, hu, hleft, hright⟩ :=
    (H sc.buf sc.spans (underscoresOf sc.lines) at_ k lb cl hwf hb hl hlb hcl).2.2 h c hc hk
  have hr' : sc.buf.emphasisWordAtWith p sc.spans (underscoresOf sc.lines) at_ = some r := hr
  rw [hr'] at hres
  injection hres with hres
  refine key s (by omega) e (by omega) ⟨by omega, hres, hu s (Nat.le_refl s) (by omega),
    hu (e - 1) (by omega) (by omega), ?_, hright⟩
  rcases Nat.eq_zero_or_pos s with h0 | hpos
  · exact Or.inl h0
  · exact Or.inr (hleft (s - 1) (by omega))

set_option synthInstance.maxSize 4096 in
theorem keeps_delimiters_breaks_click_run : ¬ EmphasisWordIsClickRun keepsDelimiters :=
  refute_emphasis_click_run _ italic 1 0 1 ⟨0, 8, 8⟩ (charLine "_italic_" 0) .word ⟨0, 8⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl (by decide)) (by decide) (by decide)

set_option synthInstance.maxSize 4096 in
theorem splits_underscores_breaks_click_run : ¬ EmphasisWordIsClickRun splitsUnderscores :=
  refute_emphasis_click_run _ snake 0 0 0 ⟨0, 10, 10⟩ (charLine "snake_case" 0) .word ⟨0, 5⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl (by decide)) (by decide) (by decide)

theorem splits_underscores_breaks_without_spans :
    ¬ EmphasisWordWithoutSpansIsWordAt splitsUnderscores := by
  intro h
  have := h snake.buf (underscoresOf snake.lines) 0
  revert this
  decide

set_option synthInstance.maxSize 4096 in
theorem pairs_underscores_breaks_click_run : ¬ EmphasisWordIsClickRun pairsUnderscores :=
  refute_emphasis_click_run _ snakeInside 1 0 1 ⟨0, 12, 12⟩ (charLine "_snake_case_" 0) .word
    ⟨1, 6⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl (by decide)) (by decide) (by decide)

theorem pairs_underscores_breaks_without_spans :
    ¬ EmphasisWordWithoutSpansIsWordAt pairsUnderscores := by
  intro h
  have := h fooBarBaz.buf (underscoresOf fooBarBaz.lines) 0
  revert this
  decide

set_option synthInstance.maxSize 4096 in
theorem outermost_only_breaks_click_run : ¬ EmphasisWordIsClickRun outermostOnly :=
  refute_emphasis_click_run _ both 3 0 3 ⟨0, 10, 10⟩ (charLine "___both___" 0) .word ⟨1, 9⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl (by decide)) (by decide) (by decide)

set_option synthInstance.maxSize 4096 in
theorem eats_content_start_breaks_click_run : ¬ EmphasisWordIsClickRun eatsContentStart :=
  refute_emphasis_click_run _ italic 3 0 3 ⟨0, 8, 8⟩ (charLine "_italic_" 0) .word ⟨2, 7⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl (by decide)) (by decide) (by decide)

set_option synthInstance.maxSize 4096 in
theorem masks_as_space_breaks_click_run : ¬ EmphasisWordIsClickRun masksAsSpace :=
  refute_emphasis_click_run _ italicDot 7 0 7 ⟨0, 9, 9⟩ (charLine "_italic_." 0) .other ⟨7, 8⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl (by decide)) (by decide) (by decide)

set_option synthInstance.maxSize 4096 in
theorem line_relative_breaks_click_run : ¬ EmphasisWordIsClickRun lineRelative :=
  refute_emphasis_click_run _ secondLine 3 1 1 ⟨2, 5, 5⟩ (charLine "_b_" 0) .word ⟨2, 4⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl (by decide)) (by decide) (by decide)

set_option synthInstance.maxSize 4096 in
theorem masks_by_index_breaks_click_run : ¬ EmphasisWordIsClickRun masksByIndex :=
  refute_emphasis_click_run _ accentItalic 1 0 1 ⟨0, 4, 4⟩ (charLine "_é_" 0) .word ⟨1, 4⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl (by decide)) (by decide) (by decide)

theorem skips_boundary_breaks_rejects_non_boundary :
    ¬ EmphasisWordRejectsNonBoundary skipsBoundary := by
  intro h
  have := h accentItalic.buf accentItalic.spans (underscoresOf accentItalic.lines) 2 (by decide)
  revert this
  decide

theorem sat_emphasis_word_rejects_non_boundary :
    accentItalic.buf.toBuffer.isGraphemeBoundary 2 = false ∧
    combiningItalic.buf.toBuffer.isGraphemeBoundary 3 = false := by
  decide

def emptyLineBuf : Scenario := ⟨["a", ""], []⟩

theorem sat_emphasis_word_is_click_run :
    secondLine.buf.toBuffer.wf = true ∧
    secondLine.buf.toBuffer.isGraphemeBoundary 3 = true ∧
    secondLine.buf.toBuffer.lineOf 3 = 1 ∧
    secondLine.buf.toBuffer.lineBounds[1]? = some ⟨2, 5, 5⟩ ∧
    secondLine.buf.lines[1]? = some (charLine "_b_" 0) ∧
    (charLine "_b_" 0).clusters.map (·.2.wordClass) = [.word, .word, .word] ∧
    emphasisClasses secondLine.spans 2 (charLine "_b_" 0) = [.other, .word, .other] ∧
    ClickCluster ((charLine "_b_" 0).clusters.map (·.1)) 3 2 3 1 ∧
    italic.buf.toBuffer.isGraphemeBoundary 8 = true ∧
    ClickCluster ((charLine "_italic_" 0).clusters.map (·.1)) 8 0 8 7 ∧
    emptyLineBuf.buf.toBuffer.wf = true ∧
    emptyLineBuf.buf.toBuffer.isGraphemeBoundary 2 = true ∧
    emptyLineBuf.buf.toBuffer.lineOf 2 = 1 ∧
    emptyLineBuf.buf.toBuffer.lineBounds[1]? = some ⟨2, 2, 2⟩ ∧
    emptyLineBuf.buf.lines[1]? = some (charLine "" 0) ∧
    emphasisClasses [] 2 (charLine "" 0) = [] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    Or.inl (by decide), by decide, Or.inr ⟨by decide, by decide⟩, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

def Scenario.offsets (sc : Scenario) : List Nat :=
  List.range (sc.buf.toBuffer.len + 1)

def Scenario.specWord (sc : Scenario) (at_ : Nat) : Option ByteRange :=
  let buf := sc.buf.toBuffer
  if !buf.isGraphemeBoundary at_ then none
  else
    let k := buf.lineOf at_
    match buf.lineBounds[k]?, sc.buf.lines[k]? with
    | some lb, some cl =>
      let ws := cl.clusters.map (·.1)
      let cls := emphasisClasses sc.spans lb.start cl
      let hits := (List.range cls.length).filter fun h =>
        lb.start + widthBefore ws h == at_ ||
          (h + 1 == cls.length && at_ == lb.start + widthBefore ws cls.length)
      match hits.head?.bind fun h => cls[h]?.map (h, ·), cls with
      | _, [] => some ⟨at_, at_⟩
      | none, _ => none
      | some (h, c), _ =>
        let s := h - ((cls.take h).reverse.takeWhile (· == c)).length
        let e := h + ((cls.drop h).takeWhile (· == c)).length
        some ⟨lb.start + widthBefore ws s, lb.start + widthBefore ws e⟩
    | _, _ => none

def allScenarios : List Scenario :=
  [italic, bold, both, twoWords, snake, fooBarBaz, snakeInside, dunderInit, italicDot, parenX,
    linkLabel, heading, quote, taskLine, secondLine, acrossLines, codeSpan, unclosed, starItalic,
    starOverUnderscore, aSnake, codeInit, accentItalic, smileyItalic, accentPrefix, accentThenItalic,
    combiningItalic, combiningUnderscore, emptyLineBuf]

def wrongPolicies : List EmphasisWordPolicy :=
  [keepsDelimiters, splitsUnderscores, pairsUnderscores, outermostOnly, eatsContentStart,
    masksAsSpace, lineRelative, masksByIndex, skipsBoundary]

#guard allScenarios.all fun sc => sc.offsets.all fun o => sc.word o == sc.specWord o

#guard allScenarios.all fun sc => sc.offsets.all fun o => sc.wordWith .correct o == sc.word o

#guard allScenarios.all fun sc => sc.offsets.all fun o =>
  sc.buf.emphasisWordAt [] o == sc.buf.wordAt o

#guard wrongPolicies.all fun p => allScenarios.any fun sc => sc.offsets.any fun o =>
  sc.wordWith p o != sc.specWord o

def failingScenarios (p : EmphasisWordPolicy) : List (List String) :=
  (allScenarios.filter fun sc => sc.offsets.any fun o => sc.wordWith p o != sc.specWord o).map
    (·.lines)

def linesOf (scs : List Scenario) : List (List String) := scs.map (·.lines)

#guard failingScenarios keepsDelimiters = linesOf [italic, bold, both, twoWords, snakeInside,
  dunderInit, italicDot, parenX, linkLabel, heading, quote, taskLine, secondLine, acrossLines,
  starOverUnderscore, aSnake, accentItalic, accentThenItalic, combiningItalic, combiningUnderscore]

#guard failingScenarios splitsUnderscores = linesOf [snake, fooBarBaz, snakeInside, codeSpan,
  unclosed, aSnake, codeInit, accentPrefix]

#guard failingScenarios pairsUnderscores = linesOf [fooBarBaz, snakeInside, codeSpan, codeInit,
  accentPrefix]

#guard failingScenarios outermostOnly = linesOf [both, starOverUnderscore]

#guard failingScenarios eatsContentStart = linesOf [italic, bold, both, twoWords, snakeInside,
  dunderInit, italicDot, parenX, linkLabel, heading, quote, taskLine, secondLine, acrossLines,
  starItalic, starOverUnderscore, aSnake, accentItalic, smileyItalic, accentThenItalic,
  combiningItalic]

#guard failingScenarios masksAsSpace = linesOf [italicDot, parenX, linkLabel, heading, quote,
  taskLine, aSnake, accentThenItalic]

#guard failingScenarios lineRelative = linesOf [secondLine, acrossLines]

#guard failingScenarios masksByIndex = linesOf [accentItalic, accentThenItalic, combiningItalic,
  combiningUnderscore]

#guard failingScenarios skipsBoundary = linesOf [accentItalic, smileyItalic, accentPrefix,
  accentThenItalic, combiningItalic, combiningUnderscore]

end AnthologyVim.Examples
