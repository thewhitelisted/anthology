import AnthologyParse.InlineSpec

namespace AnthologyParse.Inline.Examples

def exStarEmph : List Char := ['*', 'a', '*']
def exStarStrong : List Char := ['*', '*', 'a', '*', '*']
def exStarTriple : List Char := ['*', '*', '*', 'a', '*', '*', '*']
def exUnderEmph : List Char := ['_', 'a', '_']
def exUnderStrong : List Char := ['_', '_', 'a', '_', '_']
def exIntrawordStar : List Char := ['a', '*', 'b', '*', 'c']
def exIntrawordUnder : List Char := ['f', 'o', 'o', '_', 'b', 'a', 'r', '_', 'b', 'a', 'z']
def exSpacedStar : List Char := ['*', ' ', 'a', ' ', '*']
def exRuleOfThreeBlock : List Char := ['f', 'o', 'o', '*', '*', '*', 'b', 'a', 'r', '*', '*', 'b', 'a', 'z']
def exEscapedStar : List Char := ['\\', '*', 'a', '*']
def exEscapedUnder : List Char := ['\\', '_', 'a', '_']
def exCodeWithStar : List Char := ['`', '*', 'a', '*', '`']
def exMathWithStar : List Char := ['$', 'a', '*', 'b', '*', 'c', '$']
def exEmphWrappingCode : List Char := ['*', '`', 'a', '`', '*']
def exEmphWrappingMath : List Char := ['*', '$', 'x', '$', '*']
def exLinkWithEmph : List Char := ['[', '*', 'a', '*', ']', '(', 'b', ')']
def exLinkStraddleAttempt : List Char := ['[', '*', 'a', ']', '(', 'b', ')', ' ', 'c', '*']
def exEmphWrappingLink : List Char := ['*', '[', 'a', ']', '(', 'b', ')', '*']
def exNestedCross : List Char := ['*', 'a', ' ', '_', 'b', '*', ' ', 'c', '_']
def exEmptyRun : List Char := ['*', '*']
def exStrikethrough : List Char := ['~', '~', 'a', '~', '~']
def exUnsortedInput : List Char := ['*', 'a', '*', ' ', '*', 'b', '*']
def exTagWithUnderscore : List Char := ['#', 'f', 'o', 'o', '_', 'b', 'a', 'r', '_']
def exEmphTag : List Char := ['*', '#', 't', 'a', 'g', '*']
def exStrongTag : List Char := ['*', '*', '#', 'u', 'r', 'g', 'e', 'n', 't', '*', '*']
def exUnderTag : List Char := ['_', '#', 'n', 'o', 't', 'e', '_']
def exStrongPriority : List Char := ['*', '*', '!', 'h', 'i', 'g', 'h', '*', '*']
def exMidwordStarHash : List Char := ['a', '*', '#', 'b', '*']
def exMidwordHash : List Char := ['f', 'o', 'o', '#', 'b', 'a', 'r']

def sampleOpener3 : DelimRun :=
  { ch := .star, start := 3, len := 3, origLen := 3, canOpen := true, canClose := true }

def sampleCloser2 : DelimRun :=
  { ch := .star, start := 9, len := 2, origLen := 2, canOpen := true, canClose := true }

def sampleStrongOpener : DelimRun :=
  { ch := .star, start := 0, len := 2, origLen := 2, canOpen := true, canClose := false }

def sampleStrongCloser : DelimRun :=
  { ch := .star, start := 3, len := 2, origLen := 2, canOpen := false, canClose := true }

def sampleRuleOfThreeOpener : DelimRun :=
  { ch := .star, start := 3, len := 1, origLen := 1, canOpen := true, canClose := true }

theorem sat_in_bounds :
    ∃ x, x ∈ scanInlines true exStarEmph := by
  refine ⟨{ kind := .emphasis, span := ⟨0, 3⟩, content := ⟨1, 2⟩, marker := some .star }, ?_⟩
  decide

theorem sat_emphasis_and_strong_spans :
    ({ kind := .emphasis, span := ⟨0, 7⟩, content := ⟨1, 6⟩, marker := some .star } ∈
      scanInlines true exStarTriple) ∧
    ({ kind := .strong, span := ⟨1, 6⟩, content := ⟨3, 4⟩, marker := some .star } ∈
      scanInlines true exStarTriple) := by
  decide

theorem sat_well_nested :
    ∃ x y,
      x ∈ scanInlines true exStarTriple ∧
      y ∈ scanInlines true exStarTriple ∧
      isEmphasisKind x.kind = true ∧
      x.span.start < y.span.start ∧
      y.span.stop < x.span.stop := by
  refine ⟨
    { kind := .emphasis, span := ⟨0, 7⟩, content := ⟨1, 6⟩, marker := some .star },
    { kind := .strong, span := ⟨1, 6⟩, content := ⟨3, 4⟩, marker := some .star },
    by decide, by decide, by decide, by decide, by decide⟩

theorem sat_star_flanking :
    leftFlanking (some 'a') (some 'b') = true ∧
    rightFlanking (some 'a') (some 'b') = true ∧
    leftFlanking none (some ' ') = false := by
  decide

theorem sat_underscore_intraword :
    canOpenWith .correct .underscore (some 'o') (some 'b') = false ∧
    canCloseWith .correct .underscore (some 'o') (some 'b') = false ∧
    canOpenWith .correct .underscore none (some 'a') = true ∧
    canCloseWith .correct .underscore (some 'a') none = true ∧
    scanInlines true exIntrawordUnder = [] := by
  decide

theorem sat_rule_of_three :
    (sampleRuleOfThreeOpener.canClose = true ∨ sampleCloser2.canOpen = true) ∧
    (sampleRuleOfThreeOpener.origLen + sampleCloser2.origLen) % 3 = 0 ∧
    (sampleRuleOfThreeOpener.origLen % 3 ≠ 0 ∨ sampleCloser2.origLen % 3 ≠ 0) := by
  decide

theorem sat_strong_before_emphasis :
    (DelimChar.star = .star ∨ DelimChar.star = .underscore) ∧
    sampleStrongOpener.ch = .star ∧
    sampleStrongCloser.ch = .star ∧
    sampleStrongOpener.canOpen = true ∧
    sampleStrongCloser.canClose = true ∧
    sampleStrongOpener.len ≥ 2 ∧
    sampleStrongCloser.len ≥ 2 ∧
    sampleStrongOpener.start + sampleStrongOpener.len < sampleStrongCloser.start ∧
    ruleOfThreeAllowsWith .correct sampleStrongOpener sampleStrongCloser = true := by
  decide

theorem sat_atomic_precedence :
    ∃ a e,
      a ∈ scanInlines true exEmphWrappingCode ∧
      e ∈ scanInlines true exEmphWrappingCode ∧
      isAtomicKind a.kind = true ∧
      isEmphasisKind e.kind = true := by
  refine ⟨
    { kind := .code, span := ⟨1, 4⟩, content := ⟨2, 3⟩, marker := none },
    { kind := .emphasis, span := ⟨0, 5⟩, content := ⟨1, 4⟩, marker := some .star },
    by decide, by decide, by decide, by decide⟩

theorem sat_escape_precedence :
    (DelimChar.star = .star ∨ DelimChar.star = .underscore) ∧
    (['a'] : List Char) ≠ [] ∧
    (∀ c ∈ (['a'] : List Char), isAsciiAlnum c = true) := by
  refine ⟨Or.inl rfl, by decide, ?_⟩
  intro c hc
  simp at hc
  subst hc
  decide

theorem sat_link_label_scoping :
    ∃ l e,
      l ∈ scanInlines true exLinkWithEmph ∧
      e ∈ scanInlines true exLinkWithEmph ∧
      l.kind = .link ∧
      isEmphasisKind e.kind = true ∧
      e.span.start < l.content.stop ∧
      l.content.start < e.span.stop := by
  refine ⟨
    { kind := .link, span := ⟨0, 8⟩, content := ⟨1, 4⟩, marker := none },
    { kind := .emphasis, span := ⟨1, 4⟩, content := ⟨2, 3⟩, marker := some .star },
    by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem sat_no_strikethrough :
    scanInlines true exStrikethrough = [] := by
  decide

theorem sat_incremental_shift :
    scanInlinesAt true 10 exStarEmph =
      [{ kind := .emphasis, span := ⟨10, 13⟩, content := ⟨11, 12⟩, marker := some .star }] := by
  decide

theorem sat_commonmark_smoke :
    scanInlines true exStarEmph =
      [{ kind := .emphasis, span := ⟨0, 3⟩, content := ⟨1, 2⟩, marker := some .star }] ∧
    scanInlines true exStarStrong =
      [{ kind := .strong, span := ⟨0, 5⟩, content := ⟨2, 3⟩, marker := some .star }] ∧
    scanInlines true exUnderEmph =
      [{ kind := .emphasis, span := ⟨0, 3⟩, content := ⟨1, 2⟩, marker := some .underscore }] ∧
    scanInlines true exUnderStrong =
      [{ kind := .strong, span := ⟨0, 5⟩, content := ⟨2, 3⟩, marker := some .underscore }] ∧
    scanInlines true exIntrawordStar =
      [{ kind := .emphasis, span := ⟨1, 4⟩, content := ⟨2, 3⟩, marker := some .star }] ∧
    scanInlines true exSpacedStar = [] ∧
    scanInlines true exCodeWithStar =
      [{ kind := .code, span := ⟨0, 5⟩, content := ⟨1, 4⟩, marker := none }] ∧
    scanInlines true exMathWithStar =
      [{ kind := .math, span := ⟨0, 7⟩, content := ⟨1, 6⟩, marker := none }] ∧
    scanInlines true exEmphWrappingMath =
      [{ kind := .emphasis, span := ⟨0, 5⟩, content := ⟨1, 4⟩, marker := some .star },
       { kind := .math, span := ⟨1, 4⟩, content := ⟨2, 3⟩, marker := none }] ∧
    scanInlines true exLinkStraddleAttempt =
      [{ kind := .link, span := ⟨0, 7⟩, content := ⟨1, 3⟩, marker := none }] ∧
    scanInlines true exEmphWrappingLink =
      [{ kind := .emphasis, span := ⟨0, 8⟩, content := ⟨1, 7⟩, marker := some .star },
       { kind := .link, span := ⟨1, 7⟩, content := ⟨2, 3⟩, marker := none }] ∧
    scanInlines true exNestedCross =
      [{ kind := .emphasis, span := ⟨0, 6⟩, content := ⟨1, 5⟩, marker := some .star }] ∧
    scanInlines true exEmptyRun = [] ∧
    scanInlines true exTagWithUnderscore =
      [{ kind := .tag, span := ⟨0, 9⟩, content := ⟨1, 9⟩, marker := none }] := by
  decide

theorem sat_leading_emphasis_tag_priority :
    scanInlines true exEmphTag =
      [{ kind := .emphasis, span := ⟨0, 6⟩, content := ⟨1, 5⟩, marker := some .star },
       { kind := .tag, span := ⟨1, 5⟩, content := ⟨2, 5⟩, marker := none }] ∧
    scanInlines true exStrongTag =
      [{ kind := .strong, span := ⟨0, 11⟩, content := ⟨2, 9⟩, marker := some .star },
       { kind := .tag, span := ⟨2, 9⟩, content := ⟨3, 9⟩, marker := none }] ∧
    scanInlines true exUnderTag =
      [{ kind := .emphasis, span := ⟨0, 7⟩, content := ⟨1, 6⟩, marker := some .underscore },
       { kind := .tag, span := ⟨1, 6⟩, content := ⟨2, 6⟩, marker := none }] ∧
    scanInlines true exStrongPriority =
      [{ kind := .strong, span := ⟨0, 9⟩, content := ⟨2, 7⟩, marker := some .star },
       { kind := .priority, span := ⟨2, 7⟩, content := ⟨2, 7⟩, marker := none }] ∧
    scanInlines true exMidwordStarHash = [] ∧
    scanInlines true exMidwordHash = [] := by
  decide

end AnthologyParse.Inline.Examples
