import AnthologyParse.Inline

namespace AnthologyParse.Inline

def isEmphasisKind : InlineKind → Bool
  | .emphasis => true
  | .strong => true
  | _ => false

def isAtomicKind : InlineKind → Bool
  | .code => true
  | .math => true
  | .autolink => true
  | .html => true
  | .tag => true
  | .taskToken => true
  | .priority => true
  | _ => false

def spansWellNested (a b : Span) : Bool :=
  a.stop ≤ b.start ||
  b.stop ≤ a.start ||
  (a.start ≤ b.start && b.stop ≤ a.stop) ||
  (b.start ≤ a.start && a.stop ≤ b.stop)

def inlineLe (a b : InlineSpan) : Bool :=
  a.span.start < b.span.start ||
  (a.span.start == b.span.start && b.span.stop ≤ a.span.stop)

def inlinesSorted : List InlineSpan → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => inlineLe a b && inlinesSorted (b :: rest)

def InlineSpansInBounds (p : EmphasisPolicy) : Prop :=
  ∀ (tokens : Bool) (chars : List Char) (x : InlineSpan),
    x ∈ scanInlinesWith p tokens chars →
    x.span.start < x.span.stop ∧
    x.span.stop ≤ chars.length ∧
    x.span.start ≤ x.content.start ∧
    x.content.start ≤ x.content.stop ∧
    x.content.stop ≤ x.span.stop

def EmphasisNonEmptyAndDelimiterWidth (p : EmphasisPolicy) : Prop :=
  ∀ (tokens : Bool) (chars : List Char) (x : InlineSpan),
    x ∈ scanInlinesWith p tokens chars →
    (x.kind = .emphasis →
      x.span.start + 1 = x.content.start ∧
      x.content.start < x.content.stop ∧
      x.content.stop + 1 = x.span.stop ∧
      (x.marker = some .star ∨ x.marker = some .underscore)) ∧
    (x.kind = .strong →
      x.span.start + 2 = x.content.start ∧
      x.content.start < x.content.stop ∧
      x.content.stop + 2 = x.span.stop ∧
      (x.marker = some .star ∨ x.marker = some .underscore))

def InlineSpansWellNested (p : EmphasisPolicy) : Prop :=
  ∀ (tokens : Bool) (chars : List Char) (x y : InlineSpan),
    x ∈ scanInlinesWith p tokens chars →
    y ∈ scanInlinesWith p tokens chars →
    spansWellNested x.span y.span = true ∧
    (isEmphasisKind x.kind = true →
      x.span.start < y.span.start →
      y.span.stop < x.span.stop →
      x.content.start ≤ y.span.start ∧ y.span.stop ≤ x.content.stop)

def InlineSpansSorted (p : EmphasisPolicy) : Prop :=
  ∀ (tokens : Bool) (chars : List Char),
    inlinesSorted (scanInlinesWith p tokens chars) = true

def StarFlankingRule (p : EmphasisPolicy) : Prop :=
  ∀ (before after : Option Char),
    canOpenWith p .star before after = leftFlanking before after ∧
    canCloseWith p .star before after = rightFlanking before after

def UnderscoreIntrawordRule (p : EmphasisPolicy) : Prop :=
  ∀ (before after : Option Char),
    canOpenWith p .underscore before after =
      (leftFlanking before after && (!rightFlanking before after || optPunct before)) ∧
    canCloseWith p .underscore before after =
      (rightFlanking before after && (!leftFlanking before after || optPunct after))

def RuleOfThree (p : EmphasisPolicy) : Prop :=
  ∀ (opener closer : DelimRun),
    (opener.canClose = true ∨ closer.canOpen = true) →
    (opener.origLen + closer.origLen) % 3 = 0 →
    (opener.origLen % 3 ≠ 0 ∨ closer.origLen % 3 ≠ 0) →
    ruleOfThreeAllowsWith p opener closer = false

def StrongBeforeEmphasis (p : EmphasisPolicy) : Prop :=
  ∀ (dch : DelimChar) (opener closer : DelimRun),
    (dch = .star ∨ dch = .underscore) →
    opener.ch = dch →
    closer.ch = dch →
    opener.canOpen = true →
    closer.canClose = true →
    opener.len ≥ 2 →
    closer.len ≥ 2 →
    opener.start + opener.len < closer.start →
    ruleOfThreeAllowsWith p opener closer = true →
    ∃ rest,
      (processEmphasisWith p [opener, closer]).2 =
        { kind := .strong
          span := ⟨opener.start + opener.len - 2, closer.start + 2⟩
          content := ⟨opener.start + opener.len, closer.start⟩
          marker := some dch } :: rest

def AtomicPrecedence (p : EmphasisPolicy) : Prop :=
  ∀ (tokens : Bool) (chars : List Char) (a e : InlineSpan),
    a ∈ scanInlinesWith p tokens chars →
    e ∈ scanInlinesWith p tokens chars →
    isAtomicKind a.kind = true →
    isEmphasisKind e.kind = true →
    ¬ (a.span.start < e.span.start ∧ e.span.start < a.span.stop) ∧
    ¬ (a.span.start < e.span.stop ∧ e.span.stop < a.span.stop) ∧
    ¬ (a.span.start ≤ e.span.start ∧ e.span.stop ≤ a.span.stop)

def EscapePrecedence (p : EmphasisPolicy) : Prop :=
  ∀ (tokens : Bool) (dch : DelimChar) (w : List Char),
    (dch = .star ∨ dch = .underscore) →
    w ≠ [] →
    (∀ c ∈ w, isAsciiAlnum c = true) →
    ∀ x ∈ scanInlinesWith p tokens (['\\', dch.toChar] ++ w ++ [dch.toChar]),
      isEmphasisKind x.kind = false

def LinkLabelScoping (p : EmphasisPolicy) : Prop :=
  ∀ (tokens : Bool) (chars : List Char) (l e : InlineSpan),
    l ∈ scanInlinesWith p tokens chars →
    e ∈ scanInlinesWith p tokens chars →
    l.kind = .link →
    isEmphasisKind e.kind = true →
    e.span.start < l.content.stop →
    l.content.start < e.span.stop →
    (l.content.start ≤ e.span.start ∧ e.span.stop ≤ l.content.stop) ∨
    (e.span.start < l.span.start ∧ l.span.stop < e.span.stop)

def NoStrikethrough (p : EmphasisPolicy) : Prop :=
  ∀ (tokens : Bool) (chars : List Char) (x : InlineSpan),
    x ∈ scanInlinesWith p tokens chars →
    x.marker ≠ some .tilde

def IncrementalShiftAgreement (p : EmphasisPolicy) : Prop :=
  ∀ (tokens : Bool) (base : Nat) (chars : List Char),
    scanInlinesAtWith p tokens base chars =
      (scanInlinesWith p tokens chars).map (shiftInline base)

end AnthologyParse.Inline
