import AnthologyParse.Inline

namespace AnthologyParse.Inline

def isAtomicKind : InlineKind → Bool
  | .code => true
  | .math => true
  | .autolink => true
  | .emailAutolink => true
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
    ruleOfThreeAllowsWith p opener closer = true ↔
      ¬ ((opener.canClose = true ∨ closer.canOpen = true) ∧
        (opener.origLen + closer.origLen) % 3 = 0 ∧
        (opener.origLen % 3 ≠ 0 ∨ closer.origLen % 3 ≠ 0))

def StrongBeforeEmphasis (p : EmphasisPolicy) : Prop :=
  ∀ (dch : DelimChar) (opener closer : DelimRun),
    (dch = .star ∨ dch = .underscore) →
    opener.ch = dch →
    closer.ch = dch →
    opener.canOpen = true →
    opener.tail = false →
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

def delimByte (x : InlineSpan) (k : Nat) : Prop :=
  (x.span.start ≤ k ∧ k < x.content.start) ∨ (x.content.stop ≤ k ∧ k < x.span.stop)

def DelimiterFidelity (p : EmphasisPolicy) : Prop :=
  ∀ (tokens : Bool) (chars : List Char) (x : InlineSpan),
    x ∈ scanInlinesWith p tokens chars →
    isEmphasisKind x.kind = true →
    ∃ m, x.marker = some m ∧ ∀ k, delimByte x k → chars[k]? = some m.toChar

def backslashesBeforeFuel (chars : List Char) : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | fuel + 1, j + 1 =>
    if chars[j]? == some '\\' then backslashesBeforeFuel chars fuel j + 1 else 0

def escapedAt (chars : List Char) (j : Nat) : Bool :=
  backslashesBeforeFuel chars j j % 2 == 1

def runStartFuel (chars : List Char) (c : Char) : Nat → Nat → Nat
  | 0, k => k
  | _, 0 => 0
  | fuel + 1, k + 1 =>
    if chars[k]? == some c && !escapedAt chars k then runStartFuel chars c fuel k else k + 1

def runStart (chars : List Char) (c : Char) (k : Nat) : Nat :=
  runStartFuel chars c k k

def runEnd (chars : List Char) (c : Char) (k : Nat) : Nat :=
  k + runLen chars k c

def charBefore (chars : List Char) (k : Nat) : Option Char :=
  if k == 0 then none else chars[k - 1]?

def openerRunFlanks (chars : List Char) (m : DelimChar) (k : Nat) : Bool :=
  let s := runStart chars m.toChar k
  let e := runEnd chars m.toChar k
  canOpenWith .correct m (charBefore chars s) chars[e]?

def closerRunFlanks (chars : List Char) (m : DelimChar) (k : Nat) : Bool :=
  let s := runStart chars m.toChar k
  let e := runEnd chars m.toChar k
  canCloseWith .correct m (charBefore chars s) chars[e]?

def FlankingSoundness (p : EmphasisPolicy) : Prop :=
  ∀ (tokens : Bool) (chars : List Char) (x : InlineSpan) (m : DelimChar),
    x ∈ scanInlinesWith p tokens chars →
    isEmphasisKind x.kind = true →
    x.marker = some m →
    openerRunFlanks chars m x.span.start = true ∧
    closerRunFlanks chars m x.content.stop = true

def ruleOfThreeHolds (chars : List Char) (m : DelimChar) (o c : Nat) : Bool :=
  let os := runStart chars m.toChar o
  let oe := runEnd chars m.toChar o
  let cs := runStart chars m.toChar c
  let ce := runEnd chars m.toChar c
  let openerCloses := canCloseWith .correct m (charBefore chars os) chars[oe]?
  let closerOpens := canOpenWith .correct m (charBefore chars cs) chars[ce]?
  !(openerCloses || closerOpens) ||
    ((oe - os) + (ce - cs)) % 3 != 0 ||
    ((oe - os) % 3 == 0 && (ce - cs) % 3 == 0)

def RuleOfThreeOnOutput (p : EmphasisPolicy) : Prop :=
  ∀ (tokens : Bool) (chars : List Char) (x : InlineSpan) (m : DelimChar),
    x ∈ scanInlinesWith p tokens chars →
    isEmphasisKind x.kind = true →
    x.marker = some m →
    ruleOfThreeHolds chars m x.span.start x.content.stop = true

def PlainWord (w : List Char) : Prop :=
  w ≠ [] ∧ ∀ c ∈ w, isAsciiAlnum c = true

def PlainText (t : List Char) : Prop :=
  ∀ c ∈ t, isAsciiAlnum c = true ∨ c = ' '

def emSpan (k : InlineKind) (m : DelimChar) (a b w : Nat) : InlineSpan :=
  { kind := k, span := ⟨a, b⟩, content := ⟨a + w, b - w⟩, marker := some m }

def ParametricCompleteness (p : EmphasisPolicy) : Prop :=
  ∀ (tokens : Bool) (d : DelimChar) (u v w : List Char),
    (d = .star ∨ d = .underscore) →
    PlainWord u → PlainWord v → PlainWord w →
    scanInlinesWith p tokens ([d.toChar] ++ w ++ [d.toChar]) =
      [emSpan .emphasis d 0 (w.length + 2) 1] ∧
    scanInlinesWith p tokens ([d.toChar, d.toChar] ++ w ++ [d.toChar, d.toChar]) =
      [emSpan .strong d 0 (w.length + 4) 2] ∧
    scanInlinesWith p tokens ([d.toChar, d.toChar, d.toChar] ++ w ++ [d.toChar, d.toChar, d.toChar]) =
      [emSpan .emphasis d 0 (w.length + 6) 1, emSpan .strong d 1 (w.length + 5) 2] ∧
    scanInlinesWith p tokens (['*'] ++ u ++ [' ', '*'] ++ v ++ ['*']) =
      [emSpan .emphasis .star (u.length + 2) (u.length + v.length + 4) 1] ∧
    scanInlinesWith p tokens (u ++ ['_'] ++ v ++ ['_'] ++ w) = [] ∧
    scanInlinesWith p tokens (u ++ ['*'] ++ v ++ ['*'] ++ w) =
      [emSpan .emphasis .star u.length (u.length + v.length + 2) 1]

def EscapesBothWays (p : EmphasisPolicy) : Prop :=
  ∀ (tokens : Bool) (d : DelimChar) (pre w : List Char),
    (d = .star ∨ d = .underscore) →
    PlainText pre → PlainWord w →
    (∀ x ∈ scanInlinesWith p tokens (pre ++ [d.toChar] ++ w ++ ['\\', d.toChar]),
      isEmphasisKind x.kind = false) ∧
    scanInlinesWith p tokens (pre ++ ['\\', '\\', d.toChar] ++ w ++ [d.toChar]) =
      [emSpan .emphasis d (pre.length + 2) (pre.length + w.length + 4) 1]

def LinkDestinationOpaque (p : EmphasisPolicy) : Prop :=
  ∀ (tokens : Bool) (chars : List Char) (l e : InlineSpan),
    l ∈ scanInlinesWith p tokens chars →
    e ∈ scanInlinesWith p tokens chars →
    l.kind = .link →
    isEmphasisKind e.kind = true →
    ∀ k, delimByte e k → ¬ (l.content.stop ≤ k ∧ k < l.span.stop)

def tagSpan (a b : Nat) : InlineSpan :=
  { kind := .tag, span := ⟨a, b⟩, content := ⟨a + 1, b⟩, marker := none }

def TagTrailingUnderscore (p : EmphasisPolicy) : Prop :=
  scanInlinesWith p true ['_', 's', 'e', 'e', ' ', '#', 'f', 'o', 'o', '_'] =
    [emSpan .emphasis .underscore 0 10 1, tagSpan 5 9] ∧
  scanInlinesWith p true ['#', '_', '_', 'i', 'n', 'i', 't', '_', '_'] =
    [tagSpan 0 9] ∧
  scanInlinesWith p true ['_', 'a', '_', ' ', '#', '_', '_', 'i', 'n', 'i', 't', '_', '_'] =
    [emSpan .emphasis .underscore 0 3 1, tagSpan 4 13] ∧
  scanInlinesWith p true ['_', 'a', '_', ' ', '#', 'f', 'o', 'o', '_'] =
    [emSpan .emphasis .underscore 0 3 1, tagSpan 4 9] ∧
  scanInlinesWith p true ['_', '_', 's', 'e', 'e', ' ', '#', 'f', 'o', 'o', '_', '_'] =
    [emSpan .strong .underscore 0 12 2, tagSpan 6 10] ∧
  scanInlinesWith p true ['*', 's', 'e', 'e', ' ', '#', 'f', 'o', 'o', '_', '*'] =
    [emSpan .emphasis .star 0 11 1, tagSpan 5 10] ∧
  scanInlinesWith p true ['*', '_', 'a', '*', ' ', '#', 'f', 'o', 'o', '_'] =
    [emSpan .emphasis .star 0 4 1, tagSpan 5 10]

def TagTrailingSound (p : EmphasisPolicy) : Prop :=
  ∀ (tokens : Bool) (chars : List Char) (t : InlineSpan),
    t ∈ scanInlinesWith p tokens chars →
    (t.kind = .tag ∨ t.kind = .priority) →
    chars[t.span.stop]? = some '_' →
    (scanInlinesWith p tokens chars).any (fun e =>
      isEmphasisKind e.kind && e.marker == some .underscore && e.content.stop == t.span.stop) = true

def emailSpan (a b : Nat) : InlineSpan :=
  { kind := .emailAutolink, span := ⟨a, b⟩, content := ⟨a + 1, b - 1⟩, marker := none }

def EmailAutolinkRecognised (p : EmphasisPolicy) : Prop :=
  ∀ (tokens : Bool) (u : List Char), PlainWord u →
    scanInlinesWith p tokens (['<'] ++ u ++ ['@', 'b', '.', 'c', '>']) =
      [emailSpan 0 (u.length + 6)]

def EmailAutolinkExamples (p : EmphasisPolicy) : Prop :=
  scanInlinesWith p true ['*', 'a', ' ', '<', 'b', '*', '@', 'c', '.', 'd', 'e', '>'] =
    [emailSpan 3 12] ∧
  scanInlinesWith p true ['<', 'f', 'o', 'o', '@', 'b', 'a', 'r', '.', 'e', 'x', 'a', 'm', 'p',
    'l', 'e', '.', 'c', 'o', 'm', '>'] = [emailSpan 0 21] ∧
  scanInlinesWith p true ['<', 'a', '.', 'b', '!', '#', '$', '%', '&', '\'', '*', '+', '/', '=',
    '?', '^', '_', '`', '{', '|', '}', '~', '-', '@', 'c', '-', 'd', '.', 'e', '>'] =
    [emailSpan 0 30] ∧
  scanInlinesWith p true ['*', '<', 'a', '@', 'b', '.', 'c', '>', '*'] =
    [emSpan .emphasis .star 0 9 1, emailSpan 1 8] ∧
  scanInlinesWith p true ['<', 'a', '@', 'b', '.', '>'] = [] ∧
  scanInlinesWith p true ['<', 'a', '@', '-', 'b', '.', 'c', '>'] = [] ∧
  scanInlinesWith p true ['<', 'h', 'h', ':', 'a', '@', 'b', '.', 'c', '>'] =
    [{ kind := .autolink, span := ⟨0, 10⟩, content := ⟨1, 9⟩, marker := none }]

def linkSpan (a b : Nat) : InlineSpan :=
  { kind := .link, span := ⟨a, b⟩, content := ⟨1, 2⟩, marker := none }

def BareDestinationAsciiSpace (p : EmphasisPolicy) : Prop :=
  ∀ (tokens : Bool) (u v : List Char), PlainWord u → PlainWord v →
    scanInlinesWith p tokens (['[', 'a', ']', '('] ++ u ++ ['\u00A0'] ++ v ++ [')']) =
      [linkSpan 0 (u.length + v.length + 6)] ∧
    linkTarget p (['[', 'a', ']', '('] ++ u ++ ['\u00A0'] ++ v ++ [')']) 3 =
      some (⟨4, u.length + v.length + 5⟩, u.length + v.length + 5)

def LinkDestinationExamples (p : EmphasisPolicy) : Prop :=
  scanInlinesWith p true ['[', 'a', ']', '(', 'b', '\u00A0', 'c', ')'] = [linkSpan 0 8] ∧
  linkTarget p ['[', 'a', ']', '(', 'b', '\u00A0', 'c', ')'] 3 = some (⟨4, 7⟩, 7) ∧
  scanInlinesWith p true ['[', 'a', ']', '(', '\u00A0', 'b', ')'] = [linkSpan 0 7] ∧
  linkTarget p ['[', 'a', ']', '(', '\u00A0', 'b', ')'] 3 = some (⟨4, 6⟩, 6) ∧
  scanInlinesWith p true ['[', 'a', ']', '(', '<', 'b', '\u00A0', 'c', '>', ')'] = [linkSpan 0 10] ∧
  linkTarget p ['[', 'a', ']', '(', '<', 'b', '\u00A0', 'c', '>', ')'] 3 = some (⟨5, 8⟩, 9) ∧
  scanInlinesWith p true ['[', 'a', ']', '(', '<', 'b', '>', '\u00A0', '"', 't', '"', ')'] =
    [{ kind := .html, span := ⟨4, 7⟩, content := ⟨4, 7⟩, marker := none }] ∧
  scanInlinesWith p true ['[', 'a', ']', '(', 'b', '\t', 'c', ')'] = []

def TokensInsideEmphasis (p : EmphasisPolicy) : Prop :=
  scanInlinesWith p true ['*', '#', 't', 'a', 'g', '*'] =
    [emSpan .emphasis .star 0 6 1, tagSpan 1 5] ∧
  scanInlinesWith p true ['*', '*', '!', 'h', 'i', 'g', 'h', '*', '*'] =
    [emSpan .strong .star 0 9 2,
     { kind := .priority, span := ⟨2, 7⟩, content := ⟨2, 7⟩, marker := none }] ∧
  scanInlinesWith p true ['_', '@', 'd', 'u', 'e', '(', 'x', ')', '_'] =
    [emSpan .emphasis .underscore 0 9 1,
     { kind := .taskToken, span := ⟨1, 8⟩, content := ⟨6, 7⟩, marker := none }] ∧
  scanInlinesWith p true ['a', '*', '#', 'b', '*'] = []

end AnthologyParse.Inline
