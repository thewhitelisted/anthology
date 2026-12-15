import AnthologyTaskLine.Recorded

namespace AnthologyTaskLine

def looksListed (t : Bytes) : Bool := (classify t).kind?.isSome

def prose (t : Bytes) : Line := { text := t, parsedItem := looksListed t }

def unparsed (t : String) : Line := { text := bytes t }

def quoted (q t : String) : Line :=
  { text := bytes (q ++ t), quoteLen := (bytes q).length, parsedItem := looksListed (bytes t) }

def quotedIn (outer inner t : String) : Line :=
  { text := bytes (outer ++ inner ++ t), quoteLen := (bytes (outer ++ inner)).length
    quoteOuterLen := (bytes outer).length, parsedItem := looksListed (bytes t) }

def nested (t parent : String) : Line :=
  { text := bytes t, parentIndent := some (bytes parent), parsedItem := looksListed (bytes t) }

def nestedIn (q t parent : String) : Line := { quoted q t with parentIndent := some (bytes parent) }

def expandTabs : Nat → Bytes → Bytes
  | _, [] => []
  | col, b :: rest =>
    if b == tab then List.replicate (4 - col % 4) space ++ expandTabs (col + (4 - col % 4)) rest
    else b :: expandTabs (col + 1) rest

def width (bs : Bytes) : Nat := (expandTabs 0 bs).length

def eligible (k : Kind) (l : Line) : Bool := eligibleAt (staticParser [l]) k [l.text] 0

def pressLineWith (p : Policy) (k : Kind) (l : Line) : Bytes :=
  (toggleLinesWith p k [l] 0 0).texts.headD []

def pressOnceWith (p : Policy) (k : Kind) (t : Bytes) : Bytes := pressLineWith p k (prose t)

def strippedLine (l : Line) : Bytes := l.quote ++ stripped (classify l.content)

def turnDoc (done rest : List Bytes) (i : Nat) : List Bytes := done.take i ++ rest.drop i

def boxSafe (k : Kind) (s : Shape) : Prop := k = .bullet → startsWithBox s.body = false

instance (k : Kind) (s : Shape) : Decidable (boxSafe k s) := by
  unfold boxSafe
  infer_instance

def PlainRoundTrip (p : Policy) : Prop :=
  ∀ k t i b, classify t = .plain i b → boxSafe k (classify t) →
    pressOnceWith p k (pressOnceWith p k t) = t

def ToggleTwiceStrips (p : Policy) : Prop :=
  ∀ k t, (classify t).isEligible = true → lacks k (classify t) = true → boxSafe k (classify t) →
    pressOnceWith p k (pressOnceWith p k t) = stripped (classify t)

def DocumentedExamples (p : Policy) : Prop :=
  pressOnceWith p .task (bytes "foo") = bytes "- [ ] foo" ∧
  pressOnceWith p .task (bytes "- foo") = bytes "- [ ] foo" ∧
  pressOnceWith p .task (bytes "- [ ] foo") = bytes "foo" ∧
  pressOnceWith p .task (bytes "- [X] foo") = bytes "foo" ∧
  pressOnceWith p .bullet (bytes "foo") = bytes "- foo" ∧
  pressOnceWith p .bullet (bytes "- [x] foo") = bytes "- foo" ∧
  pressOnceWith p .bullet (bytes "- foo") = bytes "foo" ∧
  pressOnceWith p .task (bytes "  * foo") = bytes "  * [ ] foo" ∧
  pressOnceWith p .task (bytes "    + [x] foo") = bytes "    foo" ∧
  pressOnceWith p .bullet (bytes "\t+ [-] foo") = bytes "\t+ foo" ∧
  pressOnceWith p .bullet (bytes "  * foo") = bytes "  foo" ∧
  pressOnceWith p .task (bytes "-") = bytes "- [ ] " ∧
  pressOnceWith p .task (bytes "1. foo") = bytes "1. foo" ∧
  pressOnceWith p .task (bytes "   ") = bytes "   " ∧
  pressOnceWith p .bullet (bytes "- 1. foo") = bytes "1. foo" ∧
  pressOnceWith p .bullet (bytes "- - foo") = bytes "- foo" ∧
  pressOnceWith p .task (bytes "-   foo") = bytes "- [ ] foo" ∧
  pressOnceWith p .bullet (bytes "*  [x]  foo") = bytes "* foo" ∧
  pressOnceWith p .task (bytes "-\tfoo") = bytes "- [ ] foo" ∧
  pressOnceWith p .bullet (bytes "[ ] foo") = bytes "- [ ] foo" ∧
  pressLineWith p .task (quoted "> " "foo") = bytes "> - [ ] foo" ∧
  pressLineWith p .task (quoted "> " "- [ ] foo") = bytes "> foo" ∧
  pressLineWith p .bullet (quoted "> > " "foo") = bytes "> > - foo" ∧
  pressLineWith p .task { text := bytes "# foo", block := .heading } = bytes "# foo" ∧
  pressLineWith p .task { text := bytes "- - -", block := .rule } = bytes "- - -" ∧
  pressLineWith p .bullet { text := bytes "    foo", block := .verbatim } = bytes "    foo" ∧
  pressLineWith p .task { text := bytes "title: x", block := .verbatim } = bytes "title: x" ∧
  pressLineWith p .bullet { text := bytes "title: x", block := .verbatim } = bytes "title: x" ∧
  pressLineWith p .task { text := bytes "<div>", block := .verbatim } = bytes "<div>" ∧
  pressLineWith p .bullet { text := bytes "<div>", block := .verbatim } = bytes "<div>" ∧
  pressLineWith p .task { text := bytes "$$", block := .verbatim } = bytes "$$" ∧
  pressLineWith p .bullet { text := bytes "$$", block := .verbatim } = bytes "$$" ∧
  pressLineWith p .task { text := bytes "x^2 + y^2", block := .verbatim } = bytes "x^2 + y^2" ∧
  pressLineWith p .bullet { text := bytes "x^2 + y^2", block := .verbatim } = bytes "x^2 + y^2" ∧
  pressLineWith p .task { text := bytes "[x]: url", block := .verbatim } = bytes "[x]: url" ∧
  pressLineWith p .bullet { text := bytes "[x]: url", block := .verbatim } = bytes "[x]: url"

def SetKindShape (p : Policy) : Prop :=
  ∀ k t, (classify t).isEligible = true → lacks k (classify t) = true → boxSafe k (classify t) →
    let s := classify t
    let s' := classify (pressOnceWith p k t)
    s'.kind? = some k ∧
    s'.indent = s.indent ∧
    s'.body = s.body ∧
    s'.marker? = some (s.marker?.getD dash) ∧
    s'.sep? = some [space] ∧
    (k = .task → s'.box? = some openBox ∧ s'.gap? = some [space])

def StripExact (p : Policy) : Prop :=
  ∀ k t, (classify t).kind? = some k → pressOnceWith p k t = stripped (classify t)

def QuotePrefixKept (p : Policy) : Prop :=
  ∀ k l, eligible k l = true →
    pressLineWith p k l = l.quote ++ pressOnceWith p k l.content

def IneligibleUntouched (p : Policy) : Prop :=
  ∀ P k doc lo hi i (h : i < doc.length),
    let r := (toggleWith p P k doc lo hi).texts
    eligibleAt P k (if spannedLacking .correct P k lo hi doc then turnDoc r doc i else doc) i = false →
      r[i]? = some doc[i]

def OnlySpannedChange (p : Policy) : Prop :=
  ∀ P k doc lo hi,
    (toggleWith p P k doc lo hi).texts.length = doc.length ∧
    ∀ i (h : i < doc.length), (i < lo ∨ hi < i) →
      (toggleWith p P k doc lo hi).texts[i]? = some doc[i]

def SpannedLacking (P : Parser) (k : Kind) (doc : List Bytes) (lo hi : Nat) : Prop :=
  ∃ i, i < doc.length ∧ lo ≤ i ∧ i ≤ hi ∧ (convertAt .correct P k doc i).isSome = true

instance (P : Parser) (k : Kind) (doc : List Bytes) (lo hi : Nat) :
    Decidable (SpannedLacking P k doc lo hi) :=
  decidable_of_iff
    ((List.range doc.length).any fun i => decide (lo ≤ i ∧ i ≤ hi) && (convertAt .correct P k doc i).isSome)
    (by simp [SpannedLacking, List.any_eq_true, and_assoc])

def SelectionAlignment (p : Policy) : Prop :=
  ∀ P k doc lo hi,
    let r := (toggleWith p P k doc lo hi).texts
    (SpannedLacking P k doc lo hi →
      ∀ i (h : i < doc.length), lo ≤ i → i ≤ hi →
        r[i]? = some ((convertAt .correct P k (turnDoc r doc i) i).getD doc[i])) ∧
    (¬ SpannedLacking P k doc lo hi →
      ∀ i (h : i < doc.length), lo ≤ i → i ≤ hi → hasKindAt P k doc i = true →
        r[i]? = some (strippedLine (lineAt P doc i)))

def ItemVerdictLooksUp (P : Parser) : Prop :=
  ∀ d e i, d.take (i + 1) = e.take (i + 1) → (lineAt P d i).block = .prose →
    (lineAt P e i).block = .prose → (lineAt P d i).parsedItem = (lineAt P e i).parsedItem

def AcceptedConversionKeepsAbove (P : Parser) : Prop :=
  ∀ k d j c, convertAt .correct P k d j = some c → ∀ i, i < j → lineAt P (d.set j c) i = lineAt P d i

def KeepsReading (before after : Line) : Prop := keepsReading before after = true

instance (before after : Line) : Decidable (KeepsReading before after) := by
  unfold KeepsReading
  infer_instance

def quoteOrWs (b : UInt8) : Bool := isWs b || b == quoteMark

def setextLike (t : Bytes) : Bool :=
  match t.dropWhile quoteOrWs with
  | [] => false
  | h :: rest => (h == 61 || h == dash) && (rest.dropWhile (· == h)).all isWs

def blankAfterQuote (t : Bytes) : Bool := t.all quoteOrWs

def belowSetext (doc r : List Bytes) (i : Nat) : Bool :=
  (List.range doc.length).any fun j => decide (i < j) && setextLike (doc.getD j []) &&
    ((List.range (j + 1)).all fun m => decide (m < i) || !blankAfterQuote (doc.getD m [])) &&
    ((List.range (j + 1)).any fun m => decide (i < m) && r.getD m [] != doc.getD m [])

def SetextSkip (P : Parser) (k : Kind) (doc : List Bytes) (lo hi i : Nat) : Prop :=
  let r := (toggle P k doc lo hi).texts
  lo ≤ i ∧ i ≤ hi ∧ i < doc.length ∧ r[i]? = doc[i]? ∧
    convertAt .correct P k r i ≠ convertAt .correct P k (turnDoc r doc i) i ∧
    belowSetext doc r i = true

instance (P : Parser) (k : Kind) (doc : List Bytes) (lo hi i : Nat) :
    Decidable (SetextSkip P k doc lo hi i) := by
  unfold SetextSkip
  infer_instance

def SetsAgainOnlyBelowSetext (P : Parser) : Prop :=
  ∀ k doc lo hi i, SpannedLacking P k doc lo hi → lo ≤ i → i ≤ hi → i < doc.length →
    let r := (toggle P k doc lo hi).texts
    r[i]? = doc[i]? → convertAt .correct P k r i ≠ convertAt .correct P k (turnDoc r doc i) i →
    belowSetext doc r i = true

def SecondPressStrips (p : Policy) : Prop :=
  ∀ P, ItemVerdictLooksUp P → AcceptedConversionKeepsAbove P → SetsAgainOnlyBelowSetext P →
  ∀ k doc lo hi, SpannedLacking P k doc lo hi →
    let r := (toggle P k doc lo hi).texts
    (∀ i (h : i < doc.length), lo ≤ i → i ≤ hi →
      boxSafe k (classify (lineAt P (turnDoc r doc i) i).content)) →
    (∀ i, ¬ SetextSkip P k doc lo hi i) →
    ¬ SpannedLacking P k r lo hi ∧
    ∀ i (h : i < doc.length),
      (toggleWith p P k (toggleWith p P k doc lo hi).texts lo hi).texts[i]? = some
        (if lo ≤ i ∧ i ≤ hi then
          (if r[i]? = some doc[i] then stripAt .correct P k r i
          else strippedLine (lineAt P (turnDoc r doc i) i))
        else doc[i])

def Shape.isPlain : Shape → Bool
  | .plain .. => true
  | _ => false

def Restores (k : Kind) (orig strippedReading : Line) : Prop :=
  strippedReading.block = .prose ∧ strippedReading.quoteLen = orig.quoteLen ∧
  (classify strippedReading.content).isPlain = true ∧
  orig.text = orig.quote ++ setKindWith .correct k strippedReading.content
    (classify strippedReading.content)

instance (k : Kind) (orig strippedReading : Line) : Decidable (Restores k orig strippedReading) := by
  unfold Restores
  infer_instance

def StripThenSetRestores (p : Policy) : Prop :=
  ∀ P, ItemVerdictLooksUp P →
  ∀ k doc lo hi, ¬ SpannedLacking P k doc lo hi →
    let stripped := (toggle P k doc lo hi).texts
    (∀ i, i < doc.length → lo ≤ i → i ≤ hi →
      if hasKindAt P k doc i then
        Restores k (lineAt P doc i) (lineAt P (turnDoc doc stripped i) i) ∧
        KeepsReading (lineAt P (turnDoc doc stripped i) i) (lineAt P (turnDoc doc stripped (i + 1)) i)
      else convertAt .correct P k (turnDoc doc stripped i) i = none) →
    (toggleWith p P k (toggleWith p P k doc lo hi).texts lo hi).texts = doc

def ConvertedLinesAreProseItems (p : Policy) : Prop :=
  ∀ P, AcceptedConversionKeepsAbove P →
  ∀ k doc lo hi, SpannedLacking P k doc lo hi →
    let r := (toggleWith p P k doc lo hi).texts
    ∀ i (h : i < doc.length), r[i]? ≠ some doc[i] →
      (lineAt P r i).parsedItem = true ∧ KeepsReading (lineAt P (turnDoc r doc i) i) (lineAt P r i)

def NoOpIffNothingEligible (p : Policy) : Prop :=
  ∀ P k doc lo hi,
    (toggleWith p P k doc lo hi).texts = doc ↔
      ∀ i, i < doc.length → lo ≤ i → i ≤ hi → eligibleAt P k doc i = false

def UndoSteps (p : Policy) : Prop :=
  ∀ P k doc lo hi,
    let r := toggleWith p P k doc lo hi
    r.undoSteps = if r.texts = doc then 0 else 1

def ContinueSplit (p : Policy) : Prop :=
  ∀ l c, l.block = .prose → l.parsedItem = true → l.quoteLen ≤ c → c ≤ l.text.length →
    (∀ i m sep box gap body, classify l.content = .task i m sep box gap body → body ≠ [] →
      l.text.length - body.length ≤ c →
      continueWith p l c =
        { lines := [l.text.take c, l.quote ++ taskPrefix i m ++ (l.text.drop c).dropWhile isWs]
          caretLine := 1
          caretCol := (l.quote ++ taskPrefix i m).length }) ∧
    (∀ i m sep body, classify l.content = .bullet i m sep body → body ≠ [] →
      l.text.length - body.length ≤ c →
      continueWith p l c =
        { lines := [l.text.take c, l.quote ++ bulletPrefix i m ++ (l.text.drop c).dropWhile isWs]
          caretLine := 1
          caretCol := (l.quote ++ bulletPrefix i m).length })

def ContinueBeforeText (p : Policy) : Prop :=
  ∀ l c, l.block = .prose → l.parsedItem = true → l.quoteLen ≤ c → (classify l.content).kind?.isSome = true →
    c < l.text.length - (classify l.content).body.length →
    continueWith p l c = { lines := [l.quote, l.text], caretLine := 1, caretCol := c }

def ContinueOutdent (p : Policy) : Prop :=
  ∀ l c parent, l.block = .prose → l.parsedItem = true → (classify l.content).kind?.isSome = true →
    (classify l.content).body = [] → l.text.length ≤ c → l.parentIndent = some parent →
    let line := l.quote ++ parent ++ l.content.drop (classify l.content).indent.length
    continueWith p l c = { lines := [line], caretLine := 0, caretCol := line.length }

def ContinueExit (p : Policy) : Prop :=
  ∀ l c, l.block = .prose → l.parsedItem = true → (classify l.content).kind?.isSome = true →
    (classify l.content).body = [] → l.text.length ≤ c → l.parentIndent = none →
    continueWith p l c = { lines := [l.quote], caretLine := 0, caretCol := l.quote.length }

def ContinueQuoteExit (p : Policy) : Prop :=
  ∀ l c, wellFormed l = true → l.block = .prose → 0 < l.quoteLen →
    (classify l.content).isBlank = true → l.quoteLen ≤ c →
    (l.text.take l.quoteOuterLen).length < l.quote.length ∧
    continueWith p l c =
      { lines := [l.text.take l.quoteOuterLen], caretLine := 0
        caretCol := (l.text.take l.quoteOuterLen).length }

def ContinueQuotedBlock (p : Policy) : Prop :=
  ∀ l c, l.block ≠ .prose → 0 < l.quoteLen → l.quoteLen ≤ c →
    continueWith p l c =
      { lines := [l.text.take c, l.quote ++ l.text.drop c], caretLine := 1
        caretCol := l.quote.length }

def quotedTextSplit (l : Line) (c : Nat) : ReturnResult :=
  if ((l.text.take c).drop l.quoteLen).all isWs then
    { lines := [l.quote, l.text], caretLine := 1, caretCol := c }
  else
    { lines := [l.text.take c, l.quote ++ (l.text.drop c).dropWhile isWs], caretLine := 1
      caretCol := l.quote.length }

def ContinueQuoteText (p : Policy) : Prop :=
  ∀ l c, l.block = .prose → 0 < l.quoteLen → (classify l.content).kind? = none →
    (classify l.content).isBlank = false → l.quoteLen ≤ c →
    continueWith p l c = quotedTextSplit l c

def ContinueQuoteBeforeText (p : Policy) : Prop :=
  ∀ l c, c < l.quoteLen →
    (quoteMark ∈ l.text.take c → (l.block ≠ .prose ∨ (classify l.content).isBlank = false) →
      continueWith p l c = { lines := [l.quote, l.text], caretLine := 1, caretCol := c }) ∧
    ((quoteMark ∉ l.text.take c ∨ (l.block = .prose ∧ (classify l.content).isBlank = true)) →
      continueWith p l c = { lines := [[], l.text], caretLine := 1, caretCol := c })

def ContinuePlainElsewhere (p : Policy) : Prop :=
  ∀ l c, l.quoteLen = 0 → (l.block ≠ .prose ∨ (classify l.content).kind? = none) →
    continueWith p l c = { lines := [l.text.take c, l.text.drop c], caretLine := 1, caretCol := 0 }

def ContinueUnparsedMarker (p : Policy) : Prop :=
  ∀ l c, l.block = .prose → l.quoteLen = 0 → (classify l.content).kind?.isSome = true →
    l.parsedItem = false →
    continueWith p l c = { lines := [l.text.take c, l.text.drop c], caretLine := 1, caretCol := 0 }

def ContinueQuotedUnparsedMarker (p : Policy) : Prop :=
  ∀ l c, l.block = .prose → 0 < l.quoteLen → (classify l.content).kind?.isSome = true →
    l.parsedItem = false → l.quoteLen ≤ c →
    continueWith p l c = quotedTextSplit l c

def unparsedIn (q t : String) : Line := { quoted q t with parsedItem := false }

def unconverted (t : String) : Line := { unparsed t with convertsToItem := false }

def lazyStar : List Line := [unparsed "foo", unparsed "* "]

def lazyDash : List Line := [unparsed "foo", unparsed "    - bar"]

def synthUnconvertibleSplitTask : List Line := [unparsed "+ ", unconverted "  [x] a"]

def synthUnconvertiblePlain : List Line := [unparsed "foo", unconverted "    bar"]

def DisagreementExamples (p : Policy) : Prop :=
  toggleLinesWith p .task lazyStar 1 1 = { texts := [bytes "foo", bytes "* "], undoSteps := 0, caret := (0, 0) } ∧
  toggleLinesWith p .bullet lazyStar 1 1 = { texts := [bytes "foo", bytes "* "], undoSteps := 0, caret := (0, 0) } ∧
  (toggleLinesWith p .task lazyStar 0 1).texts = [bytes "- [ ] foo", bytes "* "] ∧
  toggleLinesWith p .task lazyDash 1 1 =
    { texts := [bytes "foo", bytes "    - bar"], undoSteps := 0, caret := (0, 0) } ∧
  toggleLinesWith p .bullet lazyDash 1 1 =
    { texts := [bytes "foo", bytes "    - bar"], undoSteps := 0, caret := (0, 0) } ∧
  toggleLinesWith p .task synthUnconvertibleSplitTask 0 0 = { texts := [bytes "+ ", bytes "  [x] a"], undoSteps := 0, caret := (0, 0) } ∧
  toggleLinesWith p .bullet synthUnconvertibleSplitTask 0 0 =
    { texts := [bytes "+ ", bytes "  [x] a"], undoSteps := 0, caret := (0, 0) } ∧
  continueWith p (unparsed "* ") 2 = { lines := [bytes "* ", []], caretLine := 1, caretCol := 0 } ∧
  continueWith p (unparsed "* ") 0 = { lines := [[], bytes "* "], caretLine := 1, caretCol := 0 } ∧
  continueWith p (unparsed "    - bar") 9 =
    { lines := [bytes "    - bar", []], caretLine := 1, caretCol := 0 } ∧
  continueWith p (unparsed "    - bar") 7 =
    { lines := [bytes "    - b", bytes "ar"], caretLine := 1, caretCol := 0 } ∧
  continueWith p (unparsed "    - bar") 5 =
    { lines := [bytes "    -", bytes " bar"], caretLine := 1, caretCol := 0 } ∧
  continueWith p (unparsed "+ ") 2 = { lines := [bytes "+ ", []], caretLine := 1, caretCol := 0 } ∧
  continueWith p { unparsed "* " with parsedItem := true } 2 =
    { lines := [[]], caretLine := 0, caretCol := 0 } ∧
  continueWith p { unparsed "    - bar" with parsedItem := true } 9 =
    { lines := [bytes "    - bar", bytes "    - "], caretLine := 1, caretCol := 6 } ∧
  (toggleLinesWith p .task [{ unparsed "* " with parsedItem := true }] 0 0).texts = [bytes "* [ ] "] ∧
  toggleLinesWith p .task synthUnconvertibleSplitTask 1 1 = { texts := [bytes "+ ", bytes "  [x] a"], undoSteps := 0, caret := (0, 0) } ∧
  toggleLinesWith p .bullet synthUnconvertibleSplitTask 1 1 =
    { texts := [bytes "+ ", bytes "  [x] a"], undoSteps := 0, caret := (0, 0) } ∧
  toggleLinesWith p .task synthUnconvertiblePlain 1 1 = { texts := [bytes "foo", bytes "    bar"], undoSteps := 0, caret := (0, 0) } ∧
  toggleLinesWith p .bullet synthUnconvertiblePlain 1 1 =
    { texts := [bytes "foo", bytes "    bar"], undoSteps := 0, caret := (0, 0) } ∧
  (toggleLinesWith p .task synthUnconvertiblePlain 0 1).texts = [bytes "- [ ] foo", bytes "    bar"] ∧
  (toggleLinesWith p .task [{ unconverted "- [ ] foo" with parsedItem := true }] 0 0).texts = [bytes "foo"] ∧
  toggleLinesWith p .task [unparsedIn "> " "* "] 0 0 = { texts := [bytes "> * "], undoSteps := 0, caret := (0, 0) } ∧
  continueWith p (unparsedIn "> " "* ") 4 =
    { lines := [bytes "> * ", bytes "> "], caretLine := 1, caretCol := 2 } ∧
  continueWith p (unparsedIn "> " "    - bar") 11 =
    { lines := [bytes ">     - bar", bytes "> "], caretLine := 1, caretCol := 2 } ∧
  continueWith p (unparsedIn "> " "    - bar") 9 =
    { lines := [bytes ">     - b", bytes "> ar"], caretLine := 1, caretCol := 2 } ∧
  continueWith p (unparsedIn "> " "    - bar") 0 =
    { lines := [[], bytes ">     - bar"], caretLine := 1, caretCol := 0 } ∧
  continueWith p { quotedIn "> " "> " "+ " with parsedItem := false } 6 =
    { lines := [bytes "> > + ", bytes "> > "], caretLine := 1, caretCol := 4 } ∧
  continueWith p (unparsedIn "> " "    - bar") 2 =
    { lines := [bytes "> ", bytes ">     - bar"], caretLine := 1, caretCol := 2 } ∧
  continueWith p (unparsedIn "> " "    - bar") 4 =
    { lines := [bytes "> ", bytes ">     - bar"], caretLine := 1, caretCol := 4 } ∧
  continueWith p (unparsedIn "> " "    - bar") 6 =
    { lines := [bytes "> ", bytes ">     - bar"], caretLine := 1, caretCol := 6 } ∧
  continueWith p (unparsedIn "> > " "  * ") 5 =
    { lines := [bytes "> > ", bytes "> >   * "], caretLine := 1, caretCol := 5 }

def docOf (ls : List String) : List Bytes := ls.map bytes

def pressDoc (p : Policy) (k : Kind) (ls : List String) (lo hi : Nat) : List Bytes :=
  (toggleWith p recordedParser k (docOf ls) lo hi).texts

def SequentialExamples (p : Policy) : Prop :=
  pressDoc p .task ["Groceries", "\tMilk", "\tEggs"] 0 2 =
    docOf ["- [ ] Groceries", "\t- [ ] Milk", "\t- [ ] Eggs"] ∧
  pressDoc p .task ["- [ ] Groceries", "\t- [ ] Milk", "\t- [ ] Eggs"] 0 2 =
    docOf ["Groceries", "\tMilk", "\tEggs"] ∧
  pressDoc p .task ["- [ ] a", "\t- [ ] b", "\t\t- [ ] c"] 0 2 = docOf ["a", "\tb", "\t\tc"] ∧
  pressDoc p .task ["a", "\tb", "\t\tc"] 0 2 = docOf ["- [ ] a", "\t- [ ] b", "\t\t- [ ] c"] ∧
  pressDoc p .task ["- [ ] a", "  - [ ] b", "    - [ ] c"] 0 2 = docOf ["a", "  b", "    c"] ∧
  pressDoc p .task ["a", "  b", "    c"] 0 2 = docOf ["- [ ] a", "  - [ ] b", "    - [ ] c"] ∧
  pressDoc p .task ["foo", "    - bar"] 0 1 = docOf ["- [ ] foo", "    - [ ] bar"] ∧
  pressDoc p .bullet ["foo", "    - bar"] 0 1 = docOf ["- foo", "    - bar"] ∧
  pressDoc p .task ["foo", "- bar"] 0 1 = docOf ["- [ ] foo", "- [ ] bar"] ∧
  pressDoc p .task ["# Heading", "bar"] 0 1 = docOf ["# Heading", "- [ ] bar"] ∧
  pressDoc p .task ["foo", "        bar"] 0 1 = docOf ["- [ ] foo", "        bar"] ∧
  pressDoc p .task ["foo", "        - bar"] 0 1 = docOf ["- [ ] foo", "        - bar"] ∧
  pressDoc p .task ["foo", "", "        bar"] 0 2 = docOf ["- [ ] foo", "", "        bar"] ∧
  pressDoc p .bullet ["--", "a"] 0 1 = docOf ["--", "- a"] ∧
  toggleWith p recordedParser .bullet (docOf ["--"]) 0 0 =
    { texts := docOf ["--"], undoSteps := 0, caret := (0, 0) } ∧
  toggleWith p recordedParser .bullet (docOf ["foo", "- [ ] "]) 1 1 =
    { texts := docOf ["foo", "- [ ] "], undoSteps := 0, caret := (0, 0) } ∧
  pressDoc p .bullet ["foo", "- [ ] "] 0 1 = docOf ["- foo", "- "]

def pressTwice (p : Policy) (k : Kind) (ls : List String) (lo hi : Nat) : List Bytes :=
  (toggleWith p recordedParser k (pressDoc p k ls lo hi) lo hi).texts

def OutlineExamples (p : Policy) : Prop :=
  pressDoc p .task ["Groceries", "    Milk", "    Eggs"] 0 2 =
    docOf ["- [ ] Groceries", "    - [ ] Milk", "    - [ ] Eggs"] ∧
  pressTwice p .task ["Groceries", "    Milk", "    Eggs"] 0 2 = docOf ["Groceries", "    Milk", "    Eggs"] ∧
  pressDoc p .bullet ["Groceries", "    Milk", "    Eggs"] 0 2 =
    docOf ["- Groceries", "    - Milk", "    - Eggs"] ∧
  pressTwice p .bullet ["Groceries", "    Milk", "    Eggs"] 0 2 = docOf ["Groceries", "    Milk", "    Eggs"] ∧
  pressDoc p .task ["Groceries", "  Milk", "  Eggs"] 0 2 =
    docOf ["- [ ] Groceries", "  - [ ] Milk", "  - [ ] Eggs"] ∧
  pressTwice p .task ["Groceries", "  Milk", "  Eggs"] 0 2 = docOf ["Groceries", "  Milk", "  Eggs"] ∧
  pressDoc p .bullet ["Groceries", "  Milk", "  Eggs"] 0 2 = docOf ["- Groceries", "  - Milk", "  - Eggs"] ∧
  pressTwice p .bullet ["Groceries", "  Milk", "  Eggs"] 0 2 = docOf ["Groceries", "  Milk", "  Eggs"]

def SecondPressExamples (p : Policy) : Prop :=
  pressDoc p .bullet ["  - [ ] ", "a", "  ==="] 1 2 = docOf ["  - [ ] ", "a", "  - ==="] ∧
  pressTwice p .bullet ["  - [ ] ", "a", "  ==="] 1 2 = docOf ["  - [ ] ", "- a", "  - ==="] ∧
  pressDoc p .task ["  - ", "a", "  - "] 0 2 = docOf ["  - [ ] ", "a", "  - [ ] "] ∧
  pressTwice p .task ["  - ", "a", "  - "] 0 2 = docOf ["  - [ ] ", "- [ ] a", "  - [ ] "] ∧
  pressDoc p .task ["  - ", "<span x>", "  - "] 0 2 = docOf ["  - [ ] ", "<span x>", "  - [ ] "] ∧
  pressTwice p .task ["  - ", "<span x>", "  - "] 0 2 =
    docOf ["  - [ ] ", "- [ ] <span x>", "  - [ ] "] ∧
  pressDoc p .task ["- ", "  - "] 0 1 = docOf ["- ", "  - [ ] "] ∧
  pressTwice p .task ["- ", "  - "] 0 1 = docOf ["- [ ] ", "  - [ ] "] ∧
  pressDoc p .task ["- ", "  ==="] 0 1 = docOf ["- ", "  - [ ] ==="] ∧
  pressTwice p .task ["- ", "  ==="] 0 1 = docOf ["- [ ] ", "  - [ ] ==="] ∧
  pressDoc p .task ["- ", "  *", "  - "] 0 1 = docOf ["- ", "  * [ ] ", "  - "] ∧
  pressTwice p .task ["- ", "  *", "  - "] 0 1 = docOf ["- [ ] ", "  * [ ] ", "  - "] ∧
  pressDoc p .task ["> - ", "a", ">   - "] 0 1 = docOf ["> - ", "- [ ] a", ">   - "] ∧
  pressTwice p .task ["> - ", "a", ">   - "] 0 1 = docOf ["> - [ ] ", "- [ ] a", ">   - "] ∧
  pressDoc p .task ["> - ", "\ta", ">   - "] 0 2 = docOf ["> - ", "\ta", ">   - [ ] "] ∧
  pressTwice p .task ["> - ", "\ta", ">   - "] 0 2 = docOf ["> - [ ] ", "\ta", ">   - [ ] "] ∧
  pressDoc p .task ["> - ", "a", "  ===", ">   - "] 0 3 = docOf ["> - ", "a", "  ===", ">   - [ ] "] ∧
  pressTwice p .task ["> - ", "a", "  ===", ">   - "] 0 3 =
    docOf ["> - [ ] ", "a", "  - [ ] ===", ">   - [ ] "] ∧
  pressDoc p .task ["> - ", "a", "b", ">   - "] 0 2 = docOf ["> - ", "- [ ] a", "- [ ] b", ">   - "] ∧
  pressTwice p .task ["> - ", "a", "b", ">   - "] 0 2 =
    docOf ["> - [ ] ", "- [ ] a", "- [ ] b", ">   - "] ∧
  pressDoc p .task ["  - ", "> a", "  - "] 0 2 = docOf ["  - [ ] ", "> - [ ] a", "  - [ ] "] ∧
  pressTwice p .task ["  - ", "> a", "  - "] 0 2 = docOf ["  ", "> a", "  "]

def StripExamples (p : Policy) : Prop :=
  toggleWith p recordedParser .task (docOf ["- [ ] a", "- "]) 0 0 =
    { texts := docOf ["a", "- "], undoSteps := 1, caret := (0, 0) } ∧
  toggleWith p recordedParser .task (docOf ["a", "- "]) 0 0 =
    { texts := docOf ["a", "- "], undoSteps := 0, caret := (0, 0) } ∧
  pressDoc p .task ["- [ ] > a", "- "] 0 0 = docOf ["> a", "- "] ∧
  pressTwice p .task ["- [ ] > a", "- "] 0 0 = docOf ["> - [ ] a", "- "] ∧
  pressDoc p .task ["- [ ] ```", "- "] 0 0 = docOf ["```", "- "] ∧
  pressTwice p .task ["- [ ] ```", "- "] 0 0 = docOf ["```", "- "] ∧
  pressDoc p .task ["- [ ] [x] a", "- "] 0 0 = docOf ["[x] a", "- "] ∧
  pressTwice p .task ["- [ ] [x] a", "- "] 0 0 = docOf ["[x] a", "- "] ∧
  pressDoc p .bullet ["- a", "- "] 0 1 = docOf ["a", ""] ∧
  pressTwice p .bullet ["- a", "- "] 0 1 = docOf ["- a", ""]

def GuardExamples (p : Policy) : Prop :=
  toggleWith p recordedParser .bullet (docOf ["foo", "<span x>"]) 1 1 =
    { texts := docOf ["foo", "<span x>"], undoSteps := 0, caret := (0, 0) } ∧
  pressDoc p .task ["foo", "<span x>"] 1 1 = docOf ["foo", "- [ ] <span x>"] ∧
  pressDoc p .bullet ["foo", "<span x>"] 0 1 = docOf ["- foo", "<span x>"] ∧
  pressDoc p .bullet ["- foo", "<span x>"] 0 1 = docOf ["foo", "<span x>"] ∧
  toggleWith p recordedParser .task (docOf ["<div>"]) 0 0 =
    { texts := docOf ["<div>"], undoSteps := 0, caret := (0, 0) } ∧
  toggleWith p recordedParser .bullet (docOf ["<div>"]) 0 0 =
    { texts := docOf ["<div>"], undoSteps := 0, caret := (0, 0) } ∧
  toggleWith p recordedParser .bullet (docOf ["- [ ] <div>"]) 0 0 =
    { texts := docOf ["- [ ] <div>"], undoSteps := 0, caret := (0, 0) } ∧
  pressDoc p .task ["- [ ] <div>"] 0 0 = docOf ["<div>"] ∧
  pressDoc p .task ["foo", "", "      bar"] 0 2 = docOf ["- [ ] foo", "", "      bar"] ∧
  pressDoc p .bullet ["foo", "", "      bar"] 0 2 = docOf ["- foo", "", "      bar"] ∧
  toggleWith p recordedParser .task (docOf ["- ", "  ==="]) 0 0 =
    { texts := docOf ["- ", "  ==="], undoSteps := 0, caret := (0, 0) } ∧
  pressDoc p .task ["- ", "  ==="] 0 1 = docOf ["- ", "  - [ ] ==="] ∧
  toggleWith p recordedParser .bullet (docOf ["foo", "- [ ] "]) 1 1 =
    { texts := docOf ["foo", "- [ ] "], undoSteps := 0, caret := (0, 0) } ∧
  pressDoc p .bullet ["foo", "- [ ] "] 0 1 = docOf ["- foo", "- "]

def WellFormedParent (p : Policy) : Prop :=
  ∀ l parent, l.parentIndent = some parent →
    wellFormedWith p l =
      (quoteWellFormed l &&
        decide (width (l.quote ++ parent) < width (l.quote ++ (classify l.content).indent)))

def WellFormedExamples (p : Policy) : Prop :=
  wellFormedWith p (nested "\t- " "  ") = true ∧
  wellFormedWith p (nested " \t- " "  ") = true ∧
  wellFormedWith p (nested "\t\t- " "\t") = true ∧
  wellFormedWith p (nested "        - " "\t") = true ∧
  wellFormedWith p (nested "  - " "\t") = false ∧
  wellFormedWith p (nested "    - " "\t") = false ∧
  wellFormedWith p (nested "\t- " "     ") = false ∧
  wellFormedWith p (nested "\t- " "    ") = false ∧
  wellFormedWith p (nestedIn "> " "\t- " "") = true ∧
  wellFormedWith p (nestedIn "> " "  \t- " "     ") = true ∧
  wellFormedWith p (nestedIn "> " "\t- " "   ") = false

def TabOutdentExamples (p : Policy) : Prop :=
  continueWith p (nested "\t- " "  ") 3 = { lines := [bytes "  - "], caretLine := 0, caretCol := 4 } ∧
  continueWith p (nested "\t- [ ] " "  ") 7 =
    { lines := [bytes "  - [ ] "], caretLine := 0, caretCol := 8 } ∧
  continueWith p (nested "\t\t* " "\t") 4 = { lines := [bytes "\t* "], caretLine := 0, caretCol := 3 } ∧
  continueWith p (nestedIn "> " "\t- " "") 5 = { lines := [bytes "> - "], caretLine := 0, caretCol := 4 }

def ContinueUtf8 (p : Policy) : Prop :=
  ∀ l c, isUtf8 (l.text.take c) = true → isUtf8 (l.text.drop c) = true →
    isUtf8 l.quote = true → isUtf8 l.content = true → isUtf8 (l.text.take l.quoteOuterLen) = true →
    (∀ parent, l.parentIndent = some parent → isUtf8 parent = true) →
    ∀ x ∈ (continueWith p l c).lines, isUtf8 x = true

def ContinueExamples (p : Policy) : Prop :=
  continueWith p (prose (bytes "- [x] foo")) 9 =
    { lines := [bytes "- [x] foo", bytes "- [ ] "], caretLine := 1, caretCol := 6 } ∧
  continueWith p (prose (bytes "  * [-] foo")) 11 =
    { lines := [bytes "  * [-] foo", bytes "  * [ ] "], caretLine := 1, caretCol := 8 } ∧
  continueWith p (prose (bytes "- [ ] buy  milk")) 9 =
    { lines := [bytes "- [ ] buy", bytes "- [ ] milk"], caretLine := 1, caretCol := 6 } ∧
  continueWith p (prose (bytes "- [ ] buy\t milk")) 9 =
    { lines := [bytes "- [ ] buy", bytes "- [ ] milk"], caretLine := 1, caretCol := 6 } ∧
  continueWith p (quoted "> " "- [ ] foo") 11 =
    { lines := [bytes "> - [ ] foo", bytes "> - [ ] "], caretLine := 1, caretCol := 8 } ∧
  continueWith p (quoted "> " "") 2 = { lines := [[]], caretLine := 0, caretCol := 0 } ∧
  continueWith p (quotedIn "> " "> " "") 4 =
    { lines := [bytes "> "], caretLine := 0, caretCol := 2 } ∧
  continueWith p (quotedIn "> " "> " "- ") 6 =
    { lines := [bytes "> > "], caretLine := 0, caretCol := 4 } ∧
  continueWith p (quoted "> " "some text") 11 =
    { lines := [bytes "> some text", bytes "> "], caretLine := 1, caretCol := 2 } ∧
  continueWith p (quoted "> " "some text") 6 =
    { lines := [bytes "> some", bytes "> text"], caretLine := 1, caretCol := 2 } ∧
  continueWith p (quoted "> " "hello  world") 7 =
    { lines := [bytes "> hello", bytes "> world"], caretLine := 1, caretCol := 2 } ∧
  continueWith p (quoted "> " "  foo") 3 =
    { lines := [bytes "> ", bytes ">   foo"], caretLine := 1, caretCol := 3 } ∧
  continueWith p (quoted "> " "  foo") 2 =
    { lines := [bytes "> ", bytes ">   foo"], caretLine := 1, caretCol := 2 } ∧
  continueWith p (quoted "> " "  foo") 5 =
    { lines := [bytes ">   f", bytes "> oo"], caretLine := 1, caretCol := 2 } ∧
  continueWith p (quoted "> " "some text") 0 =
    { lines := [[], bytes "> some text"], caretLine := 1, caretCol := 0 } ∧
  continueWith p (quoted "> " "some text") 1 =
    { lines := [bytes "> ", bytes "> some text"], caretLine := 1, caretCol := 1 } ∧
  continueWith p (quotedIn "> " "> " "a") 3 =
    { lines := [bytes "> > ", bytes "> > a"], caretLine := 1, caretCol := 3 } ∧
  continueWith p { quoted "> " "# foo" with block := .heading } 0 =
    { lines := [[], bytes "> # foo"], caretLine := 1, caretCol := 0 } ∧
  continueWith p { quoted "> " "# foo" with block := .heading } 1 =
    { lines := [bytes "> ", bytes "> # foo"], caretLine := 1, caretCol := 1 } ∧
  continueWith p (quotedIn "> " "> " "") 0 =
    { lines := [[], bytes "> > "], caretLine := 1, caretCol := 0 } ∧
  continueWith p { quoted "> " "" with block := .verbatim } 0 =
    { lines := [[], bytes "> "], caretLine := 1, caretCol := 0 } ∧
  continueWith p { quoted "> " "" with block := .verbatim } 1 =
    { lines := [bytes "> ", bytes "> "], caretLine := 1, caretCol := 1 } ∧
  continueWith p (quoted "> " "foo") 0 =
    { lines := [[], bytes "> foo"], caretLine := 1, caretCol := 0 } ∧
  continueWith p (quotedIn "> " "> " "a") 0 =
    { lines := [[], bytes "> > a"], caretLine := 1, caretCol := 0 } ∧
  continueWith p (quotedIn "> " "> " "a") 2 =
    { lines := [bytes "> > ", bytes "> > a"], caretLine := 1, caretCol := 2 } ∧
  continueWith p (quoted " > " "foo") 1 =
    { lines := [[], bytes " > foo"], caretLine := 1, caretCol := 1 } ∧
  continueWith p (quoted "> " "- [ ] foo") 0 =
    { lines := [[], bytes "> - [ ] foo"], caretLine := 1, caretCol := 0 } ∧
  continueWith p (quoted "> " "") 0 = { lines := [[], bytes "> "], caretLine := 1, caretCol := 0 } ∧
  continueWith p (quoted "> " "- [ ] foo") 2 =
    { lines := [bytes "> ", bytes "> - [ ] foo"], caretLine := 1, caretCol := 2 } ∧
  continueWith p (quotedIn "> " "> " "text") 8 =
    { lines := [bytes "> > text", bytes "> > "], caretLine := 1, caretCol := 4 } ∧
  continueWith p (prose (bytes "\t+ foo")) 4 =
    { lines := [bytes "\t+ f", bytes "\t+ oo"], caretLine := 1, caretCol := 3 } ∧
  continueWith p (prose (bytes "- [ ] foo")) 0 =
    { lines := [[], bytes "- [ ] foo"], caretLine := 1, caretCol := 0 } ∧
  continueWith p (prose (bytes "  - foo")) 1 =
    { lines := [[], bytes "  - foo"], caretLine := 1, caretCol := 1 } ∧
  continueWith p (prose (bytes "- [ ] foo")) 6 =
    { lines := [bytes "- [ ] ", bytes "- [ ] foo"], caretLine := 1, caretCol := 6 } ∧
  continueWith p (prose (bytes "- [ ] ")) 6 = { lines := [[]], caretLine := 0, caretCol := 0 } ∧
  continueWith p (prose (bytes "  - ")) 4 = { lines := [[]], caretLine := 0, caretCol := 0 } ∧
  continueWith p (nested "    - [ ] " "  ") 10 =
    { lines := [bytes "  - [ ] "], caretLine := 0, caretCol := 8 } ∧
  continueWith p (nested "   - " "") 5 = { lines := [bytes "- "], caretLine := 0, caretCol := 2 } ∧
  continueWith p (quoted "> " "- [ ] a") 9 =
    { lines := [bytes "> - [ ] a", bytes "> - [ ] "], caretLine := 1, caretCol := 8 } ∧
  continueWith p (quoted "> " "- [ ] ") 8 =
    { lines := [bytes "> "], caretLine := 0, caretCol := 2 } ∧
  continueWith p (prose (bytes "foo")) 1 =
    { lines := [bytes "f", bytes "oo"], caretLine := 1, caretCol := 0 } ∧
  continueWith p (prose (bytes "1. foo")) 6 =
    { lines := [bytes "1. foo", []], caretLine := 1, caretCol := 0 } ∧
  continueWith p { text := bytes "- [ ] foo", block := .verbatim } 9 =
    { lines := [bytes "- [ ] foo", []], caretLine := 1, caretCol := 0 } ∧
  continueWith p { text := bytes "title: x", block := .verbatim } 8 =
    { lines := [bytes "title: x", []], caretLine := 1, caretCol := 0 } ∧
  continueWith p { text := bytes "<div>", block := .verbatim } 5 =
    { lines := [bytes "<div>", []], caretLine := 1, caretCol := 0 } ∧
  continueWith p (quoted "> " "1. foo") 8 =
    { lines := [bytes "> 1. foo", bytes "> "], caretLine := 1, caretCol := 2 } ∧
  continueWith p { quoted "> " "# foo" with block := .heading } 7 =
    { lines := [bytes "> # foo", bytes "> "], caretLine := 1, caretCol := 2 } ∧
  continueWith p { quoted "> " "```" with block := .verbatim } 5 =
    { lines := [bytes "> ```", bytes "> "], caretLine := 1, caretCol := 2 } ∧
  continueWith p { quoted "> " "  x = 1" with block := .verbatim } 3 =
    { lines := [bytes ">  ", bytes ">  x = 1"], caretLine := 1, caretCol := 2 }

def ToggleCaret (p : Policy) : Prop :=
  ∀ P k doc lo hi line col t0, doc[line]? = some t0 →
    let r := toggleWith p P k doc lo hi (line, col)
    let t := r.texts.getD line []
    let l := lineAt P (if spannedLacking .correct P k lo hi doc then turnDoc r.texts doc line else doc) line
    let start := l.text.length - (classify l.content).body.length
    r.caret.1 = line ∧
    (t = l.text → r.caret.2 = col) ∧
    (t ≠ l.text → start ≤ col → col ≤ l.text.length →
      r.caret.2 + (l.text.length - col) = t.length ∧ t.drop r.caret.2 = l.text.drop col) ∧
    (t ≠ l.text → col < start →
      r.caret.2 = t.length - (classify l.content).body.length ∧
      t.drop r.caret.2 = (classify l.content).body) ∧
    (t ≠ l.text → l.text.length < col → r.caret.2 = col - l.text.length + t.length)

def ToggleCaretExamples (p : Policy) : Prop :=
  (toggleLinesWith p .task [prose (bytes "foo")] 0 0 (0, 1)).caret = (0, 7) ∧
  (toggleLinesWith p .task [prose (bytes "foo")] 0 0 (0, 2)).caret = (0, 8) ∧
  (toggleLinesWith p .task [prose (bytes "- [ ] foo")] 0 0 (0, 2)).caret = (0, 0) ∧
  (toggleLinesWith p .task [prose (bytes "- [ ] ")] 0 0 (0, 6)).caret = (0, 0) ∧
  (toggleLinesWith p .task [prose (bytes "- ")] 0 0 (0, 2)).caret = (0, 6) ∧
  (toggleLinesWith p .task [prose []] 0 0 (0, 0)).caret = (0, 0) ∧
  (toggleLinesWith p .task [prose (bytes "- [ ] foo")] 0 0 (0, 7)).caret = (0, 1) ∧
  (toggleLinesWith p .task [prose (bytes "  - foo")] 0 0 (0, 1)).caret = (0, 8) ∧
  (toggleLinesWith p .bullet [prose (bytes "a"), quoted "> " "- [x] foo"] 0 1 (1, 9)).caret = (1, 5) ∧
  (toggleLinesWith p .task [{ text := bytes "# foo", block := .heading }] 0 0 (0, 3)).caret = (0, 3) ∧
  (toggleLinesWith p .task [quoted "> " "foo"] 0 0 (0, 0)).caret = (0, 8) ∧
  (toggleLinesWith p .task [quoted "> " "foo"] 0 0 (0, 1)).caret = (0, 8) ∧
  (toggleLinesWith p .task [quoted "> " "foo"] 0 0 (0, 3)).caret = (0, 9) ∧
  (toggleLinesWith p .task [quoted "> " "- [ ] foo"] 0 0 (0, 0)).caret = (0, 2) ∧
  (toggleLinesWith p .bullet [quoted "> " "  foo"] 0 0 (0, 3)).caret = (0, 6) ∧
  (toggleLinesWith p .task [prose (bytes "  foo")] 0 0 (0, 0)).caret = (0, 8) ∧
  (toggleLinesWith p .task [prose (bytes "  - [x] foo")] 0 0 (0, 1)).caret = (0, 2) ∧
  (toggleLinesWith p .bullet [prose (bytes "  - [x] foo")] 0 0 (0, 5)).caret = (0, 4) ∧
  (toggleLinesWith p .task [prose (bytes "foo")] 0 0 (0, 5)).caret = (0, 11) ∧
  (toggleLinesWith p .task [prose (bytes "- [ ] foo")] 0 0 (0, 12)).caret = (0, 6) ∧
  (toggleWith p recordedParser .task (docOf ["foo", "    > a"]) 0 1 (1, 0)).caret = (1, 12) ∧
  (toggleWith p recordedParser .task (docOf ["foo", "    > a"]) 0 1 (1, 5)).caret = (1, 12)

end AnthologyTaskLine
