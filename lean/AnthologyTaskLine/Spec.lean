import AnthologyTaskLine.Model

namespace AnthologyTaskLine

def bytes (s : String) : Bytes := s.toList.flatMap String.utf8EncodeChar

def prose (t : Bytes) : Line := { text := t, zone := .prose }

def pressOnceWith (p : Policy) (k : Kind) (t : Bytes) : Bytes :=
  (toggleWith p k [prose t] 0 0).texts.headD []

def boxSafe (k : Kind) (s : Shape) : Prop := k = .bullet → startsWithBox s.body = false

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
  pressOnceWith p .task (bytes "   ") = bytes "   "

def SetKindShape (p : Policy) : Prop :=
  ∀ k t, (classify t).isEligible = true → lacks k (classify t) = true → boxSafe k (classify t) →
    let s := classify t
    let s' := classify (pressOnceWith p k t)
    s'.kind? = some k ∧
    s'.indent = s.indent ∧
    s'.body = s.body ∧
    s'.marker? = some (s.marker?.getD dash) ∧
    (k = .task → s'.box? = some openBox)

def StripExact (p : Policy) : Prop :=
  ∀ k t, (classify t).kind? = some k → pressOnceWith p k t = stripped (classify t)

def IneligibleUntouched (p : Policy) : Prop :=
  ∀ k lines lo hi i (h : i < lines.length), eligible lines[i] = false →
    (toggleWith p k lines lo hi).texts[i]? = some lines[i].text

def OnlySpannedChange (p : Policy) : Prop :=
  ∀ k lines lo hi,
    (toggleWith p k lines lo hi).texts.length = lines.length ∧
    ∀ i (h : i < lines.length), (i < lo ∨ hi < i) →
      (toggleWith p k lines lo hi).texts[i]? = some lines[i].text

def SpannedLacking (k : Kind) (lines : List Line) (lo hi : Nat) : Prop :=
  ∃ i, ∃ h : i < lines.length, lo ≤ i ∧ i ≤ hi ∧
    eligible lines[i] = true ∧ lacks k (classify lines[i].text) = true

def SelectionAlignment (p : Policy) : Prop :=
  ∀ k lines lo hi,
    (SpannedLacking k lines lo hi →
      ∀ i (h : i < lines.length), lo ≤ i → i ≤ hi → eligible lines[i] = true →
        (toggleWith p k lines lo hi).texts[i]? =
          some (if lacks k (classify lines[i].text) then pressOnceWith .correct k lines[i].text
            else lines[i].text)) ∧
    (¬ SpannedLacking k lines lo hi →
      ∀ i (h : i < lines.length), lo ≤ i → i ≤ hi → eligible lines[i] = true →
        (toggleWith p k lines lo hi).texts[i]? = some (stripped (classify lines[i].text)))

def SecondPressStrips (p : Policy) : Prop :=
  ∀ k lines lo hi,
    (∀ i (h : i < lines.length), eligible lines[i] = true → boxSafe k (classify lines[i].text)) →
    SpannedLacking k lines lo hi →
    let first := toggleWith p k lines lo hi
    let second := toggleWith p k (withTexts lines first.texts) lo hi
    ∀ i (h : i < lines.length), lo ≤ i → i ≤ hi → eligible lines[i] = true →
      second.texts[i]? = some (stripped (classify lines[i].text))

def NoOpIffNothingEligible (p : Policy) : Prop :=
  ∀ k lines lo hi,
    (toggleWith p k lines lo hi).texts = lines.map Line.text ↔
      ∀ i (h : i < lines.length), lo ≤ i → i ≤ hi → eligible lines[i] = false

def UndoSteps (p : Policy) : Prop :=
  ∀ k lines lo hi,
    let r := toggleWith p k lines lo hi
    r.undoSteps = if r.texts = lines.map Line.text then 0 else 1

def ContinueSplit (p : Policy) : Prop :=
  ∀ t c, c ≤ t.length →
    (∀ i m sep box gap body, classify t = .task i m sep box gap body → body ≠ [] →
      continueWith p (prose t) c =
        { lines := [t.take c, taskPrefix i m ++ t.drop c]
          caretLine := 1
          caretCol := (taskPrefix i m).length }) ∧
    (∀ i m sep body, classify t = .bullet i m sep body → body ≠ [] →
      continueWith p (prose t) c =
        { lines := [t.take c, bulletPrefix i m ++ t.drop c]
          caretLine := 1
          caretCol := (bulletPrefix i m).length })

def ContinueExit (p : Policy) : Prop :=
  ∀ t c, (classify t).kind?.isSome = true → (classify t).body = [] →
    continueWith p (prose t) c = { lines := [[]], caretLine := 0, caretCol := 0 }

def ContinuePlainElsewhere (p : Policy) : Prop :=
  ∀ l c, (l.zone = .code ∨ (classify l.text).kind? = none) →
    continueWith p l c = { lines := [l.text.take c, l.text.drop c], caretLine := 1, caretCol := 0 }

def ContinueUtf8 (p : Policy) : Prop :=
  ∀ l c, isUtf8 (l.text.take c) = true → isUtf8 (l.text.drop c) = true →
    ∀ x ∈ (continueWith p l c).lines, isUtf8 x = true

def ContinueExamples (p : Policy) : Prop :=
  continueWith p (prose (bytes "- [x] foo")) 9 =
    { lines := [bytes "- [x] foo", bytes "- [ ] "], caretLine := 1, caretCol := 6 } ∧
  continueWith p (prose (bytes "  * [-] foo")) 11 =
    { lines := [bytes "  * [-] foo", bytes "  * [ ] "], caretLine := 1, caretCol := 8 } ∧
  continueWith p (prose (bytes "- [ ] foo bar")) 10 =
    { lines := [bytes "- [ ] foo ", bytes "- [ ] bar"], caretLine := 1, caretCol := 6 } ∧
  continueWith p (prose (bytes "\t+ foo")) 4 =
    { lines := [bytes "\t+ f", bytes "\t+ oo"], caretLine := 1, caretCol := 3 } ∧
  continueWith p (prose (bytes "- [ ] ")) 6 = { lines := [[]], caretLine := 0, caretCol := 0 } ∧
  continueWith p (prose (bytes "  - ")) 4 = { lines := [[]], caretLine := 0, caretCol := 0 } ∧
  continueWith p (prose (bytes "foo")) 1 =
    { lines := [bytes "f", bytes "oo"], caretLine := 1, caretCol := 0 } ∧
  continueWith p (prose (bytes "1. foo")) 6 =
    { lines := [bytes "1. foo", []], caretLine := 1, caretCol := 0 } ∧
  continueWith p { text := bytes "- [ ] foo", zone := .code } 9 =
    { lines := [bytes "- [ ] foo", []], caretLine := 1, caretCol := 0 }

end AnthologyTaskLine
