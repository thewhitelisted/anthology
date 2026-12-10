import AnthologyWriteback.Spec

namespace AnthologyWriteback.Examples

open Anthology AnthologyAgenda AnthologyWriteback
open AnthologyParse (Span)

def b (s : String) : Bytes := s.toList.flatMap String.utf8EncodeChar

def d (y m dd : Int) : Date := ⟨y, m, dd⟩

structure Inlines where
  tokens : List Token := []
  priorities : List (Span × Priority) := []
  marks : List Mark := []

def isSpace (c : UInt8) : Bool := isBlank c || isEol c

def isLetter (c : UInt8) : Bool := lowercase c || (65 ≤ c && c ≤ 90)

def isWord (c : UInt8) : Bool := isLetter c || isDigit c || c == 45 || c == 47 || c == 95

def priorityAt (pos : Nat) (rest : Bytes) : Option (Span × Priority) :=
  ([Priority.high, .med, .low].find? (fun p =>
    (priorityText p).isPrefixOf rest && (rest[(priorityText p).length]?).all (fun c => !isWord c))).map
    (fun p => (⟨pos, pos + (priorityText p).length⟩, p))

def tokenAt (pos : Nat) (rest : Bytes) : Option Token :=
  let name := (rest.drop 1).takeWhile lowercase
  let arg := (rest.drop (name.length + 2)).takeWhile (fun c => !isEol c && c != 41)
  let nameStop := pos + 1 + name.length
  if rest.head? = some 64 ∧ name ≠ [] ∧ rest[name.length + 1]? = some 40 ∧
      rest[name.length + arg.length + 2]? = some 41 then
    some ⟨⟨pos, nameStop + arg.length + 2⟩, ⟨pos + 1, nameStop⟩,
      ⟨nameStop + 1, nameStop + 1 + arg.length⟩⟩
  else none

def tagAt (pos : Nat) (rest : Bytes) : Option Mark :=
  let name := (rest.drop 1).takeWhile isWord
  if rest.head? = some 35 ∧ name.any isLetter then
    some ⟨.tag, [⟨pos, pos + 1 + name.length⟩, ⟨pos + 1, pos + 1 + name.length⟩]⟩
  else none

def spacesIn (rest : Bytes) : Nat := (rest.takeWhile isSpace).length

def linkAt (pos : Nat) (rest : Bytes) : Option (Mark × Nat) :=
  let label := (rest.drop 1).takeWhile (· != 93)
  let target := label.length + 3
  let targetStop := target + ((rest.drop target).takeWhile (fun c => !isSpace c && c != 41)).length
  let next := targetStop + spacesIn (rest.drop targetStop)
  let quoted := targetStop < next && rest[next]? == some 34
  let title := (rest.drop (next + 1)).takeWhile (· != 34)
  let titleStop := next + 1 + title.length
  let close := if quoted then titleStop + 1 + spacesIn (rest.drop (titleStop + 1)) else next
  if rest.head? = some 91 ∧ rest[label.length + 2]? = some 40 ∧ rest[close]? = some 41 then
    some (⟨.link, [⟨pos, pos + close + 1⟩, ⟨pos + 1, pos + 1 + label.length⟩,
      ⟨pos + target, pos + targetStop⟩] ++
      (if quoted then [⟨pos + next + 1, pos + titleStop⟩] else [])⟩, close + 1)
  else none

def codeAt (pos : Nat) (rest : Bytes) : Option Mark :=
  let body := (rest.drop 1).takeWhile (· != 96)
  if rest.head? = some 96 ∧ rest[body.length + 1]? = some 96 then
    some ⟨.code, [⟨pos, pos + body.length + 2⟩, ⟨pos + 1, pos + body.length + 1⟩]⟩
  else none

def mathAt (pos : Nat) (rest : Bytes) : Option Mark :=
  let body := (rest.drop 1).takeWhile (· != 36)
  if rest.head? = some 36 ∧ rest[body.length + 1]? = some 36 ∧
      body.head?.any (fun c => !isSpace c) ∧ body.getLast?.any (fun c => !isSpace c) ∧
      (rest[body.length + 2]?).all (fun c => !isDigit c) then
    some ⟨.math, [⟨pos, pos + body.length + 2⟩, ⟨pos + 1, pos + body.length + 1⟩]⟩
  else none

def htmlAt (pos : Nat) (rest : Bytes) : Option Mark :=
  let body := (rest.drop 1).takeWhile (· != 62)
  if rest.head? = some 60 ∧ rest[body.length + 1]? = some 62 ∧ body.head?.any isLetter ∧
      body.all (fun c => isLetter c || isBlank c) then
    some ⟨.html, [⟨pos, pos + body.length + 2⟩]⟩
  else none

def Inlines.append (a b : Inlines) : Inlines :=
  ⟨a.tokens ++ b.tokens, a.priorities ++ b.priorities, a.marks ++ b.marks⟩

def scanInline (tasks : Bool) (pos : Nat) (edge : Bool) : Nat → Bytes → Inlines
  | 0, _ => {}
  | _ + 1, [] => {}
  | fuel + 1, c :: rest =>
    let all := c :: rest
    let go := fun stop =>
      scanInline tasks stop (stop == pos + 1 && isSpace c) fuel (all.drop (stop - pos))
    let plain := (codeAt pos all).or ((mathAt pos all).or
      ((htmlAt pos all).or (if edge then tagAt pos all else none)))
    match linkAt pos all, plain, if edge && tasks then tokenAt pos all else none,
        if edge && tasks then priorityAt pos all else none with
    | some (m, len), _, _, _ =>
      let label := scanInline tasks (pos + 1) false fuel (rest.takeWhile (· != 93))
      (Inlines.append { label with marks := m :: label.marks } (go (pos + len)))
    | none, some m, _, _ =>
      let more := go (m.spans.headD ⟨pos, pos + 1⟩).stop
      { more with marks := m :: more.marks }
    | none, none, some t, _ =>
      let more := go t.span.stop
      { more with tokens := t :: more.tokens }
    | none, none, none, some p =>
      let more := go p.1.stop
      { more with priorities := p :: more.priorities }
    | none, none, none, none => go (pos + 1)

def eolLength : Bytes → Nat
  | 13 :: 10 :: _ => 2
  | _ :: _ => 1
  | [] => 0

def marks : Status → List UInt8
  | .open_ => [32]
  | .done => [120, 88]
  | .cancelled => [45]

def taskMark (line : Bytes) : Option (Nat × Status) :=
  let indent := (line.takeWhile (fun c => isBlank c || c == 62)).length
  match line.drop indent with
  | 45 :: 32 :: 91 :: m :: 93 :: rest =>
    if rest.head?.all isBlank then
      ([Status.open_, .done, .cancelled].find? (fun s => (marks s).contains m)).map
        (fun s => (indent + 2, s))
    else none
  | _ => none

def paragraphLength : Nat → Bytes → Nat
  | 0, _ => 0
  | fuel + 1, text =>
    let line := text.takeWhile (fun c => !isEol c)
    let rest := text.drop line.length
    let next := rest.drop (eolLength rest)
    let words := next.dropWhile isBlank
    if [32, 32].isPrefixOf next && words.head?.any (fun c => !isEol c && c != 45) then
      line.length + eolLength rest + paragraphLength fuel next
    else line.length

def readFrom (seesFences : Bool) (pos : Nat) (fenced : Bool) : Nat → Bytes → Parsed
  | 0, _ => ⟨[], []⟩
  | _ + 1, [] => ⟨[], []⟩
  | fuel + 1, text =>
    let line := text.takeWhile (fun c => !isEol c)
    let rest := text.drop line.length
    let eol := eolLength rest
    let after := pos + line.length + eol
    if seesFences && [96, 96, 96].isPrefixOf line then
      readFrom seesFences after (!fenced) fuel (rest.drop eol)
    else if fenced then readFrom seesFences after fenced fuel (rest.drop eol)
    else
      match taskMark line with
      | none =>
        let found := scanInline false pos true (line.length + 1) line
        let more := readFrom seesFences after fenced fuel (rest.drop eol)
        { more with marks := found.marks ++ more.marks }
      | some (at_, status) =>
        let len := paragraphLength fuel text
        let inner := (text.take len).drop (at_ + 3)
        let found := scanInline true (pos + at_ + 3) true (inner.length + 1) inner
        let skipped := len + eolLength (text.drop len)
        let more := readFrom seesFences (pos + skipped) fenced fuel (text.drop skipped)
        { more with
          tasks := ⟨⟨pos + at_, pos + at_ + 3⟩, status, found.tokens, found.priorities⟩ :: more.tasks
          marks := found.marks ++ more.marks }

def parse : Parser := fun text => readFrom true 0 false (text.length + 1) text

def entries (file : Bytes) : List Entry := entriesOf parse 1 (bodyOf file)

def today : Date := d 2026 12 7

def act (file : Bytes) (s : Stored) (a : Action) : Result := run parse 1 file (.act s today a)

def nothing : Written := ⟨⟨0, 0, 0⟩, [], ⟨[], 0, ⟨⟨0, 0⟩, .open_, .none_, none, none, none, 0, false, 0⟩, []⟩⟩

def writtenOf : Verdict → Written
  | .written x => x
  | _ => nothing

def undo (later : Bytes) (first : Result) : Result :=
  run parse 1 later (.undo (writtenOf first.verdict).receipt)

def rent : Bytes :=
  bom ++ b "# Home\r\n- [ ] Rent @sched(2026-12-01) @due(2026-12-03) @every(1m) !high\r\n- [x] Call é"

def fenced : Bytes := b "```\n- [ ] Water\n```\n"

def fencedThenTask : Bytes := b "```\n- [ ] Water\n```\n- [ ] Water\n"

def wrapped : Bytes := b "- [ ] Draft\n  then @sched(2026-12-03)\n"

def unclosed : Bytes := b "- [ ] Trip @due(2026-12-1\n- [ ] Next\n"

def splitLink : Bytes := b "- [ ] see [doc](url\n  \"title\") end\n"

def gluedTag : Bytes := b "- [ ] Tax @due(bad)#work\n"

def twoInvalid : Bytes := b "- [ ] Tax @due(soon) @sched(fri) now\n- [ ] Next"

def twoDates : Bytes :=
  b "- [ ] Pay @sched(soon) @sched(2026-12-01) @due(2026-12-03) @sched(2026-12-09) @due(2026-12-20) @after(1w)\n"

def hardBreak : Bytes := b "- [ ] Water  \n  the plants\n"

def lastYears : Bytes := b "- [ ] Audit @sched(9990-01-01) @every(9y)\n"

def pastMax : Bytes := b "- [ ] Audit @sched(9990-01-01) @every(10y)\n"

def twoRepeats : Bytes := b "- [ ] Audit @sched(9990-01-01) @every(10y) #tax @every(1w)\n"

def adjacentRepeats : Bytes := b "- [ ] Audit @sched(9990-01-01) @every(10y) @every(1w)\n"

def dueOverflow : Bytes := b "- [ ] Audit @sched(9999-12-29) @due(9999-12-31) @every(1d)\n"

def three : Bytes := b "- [ ] Plan\n- [ ] Gym\n- [ ] Gym\n"

def threeMoved : Bytes := b "# Week\n- [ ] Gym\n- [ ] Gym\n- [ ] Run\n- [ ] Plan\n"

def oneGymLeft : Bytes := b "- [ ] Plan\n- [ ] Gym\n"

def threeGyms : Bytes := b "- [ ] Plan\n- [ ] Gym\n- [ ] Gym\n- [ ] Gym\n"

def planTwice : Bytes := b "- [ ] Plan\n- [ ] Plan\n- [ ] Gym\n- [ ] Gym\n"

def planDone : Bytes := b "- [x] Plan\n- [ ] Gym\n- [ ] Gym\n"

def planCopied : Bytes := b "```\n- [ ] Plan\n```\n- [ ] Plan\n- [ ] Gym\n- [ ] Gym\n"

def linkedDate : Bytes := b "- [ ] [Call @sched(2026-12-03)](call.md) Ann\n"

def brokenHtml : Bytes := b "- [ ] Fix <a @due(bad)> tag\n"

def openCode : Bytes := b "- [ ] run `a\n"

def openMath : Bytes := b "- [ ] show $x\n"

def priorities : Bytes := b "- [ ] Tax !low !high\n- [ ] Run\n"

def twoTasks : Bytes := b "- [ ] A\n- [ ] B\n"

def twoTasksNotUtf8 : Bytes := twoTasks ++ [255]

def lazyCheckbox : Bytes := b "- [foo]: /url\n[ ] task @due(2026-01-01)\n- [ ] other\n"

def lazyParsed (openedAt : Nat) (first second : Status) (tokens : List Token) : Parsed :=
  ⟨[⟨⟨14, 17⟩, first, tokens, []⟩, ⟨⟨openedAt, openedAt + 3⟩, second, [], []⟩], []⟩

def waterTwice : Bytes := b "- [ ] Water @sched(2026-12-06)\n- [ ] Water @sched(2026-12-07)\n"

def waterNext : Bytes := b "- [ ] Water @sched(2026-12-07)\n- [ ] Water @sched(2026-12-08)\n"

def taskThenFenced : Bytes := b "- [ ] Water\n```\n- [ ] Water\n```\n"

def alwaysOneTask : Parser := fun _ => ⟨[⟨⟨3, 6⟩, .open_, [], []⟩], []⟩

def almostBom : Bytes := [239, 128, 128] ++ b "[ ] x\n"

def bomReceipt : Receipt :=
  ⟨almostBom, 0, taskOf 1 almostBom ⟨⟨3, 6⟩, .open_, [], []⟩, [⟨⟨1, 3⟩, [187, 191]⟩]⟩

end AnthologyWriteback.Examples
