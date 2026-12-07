import StrataWriteback.Spec

namespace StrataWriteback.Examples

open Strata StrataAgenda StrataWriteback
open StrataParse (Span)

def b (s : String) : Bytes := s.toList.flatMap String.utf8EncodeChar

def d (y m dd : Int) : Date := ⟨y, m, dd⟩

def priorityAt (rest : Bytes) : Option Priority :=
  [Priority.high, .med, .low].find? (fun p =>
    (priorityText p).isPrefixOf rest &&
      (rest[(priorityText p).length]?).all (fun c => isBlank c || isEol c))

def tokenAt (pos : Nat) (rest : Bytes) : Option Token :=
  let name := (rest.drop 1).takeWhile lowercase
  let arg := (rest.drop (name.length + 2)).takeWhile (fun c => !isEol c && c != 41)
  let nameStop := pos + 1 + name.length
  if rest.head? = some 64 ∧ name ≠ [] ∧ rest[name.length + 1]? = some 40 ∧
      rest[name.length + arg.length + 2]? = some 41 then
    some ⟨⟨pos, nameStop + arg.length + 2⟩, ⟨pos + 1, nameStop⟩,
      ⟨nameStop + 1, nameStop + 1 + arg.length⟩⟩
  else none

def scanInline (pos : Nat) (edge : Bool) : Nat → Bytes → List Token × List (Span × Priority)
  | 0, _ => ([], [])
  | _ + 1, [] => ([], [])
  | fuel + 1, c :: rest =>
    let code := rest.takeWhile (· != 96)
    if c == 96 && code.length < rest.length then
      scanInline (pos + code.length + 2) false fuel (rest.drop (code.length + 1))
    else
      match if edge then tokenAt pos (c :: rest) else none,
          if edge then priorityAt (c :: rest) else none with
      | some t, _ =>
        let found := scanInline t.span.stop false fuel ((c :: rest).drop (t.span.stop - pos))
        (t :: found.1, found.2)
      | none, some p =>
        let len := (priorityText p).length
        let found := scanInline (pos + len) false fuel ((c :: rest).drop len)
        (found.1, (⟨pos, pos + len⟩, p) :: found.2)
      | none, none => scanInline (pos + 1) (isBlank c || isEol c) fuel rest

def eolLength : Bytes → Nat
  | 13 :: 10 :: _ => 2
  | _ :: _ => 1
  | [] => 0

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

def readFrom (seesFences : Bool) (pos : Nat) (fenced : Bool) (heading : Option Bytes) :
    Nat → Bytes → List TaskSyntax
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, text =>
    let line := text.takeWhile (fun c => !isEol c)
    let rest := text.drop line.length
    let next := rest.drop (eolLength rest)
    let after := pos + line.length + eolLength rest
    if seesFences && [96, 96, 96].isPrefixOf line then
      readFrom seesFences after (!fenced) heading fuel next
    else if fenced then readFrom seesFences after fenced heading fuel next
    else if line.head? = some 35 then
      readFrom seesFences after fenced (some (line.dropWhile (fun c => c == 35 || isBlank c))) fuel next
    else
      match taskMark line with
      | none => readFrom seesFences after fenced heading fuel next
      | some (at_, status) =>
        let inner := (text.take (paragraphLength fuel text)).drop (at_ + 3)
        let found := scanInline (pos + at_ + 3) true (inner.length + 1) inner
        ⟨⟨pos + at_, pos + at_ + 3⟩, status, found.1, found.2, heading⟩ ::
          readFrom seesFences after fenced heading fuel next

def parse : Parser := fun text => readFrom true 0 false none (text.length + 1) text

def entries (file : Bytes) : List Entry := entriesOf {} parse 1 (bodyOf file)

def storedAt (file : Bytes) (offset : Nat) : Stored :=
  ⟨offset, lineAt (bodyOf file) offset,
    ((entries file).find? (fun e => e.offset == offset)).bind (·.heading)⟩

def today : Date := d 2026 12 7

def write (file : Bytes) (s : Stored) (a : Action) : Result := writeBack {} parse 1 file s today a

def editOf : Verdict → Edit
  | .written edit _ => edit
  | _ => ⟨0, 0, 0⟩

def afterOf : Verdict → List Entry
  | .written _ after => after
  | _ => []

def week : Bytes := b "# Mon\n- [ ] Gym\n# Tue\n- [ ] Gym\n# Wed\n- [ ] Gym\n"

def weekWithoutMonday : Bytes := b "# Tue\n- [ ] Gym\n# Wed\n- [ ] Gym\n"

def twoGyms : Bytes := b "# Mon\n- [ ] Gym\n# Tue\n- [ ] Gym\n"

def gym (offset : Nat) (heading : String) : Stored := ⟨offset, b "- [ ] Gym", some (b heading)⟩

def rent : Bytes :=
  bom ++ b "# Home\r\n- [ ] Rent @sched(2026-12-01) @due(2026-12-03) @every(1m) !high\r\n- [x] Call é"

def fenced : Bytes := b "```\n- [ ] Water\n```\n"

def fencedThenTask : Bytes := b "```\n- [ ] Water\n```\n- [ ] Water\n"

def wrapped : Bytes := b "- [ ] Draft\n  then @sched(2026-12-03)\n"

def unclosed : Bytes := b "- [ ] Trip @due(2026-12-1\n- [ ] Next\n"

def twoInvalid : Bytes := b "- [ ] Tax @due(soon) @sched(fri) now\n- [ ] Next"

def hardBreak : Bytes := b "- [ ] Water  \n  the plants\n"

def lastYears : Bytes := b "- [ ] Audit @sched(9990-01-01) @every(9y)\n"

def pastMax : Bytes := b "- [ ] Audit @sched(9990-01-01) @every(10y)\n"

def dueOverflow : Bytes := b "- [ ] Audit @sched(9999-12-29) @due(9999-12-31) @every(1d)\n"

def three : Bytes := b "- [ ] Plan\n- [ ] Gym\n- [ ] Gym\n"

def notUtf8 : Bytes := b "- [ ] Plan\n" ++ [255]

end StrataWriteback.Examples
