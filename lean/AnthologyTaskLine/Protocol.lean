import AnthologyTaskLine.Recorded

namespace AnthologyTaskLine

def parseBytes (s : String) : Option Bytes :=
  if s == "-" || s.isEmpty then some []
  else (s.splitOn ",").mapM fun w => do
    let n ← w.toNat?
    if n < 256 then some (UInt8.ofNat n) else none

def showBytes (bs : Bytes) : String :=
  if bs.isEmpty then "-"
  else String.intercalate "," (bs.map fun b => toString b.toNat)

def parseBlock : String → Option Block
  | "p" => some .prose
  | "v" => some .verbatim
  | "h" => some .heading
  | "r" => some .rule
  | _ => none

def parseParent (s : String) : Option (Option Bytes) :=
  if s == "_" then some none else (parseBytes s).map some

def parseItem : String → Option Bool
  | "1" => some true
  | "0" => some false
  | _ => none

def parseLine (s : String) : Option Line :=
  match s.splitOn ":" with
  | [blockS, quoteS, outerS, parentS, itemS, textS] => do
    let block ← parseBlock blockS
    let quoteLen ← quoteS.toNat?
    let quoteOuterLen ← outerS.toNat?
    let parentIndent ← parseParent parentS
    let parsedItem ← parseItem itemS
    let text ← parseBytes textS
    pure { text, block, quoteLen, quoteOuterLen, parentIndent, parsedItem }
  | _ => none

def showBlock : Block → String
  | .prose => "p"
  | .verbatim => "v"
  | .heading => "h"
  | .rule => "r"

def showLine (l : Line) : String :=
  let parent := match l.parentIndent with
    | none => "_"
    | some p => showBytes p
  s!"{showBlock l.block}:{l.quoteLen}:{l.quoteOuterLen}:{parent}:{if l.parsedItem then 1 else 0}:{showBytes l.text}"

def parseRecords : Nat → List String → Option (List (List Bytes × List Line))
  | 0, [] => some []
  | 0, _ :: _ => none
  | _ + 1, [] => none
  | n + 1, countS :: rest => do
    let count ← countS.toNat?
    let lines ← (rest.take count).mapM parseLine
    if lines.length != count then none else
    let more ← parseRecords n (rest.drop count)
    pure ((lines.map Line.text, lines) :: more)

abbrev Misses := IO.Ref (Option (List Bytes))

@[never_extract]
unsafe def noteMissImpl (misses : Misses) (doc : List Bytes) : Line :=
  unsafeBaseIO do
    misses.modify (·.orElse fun _ => some doc)
    pure unread

@[implemented_by noteMissImpl]
def noteMiss (_misses : Misses) (_doc : List Bytes) : Line := unread

def recordParser (misses : Misses) (records : List (List Bytes × List Line)) : Parser := fun doc i =>
  match records.find? (fun e => e.1 == doc) with
  | some e =>
    match e.2[i]? with
    | some l => l
    | none => noteMiss misses doc
  | none => noteMiss misses doc

def showRecord (e : List Bytes × List Line) : String :=
  String.intercalate " " (toString e.1.length ::
    (e.1.zip e.2).map fun (t, l) => showLine { l with text := t })

def parseKind : String → Option Kind
  | "task" => some .task
  | "bullet" => some .bullet
  | _ => none

@[noinline]
def unlessMissed (misses : Misses) (answer : String) : IO String := do
  match ← misses.get with
  | some doc => pure ("MISS " ++ String.intercalate " " (doc.map showBytes))
  | none => pure answer

def runLine (line : String) : IO String := do
  let words := (line.splitOn " ").filter (· ≠ "")
  match words with
  | "TOGGLE" :: kindS :: loS :: hiS :: caretLineS :: caretColS :: countS :: recordSs =>
    let misses ← IO.mkRef none
    let answer : Option String := do
      let k ← parseKind kindS
      let lo ← loS.toNat?
      let hi ← hiS.toNat?
      let caretLine ← caretLineS.toNat?
      let caretCol ← caretColS.toNat?
      let count ← countS.toNat?
      let records ← parseRecords count recordSs
      let doc ← records.head?.map (·.1)
      let r := toggle (recordParser misses records) k doc lo hi (caretLine, caretCol)
      pure (String.intercalate " "
        (toString r.undoSteps :: toString r.caret.1 :: toString r.caret.2 :: r.texts.map showBytes))
    unlessMissed misses (answer.getD ("BAD " ++ line))
  | ["RETURN", lineS, caretS] =>
    pure ((do
      let l ← parseLine lineS
      let c ← caretS.toNat?
      let r := continueLine l c
      pure (String.intercalate " "
        (toString r.caretLine :: toString r.caretCol :: r.lines.map showBytes))).getD ("BAD " ++ line))
  | ["RECORDED", indexS] =>
    pure ((do
      let i ← indexS.toNat?
      pure ((recordedDocs[i]?.map showRecord).getD "END")).getD ("BAD " ++ line))
  | _ => pure ("BAD " ++ line)

end AnthologyTaskLine
