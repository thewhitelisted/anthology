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

def parseFallback : String → Option Line
  | "v" => some unread
  | "i" => some { text := [], parsedItem := true }
  | _ => none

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

def recordParser (fallback : Line) (records : List (List Bytes × List Line)) : Parser := fun doc i =>
  match records.find? (fun e => e.1 == doc) with
  | some e => e.2.getD i fallback
  | none => fallback

def showRecord (e : List Bytes × List Line) : String :=
  String.intercalate " " (toString e.1.length ::
    (e.1.zip e.2).map fun (t, l) => showLine { l with text := t })

def parseKind : String → Option Kind
  | "task" => some .task
  | "bullet" => some .bullet
  | _ => none

def runLine (line : String) : String :=
  let words := (line.splitOn " ").filter (· ≠ "")
  let result : Option String := match words with
    | "TOGGLE" :: fallbackS :: kindS :: loS :: hiS :: caretLineS :: caretColS :: countS :: recordSs => do
      let fallback ← parseFallback fallbackS
      let k ← parseKind kindS
      let lo ← loS.toNat?
      let hi ← hiS.toNat?
      let caretLine ← caretLineS.toNat?
      let caretCol ← caretColS.toNat?
      let count ← countS.toNat?
      let records ← parseRecords count recordSs
      let doc ← records.head?.map (·.1)
      let r := toggle (recordParser fallback records) k doc lo hi (caretLine, caretCol)
      pure (String.intercalate " "
        (toString r.undoSteps :: toString r.caret.1 :: toString r.caret.2 :: r.texts.map showBytes))
    | ["RETURN", lineS, caretS] => do
      let l ← parseLine lineS
      let c ← caretS.toNat?
      let r := continueLine l c
      pure (String.intercalate " "
        (toString r.caretLine :: toString r.caretCol :: r.lines.map showBytes))
    | ["RECORDED", indexS] => do
      let i ← indexS.toNat?
      pure ((recordedDocs[i]?.map showRecord).getD "END")
    | _ => none
  result.getD ("BAD " ++ line)

end AnthologyTaskLine
