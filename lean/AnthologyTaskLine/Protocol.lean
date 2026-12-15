import AnthologyTaskLine.Model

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

def parseLine (s : String) : Option Line :=
  match s.splitOn ":" with
  | [blockS, quoteS, outerS, parentS, textS] => do
    let block ← parseBlock blockS
    let quoteLen ← quoteS.toNat?
    let quoteOuterLen ← outerS.toNat?
    let parentIndent ← parseParent parentS
    let text ← parseBytes textS
    pure { text, block, quoteLen, quoteOuterLen, parentIndent, parsedItem := true }
  | _ => none

def parseKind : String → Option Kind
  | "task" => some .task
  | "bullet" => some .bullet
  | _ => none

def runLine (line : String) : String :=
  let words := (line.splitOn " ").filter (· ≠ "")
  let result : Option String := match words with
    | "TOGGLE" :: kindS :: loS :: hiS :: caretLineS :: caretColS :: lineSs => do
      let k ← parseKind kindS
      let lo ← loS.toNat?
      let hi ← hiS.toNat?
      let caretLine ← caretLineS.toNat?
      let caretCol ← caretColS.toNat?
      let lines ← lineSs.mapM parseLine
      let r := toggleLines k lines lo hi (caretLine, caretCol)
      pure (String.intercalate " "
        (toString r.undoSteps :: toString r.caret.1 :: toString r.caret.2 :: r.texts.map showBytes))
    | ["RETURN", lineS, caretS] => do
      let l ← parseLine lineS
      let c ← caretS.toNat?
      let r := continueWith { quoteSpacesAbove := false } l c
      pure (String.intercalate " "
        (toString r.caretLine :: toString r.caretCol :: r.lines.map showBytes))
    | _ => none
  result.getD ("BAD " ++ line)

end AnthologyTaskLine
