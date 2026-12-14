import AnthologyTaskLine.Model

namespace AnthologyTaskLine

def parseBytes (s : String) : Option Bytes :=
  if s == "-" || s.isEmpty then some []
  else ((s.splitOn ",").mapM String.toNat?).map (·.map UInt8.ofNat)

def showBytes (bs : Bytes) : String :=
  if bs.isEmpty then "-"
  else String.intercalate "," (bs.map fun b => toString b.toNat)

def parseBlock : String → Option Block
  | "p" => some .prose
  | "c" => some .code
  | "h" => some .heading
  | "r" => some .rule
  | "t" => some .table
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
    pure { text, block, quoteLen, quoteOuterLen, parentIndent }
  | _ => none

def parseKind : String → Option Kind
  | "task" => some .task
  | "bullet" => some .bullet
  | _ => none

def runLine (line : String) : String :=
  let words := (line.splitOn " ").filter (· ≠ "")
  let result : Option String := match words with
    | "TOGGLE" :: kindS :: loS :: hiS :: lineSs => do
      let k ← parseKind kindS
      let lo ← loS.toNat?
      let hi ← hiS.toNat?
      let lines ← lineSs.mapM parseLine
      let r := toggle k lines lo hi
      pure (String.intercalate " " (toString r.undoSteps :: r.texts.map showBytes))
    | ["RETURN", lineS, caretS] => do
      let l ← parseLine lineS
      let c ← caretS.toNat?
      let r := continueLine l c
      pure (String.intercalate " "
        (toString r.caretLine :: toString r.caretCol :: r.lines.map showBytes))
    | _ => none
  result.getD ("BAD " ++ line)

end AnthologyTaskLine
