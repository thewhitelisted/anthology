import AnthologyMathPlacement.Model

namespace AnthologyMathPlacement

def ints (s : String) : Option (List Int) := (s.splitOn ",").mapM String.toInt?

def parseStaircase (s : String) : Option Staircase :=
  if s = "-" then some {} else
  match s.splitOn "/" with
  | [kern] => do pure ⟨[], [← kern.toInt?]⟩
  | [heights, kerns] => do pure ⟨← ints heights, ← ints kerns⟩
  | _ => none

def parseCorners (s : String) : Option Corners :=
  match s.splitOn "|" with
  | [a, b, c, d] => do
    pure ⟨← parseStaircase a, ← parseStaircase b, ← parseStaircase c, ← parseStaircase d⟩
  | _ => none

def parseExtent (s : String) : Option Extent :=
  match ints s with
  | some [w, h, d] => some ⟨w, h, d⟩
  | _ => none

def parsePart (s : String) : Option (Option Extent) :=
  if s = "-" then some none else (parseExtent s).map some

def parseBase (s : String) : Option Base :=
  match s.splitOn ";" with
  | [box, italic] => do pure ⟨← parseExtent box, ← italic.toInt?, none⟩
  | [box, italic, corners] => do pure ⟨← parseExtent box, ← italic.toInt?, some (← parseCorners corners)⟩
  | _ => none

def parseScript (s : String) : Option (Option Script) :=
  if s = "-" then some none else
  match s.splitOn ";" with
  | [box] => do pure (some ⟨← parseExtent box, none⟩)
  | [box, glyph, corners] => do
    match ints glyph with
    | some [h, d] => pure (some ⟨← parseExtent box, some ⟨h, d, ← parseCorners corners⟩⟩)
    | _ => none
  | _ => none

def parseStyle : String → Option Bool
  | "1" => some true
  | "0" => some false
  | _ => none

def showSpot : Option Spot → String
  | none => "-"
  | some s => s!"{s.x},{s.y}"

def showExtent (e : Extent) : String := s!"{e.width},{e.height},{e.depth}"

def answer (words : List String) : Option String :=
  match words with
  | ["SCRIPTS", cramped, constants, base, sup, sub] => do
    match ← ints constants with
    | [a, b, c, d, e, f, g, h, i, j] =>
      let r := scripts .correct ⟨a, b, c, d, e, f, g, h, i, j⟩ (← parseStyle cramped)
        (← parseBase base) (← parseScript sup) (← parseScript sub)
      pure s!"{showSpot r.sup} {showSpot r.sub} {showExtent r.extent}"
    | _ => none
  | ["FRACTION", display, constants, num, den] => do
    match ← ints constants with
    | [a, b, c, d, e, f, g, h, rule, axis, pad] =>
      let r := fraction .correct ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩, ⟨g, h⟩, rule, axis, pad⟩
        (← parseStyle display) (← parseExtent num) (← parseExtent den)
      pure s!"{showSpot r.num} {showSpot r.den} {r.ruleX},{r.ruleWidth},{r.ruleBottom},{r.ruleTop} {showExtent r.extent}"
    | _ => none
  | ["RADICAL", display, constants, surd, body, degree] => do
    match ← ints constants with
    | [a, b, rule, extra, before, after, percent] =>
      let r := radical .correct ⟨⟨a, b⟩, rule, extra, before, after, percent⟩
        (← parseStyle display) (← parseExtent surd) (← parseExtent body) (← parsePart degree)
      pure s!"{showSpot r.degree} {showSpot r.surd} {r.bodyX},{r.ruleBottom},{r.ruleTop} {showExtent r.extent}"
    | _ => none
  | ["LIMITS", constants, op, italic, sup, sub] => do
    match ← ints constants with
    | [a, b, c, d] =>
      let r := limits .correct ⟨a, b, c, d⟩ (← parseExtent op) (← italic.toInt?)
        (← parsePart sup) (← parsePart sub)
      pure s!"{r.opX} {showSpot r.sup} {showSpot r.sub} {showExtent r.extent}"
    | _ => none
  | _ => none

def runLine (line : String) : String :=
  (answer ((line.splitOn " ").filter (· ≠ ""))).getD ("BAD " ++ line)

end AnthologyMathPlacement
