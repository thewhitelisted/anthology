import AnthologyMathSpacing.Model

namespace AnthologyMathSpacing

def clsNames : List (String × Cls) :=
  [("ord", .ord), ("op", .op), ("bin", .bin), ("rel", .rel), ("open", .opening),
    ("close", .closing), ("punct", .punct), ("inner", .inner)]

def sizeNames : List (String × Size) :=
  [("D", .display), ("T", .text), ("S", .script), ("SS", .scriptScript)]

def styleNames : List (String × Style) :=
  sizeNames.flatMap fun (name, size) => [(name, ⟨size, false⟩), (name ++ "'", ⟨size, true⟩)]

def partNames : List (String × Part) :=
  [("sup", .sup), ("sub", .sub), ("num", .num), ("den", .den), ("radical", .radical),
    ("accent", .accent), ("underline", .underline), ("rootindex", .rootIndex)]

def nameOf {α : Type} [BEq α] (names : List (String × α)) (value : α) : String :=
  ((names.find? fun entry => entry.2 == value).map Prod.fst).getD "?"

def parseItem (s : String) : Option Item :=
  match s.splitOn ":" with
  | ["atom", cls, width] => do pure (.atom (← clsNames.lookup cls) (← width.toInt?))
  | ["mu", n] => do pure (.mu (← n.toInt?))
  | ["kern", n] => do pure (.kern (← n.toInt?))
  | ["style", size] => do pure (.style (← sizeNames.lookup size))
  | _ => none

def parseMetrics (s : String) : Option Metrics :=
  match s.splitOn ":" with
  | [text, script, scriptScript] => do
    pure { textMu := ← text.toNat?, scriptMu := ← script.toNat?, scriptScriptMu := ← scriptScript.toNat? }
  | _ => none

def showPlaced (a : Placed) : String :=
  s!"{nameOf clsNames a.cls}:{nameOf styleNames a.style}:{a.gap}:{a.x}:{a.width}"

def answer (words : List String) : Option String :=
  match words with
  | ["SPACE", left, right, style] => do
    pure (toString (spacing .correct (← clsNames.lookup left) (← clsNames.lookup right)
      (← styleNames.lookup style)))
  | ["CHILD", part, style] => do
    pure (nameOf styleNames (child .correct (← partNames.lookup part) (← styleNames.lookup style)))
  | "DEMOTE" :: cs => do
    pure (String.intercalate " "
      ("OK" :: (demote .correct (← cs.mapM fun c => clsNames.lookup c)).map (nameOf clsNames)))
  | "ROW" :: style :: metrics :: items => do
    let r := row .correct (← parseMetrics metrics) (← styleNames.lookup style) (← items.mapM parseItem)
    pure (String.intercalate " " (toString r.width :: r.placed.map showPlaced))
  | _ => none

def runLine (line : String) : String :=
  (answer ((line.splitOn " ").filter (· ≠ ""))).getD ("BAD " ++ line)

end AnthologyMathSpacing
