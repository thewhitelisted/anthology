import AnthologyTitle.Model

namespace AnthologyTitle

open AnthologyLinks (Bytes Name Volume)

def parseBytes (s : String) : Option Bytes :=
  if s == "-" then some []
  else (s.splitOn ",").mapM fun w => do
    let n ← w.toNat?
    if n < 256 then some (UInt8.ofNat n) else none

def showBytes (bs : Bytes) : String :=
  if bs.isEmpty then "-" else String.intercalate "," (bs.map fun c => toString c.toNat)

def parseFlag : String → Option Bool
  | "1" => some true
  | "0" => some false
  | _ => none

abbrev Keys := List (Name × Name)

def parseKeys (s : String) : Option Keys :=
  if s == "_" then some []
  else (s.splitOn ";").mapM fun pair =>
    match pair.splitOn ":" with
    | [name, key] => do pure (← parseBytes name, ← parseBytes key)
    | _ => none

def Keys.of (keys : Keys) (name : Name) : Name :=
  ((keys.find? (fun e => e.1 == name)).map (·.2)).getD name

def Keys.volume (keys : Keys) (caseSensitive : Bool) : Volume := ⟨caseSensitive, keys.of, keys.of⟩

def Keys.missing (keys : Keys) (names : List Name) : Option Name :=
  names.find? (fun name => !keys.any (fun e => e.1 == name))

def headingNames (text : Bytes) : List Name :=
  ((firstHeading text).map (fun h => h.name text)).toList

def editedNames (text : Bytes) (stem : Name) : List Name :=
  ((firstHeading text).map (fun h => replaceHeading .correct text h stem)).toList.flatMap
    headingNames

def answering (keys : Keys) (names : List Name) (answer : String) : String :=
  match keys.missing names with
  | some name => "MISS " ++ showBytes name
  | none => answer

def showReason : Reason → String
  | .empty => "empty"
  | .readOnly => "read-only"
  | .indexing => "indexing"
  | .unsafeVolume => "unsafe-volume"
  | .accentForm => "accent-form"
  | .taken => "taken"
  | .heading => "heading"
  | .failed => "failed"

def showDecision : Decision → String
  | .keep => "KEEP"
  | .rename stem => "RENAME " ++ showBytes stem
  | .refuse why => "REFUSE " ++ showReason why

def showField (f : Field) : String :=
  s!"{showBytes f.text} {if f.focused then 1 else 0} {(f.message.map showReason).getD "_"}"

def answer (line : String) : Option String :=
  match (line.splitOn " ").filter (· ≠ "") with
  | ["HEADING", keysS, textS, nameS] => do
    let keys ← parseKeys keysS
    let text ← parseBytes textS
    let name ← parseBytes nameS
    pure (answering keys (name :: headingNames text)
      (match titleHeading (keys.volume false) text name with
      | some h => s!"{h.line} {h.start} {h.stop} {h.lineStop}"
      | none => "NONE"))
  | ["EDIT", keysS, textS, nameS, stemS] => do
    let keys ← parseKeys keysS
    let text ← parseBytes textS
    let name ← parseBytes nameS
    let stem ← parseBytes stemS
    let v := keys.volume false
    pure (answering keys (name :: stem :: headingNames text ++ editedNames text stem)
      (match titleHeading v text name with
      | some h => ((editHeading v text h stem).map showBytes).getD "REFUSE"
      | none => "NONE"))
  | "DECIDE" :: keysS :: sensitiveS :: writableS :: readyS :: safeS :: beforeS :: typedS :: stemS ::
      currentS :: textS :: folderS => do
    let keys ← parseKeys keysS
    let typed ← parseBytes typedS
    let stem ← parseBytes stemS
    let s : Situation := {
      before := ← parseBytes beforeS
      typed := typed
      current := ← parseBytes currentS
      folder := ← folderS.mapM parseBytes
      writable := ← parseFlag writableS
      indexReady := ← parseFlag readyS
      movesAreSafe := ← parseFlag safeS
      text := ← parseBytes textS }
    let d := decideTitle (keys.volume (← parseFlag sensitiveS)) (fun _ => stem) s
    let names := fileName s.current :: fileName stem :: s.current :: stem :: s.folder ++
      headingNames s.text ++ editedNames s.text stem
    pure (answering keys names (String.intercalate " | "
      [showDecision d, showField (fieldAfter .confirm s d), showField (fieldAfter .leave s d)]))
  | ["CLEAN", typedS, cutS] => do
    let typed ← parseBytes typedS
    let cut ← cutS.toNat?
    pure (showBytes (cleanTitle (fun t => if t.length ≤ longestStem then t else t.take cut) typed))
  | ["UNDO", keysS, wasS, textS, oldS, stemS] => do
    let keys ← parseKeys keysS
    let was ← parseBytes wasS
    let text ← parseBytes textS
    let old ← parseBytes oldS
    let stem ← parseBytes stemS
    let names := old :: stem :: headingNames was ++ headingNames text ++
      (headingNames was).flatMap (editedNames text)
    let edit := ⟨[old], [stem], was, text ++ [0]⟩
    pure (answering keys names (((undoHeading (keys.volume false) [old] [stem] old stem [edit]
      ⟨[stem], text, some text, false⟩).map showBytes).getD "NONE"))
  | _ => none

def runLine (line : String) : String := (answer line).getD ("BAD " ++ line)

#guard runLine "HEADING 84:116;116:116 35,32,84 116" = "0 2 3 3"
#guard runLine "HEADING 84:116 35,32,84 116" = "MISS 116"
#guard runLine "EDIT 84:116;85:117 35,32,84,10 84 85" = "35,32,85,10"
#guard runLine "DECIDE 84:116;85:117;84,46,109,100:1;85,46,109,100:2 0 1 1 1 84 85 85 84 - 84,46,109,100" =
  "RENAME 85 | 85 0 _ | 85 0 _"
#guard runLine "DECIDE 84:116;85:117;84,46,109,100:1;85,46,109,100:2 0 0 1 1 84 85 85 84 - 84,46,109,100" =
  "REFUSE read-only | 85 1 read-only | 84 0 read-only"
#guard runLine "DECIDE 84:116;85:117;84,46,109,100:1;85,46,109,100:2 0 1 0 1 84 85 85 84 - 84,46,109,100" =
  "REFUSE indexing | 85 1 indexing | 85 0 indexing"
#guard runLine "CLEAN 32,65,92,66,46,77,68 252" = "65,66"
#guard runLine "UNDO 84:84;85:85 35,32,84 35,32,85,10,120 84 85" = "35,32,84,10,120"
#guard runLine "UNDO 84:84;85:85;86:86 35,32,84 35,32,86 84 85" = "NONE"
#guard runLine "nonsense" = "BAD nonsense"

end AnthologyTitle
