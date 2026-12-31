import AnthologyVersions.Model

namespace AnthologyVersions

def parseKind : String → Option Kind
  | "edit" => some .edit
  | "tick" => some .tick
  | "idle" => some (.trigger .idle)
  | "blur" => some (.trigger .blur)
  | "tab" => some (.trigger .tabSwitch)
  | "quit" => some (.trigger .quit)
  | "close" => some (.trigger .windowClose)
  | "restore" => some (.trigger .beforeRestore)
  | "replace" => some (.trigger .beforeReplace)
  | "manual" => some (.trigger .manual)
  | _ => none

def parseResult : String → Option Result
  | "wrote" => some .wrote
  | "unchanged" => some .unchanged
  | "failed" => some .failed
  | _ => none

def parseBit : String → Option Bool
  | "1" => some true
  | "0" => some false
  | _ => none

def parseMaybe (s : String) : Option (Option Nat) :=
  if s == "-" then some none else s.toNat?.map some

def parseEvent (s : String) : Option Event :=
  match s.splitOn ":" with
  | [kindS, nowS, resultS] => do
    pure ⟨← parseKind kindS, ← nowS.toNat?, ← parseResult resultS⟩
  | _ => none

def parseVersion (s : String) : Option Version :=
  match s.splitOn ":" with
  | [idS, timeS, dayS, restoreS] => do
    pure ⟨← idS.toNat?, ← timeS.toNat?, ← dayS.toNat?, ← parseBit restoreS⟩
  | _ => none

def showBit (b : Bool) : String := if b then "1" else "0"

def showMaybe (n : Option Nat) : String := (n.map toString).getD "-"

def showAnswer (c : Config) (took : Bool) (s : State) : String :=
  String.intercalate ":"
    [showBit took, showBit s.dirty, showBit s.wanted, toString s.waited, toString s.age,
      showMaybe (wake c s)]

def cadenceAnswers (c : Config) : State → List Event → List String
  | _, [] => []
  | s, e :: es =>
    let next := step c s e
    showAnswer c (taken .correct c s e) next :: cadenceAnswers c next es

def showSession (s : Session) : String :=
  String.intercalate "," (s.versions.map fun v => toString v.id) ++ "/" ++
    showMaybe (s.baseline.map Version.id)

def runLine (line : String) : String :=
  let answer := match (line.splitOn " ").filter (· ≠ "") with
    | "CADENCE" :: intervalS :: nowS :: lastS :: eventSs => do
      let c : Config := { interval := ← intervalS.toNat? }
      let es ← eventSs.mapM parseEvent
      pure (String.intercalate " " (cadenceAnswers c (start c (← nowS.toNat?) (← parseMaybe lastS)) es))
    | "SESSIONS" :: gapS :: versionSs => do
      let c : Config := { gap := ← gapS.toNat? }
      pure (String.intercalate " " ((sessions c (← versionSs.mapM parseVersion)).map showSession))
    | _ => none
  answer.getD ("BAD " ++ line)

#guard runLine "CADENCE 10 0 0 edit:5:wrote blur:6:wrote tick:9:wrote tick:10:wrote" ==
  "0:1:0:5:0:10 0:1:1:6:1:4 0:1:1:9:4:1 1:0:0:0:0:-"

#guard runLine "CADENCE 10 100 - edit:100:wrote quit:101:failed tick:50:wrote tick:60:unchanged" ==
  "0:1:0:10:0:10 1:1:0:0:1:10 0:1:0:0:1:10 1:0:0:10:0:-"

#guard runLine "SESSIONS 30 9:200:1:0 8:190:1:0 7:185:1:1 6:100:1:0" == "9,8/7 7/6 6/-"

#guard runLine "SESSIONS 30" == ""

#guard runLine "SESSIONS 30 x" == "BAD SESSIONS 30 x"

end AnthologyVersions
