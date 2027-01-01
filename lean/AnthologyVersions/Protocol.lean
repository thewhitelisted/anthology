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
  | "changed" => some (.finished .treeChanged)
  | "same" => some (.finished .treeSame)
  | "failed" => some (.finished .error)
  | _ => none

def parseBit : String → Option Bool
  | "1" => some true
  | "0" => some false
  | _ => none

def parseMaybe (s : String) : Option (Option Nat) :=
  if s == "-" then some none else s.toNat?.map some

def parseEvent (s : String) : Option Event :=
  match s.splitOn ":" with
  | [kindS, nowS] => do
    pure ⟨← parseKind kindS, ← nowS.toNat?⟩
  | _ => none

def parseVersion (s : String) : Option Version :=
  match s.splitOn ":" with
  | [idS, timeS, dayS, restoreS] => do
    pure ⟨← idS.toNat?, ← timeS.toNat?, ← dayS.toNat?, ← parseBit restoreS⟩
  | _ => none

def showBit (b : Bool) : String := if b then "1" else "0"

def showMaybe (n : Option Nat) : String := (n.map toString).getD "-"

def showPurpose : Option Purpose → String
  | none => "-"
  | some .changes => "c"
  | some .restorePoint => "r"

def showAnswer (c : Config) (x : Entry) (s : State) : String :=
  String.intercalate ":"
    [showPurpose x.began, showPurpose x.recorded, showBit x.mayRestore, showMaybe (wake c s)]

def cadenceAnswers (c : Config) : State → List Event → List String
  | _, [] => []
  | s, e :: es =>
    let next := step c s e
    showAnswer c (entryWith .correct c s e) next :: cadenceAnswers c next es

def showBaseline : Baseline → String
  | .version v => toString v.id
  | .beginning => "-"
  | .notLoaded => "?"

def showSession (s : List Version × Baseline) : String :=
  String.intercalate "," (s.1.map fun v => toString v.id) ++ "/" ++ showBaseline s.2

def runLine (line : String) : String :=
  let answer := match (line.splitOn " ").filter (· ≠ "") with
    | "CADENCE" :: intervalS :: nowS :: lastS :: eventSs => do
      let c : Config := { interval := ← intervalS.toNat? }
      let es ← eventSs.mapM parseEvent
      pure (String.intercalate " " (cadenceAnswers c (start c ⟨← nowS.toNat?, ← parseMaybe lastS⟩) es))
    | "SESSIONS" :: gapS :: moreS :: versionSs => do
      let c : Config := { gap := ← gapS.toNat? }
      pure (String.intercalate " " 
        ((pageWith .correct c (← parseBit moreS) (← versionSs.mapM parseVersion)).map showSession))
    | _ => none
  answer.getD ("BAD " ++ line)

#guard runLine "CADENCE 10 0 0 edit:5 blur:6 tick:9 tick:10 edit:11 changed:12 quit:13" ==
  "-:-:0:10 -:-:0:4 -:-:0:1 c:-:0:- -:-:0:- -:c:0:9 c:-:0:-"

#guard runLine "CADENCE 10 0 - restore:1 same:2 restore:3 failed:4" ==
  "r:-:0:- -:r:1:- r:-:0:- -:-:0:-"

#guard runLine "SESSIONS 30 0 9:200:1:0 8:190:1:0 7:185:1:1 6:100:1:0" == "9,8/7 7/6 6/-"

#guard runLine "SESSIONS 30 1 9:200:1:0 6:100:1:0" == "9/6 6/?"

#guard runLine "SESSIONS 30 0" == ""

#guard runLine "SESSIONS 30 0 x" == "BAD SESSIONS 30 0 x"

end AnthologyVersions
