import AnthologyVim

open AnthologyVim

private def parseBool (s : String) : Option Bool :=
  match s with
  | "0" | "false" => some false
  | "1" | "true" => some true
  | _ => none

private def showBool (b : Bool) : String :=
  if b then "1" else "0"

private def parseMode (s : String) : Option Mode :=
  match s with
  | "normal" => some .normal
  | "insert" => some .insert
  | "vchar" => some (.visual .char)
  | "vline" => some (.visual .line)
  | "vblock" => some (.visual (.block false))
  | "op" => some .operatorPending
  | "replace" => some .replace
  | "search" => some .search
  | "cmd" => some .commandLine
  | _ => none

private def showMode : Mode → String
  | .normal => "normal"
  | .insert => "insert"
  | .visual .char => "vchar"
  | .visual .line => "vline"
  | .visual (.block _) => "vblock"
  | .operatorPending => "op"
  | .replace => "replace"
  | .search => "search"
  | .commandLine => "cmd"

private def parseEscKey (s : String) : Option Key :=
  match s with
  | "esc" => some Key.esc
  | "ctrl_lb" => some Key.ctrlLeftBracket
  | "ctrl_c" => some Key.ctrlC
  | _ => none

private def runEsc (args : List String) : Option String := do
  let [clearS, modeS, confS, pendS, searchS, sessS, keyS] := args | none
  let cfg : VimConfig := { clearSearchOnEsc := ← parseBool clearS }
  let mode ← parseMode modeS
  let conf ← parseBool confS
  let pend ← parseBool pendS
  let search ← parseBool searchS
  let sess ← parseBool sessS
  let key ← parseEscKey keyS
  let pending : PendingState :=
    if pend then
      { prefixKeys := [{ code := .char 'g' }], whichKeyOpen := true }
    else
      .empty
  let st : ModalState :=
    { mode := mode
      confirmActive := conf
      pending := pending
      searchHighlightActive := search
      undoSessionOpen := sess }
  let res := stepEsc cfg st key
  let closedEff := res.effects.contains (.buffer .closeUndoSession)
  pure <| String.intercalate " "
    [ showBool res.consumed
    , showMode res.state.mode
    , showBool res.state.confirmActive
    , showBool res.state.pending.isActive
    , showBool res.state.searchHighlightActive
    , showBool res.state.undoSessionOpen
    , showBool closedEff
    ]

private def parseLineSpec (s : String) : Option LineSpec := do
  let [clustersS, brkS] := s.splitOn "|" | none
  let brk ← brkS.toNat?
  let clusters ←
    if clustersS.isEmpty then
      some []
    else
      (clustersS.splitOn "+").mapM String.toNat?
  pure { clusters := clusters, breakLen := brk }

private def parseSelKind (s : String) : Option SelectionKind :=
  match s with
  | "excl" => some .exclusive
  | "vchar" => some (.visual .char)
  | "vline" => some (.visual .line)
  | "vblock0" => some (.visual (.block false))
  | "vblock1" => some (.visual (.block true))
  | _ => none

private def runSel (args : List String) : Option String := do
  let [linesS, kindS, ancS, headS] := args | none
  let lines ← (linesS.splitOn ",").mapM parseLineSpec
  let buf : BufferModel := { lines := lines }
  let kind ← parseSelKind kindS
  let anchor ← ancS.toNat?
  let head ← headS.toNat?
  let sel : Selection := { anchor := anchor, head := head, kind := kind }
  match selectionRanges buf sel with
  | none => pure "NONE"
  | some rs =>
    let parts := rs.map fun r => s!"{r.start}:{r.end_}"
    if parts.isEmpty then pure "OK"
    else pure ("OK " ++ String.intercalate "," parts)

private def parseDocLine (s : String) : Option DocLine := do
  let [a, b, bl] := s.splitOn ":" | none
  pure { start := ← a.toNat?, end_ := ← b.toNat?, isBlank := ← parseBool bl }

private def parseHeading (s : String) : Option HeadingInfo := do
  let [a, b, lv] := s.splitOn ":" | none
  pure { start := ← a.toNat?, end_ := ← b.toNat?, level := ← lv.toNat? }

private def parseObjKind (s : String) : Option ObjectKind :=
  match s with
  | "math" => some .math
  | "link" => some .link
  | "code" => some .fencedCode
  | "section" => some .section
  | "task" => some .openTask
  | _ => none

private def parseTextObj (s : String) : Option TextObject := do
  let [kS, os, oe, is_, ie] := s.splitOn ":" | none
  pure
    { kind := ← parseObjKind kS
      outer := { start := ← os.toNat?, end_ := ← oe.toNat? }
      inner := { start := ← is_.toNat?, end_ := ← ie.toNat? } }

private def parseOptList {α : Type} (f : String → Option α) (s : String) : Option (List α) :=
  if s == "-" then some [] else (s.splitOn ",").mapM f

private def showOptSpan : Option ByteRange → String
  | none => "NONE"
  | some r => s!"SPAN {r.start}:{r.end_}"

private def showOptPos : Option Nat → String
  | none => "NONE"
  | some p => s!"POS {p}"

private def runObj (args : List String) : Option String := do
  let [lenS, linesS, headsS, objsS, query, curS] := args | none
  let doc : DocModel :=
    { len := ← lenS.toNat?
      lines := ← parseOptList parseDocLine linesS
      headings := ← parseOptList parseHeading headsS
      objects := ← parseOptList parseTextObj objsS }
  let cur ← curS.toNat?
  match query with
  | "ih" => pure (showOptSpan (resolveSection doc .inner cur))
  | "ah" => pure (showOptSpan (resolveSection doc .around cur))
  | "i$" => pure (showOptSpan (resolveInline doc .math .inner cur))
  | "a$" => pure (showOptSpan (resolveInline doc .math .around cur))
  | "il" => pure (showOptSpan (resolveInline doc .link .inner cur))
  | "al" => pure (showOptSpan (resolveInline doc .link .around cur))
  | "ic" => pure (showOptSpan (resolveFencedCode doc .inner cur))
  | "ac" => pure (showOptSpan (resolveFencedCode doc .around cur))
  | "next_h" => pure (showOptPos (structuralJump doc .section .next cur))
  | "prev_h" => pure (showOptPos (structuralJump doc .section .prev cur))
  | _ => none

private def parseBytes (s : String) : Option (List Nat) :=
  if s == "-" || s.isEmpty then some []
  else (s.splitOn ",").mapM String.toNat?

private def showBytes (bs : List Nat) : String :=
  if bs.isEmpty then "-"
  else String.intercalate "," (bs.map toString)

private def parseEditAction (s : String) : Option EditAction :=
  if s == "enter" then some .enterInsert
  else if s == "exit" then some .exitInsert
  else if s == "yank" then some (.nonMutating .yank)
  else if s == "motion" then some (.nonMutating .motion)
  else if s == "dot" then some .dotRepeat
  else if let some rest := s.dropPrefix? "type:" then
    (parseBytes rest.toString).map .typeBytes
  else if let some rest := s.dropPrefix? "picker:" then
    (parseBytes rest.toString).map .commitPickerBytes
  else
    none

private def runEdit (args : List String) : Option String := do
  let roS :: initS :: actSs := args | none
  let ro ← parseBool roS
  let initBytes ← parseBytes initS
  let acts ← actSs.mapM parseEditAction
  let initBuf : UndoBuffer := { text := initBytes }
  let res := runEditActionsWith .correct ro {} acts
  match applyEditEffsWith .correct initBuf res.effects with
  | .error _ => pure "ERR"
  | .ok buf' =>
    pure <| String.intercalate " "
      [ showMode res.engine.mode
      , showBool res.engine.undoSessionOpen
      , toString buf'.undoStack.length
      , showBytes buf'.text
      , showBytes buf'.undo.text
      ]

private def parseFacts (s : String) : Option ClusterFacts :=
  match s.toList.map (· == '1') with
  | [e, pr, m, t, w, sp] =>
    some { firstEmoji := e, firstPresentation := pr, emojiMark := m, textSelector := t,
           firstWord := w, firstSpace := sp }
  | _ => none

private def parseClassedCluster (s : String) : Option (Nat × ClusterFacts) := do
  let [wS, fS] := s.splitOn "." | none
  pure (← wS.toNat?, ← parseFacts fS)

private def parseClassedLine (s : String) : Option ClassedLine := do
  let [clustersS, brkS] := s.splitOn "|" | none
  let brk ← brkS.toNat?
  let clusters ←
    if clustersS.isEmpty then some [] else (clustersS.splitOn "+").mapM parseClassedCluster
  pure { clusters := clusters, breakLen := brk }

private def showOptRange : Option ByteRange → String
  | none => "NONE"
  | some r => s!"OK {r.start}:{r.end_}"

private def runUnit (word : Bool) (args : List String) : Option String := do
  let [linesS, atS] := args | none
  let lines ← (linesS.splitOn ",").mapM parseClassedLine
  let b : ClassedBuffer := { lines := lines }
  let at_ ← atS.toNat?
  pure (showOptRange (if word then b.wordAt at_ else b.lineAt at_))

private def parseEmphasisSpan (s : String) : Option EmphasisSpan := do
  let [a, b, c, d] := s.splitOn ":" | none
  pure { span := ⟨← a.toNat?, ← b.toNat?⟩, content := ⟨← c.toNat?, ← d.toNat?⟩ }

private def runEmphasisWord (args : List String) : Option String := do
  let [linesS, spansS, atS] := args | none
  let lines ← (linesS.splitOn ",").mapM parseClassedLine
  let spans ← parseOptList parseEmphasisSpan spansS
  let b : ClassedBuffer := { lines := lines }
  pure (showOptRange (b.emphasisWordAt spans (← atS.toNat?)))

private def runSpan (args : List String) : Option String := do
  let [os, oe, ts, te] := args | none
  let s := spanningUnits ⟨← os.toNat?, ← oe.toNat?⟩ ⟨← ts.toNat?, ← te.toNat?⟩
  pure s!"{s.anchor} {s.head}"

private def parseVisualKind (s : String) : Option VisualKind :=
  match s with
  | "char" => some .char
  | "line" => some .line
  | "block" => some (.block false)
  | _ => none

private def showSelKind : SelectionKind → String
  | .exclusive => "excl"
  | .visual .char => "vchar"
  | .visual .line => "vline"
  | .visual (.block _) => "vblock"

private def modalFrom (modeS confS pendS : String) : Option ModalState := do
  let mode ← parseMode modeS
  let conf ← parseBool confS
  let pend ← parseBool pendS
  let pending : PendingState :=
    if pend then { prefixKeys := [{ code := .char 'g' }], whichKeyOpen := true } else .empty
  pure { mode := mode, confirmActive := conf, pending := pending }

private def showVisualResult : Option (ModalState × Selection) → String
  | none => "NONE"
  | some (st, sel) =>
    String.intercalate " "
      [ "OK", showMode st.mode, showBool st.pending.isActive, showBool st.confirmActive
      , toString sel.anchor, toString sel.head, showSelKind sel.kind ]

private def runEnterVisual (args : List String) : Option String := do
  let [modeS, confS, pendS, kindS, ancS, headS] := args | none
  let st ← modalFrom modeS confS pendS
  let kind ← parseVisualKind kindS
  let sel : Selection := { anchor := ← ancS.toNat?, head := ← headS.toNat?, kind := .exclusive }
  pure (showVisualResult (enterVisual st kind sel))

private def runLeaveVisual (args : List String) : Option String := do
  let [modeS, confS, pendS, atS] := args | none
  let st ← modalFrom modeS confS pendS
  pure (showVisualResult (leaveVisual st (← atS.toNat?)))

private def parseBufferModel (s : String) : Option BufferModel := do
  let lines ← (s.splitOn ",").mapM parseLineSpec
  pure { lines := lines }

private def runExtentRecord (args : List String) : Option String := do
  let [linesS, aS, bS] := args | none
  let buf ← parseBufferModel linesS
  let ext := recordExtent buf ⟨← aS.toNat?, ← bS.toNat?⟩
  pure s!"{ext.lines} {ext.lastClusters}"

private def runExtentEnd (args : List String) : Option String := do
  let [linesS, linesN, lastN, caretS] := args | none
  let buf ← parseBufferModel linesS
  pure (toString (extentEnd buf ⟨← linesN.toNat?, ← lastN.toNat?⟩ (← caretS.toNat?)))

private def runTypeOver (args : List String) : Option String := do
  let [linesS, modeS, aS, bS, nS] := args | none
  let buf ← parseBufferModel linesS
  let mode ← parseMode modeS
  match typeOverSelectionWith .correct buf mode ⟨← aS.toNat?, ← bS.toNat?⟩ (← nS.toNat?) with
  | none => pure "NONE"
  | some (m, ch) => pure s!"{showMode m} {ch.extent.lines} {ch.extent.lastClusters} {ch.insertedLen}"

private def runEscLand (args : List String) : Option String := do
  let [linesS, tS] := args | none
  let buf ← parseBufferModel linesS
  pure (toString (escLand buf (← tS.toNat?)))

private def showOptRepeat : Option InsertRepeat → String
  | none => "NONE"
  | some r => s!"REP {r.at_}:{r.bytes}:{r.copies}:{showBool r.overwrite}"

private def runEscExit (args : List String) : Option String := do
  let [clearS, modeS, confS, pendS, searchS, sessS, keyS, caretS, typedS, countS] := args | none
  let cfg : VimConfig := { clearSearchOnEsc := ← parseBool clearS }
  let mode ← parseMode modeS
  let conf ← parseBool confS
  let pend ← parseBool pendS
  let search ← parseBool searchS
  let sess ← parseBool sessS
  let key ← parseEscKey keyS
  let pending : PendingState :=
    if pend then
      { prefixKeys := [{ code := .char 'g' }], whichKeyOpen := true }
    else
      .empty
  let st : ModalState :=
    { mode := mode
      confirmActive := conf
      pending := pending
      searchHighlightActive := search
      undoSessionOpen := sess }
  let x : InsertExit :=
    { caret := ← caretS.toNat?
      typed := ← typedS.toNat?
      count := ← countS.toNat? }
  let res := escExit cfg st key x
  pure <| String.intercalate " "
    [ showBool res.modal.consumed
    , showMode res.modal.state.mode
    , showBool res.modal.state.pending.isActive
    , showOptRepeat res.again
    , showOptPos res.target
    ]

private def parseDotVisualOp (opS typedS : String) : Option VisualOp := do
  let n ← typedS.toNat?
  match opS with
  | "del" => some .delete
  | "chg" => some (.change n)
  | "ind" => some .indent
  | "ded" => some .dedent
  | "tog" => some .toggleCase
  | _ => none

private def showPlanOp : PlanOp → String
  | .delete => "del"
  | .change => "chg"
  | .indent => "ind"
  | .dedent => "ded"
  | .toggleCase => "tog"
  | .overwrite => "ovr"

private def parseOrigin (s : String) : Option SelectionOrigin :=
  match s with
  | "kbd" => some .keyboard
  | "mouse" => some .mouse
  | _ => none

private def parseNatList (s : String) : Option (List Nat) :=
  if s == "-" || s.isEmpty then some []
  else (s.splitOn ",").mapM String.toNat?

private def showNatList (xs : List Nat) : String :=
  if xs.isEmpty then "-"
  else String.intercalate "," (xs.map toString)

private def parseOptCount (s : String) : Option (Option Nat) :=
  if s == "-" then some none else (s.toNat?).map some

private def parseReplaceKey (s : String) : Option ReplaceKey :=
  if s == "B" then some .backspace
  else if let some rest := s.dropPrefix? "T:" then
    (rest.toString.toNat?).map .type
  else none

private def showSessionEdit : SessionEdit → String
  | .typeOver r w => s!"T:{r.start}:{r.end_}:{w}"
  | .restore r none => s!"R:{r.start}:{r.end_}:-"
  | .restore r (some o) => s!"R:{r.start}:{r.end_}:{o.start}:{o.end_}"

private def runDotVisualRecord (args : List String) : Option String := do
  let [linesS, kindS, ancS, headS, opS, typedS, origS] := args | none
  let buf ← parseBufferModel linesS
  let kind ← parseSelKind kindS
  let sel : Selection := { anchor := ← ancS.toNat?, head := ← headS.toNat?, kind := kind }
  let op ← parseDotVisualOp opS typedS
  let orig ← parseOrigin origS
  match recordVisual buf sel op orig with
  | none => pure "NONE"
  | some d =>
    pure <| String.intercalate " "
      [ "OK", showBool d.linewise, toString d.extent.lines, toString d.extent.lastClusters
      , toString d.op.typed ]

private def runDotVisualRepeat (args : List String) : Option String := do
  let [linesS, opS, typedS, lwS, extLinesS, extLastS, caretS, countS] := args | none
  let buf ← parseBufferModel linesS
  let op ← parseDotVisualOp opS typedS
  let lw ← parseBool lwS
  let ext : ChangeExtent := { lines := ← extLinesS.toNat?, lastClusters := ← extLastS.toNat? }
  let caret ← caretS.toNat?
  let count ← parseOptCount countS
  let (pl, _) := dot buf (.visual { op := op, linewise := lw, extent := ext }) caret count
  pure <| String.intercalate " "
    [ showPlanOp pl.op, showBool pl.linewise, s!"{pl.range.start}:{pl.range.end_}"
    , toString pl.inserted ]

private def runDotReplaceRun (args : List String) : Option String := do
  let [linesS, caretS, keysS] := args | none
  let buf ← parseBufferModel linesS
  let caret ← caretS.toNat?
  let keys ← parseOptList parseReplaceKey keysS
  let (s, edits) := runReplaceWith .correct buf (.begin caret) keys
  let editsS := if edits.isEmpty then "-" else String.intercalate "," (edits.map showSessionEdit)
  pure <| String.intercalate " "
    [ toString s.caret, toString s.next, showNatList (s.netWith .correct), editsS ]

private def runDotReplaceExit (args : List String) : Option String := do
  let [linesS, caretS, netS, countS] := args | none
  let after ← parseBufferModel linesS
  let caret ← caretS.toNat?
  let net ← parseNatList netS
  let count ← countS.toNat?
  let units : List ReplaceUnit := net.reverse.map fun w => { typed := w, restores := none }
  let sess : ReplaceSession := { caret := caret, next := caret, units := units, keys := net }
  let prev : Option DotRecord := some (.replace { typed := [99], count := 7 })
  let (plan, rec) := replaceExitWith .correct after sess count prev
  let planS := match plan with
    | none => "NONE"
    | some pl => s!"PLAN:{pl.range.start}:{pl.range.end_}:{pl.inserted}"
  let recS := match rec with
    | some (.replace r) =>
      if r.typed == [99] && r.count == 7 then "PREV" else s!"NEW:{r.count}"
    | _ => "OTHER"
  pure s!"{planS} {recS}"

private def runDotReplaceDot (args : List String) : Option String := do
  let [linesS, typedS, storedS, caretS, countS] := args | none
  let buf ← parseBufferModel linesS
  let typed ← parseNatList typedS
  let stored ← storedS.toNat?
  let caret ← caretS.toNat?
  let count ← parseOptCount countS
  let (pl, rec') := dot buf (.replace { typed := typed, count := stored }) caret count
  let newCount := match rec' with
    | .replace r => r.count
    | _ => stored
  pure s!"{pl.range.start}:{pl.range.end_} {pl.inserted} {newCount}"

def runLine (line : String) : String :=
  let words := (line.splitOn " ").filter (· ≠ "")
  let result := match words with
    | "ESC" :: args => runEsc args
    | "ESCLAND" :: args => runEscLand args
    | "ESCEXIT" :: args => runEscExit args
    | "SEL" :: args => runSel args
    | "OBJ" :: args => runObj args
    | "EDIT" :: args => runEdit args
    | "WORD" :: args => runUnit true args
    | "LINEU" :: args => runUnit false args
    | "EMPHWORD" :: args => runEmphasisWord args
    | "SPAN" :: args => runSpan args
    | "ENTERV" :: args => runEnterVisual args
    | "LEAVEV" :: args => runLeaveVisual args
    | "XREC" :: args => runExtentRecord args
    | "XEND" :: args => runExtentEnd args
    | "XTYPE" :: args => runTypeOver args
    | "DOTVREC" :: args => runDotVisualRecord args
    | "DOTVREP" :: args => runDotVisualRepeat args
    | "DOTRRUN" :: args => runDotReplaceRun args
    | "DOTREXIT" :: args => runDotReplaceExit args
    | "DOTRDOT" :: args => runDotReplaceDot args
    | _ => none
  result.getD ("BAD " ++ line)

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  stdout.putStrLn (runLine line.trimAsciiEnd.toString)
  stdout.flush
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
