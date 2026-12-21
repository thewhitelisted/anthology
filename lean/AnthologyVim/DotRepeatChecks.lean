import AnthologyVim.DotRepeatExamples

namespace AnthologyVim.Examples

def refExtent (d : Doc) (a h : Nat × Nat) (kind : VisualKind) : ChangeExtent :=
  let (lo, hi) := if posBefore h a then (h, a) else (a, h)
  if kind = .line then { lines := hi.1 - lo.1, lastClusters := 0 }
  else
    let e :=
      if hi.2 < d.lineLen hi.1 then (hi.1, hi.2 + 1)
      else if hi.1 + 1 < d.length then (hi.1 + 1, 0)
      else hi
    if e.1 = lo.1 then { lines := 0, lastClusters := e.2 - lo.2 }
    else { lines := e.1 - lo.1, lastClusters := e.2 }

def recordOps : List VisualOp := [.delete, .change 3, .indent, .dedent]

def recordHolds (p : DotPolicy) (cs : List Char) : Bool :=
  let d := docOf cs
  let buf := dotBuf cs
  let ps := d.positions
  ps.all fun a => ps.all fun h => [VisualKind.char, .line].all fun kind =>
    let sel : Selection := { anchor := d.offset a, head := d.offset h, kind := .visual kind }
    let want := refExtent d a h kind
    recordOps.all fun op =>
      decide (IgnoresOriginCase p buf sel op) &&
      decide (VisualLineRecordsCase p buf sel op .keyboard) &&
      [SelectionOrigin.keyboard, .mouse].all fun o =>
        recordVisualWith p buf sel op o = some { op := op, linewise := kind == .line, extent := want } &&
        match selectionRanges buf sel with
        | some [r] =>
          decide (VisualCharRecordsCase p buf sel op o r) &&
          decide (ChangeIsTypeOverCase p buf sel op.typed o r)
        | _ => false

def recordTexts : List (List Char) := dotTexts 3 2

#guard recordTexts.length = 1640
#guard recordTexts.all (recordHolds .correct)
#guard !recordTexts.all (recordHolds { recordsVisual := false })
#guard !recordTexts.all (recordHolds { mouseRecords := false })
#guard !recordTexts.all (recordHolds { countsClusters := false })
#guard !recordTexts.all (recordHolds { includesHeadCluster := false })
#guard !recordTexts.all (recordHolds { linewiseCountsSpan := false })
#guard !recordTexts.all (recordHolds { shiftKeepsLines := false })

def refSession (d : Doc) (c : Nat × Nat) (keys : List Char) : List Char × List Char :=
  let fin := keys.foldl (fun (acc : Nat × List (Char × Bool)) k =>
    if k = '\x08' then
      match acc.2.getLast? with
      | none => acc
      | some (_, used) => (if used then acc.1 - 1 else acc.1, acc.2.dropLast)
    else if c.2 + acc.1 < d.lineLen c.1 then (acc.1 + 1, acc.2 ++ [(k, true)])
    else (acc.1, acc.2 ++ [(k, false)])) (0, [])
  let typed := fin.2.map (·.1)
  (d.flat.take (d.index c) ++ typed ++ d.flat.drop (d.index (c.1, c.2 + fin.1)), typed)

def refOverwrite (d : Doc) (c : Nat × Nat) (ins : List Char) (n : Nat) : List Char :=
  d.flat.take (d.index c) ++ ins ++ d.flat.drop (d.index (c.1, min (c.2 + n) (d.lineLen c.1)))

def sessionKeys : Nat → List (List Char)
  | 0 => [[]]
  | n + 1 => [] :: (['x', '日', '\x08'].flatMap fun k => (sessionKeys n).map (k :: ·))

def sessionHolds (p : DotPolicy) (cs : List Char) : Bool :=
  let d := docOf cs
  let start := dotBuf cs
  d.positions.all fun c => (sessionKeys 4).eraseDups.all fun keys =>
    let run := runSessionWith p cs (d.index c) keys
    let (refText, refTyped) := refSession d c keys
    let s := run.session
    let after := dotBuf run.text
    let prev : Option DotRecord := some (.replace { typed := [1], count := 1 })
    run.text = refText &&
    s.netWith p = refTyped.map Char.utf8Size &&
    decide (NetTextCase p start (d.offset c) (keys.map keyOf)) &&
    decide (BackspaceAtStartCase p start s) &&
    [1, 3].all (fun w => decide (BackspaceUndoesCase p start s w)) &&
    [1, 2, 3].all fun k =>
      decide (CountedExitCase p after s k prev) &&
      let exit := replaceExitWith p after s k prev
      let counted := match exit.1 with
        | some pl => applyPlan run.text pl (List.replicate (k - 1) refTyped).flatten
        | none => run.text
      let caretPos := (c.1, c.2 + refTyped.length)
      let wantCounted :=
        if refTyped.isEmpty then refText
        else refOverwrite (docOf refText) caretPos (List.replicate (k - 1) refTyped).flatten
          ((k - 1) * refTyped.length)
      let viaDot :=
        if refTyped.isEmpty then run.text
        else applyPlan run.text
          (dot after (.replace { typed := refTyped.map Char.utf8Size, count := 1 }) (d.offset c) (some k)).1
          (List.replicate k refTyped).flatten
      counted = wantCounted && counted = viaDot &&
      exit.2 = (if refTyped.isEmpty then prev
        else some (.replace { typed := refTyped.map Char.utf8Size, count := k }))

def dotSessionTexts : List (List Char) := dotTexts 2 2

#guard dotSessionTexts.length = 182
#guard (sessionKeys 4).eraseDups.length = 121
#guard dotSessionTexts.all (sessionHolds .correct)
#guard !dotSessionTexts.all (sessionHolds { backspaceClamped := false })
#guard !dotSessionTexts.all (sessionHolds { backspaceRestores := false })
#guard !dotSessionTexts.all (sessionHolds { recordsNetText := false })
#guard !dotSessionTexts.all (sessionHolds { countedSessionOverwrites := false })

def netWords : List (List Char) :=
  [['x'], ['日'], ['x', 'x'], ['x', '日'], ['日', 'x'], ['日', '日']]

def replaceDotHolds (p : DotPolicy) (cs : List Char) : Bool :=
  let d := docOf cs
  let buf := dotBuf cs
  d.positions.all fun c => netWords.all fun net => [1, 2, 3].all fun stored =>
    let r : ReplaceDot := { typed := net.map Char.utf8Size, count := stored }
    let caret := d.offset c
    decide (ReplaceRepeatCase p buf r caret) &&
    (match buf.lineBounds[buf.lineOf caret]?, buf.lines[buf.lineOf caret]? with
      | some lb, some l => decide (ReplaceLineEndCase p buf r caret lb l)
      | _, _ => false) &&
    [1, 2, 3].all (fun k => decide (ReplaceCountCase p buf r caret k)) &&
    [none, some 1, some 2, some 3].all fun k =>
      let copies := k.getD stored
      let (pl, r') := dotWith p buf (.replace r) caret k
      applyPlan cs pl (List.replicate copies net).flatten = refOverwrite d c (List.replicate copies net).flatten
        (copies * net.length) &&
      r' = .replace { r with count := copies }

#guard dotSessionTexts.all (replaceDotHolds .correct)
#guard !dotSessionTexts.all (replaceDotHolds { replaceOverwrites := false })
#guard !dotSessionTexts.all (replaceDotHolds { overwriteStopsAtLineEnd := false })
#guard !dotSessionTexts.all (replaceDotHolds { replaceCountsClusters := false })
#guard !dotSessionTexts.all (replaceDotHolds { countRepeatsText := false })
#guard !dotSessionTexts.all (replaceDotHolds { countIsKept := false })

end AnthologyVim.Examples
