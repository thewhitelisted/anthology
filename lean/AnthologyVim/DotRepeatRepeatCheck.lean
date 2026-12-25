import AnthologyVim.DotRepeatExamples

namespace AnthologyVim.Examples

def refCharEnd (d : Doc) (c : Nat × Nat) (e : ChangeExtent) : Nat × Nat :=
  if e.lines = 0 then (c.1, min (c.2 + e.lastClusters) (d.lineLen c.1))
  else if c.1 + e.lines < d.length then (c.1 + e.lines, min e.lastClusters (d.lineLen (c.1 + e.lines)))
  else d.endPos

def refVisualRepeat (d : Doc) (c : Nat × Nat) (e : ChangeExtent) (linewise : Bool) (op : PlanOp)
    (ins : List Char) : List Char :=
  if linewise then
    let last := min (c.1 + e.lines) (d.length - 1)
    let j := if last + 1 < d.length then d.index (last + 1, 0) else d.flat.length
    applyOp op true d.flat (d.index (c.1, 0)) j ins
  else applyOp op false d.flat (d.index c) (d.index (refCharEnd d c e)) ins

def repeatExtents : List ChangeExtent :=
  (List.range 3).flatMap fun l => (List.range 4).map fun m => { lines := l, lastClusters := m }

def repeatOps : List (PlanOp × List Char) :=
  [(.delete, []), (.change, ['日', 'x']), (.indent, []), (.dedent, []), (.toggleCase, [])]

def repeatHolds (p : DotPolicy) (cs : List Char) : Bool :=
  let d := docOf cs
  let buf := dotBuf cs
  d.positions.all fun c => repeatExtents.all fun e => [false, true].all fun lw =>
    repeatOps.all fun (op, ins) =>
      let vd : VisualDot := { op := visualOpOf op ins, linewise := lw, extent := e }
      let caret := d.offset c
      let pl := (dotWith p buf (.visual vd) caret (some 2)).1
      applyPlan cs pl ins = refVisualRepeat d c e lw op ins &&
      pl.inserted = (ins.map Char.utf8Size).sum &&
      decide (CharRepeatCase p buf vd caret) &&
      decide (CharRepeatSelectionCase p buf vd caret) &&
      decide (LineRepeatCase p buf vd caret) &&
      decide (VisualCountCase p buf vd caret (some 3))

def repeatTexts : List (List Char) := dotTexts 2 3

#guard repeatTexts.length = 2379
#guard repeatTexts.all (repeatHolds .correct)
#guard !repeatTexts.all (repeatHolds { changeKeepsText := false })
#guard !repeatTexts.all (repeatHolds { linewiseClampsAtEnd := false })
#guard !repeatTexts.all (repeatHolds { visualIgnoresCount := false })
#guard !repeatTexts.all (repeatHolds { extent := { clampsAtLineEnd := false } })
#guard !repeatTexts.all (repeatHolds { extent := { overflowAdvances := false } })
#guard !repeatTexts.all (repeatHolds { extent := { multiLineClamps := false } })
#guard !repeatTexts.all (repeatHolds { extent := { multiLineFromLineStart := false } })
#guard !repeatTexts.all (repeatHolds { extent := { clampsAtBufferEnd := false } })

end AnthologyVim.Examples
