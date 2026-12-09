import AnthologyParse.FlatTheorems
import AnthologyParse.CoverWrong
import AnthologyParse.BlocksWrong

namespace AnthologyParse.Model

def sampleNestedLines : List (List Char) := toLines "> - a\n> - b\n".toList

def sampleNestedForest : List Tree := build sampleNestedLines

def sampleNestedFlat : FlatTree := buildFlat sampleNestedLines

def tabEx5 : List Char := "-\t\tfoo\n".toList
def tabEx6 : List Char := "  -\t\tfoo\n".toList
def tabEx7 : List Char := ">\t\tfoo\n".toList

def indentedLinesOf (s : List Char) : List LineSpan :=
  ((buildFlatText s).nodes.filter fun n => n.tag == .indented).flatMap (·.lines)

theorem tab_ex5_witness :
    WfFlat (buildFlatText tabEx5) ∧
      (indentedLinesOf tabEx5).map (·.leftover) = [2] ∧
      (indentedLinesOf tabEx5).map (LineSpan.render tabEx5) = ["  foo".toList] := by
  decide +kernel

theorem tab_ex6_witness :
    WfFlat (buildFlatText tabEx6) ∧
      (indentedLinesOf tabEx6).map (·.leftover) = [0] ∧
      (indentedLinesOf tabEx6).map (LineSpan.render tabEx6) = ["foo".toList] := by
  decide +kernel

theorem tab_ex7_witness :
    WfFlat (buildFlatText tabEx7) ∧
      (indentedLinesOf tabEx7).map (·.leftover) = [2] ∧
      (indentedLinesOf tabEx7).map (LineSpan.render tabEx7) = ["  foo".toList] := by
  decide +kernel

def renderDropLeftover (src : List Char) (ls : LineSpan) : List Char :=
  (src.drop ls.start).take (ls.stop - ls.start)

theorem tab_wrong_drop_leftover_fails :
    (indentedLinesOf tabEx5).map (renderDropLeftover tabEx5) ≠ ["  foo".toList] := by
  decide +kernel

theorem wfFlat_witness : WfFlat sampleNestedFlat ∧ sampleNestedFlat.nodes.length = 6 := by
  decide +kernel

theorem wfFlat_acyclic_witness :
    WfFlat sampleNestedFlat ∧ ancestors sampleNestedFlat 3 = [2, 1, 0] := by
  decide +kernel

theorem wfFlat_ofTree_witness :
    Fits 0 (sampleNestedLines.map List.length).sum sampleNestedForest ∧
      WfFlat (ofTree sampleNestedForest) :=
  ⟨build_fits sampleNestedLines, by decide +kernel⟩

def badCycleFlat : FlatTree :=
  ⟨[⟨.para, 0, 2, some 0, none, none, []⟩], some 0⟩

theorem wfFlat_wrong_cycle_fails : ¬ WfFlat badCycleFlat := by
  decide +kernel

def badOverlapFlat : FlatTree :=
  ⟨[⟨.para, 0, 5, none, none, some 1, []⟩, ⟨.para, 3, 7, none, none, none, []⟩], some 0⟩

theorem wfFlat_wrong_overlap_siblings_fails : ¬ WfFlat badOverlapFlat := by
  decide +kernel

def badChildOutsideFlat : FlatTree :=
  ⟨[⟨.quote, 0, 5, none, some 1, none, []⟩, ⟨.para, 0, 6, some 0, none, none, []⟩], some 0⟩

theorem wfFlat_wrong_child_outside_parent_fails : ¬ WfFlat badChildOutsideFlat := by
  decide +kernel

def badParentMismatchFlat : FlatTree :=
  ⟨[⟨.quote, 0, 5, none, some 1, none, []⟩, ⟨.para, 0, 5, none, none, none, []⟩], some 0⟩

theorem wfFlat_wrong_parent_child_mismatch_fails : ¬ WfFlat badParentMismatchFlat := by
  decide +kernel

def badLeftoverFlat : FlatTree :=
  ⟨[⟨.indented, 0, 5, none, none, none, [⟨0, 5, 4⟩]⟩], some 0⟩

theorem wfFlat_wrong_leftover_ge4_fails : ¬ WfFlat badLeftoverFlat := by
  decide +kernel

theorem toTree_ofTree_witness :
    Tree.beq.forestBeq (toTree (ofTree sampleNestedForest)) sampleNestedForest = true := by
  decide +kernel

theorem ofTree_toTree_witness :
    WfFlat sampleNestedFlat ∧ ofTree (toTree sampleNestedFlat) = sampleNestedFlat := by
  decide +kernel

def ofTreeDropChildren (ts : List Tree) : FlatTree :=
  ofTree (ts.map fun t => match t with | .mk tg s e _ ls => .mk tg s e [] ls)

theorem ofTree_wrong_dropChildren_fails :
    ¬ ∀ ts, Tree.beq.forestBeq (toTree (ofTreeDropChildren ts)) ts = true := by
  intro h
  have := h sampleNestedForest
  revert this
  decide +kernel

def toTreeDropSiblings (f : FlatTree) : List Tree :=
  match f.firstRoot with
  | some r => [toTreeAt f r]
  | none => []

def twoRootsFlat : FlatTree := buildFlatText "a\n\nb\n".toList

theorem toTree_wrong_dropSiblings_fails :
    ¬ ∀ f, WfFlat f → ofTree (toTreeDropSiblings f) = f := by
  intro h
  have := h twoRootsFlat (by decide +kernel)
  revert this
  decide +kernel

theorem traversals_witness :
    WfFlat sampleNestedFlat ∧
      (preorder sampleNestedFlat).filterMap (nodeSummary sampleNestedFlat) =
        recPreorder (toTree sampleNestedFlat) ∧
      some ((children sampleNestedFlat 1).filterMap (nodeSummary sampleNestedFlat)) =
        recChildrenAt (toTree sampleNestedFlat) 1 ∧
      (children sampleNestedFlat 1).length = 2 ∧
      some ((ancestors sampleNestedFlat 3).filterMap (nodeSummary sampleNestedFlat)) =
        recAncestorsAt (toTree sampleNestedFlat) 3 ∧
      (ancestors sampleNestedFlat 3).length = 3 := by
  decide +kernel

theorem preorder_wrong_rootsOnly_fails :
    ¬ ∀ f, WfFlat f → (roots f).filterMap (nodeSummary f) = recPreorder (toTree f) := by
  intro h
  have := h sampleNestedFlat (by decide +kernel)
  revert this
  decide +kernel

def childrenFirstOnly (f : FlatTree) (i : Nat) : List Nat :=
  match f.nodes[i]? with
  | some n => match n.firstChild with | some c => [c] | none => []
  | none => []

theorem children_wrong_firstOnly_fails :
    ¬ ∀ f, WfFlat f → ∀ i, i < f.nodes.length →
      some ((childrenFirstOnly f i).filterMap (nodeSummary f)) = recChildrenAt (toTree f) i := by
  intro h
  have := h sampleNestedFlat (by decide +kernel) 1 (by decide +kernel)
  revert this
  decide +kernel

def ancestorsParentOnly (f : FlatTree) (i : Nat) : List Nat :=
  match f.nodes[i]? with
  | some n => match n.parent with | some p => [p] | none => []
  | none => []

theorem ancestors_wrong_parentOnly_fails :
    ¬ ∀ f, WfFlat f → ∀ i, i < f.nodes.length →
      some ((ancestorsParentOnly f i).filterMap (nodeSummary f)) = recAncestorsAt (toTree f) i := by
  intro h
  have := h sampleNestedFlat (by decide +kernel) 3 (by decide +kernel)
  revert this
  decide +kernel

theorem shift_pos_witness :
    WfFlat sampleNestedFlat ∧ ShiftOk 5 sampleNestedFlat ∧ WfFlat (sampleNestedFlat.shift 5) := by
  decide +kernel

theorem shift_neg_witness :
    let f := sampleNestedFlat.shift 5
    WfFlat f ∧ ShiftOk (-2) f ∧ WfFlat (f.shift (-2)) := by
  decide +kernel

def shiftStartOnly (d : Int) (f : FlatTree) : FlatTree :=
  { f with nodes := f.nodes.map fun n => { n with start := (n.start + d).toNat } }

theorem shift_wrong_startOnly_fails :
    ¬ ∀ d f, WfFlat f → ShiftOk d f → WfFlat (shiftStartOnly d f) := by
  intro h
  have := h 20 sampleNestedFlat (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

def shiftIgnoreLines (d : Int) (f : FlatTree) : FlatTree :=
  { f with nodes := f.nodes.map fun n => { n with start := (n.start + d).toNat, stop := (n.stop + d).toNat } }

theorem shift_wrong_ignoreLines_fails :
    ¬ ∀ d f, WfFlat f → ShiftOk d f → WfFlat (shiftIgnoreLines d f) := by
  intro h
  have := h 10 (buildFlatText tabEx7) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

def sampleEdit : LineEdit (List Char) :=
  { keep := ["a\n".toList, "\n".toList]
    oldMid := ["b\n".toList, "\n".toList]
    newMid := ["bb\n".toList, "\n".toList]
    tail := ["c\n".toList] }

theorem reparseFlat_witness :
    2 ≤ sampleEdit.keep.length ∧
      stateBefore sampleEdit.old 2 = State.init ∧
      WfFlat (reparseFlat sampleEdit 2) ∧
      reparseFlat sampleEdit 2 = buildFlat sampleEdit.new := by
  decide +kernel

theorem splice_bounds_witness :
    let old := buildFlat sampleEdit.old
    let fresh := buildFlatAt 3 ["bb\n".toList, "\n".toList]
    WfFlat old ∧ WfFlat fresh ∧ SpliceBounds old 1 fresh (some 2) 1 ∧
      WfFlat (FlatTree.splice old 1 fresh (some 2) 1) := by
  decide +kernel

def spliceNoShift (old : FlatTree) (keep : Nat) (fresh : FlatTree) (resume : Option Nat) (_d : Int) : FlatTree :=
  let pre := old.takeRoots keep
  let suf := match resume with
    | some i => old.dropRoots i
    | none => FlatTree.empty
  (pre.concat fresh).concat suf

theorem splice_wrong_noShift_fails :
    ¬ ∀ old keep fresh resume d, WfFlat old → WfFlat fresh → SpliceBounds old keep fresh resume d →
      WfFlat (spliceNoShift old keep fresh resume d) := by
  intro h
  let old := buildFlat sampleEdit.old
  let fresh := buildFlatAt 3 ["bbbb\n".toList, "\n".toList]
  have := h old 1 fresh (some 2) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

def spliceNoRebase (old : FlatTree) (keep : Nat) (fresh : FlatTree) (resume : Option Nat) (d : Int) : FlatTree :=
  let pre := old.takeRoots keep
  let suf := match resume with
    | some i => (old.dropRoots i).shift d
    | none => FlatTree.empty
  ⟨pre.nodes ++ fresh.nodes ++ suf.nodes, pre.firstRoot⟩

theorem splice_wrong_noRebase_fails :
    ¬ ∀ old keep fresh resume d, WfFlat old → WfFlat fresh → SpliceBounds old keep fresh resume d →
      WfFlat (spliceNoRebase old keep fresh resume d) := by
  intro h
  let old := buildFlat sampleEdit.old
  let fresh := buildFlatAt 3 ["bb\n".toList, "\n".toList]
  have := h old 1 fresh (some 2) 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

def reparseFlatNoShift (e : LineEdit (List Char)) (r : Nat) : FlatTree :=
  let old := buildFlat e.old
  let oldStates := AnthologyParse.states stepLineOut State.init e.old
  let keep := countRootsBefore old (lineStart e.old r)
  let (freshLines, stop) := resumeInit e oldStates r State.init (e.new.drop r)
  let fresh := buildFlatAt (lineStart e.new r) freshLines
  let resumeRoot := stop.map fun j => countRootsBefore old (lineStart e.old (e.toOld j))
  spliceNoShift old keep fresh resumeRoot (deltaOf List.length e)

theorem reparseFlat_wrong_noShift_fails :
    ¬ ∀ e r, r ≤ e.keep.length → stateBefore e.old r = State.init →
      reparseFlatNoShift e r = buildFlat e.new := by
  intro h
  have := h sampleEdit 2 (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem flat_t2a_witness :
    tiles 5 (flatRootSpans (buildFlatText "a\n\nb\n".toList)) = [⟨0, 2⟩, ⟨2, 3⟩, ⟨3, 5⟩] ∧
      gaps 5 (flatRootSpans (buildFlatText "a\n\nb\n".toList)) = [⟨2, 3⟩] := by
  decide +kernel

theorem flat_t2a_wrong_model_fails :
    ¬ ∀ s : List Char, Covers 0 s.length (tiles s.length (defsIntoNext (flatRootSpans (buildFlatText s)))) := by
  intro h
  have := h "[a]: /u\nb\n=\n".toList
  have heq : flatRootSpans (buildFlatText "[a]: /u\nb\n=\n".toList) = [⟨0, 8⟩, ⟨8, 12⟩] := by decide +kernel
  rw [heq] at this
  revert this
  decide

theorem flat_t2c_t3b_witness :
    let f := buildFlatText "- a\n- b\n".toList
    WfFlat f ∧ (children f 0).length = 2 := by
  decide +kernel

def flatEndAtFirstChild (s : List Char) : FlatTree :=
  ofTree ((buildText s).map Tree.endAtFirstChild)

theorem flat_t2c_t3b_wrong_model_fails :
    ¬ ∀ s i (hi : i < (flatEndAtFirstChild s).nodes.length),
      let f := flatEndAtFirstChild s
      let n := f.nodes[i]'hi
      ∀ c ∈ children f i, ∀ nc, f.nodes[c]? = some nc → nc.stop ≤ n.stop := by
  intro h
  have := h "- a\n- b\n".toList 0 (by decide +kernel)
  revert this
  decide +kernel

def flatT2bDoc : List (List Char) := toLines "> - a\n>\n> b\n\nc\n".toList

theorem flat_t2b_witness :
    let f := buildFlat flatT2bDoc
    FlatKindRules f flatT2bDoc ∧ FlatCovered f flatT2bDoc ∧ FlatLineAligned f flatT2bDoc ∧
      FlatContainerRules f flatT2bDoc ∧ FlatLeafRules f flatT2bDoc := by
  decide +kernel

theorem flat_t2b_kind_wrong_fails :
    ¬ ∀ lines, FlatKindRules (ofTree (W.build .paraKeepsBlank lines)) lines := by
  intro h
  have := h (toLines "a\n\nb\n".toList)
  revert this
  decide +kernel

theorem flat_t2b_covered_wrong_fails :
    ¬ ∀ lines, FlatCovered (ofTree (W.build .dropDefs lines)) lines := by
  intro h
  have := h (toLines "[a]: /u\n".toList)
  revert this
  decide +kernel

theorem flat_t2b_aligned_wrong_fails :
    ¬ ∀ lines, FlatLineAligned (ofTree (W.build .noSnap lines)) lines := by
  intro h
  have := h (toLines "  a\n".toList)
  revert this
  decide +kernel

theorem flat_t2b_container_wrong_fails :
    ¬ ∀ lines, FlatContainerRules (ofTree (W.build .itemKeepsBlank lines)) lines := by
  intro h
  have := h (toLines "- a\n\nb\n".toList)
  revert this
  decide +kernel

theorem flat_t2b_leaf_wrong_fails :
    ¬ ∀ lines, FlatLeafRules (ofTree (W.build .nestedParaKeepsBlank lines)) lines := by
  intro h
  have := h (toLines "- a\n\n  b\n\nc\n".toList)
  revert this
  decide +kernel

def sampleFastState : FastState :=
  FastState.ofState ⟨[.list (.bullet '-'), .item 2 false, .quote, .list (.bullet '-'), .item 2 false], .none⟩

theorem fastMatch_witness :
    BlankStopsOk sampleFastState ∧
      (fastMatchContainers "".toList sampleFastState).2.1 =
        (matchContainers "".toList sampleFastState.st.containers ⟨0, 0, false⟩ 0).2 ∧
      (fastMatchContainers "".toList sampleFastState).2.2 = 1 := by
  decide +kernel

def fastMatchIgnoreStops (b : List Char) (fs : FastState) : Cur × Nat × Nat :=
  if b.isEmpty then (⟨0, 0, false⟩, fs.st.containers.length, 1)
  else fastMatchContainers b fs

theorem fastMatch_wrong_ignoreStops_fails :
    ¬ ∀ b fs, BlankStopsOk fs →
      (fastMatchIgnoreStops b fs).2.1 = (matchContainers b fs.st.containers ⟨0, 0, false⟩ 0).2 := by
  intro h
  have := h "".toList sampleFastState (by decide +kernel)
  revert this
  decide +kernel

theorem buildFast_witness :
    Tree.beq.forestBeq (buildFast flatT2bDoc) (build flatT2bDoc) = true := by
  decide +kernel

def closeTopNoPrevEnd (bl : FastBld) : FastBld :=
  match bl.stack with
  | [] => bl
  | n :: ns =>
    let rest : FastBld := ⟨ns, bl.out, bl.prevEnd⟩
    match n.kind with
    | .quote => rest.attach (.mk .quote n.start n.stop n.children) n.lstart
    | _ => bl.closeTop

def buildFastNoPrevEnd (lines : List (List Char)) : List Tree :=
  let bl := buildFastFrom State.init FastBld.empty 0 lines
  let rec go : Nat → FastBld → FastBld
    | 0, b => b
    | k + 1, b => if b.stack.isEmpty then b else go k (closeTopNoPrevEnd b)
  (go bl.stack.length bl).out

theorem buildFast_wrong_noPrevEnd_fails :
    ¬ ∀ lines, Tree.beq.forestBeq (buildFastNoPrevEnd lines) (build lines) = true := by
  intro h
  have := h (toLines "> a\n> b\n".toList)
  revert this
  decide +kernel

def eagerEndLineCostFrom : FastState → FastBld → Nat → List (List Char) → Nat
  | _, bl, _, [] => bl.stack.length
  | fs, bl, pos, line :: rest =>
    let b := lineText line
    let le := pos + line.length
    let matchCost := (fastMatchContainers b fs).2.2
    let r := advance fs.st b
    let bl' := (bl.applyAll ⟨pos, le, b⟩ r.2).endLine le
    let endLineCost := bl'.stack.length
    matchCost + r.2.length + endLineCost + (b.length + 1) +
      eagerEndLineCostFrom (FastState.ofState r.1) bl' le rest

def eagerEndLineCost (lines : List (List Char)) : Nat :=
  eagerEndLineCostFrom FastState.init FastBld.empty 0 lines

def naiveBlankMatchCostFrom : State → FastBld → Nat → List (List Char) → Nat
  | _, bl, _, [] => bl.stack.length
  | st, bl, pos, line :: rest =>
    let b := lineText line
    let le := pos + line.length
    let matchCost := (naiveMatchGo b st.containers ⟨0, 0, false⟩ 0).2.2
    let r := advance st b
    let bl' := (bl.applyAll ⟨pos, le, b⟩ r.2).endLine le
    matchCost + r.2.length + 1 + (b.length + 1) + naiveBlankMatchCostFrom r.1 bl' le rest

def naiveBlankMatchCost (lines : List (List Char)) : Nat :=
  naiveBlankMatchCostFrom State.init FastBld.empty 0 lines

def deepItemsBlanks (d blanks : Nat) : List (List Char) :=
  let opener := ((List.range d).flatMap fun _ => "- ".toList) ++ "a\n".toList
  opener :: List.replicate blanks "\n".toList

theorem docCost_witness :
    let doc := deepItemsBlanks 20 40
    docCost doc ≤ linearConst * (totalBytes doc + doc.length) := by
  decide +kernel

theorem eagerEndLine_wrong_model_fails :
    ¬ ∀ lines, eagerEndLineCost lines ≤ linearConst * (totalBytes lines + lines.length) := by
  intro h
  have := h (deepItemsBlanks 30 40)
  revert this
  decide +kernel

theorem naiveBlankMatch_wrong_model_fails :
    ¬ ∀ lines, naiveBlankMatchCost lines ≤ linearConst * (totalBytes lines + lines.length) := by
  intro h
  have := h (deepItemsBlanks 30 40)
  revert this
  decide +kernel

end AnthologyParse.Model
