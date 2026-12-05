import StrataParse.Cost

set_option warn.sorry false

namespace StrataParse.Model

def BoundaryOrdered (a b : FlatTree) : Prop :=
  match (roots a).getLast?, b.firstRoot with
  | some i, some j =>
    match a.nodes[i]?, b.nodes[j]? with
    | some na, some nb => na.stop ≤ nb.start
    | _, _ => True
  | _, _ => True

instance (a b : FlatTree) : Decidable (BoundaryOrdered a b) := by
  unfold BoundaryOrdered
  cases (roots a).getLast? <;> cases b.firstRoot
  case some.some i j => dsimp only; cases a.nodes[i]? <;> cases b.nodes[j]? <;> infer_instance
  all_goals infer_instance

def SpliceBounds (old : FlatTree) (keep : Nat) (fresh : FlatTree) (resume : Option Nat) (d : Int) : Prop :=
  let pre := old.takeRoots keep
  let suf := match resume with
    | some i => (old.dropRoots i).shift d
    | none => FlatTree.empty
  (match resume with
    | some i => ShiftOk d (old.dropRoots i)
    | none => True) ∧
    BoundaryOrdered pre fresh ∧
    BoundaryOrdered fresh suf ∧
    (fresh.nodes.isEmpty → BoundaryOrdered pre suf)

instance (old : FlatTree) (keep : Nat) (fresh : FlatTree) (resume : Option Nat) (d : Int) :
    Decidable (SpliceBounds old keep fresh resume d) := by
  unfold SpliceBounds
  dsimp only
  cases resume <;> infer_instance

theorem wfFlat_ofTree {lo hi : Nat} {ts : List Tree} (hf : Fits lo hi ts) (hl : TreeLinesOK ts) :
    WfFlat (ofTree ts) := by
  sorry

theorem wfFlat_acyclic (f : FlatTree) (hw : WfFlat f) (i : Nat) (hi : i < f.nodes.length) :
    (∀ a ∈ ancestors f i, a < i) ∧ i ∉ ancestors f i := by
  sorry

theorem wfFlat_buildFlat (lines : List (List Char)) : WfFlat (buildFlat lines) := by
  sorry

theorem toTree_ofTree (ts : List Tree) : toTree (ofTree ts) = ts := by
  sorry

theorem ofTree_toTree (f : FlatTree) (hw : WfFlat f) : ofTree (toTree f) = f := by
  sorry

theorem preorder_eq_rec (f : FlatTree) (hw : WfFlat f) :
    (preorder f).filterMap (nodeSummary f) = recPreorder (toTree f) := by
  sorry

theorem children_eq_rec (f : FlatTree) (hw : WfFlat f) (i : Nat) (hi : i < f.nodes.length) :
    some ((children f i).filterMap (nodeSummary f)) = recChildrenAt (toTree f) i := by
  sorry

theorem ancestors_eq_rec (f : FlatTree) (hw : WfFlat f) (i : Nat) (hi : i < f.nodes.length) :
    some ((ancestors f i).filterMap (nodeSummary f)) = recAncestorsAt (toTree f) i := by
  sorry

theorem shift_wf (d : Int) (f : FlatTree) (hw : WfFlat f) (hs : ShiftOk d f) :
    WfFlat (f.shift d) := by
  sorry

theorem shift_ranges (d : Int) (f : FlatTree) (hs : ShiftOk d f) (i : Nat) (hi : i < f.nodes.length) :
    let n := f.nodes[i]'hi
    let n' := (f.shift d).nodes[i]'(by simpa [FlatTree.shift] using hi)
    n'.start = (n.start + d).toNat ∧ n'.stop = (n.stop + d).toNat ∧
      n'.lines = n.lines.map (LineSpan.shift d) := by
  sorry

theorem splice_wf (old : FlatTree) (keep : Nat) (fresh : FlatTree) (resume : Option Nat) (d : Int)
    (ho : WfFlat old) (hf : WfFlat fresh) (hb : SpliceBounds old keep fresh resume d) :
    WfFlat (FlatTree.splice old keep fresh resume d) := by
  sorry

theorem reparseFlat_wf (e : LineEdit (List Char)) (r : Nat) (hr : r ≤ e.keep.length)
    (hinit : stateBefore e.old r = State.init) :
    WfFlat (reparseFlat e r) := by
  sorry

theorem reparseFlat_eq_parse (e : LineEdit (List Char)) (r : Nat) (hr : r ≤ e.keep.length)
    (hinit : stateBefore e.old r = State.init) :
    reparseFlat e r = buildFlat e.new := by
  sorry

theorem flat_t2a_blocks_and_gaps_tile (s : List Char) :
    Covers 0 s.length (tiles s.length (flatRootSpans (buildFlatText s))) ∧
      Interleave (flatRootSpans (buildFlatText s)) (gaps s.length (flatRootSpans (buildFlatText s)))
        (tiles s.length (flatRootSpans (buildFlatText s))) := by
  sorry

theorem flat_t2c_t3b_children_nested (s : List Char) (i : Nat) (hi : i < (buildFlatText s).nodes.length) :
    let f := buildFlatText s
    let n := f.nodes[i]'hi
    let cs := children f i
    n.start < n.stop ∧
      (∀ c ∈ cs, ∀ nc, f.nodes[c]? = some nc → n.start ≤ nc.start ∧ nc.start < nc.stop ∧ nc.stop ≤ n.stop) ∧
      (∀ k (hk : k + 1 < cs.length), ∀ nc1 nc2,
        f.nodes[cs[k]'(by omega)]? = some nc1 → f.nodes[cs[k + 1]'hk]? = some nc2 → nc1.stop ≤ nc2.start) := by
  sorry

theorem t2b_kind_rules : KindRules build := by
  sorry

theorem t2b_covered : Covered build := by
  sorry

theorem t2b_line_aligned : LineAligned build :=
  fun lines t ht => kindAt_aligned (t2b_kind_rules lines t ht)

theorem t2b_container_rules : ContainerRules build := by
  sorry

theorem t2b_leaf_rules : LeafRules build := by
  sorry

theorem flat_t2b_kind_rules (lines : List (List Char)) : FlatKindRules (buildFlat lines) lines := by
  sorry

theorem flat_t2b_covered (lines : List (List Char)) : FlatCovered (buildFlat lines) lines := by
  sorry

theorem flat_t2b_line_aligned (lines : List (List Char)) : FlatLineAligned (buildFlat lines) lines := by
  sorry

theorem flat_t2b_container_rules (lines : List (List Char)) : FlatContainerRules (buildFlat lines) lines := by
  sorry

theorem flat_t2b_leaf_rules (lines : List (List Char)) : FlatLeafRules (buildFlat lines) lines := by
  sorry

theorem fastMatch_eq_match (b : List Char) (fs : FastState) (hok : BlankStopsOk fs) :
    let r1 := fastMatchContainers b fs
    let r2 := matchContainers b fs.st.containers ⟨0, 0, false⟩ 0
    r1.1 = r2.1 ∧ r1.2.1 = r2.2 := by
  sorry

theorem buildFast_eq_build (lines : List (List Char)) : buildFast lines = build lines := by
  sorry

theorem docCost_linear (lines : List (List Char)) :
    docCost lines ≤ linearConst * (totalBytes lines + lines.length) := by
  sorry

end StrataParse.Model
