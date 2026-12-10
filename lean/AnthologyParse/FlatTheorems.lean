import AnthologyParse.Cost
import AnthologyParse.FlatCore
import AnthologyParse.FlatBuild
import AnthologyParse.FlatSplice
import AnthologyParse.CostProofs
import AnthologyParse.T2bCovered
import AnthologyParse.T2bKept
import AnthologyParse.T2bState
import AnthologyParse.T2bContainers
import AnthologyParse.T2bLeaves

namespace AnthologyParse.Model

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
    WfFlat (ofTree ts) :=
  wfFlat_ofTree_proof hf hl

theorem wfFlat_acyclic (f : FlatTree) (hw : WfFlat f) (i : Nat) (hi : i < f.nodes.length) :
    (∀ a ∈ ancestors f i, a < i) ∧ i ∉ ancestors f i :=
  wfFlat_acyclic_proof f hw i hi

theorem wfFlat_buildFlat (lines : List (List Char)) : WfFlat (buildFlat lines) :=
  wfFlat_buildFlat_proof lines

theorem toTree_ofTree (ts : List Tree) : toTree (ofTree ts) = ts :=
  toTree_ofTree_proof ts

theorem ofTree_toTree (f : FlatTree) (hw : WfFlat f) : ofTree (toTree f) = f :=
  ofTree_toTree_proof f hw

theorem preorder_eq_rec (f : FlatTree) (hw : WfFlat f) :
    (preorder f).filterMap (nodeSummary f) = recPreorder (toTree f) :=
  preorder_eq_rec_proof f hw

theorem children_eq_rec (f : FlatTree) (hw : WfFlat f) (i : Nat) (hi : i < f.nodes.length) :
    some ((children f i).filterMap (nodeSummary f)) = recChildrenAt (toTree f) i :=
  children_eq_rec_proof f hw i hi

theorem ancestors_eq_rec (f : FlatTree) (hw : WfFlat f) (i : Nat) (hi : i < f.nodes.length) :
    some ((ancestors f i).filterMap (nodeSummary f)) = recAncestorsAt (toTree f) i :=
  ancestors_eq_rec_proof f hw i hi

theorem shift_wf (d : Int) (f : FlatTree) (hw : WfFlat f) (hs : ShiftOk d f) :
    WfFlat (f.shift d) :=
  shift_wf_proof d f hw hs

theorem shift_ranges (d : Int) (f : FlatTree) (hs : ShiftOk d f) (i : Nat) (hi : i < f.nodes.length) :
    let n := f.nodes[i]'hi
    let n' := (f.shift d).nodes[i]'(by simpa [FlatTree.shift] using hi)
    n'.start = (n.start + d).toNat ∧ n'.stop = (n.stop + d).toNat ∧
      n'.lines = n.lines.map (LineSpan.shift d) :=
  shift_ranges_proof d f hs i hi

theorem splice_wf (old : FlatTree) (keep : Nat) (fresh : FlatTree) (resume : Option Nat) (d : Int)
    (ho : WfFlat old) (hf : WfFlat fresh) (hb : SpliceBounds old keep fresh resume d) :
    WfFlat (FlatTree.splice old keep fresh resume d) := by
  unfold SpliceBounds at hb
  exact splice_wf_core old keep fresh resume d ho hf hb.1 hb.2.1 hb.2.2.1 hb.2.2.2

theorem reparseFlat_wf (e : LineEdit (List Char)) (r : Nat) (hr : r ≤ e.keep.length)
    (hinit : stateBefore e.old r = State.init) :
    WfFlat (reparseFlat e r) :=
  reparseFlat_wf_proof e r hr hinit

theorem reparseFlat_eq_parse (e : LineEdit (List Char)) (r : Nat) (hr : r ≤ e.keep.length)
    (hinit : stateBefore e.old r = State.init) :
    reparseFlat e r = buildFlat e.new :=
  reparseFlat_eq_parse_proof e r hr hinit

theorem flat_t2a_blocks_and_gaps_tile (s : List Char) :
    Covers 0 s.length (tiles s.length (flatRootSpans (buildFlatText s))) ∧
      Interleave (flatRootSpans (buildFlatText s)) (gaps s.length (flatRootSpans (buildFlatText s)))
        (tiles s.length (flatRootSpans (buildFlatText s))) :=
  flat_t2a_blocks_and_gaps_tile_proof s

theorem flat_t2c_t3b_children_nested (s : List Char) (i : Nat) (hi : i < (buildFlatText s).nodes.length) :
    let f := buildFlatText s
    let n := f.nodes[i]'hi
    let cs := children f i
    n.start < n.stop ∧
      (∀ c ∈ cs, ∀ nc, f.nodes[c]? = some nc → n.start ≤ nc.start ∧ nc.start < nc.stop ∧ nc.stop ≤ n.stop) ∧
      (∀ k (hk : k + 1 < cs.length), ∀ nc1 nc2,
        f.nodes[cs[k]'(by omega)]? = some nc1 → f.nodes[cs[k + 1]'hk]? = some nc2 → nc1.stop ≤ nc2.start) :=
  flat_t2c_t3b_children_nested_proof s i hi

theorem t2b_kind_rules : KindRules build :=
  t2b_kind_rules_proof

theorem t2b_covered : Covered build :=
  t2b_covered_proof

theorem t2b_line_aligned : LineAligned build :=
  fun lines t ht => kindAt_aligned (t2b_kind_rules lines t ht)

theorem t2b_container_rules : ContainerRules build :=
  t2b_container_rules_proof

theorem t2b_leaf_rules : LeafRules build :=
  t2b_leaf_rules_proof

private theorem root_node_of_mem_ofTree (ts : List Tree) :
    ∀ t ∈ ts, ∃ i ∈ roots (ofTree ts), ∃ n, (ofTree ts).nodes[i]? = some n ∧ n.start = t.start ∧ n.stop = t.stop := by
  rw [roots_ofTree]
  have hgo : ∀ (ts : List Tree) (p : Option Nat) (idx : Nat) (f : FlatTree),
      (∀ j < forestSize ts, f.nodes[idx + j]? = (ofForestGo p idx ts)[j]?) →
      ∀ t ∈ ts, ∃ i ∈ rootOffsets idx ts, ∃ n, f.nodes[i]? = some n ∧ n.start = t.start ∧ n.stop = t.stop := by
    intro ts
    induction ts with
    | nil => intro _ _ _ _ t ht; simp at ht
    | cons t0 ts ih =>
      intro p idx f hagree t ht
      rcases List.mem_cons.mp ht with rfl | hmem
      · have h0 := hagree 0 (forestSize_pos_of_ne_nil (by simp))
        simp only [Nat.add_zero, ofForestGo_head] at h0
        exact ⟨idx, by simp [rootOffsets], _, h0, rfl, rfl⟩
      · obtain ⟨i, hi, n, hn, hs, he⟩ := ih p (idx + treeSize t0) f (fun j hj => by
          have hg := hagree (treeSize t0 + j) (by simp [forestSize]; omega)
          rw [show idx + (treeSize t0 + j) = idx + treeSize t0 + j by omega] at hg
          rw [ofForestGo_cons, List.getElem?_append_right (by rw [ofTreeGo_length]; omega)] at hg
          simpa [ofTreeGo_length] using hg) t hmem
        exact ⟨i, by simp [rootOffsets, hi], n, hn, hs, he⟩
  exact hgo ts none 0 (ofTree ts) (fun _ _ => by simp [ofTree])

private theorem mem_of_root_node_ofTree (ts : List Tree) :
    ∀ i ∈ roots (ofTree ts), ∀ n, (ofTree ts).nodes[i]? = some n →
      ∃ t ∈ ts, n.start = t.start ∧ n.stop = t.stop := by
  rw [roots_ofTree]
  have hgo : ∀ (ts : List Tree) (p : Option Nat) (idx : Nat) (f : FlatTree),
      (∀ j < forestSize ts, f.nodes[idx + j]? = (ofForestGo p idx ts)[j]?) →
      ∀ i ∈ rootOffsets idx ts, ∀ n, f.nodes[i]? = some n →
        ∃ t ∈ ts, n.start = t.start ∧ n.stop = t.stop := by
    intro ts
    induction ts with
    | nil => intro _ _ _ _ i hi; simp [rootOffsets] at hi
    | cons t0 ts ih =>
      intro p idx f hagree i hi n hn
      simp only [rootOffsets, List.mem_cons] at hi
      rcases hi with rfl | hmem
      · have h0 := hagree 0 (forestSize_pos_of_ne_nil (by simp))
        simp only [Nat.add_zero, ofForestGo_head] at h0
        rw [h0] at hn; injection hn with hn; subst hn
        exact ⟨t0, List.mem_cons_self .., rfl, rfl⟩
      · obtain ⟨t, ht, hs, he⟩ := ih p (idx + treeSize t0) f (fun j hj => by
          have hg := hagree (treeSize t0 + j) (by simp [forestSize]; omega)
          rw [show idx + (treeSize t0 + j) = idx + treeSize t0 + j by omega] at hg
          rw [ofForestGo_cons, List.getElem?_append_right (by rw [ofTreeGo_length]; omega)] at hg
          simpa [ofTreeGo_length] using hg) i hmem n hn
        exact ⟨t, List.mem_cons_of_mem _ ht, hs, he⟩
  exact hgo ts none 0 (ofTree ts) (fun _ _ => by simp [ofTree])

theorem flat_t2b_kind_rules (lines : List (List Char)) : FlatKindRules (buildFlat lines) lines := by
  unfold FlatKindRules buildFlat
  rw [toTree_ofTree]
  exact t2b_kind_rules lines

theorem flat_t2b_covered (lines : List (List Char)) : FlatCovered (buildFlat lines) lines := by
  intro j hj hnb
  obtain ⟨t, ht, hs, he⟩ := t2b_covered lines j hj hnb
  obtain ⟨i, hi, n, hn, hns, hne⟩ := root_node_of_mem_ofTree (build lines) t ht
  exact ⟨i, hi, n, hn, hns ▸ hs, hne ▸ he⟩

theorem flat_t2b_line_aligned (lines : List (List Char)) : FlatLineAligned (buildFlat lines) lines := by
  intro i hi n hn
  obtain ⟨t, ht, hns, hne⟩ := mem_of_root_node_ofTree (build lines) i hi n hn
  obtain ⟨k, hk, k', hk', hle, hs, he⟩ := t2b_line_aligned lines t ht
  exact ⟨k, hk, k', hk', hle, hns ▸ hs, hne ▸ he⟩

theorem flat_t2b_container_rules (lines : List (List Char)) : FlatContainerRules (buildFlat lines) lines := by
  unfold FlatContainerRules buildFlat
  rw [toTree_ofTree]
  exact t2b_container_rules lines

theorem flat_t2b_leaf_rules (lines : List (List Char)) : FlatLeafRules (buildFlat lines) lines := by
  unfold FlatLeafRules buildFlat
  rw [toTree_ofTree]
  exact t2b_leaf_rules lines

theorem fastMatch_eq_match (b : List Char) (fs : FastState) (hok : BlankStopsOk fs) :
    let r1 := fastMatchContainers b fs
    let r2 := matchContainers b fs.st.containers ⟨0, 0, false⟩ 0
    r1.1 = r2.1 ∧ r1.2.1 = r2.2 :=
  fastMatch_eq_match_proof b fs hok

theorem buildFast_eq_build (lines : List (List Char)) : buildFast lines = build lines :=
  buildFast_eq_build_proof lines

theorem docCost_linear (lines : List (List Char)) :
    docCost lines ≤ linearConst * (totalBytes lines + lines.length) :=
  docCost_linear_proof lines

end AnthologyParse.Model
