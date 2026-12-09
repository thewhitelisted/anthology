import AnthologyParse.Flat

namespace AnthologyParse.Model

theorem treeSize_pos (t : Tree) : 0 < treeSize t := by
  cases t; simp only [treeSize]; omega

theorem forestSize_eq_zero (ts : List Tree) : forestSize ts = 0 ↔ ts = [] := by
  cases ts with
  | nil => simp [forestSize]
  | cons t ts =>
    have h := treeSize_pos t
    simp only [forestSize, reduceCtorEq, iff_false]
    omega

theorem forestSize_pos_of_ne_nil {ts : List Tree} (h : ts ≠ []) : 0 < forestSize ts := by
  cases ts with
  | nil => exact absurd rfl h
  | cons t ts => have := treeSize_pos t; simp only [forestSize]; omega

theorem ofForestGo_cons (p : Option Nat) (idx : Nat) (t : Tree) (ts : List Tree) :
    ofForestGo p idx (t :: ts) =
      ofTreeGo p (if ts.isEmpty then none else some (idx + treeSize t)) idx t ++
        ofForestGo p (idx + treeSize t) ts := by
  cases ts with
  | nil => simp [ofForestGo]
  | cons u us => simp [ofForestGo]

mutual
theorem ofTreeGo_length (p ns : Option Nat) (idx : Nat) : ∀ t : Tree,
    (ofTreeGo p ns idx t).length = treeSize t
  | .mk tg s e cs ls => by
    simp [ofTreeGo, treeSize, ofForestGo_length (some idx) (idx + 1) cs]
    omega

theorem ofForestGo_length (p : Option Nat) (idx : Nat) : ∀ ts : List Tree,
    (ofForestGo p idx ts).length = forestSize ts
  | [] => rfl
  | [t] => by simp [ofForestGo, forestSize, ofTreeGo_length]
  | t :: u :: ts => by
    simp [ofForestGo, forestSize, ofTreeGo_length, ofForestGo_length]
end

theorem ofTree_length (ts : List Tree) : (ofTree ts).nodes.length = forestSize ts :=
  ofForestGo_length none 0 ts

theorem ofTree_isEmpty (ts : List Tree) : (ofTree ts).nodes.isEmpty = ts.isEmpty := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    have h : 0 < (ofTree (t :: ts)).nodes.length := by
      rw [ofTree_length]; exact forestSize_pos_of_ne_nil (by simp)
    cases hnodes : (ofTree (t :: ts)).nodes with
    | nil => simp [hnodes] at h
    | cons _ _ => simp

theorem ofTreeGo_get0 (p ns : Option Nat) (idx : Nat) (tg : Tag) (s e : Nat) (cs : List Tree) (ls : List LineSpan) :
    (ofTreeGo p ns idx (.mk tg s e cs ls))[0]? =
      some ⟨tg, s, e, p, if cs.isEmpty then none else some (idx + 1), ns, ls⟩ := rfl

theorem ofForestGo_head (p : Option Nat) (idx : Nat) (t : Tree) (ts : List Tree) :
    (ofForestGo p idx (t :: ts))[0]? =
      some ⟨t.tag, t.start, t.stop, p, if t.children.isEmpty then none else some (idx + 1),
        if ts.isEmpty then none else some (idx + treeSize t), t.lines⟩ := by
  rw [ofForestGo_cons]
  cases t with
  | mk tg s e cs ls =>
    simp [ofTreeGo, Tree.tag, Tree.start, Tree.stop, Tree.children, Tree.lines]

theorem toTreeAt_some {f : FlatTree} {i : Nat} {n : FlatNode} (h : f.nodes[i]? = some n) :
    toTreeAt f i =
      .mk n.tag n.start n.stop
        (match n.firstChild with
          | some c => if i < c ∧ c < f.nodes.length then toForestAt f c else []
          | none => [])
        n.lines := by
  rw [toTreeAt]
  split
  · simp_all
  · rename_i n' heq
    rw [heq] at h
    cases h
    simp only [dite_eq_ite]
    rfl

theorem toForestAt_some {f : FlatTree} {i : Nat} {n : FlatNode} (h : f.nodes[i]? = some n) :
    toForestAt f i =
      toTreeAt f i ::
        (match n.nextSibling with
          | some s => if i < s ∧ s < f.nodes.length then toForestAt f s else []
          | none => []) := by
  rw [toForestAt]
  split
  · simp_all
  · rename_i n' heq
    rw [heq] at h
    cases h
    simp only [dite_eq_ite]
    rfl

theorem siblingsFrom_some {f : FlatTree} {i : Nat} {n : FlatNode} (h : f.nodes[i]? = some n) :
    siblingsFrom f i =
      match n.nextSibling with
      | some s => if i < s ∧ s < f.nodes.length then i :: siblingsFrom f s else [i]
      | none => [i] := by
  rw [siblingsFrom]
  split
  · simp_all
  · rename_i n' heq
    rw [heq] at h
    cases h
    simp only [dite_eq_ite]
    rfl

theorem preorderFrom_some {f : FlatTree} {i : Nat} {n : FlatNode} (h : f.nodes[i]? = some n) :
    preorderFrom f i =
      match preorderNext f i with
      | some nxt => if i < nxt ∧ nxt < f.nodes.length then i :: preorderFrom f nxt else [i]
      | none => [i] := by
  rw [preorderFrom]
  split
  · simp_all
  · rename_i n' heq
    rw [heq] at h
    cases h
    simp only [dite_eq_ite]
    rfl

theorem preorderFrom_none {f : FlatTree} {i : Nat} (h : f.nodes[i]? = none) :
    preorderFrom f i = [] := by
  rw [preorderFrom]
  split <;> simp_all

section RoundTrip

mutual
private theorem toTreeAt_ofTreeGo (f : FlatTree) :
    ∀ (t : Tree) (p ns : Option Nat) (idx : Nat),
      idx + treeSize t ≤ f.nodes.length →
      (∀ j < treeSize t, f.nodes[idx + j]? = (ofTreeGo p ns idx t)[j]?) →
      toTreeAt f idx = t
  | .mk tg s e cs ls, p, ns, idx, hlen, hagree => by
    have h0 := hagree 0 (treeSize_pos _)
    simp only [Nat.add_zero, ofTreeGo_get0] at h0
    rw [toTreeAt_some h0]
    cases cs with
    | nil => simp
    | cons c cs' =>
      have hfs : 0 < forestSize (c :: cs') := forestSize_pos_of_ne_nil (by simp)
      have htsz : treeSize (.mk tg s e (c :: cs') ls) = 1 + forestSize (c :: cs') := rfl
      have hc : idx < idx + 1 ∧ idx + 1 < f.nodes.length := by omega
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hc]
      congr 1
      exact toForestAt_ofForestGo f (c :: cs') (some idx) (idx + 1) (by simp) (by omega) fun j hj => by
        have hg := hagree (j + 1) (by omega)
        rw [show idx + (j + 1) = idx + 1 + j by omega] at hg
        simpa [ofTreeGo] using hg

private theorem toForestAt_ofForestGo (f : FlatTree) :
    ∀ (ts : List Tree) (p : Option Nat) (idx : Nat),
      ts ≠ [] →
      idx + forestSize ts ≤ f.nodes.length →
      (∀ j < forestSize ts, f.nodes[idx + j]? = (ofForestGo p idx ts)[j]?) →
      toForestAt f idx = ts
  | [], _, _, hne, _, _ => absurd rfl hne
  | t :: ts, p, idx, _, hlen, hagree => by
    have h0 := hagree 0 (forestSize_pos_of_ne_nil (by simp))
    simp only [Nat.add_zero, ofForestGo_head] at h0
    have hts_len : forestSize (t :: ts) = treeSize t + forestSize ts := rfl
    have htree : toTreeAt f idx = t :=
      toTreeAt_ofTreeGo f t p (if ts.isEmpty then none else some (idx + treeSize t)) idx (by omega) fun j hj => by
        have hg := hagree j (by omega)
        rw [ofForestGo_cons] at hg
        rw [List.getElem?_append_left (by rw [ofTreeGo_length]; exact hj)] at hg
        exact hg
    rw [toForestAt_some h0, htree]
    cases ts with
    | nil => simp
    | cons u us =>
      have hpos_t := treeSize_pos t
      have hpos_u := forestSize_pos_of_ne_nil (ts := u :: us) (by simp)
      have hs : idx < idx + treeSize t ∧ idx + treeSize t < f.nodes.length := by omega
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hs]
      congr 1
      exact toForestAt_ofForestGo f (u :: us) p (idx + treeSize t) (by simp) (by omega) fun j hj => by
        have hg := hagree (treeSize t + j) (by omega)
        rw [show idx + (treeSize t + j) = idx + treeSize t + j by omega] at hg
        rw [ofForestGo_cons] at hg
        rw [List.getElem?_append_right (by rw [ofTreeGo_length]; omega)] at hg
        simpa [ofTreeGo_length] using hg
end

theorem toTree_ofTree_proof (ts : List Tree) : toTree (ofTree ts) = ts := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    unfold toTree ofTree
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact toForestAt_ofForestGo (ofTree (t :: ts)) (t :: ts) none 0 (by simp)
      (by simp [ofTree, ofForestGo_length])
      (fun j _ => by simp [ofTree])

end RoundTrip

section WfOfTree

mutual
private theorem wfNode_ofTreeGo (f : FlatTree) :
    ∀ (t : Tree) (p ns : Option Nat) (idx : Nat),
      idx + treeSize t ≤ f.nodes.length →
      (∀ j < treeSize t, f.nodes[idx + j]? = (ofTreeGo p ns idx t)[j]?) →
      t.start < t.stop →
      Fits t.start t.stop t.children →
      TreeLinesOKTree t →
      (match p with
        | none => True
        | some pp => pp < idx ∧ ∃ hp_lt : pp < f.nodes.length,
            (f.nodes[pp]'hp_lt).start ≤ t.start ∧ t.stop ≤ (f.nodes[pp]'hp_lt).stop) →
      (match ns with
        | none => (match p with | some pp => ascendNext f pp | none => none) =
            (if idx + treeSize t < f.nodes.length then some (idx + treeSize t) else none)
        | some s => s = idx + treeSize t ∧ ∃ hs : s < f.nodes.length,
            (f.nodes[s]'hs).parent = p ∧ t.stop ≤ (f.nodes[s]'hs).start) →
      ∀ j < treeSize t, ∀ hi : idx + j < f.nodes.length, WfNode f (idx + j) hi
  | .mk tg s e cs ls, p, ns, idx, hlen, hagree, hlt, hfits, hlines, hp, hns, j, hj, hi => by
    have h0_eq : f.nodes[idx]? = some ⟨tg, s, e, p, if cs.isEmpty then none else some (idx + 1), ns, ls⟩ := by
      simpa [ofTreeGo_get0] using hagree 0 (treeSize_pos _)
    have hidx_lt : idx < f.nodes.length := by have := treeSize_pos (.mk tg s e cs ls); omega
    have h0_val : f.nodes[idx]'hidx_lt = ⟨tg, s, e, p, if cs.isEmpty then none else some (idx + 1), ns, ls⟩ := by
      have := List.getElem?_eq_getElem hidx_lt
      rw [h0_eq] at this
      exact Option.some.inj this.symm
    have hasc_idx : ascendNext f idx =
        if idx + treeSize (.mk tg s e cs ls) < f.nodes.length then some (idx + treeSize (.mk tg s e cs ls)) else none := by
      rw [ascendNext, h0_eq]
      cases ns with
      | some sv =>
        obtain ⟨rfl, hs, _, _⟩ := hns
        simp [hs]
      | none =>
        cases p with
        | none => exact hns
        | some pp =>
          obtain ⟨hpp, _, _, _⟩ := hp
          simp only [hpp, ↓reduceDIte]
          exact hns
    cases j with
    | zero =>
      simp only [Nat.add_zero] at hi ⊢
      unfold WfNode
      simp only [h0_val]
      refine ⟨hlt, ?_, ?_, ?_, ?_, hlines.1⟩
      · cases p with
        | none => trivial
        | some pp =>
          obtain ⟨hpp, _, hs1, hs2⟩ := hp
          exact ⟨hpp, hs1, hs2⟩
      · cases cs with
        | nil => simp
        | cons c cs' =>
          have hfs := forestSize_pos_of_ne_nil (ts := c :: cs') (by simp)
          have htsz : treeSize (.mk tg s e (c :: cs') ls) = 1 + forestSize (c :: cs') := rfl
          have hc_lt : idx + 1 < f.nodes.length := by omega
          have h1_eq : f.nodes[idx + 1]? = (ofForestGo (some idx) (idx + 1) (c :: cs'))[0]? := by
            simpa [ofTreeGo] using hagree 1 (by omega)
          rw [ofForestGo_head] at h1_eq
          have h1_val : (f.nodes[idx + 1]'hc_lt).parent = some idx := by
            have := List.getElem?_eq_getElem hc_lt
            rw [h1_eq] at this
            have := Option.some.inj this.symm
            rw [this]
          simp [hc_lt, h1_val]
      · cases ns with
        | none => trivial
        | some sv =>
          obtain ⟨rfl, hs, hpar, hstop⟩ := hns
          have hpos := treeSize_pos (.mk tg s e cs ls)
          exact ⟨by omega, hs, hpar, hstop⟩
      · rw [preorderNext, h0_eq]
        cases cs with
        | nil =>
          simp only [List.isEmpty_nil, ↓reduceIte]
          have htsz : treeSize (.mk tg s e [] ls) = 1 := rfl
          rw [hasc_idx, htsz]
        | cons c cs' =>
          have hfs := forestSize_pos_of_ne_nil (ts := c :: cs') (by simp)
          have htsz : treeSize (.mk tg s e (c :: cs') ls) = 1 + forestSize (c :: cs') := rfl
          have hc_lt : idx + 1 < f.nodes.length := by omega
          simp [hc_lt]
    | succ j' =>
      cases cs with
      | nil =>
        have htsz : treeSize (.mk tg s e [] ls) = 1 := rfl
        omega
      | cons c cs' =>
        have htsz : treeSize (.mk tg s e (c :: cs') ls) = 1 + forestSize (c :: cs') := rfl
        have h := wfNode_ofForestGo f (c :: cs') (some idx) (idx + 1) s e (by omega)
          (fun k hk => by
            have hg := hagree (k + 1) (by omega)
            rw [show idx + (k + 1) = idx + 1 + k by omega] at hg
            simpa [ofTreeGo] using hg)
          hfits hlines.2
          (⟨by omega, hidx_lt, by simp [h0_val], by simp [h0_val]⟩)
          (by
            simp only [show idx + 1 + forestSize (c :: cs') = idx + treeSize (.mk tg s e (c :: cs') ls) by omega]
            exact hasc_idx)
          j' (by omega) (by omega)
        have heq : idx + (j' + 1) = idx + 1 + j' := by omega
        simpa only [heq] using h

private theorem wfNode_ofForestGo (f : FlatTree) :
    ∀ (ts : List Tree) (p : Option Nat) (idx lo hi : Nat),
      idx + forestSize ts ≤ f.nodes.length →
      (∀ j < forestSize ts, f.nodes[idx + j]? = (ofForestGo p idx ts)[j]?) →
      Fits lo hi ts →
      TreeLinesOK ts →
      (match p with
        | none => True
        | some pp => pp < idx ∧ ∃ hp_lt : pp < f.nodes.length,
            (f.nodes[pp]'hp_lt).start ≤ lo ∧ hi ≤ (f.nodes[pp]'hp_lt).stop) →
      (match p with | some pp => ascendNext f pp | none => none) =
        (if idx + forestSize ts < f.nodes.length then some (idx + forestSize ts) else none) →
      ∀ j < forestSize ts, ∀ hi_lt : idx + j < f.nodes.length, WfNode f (idx + j) hi_lt
  | [], _, _, _, _, _, _, _, _, _, _, j, hj, _ => by simp [forestSize] at hj
  | .mk tg s e cs ls :: ts, p, idx, lo, hi, hlen, hagree, hfits, hlines, hp, hasc, j, hj, hi_lt => by
    cases hfits with
    | cons hlo hlt hfc hhi hrest =>
      have hfs : forestSize (Tree.mk tg s e cs ls :: ts) = treeSize (Tree.mk tg s e cs ls) + forestSize ts := rfl
      by_cases hj' : j < treeSize (Tree.mk tg s e cs ls)
      · apply wfNode_ofTreeGo f (Tree.mk tg s e cs ls) p (if ts.isEmpty then none else some (idx + treeSize (Tree.mk tg s e cs ls))) idx
          (by omega)
          (fun k hk => by
            have hg := hagree k (by omega)
            rw [ofForestGo_cons, List.getElem?_append_left (by rw [ofTreeGo_length]; exact hk)] at hg
            exact hg)
          hlt hfc hlines.1
          (by
            cases p with
            | none => trivial
            | some pp =>
              obtain ⟨hpp, hp_lt, hs1, hs2⟩ := hp
              exact ⟨hpp, hp_lt, Nat.le_trans hs1 hlo, Nat.le_trans hhi hs2⟩)
          (by
            cases ts with
            | nil =>
              simp only [List.isEmpty_nil, ↓reduceIte]
              have hfs0 : forestSize [] = 0 := rfl
              simpa [hfs, hfs0] using hasc
            | cons u us =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
              have hpos_u := forestSize_pos_of_ne_nil (ts := u :: us) (by simp)
              have hs_lt : idx + treeSize (Tree.mk tg s e cs ls) < f.nodes.length := by omega
              refine ⟨trivial, hs_lt, ?_, ?_⟩
              · have hg := hagree (treeSize (Tree.mk tg s e cs ls)) (by omega)
                rw [ofForestGo_cons, List.getElem?_append_right (by rw [ofTreeGo_length]; omega)] at hg
                simp only [ofTreeGo_length, Nat.sub_self, ofForestGo_head] at hg
                have hval := List.getElem?_eq_getElem hs_lt
                rw [hg] at hval
                have := Option.some.inj hval.symm
                rw [this]
              · have hg := hagree (treeSize (Tree.mk tg s e cs ls)) (by omega)
                rw [ofForestGo_cons, List.getElem?_append_right (by rw [ofTreeGo_length]; omega)] at hg
                simp only [ofTreeGo_length, Nat.sub_self, ofForestGo_head] at hg
                have hval := List.getElem?_eq_getElem hs_lt
                rw [hg] at hval
                have := Option.some.inj hval.symm
                rw [this]
                cases hrest with
                | cons hu _ _ _ _ => exact hu)
          j hj' hi_lt
      · have hpos_t := treeSize_pos (Tree.mk tg s e cs ls)
        have h := wfNode_ofForestGo f ts p (idx + treeSize (Tree.mk tg s e cs ls)) e hi (by omega)
          (fun k hk => by
            have hg := hagree (treeSize (Tree.mk tg s e cs ls) + k) (by omega)
            rw [show idx + (treeSize (Tree.mk tg s e cs ls) + k) = idx + treeSize (Tree.mk tg s e cs ls) + k by omega] at hg
            rw [ofForestGo_cons, List.getElem?_append_right (by rw [ofTreeGo_length]; omega)] at hg
            simpa [ofTreeGo_length] using hg)
          hrest hlines.2
          (by
            cases p with
            | none => trivial
            | some pp =>
              obtain ⟨hpp, hp_lt, hs1, hs2⟩ := hp
              exact ⟨by omega, hp_lt, by omega, hs2⟩)
          (by simpa [Nat.add_assoc, hfs] using hasc)
          (j - treeSize (Tree.mk tg s e cs ls)) (by omega) (by omega)
        have heq : idx + treeSize (Tree.mk tg s e cs ls) + (j - treeSize (Tree.mk tg s e cs ls)) = idx + j := by omega
        simpa only [heq] using h
end

theorem wfFlat_ofTree_proof {lo hi : Nat} {ts : List Tree} (hf : Fits lo hi ts) (hl : TreeLinesOK ts) :
    WfFlat (ofTree ts) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ofTree_isEmpty]; rfl
  · intro h0
    cases ts with
    | nil => simp [ofTree, ofForestGo] at h0
    | cons t ts =>
      have hg : (ofTree (t :: ts)).nodes[0]? = (ofForestGo none 0 (t :: ts))[0]? := rfl
      rw [ofForestGo_head] at hg
      have hval := List.getElem?_eq_getElem h0
      rw [hg] at hval
      have := Option.some.inj hval.symm
      rw [this]
  · intro i hi_lt
    have h := wfNode_ofForestGo (ofTree ts) ts none 0 lo hi
      (by simp [ofTree_length]) (fun j _ => by simp [ofTree]) hf hl trivial
      (by simp [ofTree_length]) i (by simpa [ofTree_length] using hi_lt) (by simpa using hi_lt)
    simpa using h

end WfOfTree

section Acyclic

theorem wfFlat_acyclic_proof (f : FlatTree) (_hw : WfFlat f) (i : Nat) (hi : i < f.nodes.length) :
    (∀ a ∈ ancestors f i, a < i) ∧ i ∉ ancestors f i := by
  have hlt : ∀ i, i < f.nodes.length → ∀ a ∈ ancestors f i, a < i := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi a ha
      rw [ancestors] at ha
      rw [List.getElem?_eq_getElem hi] at ha
      cases hp : (f.nodes[i]'hi).parent with
      | none => simp [hp] at ha
      | some p =>
        simp only [hp] at ha
        split at ha
        · rename_i hpi
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact hpi
          · exact Nat.lt_trans (ih p hpi (Nat.lt_trans hpi hi) a ha') hpi
        · simp at ha
  refine ⟨hlt i hi, fun hmem => Nat.lt_irrefl i (hlt i hi i hmem)⟩

end Acyclic

section OfTreeToTree

def nodeEnd (f : FlatTree) (i : Nat) : Nat :=
  match ascendNext f i with
  | some s => s
  | none => f.nodes.length

def parentEnd (f : FlatTree) : Option Nat → Nat
  | some p => nodeEnd f p
  | none => f.nodes.length

private theorem list_drop_take_cons {α : Type} (l : List α) (i k : Nat) (hi : i < l.length) :
    (l[i]'hi) :: (l.drop (i + 1)).take k = (l.drop i).take (k + 1) := by
  rw [List.drop_eq_getElem_cons hi, List.take_succ_cons]

private theorem list_drop_take_append {α : Type} (l : List α) (i s e : Nat) (his : i ≤ s) (hse : s ≤ e) :
    (l.drop i).take (s - i) ++ (l.drop s).take (e - s) = (l.drop i).take (e - i) := by
  have h1 : (l.drop i).take (e - i) =
      ((l.drop i).take (e - i)).take (s - i) ++ ((l.drop i).take (e - i)).drop (s - i) :=
    (List.take_append_drop (s - i) _).symm
  rw [h1]
  congr 1
  · rw [List.take_take, Nat.min_eq_left (by omega)]
  · rw [List.drop_take, List.drop_drop, show i + (s - i) = s by omega, show e - i - (s - i) = e - s by omega]

private theorem toTreeAt_roundtrip_go (f : FlatTree) (hw : WfFlat f) : ∀ (fuel : Nat),
    (∀ i (hi : i < f.nodes.length), 2 * (f.nodes.length - i) ≤ fuel →
      let n := f.nodes[i]'hi
      i < nodeEnd f i ∧
        treeSize (toTreeAt f i) = nodeEnd f i - i ∧
        ofTreeGo n.parent n.nextSibling i (toTreeAt f i) = (f.nodes.drop i).take (nodeEnd f i - i)) ∧
    (∀ i (hi : i < f.nodes.length), 2 * (f.nodes.length - i) + 1 ≤ fuel →
      let n := f.nodes[i]'hi
      i < parentEnd f n.parent ∧
        forestSize (toForestAt f i) = parentEnd f n.parent - i ∧
        ofForestGo n.parent i (toForestAt f i) = (f.nodes.drop i).take (parentEnd f n.parent - i) ∧
        toForestAt f i ≠ [])
  | 0 => ⟨fun i hi h => by omega, fun i hi h => by omega⟩
  | fuel + 1 =>
    let ih := toTreeAt_roundtrip_go f hw fuel
    ⟨fun i hi hfuel => by
      dsimp only
      have hwn := hw.2.2 i hi
      cases hfc : (f.nodes[i]'hi).firstChild with
      | none =>
        have hpn := hwn.2.2.2.2.1
        simp only [preorderNext, List.getElem?_eq_getElem hi, hfc] at hpn
        have hend : nodeEnd f i = i + 1 := by
          unfold nodeEnd
          rw [hpn]
          by_cases hlt : i + 1 < f.nodes.length <;> simp [hlt] <;> omega
        have htree : toTreeAt f i = .mk (f.nodes[i]'hi).tag (f.nodes[i]'hi).start (f.nodes[i]'hi).stop []
            (f.nodes[i]'hi).lines := by
          rw [toTreeAt_some (List.getElem?_eq_getElem hi)]
          simp [hfc]
        rw [htree, hend]
        refine ⟨by omega, by simp [treeSize, forestSize], ?_⟩
        simp only [ofTreeGo, ofForestGo, List.isEmpty_nil, ↓reduceIte, Nat.add_sub_cancel_left]
        have := list_drop_take_cons f.nodes i 0 hi
        simp only [List.take_zero] at this
        rw [← this]
        congr 1
        cases hn : f.nodes[i]'hi
        simp only [hn] at hfc
        simp [hfc]
      | some c =>
        have hfc_ok := hwn.2.2.1
        rw [hfc] at hfc_ok
        obtain ⟨rfl, hc, hpar⟩ := hfc_ok
        have htree : toTreeAt f i = .mk (f.nodes[i]'hi).tag (f.nodes[i]'hi).start (f.nodes[i]'hi).stop
            (toForestAt f (i + 1)) (f.nodes[i]'hi).lines := by
          rw [toTreeAt_some (List.getElem?_eq_getElem hi)]
          simp [hfc, hc]
        have hf_ih := ih.2 (i + 1) hc (by omega)
        simp only [hpar, parentEnd] at hf_ih
        obtain ⟨hlt, hfsz, hof, hne⟩ := hf_ih
        rw [htree]
        refine ⟨by omega, by simp [treeSize, hfsz]; omega, ?_⟩
        have hisEmpty : (toForestAt f (i + 1)).isEmpty = false := by
          cases h : toForestAt f (i + 1) with
          | nil => exact absurd h hne
          | cons _ _ => rfl
        simp only [ofTreeGo, hisEmpty, Bool.false_eq_true, ↓reduceIte, hof]
        have hsub : nodeEnd f i - i = (nodeEnd f i - (i + 1)) + 1 := by omega
        rw [hsub, ← list_drop_take_cons f.nodes i (nodeEnd f i - (i + 1)) hi]
        congr 1
        cases hn : f.nodes[i]'hi
        simp only [hn] at hfc
        simp [hfc],
     fun i hi hfuel => by
      dsimp only
      have hwn := hw.2.2 i hi
      cases hns : (f.nodes[i]'hi).nextSibling with
      | none =>
        have hfor : toForestAt f i = [toTreeAt f i] := by
          rw [toForestAt_some (List.getElem?_eq_getElem hi)]
          simp [hns]
        have hend : nodeEnd f i = parentEnd f (f.nodes[i]'hi).parent := by
          unfold nodeEnd parentEnd
          rw [ascendNext]
          simp only [List.getElem?_eq_getElem hi, hns]
          cases hp : (f.nodes[i]'hi).parent with
          | none => rfl
          | some p =>
            have hpp := hwn.2.1
            rw [hp] at hpp
            obtain ⟨hpi, _, _⟩ := hpp
            simp [hpi, nodeEnd]
        have ht_ih := ih.1 i hi (by omega)
        dsimp only at ht_ih
        rw [hns, hend] at ht_ih
        obtain ⟨hlt, htsz, hof⟩ := ht_ih
        rw [hfor]
        refine ⟨hlt, by simp [forestSize, htsz], by simpa [ofForestGo] using hof, by simp⟩
      | some s =>
        have hns_ok := hwn.2.2.2.1
        rw [hns] at hns_ok
        obtain ⟨his, hs, hpar, _⟩ := hns_ok
        have hfor : toForestAt f i = toTreeAt f i :: toForestAt f s := by
          rw [toForestAt_some (List.getElem?_eq_getElem hi)]
          simp [hns, his, hs]
        have hend : nodeEnd f i = s := by
          unfold nodeEnd
          rw [ascendNext]
          simp only [List.getElem?_eq_getElem hi, hns]
        have ht_ih := ih.1 i hi (by omega)
        dsimp only at ht_ih
        rw [hns, hend] at ht_ih
        obtain ⟨_, htsz, hof_t⟩ := ht_ih
        have hf_ih := ih.2 s hs (by omega)
        dsimp only at hf_ih
        rw [hpar] at hf_ih
        obtain ⟨hlt_s, hfsz, hof_f, hne_s⟩ := hf_ih
        have hisEmpty : (toForestAt f s).isEmpty = false := by
          cases h : toForestAt f s with
          | nil => exact absurd h hne_s
          | cons _ _ => rfl
        rw [hfor]
        refine ⟨by omega, by simp [forestSize, htsz, hfsz]; omega, ?_, by simp⟩
        rw [ofForestGo_cons, hisEmpty]
        simp only [Bool.false_eq_true, ↓reduceIte, htsz, show i + (s - i) = s by omega, hof_t, hof_f]
        exact list_drop_take_append f.nodes i s (parentEnd f (f.nodes[i]'hi).parent)
          (Nat.le_of_lt his) (Nat.le_of_lt hlt_s)⟩

theorem ofTree_toTree_proof (f : FlatTree) (hw : WfFlat f) : ofTree (toTree f) = f := by
  have ⟨hfr, hp0, _⟩ := hw
  cases hnodes : f.nodes with
  | nil =>
    have hfr' : f.firstRoot = none := by simpa [hnodes] using hfr
    cases f
    simp only at hnodes hfr'
    subst hnodes hfr'
    rfl
  | cons hd tl =>
    have h0 : 0 < f.nodes.length := by simp [hnodes]
    have hfr' : f.firstRoot = some 0 := by simpa [hnodes] using hfr
    have hp0' : (f.nodes[0]'h0).parent = none := hp0 h0
    have hfor := (toTreeAt_roundtrip_go f hw (2 * f.nodes.length + 1)).2 0 h0 (by omega)
    dsimp only at hfor
    simp only [hp0', parentEnd, Nat.sub_zero, List.drop_zero, List.take_length] at hfor
    obtain ⟨_, _, hof, hne⟩ := hfor
    have hto : toTree f = toForestAt f 0 := by simp [toTree, hfr']
    have hisEmpty : (toForestAt f 0).isEmpty = false := by
      cases h : toForestAt f 0 with
      | nil => exact absurd h hne
      | cons _ _ => rfl
    cases f
    simp only [ofTree, hto, hisEmpty, Bool.false_eq_true, ↓reduceIte]
    simp only at hfr' hof
    rw [hof, hfr']

end OfTreeToTree

section Iterators

theorem preorderFrom_of_wf (f : FlatTree) (hw : WfFlat f) :
    ∀ (k : Nat) (i : Nat), i + k = f.nodes.length → preorderFrom f i = (List.range k).map (· + i)
  | 0, i, hk => by
    have hge : f.nodes.length ≤ i := by omega
    rw [preorderFrom_none (List.getElem?_eq_none hge)]
    simp
  | k + 1, i, hk => by
    have hi : i < f.nodes.length := by omega
    rw [preorderFrom_some (List.getElem?_eq_getElem hi)]
    have hpn := (hw.2.2 i hi).2.2.2.2.1
    rw [hpn]
    cases k with
    | zero =>
      have hnot : ¬ (i + 1 < f.nodes.length) := by omega
      simp [hnot]
    | succ k' =>
      have hlt : i + 1 < f.nodes.length := by omega
      simp only [hlt, ↓reduceIte, Nat.lt_succ_self, and_self]
      rw [preorderFrom_of_wf f hw (k' + 1) (i + 1) (by omega)]
      conv => rhs; rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.zero_add, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro x _
      simp only [Function.comp]
      omega

theorem preorder_of_wf (f : FlatTree) (hw : WfFlat f) : preorder f = List.range f.nodes.length := by
  unfold preorder
  rw [hw.1]
  cases h : f.nodes with
  | nil => simp
  | cons hd tl =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have := preorderFrom_of_wf f hw f.nodes.length 0 (by omega)
    simpa [h] using this

mutual
theorem ofTreeGo_summaries (p ns : Option Nat) (idx : Nat) : ∀ t : Tree,
    (ofTreeGo p ns idx t).map (fun n => (n.tag, n.start, n.stop)) = recPreorderTree t
  | .mk tg s e cs ls => by
    simp [ofTreeGo, recPreorderTree, ofForestGo_summaries (some idx) (idx + 1) cs]

theorem ofForestGo_summaries (p : Option Nat) (idx : Nat) : ∀ ts : List Tree,
    (ofForestGo p idx ts).map (fun n => (n.tag, n.start, n.stop)) = recPreorder ts
  | [] => rfl
  | [t] => by simp [ofForestGo, recPreorder, ofTreeGo_summaries]
  | t :: u :: ts => by
    simp [ofForestGo, recPreorder, ofTreeGo_summaries, ofForestGo_summaries]
end

private theorem filterMap_getElem?_range {α β : Type} (l : List α) (g : α → β) :
    (List.range l.length).filterMap (fun i => (l[i]?).map g) = l.map g := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    simp only [List.getElem?_cons_zero, Option.map_some, List.map_cons, List.cons.injEq, true_and]
    exact ih

theorem preorder_eq_rec_proof (f : FlatTree) (hw : WfFlat f) :
    (preorder f).filterMap (nodeSummary f) = recPreorder (toTree f) := by
  rw [preorder_of_wf f hw]
  change (List.range f.nodes.length).filterMap (fun i => (f.nodes[i]?).map fun n => (n.tag, n.start, n.stop)) = _
  rw [filterMap_getElem?_range]
  have hrt := ofTree_toTree_proof f hw
  conv => lhs; rw [← hrt]
  exact ofForestGo_summaries none 0 (toTree f)

private theorem siblingsFrom_ofForestGo (f : FlatTree) :
    ∀ (ts : List Tree) (p : Option Nat) (idx : Nat),
      ts ≠ [] →
      idx + forestSize ts ≤ f.nodes.length →
      (∀ j < forestSize ts, f.nodes[idx + j]? = (ofForestGo p idx ts)[j]?) →
      (siblingsFrom f idx).filterMap (nodeSummary f) = ts.map (fun c => (c.tag, c.start, c.stop))
  | [], _, _, hne, _, _ => absurd rfl hne
  | t :: ts, p, idx, _, hlen, hagree => by
    have h0 := hagree 0 (forestSize_pos_of_ne_nil (by simp))
    simp only [Nat.add_zero, ofForestGo_head] at h0
    rw [siblingsFrom_some h0]
    cases ts with
    | nil =>
      simp [nodeSummary, h0]
    | cons u us =>
      have hpos_t := treeSize_pos t
      have hpos_u := forestSize_pos_of_ne_nil (ts := u :: us) (by simp)
      have hfs : forestSize (t :: u :: us) = treeSize t + forestSize (u :: us) := rfl
      have hs : idx < idx + treeSize t ∧ idx + treeSize t < f.nodes.length := by omega
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hs, List.filterMap_cons,
        nodeSummary, h0, Option.map_some, List.map_cons, List.cons.injEq, true_and]
      exact siblingsFrom_ofForestGo f (u :: us) p (idx + treeSize t) (by simp) (by omega) fun j hj => by
        have hg := hagree (treeSize t + j) (by omega)
        rw [show idx + (treeSize t + j) = idx + treeSize t + j by omega] at hg
        rw [ofForestGo_cons, List.getElem?_append_right (by rw [ofTreeGo_length]; omega)] at hg
        simpa [ofTreeGo_length] using hg

mutual
private theorem children_ofTreeGo (f : FlatTree) :
    ∀ (t : Tree) (p ns : Option Nat) (idx : Nat),
      idx + treeSize t ≤ f.nodes.length →
      (∀ j < treeSize t, f.nodes[idx + j]? = (ofTreeGo p ns idx t)[j]?) →
      ∀ j < treeSize t,
        some ((children f (idx + j)).filterMap (nodeSummary f)) = recChildrenTree j t
  | .mk tg s e cs ls, p, ns, idx, hlen, hagree, j, hj => by
    cases j with
    | zero =>
      have h0 := hagree 0 (treeSize_pos _)
      simp only [Nat.add_zero, ofTreeGo_get0] at h0
      simp only [Nat.add_zero, children, h0, recChildrenTree, BEq.rfl, ↓reduceIte]
      cases cs with
      | nil => simp
      | cons c cs' =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        congr 1
        have htsz : treeSize (.mk tg s e (c :: cs') ls) = 1 + forestSize (c :: cs') := rfl
        exact siblingsFrom_ofForestGo f (c :: cs') (some idx) (idx + 1) (by simp) (by omega) fun k hk => by
          have hg := hagree (k + 1) (by omega)
          rw [show idx + (k + 1) = idx + 1 + k by omega] at hg
          simpa [ofTreeGo] using hg
    | succ j' =>
      simp only [recChildrenTree, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel]
      have htsz : treeSize (.mk tg s e cs ls) = 1 + forestSize cs := rfl
      rw [show idx + (j' + 1) = idx + 1 + j' by omega]
      exact children_ofForestGo f cs (some idx) (idx + 1) (by omega)
        (fun k hk => by
          have hg := hagree (k + 1) (by omega)
          rw [show idx + (k + 1) = idx + 1 + k by omega] at hg
          simpa [ofTreeGo] using hg)
        j' (by omega)

private theorem children_ofForestGo (f : FlatTree) :
    ∀ (ts : List Tree) (p : Option Nat) (idx : Nat),
      idx + forestSize ts ≤ f.nodes.length →
      (∀ j < forestSize ts, f.nodes[idx + j]? = (ofForestGo p idx ts)[j]?) →
      ∀ j < forestSize ts,
        some ((children f (idx + j)).filterMap (nodeSummary f)) = recChildrenAt ts j
  | [], _, _, _, _, j, hj => by simp [forestSize] at hj
  | t :: ts, p, idx, hlen, hagree, j, hj => by
    have hfs : forestSize (t :: ts) = treeSize t + forestSize ts := rfl
    simp only [recChildrenAt]
    split
    · rename_i hjt
      exact children_ofTreeGo f t p (if ts.isEmpty then none else some (idx + treeSize t)) idx (by omega)
        (fun k hk => by
          have hg := hagree k (by omega)
          rw [ofForestGo_cons, List.getElem?_append_left (by rw [ofTreeGo_length]; exact hk)] at hg
          exact hg)
        j hjt
    · rename_i hjt
      rw [show idx + j = idx + treeSize t + (j - treeSize t) by omega]
      exact children_ofForestGo f ts p (idx + treeSize t) (by omega)
        (fun k hk => by
          have hg := hagree (treeSize t + k) (by omega)
          rw [show idx + (treeSize t + k) = idx + treeSize t + k by omega] at hg
          rw [ofForestGo_cons, List.getElem?_append_right (by rw [ofTreeGo_length]; omega)] at hg
          simpa [ofTreeGo_length] using hg)
        (j - treeSize t) (by omega)
end

theorem children_eq_rec_proof (f : FlatTree) (hw : WfFlat f) (i : Nat) (hi : i < f.nodes.length) :
    some ((children f i).filterMap (nodeSummary f)) = recChildrenAt (toTree f) i := by
  have hrt := ofTree_toTree_proof f hw
  have h := children_ofForestGo (ofTree (toTree f)) (toTree f) none 0
    (by simp [ofTree_length]) (fun j _ => by simp [ofTree]) i
    (by rw [← ofTree_length, hrt]; exact hi)
  simpa [hrt] using h

mutual
private theorem ancestors_ofTreeGo (f : FlatTree) :
    ∀ (t : Tree) (p ns : Option Nat) (idx : Nat) (anc : List (Tag × Nat × Nat)),
      idx + treeSize t ≤ f.nodes.length →
      (∀ j < treeSize t, f.nodes[idx + j]? = (ofTreeGo p ns idx t)[j]?) →
      (match p with
        | none => anc = []
        | some pp => pp < idx ∧ ((pp :: ancestors f pp).filterMap (nodeSummary f)) = anc) →
      ∀ j < treeSize t,
        some ((ancestors f (idx + j)).filterMap (nodeSummary f)) = recAncestorsTree anc j t
  | .mk tg s e cs ls, p, ns, idx, anc, hlen, hagree, hanc, j, hj => by
    have h0 := hagree 0 (treeSize_pos _)
    simp only [Nat.add_zero, ofTreeGo_get0] at h0
    have hanc_idx : (ancestors f idx).filterMap (nodeSummary f) = anc := by
      rw [ancestors, h0]
      cases p with
      | none => simp [hanc]
      | some pp =>
        obtain ⟨hpp, hpa⟩ := hanc
        simp [hpp, hpa]
    cases j with
    | zero =>
      simp [Nat.add_zero, recAncestorsTree, hanc_idx]
    | succ j' =>
      simp only [recAncestorsTree, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel]
      have htsz : treeSize (.mk tg s e cs ls) = 1 + forestSize cs := rfl
      rw [show idx + (j' + 1) = idx + 1 + j' by omega]
      exact ancestors_ofForestGo f cs (some idx) (idx + 1) ((tg, s, e) :: anc) (by omega)
        (fun k hk => by
          have hg := hagree (k + 1) (by omega)
          rw [show idx + (k + 1) = idx + 1 + k by omega] at hg
          simpa [ofTreeGo] using hg)
        ⟨by omega, by simp [nodeSummary, h0, hanc_idx]⟩
        j' (by omega)

private theorem ancestors_ofForestGo (f : FlatTree) :
    ∀ (ts : List Tree) (p : Option Nat) (idx : Nat) (anc : List (Tag × Nat × Nat)),
      idx + forestSize ts ≤ f.nodes.length →
      (∀ j < forestSize ts, f.nodes[idx + j]? = (ofForestGo p idx ts)[j]?) →
      (match p with
        | none => anc = []
        | some pp => pp < idx ∧ ((pp :: ancestors f pp).filterMap (nodeSummary f)) = anc) →
      ∀ j < forestSize ts,
        some ((ancestors f (idx + j)).filterMap (nodeSummary f)) = recAncestorsGo anc ts j
  | [], _, _, _, _, _, _, j, hj => by simp [forestSize] at hj
  | t :: ts, p, idx, anc, hlen, hagree, hanc, j, hj => by
    have hfs : forestSize (t :: ts) = treeSize t + forestSize ts := rfl
    simp only [recAncestorsGo]
    split
    · rename_i hjt
      exact ancestors_ofTreeGo f t p (if ts.isEmpty then none else some (idx + treeSize t)) idx anc (by omega)
        (fun k hk => by
          have hg := hagree k (by omega)
          rw [ofForestGo_cons, List.getElem?_append_left (by rw [ofTreeGo_length]; exact hk)] at hg
          exact hg)
        hanc j hjt
    · rename_i hjt
      rw [show idx + j = idx + treeSize t + (j - treeSize t) by omega]
      exact ancestors_ofForestGo f ts p (idx + treeSize t) anc (by omega)
        (fun k hk => by
          have hg := hagree (treeSize t + k) (by omega)
          rw [show idx + (treeSize t + k) = idx + treeSize t + k by omega] at hg
          rw [ofForestGo_cons, List.getElem?_append_right (by rw [ofTreeGo_length]; omega)] at hg
          simpa [ofTreeGo_length] using hg)
        (by
          cases p with
          | none => exact hanc
          | some pp => exact ⟨by have := treeSize_pos t; omega, hanc.2⟩)
        (j - treeSize t) (by omega)
end

theorem ancestors_eq_rec_proof (f : FlatTree) (hw : WfFlat f) (i : Nat) (hi : i < f.nodes.length) :
    some ((ancestors f i).filterMap (nodeSummary f)) = recAncestorsAt (toTree f) i := by
  have hrt := ofTree_toTree_proof f hw
  have h := ancestors_ofForestGo (ofTree (toTree f)) (toTree f) none 0 []
    (by simp [ofTree_length]) (fun j _ => by simp [ofTree]) rfl i
    (by rw [← ofTree_length, hrt]; exact hi)
  simpa [hrt, recAncestorsAt] using h

end Iterators

section Shift

private theorem ascendNext_shift (d : Int) (f : FlatTree) :
    ∀ i, ascendNext (f.shift d) i = ascendNext f i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [ascendNext, ascendNext]
    simp only [FlatTree.shift, List.getElem?_map]
    cases h : f.nodes[i]? with
    | none => rfl
    | some n =>
      simp only [Option.map_some, FlatNode.shift]
      cases hns : n.nextSibling with
      | some s => rfl
      | none =>
        simp only
        cases hp : n.parent with
        | none => rfl
        | some p =>
          simp only
          split
          · rename_i hpi; exact ih p hpi
          · rfl

private theorem preorderNext_shift (d : Int) (f : FlatTree) (i : Nat) :
    preorderNext (f.shift d) i = preorderNext f i := by
  unfold preorderNext
  simp only [FlatTree.shift, List.getElem?_map]
  cases h : f.nodes[i]? with
  | none => rfl
  | some n =>
    simp only [Option.map_some, FlatNode.shift]
    cases n.firstChild with
    | some c => rfl
    | none => exact ascendNext_shift d f i

theorem shift_wf_proof (d : Int) (f : FlatTree) (hw : WfFlat f) (hs : ShiftOk d f) :
    WfFlat (f.shift d) := by
  obtain ⟨hfr, hp0, hnodes⟩ := hw
  refine ⟨?_, ?_, ?_⟩
  · simpa [FlatTree.shift] using hfr
  · intro h0
    have h0' : 0 < f.nodes.length := by simpa [FlatTree.shift] using h0
    simpa [FlatTree.shift, FlatNode.shift] using hp0 h0'
  · intro i hi
    have hi' : i < f.nodes.length := by simpa [FlatTree.shift] using hi
    have hwn := hnodes i hi'
    have hok := hs (f.nodes[i]'hi') (List.getElem_mem hi')
    unfold WfNode at hwn ⊢
    rw [preorderNext_shift]
    simp only [FlatTree.shift, List.getElem_map, FlatNode.shift, List.length_map]
    refine ⟨by omega, ?_, ?_, ?_, hwn.2.2.2.2.1, ?_⟩
    · cases hp : (f.nodes[i]'hi').parent with
      | none => trivial
      | some p =>
        have hpp := hwn.2.1
        rw [hp] at hpp
        obtain ⟨hpi, h1, h2⟩ := hpp
        have hok_p := hs (f.nodes[p]'(Nat.lt_trans hpi hi')) (List.getElem_mem _)
        refine ⟨hpi, by omega, by omega⟩
    · cases hfc : (f.nodes[i]'hi').firstChild with
      | none => trivial
      | some c =>
        have hfc_ok := hwn.2.2.1
        rw [hfc] at hfc_ok
        obtain ⟨rfl, hc, hpar⟩ := hfc_ok
        exact ⟨rfl, hc, hpar⟩
    · cases hns : (f.nodes[i]'hi').nextSibling with
      | none => trivial
      | some s =>
        have hns_ok := hwn.2.2.2.1
        rw [hns] at hns_ok
        obtain ⟨his, hs_lt, hpar, hstop⟩ := hns_ok
        have hok_s := hs (f.nodes[s]'hs_lt) (List.getElem_mem _)
        exact ⟨his, hs_lt, hpar, by omega⟩
    · intro ls hls
      simp only [List.mem_map] at hls
      obtain ⟨ls0, hls0, rfl⟩ := hls
      have hls_ok := hwn.2.2.2.2.2 ls0 hls0
      have hls_sh := hok.2 ls0 hls0
      simp only [LineSpan.shift]
      omega

theorem shift_ranges_proof (d : Int) (f : FlatTree) (_hs : ShiftOk d f) (i : Nat) (hi : i < f.nodes.length) :
    let n := f.nodes[i]'hi
    let n' := (f.shift d).nodes[i]'(by simpa [FlatTree.shift] using hi)
    n'.start = (n.start + d).toNat ∧ n'.stop = (n.stop + d).toNat ∧
      n'.lines = n.lines.map (LineSpan.shift d) := by
  simp [FlatTree.shift, FlatNode.shift]

end Shift

end AnthologyParse.Model
