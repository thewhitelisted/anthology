import AnthologyParse.FlatBuild

namespace AnthologyParse.Model

mutual
def Tree.shift (d : Int) : Tree → Tree
  | .mk tg s e cs ls => .mk tg (s + d).toNat (e + d).toNat (forestShift d cs) (ls.map (LineSpan.shift d))
def forestShift (d : Int) : List Tree → List Tree
  | [] => []
  | t :: ts => t.shift d :: forestShift d ts
end

mutual
theorem treeSize_shift (d : Int) : ∀ t : Tree, treeSize (t.shift d) = treeSize t
  | .mk _ _ _ cs _ => by simp [Tree.shift, treeSize, forestSize_shift d cs]

theorem forestSize_shift (d : Int) : ∀ ts : List Tree, forestSize (forestShift d ts) = forestSize ts
  | [] => rfl
  | t :: ts => by simp [forestShift, forestSize, treeSize_shift d t, forestSize_shift d ts]
end

theorem forestShift_isEmpty (d : Int) (ts : List Tree) : (forestShift d ts).isEmpty = ts.isEmpty := by
  cases ts <;> rfl

mutual
theorem ofTreeGo_shift (d : Int) (p ns : Option Nat) (idx : Nat) : ∀ t : Tree,
    (ofTreeGo p ns idx t).map (FlatNode.shift d) = ofTreeGo p ns idx (t.shift d)
  | .mk tg s e cs ls => by
    simp [ofTreeGo, Tree.shift, FlatNode.shift, forestShift_isEmpty, ofForestGo_shift d (some idx) (idx + 1) cs]

theorem ofForestGo_shift (d : Int) (p : Option Nat) (idx : Nat) : ∀ ts : List Tree,
    (ofForestGo p idx ts).map (FlatNode.shift d) = ofForestGo p idx (forestShift d ts)
  | [] => rfl
  | [t] => by simp [ofForestGo, forestShift, ofTreeGo_shift]
  | t :: u :: ts => by
    simp [ofForestGo, forestShift, treeSize_shift, ofTreeGo_shift, ofForestGo_shift]
end

theorem ofTree_shift (d : Int) (ts : List Tree) : (ofTree ts).shift d = ofTree (forestShift d ts) := by
  simp [FlatTree.shift, ofTree, ofForestGo_shift, forestShift_isEmpty]

private theorem shiftOpt_add (d : Int) (x : Option Nat) (h : ∀ v, x = some v → 0 ≤ (v : Int) + d) :
    shiftOpt d x = x.map fun v => (v + d).toNat := by
  cases x <;> rfl

mutual
private theorem ofTreeGo_rebase (d : Int) (p ns : Option Nat) (idx : Nat)
    (_hp : ∀ v, p = some v → 0 ≤ (v : Int) + d)
    (_hns : ∀ v, ns = some v → 0 ≤ (v : Int) + d)
    (hidx : 0 ≤ (idx : Int) + d) :
    ∀ t : Tree,
      (ofTreeGo p ns idx t).map (FlatNode.rebase d) =
        ofTreeGo (shiftOpt d p) (shiftOpt d ns) (idx + d).toNat t
  | .mk tg s e cs ls => by
    have h1 : shiftOpt d (if cs.isEmpty then none else some (idx + 1)) =
        if cs.isEmpty then none else some ((idx + d).toNat + 1) := by
      cases cs with
      | nil => rfl
      | cons _ _ => simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, shiftOpt]; congr 1; omega
    have h2 : shiftOpt d (some idx) = some (idx + d).toNat := rfl
    have h3 : (((idx + 1 : Nat) : Int) + d).toNat = (idx + d).toNat + 1 := by omega
    simp only [ofTreeGo, List.map_cons, FlatNode.rebase, h1, List.cons.injEq, true_and]
    rw [ofForestGo_rebase d (some idx) (idx + 1) (fun v hv => by cases hv; exact hidx) (by omega) cs, h2, h3]

private theorem ofForestGo_rebase (d : Int) (p : Option Nat) (idx : Nat)
    (hp : ∀ v, p = some v → 0 ≤ (v : Int) + d)
    (hidx : 0 ≤ (idx : Int) + d) :
    ∀ ts : List Tree,
      (ofForestGo p idx ts).map (FlatNode.rebase d) =
        ofForestGo (shiftOpt d p) (idx + d).toNat ts
  | [] => rfl
  | [t] => by
    simp only [ofForestGo]
    exact ofTreeGo_rebase d p none idx hp (fun _ h => by cases h) hidx t
  | t :: u :: ts => by
    have hsz : (((idx + treeSize t : Nat) : Int) + d).toNat = (idx + d).toNat + treeSize t := by omega
    have hns : shiftOpt d (some (idx + treeSize t)) = some ((idx + d).toNat + treeSize t) := by
      simp only [shiftOpt, hsz]
    simp only [ofForestGo, List.map_append]
    rw [ofTreeGo_rebase d p (some (idx + treeSize t)) idx hp (fun v hv => by cases hv; omega) hidx t,
      ofForestGo_rebase d p (idx + treeSize t) hp (by omega) (u :: ts), hns, hsz]
end

def rootOffsets (idx : Nat) : List Tree → List Nat
  | [] => []
  | t :: ts => idx :: rootOffsets (idx + treeSize t) ts

theorem rootOffsets_length (idx : Nat) (ts : List Tree) : (rootOffsets idx ts).length = ts.length := by
  induction ts generalizing idx with
  | nil => rfl
  | cons t ts ih => simp [rootOffsets, ih]

theorem rootOffsets_getElem? (idx : Nat) (ts : List Tree) (k : Nat) (hk : k < ts.length) :
    (rootOffsets idx ts)[k]? = some (idx + forestSize (ts.take k)) := by
  induction ts generalizing idx k with
  | nil => simp at hk
  | cons t ts ih =>
    cases k with
    | zero => simp [rootOffsets, forestSize]
    | succ k' =>
      simp only [rootOffsets, List.getElem?_cons_succ, List.take_succ_cons, forestSize]
      rw [ih (idx + treeSize t) k' (by simpa using hk)]
      congr 1; omega

theorem rootOffsets_getLast? (idx : Nat) (t : Tree) (ts : List Tree) :
    (rootOffsets idx (t :: ts)).getLast? = some (idx + forestSize ((t :: ts).take ts.length)) := by
  have hlen : (rootOffsets idx (t :: ts)).length = ts.length + 1 := by simp [rootOffsets_length]
  rw [List.getLast?_eq_getElem?, hlen]
  simp only [Nat.add_sub_cancel]
  exact rootOffsets_getElem? idx (t :: ts) ts.length (by simp)

private theorem siblingsFrom_ofForestGo_eq (f : FlatTree) :
    ∀ (ts : List Tree) (p : Option Nat) (idx : Nat),
      ts ≠ [] →
      idx + forestSize ts ≤ f.nodes.length →
      (∀ j < forestSize ts, f.nodes[idx + j]? = (ofForestGo p idx ts)[j]?) →
      siblingsFrom f idx = rootOffsets idx ts
  | [], _, _, hne, _, _ => absurd rfl hne
  | t :: ts, p, idx, _, hlen, hagree => by
    have h0 := hagree 0 (forestSize_pos_of_ne_nil (by simp))
    simp only [Nat.add_zero, ofForestGo_head] at h0
    rw [siblingsFrom_some h0]
    cases ts with
    | nil => simp [rootOffsets]
    | cons u us =>
      have hpos_t := treeSize_pos t
      have hpos_u := forestSize_pos_of_ne_nil (ts := u :: us) (by simp)
      have hfs : forestSize (t :: u :: us) = treeSize t + forestSize (u :: us) := rfl
      have hs : idx < idx + treeSize t ∧ idx + treeSize t < f.nodes.length := by omega
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hs, rootOffsets, List.cons.injEq, true_and]
      exact siblingsFrom_ofForestGo_eq f (u :: us) p (idx + treeSize t) (by simp) (by omega) fun j hj => by
        have hg := hagree (treeSize t + j) (by omega)
        rw [show idx + (treeSize t + j) = idx + treeSize t + j by omega] at hg
        rw [ofForestGo_cons, List.getElem?_append_right (by rw [ofTreeGo_length]; omega)] at hg
        simpa [ofTreeGo_length] using hg

theorem roots_ofTree (ts : List Tree) : roots (ofTree ts) = rootOffsets 0 ts := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    unfold roots ofTree
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact siblingsFrom_ofForestGo_eq (ofTree (t :: ts)) (t :: ts) none 0 (by simp)
      (by simp [ofTree, ofForestGo_length]) (fun j _ => by simp [ofTree])

private theorem forestSize_append (a b : List Tree) : forestSize (a ++ b) = forestSize a + forestSize b := by
  induction a with
  | nil => simp [forestSize]
  | cons t ts ih => simp [forestSize, ih]; omega

private theorem setNextSibling_ofTreeGo (p ns ns' : Option Nat) (idx : Nat) (t : Tree) :
    setNextSibling (ofTreeGo p ns idx t) 0 ns' = ofTreeGo p ns' idx t := by
  cases t with
  | mk tg s e cs ls => simp [ofTreeGo, setNextSibling]

private theorem list_set_append_right {α : Type} (a b : List α) (i : Nat) (x : α) :
    (a ++ b).set (a.length + i) x = a ++ b.set i x := by
  induction a with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.cons_append, List.length_cons, Nat.add_right_comm, List.set_cons_succ, ih]

private theorem setNextSibling_append_right (a b : List FlatNode) (i : Nat) (ns : Option Nat) :
    setNextSibling (a ++ b) (a.length + i) ns = a ++ setNextSibling b i ns := by
  unfold setNextSibling
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  cases hb : b[i]? with
  | none => rfl
  | some n => exact list_set_append_right a b i _

private theorem ofForestGo_append (p : Option Nat) (idx : Nat) (a b : List Tree) :
    a ≠ [] → b ≠ [] →
    setNextSibling (ofForestGo p idx a) (forestSize (a.take (a.length - 1))) (some (idx + forestSize a)) ++
      ofForestGo p (idx + forestSize a) b =
    ofForestGo p idx (a ++ b) := by
  intro ha hb
  induction a generalizing idx with
  | nil => exact absurd rfl ha
  | cons t ts ih =>
    cases ts with
    | nil =>
      have hbe : b.isEmpty = false := by cases b <;> simp_all
      simp only [List.length_singleton, Nat.sub_self, List.take_zero, forestSize, Nat.add_zero,
        ofForestGo, setNextSibling_ofTreeGo, List.singleton_append]
      rw [ofForestGo_cons]
      simp [hbe]
    | cons u us =>
      have hts_ne : u :: us ≠ [] := by simp
      have hlen : (ofTreeGo p (some (idx + treeSize t)) idx t).length = treeSize t := ofTreeGo_length _ _ _ _
      simp only [List.length_cons, Nat.add_sub_cancel, List.take_succ_cons, forestSize, ofForestGo, List.cons_append]
      have hset := setNextSibling_append_right (ofTreeGo p (some (idx + treeSize t)) idx t)
        (ofForestGo p (idx + treeSize t) (u :: us)) (forestSize ((u :: us).take us.length))
        (some (idx + (treeSize t + (treeSize u + forestSize us))))
      rw [hlen] at hset
      rw [hset, List.append_assoc]
      congr 1
      have := ih (idx + treeSize t) hts_ne
      simp only [List.length_cons, Nat.add_sub_cancel, Nat.add_assoc] at this ⊢
      exact this

theorem ofTree_concat (a b : List Tree) : (ofTree a).concat (ofTree b) = ofTree (a ++ b) := by
  cases a with
  | nil => simp [FlatTree.concat, ofTree, ofForestGo]
  | cons ta as =>
    cases b with
    | nil =>
      unfold FlatTree.concat
      simp only [ofTree_isEmpty, List.isEmpty_cons, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    | cons tb bs =>
      unfold FlatTree.concat
      simp only [ofTree_isEmpty, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, ofTree_length,
        roots_ofTree, rootOffsets_getLast?, Nat.zero_add]
      have hreb : (ofTree (tb :: bs)).rebase (forestSize (ta :: as) : Int) =
          ⟨ofForestGo none (forestSize (ta :: as)) (tb :: bs), some (forestSize (ta :: as))⟩ := by
        unfold FlatTree.rebase ofTree
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, shiftOpt]
        have h := ofForestGo_rebase (forestSize (ta :: as) : Int) none 0 (fun _ h => by cases h) (by omega) (tb :: bs)
        simp only [shiftOpt, Int.ofNat_zero, Int.zero_add, Int.toNat_natCast] at h
        rw [h]
        congr 2
        omega
      rw [hreb]
      have happ := ofForestGo_append none 0 (ta :: as) (tb :: bs) (by simp) (by simp)
      simp only [List.length_cons, Nat.add_sub_cancel, Nat.zero_add] at happ
      simp only [ofTree, List.cons_append, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [← List.cons_append, happ]

private theorem list_take_succ_append {α : Type} (l : List α) (k : Nat) (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]'hk] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      rw [ih k' (by simpa using hk)]

private theorem setNextSibling_length (l : List FlatNode) (i : Nat) (ns : Option Nat) :
    (setNextSibling l i ns).length = l.length := by
  unfold setNextSibling
  split <;> simp

theorem ofTree_takeRoots (ts : List Tree) (k : Nat) : (ofTree ts).takeRoots k = ofTree (ts.take k) := by
  unfold FlatTree.takeRoots
  dsimp only
  rw [roots_ofTree, rootOffsets_length]
  by_cases hk0 : k = 0
  · subst hk0; simp [FlatTree.empty, ofTree, ofForestGo]
  · have hk0' : (k == 0) = false := by simp [hk0]
    cases ts with
    | nil => simp [FlatTree.empty, ofTree, ofForestGo]
    | cons t ts' =>
      simp only [hk0', rootOffsets, List.isEmpty_cons, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : (t :: ts').length ≤ k
      · simp only [hle, ↓reduceIte, List.take_of_length_le hle]
      · simp only [hle, ↓reduceIte]
        have hklt : k < (t :: ts').length := by omega
        have hkm1 : k - 1 < (t :: ts').length := by omega
        have hgetk : (rootOffsets 0 (t :: ts')).getD k (ofTree (t :: ts')).nodes.length =
            forestSize ((t :: ts').take k) := by
          rw [List.getD_eq_getElem?_getD, rootOffsets_getElem? 0 (t :: ts') k hklt]; simp
        have hgetm : (rootOffsets 0 (t :: ts')).getD (k - 1) 0 =
            forestSize ((t :: ts').take (k - 1)) := by
          rw [List.getD_eq_getElem?_getD, rootOffsets_getElem? 0 (t :: ts') (k - 1) hkm1]; simp
        rw [show (0 :: rootOffsets (0 + treeSize t) ts') = rootOffsets 0 (t :: ts') from rfl, hgetk, hgetm]
        have htake_ne : (t :: ts').take k ≠ [] := by
          intro h; have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega
        have hdrop_ne : (t :: ts').drop k ≠ [] := by
          intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega
        have hsplit : t :: ts' = (t :: ts').take k ++ (t :: ts').drop k := (List.take_append_drop k _).symm
        have happ := ofForestGo_append none 0 ((t :: ts').take k) ((t :: ts').drop k) htake_ne hdrop_ne
        rw [← hsplit] at happ
        have htk_len : ((t :: ts').take k).length = k := List.length_take_of_le (by omega)
        rw [htk_len, List.take_take, Nat.min_eq_left (by omega)] at happ
        have hlen_pre : (setNextSibling (ofForestGo none 0 ((t :: ts').take k))
            (forestSize ((t :: ts').take (k - 1))) (some (0 + forestSize ((t :: ts').take k)))).length =
            forestSize ((t :: ts').take k) := by
          rw [setNextSibling_length, ofForestGo_length]
        have hnodes_take : (ofTree (t :: ts')).nodes.take (forestSize ((t :: ts').take k)) =
            setNextSibling (ofForestGo none 0 ((t :: ts').take k))
              (forestSize ((t :: ts').take (k - 1))) (some (0 + forestSize ((t :: ts').take k))) := by
          change (ofForestGo none 0 (t :: ts')).take _ = _
          rw [← happ, List.take_append_of_le_length (by rw [hlen_pre]; exact Nat.le_refl _)]
          exact List.take_of_length_le (by rw [hlen_pre]; exact Nat.le_refl _)
        rw [hnodes_take]
        have hset_back : ∀ (l : List FlatNode) (i : Nat) (a b : Option Nat),
            (l[i]?.map (·.nextSibling)) = some a →
            setNextSibling (setNextSibling l i b) i a = l := by
          intro l i a b h
          unfold setNextSibling
          cases hl : l[i]? with
          | none => simp [hl] at h
          | some n =>
            simp only [hl, Option.map_some, Option.some.injEq] at h
            have hi : i < l.length := (List.getElem?_eq_some_iff.mp hl).1
            rw [List.getElem?_set_self hi]
            simp only [List.set_set]
            have hneq : ({ n with nextSibling := a } : FlatNode) = n := by cases n; simp only at h; subst h; rfl
            rw [hneq]
            apply List.ext_getElem (by simp)
            intro j hj1 hj2
            by_cases hji : i = j
            · subst hji
              rw [List.getElem_set_self]
              have := List.getElem?_eq_getElem hi
              rw [hl] at this
              exact Option.some.inj this
            · rw [List.getElem_set_ne (by omega)]
        have hlast_ns : ((ofForestGo none 0 ((t :: ts').take k))[forestSize ((t :: ts').take (k - 1))]?.map
            (·.nextSibling)) = some none := by
          have htk_eq : (t :: ts').take k = (t :: ts').take (k - 1) ++ [(t :: ts')[k - 1]'hkm1] := by
            have := list_take_succ_append (t :: ts') (k - 1) hkm1
            rwa [show k - 1 + 1 = k by omega] at this
          cases hkm : k - 1 with
          | zero =>
            have hk1 : k = 1 := by omega
            subst hk1
            cases t; simp [ofForestGo, ofTreeGo, forestSize]
          | succ m =>
            have hm_ne : (t :: ts').take (k - 1) ≠ [] := by
              intro h; have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega
            have happ2 := ofForestGo_append none 0 ((t :: ts').take (k - 1)) [(t :: ts')[k - 1]'hkm1] hm_ne (by simp)
            rw [← htk_eq] at happ2
            rw [← happ2]
            have hlen_s : (setNextSibling (ofForestGo none 0 ((t :: ts').take (k - 1)))
                (forestSize (((t :: ts').take (k - 1)).take (((t :: ts').take (k - 1)).length - 1)))
                (some (0 + forestSize ((t :: ts').take (k - 1))))).length =
                forestSize ((t :: ts').take (k - 1)) := by
              rw [setNextSibling_length, ofForestGo_length]
            rw [← hkm, List.getElem?_append_right (by rw [hlen_s]; exact Nat.le_refl _), hlen_s, Nat.sub_self, ofForestGo_head]
            simp
        rw [hset_back _ _ none _ hlast_ns]
        have hisEmpty : ((t :: ts').take k).isEmpty = false := by
          cases h : (t :: ts').take k with
          | nil => exact absurd h htake_ne
          | cons _ _ => rfl
        simp [ofTree, hisEmpty]

theorem ofTree_dropRoots (ts : List Tree) (k : Nat) : (ofTree ts).dropRoots k = ofTree (ts.drop k) := by
  unfold FlatTree.dropRoots
  dsimp only
  rw [roots_ofTree, rootOffsets_length]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · simp only [hk0, beq_iff_eq, ↓reduceIte]
    by_cases hle : ts.length ≤ k
    · simp only [hle, ↓reduceIte, List.drop_eq_nil_of_le hle, FlatTree.empty, ofTree, ofForestGo, List.isEmpty_nil]
    · simp only [hle, ↓reduceIte]
      have hklt : k < ts.length := by omega
      have hgetk : (rootOffsets 0 ts).getD k (ofTree ts).nodes.length = forestSize (ts.take k) := by
        rw [List.getD_eq_getElem?_getD, rootOffsets_getElem? 0 ts k hklt]; simp
      rw [hgetk]
      have htake_ne : ts.take k ≠ [] := by
        intro h; have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega
      have hdrop_ne : ts.drop k ≠ [] := by
        intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega
      have hsplit : ts = ts.take k ++ ts.drop k := (List.take_append_drop k _).symm
      have happ := ofForestGo_append none 0 (ts.take k) (ts.drop k) htake_ne hdrop_ne
      rw [← hsplit] at happ
      have hlen_pre : (setNextSibling (ofForestGo none 0 (ts.take k))
          (forestSize ((ts.take k).take ((ts.take k).length - 1))) (some (0 + forestSize (ts.take k)))).length =
          forestSize (ts.take k) := by
        rw [setNextSibling_length, ofForestGo_length]
      have hnodes_drop : (ofTree ts).nodes.drop (forestSize (ts.take k)) =
          ofForestGo none (forestSize (ts.take k)) (ts.drop k) := by
        change (ofForestGo none 0 ts).drop _ = _
        rw [← happ, List.drop_append_of_le_length (by rw [hlen_pre]; exact Nat.le_refl _)]
        have hd0 : (setNextSibling (ofForestGo none 0 (ts.take k))
            (forestSize ((ts.take k).take ((ts.take k).length - 1)))
            (some (0 + forestSize (ts.take k)))).drop (forestSize (ts.take k)) = [] :=
          List.drop_eq_nil_of_le (by rw [hlen_pre]; exact Nat.le_refl _)
        rw [hd0, List.nil_append, Nat.zero_add]
      rw [hnodes_drop]
      unfold FlatTree.rebase
      have hreb := ofForestGo_rebase (-(forestSize (ts.take k) : Int)) none (forestSize (ts.take k))
        (fun _ h => by cases h) (by omega) (ts.drop k)
      simp only [shiftOpt, Int.add_right_neg, Int.toNat_zero] at hreb ⊢
      rw [hreb]
      have hisEmpty : (ts.drop k).isEmpty = false := by
        cases h : ts.drop k with
        | nil => exact absurd h hdrop_ne
        | cons _ _ => rfl
      simp [ofTree, hisEmpty]

section WfToTree

private theorem wfFlat_toTreeAt_fits (f : FlatTree) (hw : WfFlat f) :
    ∀ (fuel : Nat),
      (∀ i (hi : i < f.nodes.length), 2 * (f.nodes.length - i) ≤ fuel →
        let t := toTreeAt f i
        t.start = (f.nodes[i]'hi).start ∧ t.stop = (f.nodes[i]'hi).stop ∧
          t.start < t.stop ∧ Fits t.start t.stop t.children ∧ TreeLinesOKTree t) ∧
      (∀ i (hi : i < f.nodes.length), 2 * (f.nodes.length - i) + 1 ≤ fuel →
        ∀ lo hi_b, lo ≤ (f.nodes[i]'hi).start →
          (∀ j (hj : j < f.nodes.length), (f.nodes[j]'hj).parent = (f.nodes[i]'hi).parent → (f.nodes[j]'hj).stop ≤ hi_b) →
          Fits lo hi_b (toForestAt f i) ∧ TreeLinesOK (toForestAt f i))
  | 0 => ⟨fun i hi h => by omega, fun i hi h => by omega⟩
  | fuel + 1 =>
    let ih := wfFlat_toTreeAt_fits f hw fuel
    ⟨fun i hi hfuel => by
      dsimp only
      have hwn := hw.2.2 i hi
      rw [toTreeAt_some (List.getElem?_eq_getElem hi)]
      simp only [Tree.start, Tree.stop, Tree.children]
      refine ⟨trivial, trivial, hwn.1, ?_, ?_⟩
      · cases hfc : (f.nodes[i]'hi).firstChild with
        | none => exact .nil
        | some c =>
          have hfc_ok := hwn.2.2.1; rw [hfc] at hfc_ok
          obtain ⟨rfl, hc, hpar⟩ := hfc_ok
          have hcp := (hw.2.2 (i + 1) hc).2.1
          rw [hpar] at hcp
          obtain ⟨_, hcs, _⟩ := hcp
          simp only [Nat.lt_succ_self, hc, and_self, ↓reduceIte]
          exact (ih.2 (i + 1) hc (by omega) (f.nodes[i]'hi).start (f.nodes[i]'hi).stop hcs fun j hj hjp => by
            rw [hpar] at hjp
            have hjp_ok := (hw.2.2 j hj).2.1
            rw [hjp] at hjp_ok
            exact hjp_ok.2.2).1
      · refine ⟨hwn.2.2.2.2.2, ?_⟩
        cases hfc : (f.nodes[i]'hi).firstChild with
        | none => trivial
        | some c =>
          have hfc_ok := hwn.2.2.1; rw [hfc] at hfc_ok
          obtain ⟨rfl, hc, hpar⟩ := hfc_ok
          have hcp := (hw.2.2 (i + 1) hc).2.1
          rw [hpar] at hcp
          obtain ⟨_, hcs, _⟩ := hcp
          simp only [Nat.lt_succ_self, hc, and_self, ↓reduceIte]
          exact (ih.2 (i + 1) hc (by omega) (f.nodes[i]'hi).start (f.nodes[i]'hi).stop hcs fun j hj hjp => by
            rw [hpar] at hjp
            have hjp_ok := (hw.2.2 j hj).2.1
            rw [hjp] at hjp_ok
            exact hjp_ok.2.2).2,
     fun i hi hfuel lo hi_b hlo hhi => by
      have hwn := hw.2.2 i hi
      have ht := ih.1 i hi (by omega)
      dsimp only at ht
      obtain ⟨hts, hte, htlt, htf, htl⟩ := ht
      rw [toForestAt_some (List.getElem?_eq_getElem hi)]
      have hstop_le : (f.nodes[i]'hi).stop ≤ hi_b := hhi i hi rfl
      cases hns : (f.nodes[i]'hi).nextSibling with
      | none =>
        cases hto : toTreeAt f i with
        | mk tg s e cs ls =>
          simp only [hto, Tree.start, Tree.stop, Tree.children] at hts hte htlt htf htl
          exact ⟨.cons (by omega) htlt htf (by omega) .nil, ⟨htl, trivial⟩⟩
      | some s =>
        have hns_ok := hwn.2.2.2.1; rw [hns] at hns_ok
        obtain ⟨his, hs, hpar, hstop⟩ := hns_ok
        simp only [his, hs, and_self, ↓reduceIte]
        have hrest := ih.2 s hs (by omega) (f.nodes[i]'hi).stop hi_b hstop (fun j hj hjp =>
          hhi j hj (hjp.trans hpar))
        cases hto : toTreeAt f i with
        | mk tg st en cs ls =>
          simp only [hto, Tree.start, Tree.stop, Tree.children] at hts hte htlt htf htl
          exact ⟨.cons (by omega) htlt htf (by omega) (by rw [hte]; exact hrest.1), ⟨htl, hrest.2⟩⟩⟩

private theorem maxStop_exists (f : FlatTree) : ∃ hi, ∀ j (hj : j < f.nodes.length), (f.nodes[j]'hj).stop ≤ hi := by
  induction f.nodes with
  | nil => exact ⟨0, fun _ h => by simp at h⟩
  | cons n ns ih =>
    obtain ⟨hi, hhi⟩ := ih
    refine ⟨max n.stop hi, fun j hj => ?_⟩
    cases j with
    | zero => exact Nat.le_max_left _ _
    | succ j' => exact Nat.le_trans (hhi j' (by simpa using hj)) (Nat.le_max_right _ _)

theorem wfFlat_toTree_fits_lines (f : FlatTree) (hw : WfFlat f) :
    ∃ hi, Fits 0 hi (toTree f) ∧ TreeLinesOK (toTree f) := by
  obtain ⟨hi, hhi⟩ := maxStop_exists f
  refine ⟨hi, ?_⟩
  cases hnodes : f.nodes with
  | nil =>
    have hfr : f.firstRoot = none := by simpa [hnodes] using hw.1
    simp [toTree, hfr, TreeLinesOK]
    exact .nil
  | cons hd tl =>
    have h0 : 0 < f.nodes.length := by simp [hnodes]
    have hfr : f.firstRoot = some 0 := by simpa [hnodes] using hw.1
    rw [toTree, hfr]
    exact (wfFlat_toTreeAt_fits f hw (2 * f.nodes.length + 1)).2 0 h0 (by omega) 0 hi
      (Nat.zero_le _) (fun j hj _ => hhi j hj)

end WfToTree

section SpliceWf

private theorem fits_mono {lo lo' hi hi' : Nat} {ts : List Tree} (h : Fits lo hi ts) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    Fits lo' hi' ts := by
  induction h generalizing lo' hi' with
  | nil => exact .nil
  | cons a b c d e _ ih => exact .cons (Nat.le_trans h1 a) b c (Nat.le_trans d h2) (ih (Nat.le_refl _) h2)

private theorem fits_append {lo hi : Nat} {a b : List Tree}
    (ha : Fits lo hi a) (hb0 : a = [] → Fits lo hi b) (hb : Fits 0 hi b)
    (hord : ∀ ta tb, a.getLast? = some ta → b.head? = some tb → ta.stop ≤ tb.start) :
    Fits lo hi (a ++ b) := by
  induction ha with
  | nil => exact hb0 rfl
  | @cons lo hi s e tg cs ts ls hlo hlt hfc hhi hrest _ ih =>
    cases ts with
    | nil =>
      simp only [List.singleton_append]
      cases hb with
      | nil => exact .cons hlo hlt hfc hhi .nil
      | cons _ b2 b3 b4 b5 =>
        have hle := hord (.mk tg s e cs ls) _ rfl rfl
        exact .cons hlo hlt hfc hhi (.cons hle b2 b3 b4 b5)
    | cons u us =>
      refine .cons hlo hlt hfc hhi (ih (fun h => by cases h) hb ?_)
      intro ta tb hta htb
      exact hord ta tb (by simpa using hta) htb

private theorem boundaryOrdered_ofTree {a b : List Tree}
    (h : match (roots (ofTree a)).getLast?, (ofTree b).firstRoot with
      | some i, some j =>
        match (ofTree a).nodes[i]?, (ofTree b).nodes[j]? with
        | some na, some nb => na.stop ≤ nb.start
        | _, _ => True
      | _, _ => True) :
    ∀ ta tb, a.getLast? = some ta → b.head? = some tb → ta.stop ≤ tb.start := by
  intro ta tb hta htb
  cases a with
  | nil => simp at hta
  | cons a0 as =>
    cases b with
    | nil => simp at htb
    | cons b0 bs =>
      simp only [List.head?_cons, Option.some.injEq] at htb
      subst htb
      rw [roots_ofTree, rootOffsets_getLast?] at h
      have hfb : (ofTree (b0 :: bs)).firstRoot = some 0 := rfl
      rw [hfb] at h
      have hb0 : (ofTree (b0 :: bs)).nodes[0]? = some ⟨b0.tag, b0.start, b0.stop, none,
          if b0.children.isEmpty then none else some 1,
          if bs.isEmpty then none else some (treeSize b0), b0.lines⟩ := by
        simpa [ofTree] using ofForestGo_head none 0 b0 bs
      have ha_last : (ofTree (a0 :: as)).nodes[forestSize ((a0 :: as).take as.length)]? =
          some ⟨ta.tag, ta.start, ta.stop, none,
            if ta.children.isEmpty then none else some (forestSize ((a0 :: as).take as.length) + 1),
            none, ta.lines⟩ := by
        have hsplit : a0 :: as = (a0 :: as).take as.length ++ [ta] := by
          have hlen : (a0 :: as).length = as.length + 1 := rfl
          have hget : (a0 :: as)[as.length]'(by omega) = ta := by
            rw [List.getLast?_eq_getElem?] at hta
            simp only [List.length_cons, Nat.add_sub_cancel] at hta
            have h1 := List.getElem?_eq_getElem (i := as.length) (l := a0 :: as) (by simp)
            rw [hta] at h1
            exact Option.some.inj h1.symm
          have htake_s := list_take_succ_append (a0 :: as) as.length (by simp)
          rw [hget] at htake_s
          simpa [List.take_length] using htake_s
        cases as with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hta
          subst hta
          simpa [ofTree, forestSize] using ofForestGo_head none 0 a0 []
        | cons a1 as' =>
          have htake_ne : (a0 :: a1 :: as').take (a1 :: as').length ≠ [] := by simp
          have happ := ofForestGo_append none 0 ((a0 :: a1 :: as').take (a1 :: as').length) [ta] htake_ne (by simp)
          rw [← hsplit] at happ
          change (ofForestGo none 0 (a0 :: a1 :: as'))[_]? = _
          rw [← happ]
          have hlen_s : (setNextSibling (ofForestGo none 0 ((a0 :: a1 :: as').take (a1 :: as').length))
              (forestSize (((a0 :: a1 :: as').take (a1 :: as').length).take
                (((a0 :: a1 :: as').take (a1 :: as').length).length - 1)))
              (some (0 + forestSize ((a0 :: a1 :: as').take (a1 :: as').length)))).length =
              forestSize ((a0 :: a1 :: as').take (a1 :: as').length) := by
            unfold setNextSibling; split <;> simp [ofForestGo_length]
          rw [List.getElem?_append_right (by omega), hlen_s, Nat.sub_self, Nat.zero_add, ofForestGo_head]
          simp
      simp only [Nat.zero_add, ha_last, hb0] at h
      exact h

def BoundaryOrd (a b : FlatTree) : Prop :=
  match (roots a).getLast?, b.firstRoot with
  | some i, some j =>
    match a.nodes[i]?, b.nodes[j]? with
    | some na, some nb => na.stop ≤ nb.start
    | _, _ => True
  | _, _ => True

def spliceSuf (old : FlatTree) (resume : Option Nat) (d : Int) : FlatTree :=
  match resume with
  | some i => (old.dropRoots i).shift d
  | none => FlatTree.empty

theorem splice_wf_core (old : FlatTree) (keep : Nat) (fresh : FlatTree) (resume : Option Nat) (d : Int)
    (ho : WfFlat old) (hf : WfFlat fresh)
    (hsh : match resume with | some i => ShiftOk d (old.dropRoots i) | none => True)
    (hpf : BoundaryOrd (old.takeRoots keep) fresh)
    (hfs : BoundaryOrd fresh (spliceSuf old resume d))
    (hps : fresh.nodes.isEmpty → BoundaryOrd (old.takeRoots keep) (spliceSuf old resume d)) :
    WfFlat (FlatTree.splice old keep fresh resume d) := by
  have hpre_wf : WfFlat (old.takeRoots keep) := by
    rw [← ofTree_toTree_proof old ho, ofTree_takeRoots]
    obtain ⟨hi, hfits, hlines⟩ := wfFlat_toTree_fits_lines old ho
    have htake_fits : ∀ (ts : List Tree) (lo hi k : Nat), Fits lo hi ts → Fits lo hi (ts.take k) := by
      intro ts lo hi k h
      induction h generalizing k with
      | nil => simp; exact .nil
      | cons a b c d e _ ih =>
        cases k with
        | zero => simp; exact .nil
        | succ k' => exact .cons a b c d (ih k')
    have htake_lines : ∀ (ts : List Tree) (k : Nat), TreeLinesOK ts → TreeLinesOK (ts.take k) := by
      intro ts k h
      induction ts generalizing k with
      | nil => simp [TreeLinesOK]
      | cons t ts ih =>
        cases k with
        | zero => simp [TreeLinesOK]
        | succ k' => exact ⟨h.1, ih k' h.2⟩
    exact wfFlat_ofTree_proof (htake_fits _ _ _ _ hfits) (htake_lines _ _ hlines)
  let pre := old.takeRoots keep
  let suf := spliceSuf old resume d
  have hsuf_wf : WfFlat suf := by
    dsimp only [suf, spliceSuf]
    cases hres : resume with
    | none => exact wfFlat_ofTree_proof (lo := 0) (hi := 0) .nil trivial
    | some i =>
      rw [hres] at hsh
      have hdrop_wf : WfFlat (old.dropRoots i) := by
        rw [← ofTree_toTree_proof old ho, ofTree_dropRoots]
        obtain ⟨hi, hfits, hlines⟩ := wfFlat_toTree_fits_lines old ho
        have hdrop_fits : ∀ (ts : List Tree) (lo hi k : Nat), Fits lo hi ts → Fits 0 hi (ts.drop k) := by
          intro ts lo hi k h
          induction h generalizing k with
          | nil => simp; exact .nil
          | cons a b c d e _ ih =>
            cases k with
            | zero => exact .cons (Nat.zero_le _) b c d e
            | succ k' => exact ih k'
        have hdrop_lines : ∀ (ts : List Tree) (k : Nat), TreeLinesOK ts → TreeLinesOK (ts.drop k) := by
          intro ts k h
          induction ts generalizing k with
          | nil => simp [TreeLinesOK]
          | cons t ts ih =>
            cases k with
            | zero => exact h
            | succ k' => exact ih k' h.2
        exact wfFlat_ofTree_proof (hdrop_fits _ _ _ _ hfits) (hdrop_lines _ _ hlines)
      exact shift_wf_proof d (old.dropRoots i) hdrop_wf hsh
  have hpre_eq : pre = ofTree (toTree pre) := (ofTree_toTree_proof pre hpre_wf).symm
  have hfr_eq : fresh = ofTree (toTree fresh) := (ofTree_toTree_proof fresh hf).symm
  have hsuf_eq : suf = ofTree (toTree suf) := (ofTree_toTree_proof suf hsuf_wf).symm
  obtain ⟨h1, hf1, hl1⟩ := wfFlat_toTree_fits_lines pre hpre_wf
  obtain ⟨h2, hf2, hl2⟩ := wfFlat_toTree_fits_lines fresh hf
  obtain ⟨h3, hf3, hl3⟩ := wfFlat_toTree_fits_lines suf hsuf_wf
  let H := max h1 (max h2 h3)
  have hf1' : Fits 0 H (toTree pre) := fits_mono hf1 (Nat.le_refl 0) (Nat.le_max_left _ _)
  have hf2' : Fits 0 H (toTree fresh) := fits_mono hf2 (Nat.le_refl 0) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hf3' : Fits 0 H (toTree suf) := fits_mono hf3 (Nat.le_refl 0) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  unfold BoundaryOrd at hpf hfs hps
  have hpf' : ∀ ta tb, (toTree pre).getLast? = some ta → (toTree fresh).head? = some tb → ta.stop ≤ tb.start :=
    boundaryOrdered_ofTree (by rw [← hpre_eq, ← hfr_eq]; exact hpf)
  have hfs' : ∀ ta tb, (toTree fresh).getLast? = some ta → (toTree suf).head? = some tb → ta.stop ≤ tb.start :=
    boundaryOrdered_ofTree (by rw [← hfr_eq, ← hsuf_eq]; exact hfs)
  have h12 : Fits 0 H (toTree pre ++ toTree fresh) := fits_append hf1' (fun _ => hf2') hf2' hpf'
  have h123 : Fits 0 H ((toTree pre ++ toTree fresh) ++ toTree suf) := by
    apply fits_append h12 (fun _ => hf3') hf3'
    intro ta tb hta htb
    cases hfr_t : toTree fresh with
    | nil =>
      have hfr_e : fresh.nodes.isEmpty = true := by
        rw [hfr_eq, hfr_t]; rfl
      have hps' := boundaryOrdered_ofTree (a := toTree pre) (b := toTree suf) (by rw [← hpre_eq, ← hsuf_eq]; exact hps hfr_e)
      simp only [hfr_t, List.append_nil] at hta
      exact hps' ta tb hta htb
    | cons f0 fs =>
      rw [hfr_t] at hta hfs'
      rw [List.getLast?_append] at hta
      have hne : (f0 :: fs).getLast? ≠ none := by simp
      cases hgl : (f0 :: fs).getLast? with
      | none => exact absurd hgl hne
      | some x =>
        rw [hgl] at hta
        have hta' : some x = some ta := by cases (toTree pre).getLast? <;> simpa using hta
        cases hta'
        exact hfs' ta tb hgl htb
  have hlines123 : TreeLinesOK ((toTree pre ++ toTree fresh) ++ toTree suf) := by
    have hta : ∀ a b, TreeLinesOK a → TreeLinesOK b → TreeLinesOK (a ++ b) := by
      intro a b ha hb
      induction a with
      | nil => exact hb
      | cons t ts ih => exact ⟨ha.1, ih ha.2⟩
    exact hta _ _ (hta _ _ hl1 hl2) hl3
  unfold FlatTree.splice
  change WfFlat ((pre.concat fresh).concat suf)
  rw [hpre_eq, hfr_eq, hsuf_eq, ofTree_concat, ofTree_concat]
  exact wfFlat_ofTree_proof h123 hlines123

end SpliceWf

section ReparseFlat

private def PLine.shiftN (d : Nat) (l : PLine) : PLine :=
  ⟨l.lstart + d, l.start + d, l.stop + d, l.text⟩

private def LineSpan.shiftN (d : Nat) (ls : LineSpan) : LineSpan :=
  ⟨ls.start + d, ls.stop + d, ls.leftover⟩

private theorem toNat_add (a b : Nat) : ((a : Int) + (b : Int)).toNat = a + b := by omega

private theorem lineSpan_shift_nat (d : Nat) (ls : LineSpan) :
    LineSpan.shift (d : Int) ls = LineSpan.shiftN d ls := by
  simp [LineSpan.shift, LineSpan.shiftN, toNat_add]

private theorem lineSpan_shift_nat_map (d : Nat) (ls : List LineSpan) :
    ls.map (LineSpan.shift (d : Int)) = ls.map (LineSpan.shiftN d) := by
  apply List.map_congr_left
  intro x _
  exact lineSpan_shift_nat d x

private def Kind.shiftN (d : Nat) : Kind → Kind
  | .quote => .quote
  | .list o => .list o
  | .item last => .item (last + d)
  | .para lines => .para (lines.map (PLine.shiftN d))
  | .fence lines => .fence (lines.map (LineSpan.shiftN d))
  | .indented last lines blanks =>
    .indented (last + d) (lines.map (LineSpan.shiftN d)) (blanks.map (LineSpan.shiftN d))
  | .math cl lines => .math cl (lines.map (LineSpan.shiftN d))
  | .html => .html

private def Node.shiftN (d : Nat) (n : Node) : Node :=
  ⟨n.kind.shiftN d, n.lstart + d, n.start + d, n.stop + d, forestShift (d : Int) n.children⟩

private def Bld.shiftN (d : Nat) (bl : Bld) : Bld :=
  ⟨bl.stack.map (Node.shiftN d), forestShift (d : Int) bl.out⟩

private theorem forestShift_append (d : Int) (a b : List Tree) :
    forestShift d (a ++ b) = forestShift d a ++ forestShift d b := by
  induction a with
  | nil => rfl
  | cons t ts ih => simp [forestShift, ih]

private theorem treeShift_snap (d : Nat) (l : Nat) (t : Tree) :
    (t.snap l).shift (d : Int) = (t.shift (d : Int)).snap (l + d) := by
  cases t; simp [Tree.snap, Tree.shift, toNat_add]

private theorem treeShift_stop (d : Nat) (t : Tree) :
    (t.shift (d : Int)).stop = t.stop + d := by
  cases t; simp [Tree.shift, Tree.stop, toNat_add]

private theorem forestShift_getLast?_stop (d : Nat) (ts : List Tree) :
    ((forestShift (d : Int) ts).getLast?.map Tree.stop) = (ts.getLast?.map fun t => t.stop + d) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases ts with
    | nil => simp [forestShift, treeShift_stop]
    | cons u us => simpa [forestShift] using ih

private theorem attach_shiftN (d : Nat) (t : Tree) (l : Nat) (bl : Bld) :
    (bl.attach t l).shiftN d = (bl.shiftN d).attach (t.shift (d : Int)) (l + d) := by
  cases bl with
  | mk st out =>
    cases st with
    | nil => simp [Bld.attach, Bld.shiftN, forestShift_append, forestShift, treeShift_snap]
    | cons n ns => simp [Bld.attach, Bld.shiftN, Node.shiftN, forestShift_append, forestShift]

private theorem mapTop_shiftN (d : Nat) (f g : Node → Node) (h : ∀ n, (f n).shiftN d = g (n.shiftN d)) (bl : Bld) :
    (bl.mapTop f).shiftN d = (bl.shiftN d).mapTop g := by
  cases bl with
  | mk st out =>
    cases st with
    | nil => rfl
    | cons n ns => simp [Bld.mapTop, Bld.shiftN, h]

private theorem defsBlock_shiftN (d : Nat) (n : Node) (lines : List PLine) (k : Nat) (bl : Bld) :
    (bl.defsBlock n lines k).shiftN d = (bl.shiftN d).defsBlock (n.shiftN d) (lines.map (PLine.shiftN d)) k := by
  cases bl with
  | mk st out =>
    unfold Bld.defsBlock
    simp only [Bld.shiftN, List.getElem?_map]
    cases st with
    | nil =>
      cases lines[k - 1]? with
      | none => rfl
      | some last =>
        simp only [Option.map_some]
        split
        · rw [← Bld.shiftN, attach_shiftN]; rfl
        · rfl
    | cons m ms =>
      cases lines[k - 1]? with
      | none => rfl
      | some last =>
        simp only [Option.map_some]
        split
        · simp only [Bld.mapTop, List.map_cons]
          congr 1
          cases m with
          | mk mk ls st en cs =>
            cases mk with
            | item last_i =>
              simp only [bumpItem, Node.shiftN, Kind.shiftN, PLine.shiftN]
              congr 1; congr 1; congr 1; omega
            | _ => simp [bumpItem, Node.shiftN, Kind.shiftN]
        · rfl

private theorem paraBlock_shiftN (d : Nat) (le : Nat) (setext : Option Nat) (bl : Bld) (lines : List PLine) :
    (bl.paraBlock le setext lines).shiftN d = (bl.shiftN d).paraBlock (le + d) setext (lines.map (PLine.shiftN d)) := by
  unfold Bld.paraBlock
  cases lines with
  | nil => rfl
  | cons first rest =>
    simp only [List.map_cons]
    rw [attach_shiftN]
    congr 1
    cases setext with
    | some lv => simp [Tree.shift, PLine.shiftN, toNat_add, forestShift]
    | none =>
      have hgl : ((PLine.shiftN d first :: rest.map (PLine.shiftN d)).getLast (by simp)).stop =
          ((first :: rest).getLast (by simp)).stop + d := by
        have hgl' := List.getLast_map (f := PLine.shiftN d) (l := first :: rest) (by simp)
        exact congrArg PLine.stop hgl'
      rw [hgl]
      simp [Tree.shift, PLine.shiftN, toNat_add, forestShift]

private theorem paragraph_shiftN (d : Nat) (le : Nat) (n : Node) (lines : List PLine) (setext : Option Nat) (bl : Bld) :
    (bl.paragraph le n lines setext).shiftN d =
      (bl.shiftN d).paragraph (le + d) (n.shiftN d) (lines.map (PLine.shiftN d)) setext := by
  unfold Bld.paragraph
  dsimp only
  have htxt : (lines.map (PLine.shiftN d)).map (·.text) = lines.map (·.text) := by
    simp [List.map_map, Function.comp, PLine.shiftN]
  rw [htxt, ← List.map_drop, paraBlock_shiftN, defsBlock_shiftN]

private theorem closeTop_shiftN (d : Nat) (bl : Bld) : (bl.closeTop).shiftN d = (bl.shiftN d).closeTop := by
  cases bl with
  | mk st out =>
    cases st with
    | nil => rfl
    | cons n ns =>
      unfold Bld.closeTop
      simp only [Bld.shiftN, List.map_cons]
      cases hk : n.kind with
      | para lines =>
        simp only [Node.shiftN, hk, Kind.shiftN]
        have := paragraph_shiftN d 0 n lines none ⟨ns, out⟩
        simp only [Bld.shiftN, Node.shiftN, hk, Kind.shiftN, Nat.zero_add] at this
        exact this
      | quote =>
        simp only [Node.shiftN, hk, Kind.shiftN]
        rw [← Bld.shiftN, attach_shiftN]
        simp [Tree.shift, toNat_add, Bld.shiftN]
      | list o =>
        simp only [Node.shiftN, hk, Kind.shiftN]
        rw [← Bld.shiftN, attach_shiftN]
        simp only [Tree.shift, forestShift_getLast?_stop, toNat_add, Bld.shiftN]
        cases n.children.getLast? <;> simp
      | item last =>
        simp only [Node.shiftN, hk, Kind.shiftN]
        rw [← Bld.shiftN, attach_shiftN]
        simp only [Tree.shift, forestShift_getLast?_stop, toNat_add, Bld.shiftN]
        cases n.children.getLast? with
        | none => simp
        | some t =>
          simp only [Option.map_some, Option.getD_some]
          congr 2
          omega
      | fence lines =>
        simp only [Node.shiftN, hk, Kind.shiftN]
        rw [← Bld.shiftN, attach_shiftN]
        simp [Tree.shift, lineSpan_shift_nat_map, toNat_add, forestShift, Bld.shiftN]
      | indented last lines blanks =>
        simp only [Node.shiftN, hk, Kind.shiftN]
        rw [← Bld.shiftN, attach_shiftN]
        simp [Tree.shift, lineSpan_shift_nat_map, toNat_add, forestShift, Bld.shiftN]
      | math cl lines =>
        simp only [Node.shiftN, hk, Kind.shiftN]
        rw [← Bld.shiftN, attach_shiftN]
        simp [Tree.shift, lineSpan_shift_nat_map, toNat_add, forestShift, Bld.shiftN]
      | html =>
        simp only [Node.shiftN, hk, Kind.shiftN]
        rw [← Bld.shiftN, attach_shiftN]
        simp [Tree.shift, toNat_add, forestShift, Bld.shiftN]

private theorem closeAll_shiftN (d : Nat) (bl : Bld) : bl.closeAll.shiftN d = (bl.shiftN d).closeAll := by
  induction bl using Bld.closeAll.induct with
  | case1 bl hb =>
    rw [Bld.closeAll]
    conv => rhs; rw [Bld.closeAll]
    have hb' : (bl.shiftN d).stack = [] := by simp [Bld.shiftN, hb]
    simp only [hb, hb', dite_true]
  | case2 bl hb ih =>
    rw [Bld.closeAll]
    conv => rhs; rw [Bld.closeAll]
    have hb' : (bl.shiftN d).stack ≠ [] := by simp [Bld.shiftN, hb]
    simp only [hb, hb', dite_false]
    rw [← closeTop_shiftN]
    exact ih

private theorem apply_shiftN (d : Nat) (c : Ctx) (bl : Bld) (e : Event) :
    (bl.apply c e).shiftN d = (bl.shiftN d).apply ⟨c.ls + d, c.le + d, c.b⟩ e := by
  cases e with
  | close => exact closeTop_shiftN d bl
  | quote p =>
    simp only [Bld.apply, Bld.push, Bld.shiftN, Node.shiftN, Kind.shiftN, List.map_cons, forestShift,
      Bld.mk.injEq, List.cons.injEq, Node.mk.injEq, true_and, and_true]
    omega
  | list p o =>
    simp only [Bld.apply, Bld.push, Bld.shiftN, Node.shiftN, Kind.shiftN, List.map_cons, forestShift,
      Bld.mk.injEq, List.cons.injEq, Node.mk.injEq, true_and, and_true]
    omega
  | item p _ _ =>
    simp only [Bld.apply, Bld.push, Bld.shiftN, Node.shiftN, Kind.shiftN, List.map_cons, forestShift,
      Bld.mk.injEq, List.cons.injEq, Node.mk.injEq, true_and, and_true]
    omega
  | para p q =>
    simp only [Bld.apply, Bld.push, Bld.shiftN, Node.shiftN, Kind.shiftN, PLine.shiftN, List.map_cons,
      List.map_nil, forestShift, Bld.mk.injEq, List.cons.injEq, Node.mk.injEq, Kind.para.injEq,
      PLine.mk.injEq, true_and, and_true]
    exact ⟨by omega, by omega⟩
  | paraLine p q =>
    apply mapTop_shiftN
    intro n
    cases n with
    | mk nk ls st en cs =>
      cases nk <;> simp [addLine, Node.shiftN, Kind.shiftN, PLine.shiftN, Nat.add_right_comm]
  | setext lv =>
    cases bl with
    | mk st out =>
      cases st with
      | nil => rfl
      | cons n ns =>
        unfold Bld.apply Bld.setext
        simp only [Bld.shiftN, List.map_cons]
        cases hk : n.kind with
        | para lines =>
          simp only [Node.shiftN, hk, Kind.shiftN]
          have := paragraph_shiftN d c.le n lines (some lv) ⟨ns, out⟩
          simpa [Bld.shiftN, Node.shiftN, hk, Kind.shiftN] using this
        | _ => simp [Node.shiftN, hk, Kind.shiftN]
  | atx p lv _ _ =>
    rw [Bld.apply, Bld.apply, attach_shiftN]
    simp only [Tree.shift, forestShift]
    congr 1; congr 1 <;> omega
  | rule p =>
    rw [Bld.apply, Bld.apply, attach_shiftN]
    simp only [Tree.shift, forestShift]
    congr 1; congr 1 <;> omega
  | fence p _ =>
    simp [Bld.apply, Bld.push, Bld.shiftN, Node.shiftN, Kind.shiftN, forestShift, Nat.add_right_comm]
  | code p q lo _ =>
    apply mapTop_shiftN
    intro n
    cases n with
    | mk nk ls st en cs =>
      cases nk with
      | fence lines => simp [codeLine, Node.shiftN, Kind.shiftN, LineSpan.shiftN, Nat.add_right_comm]
      | indented last lines blanks =>
        by_cases hsp : ((c.b.drop p).take (q - p)).all isSpace = true <;>
          simp [hsp, codeLine, Node.shiftN, Kind.shiftN, LineSpan.shiftN, Nat.add_right_comm]
      | _ => simp [codeLine, Node.shiftN, Kind.shiftN]
  | blank =>
    apply mapTop_shiftN
    intro n
    cases n with
    | mk nk ls st en cs =>
      cases nk <;> simp [blankCodeLine, Node.shiftN, Kind.shiftN, LineSpan.shiftN, Nat.add_right_comm]
  | fenceEnd =>
    unfold Bld.apply Bld.closeLine
    rw [closeTop_shiftN, mapTop_shiftN d _ (fun n => { n with stop := c.le + d }) (fun n => by simp [Node.shiftN])]
  | htmlEnd =>
    unfold Bld.apply Bld.closeLine
    rw [closeTop_shiftN, mapTop_shiftN d _ (fun n => { n with stop := c.le + d }) (fun n => by simp [Node.shiftN])]
  | indented p q lo =>
    simp [Bld.apply, Bld.push, Bld.shiftN, Node.shiftN, Kind.shiftN, LineSpan.shiftN, forestShift, Nat.add_right_comm]
  | math p =>
    simp [Bld.apply, Bld.push, Bld.shiftN, Node.shiftN, Kind.shiftN, forestShift, Nat.add_right_comm]
  | mathLine p q lo =>
    apply mapTop_shiftN
    intro n
    cases n with
    | mk nk ls st en cs =>
      cases nk <;> simp [mathLine, Node.shiftN, Kind.shiftN, LineSpan.shiftN, Nat.add_right_comm]
  | mathEnd _ =>
    unfold Bld.apply Bld.closeLine
    rw [closeTop_shiftN, mapTop_shiftN d _ (fun n => { n with stop := c.le + d }) (fun n => by simp [Node.shiftN]),
      mapTop_shiftN d _ closeMath (fun n => by cases n with | mk nk _ _ _ _ => cases nk <;> simp [closeMath, Node.shiftN, Kind.shiftN])]
  | html p =>
    simp [Bld.apply, Bld.push, Bld.shiftN, Node.shiftN, Kind.shiftN, forestShift, Nat.add_right_comm]

private theorem applyAll_shiftN (d : Nat) (c : Ctx) (bl : Bld) (evs : List Event) :
    (bl.applyAll c evs).shiftN d = (bl.shiftN d).applyAll ⟨c.ls + d, c.le + d, c.b⟩ evs := by
  induction evs generalizing bl with
  | nil => rfl
  | cons e es ih =>
    simp only [Bld.applyAll, List.foldl_cons] at ih ⊢
    rw [ih, apply_shiftN]

private theorem endLine_shiftN (d : Nat) (le : Nat) (bl : Bld) :
    (bl.endLine le).shiftN d = (bl.shiftN d).endLine (le + d) := by
  simp [Bld.endLine, Bld.shiftN, List.map_map, Function.comp, Node.shiftN]

private theorem buildFrom_shiftN (d : Nat) : ∀ (lines : List (List Char)) (st : State) (bl : Bld) (pos : Nat),
    (buildFrom st bl pos lines).shiftN d = buildFrom st (bl.shiftN d) (pos + d) lines
  | [], _, _, _ => rfl
  | line :: rest, st, bl, pos => by
    simp only [buildFrom]
    rw [buildFrom_shiftN d rest, endLine_shiftN, applyAll_shiftN, Nat.add_right_comm]

theorem buildAt_eq_shift (pos : Nat) (lines : List (List Char)) :
    buildAt pos lines = forestShift (pos : Int) (build lines) := by
  unfold buildAt build
  have h := buildFrom_shiftN pos lines State.init ⟨[], []⟩ 0
  have h0 : Bld.shiftN pos ⟨[], []⟩ = ⟨[], []⟩ := rfl
  simp only [Nat.zero_add, h0] at h
  have hc := closeAll_shiftN pos (buildFrom State.init ⟨[], []⟩ 0 lines)
  rw [h] at hc
  exact (congrArg Bld.out hc).symm

private theorem forestShift_compose (d : Int) (pos : Nat) (h : 0 ≤ (pos : Int) + d) :
    ∀ ts : List Tree, forestShift d (forestShift (pos : Int) ts) = forestShift ((pos : Int) + d) ts := by
  intro ts
  exact go_f ts
where
  go_t : ∀ t : Tree, (t.shift (pos : Int)).shift d = t.shift ((pos : Int) + d)
    | .mk tg s e cs ls => by
      simp only [Tree.shift, List.map_map, Tree.mk.injEq, true_and]
      refine ⟨by omega, by omega, go_f cs, ?_⟩
      apply List.map_congr_left
      intro x _
      simp only [Function.comp, LineSpan.shift, LineSpan.mk.injEq]
      exact ⟨by omega, by omega, trivial⟩
  go_f : ∀ ts : List Tree, forestShift d (forestShift (pos : Int) ts) = forestShift ((pos : Int) + d) ts
    | [] => rfl
    | t :: ts => by simp [forestShift, go_t t, go_f ts]

private theorem buildFrom_append : ∀ (xs ys : List (List Char)) (st : State) (bl : Bld) (pos : Nat),
    buildFrom st bl pos (xs ++ ys) =
      buildFrom (xs.foldl (fun s l => step s (lineText l)) st)
        (buildFrom st bl pos xs) (pos + (xs.map List.length).sum) ys
  | [], ys, st, bl, pos => by simp [buildFrom]
  | x :: xs, ys, st, bl, pos => by
    simp only [List.cons_append, buildFrom, List.foldl_cons, List.map_cons, List.sum_cons]
    rw [buildFrom_append xs ys, Nat.add_assoc]
    rfl

private theorem attach_out_append (pre : List Tree) (t : Tree) (l : Nat) (bl : Bld) :
    Bld.attach t l ⟨bl.stack, pre ++ bl.out⟩ = ⟨(bl.attach t l).stack, pre ++ (bl.attach t l).out⟩ := by
  cases bl with
  | mk st out => cases st <;> simp [Bld.attach, List.append_assoc]

private theorem defsBlock_out_append (pre : List Tree) (n : Node) (lines : List PLine) (d : Nat) (bl : Bld) :
    Bld.defsBlock n lines d ⟨bl.stack, pre ++ bl.out⟩ =
      ⟨(bl.defsBlock n lines d).stack, pre ++ (bl.defsBlock n lines d).out⟩ := by
  cases bl with
  | mk st out =>
    unfold Bld.defsBlock
    cases st <;> cases lines[d - 1]? <;> simp only
    · split <;> simp [Bld.attach, List.append_assoc]
    · split <;> simp [Bld.mapTop]

private theorem paraBlock_out_append (pre : List Tree) (le : Nat) (s : Option Nat) (lines : List PLine) (bl : Bld) :
    Bld.paraBlock le s ⟨bl.stack, pre ++ bl.out⟩ lines =
      ⟨(bl.paraBlock le s lines).stack, pre ++ (bl.paraBlock le s lines).out⟩ := by
  unfold Bld.paraBlock
  cases lines with
  | nil => rfl
  | cons first rest => exact attach_out_append pre _ _ bl

private theorem paragraph_out_append (pre : List Tree) (le : Nat) (n : Node) (lines : List PLine)
    (s : Option Nat) (bl : Bld) :
    Bld.paragraph le n lines s ⟨bl.stack, pre ++ bl.out⟩ =
      ⟨(bl.paragraph le n lines s).stack, pre ++ (bl.paragraph le n lines s).out⟩ := by
  unfold Bld.paragraph
  dsimp only
  rw [defsBlock_out_append, paraBlock_out_append]

private theorem closeTop_out_append (pre : List Tree) (bl : Bld) :
    Bld.closeTop ⟨bl.stack, pre ++ bl.out⟩ = ⟨bl.closeTop.stack, pre ++ bl.closeTop.out⟩ := by
  cases bl with
  | mk st out =>
    cases st with
    | nil => rfl
    | cons n ns =>
      unfold Bld.closeTop
      dsimp only
      cases n.kind with
      | para lines => exact paragraph_out_append pre _ _ _ _ ⟨ns, out⟩
      | _ => exact attach_out_append pre _ _ ⟨ns, out⟩

private theorem closeAll_out_append (pre : List Tree) (bl : Bld) :
    Bld.closeAll ⟨bl.stack, pre ++ bl.out⟩ = ⟨bl.closeAll.stack, pre ++ bl.closeAll.out⟩ := by
  induction bl using Bld.closeAll.induct with
  | case1 bl hb =>
    rw [Bld.closeAll]
    conv => rhs; rw [Bld.closeAll]
    simp [hb]
  | case2 bl hb ih =>
    rw [Bld.closeAll]
    conv => rhs; rw [Bld.closeAll]
    simp only [hb, dite_false]
    rw [closeTop_out_append]
    exact ih

private theorem apply_out_append (pre : List Tree) (c : Ctx) (bl : Bld) (e : Event) :
    Bld.apply c ⟨bl.stack, pre ++ bl.out⟩ e = ⟨(bl.apply c e).stack, pre ++ (bl.apply c e).out⟩ := by
  cases e with
  | close => exact closeTop_out_append pre bl
  | quote _ => rfl
  | list _ _ => rfl
  | item _ _ _ => rfl
  | para _ _ => rfl
  | paraLine _ _ => cases bl with | mk st out => cases st <;> rfl
  | setext lv =>
    cases bl with
    | mk st out =>
      cases st with
      | nil => rfl
      | cons n ns =>
        unfold Bld.apply Bld.setext
        dsimp only
        cases n.kind with
        | para lines => exact paragraph_out_append pre _ _ _ _ ⟨ns, out⟩
        | _ => rfl
  | atx _ _ _ _ => exact attach_out_append pre _ _ bl
  | rule _ => exact attach_out_append pre _ _ bl
  | fence _ _ => rfl
  | code _ _ _ _ => cases bl with | mk st out => cases st <;> rfl
  | blank => cases bl with | mk st out => cases st <;> rfl
  | fenceEnd =>
    unfold Bld.apply Bld.closeLine
    dsimp only
    have hmt : Bld.mapTop (fun n => { n with stop := c.le }) ⟨bl.stack, pre ++ bl.out⟩ =
        ⟨(bl.mapTop fun n => { n with stop := c.le }).stack, pre ++ (bl.mapTop fun n => { n with stop := c.le }).out⟩ := by
      cases bl with | mk st out => cases st <;> rfl
    rw [hmt, closeTop_out_append]
  | htmlEnd =>
    unfold Bld.apply Bld.closeLine
    dsimp only
    have hmt : Bld.mapTop (fun n => { n with stop := c.le }) ⟨bl.stack, pre ++ bl.out⟩ =
        ⟨(bl.mapTop fun n => { n with stop := c.le }).stack, pre ++ (bl.mapTop fun n => { n with stop := c.le }).out⟩ := by
      cases bl with | mk st out => cases st <;> rfl
    rw [hmt, closeTop_out_append]
  | indented _ _ _ => rfl
  | math _ => rfl
  | mathLine _ _ _ => cases bl with | mk st out => cases st <;> rfl
  | mathEnd _ =>
    unfold Bld.apply Bld.closeLine
    dsimp only
    have h1 : Bld.mapTop closeMath ⟨bl.stack, pre ++ bl.out⟩ =
        ⟨(bl.mapTop closeMath).stack, pre ++ (bl.mapTop closeMath).out⟩ := by
      cases bl with | mk st out => cases st <;> rfl
    have h2 : Bld.mapTop (fun n => { n with stop := c.le }) ⟨(bl.mapTop closeMath).stack, pre ++ (bl.mapTop closeMath).out⟩ =
        ⟨((bl.mapTop closeMath).mapTop fun n => { n with stop := c.le }).stack,
          pre ++ ((bl.mapTop closeMath).mapTop fun n => { n with stop := c.le }).out⟩ := by
      cases bl.mapTop closeMath with | mk st out => cases st <;> rfl
    rw [h1, h2, closeTop_out_append]
  | html _ => rfl

private theorem applyAll_out_append (pre : List Tree) (c : Ctx) (bl : Bld) (evs : List Event) :
    Bld.applyAll c ⟨bl.stack, pre ++ bl.out⟩ evs =
      ⟨(bl.applyAll c evs).stack, pre ++ (bl.applyAll c evs).out⟩ := by
  induction evs generalizing bl with
  | nil => rfl
  | cons e es ih =>
    simp only [Bld.applyAll, List.foldl_cons] at ih ⊢
    rw [apply_out_append, ih]

private theorem buildFrom_out_append (pre : List Tree) :
    ∀ (lines : List (List Char)) (st : State) (bl : Bld) (pos : Nat),
      buildFrom st ⟨bl.stack, pre ++ bl.out⟩ pos lines =
        ⟨(buildFrom st bl pos lines).stack, pre ++ (buildFrom st bl pos lines).out⟩
  | [], _, _, _ => rfl
  | line :: rest, st, bl, pos => by
    simp only [buildFrom]
    rw [applyAll_out_append]
    exact buildFrom_out_append pre rest _ ((bl.applyAll _ _).endLine _) _

theorem build_split_at_init (lines : List (List Char)) (r : Nat) (hinit : stateBefore lines r = State.init) :
    build lines = build (lines.take r) ++ buildAt (lineStart lines r) (lines.drop r) := by
  unfold build buildAt
  conv => lhs; rw [← List.take_append_drop r lines]
  rw [buildFrom_append]
  have hst : (lines.take r).foldl (fun s l => step s (lineText l)) State.init = State.init := hinit
  have hcorr := build_stack_corr (lines.take r)
  rw [hst] at hcorr
  have hstack : (buildFrom State.init ⟨[], []⟩ 0 (lines.take r)).stack = [] := by
    unfold stackAbs at hcorr
    cases h : (buildFrom State.init ⟨[], []⟩ 0 (lines.take r)).stack with
    | nil => rfl
    | cons _ _ => rw [h] at hcorr; simp [absOf, State.init, leafAbs] at hcorr
  have hclose : (buildFrom State.init ⟨[], []⟩ 0 (lines.take r)).closeAll.out =
      (buildFrom State.init ⟨[], []⟩ 0 (lines.take r)).out := by
    rw [Bld.closeAll]
    simp [hstack]
  rw [hst, hclose]
  have hbl_eq : buildFrom State.init ⟨[], []⟩ 0 (lines.take r) =
      ⟨[], (buildFrom State.init ⟨[], []⟩ 0 (lines.take r)).out ++ []⟩ := by
    cases h : buildFrom State.init ⟨[], []⟩ 0 (lines.take r) with
    | mk st out =>
      simp only [h] at hstack
      subst hstack
      simp
  rw [hbl_eq]
  have hbf := buildFrom_out_append (buildFrom State.init ⟨[], []⟩ 0 (lines.take r)).out (lines.drop r)
    State.init ⟨[], []⟩ (lineStart lines r)
  change (buildFrom State.init ⟨[], (buildFrom State.init ⟨[], []⟩ 0 (lines.take r)).out ++ []⟩
    (0 + lineStart lines r) (lines.drop r)).closeAll.out = _
  rw [Nat.zero_add, hbf, closeAll_out_append]
  simp

private theorem countRootsBefore_ofTree (ts : List Tree) (pos : Nat) :
    countRootsBefore (ofTree ts) pos = (ts.filter fun t => decide (t.stop ≤ pos)).length := by
  unfold countRootsBefore
  rw [roots_ofTree]
  have hgo : ∀ (ts : List Tree) (p : Option Nat) (idx : Nat) (f : FlatTree),
      (∀ j < forestSize ts, f.nodes[idx + j]? = (ofForestGo p idx ts)[j]?) →
      ((rootOffsets idx ts).filter fun i => match f.nodes[i]? with
        | some n => decide (n.stop ≤ pos)
        | none => false).length =
      (ts.filter fun t => decide (t.stop ≤ pos)).length := by
    intro ts
    induction ts with
    | nil => intro _ _ _ _; rfl
    | cons t ts ih =>
      intro p idx f hagree
      have h0 := hagree 0 (forestSize_pos_of_ne_nil (by simp))
      simp only [Nat.add_zero, ofForestGo_head] at h0
      simp only [rootOffsets, List.filter_cons, h0]
      have hrest := ih p (idx + treeSize t) f fun j hj => by
        have hg := hagree (treeSize t + j) (by simp [forestSize]; omega)
        rw [show idx + (treeSize t + j) = idx + treeSize t + j by omega] at hg
        rw [ofForestGo_cons, List.getElem?_append_right (by rw [ofTreeGo_length]; omega)] at hg
        simpa [ofTreeGo_length] using hg
      cases decide (t.stop ≤ pos) <;> simp [hrest]
  exact hgo ts none 0 (ofTree ts) (fun _ _ => by simp [ofTree])

private theorem countRootsBefore_split (lines : List (List Char)) (r : Nat)
    (hinit : stateBefore lines r = State.init) :
    countRootsBefore (buildFlat lines) (lineStart lines r) = (build (lines.take r)).length := by
  unfold buildFlat
  rw [build_split_at_init lines r hinit, countRootsBefore_ofTree, List.filter_append, List.length_append]
  have h1 : (build (lines.take r)).filter (fun t => decide (t.stop ≤ lineStart lines r)) = build (lines.take r) := by
    rw [List.filter_eq_self]
    intro t ht
    simp only [decide_eq_true_eq]
    exact (build_fits (lines.take r)).mem ht |>.2.2.1
  have h2 : (buildAt (lineStart lines r) (lines.drop r)).filter (fun t => decide (t.stop ≤ lineStart lines r)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro t ht
    rw [buildAt_eq_shift] at ht
    have hmem : ∀ ts : List Tree, t ∈ forestShift (lineStart lines r : Int) ts →
        (∀ u ∈ ts, 0 < u.stop) → ¬ (t.stop ≤ lineStart lines r) := by
      intro ts
      induction ts with
      | nil => intro h _; simp [forestShift] at h
      | cons u us ih =>
        intro h hu
        rcases List.mem_cons.mp h with rfl | h'
        · have := hu u List.mem_cons_self
          rw [treeShift_stop]; omega
        · exact ih h' (fun v hv => hu v (List.mem_cons_of_mem _ hv))
    simp only [decide_eq_true_eq]
    exact hmem _ ht (fun u hu => by have := (build_fits (lines.drop r)).mem hu; omega)
  rw [h1, h2]
  simp

private theorem states_stepLineOut_get (lines : List (List Char)) (k : Nat) (hk : k ≤ lines.length) :
    (AnthologyParse.states stepLineOut State.init lines)[k]? = some (stateBefore lines k) := by
  have h := AnthologyParse.states_get stepLineOut k State.init lines hk
  rw [h]
  congr 1
  unfold stateBefore
  generalize lines.take k = xs
  have hfold : ∀ (xs : List (List Char)) (st : State),
      AnthologyParse.after stepLineOut st xs = xs.foldl (fun s l => step s (lineText l)) st := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih => intro st; exact ih _
  exact hfold xs State.init

private theorem resumeInit_spec (e : LineEdit (List Char)) :
    ∀ (ls : List (List Char)) (j : Nat) (s : State),
      ls = e.new.drop j →
      s = stateBefore e.new j →
      let res := resumeInit e (AnthologyParse.states stepLineOut State.init e.old) j s ls
      match res.2 with
      | none => res.1 = e.new.drop j
      | some k =>
        j ≤ k ∧ k < e.new.length ∧ e.endLine ≤ k ∧
          res.1 = (e.new.drop j).take (k - j) ∧
          stateBefore e.new k = State.init ∧
          stateBefore e.old (e.toOld k) = State.init
  | [], j, s, hls, hs => by
    simp [resumeInit, hls]
  | l :: ls, j, s, hls, hs => by
    have hj_lt : j < e.new.length := Nat.lt_of_not_le fun hge => by
      rw [List.drop_eq_nil_of_le hge] at hls
      cases hls
    have hl_eq : e.new[j]'hj_lt = l := by
      have h1 := List.drop_eq_getElem_cons hj_lt
      rw [← hls] at h1
      exact (List.cons.inj h1).1.symm
    have hls_eq : ls = e.new.drop (j + 1) := by
      have h1 := List.drop_eq_getElem_cons hj_lt
      rw [← hls] at h1
      exact (List.cons.inj h1).2
    have hs_next : step s (lineText l) = stateBefore e.new (j + 1) := by
      rw [hs]
      unfold stateBefore
      rw [List.take_succ_eq_append_getElem hj_lt, List.foldl_append, List.foldl_cons, List.foldl_nil, hl_eq]
    unfold resumeInit
    dsimp only
    by_cases hcond : e.endLine ≤ j ∧ (s == State.init) = true ∧
        (AnthologyParse.states stepLineOut State.init e.old)[e.toOld j]? = some State.init
    · simp only [hcond]
      obtain ⟨hend, hs_init, hold_init⟩ := hcond
      simp only [beq_iff_eq] at hs_init
      have hold_le : e.toOld j ≤ e.old.length := by
        simp [LineEdit.toOld, LineEdit.endLine, LineEdit.old, LineEdit.new] at hend hj_lt ⊢; omega
      rw [states_stepLineOut_get e.old (e.toOld j) hold_le, Option.some.injEq] at hold_init
      exact ⟨Nat.le_refl _, hj_lt, hend, by simp, hs.symm.trans hs_init, hold_init⟩
    · simp only [hcond, ↓reduceIte]
      have ih := resumeInit_spec e ls (j + 1) (step s (lineText l)) hls_eq hs_next
      dsimp only at ih
      cases hres : (resumeInit e (AnthologyParse.states stepLineOut State.init e.old) (j + 1) (step s (lineText l)) ls).2 with
      | none =>
        rw [hres] at ih
        simp only [ih, List.drop_eq_getElem_cons hj_lt, hl_eq]
      | some k =>
        rw [hres] at ih
        obtain ⟨hjk, hklt, hend, hfr, hnew_i, hold_i⟩ := ih
        refine ⟨by omega, hklt, hend, ?_, hnew_i, hold_i⟩
        rw [hfr, ← hls_eq]
        have hsub : k - j = (k - (j + 1)) + 1 := by omega
        rw [← hls, hsub, List.take_succ_cons]

private theorem lineStart_new_eq_old_add_delta (e : LineEdit (List Char)) (k : Nat) (hk : e.endLine ≤ k) :
    (lineStart e.new k : Int) = (lineStart e.old (e.toOld k) : Int) + AnthologyParse.deltaOf List.length e := by
  obtain ⟨m, rfl⟩ : ∃ m, k = (e.keep ++ e.newMid).length + m :=
    ⟨k - (e.keep ++ e.newMid).length, by simp [LineEdit.endLine] at hk ⊢; omega⟩
  have ho : e.toOld ((e.keep ++ e.newMid).length + m) = (e.keep ++ e.oldMid).length + m := by
    simp [LineEdit.toOld]; omega
  rw [ho]
  unfold lineStart AnthologyParse.deltaOf AnthologyParse.total LineEdit.new LineEdit.old
  rw [AnthologyParse.take_length_add, AnthologyParse.take_length_add]
  simp only [List.map_append, List.sum_append]
  omega

theorem reparseFlat_eq_parse_proof (e : LineEdit (List Char)) (r : Nat) (hr : r ≤ e.keep.length)
    (hinit : stateBefore e.old r = State.init) :
    reparseFlat e r = buildFlat e.new := by
  have htake : e.new.take r = e.old.take r := by
    simp only [LineEdit.new, LineEdit.old, List.append_assoc]
    rw [List.take_append_of_le_length hr, List.take_append_of_le_length hr]
  have hinit_new : stateBefore e.new r = State.init := by
    unfold stateBefore at hinit ⊢
    rw [htake]; exact hinit
  have hls_eq : lineStart e.new r = lineStart e.old r := by
    unfold lineStart; rw [htake]
  unfold reparseFlat FlatTree.splice
  dsimp only
  have hkeep : countRootsBefore (buildFlat e.old) (lineStart e.old r) = (build (e.old.take r)).length :=
    countRootsBefore_split e.old r hinit
  rw [hkeep]
  have hspec := resumeInit_spec e (e.new.drop r) r State.init rfl hinit_new.symm
  dsimp only at hspec
  generalize hres : resumeInit e (AnthologyParse.states stepLineOut State.init e.old) r State.init (e.new.drop r) = res at hspec ⊢
  obtain ⟨freshLines, stop⟩ := res
  dsimp only at hspec ⊢
  have hpre : (buildFlat e.old).takeRoots (build (e.old.take r)).length = ofTree (build (e.new.take r)) := by
    unfold buildFlat
    rw [ofTree_takeRoots, build_split_at_init e.old r hinit, List.take_left, htake]
  cases stop with
  | none =>
    simp only [Option.map_none]
    rw [hpre, buildFlatAt, ofTree_concat]
    change (ofTree (build (e.new.take r) ++ buildAt (lineStart e.new r) freshLines)).concat (ofTree []) = _
    rw [ofTree_concat, hspec]
    simp only [List.append_nil]
    unfold buildFlat
    rw [build_split_at_init e.new r hinit_new]
  | some k =>
    obtain ⟨hrk, hklt, hend, hfr, hnew_i, hold_i⟩ := hspec
    simp only [Option.map_some]
    have hres_cnt : countRootsBefore (buildFlat e.old) (lineStart e.old (e.toOld k)) =
        (build (e.old.take (e.toOld k))).length :=
      countRootsBefore_split e.old (e.toOld k) hold_i
    rw [hres_cnt, hpre, buildFlatAt]
    have hsuf : ((buildFlat e.old).dropRoots (build (e.old.take (e.toOld k))).length).shift (AnthologyParse.deltaOf List.length e) =
        ofTree (buildAt (lineStart e.new k) (e.new.drop k)) := by
      unfold buildFlat
      rw [ofTree_dropRoots, build_split_at_init e.old (e.toOld k) hold_i, List.drop_left, ofTree_shift,
        buildAt_eq_shift, buildAt_eq_shift]
      have hdrop_eq : e.new.drop k = e.old.drop (e.toOld k) := AnthologyParse.new_drop_eq_old_drop e k hend
      have hpos_eq := lineStart_new_eq_old_add_delta e k hend
      rw [forestShift_compose (AnthologyParse.deltaOf List.length e) (lineStart e.old (e.toOld k)) (by omega),
        ← hpos_eq, hdrop_eq]
    rw [hsuf, ofTree_concat, ofTree_concat]
    unfold buildFlat
    congr 1
    rw [build_split_at_init e.new r hinit_new, List.append_assoc]
    congr 1
    have hinit_fresh : stateBefore (e.new.drop r) (k - r) = State.init := by
      have h1 : (e.new.take r ++ freshLines) = e.new.take k := by
        rw [hfr, ← List.take_append_drop r (e.new.take k)]
        rw [List.take_take, Nat.min_eq_left hrk, List.drop_take]
      unfold stateBefore at hnew_i ⊢
      rw [← h1, List.foldl_append] at hnew_i
      have h2 : (e.new.take r).foldl (fun s l => step s (lineText l)) State.init = State.init := hinit_new
      rw [h2] at hnew_i
      rwa [← hfr]
    have hbuild_drop : build (e.new.drop r) = build freshLines ++ buildAt (lineStart (e.new.drop r) (k - r)) (e.new.drop k) := by
      have h := build_split_at_init (e.new.drop r) (k - r) hinit_fresh
      rw [← hfr, List.drop_drop, show r + (k - r) = k by omega] at h
      exact h
    conv => rhs; rw [buildAt_eq_shift, hbuild_drop, forestShift_append, buildAt_eq_shift,
      forestShift_compose (lineStart e.new r : Int) (lineStart (e.new.drop r) (k - r)) (by omega)]
    rw [buildAt_eq_shift]
    congr 1
    rw [buildAt_eq_shift]
    have hls_add : lineStart e.new r + lineStart (e.new.drop r) (k - r) = lineStart e.new k := by
      unfold lineStart
      have h1 : e.new.take r ++ (e.new.drop r).take (k - r) = e.new.take k := by
        rw [← List.take_append_drop r (e.new.take k), List.take_take, Nat.min_eq_left hrk, List.drop_take]
      rw [← h1, List.map_append, List.sum_append]
    have hcast : (lineStart (e.new.drop r) (k - r) : Int) + (lineStart e.new r : Int) = (lineStart e.new k : Int) := by
      omega
    rw [hcast]

theorem reparseFlat_wf_proof (e : LineEdit (List Char)) (r : Nat) (hr : r ≤ e.keep.length)
    (hinit : stateBefore e.old r = State.init) :
    WfFlat (reparseFlat e r) := by
  rw [reparseFlat_eq_parse_proof e r hr hinit]
  exact wfFlat_buildFlat_proof e.new

end ReparseFlat

section FlatT2aT2c

theorem flat_t2a_blocks_and_gaps_tile_proof (s : List Char) :
    Covers 0 s.length (tiles s.length (flatRootSpans (buildFlatText s))) ∧
      Interleave (flatRootSpans (buildFlatText s)) (gaps s.length (flatRootSpans (buildFlatText s)))
        (tiles s.length (flatRootSpans (buildFlatText s))) := by
  have hspans : ∀ ts : List Tree, flatRootSpans (ofTree ts) = ts.map Tree.span := by
    intro ts
    unfold flatRootSpans
    rw [roots_ofTree]
    have hgo : ∀ (ts : List Tree) (p : Option Nat) (idx : Nat) (f : FlatTree),
        (∀ j < forestSize ts, f.nodes[idx + j]? = (ofForestGo p idx ts)[j]?) →
        (rootOffsets idx ts).filterMap (fun i => (f.nodes[i]?).map fun n => ⟨n.start, n.stop⟩) =
          ts.map Tree.span := by
      intro ts
      induction ts with
      | nil => intro _ _ _ _; rfl
      | cons t ts ih =>
        intro p idx f hagree
        have h0 := hagree 0 (forestSize_pos_of_ne_nil (by simp))
        simp only [Nat.add_zero, ofForestGo_head] at h0
        simp only [rootOffsets, List.filterMap_cons, h0, Option.map_some, List.map_cons, Tree.span,
          List.cons.injEq, true_and]
        exact ih p (idx + treeSize t) f fun j hj => by
          have hg := hagree (treeSize t + j) (by simp [forestSize]; omega)
          rw [show idx + (treeSize t + j) = idx + treeSize t + j by omega] at hg
          rw [ofForestGo_cons, List.getElem?_append_right (by rw [ofTreeGo_length]; omega)] at hg
          simpa [ofTreeGo_length] using hg
    exact hgo ts none 0 (ofTree ts) (fun _ _ => by simp [ofTree])
  unfold buildFlatText buildFlat
  rw [hspans]
  exact t2a_blocks_and_gaps_tile s

theorem flat_t2c_t3b_children_nested_proof (s : List Char) (i : Nat) (hi : i < (buildFlatText s).nodes.length) :
    let f := buildFlatText s
    let n := f.nodes[i]'hi
    let cs := children f i
    n.start < n.stop ∧
      (∀ c ∈ cs, ∀ nc, f.nodes[c]? = some nc → n.start ≤ nc.start ∧ nc.start < nc.stop ∧ nc.stop ≤ n.stop) ∧
      (∀ k (hk : k + 1 < cs.length), ∀ nc1 nc2,
        f.nodes[cs[k]'(by omega)]? = some nc1 → f.nodes[cs[k + 1]'hk]? = some nc2 → nc1.stop ≤ nc2.start) := by
  let f := buildFlatText s
  have hw : WfFlat f := wfFlat_buildFlat_proof (toLines s)
  have hwn := hw.2.2 i hi
  have hsib : ∀ (fuel : Nat) (cur : Nat) (hcur : cur < f.nodes.length),
      f.nodes.length - cur ≤ fuel →
      (f.nodes[cur]'hcur).parent = some i →
      (∀ c ∈ siblingsFrom f cur, ∃ hc : c < f.nodes.length, (f.nodes[c]'hc).parent = some i) ∧
      (∀ k (hk : k + 1 < (siblingsFrom f cur).length), ∀ nc1 nc2,
        f.nodes[(siblingsFrom f cur)[k]'(by omega)]? = some nc1 →
        f.nodes[(siblingsFrom f cur)[k + 1]'hk]? = some nc2 → nc1.stop ≤ nc2.start) := by
    intro fuel
    induction fuel with
    | zero => intro cur hcur h; omega
    | succ fuel ih =>
      intro cur hcur hfuel hpar
      have hwc := hw.2.2 cur hcur
      have hsf := siblingsFrom_some (List.getElem?_eq_getElem hcur)
      cases hns : (f.nodes[cur]'hcur).nextSibling with
      | none =>
        rw [hns] at hsf
        simp only [hsf]
        refine ⟨fun c hc => by simp at hc; subst hc; exact ⟨hcur, hpar⟩, fun k hk => by simp at hk⟩
      | some sv =>
        have hns_ok := hwc.2.2.2.1; rw [hns] at hns_ok
        obtain ⟨hlt, hsv, hpar_s, hstop_s⟩ := hns_ok
        rw [hns] at hsf
        simp only [hlt, hsv, and_self, ↓reduceIte] at hsf
        simp only [hsf]
        have ⟨hmem_s, hadj_s⟩ := ih sv hsv (by omega) (hpar_s.trans hpar)
        refine ⟨fun c hc => ?_, fun k hk nc1 nc2 h1 h2 => ?_⟩
        · rcases List.mem_cons.mp hc with rfl | hc'
          · exact ⟨hcur, hpar⟩
          · exact hmem_s c hc'
        · cases k with
          | zero =>
            simp only [List.getElem_cons_zero] at h1
            have hhead : (siblingsFrom f sv)[0]'(by simpa using hk) = sv := by
              have hsf' := siblingsFrom_some (List.getElem?_eq_getElem hsv)
              cases hns' : (f.nodes[sv]'hsv).nextSibling with
              | none => rw [hns'] at hsf'; simp [hsf']
              | some v => rw [hns'] at hsf'; simp only [hsf']; split <;> rfl
            simp only [List.getElem_cons_succ, hhead] at h2
            rw [List.getElem?_eq_getElem hcur] at h1
            rw [List.getElem?_eq_getElem hsv] at h2
            cases h1; cases h2
            exact hstop_s
          | succ k' =>
            exact hadj_s k' (by simpa using hk) nc1 nc2 h1 h2
  have hcs_eq : children (buildFlatText s) i = match (f.nodes[i]'hi).firstChild with
      | some c => siblingsFrom f c
      | none => [] := by
    unfold children
    rw [List.getElem?_eq_getElem hi]
    rfl
  refine ⟨hwn.1, ?_, ?_⟩
  · intro c hc nc hnc
    rw [hcs_eq] at hc
    cases hfc : (f.nodes[i]'hi).firstChild with
    | none => simp [hfc] at hc
    | some ch =>
      simp only [hfc] at hc
      have hfc_ok := hwn.2.2.1; rw [hfc] at hfc_ok
      obtain ⟨rfl, hch, hpar⟩ := hfc_ok
      obtain ⟨hc_lt, hcp⟩ := (hsib f.nodes.length (i + 1) hch (by omega) hpar).1 c hc
      rw [List.getElem?_eq_getElem hc_lt] at hnc
      cases hnc
      have hwc := hw.2.2 c hc_lt
      have hwcp := hwc.2.1
      rw [hcp] at hwcp
      exact ⟨hwcp.2.1, hwc.1, hwcp.2.2⟩
  · intro k hk nc1 nc2 h1 h2
    cases hfc : (f.nodes[i]'hi).firstChild with
    | none =>
      simp only [hfc] at hcs_eq
      simp only [hcs_eq] at hk
      simp at hk
    | some ch =>
      simp only [hfc] at hcs_eq
      have hfc_ok := hwn.2.2.1; rw [hfc] at hfc_ok
      obtain ⟨rfl, hch, hpar⟩ := hfc_ok
      simp only [hcs_eq] at hk h1 h2
      exact (hsib f.nodes.length (i + 1) hch (by omega) hpar).2 k hk nc1 nc2 h1 h2

end FlatT2aT2c

end AnthologyParse.Model
