import StrataParse.ShapeOB

namespace StrataParse.Model

def ordered : ListKind → Bool
  | .bullet _ => false
  | .ordered _ => true

inductive AItem where
  | q
  | l (o : Bool)
  | i
  | para (d : Defs)
  | fence
  | math
  | html
  | indented
  | limit
  deriving DecidableEq, Repr

def cAbs : Container → AItem
  | .quote => .q
  | .list k => .l (ordered k)
  | .item _ _ => .i

def leafAbs : Leaf → List AItem
  | .none => []
  | .para d => [.para d]
  | .fence _ _ _ => [.fence]
  | .math => [.math]
  | .html _ => [.html]
  | .indented => [.indented]
  | .limit => [.limit]

def absOf (st : State) : List AItem := leafAbs st.leaf ++ (st.containers.map cAbs).reverse

def feedTop (s : List Char) : List AItem → List AItem
  | .para d :: rest => .para (d.feed s) :: rest
  | x => x

def absApply (b : List Char) (s : List AItem) : Event → List AItem
  | .close => s.tail
  | .quote _ => .q :: s
  | .list _ o => .l o :: s
  | .item _ _ _ => .i :: s
  | .para p q => .para (Defs.start.feed ((b.drop p).take (q - p))) :: s
  | .paraLine p q => feedTop ((b.drop p).take (q - p)) s
  | .setext _ => s.tail
  | .atx _ _ _ _ => s
  | .rule _ => s
  | .fence _ _ => .fence :: s
  | .code _ _ _ => s
  | .blank => s
  | .fenceEnd => s.tail
  | .indented _ _ => .indented :: s
  | .math _ => .math :: s
  | .mathLine _ _ => s
  | .mathEnd _ => s.tail
  | .html _ => .html :: s
  | .htmlEnd => s.tail
  | .limit _ => .limit :: s

def absAll (b : List Char) (s : List AItem) (evs : List Event) : List AItem := evs.foldl (absApply b) s

theorem absAll_append (b : List Char) (s : List AItem) (x y : List Event) :
    absAll b s (x ++ y) = absAll b (absAll b s x) y := by
  simp [absAll, List.foldl_append]

theorem absAll_closes (b : List Char) : ∀ (n : Nat) (s : List AItem),
    absAll b s (List.replicate n .close) = s.drop n
  | 0, s => rfl
  | n + 1, s => by
    rw [List.replicate_succ, absAll, List.foldl_cons]
    exact (absAll_closes b n s.tail).trans (by cases s <;> simp)

theorem cAbs_setLastEmptyFalse : ∀ cs : List Container, (setLastEmptyFalse cs).map cAbs = cs.map cAbs
  | [] => rfl
  | [.item _ _] => rfl
  | [.quote] => rfl
  | [.list _] => rfl
  | c :: d :: cs => by
    have := cAbs_setLastEmptyFalse (d :: cs)
    simp only [setLastEmptyFalse, List.map_cons] at this ⊢
    exact congrArg _ this

def LOK (l : Line) : Prop :=
  (l.unmatched = true → l.matched ≤ l.state.containers.length) ∧ (l.unmatched = false → l.state.leaf = .none)

theorem leafAbs_length_close (lf : Leaf) : (leafAbs lf).length = if lf == .none then 0 else 1 := by
  cases lf <;> rfl

theorem close_fold (b : List Char) (l : Line) (h : LOK l) :
    absAll b (absOf l.state) l.closeEvents = absOf l.closeUnmatched.state := by
  unfold Line.closeEvents Line.closeUnmatched
  cases hu : l.unmatched
  · simp only [Bool.false_eq_true, ite_false]
    rfl
  · simp only [ite_true]
    rw [absAll_append]
    have hl : absAll b (absOf l.state) (if (l.state.leaf == .none) = true then [] else [.close]) =
        (l.state.containers.map cAbs).reverse := by
      unfold absOf
      cases hlf : l.state.leaf <;> simp [absAll, leafAbs, absApply]
    rw [hl, absAll_closes]
    simp only [absOf, leafAbs, List.nil_append, List.map_take, List.drop_reverse, List.length_map]
    congr 2
    have := h.1 hu
    omega

theorem closeUnmatched_leaf (l : Line) (h : LOK l) : l.closeUnmatched.state.leaf = .none := by
  unfold Line.closeUnmatched
  cases hu : l.unmatched
  · simpa [hu] using h.2 hu
  · simp

theorem absOf_noleaf (st : State) (h : st.leaf = .none) : absOf st = (st.containers.map cAbs).reverse := by
  simp [absOf, h, leafAbs]

theorem room_fold (b : List Char) (cap : Nat) (l : Line) (i : Option ListKind) (h : LOK l) :
    absAll b (absOf l.state) (l.roomEvents i) = absOf (l.makeRoom cap i).1.state := by
  unfold Line.roomEvents Line.makeRoom
  rw [absAll_append, close_fold b l h, absOf_noleaf _ (closeUnmatched_leaf l h)]
  simp only
  rw [absOf_noleaf _ (by simpa using closeUnmatched_leaf l h), cAbs_setLastEmptyFalse]
  generalize l.closeUnmatched.state.containers = cs
  split
  · rename_i k hk
    split
    · simp [absAll, absApply, List.tail_reverse]
    · simp [absAll]
  · simp [absAll]

theorem makeRoom_leaf (cap : Nat) (l : Line) (i : Option ListKind) (h : LOK l) :
    (l.makeRoom cap i).1.state.leaf = .none := by
  have := closeUnmatched_leaf l h
  unfold Line.makeRoom
  simpa using this

theorem lok_makeRoom (cap : Nat) (l : Line) (i : Option ListKind) (h : LOK l) : LOK (l.makeRoom cap i).1 :=
  ⟨fun hu => absurd hu (by rw [makeRoom_unmatched]; simp), fun _ => makeRoom_leaf cap l i h⟩

theorem lok_push (l : Line) (c : Container) (h : LOK l) (hu : l.unmatched = false) : LOK (l.push c) :=
  ⟨fun hu' => by simp [Line.push, hu] at hu', fun _ => by simpa [Line.push] using h.2 hu⟩

theorem lok_closeUnmatched (l : Line) (h : LOK l) : LOK l.closeUnmatched := by
  refine ⟨fun hu => ?_, fun _ => closeUnmatched_leaf l h⟩
  unfold Line.closeUnmatched at hu ⊢
  split at hu <;> simp_all

theorem absOf_push (l : Line) (c : Container) (hl : l.state.leaf = .none) :
    absOf (l.push c).state = cAbs c :: absOf l.state := by
  simp [absOf, Line.push, hl, leafAbs]

theorem absOf_setLeaf (l : Line) (lf : Leaf) (hl : l.state.leaf = .none) :
    absOf (l.setLeaf lf).state = leafAbs lf ++ absOf l.state := by
  simp [absOf, Line.setLeaf, hl, leafAbs]

theorem feedTop_containers (s : List Char) (cs : List Container) :
    feedTop s (cs.map cAbs).reverse = (cs.map cAbs).reverse := by
  cases h : (cs.map cAbs).reverse with
  | nil => rfl
  | cons x rest =>
    have hx : x ∈ cs.map cAbs := by
      have : x ∈ (cs.map cAbs).reverse := by rw [h]; exact List.mem_cons_self
      exact List.mem_reverse.mp this
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    cases c <;> rfl

theorem absOf_feed (l : Line) (s : List Char) :
    absOf (l.setLeaf (l.state.leaf.feed s)).state = feedTop s (absOf l.state) := by
  unfold absOf Line.setLeaf
  cases l.state.leaf
  case none => exact (feedTop_containers s _).symm
  all_goals rfl

theorem take_rest (b : List Char) (p : Nat) : (b.drop p).take (b.length - p) = b.drop p :=
  List.take_of_length_le (by simp)

theorem listFlag (k : ListKind) : (match k with
    | .ordered _ => true
    | .bullet _ => false) = ordered k := by
  cases k <;> rfl

def Corr1 (b : List Char) (s : List AItem) (r : State × List Event) : Prop := absOf r.1 = absAll b s r.2

theorem hasText_para {lf : Leaf} (h : lf.hasText = true) : ∃ d, lf = .para d := by
  cases lf <;> simp_all [Leaf.hasText]

theorem makeRoom_fst {cap : Nat} {l l' : Line} {i : Option ListKind} {ok : Bool}
    (hm : l.makeRoom cap i = (l', ok)) : (l.makeRoom cap i).1 = l' := by
  rw [hm]

theorem makeRoom_facts {cap : Nat} {l l' : Line} {i : Option ListKind} {ok : Bool} (h : LOK l)
    (hm : l.makeRoom cap i = (l', ok)) : l'.unmatched = false ∧ l'.state.leaf = .none ∧ LOK l' := by
  have e := makeRoom_fst hm
  have hu := makeRoom_unmatched cap l i
  have hl := makeRoom_leaf cap l i h
  have hk := lok_makeRoom cap l i h
  rw [e] at hu hl hk
  exact ⟨hu, hl, hk⟩

theorem limit_corr (b : List Char) (cap : Nat) (l l' : Line) (i : Option ListKind) (ok : Bool) (p : Nat)
    (h : LOK l) (hm : l.makeRoom cap i = (l', ok)) :
    Corr1 b (absOf l.state) ((l'.setLeaf .limit).state, l.roomEvents i ++ [.limit p]) := by
  have e := makeRoom_fst hm
  have hl := makeRoom_leaf cap l i h
  rw [e] at hl
  unfold Corr1
  rw [absAll_append, room_fold b cap l i h, e, absOf_setLeaf _ _ hl]
  rfl

theorem finish_corr (cap : Nat) (b : List Char) (lc : Bool) (l : Line) (opened paraTip : Bool) (c : Cur)
    (h : LOK l) :
    Corr1 b (absOf l.state)
      (if _h : (!opened && lc && !((nonspace b c).1 == b.length)) = true then
        ((l.setLeaf (l.state.leaf.feed (List.drop (nonspace b c).1 b))).state,
          [Event.paraLine (nonspace b c).1 b.length])
      else if _h : (paraTip && !((nonspace b c).1 == b.length)) = true then
        ((l.setLeaf (l.state.leaf.feed (List.drop (nonspace b c).1 b))).state,
          [Event.paraLine (nonspace b c).1 b.length])
      else if _h : ((nonspace b c).1 == b.length) = true then (l.closeUnmatched.state, l.closeEvents)
      else
        match Line.makeRoom cap l.closeUnmatched none with
        | (l', ok) =>
          if _h : (!ok) = true then
            ((l'.setLeaf Leaf.limit).state,
              l.closeEvents ++ l.closeUnmatched.roomEvents none ++ [Event.limit (nonspace b c).1])
          else
            ((l'.setLeaf (Leaf.para (Defs.start.feed (List.drop (nonspace b c).1 b)))).state,
              l.closeEvents ++ l.closeUnmatched.roomEvents none ++ [Event.para (nonspace b c).1 b.length])) := by
  have hc := lok_closeUnmatched l h
  have hline : Corr1 b (absOf l.state) ((l.setLeaf (l.state.leaf.feed (List.drop (nonspace b c).1 b))).state,
      [Event.paraLine (nonspace b c).1 b.length]) := by
    unfold Corr1
    simp only [absAll, List.foldl_cons, List.foldl_nil, absApply, take_rest]
    exact absOf_feed l _
  split
  · exact hline
  · split
    · exact hline
    · split
      · exact (close_fold b l h).symm
      · generalize hm : l.closeUnmatched.makeRoom cap none = r
        obtain ⟨l', ok⟩ := r
        simp only
        have e := makeRoom_fst hm
        have hl := makeRoom_leaf cap _ none hc
        rw [e] at hl
        unfold Corr1
        split
        · rw [List.append_assoc, absAll_append, close_fold b l h, absAll_append, room_fold b cap _ none hc, e,
            absOf_setLeaf _ _ hl]
          rfl
        · rw [List.append_assoc, absAll_append, close_fold b l h, absAll_append, room_fold b cap _ none hc, e,
            absOf_setLeaf _ _ hl]
          simp [absAll, absApply, leafAbs, take_rest]

theorem ob_corr (cap : Nat) (b : List Char) (c : Cur) (l : Line) (lc ml pt o : Bool) (h : LOK l) :
    Corr1 b (absOf l.state) (openBlocks cap b lc l c ml pt o) := by
  revert h
  fun_induction openBlocks cap b lc l c ml pt o
  all_goals intro h
  case case1 =>
    dsimp (config := { zetaDelta := true }) only
    unfold Corr1
    have hl := makeRoom_leaf cap _ none h
    split
    · rw [absAll_append, room_fold b cap _ none h, absOf_setLeaf _ _ hl]
      rfl
    · rw [absAll_append, room_fold b cap _ none h]
      simp [absAll, absApply, absOf_setLeaf _ _ hl, leafAbs]
  case case2 => exact finish_corr _ _ _ _ _ _ _ h
  case case3 =>
    rename_i l' ok hm hok
    exact limit_corr _ _ _ _ _ _ _ h hm
  case case4 =>
    rename_i l' ok hm hok r ih
    obtain ⟨hu, hl, hk⟩ := makeRoom_facts h hm
    have := ih (lok_push l' .quote hk hu)
    unfold Corr1 at this ⊢
    simp only [r]
    rw [this, absAll_append, absAll_append, room_fold b cap _ none h, makeRoom_fst hm, absOf_push _ _ hl]
    rfl
  case case5 =>
    dsimp (config := { zetaDelta := true }) only
    unfold Corr1
    have hl := makeRoom_leaf cap _ none h
    split
    · rw [absAll_append, room_fold b cap _ none h, absOf_setLeaf _ _ hl]
      rfl
    · rw [absAll_append, room_fold b cap _ none h]
      simp [absAll, absApply]
  case case6 =>
    dsimp (config := { zetaDelta := true }) only
    unfold Corr1
    have hl := makeRoom_leaf cap _ none h
    split
    · rw [absAll_append, room_fold b cap _ none h, absOf_setLeaf _ _ hl]
      rfl
    · rw [absAll_append, room_fold b cap _ none h]
      simp [absAll, absApply, absOf_setLeaf _ _ hl, leafAbs]
  case case7 =>
    dsimp (config := { zetaDelta := true }) only
    unfold Corr1
    have hl := makeRoom_leaf cap _ none h
    split
    · rw [absAll_append, room_fold b cap _ none h, absOf_setLeaf _ _ hl]
      rfl
    · rw [absAll_append, room_fold b cap _ none h]
      simp [absAll, absApply]
  case case8 =>
    dsimp (config := { zetaDelta := true }) only
    unfold Corr1
    have hl := makeRoom_leaf cap _ none h
    split
    · rw [absAll_append, room_fold b cap _ none h, absOf_setLeaf _ _ hl]
      rfl
    · rw [absAll_append, room_fold b cap _ none h]
      simp [absAll, absApply, absOf_setLeaf _ _ hl, leafAbs]
  case case9 =>
    dsimp (config := { zetaDelta := true }) only
    unfold Corr1
    have hl := makeRoom_leaf cap _ none h
    split
    · rw [absAll_append, room_fold b cap _ none h, absOf_setLeaf _ _ hl]
      rfl
    · rw [absAll_append, room_fold b cap _ none h]
      split <;> simp [absAll, absApply, absOf_setLeaf _ _ hl, leafAbs]
  case case10 =>
    rename_i ht
    simp only [Bool.and_eq_true] at ht
    obtain ⟨d, hd⟩ := hasText_para ht.2
    unfold Corr1
    simp [absAll, absApply, absOf, Line.setLeaf, hd, leafAbs]
  case case11 =>
    dsimp (config := { zetaDelta := true }) only
    unfold Corr1
    have hl := makeRoom_leaf cap _ none h
    split
    · rw [absAll_append, room_fold b cap _ none h, absOf_setLeaf _ _ hl]
      rfl
    · rw [absAll_append, room_fold b cap _ none h]
      simp [absAll, absApply]
  case case12 =>
    rename_i l' ok hm hok
    exact limit_corr _ _ _ _ _ _ _ h hm
  case case13 =>
    rename_i l' ok hm hok fresh l'' listEv hf
    obtain ⟨_, hl, _⟩ := makeRoom_facts h hm
    unfold Corr1
    simp only [l'', listEv]
    rw [absAll_append, absAll_append, room_fold b cap _ _ h, makeRoom_fst hm]
    by_cases hfr : fresh = true
    · simp [hfr, absAll, absApply, hl, Line.push, Line.setLeaf, absOf, leafAbs, cAbs] <;> split <;> simp_all [ordered]
    · simp [hfr, absAll, absApply, hl, Line.setLeaf, absOf, leafAbs]
  case case14 =>
    rename_i l' ok hm hok fresh l'' listEv hf r ih
    obtain ⟨hu, hl, hk⟩ := makeRoom_facts h hm
    have hu'' : l''.unmatched = false := by simp only [l'']; split <;> simp [Line.push, hu]
    have hl'' : l''.state.leaf = .none := by simp only [l'']; split <;> simp [Line.push, hl]
    have hk'' : LOK l'' := ⟨fun x => absurd (hu''.symm.trans x) (by simp), fun _ => hl''⟩
    have := ih (lok_push l'' _ hk'' hu'')
    unfold Corr1 at this ⊢
    simp only [r]
    rw [this, absAll_append, absAll_append, absAll_append, room_fold b cap _ _ h, makeRoom_fst hm,
      absOf_push _ _ hl'']
    simp only [absAll, List.foldl_cons, List.foldl_nil, absApply, cAbs]
    simp only [l'', listEv]
    by_cases hfr : fresh = true
    · simp [hfr, absApply, absOf_push _ _ hl, cAbs] <;> split <;> simp_all [ordered]
    · simp [hfr]
  case case15 => exact finish_corr _ _ _ _ _ _ _ h

theorem matchContainers_le (b : List Char) :
    ∀ (cs : List Container) (c : Cur) (k : Nat), (matchContainers b cs c k).2 ≤ k + cs.length
  | [], _, _ => by simp [matchContainers]
  | .quote :: rest, c, k => by
    unfold matchContainers
    dsimp only
    have := matchContainers_le b rest
    split
    · exact Nat.le_trans (this _ _) (by simp; omega)
    · simp
  | .list _ :: rest, c, k => by
    unfold matchContainers
    exact Nat.le_trans (matchContainers_le b rest _ _) (by simp; omega)
  | .item w e :: rest, c, k => by
    unfold matchContainers
    have := matchContainers_le b rest
    split
    · simp
    · split
      · exact Nat.le_trans (this _ _) (by simp; omega)
      · split
        · exact Nat.le_trans (this _ _) (by simp; omega)
        · simp

theorem leaf_corr (b : List Char) (st : State) (c : Cur) :
    (∀ st', leafStep b st c = .inl (some st') → absOf st' = absAll b (absOf st) (leafEvents b st c)) ∧
      (leafStep b st c = .inl none → absOf st = absAll b (absOf st) (leafEvents b st c)) ∧
      (∀ st', leafStep b st c = .inr st' → st'.containers = st.containers ∧
        absOf st' = absAll b (absOf st) (leafEvents b st c)) := by
  unfold leafStep leafEvents
  cases hl : st.leaf <;> simp only <;> (repeat' split) <;>
    simp_all [absOf, leafAbs, absAll, absApply]

theorem advance_corr (st : State) (b : List Char) :
    absOf (advance st b).1 = absAll b (absOf st) (advance st b).2 := by
  unfold advance advanceWith
  have hle := matchContainers_le b st.containers ⟨0, 0, false⟩ 0
  generalize matchContainers b st.containers ⟨0, 0, false⟩ 0 = r at hle
  obtain ⟨c, matched⟩ := r
  simp only at hle ⊢
  have hlok : ∀ st' : State, st'.containers = st.containers → LOK ⟨st', matched, true⟩ :=
    fun st' h => ⟨fun _ => by simp [h]; omega, fun h => by cases h⟩
  obtain ⟨h1, h2, h3⟩ := leaf_corr b st c
  by_cases hall : (matched == st.containers.length) = true
  · simp only [hall, ite_true]
    split
    · rename_i st' h; exact h1 st' h
    · rename_i h; exact h2 h
    · rename_i st' h
      obtain ⟨hc, hs⟩ := h3 st' h
      have := ob_corr maxNesting b c ⟨st', matched, true⟩ (!true && st'.leaf.isPara) st'.leaf.isPara
        (true && st'.leaf.isPara) false (hlok st' hc)
      unfold Corr1 at this
      rw [absAll_append, ← hs]
      simpa using this
  · simp only [hall, Bool.false_eq_true, ite_false]
    have := ob_corr maxNesting b c ⟨st, matched, true⟩ (!false && st.leaf.isPara) st.leaf.isPara
      (false && st.leaf.isPara) false (hlok st rfl)
    unfold Corr1 at this
    simpa [absAll] using this

end StrataParse.Model
