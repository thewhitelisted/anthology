import AnthologyParse.FlatCore

namespace AnthologyParse.Model

def CurOK (b : List Char) (c : Cur) : Prop :=
  c.start ≤ b.length ∧ (c.part = true → c.col % 4 ≠ 0)

theorem CurOK.leftover_lt {b : List Char} {c : Cur} (h : CurOK b c) : c.leftover < 4 := by
  unfold Cur.leftover
  split
  · rename_i hp
    have := h.2 hp
    omega
  · omega

theorem CurOK.pos_le {b : List Char} {c : Cur} (h : CurOK b c) : c.pos ≤ b.length := by
  have := h.1
  unfold Cur.start at this
  split at this <;> omega

theorem curOK_toNonspace {b : List Char} {c : Cur} (hc : c.pos ≤ b.length) :
    CurOK b (toNonspace b c) :=
  ⟨by simpa [Cur.start, toNonspace] using nonspace_le b c hc, fun h => by simp [toNonspace] at h⟩

theorem curOK_advCols (b : List Char) (n : Nat) (c : Cur) (h : CurOK b c) : CurOK b (advCols b n c) := by
  fun_induction advCols b n c with
  | case1 => exact h
  | case2 n c hget hmod ih =>
    have hlt := (List.getElem?_eq_some_iff.mp hget).1
    exact ih ⟨by simp [Cur.start]; omega, fun hp => by simp at hp⟩
  | case3 n c hget hmod ih =>
    have hlt := (List.getElem?_eq_some_iff.mp hget).1
    have hne : (c.col + 1) % 4 ≠ 0 := by simpa using hmod
    exact ih ⟨by simp [Cur.start]; omega, fun _ => hne⟩
  | case4 n c ch hne hget ih =>
    have hlt := (List.getElem?_eq_some_iff.mp hget).1
    exact ih ⟨by simp [Cur.start]; omega, fun hp => by simp at hp⟩
  | case5 => exact h

theorem curOK_stripCols (b : List Char) : ∀ (n : Nat) (c : Cur), CurOK b c → CurOK b (stripCols b n c)
  | 0, c, h => h
  | n + 1, c, h => by
    unfold stripCols
    split
    · exact curOK_stripCols b n _ (curOK_advCols b 1 c h)
    · exact h

theorem curOK_matchContainers (b : List Char) :
    ∀ (cs : List Container) (c : Cur) (m : Nat), CurOK b c → CurOK b (matchContainers b cs c m).1
  | [], c, _, h => h
  | .quote :: rest, c, m, h => by
    unfold matchContainers
    dsimp only
    split
    · rename_i hcond
      have hgt : b[(nonspace b c).1]? = some '>' := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        exact hcond.2
      have hlt : (nonspace b c).1 < b.length := (List.getElem?_eq_some_iff.mp hgt).1
      have hc1 : CurOK b (advBytes (toNonspace b c) 1) :=
        ⟨by simp [Cur.start, advBytes, toNonspace]; omega, fun hp => by simp [advBytes] at hp⟩
      have hc2 : CurOK b (if peekSpace b (advBytes (toNonspace b c) 1) then
          advCols b 1 (advBytes (toNonspace b c) 1) else advBytes (toNonspace b c) 1) := by
        split
        · exact curOK_advCols b 1 _ hc1
        · exact hc1
      exact curOK_matchContainers b rest _ _ hc2
    · exact h
  | .list _ :: rest, c, m, h => curOK_matchContainers b rest c (m + 1) h
  | .item w e :: rest, c, m, h => by
    unfold matchContainers
    split
    · exact h
    · split
      · exact curOK_matchContainers b rest _ _ (curOK_advCols b w c h)
      · split
        · exact curOK_matchContainers b rest _ _ (curOK_toNonspace h.pos_le)
        · exact h

private theorem curOK_quoteCursor {b : List Char} {c : Cur} (h : (b.drop (nonspace b c).1).head? = some '>') :
    CurOK b (quoteCursor b c) := by
  have hlt : (nonspace b c).1 < b.length := lt_length_of_drop_head h
  have hc1 : CurOK b (advBytes (toNonspace b c) 1) :=
    ⟨by simp [Cur.start, advBytes, toNonspace]; omega, fun hp => by simp [advBytes] at hp⟩
  unfold quoteCursor
  split
  · exact curOK_advCols b 1 _ hc1
  · exact hc1

private theorem curOK_spaceScan (b : List Char) (start : Cur) :
    ∀ (n : Nat) (c : Cur), CurOK b c → CurOK b (spaceScan b start n c)
  | 0, c, h => h
  | n + 1, c, h => by
    unfold spaceScan
    split
    · exact curOK_spaceScan b start n _ (curOK_advCols b 1 c h)
    · exact h

private theorem curOK_markerRest (b : List Char) (start : Cur) (h : CurOK b start) :
    CurOK b (markerRest b start).1 := by
  unfold markerRest
  dsimp only
  split
  · split
    · exact curOK_advCols b 1 start h
    · exact h
  · exact curOK_spaceScan b start 6 start h

private theorem markerKind_len_le {s : List Char} {i : Bool} {k : ListKind} {extra : Nat}
    (h : markerKind s i = some (k, extra)) : extra + 1 ≤ s.length := by
  unfold markerKind at h
  cases s with
  | nil => simp at h
  | cons m r =>
    dsimp only at h
    split at h
    · cases h; simp
    · split at h
      · cases hdg : (m :: r)[((m :: r).takeWhile Char.isDigit).length]? with
        | none => simp [hdg] at h
        | some d =>
          have hlt := (List.getElem?_eq_some_iff.mp hdg).1
          simp only [hdg] at h
          split at h
          · split at h
            · cases h
            · cases h; omega
          · cases h
      · cases h

private theorem curOK_listMarker {b : List Char} {c : Cur} {p : Bool} {m : Marker}
    (hm : listMarker b c p = some m) : CurOK b m.cur := by
  unfold listMarker at hm
  dsimp only at hm
  split at hm
  · cases hm
  · cases hmk : markerKind (b.drop (nonspace b c).1) p with
    | none => simp [hmk] at hm
    | some ke =>
      obtain ⟨kind, extra⟩ := ke
      have hlen := markerKind_len_le hmk
      rw [List.length_drop] at hlen
      simp only [hmk] at hm
      split at hm
      · injection hm with hm
        subst hm
        apply curOK_markerRest
        exact ⟨by simp [Cur.start, advBytes, toNonspace]; omega, fun hp => by simp [advBytes] at hp⟩
      · cases hm

private theorem mathCloser_some_lt (b : List Char) (i : Nat) :
    ∀ r, mathCloser b i = some r → r < b.length := by
  fun_induction mathCloser b i with
  | case1 => intro _ h; cases h
  | case2 _ _ ih => exact ih
  | case3 i hget _ =>
    intro r hr; cases hr
    exact (List.getElem?_eq_some_iff.mp hget).1
  | case4 _ _ _ ih => exact ih
  | case5 _ _ _ _ _ ih => exact ih

private theorem mathCloser_le (b : List Char) (start : Nat) :
    ((mathCloser b start).getD b.length) ≤ b.length := by
  cases h : mathCloser b start with
  | none => simp
  | some r =>
    have := mathCloser_some_lt b start r h
    simp only [Option.getD_some]
    omega

private theorem mathCloseAt_le (b : List Char) (at_ : Nat) (ha : at_ + 2 ≤ b.length) :
    mathCloseAt b at_ ≤ b.length := by
  unfold mathCloseAt
  split
  · exact ha
  · exact mathCloser_le b (at_ + 2)

private theorem runOf_le_length (s : List Char) (ch : Char) : runOf s ch ≤ s.length := by
  unfold runOf
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.takeWhile_cons, List.length_cons]
    split <;> simp <;> omega

private theorem mathOpen_some_len {b : List Char} {at_ : Nat} {k : MathOpen}
    (h : mathOpen b at_ = some k) : at_ + 2 ≤ b.length := by
  unfold mathOpen at h
  dsimp only at h
  have hrun : 2 ≤ runOf (b.drop at_) '$' := by
    split at h
    · rename_i h4
      simp only [Bool.and_eq_true, beq_iff_eq] at h4
      omega
    · split at h
      · cases h
      · rename_i h2
        have : (runOf (b.drop at_) '$' == 2 && prevNotDollar b at_) = true := by
          cases hx : (runOf (b.drop at_) '$' == 2 && prevNotDollar b at_) <;> simp_all
        simp only [Bool.and_eq_true, beq_iff_eq] at this
        omega
  have hle := runOf_le_length (b.drop at_) '$'
  rw [List.length_drop] at hle
  omega

def EventLinesOK (n : Nat) : Event → Prop
  | .code p q lo _ => p ≤ n ∧ q ≤ n ∧ lo < 4
  | .indented p q lo => p ≤ n ∧ q ≤ n ∧ lo < 4
  | .mathLine p q lo => p ≤ n ∧ q ≤ n ∧ lo < 4
  | _ => True

def LineSpanOK (lo hi : Nat) (x : LineSpan) : Prop :=
  x.start ≤ x.stop ∧ x.leftover < 4 ∧ lo ≤ x.start ∧ x.stop ≤ hi

def NodeLinesOK (hi : Nat) (n : Node) : Prop :=
  TreeLinesOK n.children ∧
    match n.kind with
    | .fence lines => ∀ x ∈ lines, LineSpanOK n.start hi x
    | .indented last lines blanks =>
      (∀ x ∈ lines, LineSpanOK n.start last x) ∧ (∀ x ∈ blanks, LineSpanOK n.start hi x)
    | .math _ lines => ∀ x ∈ lines, LineSpanOK n.start hi x
    | _ => True

def BldLinesOK (hi : Nat) (bl : Bld) : Prop :=
  TreeLinesOK bl.out ∧ ∀ n ∈ bl.stack, NodeLinesOK hi n

private theorem treeLinesOK_append {a b : List Tree} (ha : TreeLinesOK a) (hb : TreeLinesOK b) :
    TreeLinesOK (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons t ts ih => exact ⟨ha.1, ih ha.2⟩

private theorem treeLinesOK_snap {t : Tree} {ls : Nat} (ht : TreeLinesOKTree t) (hle : ls ≤ t.start) :
    TreeLinesOKTree (t.snap ls) := by
  cases t with
  | mk tg s e cs lns =>
    simp only [Tree.start] at hle
    refine ⟨fun x hx => ?_, ht.2⟩
    have := ht.1 x hx
    exact ⟨this.1, this.2.1, Nat.le_trans hle this.2.2.1, this.2.2.2⟩

private theorem nodeLinesOK_mono {hi hi' : Nat} {n : Node} (h : NodeLinesOK hi n) (hle : hi ≤ hi') :
    NodeLinesOK hi' n := by
  unfold NodeLinesOK at h ⊢
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  cases hk : n.kind with
  | fence lines =>
    simp only [hk] at h2 ⊢
    intro x hx; have := h2 x hx; exact ⟨this.1, this.2.1, this.2.2.1, Nat.le_trans this.2.2.2 hle⟩
  | indented last lines blanks =>
    simp only [hk] at h2 ⊢
    exact ⟨h2.1, fun x hx => let a := h2.2 x hx; ⟨a.1, a.2.1, a.2.2.1, Nat.le_trans a.2.2.2 hle⟩⟩
  | math cl lines =>
    simp only [hk] at h2 ⊢
    intro x hx; have := h2 x hx; exact ⟨this.1, this.2.1, this.2.2.1, Nat.le_trans this.2.2.2 hle⟩
  | _ => trivial

private theorem bldLinesOK_mono {hi hi' : Nat} {bl : Bld} (h : BldLinesOK hi bl) (hle : hi ≤ hi') :
    BldLinesOK hi' bl :=
  ⟨h.1, fun n hn => nodeLinesOK_mono (h.2 n hn) hle⟩

private theorem bldLinesOK_attach {hi : Nat} {bl : Bld} {t : Tree} {ls : Nat}
    (hb : BldLinesOK hi bl) (ht : TreeLinesOKTree t) (hle : ls ≤ t.start) :
    BldLinesOK hi (bl.attach t ls) := by
  cases bl with
  | mk st out =>
    cases st with
    | nil =>
      exact ⟨treeLinesOK_append hb.1 ⟨treeLinesOK_snap ht hle, trivial⟩, fun _ h => by cases h⟩
    | cons n ns =>
      refine ⟨hb.1, fun m hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm'
      · have hn := hb.2 n List.mem_cons_self
        exact ⟨treeLinesOK_append hn.1 ⟨ht, trivial⟩, hn.2⟩
      · exact hb.2 m (List.mem_cons_of_mem _ hm')

private theorem bldLinesOK_defsBlock {hi : Nat} {bl : Bld} {n : Node} {lines : List PLine} {d : Nat}
    (hb : BldLinesOK hi bl) (hle : n.lstart ≤ n.start) :
    BldLinesOK hi (bl.defsBlock n lines d) := by
  cases bl with
  | mk st out =>
    unfold Bld.defsBlock
    cases st with
    | nil =>
      cases lines[d - 1]? with
      | none => exact hb
      | some last =>
        simp only
        split
        · exact bldLinesOK_attach hb ⟨(fun _ h => by cases h), trivial⟩ hle
        · exact hb
    | cons m ms =>
      cases lines[d - 1]? with
      | none => exact hb
      | some last =>
        simp only
        split
        · refine ⟨hb.1, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · have hm := hb.2 m List.mem_cons_self
            unfold bumpItem NodeLinesOK at hm ⊢
            cases hk : m.kind <;> simp only [hk] at hm ⊢
            all_goals exact hm
          · exact hb.2 x (List.mem_cons_of_mem _ hx')
        · exact hb

private theorem bldLinesOK_paraBlock {hi : Nat} {bl : Bld} {le : Nat} {setext : Option Nat}
    {lines : List PLine} (hb : BldLinesOK hi bl) (hlines : ∀ l ∈ lines, l.lstart ≤ l.start) :
    BldLinesOK hi (bl.paraBlock le setext lines) := by
  unfold Bld.paraBlock
  cases lines with
  | nil => exact hb
  | cons first rest =>
    exact bldLinesOK_attach hb ⟨fun _ h => by simp at h, trivial⟩ (hlines first List.mem_cons_self)

private theorem bldLinesOK_closeTop {hi : Nat} {bl : Bld} (hb : BldLinesOK hi bl)
    (hhead : ∀ n, bl.stack.head? = some n → n.lstart ≤ n.start ∧ hi ≤ n.stop ∧
      (∀ lines, n.kind = .para lines → ∀ l ∈ lines, l.lstart ≤ l.start)) :
    BldLinesOK hi bl.closeTop := by
  cases bl with
  | mk st out =>
    cases st with
    | nil => exact hb
    | cons n ns =>
      have ⟨hlstart, hstop, hpara⟩ := hhead n rfl
      have hn := hb.2 n List.mem_cons_self
      have hrest : BldLinesOK hi ⟨ns, out⟩ := ⟨hb.1, fun m hm => hb.2 m (List.mem_cons_of_mem _ hm)⟩
      unfold Bld.closeTop
      simp only
      cases hk : n.kind with
      | para lines =>
        unfold Bld.paragraph
        exact bldLinesOK_paraBlock (bldLinesOK_defsBlock hrest hlstart)
          (fun l hl => hpara lines hk l (List.mem_of_mem_drop hl))
      | quote => exact bldLinesOK_attach hrest ⟨fun _ h => by simp at h, hn.1⟩ hlstart
      | list o => exact bldLinesOK_attach hrest ⟨fun _ h => by simp at h, hn.1⟩ hlstart
      | item last => exact bldLinesOK_attach hrest ⟨fun _ h => by simp at h, hn.1⟩ hlstart
      | fence lines =>
        have h2 := hn.2; rw [hk] at h2
        exact bldLinesOK_attach hrest
          ⟨fun x hx => let a := h2 x hx; ⟨a.1, a.2.1, a.2.2.1, Nat.le_trans a.2.2.2 hstop⟩, trivial⟩ hlstart
      | indented last lines blanks =>
        have h2 := hn.2; rw [hk] at h2
        exact bldLinesOK_attach hrest ⟨h2.1, trivial⟩ hlstart
      | math cl lines =>
        have h2 := hn.2; rw [hk] at h2
        exact bldLinesOK_attach hrest
          ⟨fun x hx => let a := h2 x hx; ⟨a.1, a.2.1, a.2.2.1, Nat.le_trans a.2.2.2 hstop⟩, trivial⟩ hlstart
      | html => exact bldLinesOK_attach hrest ⟨fun _ h => by simp at h, trivial⟩ hlstart

def PhaseLinesOK (c : Ctx) (canClose : Bool) (φ : Phase) (bl : Bld) : Prop :=
  match φ, canClose with
  | .pre, true => BldLinesOK c.ls bl
  | _, _ => BldLinesOK c.le bl

def PhaseEventOK (n : Nat) (canClose : Bool) (φ : Phase) (e : Event) : Prop :=
  EventLinesOK n e ∧
    match e with
    | .close => canClose = true
    | .blank => φ = .pre
    | .mathLine p _ _ => match φ with
      | .pre => True
      | .opened q => q ≤ p
      | .sealed => False
    | _ => True

def nextCanClose (canClose : Bool) : Event → Bool
  | .blank => false
  | .mathLine _ _ _ => false
  | _ => canClose

def PhaseRunOK (n : Nat) : Bool → Phase → List Event → Prop
  | _, _, [] => True
  | cc, φ, e :: es =>
    PhaseEventOK n cc φ e ∧
      match φ.next n e with
      | some φ' => PhaseRunOK n (nextCanClose cc e) φ' es
      | none => True

private theorem phaseRunOK_append (n : Nat) : ∀ (cc : Bool) (φ : Phase) (xs ys : List Event),
    PhaseRunOK n cc φ xs →
    (∀ cc' φ', xs.foldl nextCanClose cc = cc' → φ.run n xs = some φ' → PhaseRunOK n cc' φ' ys) →
    PhaseRunOK n cc φ (xs ++ ys)
  | cc, φ, [], ys, _, hy => hy cc φ rfl rfl
  | cc, φ, x :: xs, ys, ⟨hx, hxs⟩, hy => by
    refine ⟨hx, ?_⟩
    cases hnx : φ.next n x with
    | none => trivial
    | some φ' =>
      rw [hnx] at hxs
      exact phaseRunOK_append n (nextCanClose cc x) φ' xs ys hxs
        (fun cc' ψ hcc hψ => hy cc' ψ (by simpa [List.foldl_cons] using hcc) (by simp [Phase.run, hnx, hψ]))

private theorem phaseRunOK_of_simple (n : Nat) : ∀ (cc : Bool) (φ : Phase) (es : List Event),
    (∀ e ∈ es, EventLinesOK n e ∧ e ≠ .blank ∧ (∀ p q lo, e ≠ .mathLine p q lo) ∧ (e = .close → cc = true)) →
    PhaseRunOK n cc φ es
  | _, _, [], _ => trivial
  | cc, φ, e :: es, h => by
    have ⟨he1, he2, he3, he4⟩ := h e List.mem_cons_self
    have hcc : nextCanClose cc e = cc := by
      cases e with
      | blank => exact absurd rfl he2
      | mathLine p q lo => exact absurd rfl (he3 p q lo)
      | _ => rfl
    refine ⟨⟨he1, ?_⟩, ?_⟩
    · cases e with
      | close => exact he4 rfl
      | blank => exact absurd rfl he2
      | mathLine p q lo => exact absurd rfl (he3 p q lo)
      | _ => trivial
    · cases φ.next n e with
      | none => trivial
      | some φ' =>
        rw [hcc]
        exact phaseRunOK_of_simple n cc φ' es (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem closeEvents_simple (n : Nat) (l : Line) :
    ∀ e ∈ l.closeEvents, EventLinesOK n e ∧ e ≠ .blank ∧ (∀ p q lo, e ≠ .mathLine p q lo) := by
  unfold Line.closeEvents
  intro e he
  split at he
  · rcases List.mem_append.mp he with h1 | h2
    · split at h1 <;> simp at h1; subst h1; exact ⟨trivial, by simp, fun _ _ _ => by simp⟩
    · simp only [List.mem_replicate] at h2; rcases h2 with ⟨_, rfl⟩; exact ⟨trivial, by simp, fun _ _ _ => by simp⟩
  · simp at he

private theorem roomEvents_simple (n : Nat) (l : Line) (item : Option ListKind) :
    ∀ e ∈ l.roomEvents item, EventLinesOK n e ∧ e ≠ .blank ∧ (∀ p q lo, e ≠ .mathLine p q lo) := by
  unfold Line.roomEvents
  intro e he
  rcases List.mem_append.mp he with h1 | h2
  · exact closeEvents_simple n l e h1
  · split at h2
    · split at h2 <;> simp at h2; subst h2; exact ⟨trivial, by simp, fun _ _ _ => by simp⟩
    · simp at h2

private theorem foldl_nextCanClose_of_simple : ∀ (es : List Event) (cc : Bool),
    (∀ e ∈ es, e ≠ .blank ∧ ∀ p q lo, e ≠ .mathLine p q lo) →
    es.foldl nextCanClose cc = cc
  | [], _, _ => rfl
  | e :: es, cc, h => by
    have ⟨h1, h2⟩ := h e List.mem_cons_self
    have heq : nextCanClose cc e = cc := by
      cases e with
      | blank => exact absurd rfl h1
      | mathLine p q lo => exact absurd rfl (h2 p q lo)
      | _ => rfl
    simp only [List.foldl_cons, heq]
    exact foldl_nextCanClose_of_simple es cc (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem openBlocks_phaseRunOK (b : List Char) (lazyCandidate : Bool) (l : Line) (c : Cur)
    (maybeLazy paraTip opened : Bool) (hc : CurOK b c) (φ : Phase) :
    PhaseRunOK b.length true φ (openBlocks b lazyCandidate l c maybeLazy paraTip opened).2 := by
  rw [openBlocks]
  dsimp only
  have hroom : ∀ (item : Option ListKind) (es : List Event),
      (∀ ψ, φ.run b.length (l.roomEvents item) = some ψ → PhaseRunOK b.length true ψ es) →
      PhaseRunOK b.length true φ (l.roomEvents item ++ es) := fun item es hes =>
    phaseRunOK_append b.length true φ (l.roomEvents item) es
      (phaseRunOK_of_simple b.length true φ _ (fun e he =>
        let ⟨a, b1, b2⟩ := roomEvents_simple b.length l item e he
        ⟨a, b1, b2, fun _ => rfl⟩))
      (fun cc' ψ hcc hψ => by
        have hcc' : cc' = true := by
          rw [← hcc]
          exact foldl_nextCanClose_of_simple _ true (fun e he => let ⟨_, b1, b2⟩ := roomEvents_simple b.length l item e he; ⟨b1, b2⟩)
        subst hcc'
        exact hes ψ hψ)
  have hfinish : PhaseRunOK b.length true φ (if (!opened && lazyCandidate && !(nonspace b c).1 == b.length) = true then
      ((l.setLeaf (l.state.leaf.feed (b.drop (nonspace b c).1))).state, [Event.paraLine (nonspace b c).1 b.length])
    else if (paraTip && !(nonspace b c).1 == b.length) = true then
      ((l.setLeaf (l.state.leaf.feed (b.drop (nonspace b c).1))).state, [Event.paraLine (nonspace b c).1 b.length])
    else if ((nonspace b c).1 == b.length) = true then (l.closeUnmatched.state, l.closeEvents)
    else (((l.closeUnmatched.makeRoom none).setLeaf (.para (Defs.start.feed (b.drop (nonspace b c).1)))).state,
      l.closeEvents ++ l.closeUnmatched.roomEvents none ++ [Event.para (nonspace b c).1 b.length])).2 := by
    apply phaseRunOK_of_simple
    intro e he
    split at he
    · simp at he; subst he; exact ⟨trivial, by simp, fun _ _ _ => by simp, fun _ => rfl⟩
    · split at he
      · simp at he; subst he; exact ⟨trivial, by simp, fun _ _ _ => by simp, fun _ => rfl⟩
      · split at he
        · let ⟨a, b1, b2⟩ := closeEvents_simple b.length l e he
          exact ⟨a, b1, b2, fun _ => rfl⟩
        · simp only [List.mem_append, List.mem_singleton] at he
          rcases he with (h1 | h2) | rfl
          · let ⟨a, b1, b2⟩ := closeEvents_simple b.length l e h1; exact ⟨a, b1, b2, fun _ => rfl⟩
          · let ⟨a, b1, b2⟩ := roomEvents_simple b.length l.closeUnmatched none e h2; exact ⟨a, b1, b2, fun _ => rfl⟩
          · exact ⟨trivial, by simp, fun _ _ _ => by simp, fun _ => rfl⟩
  split
  · split
    · apply hroom
      intro ψ _
      apply phaseRunOK_of_simple
      intro e he; simp at he; subst he
      have hic := curOK_advCols b 4 c hc
      exact ⟨⟨hic.1, Nat.le_refl _, hic.leftover_lt⟩, by simp, fun _ _ _ => by simp, fun _ => rfl⟩
    · exact hfinish
  · split
    · rename_i hq
      rw [List.append_assoc]
      apply hroom
      intro ψ _
      refine ⟨⟨trivial, trivial⟩, ?_⟩
      cases ψ.next b.length (.quote (nonspace b c).1) with
      | none => trivial
      | some ψ' =>
        exact openBlocks_phaseRunOK b lazyCandidate _ (quoteCursor b c) false false true (curOK_quoteCursor hq) ψ'
    · cases hatx : atx b (nonspace b c).1 with
      | some v =>
        dsimp only
        apply hroom; intro ψ _
        apply phaseRunOK_of_simple; intro e he; simp at he; subst he
        exact ⟨trivial, by simp, fun _ _ _ => by simp, fun _ => rfl⟩
      | none =>
        dsimp only
        cases hfn : openFence b (nonspace b c).1 with
        | some v =>
          dsimp only
          apply hroom; intro ψ _
          apply phaseRunOK_of_simple; intro e he; simp at he; subst he
          exact ⟨trivial, by simp, fun _ _ _ => by simp, fun _ => rfl⟩
        | none =>
          dsimp only
          cases hmo : mathOpen b (nonspace b c).1 with
          | some mk =>
            have hlen2 := mathOpen_some_len hmo
            cases mk with
            | closed =>
              dsimp only
              apply hroom; intro ψ _
              refine ⟨⟨trivial, trivial⟩, ?_⟩
              cases hnx : ψ.next b.length (.math (nonspace b c).1) with
              | none => trivial
              | some ψ' =>
                have hψ' : ψ' = .opened (nonspace b c).1 := by
                  cases ψ <;> simp [Phase.next, Phase.openAt_some] at hnx
                  all_goals exact hnx.2.symm
                subst hψ'
                refine ⟨⟨⟨hlen2, mathCloseAt_le b _ hlen2, by omega⟩, by omega⟩, ?_⟩
                simp only [Phase.next]
                refine ⟨⟨trivial, trivial⟩, ?_⟩
                cases Phase.next b.length (.opened (nonspace b c).1) (.mathEnd (mathCloseAt b (nonspace b c).1)) <;>
                  trivial
            | openBlock =>
              dsimp only
              apply hroom; intro ψ _
              refine ⟨⟨trivial, trivial⟩, ?_⟩
              cases hnx : ψ.next b.length (.math (nonspace b c).1) with
              | none => trivial
              | some ψ' =>
                have hψ' : ψ' = .opened (nonspace b c).1 := by
                  cases ψ <;> simp [Phase.next, Phase.openAt_some] at hnx
                  all_goals exact hnx.2.symm
                subst hψ'
                refine ⟨⟨⟨hlen2, Nat.le_refl _, by omega⟩, by omega⟩, ?_⟩
                simp only [Phase.next]; trivial
          | none =>
            dsimp only
            cases hht : htmlStartAt b (nonspace b c).1 (!maybeLazy) with
            | some h =>
              dsimp only
              apply hroom; intro ψ _
              apply phaseRunOK_of_simple; intro e he
              split at he <;> simp at he <;> rcases he with rfl | rfl <;>
                exact ⟨trivial, by simp, fun _ _ _ => by simp, fun _ => rfl⟩
            | none =>
              dsimp only
              split
              · apply phaseRunOK_of_simple; intro e he; simp at he; subst he
                exact ⟨trivial, by simp, fun _ _ _ => by simp, fun _ => rfl⟩
              · split
                · apply hroom; intro ψ _
                  apply phaseRunOK_of_simple; intro e he; simp at he; subst he
                  exact ⟨trivial, by simp, fun _ _ _ => by simp, fun _ => rfl⟩
                · cases hlm : listMarker b c paraTip with
                  | some m =>
                    dsimp only
                    simp only [List.append_assoc]
                    apply hroom; intro ψ _
                    apply phaseRunOK_append
                    · apply phaseRunOK_of_simple; intro e he
                      split at he <;> simp at he; subst he
                      exact ⟨trivial, by simp, fun _ _ _ => by simp, fun _ => rfl⟩
                    · intro cc' ψ' hcc _
                      have hcc' : cc' = true := by
                        rw [← hcc]
                        split <;> simp [nextCanClose]
                      subst hcc'
                      refine ⟨⟨trivial, trivial⟩, ?_⟩
                      cases ψ'.next b.length (.item c.pos (nonspace b c).1 ((nonspace b c).1 + m.len)) with
                      | none => trivial
                      | some ψ'' =>
                        exact openBlocks_phaseRunOK b lazyCandidate _ m.cur false false true (curOK_listMarker hlm) ψ''
                  | none => dsimp only; exact hfinish
termination_by b.length - c.pos
decreasing_by
  · have h1 := quote_cursor_gt b c
    have h2 := nonspace_ge b c
    have h3 := lt_length_of_drop_head (by assumption)
    simp only [quoteCursor]
    omega
  · have := listMarker_cursor_gt b c paraTip m hlm
    omega

private theorem leafEvents_phaseRunOK (b : List Char) (st : State) (c : Cur) (hc : CurOK b c) :
    PhaseRunOK b.length true .pre (leafEvents b st c) := by
  unfold leafEvents
  cases hlf : st.leaf with
  | none => trivial
  | para _ =>
    simp only
    split <;> simp [PhaseRunOK, PhaseEventOK, EventLinesOK, Phase.next]
  | html _ =>
    simp only
    split <;> (try split) <;> simp [PhaseRunOK, PhaseEventOK, EventLinesOK, Phase.next]
  | fence _ _ ind =>
    simp only
    split
    · simp [PhaseRunOK, PhaseEventOK, EventLinesOK, Phase.next]
    · have hsc := curOK_stripCols b ind c hc
      simp [PhaseRunOK, PhaseEventOK, EventLinesOK, Phase.next, hsc.1, hsc.leftover_lt]
  | math =>
    simp only
    split
    · simp [PhaseRunOK, PhaseEventOK, EventLinesOK, Phase.next, hc.1, mathCloser_le b c.start, hc.leftover_lt]
    · simp [PhaseRunOK, PhaseEventOK, EventLinesOK, Phase.next, hc.1, hc.leftover_lt]
  | indented =>
    simp only
    split
    · have hic := curOK_advCols b 4 c hc
      simp [PhaseRunOK, PhaseEventOK, EventLinesOK, Phase.next, hic.1, hic.leftover_lt]
    · split <;> simp [PhaseRunOK, PhaseEventOK, EventLinesOK, Phase.next]

private theorem leafEvents_inr_simple (b : List Char) (st st' : State) (c : Cur)
    (h : leafStep b st c = .inr st') :
    ∀ e ∈ leafEvents b st c, e ≠ .blank ∧ ∀ p q lo, e ≠ .mathLine p q lo := by
  unfold leafStep at h
  unfold leafEvents
  cases hk : st.leaf with
  | none => intro e he; simp at he
  | para _ => intro e he; simp only at he; split at he <;> simp at he; subst he; exact ⟨by simp, fun _ _ _ => by simp⟩
  | fence _ _ _ => simp only [hk] at h; split at h <;> cases h
  | math => simp only [hk] at h; split at h <;> cases h
  | html hh =>
    simp only [hk] at h
    intro e he; simp only at he
    split at h
    · rename_i h1; simp only [h1, ↓reduceIte, List.mem_singleton] at he; subst he; exact ⟨by simp, fun _ _ _ => by simp⟩
    · split at h
      · cases h
      · cases h
  | indented =>
    simp only [hk] at h
    intro e he; simp only at he
    split at h
    · cases h
    · rename_i h1
      have h1a : ¬ 4 ≤ indentOf b c := by intro h4; exact h1 (by simp [h4])
      have h1b : blankAt b c = false := by cases hb : blankAt b c <;> simp_all
      simp only [h1a, h1b, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at he
      subst he
      exact ⟨by simp, fun _ _ _ => by simp⟩

theorem advance_phaseRunOK (st : State) (b : List Char) :
    PhaseRunOK b.length true .pre (advance st b).2 := by
  have hc0 : CurOK b ⟨0, 0, false⟩ := ⟨Nat.zero_le _, fun h => by simp at h⟩
  have hcm := curOK_matchContainers b st.containers ⟨0, 0, false⟩ 0 hc0
  unfold advance
  dsimp only
  have hpre : PhaseRunOK b.length true .pre
      (if ((matchContainers b st.containers ⟨0, 0, false⟩ 0).2 == st.containers.length) = true then
        leafEvents b st (matchContainers b st.containers ⟨0, 0, false⟩ 0).1 else []) := by
    split
    · exact leafEvents_phaseRunOK b st _ hcm
    · trivial
  cases hc : (if ((matchContainers b st.containers ⟨0, 0, false⟩ 0).2 == st.containers.length) = true then
      leafStep b st (matchContainers b st.containers ⟨0, 0, false⟩ 0).1 else Sum.inr st) with
  | inl o => cases o <;> exact hpre
  | inr st' =>
    apply phaseRunOK_append b.length true .pre _ _ hpre
    intro cc' ψ hcc _
    have hcc' : cc' = true := by
      rw [← hcc]
      split at hc
      · rename_i hall
        simp only [hall, ↓reduceIte]
        exact foldl_nextCanClose_of_simple _ true (leafEvents_inr_simple b st st' _ hc)
      · rename_i hall
        simp [hall]
    subst hcc'
    exact openBlocks_phaseRunOK b _ _ _ _ _ false hcm ψ

private theorem nodeOK_start_le {c : Ctx} {φ : Phase} {bl : Bld} (hinv : Inv c φ bl)
    (n : Node) (hn : n ∈ bl.stack) :
    n.lstart ≤ n.start ∧ n.start < max n.stop (frontier c φ) ∧
      (∀ lines, n.kind = .para lines → ∀ l ∈ lines, l.lstart ≤ l.start) := by
  obtain ⟨⟨hl, hlt, hk⟩, _, _⟩ := hinv.nodes n hn
  refine ⟨hl, by omega, ?_⟩
  intro lines hkind l hlm
  unfold KindOK at hk
  rw [hkind] at hk
  exact (LinesOK.mem hk.2.1 hlm).2.1

private theorem phaseLinesOK_le {c : Ctx} {cc : Bool} {φ : Phase} {bl : Bld}
    (h : PhaseLinesOK c cc φ bl) (hcl : c.ls ≤ c.le) : BldLinesOK c.le bl := by
  cases cc <;> cases φ <;> first | exact h | exact bldLinesOK_mono h hcl

private theorem apply_linesOK {c : Ctx} (hc : c.ls + c.b.length ≤ c.le) {cc : Bool} {φ φ' : Phase}
    {bl : Bld} {e : Event}
    (hinv : Inv c φ bl) (hbl : PhaseLinesOK c cc φ bl) (hn : φ.next c.b.length e = some φ')
    (hok : PhaseEventOK c.b.length cc φ e) :
    PhaseLinesOK c (nextCanClose cc e) φ' (bl.apply c e) := by
  have hcl : c.ls ≤ c.le := by omega
  have hble : BldLinesOK c.le bl := phaseLinesOK_le hbl hcl
  cases e with
  | close =>
    cases φ <;> simp [Phase.next] at hn
    subst hn
    have hcc : cc = true := hok.2
    subst hcc
    exact bldLinesOK_closeTop hbl (fun n hn_h => by
      have hm := List.mem_of_mem_head? hn_h
      have ⟨h1, _, h3⟩ := nodeOK_start_le hinv n hm
      have hst : n.stop = c.ls := hinv.phase n hm
      exact ⟨h1, by omega, h3⟩)
  | quote p =>
    cases φ <;> simp [Phase.next, Phase.openAt_some] at hn
    all_goals
      obtain ⟨_, rfl⟩ := hn
      change BldLinesOK c.le _
      exact ⟨hble.1, fun m hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨trivial, trivial⟩
        · exact hble.2 m hm'⟩
  | list p o =>
    cases φ <;> simp [Phase.next, Phase.openAt_some] at hn
    all_goals
      obtain ⟨_, rfl⟩ := hn
      change BldLinesOK c.le _
      exact ⟨hble.1, fun m hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨trivial, trivial⟩
        · exact hble.2 m hm'⟩
  | item p _ _ =>
    cases φ <;> simp [Phase.next, Phase.openAt_some] at hn
    all_goals
      obtain ⟨_, rfl⟩ := hn
      change BldLinesOK c.le _
      exact ⟨hble.1, fun m hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨trivial, trivial⟩
        · exact hble.2 m hm'⟩
  | para p q =>
    cases φ <;> simp [Phase.next, Phase.openAt_some] at hn
    all_goals
      obtain ⟨_, rfl⟩ := hn
      change BldLinesOK c.le _
      exact ⟨hble.1, fun m hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨trivial, trivial⟩
        · exact hble.2 m hm'⟩
  | paraLine p q =>
    cases φ <;> simp [Phase.next] at hn
    obtain ⟨_, rfl⟩ := hn
    change BldLinesOK c.le _
    cases bl with
    | mk st out =>
      cases st with
      | nil => exact hble
      | cons n ns =>
        refine ⟨hble.1, fun m hm => ?_⟩
        rcases List.mem_cons.mp hm with rfl | hm'
        · have hn_ok := hble.2 n List.mem_cons_self
          unfold addLine NodeLinesOK at hn_ok ⊢
          cases hk : n.kind <;> simp only [hk] at hn_ok ⊢
          all_goals exact hn_ok
        · exact hble.2 m (List.mem_cons_of_mem _ hm')
  | setext level =>
    cases φ <;> simp [Phase.next] at hn
    subst hn
    change BldLinesOK c.le _
    cases bl with
    | mk st out =>
      cases st with
      | nil => exact hble
      | cons n ns =>
        have ⟨hlstart, _, hpara⟩ := nodeOK_start_le hinv n List.mem_cons_self
        have hrest : BldLinesOK c.le ⟨ns, out⟩ := ⟨hble.1, fun m hm => hble.2 m (List.mem_cons_of_mem _ hm)⟩
        unfold Bld.apply Bld.setext
        simp only
        cases hk : n.kind with
        | para lines =>
          unfold Bld.paragraph
          exact bldLinesOK_paraBlock (bldLinesOK_defsBlock hrest hlstart)
            (fun l hl => hpara lines hk l (List.mem_of_mem_drop hl))
        | _ => exact hrest
  | atx p level _ _ =>
    cases φ <;> simp [Phase.next, Phase.openAt_some] at hn
    all_goals
      obtain ⟨_, rfl⟩ := hn
      change BldLinesOK c.le _
      exact bldLinesOK_attach hble ⟨(fun _ h => by cases h), trivial⟩ (Nat.le_add_right _ _)
  | rule p =>
    cases φ <;> simp [Phase.next, Phase.openAt_some] at hn
    all_goals
      obtain ⟨_, rfl⟩ := hn
      change BldLinesOK c.le _
      exact bldLinesOK_attach hble ⟨(fun _ h => by cases h), trivial⟩ (Nat.le_add_right _ _)
  | fence p _ =>
    cases φ <;> simp [Phase.next, Phase.openAt_some] at hn
    all_goals
      obtain ⟨_, rfl⟩ := hn
      change BldLinesOK c.le _
      exact ⟨hble.1, fun m hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨trivial, fun _ h => by simp at h⟩
        · exact hble.2 m hm'⟩
  | code p q lo _ =>
    cases φ <;> simp [Phase.next] at hn
    subst hn
    obtain ⟨⟨hp, hq, hlo⟩, _⟩ := hok
    change BldLinesOK c.le _
    cases bl with
    | mk st out =>
      cases st with
      | nil => exact hble
      | cons n ns =>
        have ⟨_, hlt, _⟩ := nodeOK_start_le hinv n List.mem_cons_self
        have hst : n.stop = c.ls := hinv.phase n List.mem_cons_self
        simp only [frontier, hst, Nat.max_self] at hlt
        refine ⟨hble.1, fun m hm => ?_⟩
        rcases List.mem_cons.mp hm with rfl | hm'
        · have hn_ok := hble.2 n List.mem_cons_self
          have h2 := hn_ok.2
          have hnew : LineSpanOK n.start c.le ⟨c.ls + p, c.ls + max p q, lo⟩ := by
            simp only [LineSpanOK]; omega
          unfold codeLine NodeLinesOK
          cases hk : n.kind <;> simp only [hk] at h2 ⊢
          · exact ⟨hn_ok.1, trivial⟩
          · exact ⟨hn_ok.1, trivial⟩
          · exact ⟨hn_ok.1, trivial⟩
          · exact ⟨hn_ok.1, trivial⟩
          · refine ⟨hn_ok.1, fun x hx => ?_⟩
            rcases List.mem_append.mp hx with h1 | h1
            · exact h2 x h1
            · simp at h1; subst h1; exact hnew
          · split
            · refine ⟨hn_ok.1, h2.1, fun x hx => ?_⟩
              rcases List.mem_append.mp hx with h1 | h1
              · exact h2.2 x h1
              · simp at h1; subst h1; exact hnew
            · refine ⟨hn_ok.1, fun x hx => ?_, fun _ h => by simp at h⟩
              simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with (h1 | h1) | rfl
              · have a := h2.1 x h1
                have hstop_le := a.2.2.2
                have hk_ok := (hinv.nodes n List.mem_cons_self).1.2.2
                unfold KindOK at hk_ok; rw [hk] at hk_ok
                simp only [frontier, hst, Nat.max_self] at hk_ok
                exact ⟨a.1, a.2.1, a.2.2.1, by omega⟩
              · exact h2.2 x h1
              · exact hnew
          · exact ⟨hn_ok.1, h2⟩
          · exact ⟨hn_ok.1, trivial⟩
        · exact hble.2 m (List.mem_cons_of_mem _ hm')
  | blank =>
    simp only [Phase.next, Option.some.injEq] at hn
    subst hn
    have hpre : φ = .pre := hok.2
    subst hpre
    change BldLinesOK c.le _
    cases bl with
    | mk st out =>
      cases st with
      | nil => exact hble
      | cons n ns =>
        have ⟨_, hlt, _⟩ := nodeOK_start_le hinv n List.mem_cons_self
        have hst : n.stop = c.ls := hinv.phase n List.mem_cons_self
        simp only [frontier, hst, Nat.max_self] at hlt
        refine ⟨hble.1, fun m hm => ?_⟩
        rcases List.mem_cons.mp hm with rfl | hm'
        · have hn_ok := hble.2 n List.mem_cons_self
          have h2 := hn_ok.2
          unfold blankCodeLine NodeLinesOK
          cases hk : n.kind <;> simp only [hk] at h2 ⊢
          · exact ⟨hn_ok.1, trivial⟩
          · exact ⟨hn_ok.1, trivial⟩
          · exact ⟨hn_ok.1, trivial⟩
          · exact ⟨hn_ok.1, trivial⟩
          · exact ⟨hn_ok.1, h2⟩
          · refine ⟨hn_ok.1, h2.1, fun x hx => ?_⟩
            rcases List.mem_append.mp hx with h1 | h1
            · exact h2.2 x h1
            · simp at h1; subst h1
              simp only [LineSpanOK]
              omega
          · exact ⟨hn_ok.1, h2⟩
          · exact ⟨hn_ok.1, trivial⟩
        · exact hble.2 m (List.mem_cons_of_mem _ hm')
  | fenceEnd =>
    cases φ <;> simp [Phase.next] at hn
    all_goals
      subst hn
      change BldLinesOK c.le _
      unfold Bld.apply Bld.closeLine
      apply bldLinesOK_closeTop
      · cases bl with
        | mk st out =>
          cases st with
          | nil => exact hble
          | cons n ns =>
            refine ⟨hble.1, fun m hm => ?_⟩
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact hble.2 n List.mem_cons_self
            · exact hble.2 m (List.mem_cons_of_mem _ hm')
      · intro n hn_h
        cases bl with
        | mk st out =>
          cases st with
          | nil => simp [Bld.mapTop] at hn_h
          | cons m ms =>
            simp only [Bld.mapTop, List.head?_cons, Option.some.injEq] at hn_h
            subst hn_h
            have ⟨h1, _, h3⟩ := nodeOK_start_le hinv m List.mem_cons_self
            exact ⟨h1, Nat.le_refl _, h3⟩
  | htmlEnd =>
    cases φ <;> simp [Phase.next] at hn
    all_goals
      subst hn
      change BldLinesOK c.le _
      unfold Bld.apply Bld.closeLine
      apply bldLinesOK_closeTop
      · cases bl with
        | mk st out =>
          cases st with
          | nil => exact hble
          | cons n ns =>
            refine ⟨hble.1, fun m hm => ?_⟩
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact hble.2 n List.mem_cons_self
            · exact hble.2 m (List.mem_cons_of_mem _ hm')
      · intro n hn_h
        cases bl with
        | mk st out =>
          cases st with
          | nil => simp [Bld.mapTop] at hn_h
          | cons m ms =>
            simp only [Bld.mapTop, List.head?_cons, Option.some.injEq] at hn_h
            subst hn_h
            have ⟨h1, _, h3⟩ := nodeOK_start_le hinv m List.mem_cons_self
            exact ⟨h1, Nat.le_refl _, h3⟩
  | indented p q lo =>
    cases φ <;> simp [Phase.next, Phase.openAt_some] at hn
    all_goals
      obtain ⟨_, rfl⟩ := hn
      obtain ⟨⟨hp, hq, hlo⟩, _⟩ := hok
      change BldLinesOK c.le _
      refine ⟨hble.1, fun m hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm'
      · refine ⟨trivial, fun x hx => ?_, fun _ h => by simp at h⟩
        simp only [List.mem_singleton] at hx; subst hx
        simp only [LineSpanOK]
        omega
      · exact hble.2 m hm'
  | math p =>
    cases φ <;> simp [Phase.next, Phase.openAt_some] at hn
    all_goals
      obtain ⟨_, rfl⟩ := hn
      change BldLinesOK c.le _
      exact ⟨hble.1, fun m hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨trivial, fun _ h => by simp at h⟩
        · exact hble.2 m hm'⟩
  | mathLine p q lo =>
    simp only [Phase.next, Option.some.injEq] at hn
    subst hn
    obtain ⟨⟨hp, hq, hlo⟩, hge⟩ := hok
    suffices BldLinesOK c.le (bl.apply c (.mathLine p q lo)) by
      cases φ <;> exact this
    cases bl with
    | mk st out =>
      cases st with
      | nil => exact hble
      | cons n ns =>
        have hstart : n.start ≤ c.ls + p := by
          cases φ with
          | pre =>
            have ⟨_, hlt, _⟩ := nodeOK_start_le hinv n List.mem_cons_self
            have hst : n.stop = c.ls := hinv.phase n List.mem_cons_self
            simp only [frontier, hst, Nat.max_self] at hlt
            omega
          | opened q' =>
            have hq' : n.start ≤ c.ls + q' := hinv.phase
            simp only at hge
            omega
          | sealed => exact False.elim hge
        refine ⟨hble.1, fun m hm => ?_⟩
        rcases List.mem_cons.mp hm with rfl | hm'
        · have hn_ok := hble.2 n List.mem_cons_self
          have h2 := hn_ok.2
          unfold mathLine NodeLinesOK
          cases hk : n.kind <;> simp only [hk] at h2 ⊢
          · exact ⟨hn_ok.1, trivial⟩
          · exact ⟨hn_ok.1, trivial⟩
          · exact ⟨hn_ok.1, trivial⟩
          · exact ⟨hn_ok.1, trivial⟩
          · exact ⟨hn_ok.1, h2⟩
          · exact ⟨hn_ok.1, h2⟩
          · refine ⟨hn_ok.1, fun x hx => ?_⟩
            rcases List.mem_append.mp hx with h1 | h1
            · exact h2 x h1
            · simp at h1; subst h1
              simp only [LineSpanOK]
              omega
          · exact ⟨hn_ok.1, trivial⟩
        · exact hble.2 m (List.mem_cons_of_mem _ hm')
  | mathEnd _ =>
    cases φ <;> simp [Phase.next] at hn
    all_goals
      subst hn
      change BldLinesOK c.le _
      unfold Bld.apply Bld.closeLine
      apply bldLinesOK_closeTop
      · cases bl with
        | mk st out =>
          cases st with
          | nil => exact hble
          | cons n ns =>
            refine ⟨hble.1, fun m hm => ?_⟩
            rcases List.mem_cons.mp hm with rfl | hm'
            · have hn_ok := hble.2 n List.mem_cons_self
              have h2 := hn_ok.2
              unfold closeMath NodeLinesOK
              cases hk : n.kind <;> simp only [hk] at h2 ⊢
              · exact ⟨hn_ok.1, trivial⟩
              · exact ⟨hn_ok.1, trivial⟩
              · exact ⟨hn_ok.1, trivial⟩
              · exact ⟨hn_ok.1, trivial⟩
              · exact ⟨hn_ok.1, h2⟩
              · exact ⟨hn_ok.1, h2⟩
              · exact ⟨hn_ok.1, h2⟩
              · exact ⟨hn_ok.1, trivial⟩
            · exact hble.2 m (List.mem_cons_of_mem _ hm')
      · intro n hn_h
        cases bl with
        | mk st out =>
          cases st with
          | nil => simp [Bld.mapTop] at hn_h
          | cons m ms =>
            simp only [Bld.mapTop, List.head?_cons, Option.some.injEq] at hn_h
            subst hn_h
            have ⟨h1, _, h3⟩ := nodeOK_start_le hinv m List.mem_cons_self
            have hcm : (closeMath m).lstart = m.lstart ∧ (closeMath m).start = m.start ∧
                ∀ lines, (closeMath m).kind = .para lines → m.kind = .para lines := by
              unfold closeMath
              cases hk : m.kind <;> simp [hk]
            exact ⟨by simp [hcm.1, hcm.2.1, h1], Nat.le_refl _, fun lines hkl => h3 lines (hcm.2.2 lines hkl)⟩
  | html p =>
    cases φ <;> simp [Phase.next, Phase.openAt_some] at hn
    all_goals
      obtain ⟨_, rfl⟩ := hn
      change BldLinesOK c.le _
      exact ⟨hble.1, fun m hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨trivial, trivial⟩
        · exact hble.2 m hm'⟩

private theorem applyAll_linesOK {c : Ctx} (hc : c.ls + c.b.length ≤ c.le) :
    ∀ (evs : List Event) (cc : Bool) (φ φ' : Phase) (bl : Bld),
      Inv c φ bl → PhaseLinesOK c cc φ bl → φ.run c.b.length evs = some φ' →
      PhaseRunOK c.b.length cc φ evs →
      BldLinesOK c.le (bl.applyAll c evs)
  | [], cc, φ, φ', bl, _, hbl, hr, _ => by
    simp [Phase.run] at hr; subst hr
    exact phaseLinesOK_le hbl (by omega)
  | e :: es, cc, φ, φ', bl, hinv, hbl, hr, ⟨he, hes⟩ => by
    simp only [Phase.run] at hr
    cases hn : φ.next c.b.length e with
    | none => rw [hn] at hr; cases hr
    | some ψ =>
      rw [hn] at hr hes
      exact applyAll_linesOK hc es (nextCanClose cc e) ψ φ' (bl.apply c e)
        (apply_inv hc hinv hn) (apply_linesOK hc hinv hbl hn he) hr hes

private theorem endLine_linesOK {le : Nat} {bl : Bld} (h : BldLinesOK le bl) :
    BldLinesOK le (bl.endLine le) := by
  refine ⟨h.1, fun m hm => ?_⟩
  simp only [Bld.endLine, List.mem_map] at hm
  obtain ⟨n, hn, rfl⟩ := hm
  exact h.2 n hn

private theorem buildFrom_linesOK :
    ∀ (lines : List (List Char)) (st : State) (bl : Bld) (pos : Nat),
      PreInv pos bl → BldLinesOK pos bl →
      PreInv (pos + (lines.map List.length).sum) (buildFrom st bl pos lines) ∧
        BldLinesOK (pos + (lines.map List.length).sum) (buildFrom st bl pos lines)
  | [], _, bl, pos, hpre, hbl => by simpa [buildFrom] using ⟨hpre, hbl⟩
  | line :: rest, st, bl, pos, hpre, hbl => by
    simp only [buildFrom]
    obtain ⟨φ, hφ⟩ := line_shape st (lineText line)
    have hlt := lineText_length line
    have hc : pos + (lineText line).length ≤ pos + line.length := by omega
    have hinv := hpre.inv ⟨pos, pos + line.length, lineText line⟩ rfl (by simp)
    have hinv' := applyAll_inv hc _ _ _ bl hinv hφ
    have hbl' := applyAll_linesOK hc _ true .pre φ bl hinv hbl hφ (advance_phaseRunOK st (lineText line))
    have hres := buildFrom_linesOK rest (advance st (lineText line)).1 _ (pos + line.length)
      (endLine_pre hinv' (by simp)) (endLine_linesOK hbl')
    simp only [List.map_cons, List.sum_cons] at hres ⊢
    rwa [Nat.add_assoc] at hres

private theorem closeAll_linesOK : ∀ (pos : Nat) (bl : Bld),
    PreInv pos bl → BldLinesOK pos bl → TreeLinesOK bl.closeAll.out := by
  intro pos bl hpre hbl
  induction bl using Bld.closeAll.induct with
  | case1 bl hb =>
    rw [Bld.closeAll]
    simp only [hb, dite_true]
    exact hbl.1
  | case2 bl hb ih =>
    rw [Bld.closeAll]
    simp only [hb, dite_false]
    have hi := close_inv (hpre.inv ⟨pos, pos, []⟩ rfl (Nat.le_refl _))
    have hpre' : PreInv pos bl.closeTop :=
      ⟨hi.stack, fun n hn => by
        obtain ⟨hk, _, _⟩ := hi.nodes n hn
        have hs : n.stop = pos := hi.phase n hn
        exact ⟨by simpa [frontier, hs] using hk, hs⟩⟩
    have hbl' : BldLinesOK pos bl.closeTop :=
      bldLinesOK_closeTop hbl (fun n hn_h => by
        have hm := List.mem_of_mem_head? hn_h
        obtain ⟨⟨hl, _, hk⟩, hst⟩ := hpre.2 n hm
        refine ⟨hl, by omega, fun lines hkind l hlm => ?_⟩
        unfold KindOK at hk; rw [hkind] at hk
        exact (LinesOK.mem hk.2.1 hlm).2.1)
    exact ih hpre' hbl'

theorem buildAt_fits (pos : Nat) (lines : List (List Char)) :
    Fits 0 (pos + (lines.map List.length).sum) (buildAt pos lines) := by
  have h0 : PreInv pos ⟨[], []⟩ := ⟨.nil, fun _ h => by simp at h⟩
  exact closeAll_fits _ _ (buildFrom_pre line_shape lines State.init ⟨[], []⟩ pos h0)

theorem buildAt_treeLinesOK (pos : Nat) (lines : List (List Char)) :
    TreeLinesOK (buildAt pos lines) := by
  have h0 : PreInv pos ⟨[], []⟩ := ⟨.nil, fun _ h => by simp at h⟩
  have hb0 : BldLinesOK pos ⟨[], []⟩ := ⟨trivial, fun _ h => by simp at h⟩
  have ⟨hpre, hbl⟩ := buildFrom_linesOK lines State.init ⟨[], []⟩ pos h0 hb0
  exact closeAll_linesOK _ _ hpre hbl

theorem build_treeLinesOK (lines : List (List Char)) : TreeLinesOK (build lines) :=
  buildAt_treeLinesOK 0 lines

theorem wfFlat_buildFlat_proof (lines : List (List Char)) : WfFlat (buildFlat lines) :=
  wfFlat_ofTree_proof (build_fits lines) (build_treeLinesOK lines)

theorem wfFlat_buildFlatAt (pos : Nat) (lines : List (List Char)) : WfFlat (buildFlatAt pos lines) :=
  wfFlat_ofTree_proof (buildAt_fits pos lines) (buildAt_treeLinesOK pos lines)

end AnthologyParse.Model
