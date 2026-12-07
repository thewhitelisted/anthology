import StrataParse.T2bState

namespace StrataParse.Model

def kindTag : Kind → Tag
  | .quote => .quote
  | .list o => .list o
  | .item _ => .item
  | .para _ => .para
  | .fence _ => .fence
  | .indented _ _ _ => .indented
  | .math c _ => .math c
  | .html => .html

def ContainersAtFrom (lines : List (List Char)) (p : Nat) (ts : List Tree) : Prop :=
  ∀ q ∈ forestDepths p ts, isContainer q.1.tag = true → ContainerRule lines q.1 q.2

theorem forestDepths_append (p : Nat) : ∀ (xs ys : List Tree),
    forestDepths p (xs ++ ys) = forestDepths p xs ++ forestDepths p ys
  | [], _ => rfl
  | x :: xs, ys => by simp only [List.cons_append, forestDepths, forestDepths_append p xs ys, List.append_assoc]

theorem containersAtFrom_nil (lines : List (List Char)) (p : Nat) :
    ContainersAtFrom lines p [] := by
  intro q hq; simp [forestDepths] at hq

theorem containersAtFrom_append (lines : List (List Char)) (p : Nat) (xs ys : List Tree) :
    ContainersAtFrom lines p (xs ++ ys) ↔ ContainersAtFrom lines p xs ∧ ContainersAtFrom lines p ys := by
  unfold ContainersAtFrom
  rw [forestDepths_append]
  constructor
  · intro h
    exact ⟨fun q hq => h q (List.mem_append_left _ hq), fun q hq => h q (List.mem_append_right _ hq)⟩
  · intro ⟨h1, h2⟩ q hq
    rcases List.mem_append.mp hq with hq1 | hq2
    · exact h1 q hq1
    · exact h2 q hq2

theorem containersAtFrom_singleton (lines : List (List Char)) (p : Nat) (t : Tree) :
    ContainersAtFrom lines p [t] ↔
      (isContainer t.tag = true → ContainerRule lines t p) ∧ ContainersAtFrom lines (p + 1) t.children := by
  cases t with
  | mk tg s e cs ls =>
    unfold ContainersAtFrom
    simp only [forestDepths, Tree.depths, List.append_nil, List.mem_cons]
    constructor
    · intro h
      exact ⟨fun hc => h _ (Or.inl rfl) hc, fun q hq hc => h q (Or.inr hq) hc⟩
    · intro ⟨h1, h2⟩ q hq hc
      rcases hq with rfl | hq
      · exact h1 hc
      · exact h2 q hq hc

def effStop (ns : List Node) : Nat := ns.foldl (fun acc u => max acc (nodeEffStop u)) 0

theorem effStop_nil : effStop [] = 0 := rfl

theorem effStop_cons (u : Node) (ns : List Node) :
    effStop (u :: ns) = max (nodeEffStop u) (effStop ns) := by
  suffices ∀ (acc : Nat) (ms : List Node),
      ms.foldl (fun a x => max a (nodeEffStop x)) acc = max acc (ms.foldl (fun a x => max a (nodeEffStop x)) 0) by
    unfold effStop
    simp only [List.foldl_cons, Nat.zero_max]
    exact this (nodeEffStop u) ns
  intro acc ms
  induction ms generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_max]
    rw [ih (max acc (nodeEffStop x)), ih (nodeEffStop x), Nat.max_assoc]

theorem effStop_append (xs ys : List Node) :
    effStop (xs ++ ys) = max (effStop xs) (effStop ys) := by
  induction xs with
  | nil => simp [effStop_nil]
  | cons x xs ih => simp [effStop_cons, ih, Nat.max_assoc]

theorem nodeEffStop_le_effStop {u : Node} {ns : List Node} (h : u ∈ ns) :
    nodeEffStop u ≤ effStop ns := by
  induction ns with
  | nil => simp at h
  | cons x xs ih =>
    rw [effStop_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

theorem effStop_le_of_all {ns : List Node} {M : Nat} (h : ∀ u ∈ ns, nodeEffStop u ≤ M) :
    effStop ns ≤ M := by
  induction ns with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [effStop_cons]
    exact Nat.max_le.mpr ⟨h x (List.mem_cons_self ..), ih (fun u hu => h u (List.mem_cons_of_mem _ hu))⟩

theorem nodeEffStop_attach (n : Node) (t : Tree) (hc : isContainerKind n.kind = true)
    (hmono : (n.children.getLast?.map Tree.stop).getD 0 ≤ t.stop) :
    nodeEffStop { n with children := n.children ++ [t] } = max (nodeEffStop n) t.stop := by
  have hgl : (n.children ++ [t]).getLast? = some t := by simp
  cases hk : n.kind with
  | quote =>
    simp only [nodeEffStop, hk, hgl, Option.map_some, Option.getD_some]
    omega
  | list o =>
    simp only [nodeEffStop, hk, hgl, Option.map_some, Option.getD_some]
    omega
  | item last =>
    simp only [nodeEffStop, hk, hgl, Option.map_some, Option.getD_some]
    cases hcl : n.children.getLast? with
    | none => simp [hcl] at hmono ⊢
    | some prev => simp [hcl] at hmono ⊢; omega
  | _ => simp [isContainerKind, hk] at hc

theorem nodeEffStop_bumpItem (s : Nat) (n : Node) :
    nodeEffStop (bumpItem s n) = match n.kind with
      | .item _ => max (nodeEffStop n) s
      | _ => nodeEffStop n := by
  unfold bumpItem
  cases hk : n.kind with
  | item last =>
    simp only [nodeEffStop, hk]
    cases n.children.getLast? <;> simp <;> omega
  | _ => simp [nodeEffStop, hk]

theorem nodeEffStop_endLine_nonquote (le : Nat) (n : Node)
    (hnq : n.kind ≠ .quote) (hnf : ∀ ls, n.kind ≠ .fence ls)
    (hnm : ∀ c ls, n.kind ≠ .math c ls) (hnh : n.kind ≠ .html) :
    nodeEffStop { n with stop := le } = nodeEffStop n := by
  cases hk : n.kind with
  | quote => exact absurd hk hnq
  | fence ls => exact absurd hk (hnf ls)
  | math c ls => exact absurd hk (hnm c ls)
  | html => exact absurd hk hnh
  | list _ => simp only [nodeEffStop, hk]
  | item _ => simp only [nodeEffStop, hk]
  | para _ => simp only [nodeEffStop, hk]
  | indented _ _ _ => simp only [nodeEffStop, hk]

def isActiveEvent (b : List Char) : Event → Bool
  | .close => false
  | .blank => false
  | .code p q _ _ => !((b.drop p).take (q - p)).all isSpace
  | _ => true

theorem isActiveEvent_of_close (b : List Char) (es : List Event) (h : ∀ e ∈ es, e = .close) :
    ∀ e ∈ es, isActiveEvent b e = false := by
  intro e he; rw [h e he]; rfl

theorem nsGo_nonspace : ∀ (s : List Char) (p col : Nat),
    (nsGo s p col).1 < p + s.length →
    ∃ ch, s[(nsGo s p col).1 - p]? = some ch ∧ isSpace ch = false
  | [], p, col, h => by simp [nsGo] at h
  | ch :: r, p, col, h => by
    by_cases hsp : ch = ' '
    · subst hsp
      have hge := nsGo_ge r (p + 1) (col + 1)
      have h' : (nsGo r (p + 1) (col + 1)).1 < p + 1 + r.length := by simp only [nsGo, List.length_cons] at h; omega
      obtain ⟨c', hget, hnsp⟩ := nsGo_nonspace r (p + 1) (col + 1) h'
      refine ⟨c', ?_, hnsp⟩
      simp only [nsGo]
      have hsub : (nsGo r (p + 1) (col + 1)).1 - p = ((nsGo r (p + 1) (col + 1)).1 - (p + 1)) + 1 := by omega
      rw [hsub]; exact hget
    · by_cases htb : ch = '\t'
      · subst htb
        have hge := nsGo_ge r (p + 1) (col + 4 - col % 4)
        have h' : (nsGo r (p + 1) (col + 4 - col % 4)).1 < p + 1 + r.length := by simp only [nsGo, List.length_cons] at h; omega
        obtain ⟨c', hget, hnsp⟩ := nsGo_nonspace r (p + 1) (col + 4 - col % 4) h'
        refine ⟨c', ?_, hnsp⟩
        simp only [nsGo]
        have hsub : (nsGo r (p + 1) (col + 4 - col % 4)).1 - p = ((nsGo r (p + 1) (col + 4 - col % 4)).1 - (p + 1)) + 1 := by omega
        rw [hsub]; exact hget
      · have hns : nsGo (ch :: r) p col = (p, col) := by
          unfold nsGo; split
          · rename_i heq; injection heq with h1; exact absurd h1 hsp
          · rename_i heq; injection heq with h1; exact absurd h1 htb
          · rfl
        rw [hns]
        refine ⟨ch, by simp, ?_⟩
        unfold isSpace; simp [hsp, htb]

theorem nonspace_char_not_space (b : List Char) (c : Cur) (hpt : PT b c) (hnb : blankAt b c = false) :
    ∃ ch, b[(nonspace b c).1]? = some ch ∧ isSpace ch = false := by
  have hle := nonspace_le b c hpt.2
  have hne : (nonspace b c).1 ≠ b.length := by
    unfold blankAt at hnb; simpa [beq_iff_eq] using hnb
  have hlt : (nonspace b c).1 < b.length := by omega
  unfold nonspace at hlt ⊢
  have hge := nsGo_ge (b.drop c.pos) c.pos c.col
  have hcp := hpt.2
  obtain ⟨ch, hget, hnsp⟩ := nsGo_nonspace (b.drop c.pos) c.pos c.col (by simp; omega)
  rw [List.getElem?_drop] at hget
  have heq : c.pos + ((nsGo (b.drop c.pos) c.pos c.col).1 - c.pos) =
      (nsGo (b.drop c.pos) c.pos c.col).1 := by omega
  rw [heq] at hget
  exact ⟨ch, hget, hnsp⟩

theorem advCols_preserves_nonblank (b : List Char) (n : Nat) (c : Cur)
    (hpt : PT b c) (hle : n ≤ indentOf b c) (hnb : blankAt b c = false) :
    ((b.drop (advCols b n c).start).all isSpace) = false := by
  have hst := advCols_start_le b n c hpt hle
  obtain ⟨ch, hget, hnsp⟩ := nonspace_char_not_space b c hpt hnb
  have hlt : (nonspace b c).1 < b.length := (List.getElem?_eq_some_iff.mp hget).1
  have hmem : ch ∈ b.drop (advCols b n c).start := by
    have hget' : (b.drop (advCols b n c).start)[(nonspace b c).1 - (advCols b n c).start]? = some ch := by
      rw [List.getElem?_drop]
      have : (advCols b n c).start + ((nonspace b c).1 - (advCols b n c).start) = (nonspace b c).1 := by omega
      rw [this]; exact hget
    exact List.mem_of_getElem? hget'
  cases hall : (b.drop (advCols b n c).start).all isSpace
  · rfl
  · exfalso
    rw [List.all_eq_true] at hall
    rw [hall ch hmem] at hnsp; exact Bool.noConfusion hnsp

theorem advCols_preserves_blankAt_false (b : List Char) (n : Nat) (c : Cur)
    (hpt : PT b c) (hle : n ≤ indentOf b c) (hnb : blankAt b c = false) :
    blankAt b (advCols b n c) = false := by
  have hst := advCols_start_le b n c hpt hle
  have hpos : (advCols b n c).pos ≤ (advCols b n c).start := by unfold Cur.start; split <;> omega
  have hpt' := pt_advCols b n c hpt
  have hnb' := advCols_preserves_nonblank b n c hpt hle hnb
  cases hb' : blankAt b (advCols b n c)
  · rfl
  · exfalso
    rw [blankAt_iff_drop_all b _ hpt'.2] at hb'
    rw [List.all_eq_true] at hb'
    have hall : (b.drop (advCols b n c).start).all isSpace = true := by
      rw [List.all_eq_true]
      intro ch hmem
      have hsub : b.drop (advCols b n c).start = (b.drop (advCols b n c).pos).drop ((advCols b n c).start - (advCols b n c).pos) := by
        rw [List.drop_drop]; congr 1; omega
      rw [hsub] at hmem
      exact hb' ch (List.mem_of_mem_drop hmem)
    rw [hall] at hnb'; exact Bool.noConfusion hnb'

theorem matchContainers_no_quote_nonblank (b : List Char) :
    ∀ (cs : List Container) (c : Cur) (m : Nat),
    PT b c → blankAt b c = false →
    (∀ q < (matchContainers b cs c m).2 - m, cs[q]? ≠ some .quote) →
    blankAt b (matchContainers b cs c m).1 = false
  | [], _, _, _, hnb, _ => hnb
  | .quote :: rest, c, m, _, hnb, hnq => by
    unfold matchContainers at hnq ⊢; dsimp only at hnq ⊢
    split
    · rename_i hcond
      exfalso
      simp only [hcond, ↓reduceIte] at hnq
      have hge := matchContainers_ge b rest
        (if peekSpace b (advBytes (toNonspace b c) 1) then advCols b 1 (advBytes (toNonspace b c) 1)
         else advBytes (toNonspace b c) 1) (m + 1)
      exact hnq 0 (by omega) rfl
    · exact hnb
  | .list _ :: rest, c, m, hpt, hnb, hnq => by
    unfold matchContainers at hnq ⊢
    exact matchContainers_no_quote_nonblank b rest c (m + 1) hpt hnb (fun q hq => hnq (q + 1) (by omega))
  | .item w e :: rest, c, m, hpt, hnb, hnq => by
    unfold matchContainers at hnq ⊢
    have h1 : (e && blankAt b c) = false := by simp [hnb]
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hnq ⊢
    by_cases h2 : w ≤ indentOf b c
    · simp only [h2, ↓reduceIte] at hnq ⊢
      exact matchContainers_no_quote_nonblank b rest (advCols b w c) (m + 1)
        (pt_advCols b w c hpt) (advCols_preserves_blankAt_false b w c hpt h2 hnb)
        (fun q hq => hnq (q + 1) (by omega))
    · simp only [h2, ↓reduceIte] at hnq ⊢
      have h3 : (blankAt b c && !e) = false := by simp [hnb]
      simp only [h3, Bool.false_eq_true, ↓reduceIte]
      exact hnb

theorem matchContainers_blank_no_quote (b : List Char) :
    ∀ (cs : List Container) (c : Cur) (m : Nat),
    c.pos ≤ b.length → blankAt b c = true →
    blankAt b (matchContainers b cs c m).1 = true ∧
    ∀ q < (matchContainers b cs c m).2 - m, cs[q]? ≠ some .quote
  | [], _, _, _, hb => ⟨hb, fun _ h => by simp [matchContainers] at h⟩
  | .quote :: rest, c, m, hc, hb => by
    have hnq : (decide (indentOf b c ≤ 3) && b[(nonspace b c).1]? == some '>') = false := by
      have hns : (nonspace b c).1 = b.length := by unfold blankAt at hb; simpa [beq_iff_eq] using hb
      rw [hns]; simp
    unfold matchContainers; dsimp only; simp only [hnq, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hb, fun _ h => by omega⟩
  | .list _ :: rest, c, m, hc, hb => by
    unfold matchContainers
    have ih := matchContainers_blank_no_quote b rest c (m + 1) hc hb
    refine ⟨ih.1, fun q hq => ?_⟩
    cases q with
    | zero => simp
    | succ q => exact ih.2 q (by omega)
  | .item w e :: rest, c, m, hc, hb => by
    unfold matchContainers
    split
    · exact ⟨hb, fun _ h => by omega⟩
    · split
      · have hle := advCols_pos_le b w c hc
        have hb' := blankAt_of_drop_blank b c hc hb (advCols b w c) (advCols_ge b w c) hle
        have ih := matchContainers_blank_no_quote b rest (advCols b w c) (m + 1) hle hb'
        refine ⟨ih.1, fun q hq => ?_⟩
        cases q with
        | zero => simp
        | succ q => exact ih.2 q (by omega)
      · split
        · have hle := nonspace_le b c hc
          have hb' := blankAt_of_drop_blank b c hc hb (toNonspace b c) (nonspace_ge b c) hle
          have ih := matchContainers_blank_no_quote b rest (toNonspace b c) (m + 1) hle hb'
          refine ⟨ih.1, fun q hq => ?_⟩
          cases q with
          | zero => simp
          | succ q => exact ih.2 q (by omega)
        · exact ⟨hb, fun _ h => by omega⟩

def isPushPosLt (b : List Char) : Event → Prop
  | .quote p => p < b.length
  | .list p _ => p < b.length
  | .item p _ _ => p < b.length
  | _ => True

def ListFollowedByItem : List Event → Prop
  | [] => True
  | .list _ _ :: .item _ _ _ :: rest => ListFollowedByItem rest
  | .list _ _ :: _ => False
  | _ :: rest => ListFollowedByItem rest

inductive LeafOpen (b : List Char) : List Event → Prop where
  | nil : LeafOpen b []
  | para (p q : Nat) : p < b.length → LeafOpen b [.para p q]
  | indented (p q lo : Nat) : p < b.length → LeafOpen b [.indented p q lo]
  | atx (p lv s e : Nat) : p < b.length → LeafOpen b [.atx p lv s e]
  | rule (p : Nat) : p < b.length → LeafOpen b [.rule p]
  | fence (p : Nat) (info : Option (Nat × Nat)) : p < b.length → LeafOpen b [.fence p info]
  | mathOpen (p p2 q lo : Nat) : p < b.length → LeafOpen b [.math p, .mathLine p2 q lo]
  | mathClosed (p p2 q lo e : Nat) : p < b.length → LeafOpen b [.math p, .mathLine p2 q lo, .mathEnd e]
  | htmlOpen (p : Nat) : p < b.length → LeafOpen b [.html p]
  | htmlClosed (p : Nat) : p < b.length → LeafOpen b [.html p, .htmlEnd]

inductive LeafCont (b : List Char) : List Event → Prop where
  | nil : LeafCont b []
  | blank : LeafCont b [.blank]
  | code (p q lo : Nat) (sh : Bool) : LeafCont b [.code p q lo sh]
  | paraLine (p q : Nat) : LeafCont b [.paraLine p q]
  | setext (lv : Nat) : LeafCont b [.setext lv]
  | fenceEnd : LeafCont b [.fenceEnd]
  | htmlEnd : LeafCont b [.htmlEnd]
  | mathLine (p q lo : Nat) : LeafCont b [.mathLine p q lo]
  | mathEnd (p q lo e : Nat) : LeafCont b [.mathLine p q lo, .mathEnd e]

theorem leafOpen_countP_isPush {b : List Char} {es : List Event} (h : LeafOpen b es) :
    es.countP isPush = 0 := by
  cases h <;> rfl

theorem leafCont_countP_isPush {b : List Char} {es : List Event} (h : LeafCont b es) :
    es.countP isPush = 0 := by
  cases h <;> rfl

theorem pushes_countP_isPush (es : List Event) (h : ∀ e ∈ es, isPush e = true) :
    es.countP isPush = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp [h e List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem closeEvents_len_le (l : Line) (hlok : LOK l) :
    l.closeEvents.length ≤ (if l.state.leaf == .none then 0 else 1) + l.state.containers.length := by
  unfold Line.closeEvents
  split
  · rename_i hu
    have hml := hlok.1 hu
    simp only [List.length_append, List.length_replicate]
    split <;> simp <;> omega
  · simp

private theorem roomEvents_len_le (l : Line) (item : Option ListKind) (hlok : LOK l) :
    (l.roomEvents item).length ≤ (if l.state.leaf == .none then 0 else 1) + l.state.containers.length := by
  unfold Line.roomEvents Line.closeEvents Line.closeUnmatched
  by_cases hu : l.unmatched = true
  · have hml := hlok.1 hu
    simp only [hu, ↓reduceIte, List.length_append, List.length_replicate]
    cases hgl : (l.state.containers.take l.matched).getLast? with
    | none => split <;> simp <;> omega
    | some c =>
      cases c with
      | list k =>
        have hpos : 1 ≤ (l.state.containers.take l.matched).length := by
          cases ht : l.state.containers.take l.matched with
          | nil => rw [ht] at hgl; simp at hgl
          | cons _ _ => simp
        rw [List.length_take] at hpos
        by_cases hne : (some k != item) = true
        · simp only [hne, ↓reduceIte, List.length_singleton]
          split <;> simp <;> omega
        · simp only [hne, Bool.false_eq_true, ↓reduceIte, List.length_nil]
          split <;> simp <;> omega
      | _ => split <;> simp <;> omega
  · simp only [hu, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    cases hgl : l.state.containers.getLast? with
    | none => simp
    | some c =>
      cases c with
      | list k =>
        have hpos : 1 ≤ l.state.containers.length := by
          cases hc : l.state.containers with
          | nil => rw [hc] at hgl; simp at hgl
          | cons _ _ => simp
        by_cases hne : (some k != item) = true
        · simp only [hne, ↓reduceIte, List.length_singleton]; omega
        · simp only [hne, Bool.false_eq_true, ↓reduceIte, List.length_nil]; omega
      | _ => simp

private theorem closeEvents_ne_nil_of_leaf (l : Line) (hu : l.unmatched = true) (hl : l.state.leaf ≠ .none) :
    l.closeEvents ≠ [] := by
  unfold Line.closeEvents
  have hne : (l.state.leaf == .none) = false := by simpa using hl
  simp [hu, hne]

private theorem roomEvents_ne_nil_of_leaf (l : Line) (item : Option ListKind) (hu : l.unmatched = true)
    (hl : l.state.leaf ≠ .none) : l.roomEvents item ≠ [] := by
  unfold Line.roomEvents
  intro h
  exact closeEvents_ne_nil_of_leaf l hu hl (List.append_eq_nil_iff.mp h).1

private theorem nonspace_lt_of_not_blank (b : List Char) (c : Cur) (hpt : PT b c) (hnb : blankAt b c = false) :
    (nonspace b c).1 < b.length := by
  have hle := nonspace_le b c hpt.2
  have hne : (nonspace b c).1 ≠ b.length := by unfold blankAt at hnb; simpa [beq_iff_eq] using hnb
  omega

private theorem atx_pos_lt (b : List Char) (at_ lv s e : Nat) (h : atx b at_ = some (lv, s, e)) :
    at_ < b.length := by
  unfold atx at h
  generalize hr : runOf (b.drop at_) '#' = r at h
  by_cases hlt : at_ < b.length
  · exact hlt
  · exfalso
    rw [List.drop_eq_nil_of_le (by omega)] at hr
    simp [runOf] at hr
    rw [← hr] at h
    simp at h

private theorem openFence_pos_lt (b : List Char) (at_ : Nat) (ch : Char) (n : Nat) (info : Option (Nat × Nat))
    (h : openFence b at_ = some (ch, n, info)) : at_ < b.length := by
  unfold openFence at h
  cases hg : b[at_]? with
  | none => rw [hg] at h; simp at h
  | some _ => exact (List.getElem?_eq_some_iff.mp hg).1

private theorem mathOpen_pos_lt (b : List Char) (at_ : Nat) (m : MathOpen) (h : mathOpen b at_ = some m) :
    at_ < b.length := by
  unfold mathOpen at h
  by_cases hlt : at_ < b.length
  · exact hlt
  · exfalso
    rw [List.drop_eq_nil_of_le (by omega)] at h
    simp [runOf] at h

private theorem htmlStartAt_pos_lt (b : List Char) (at_ : Nat) (i : Bool) (h : Html)
    (hs : htmlStartAt b at_ i = some h) : at_ < b.length := by
  unfold htmlStartAt at hs
  cases hg : b[at_]? with
  | none => rw [hg] at hs; simp at hs
  | some _ => exact (List.getElem?_eq_some_iff.mp hg).1

private theorem isThematic_pos_lt (b : List Char) (at_ : Nat) (h : isThematic (b.drop at_) = true) :
    at_ < b.length := by
  by_cases hlt : at_ < b.length
  · exact hlt
  · exfalso
    rw [List.drop_eq_nil_of_le (by omega)] at h
    simp [isThematic] at h

private theorem listMarker_pos_lt (b : List Char) (c : Cur) (pt : Bool) (m : Marker)
    (h : listMarker b c pt = some m) : c.pos < b.length :=
  (listMarker_cursor_gt b c pt m h).2

def OpenBlocksSpec (b : List Char) (lc : Bool) (l : Line) (c : Cur) (pt op : Bool) (r : State × List Event) : Prop :=
  (op = false ∧ blankAt b c = false ∧ r.1.containers = l.state.containers ∧
    (((lc = true ∨ pt = true) ∧ ∃ p q, r.2 = [.paraLine p q]) ∨ (pt = true ∧ l.state.leaf.isPara = true ∧ ∃ lv, r.2 = [.setext lv]))) ∨
  (∃ closes pushes leafEvs,
    r.2 = closes ++ pushes ++ leafEvs ∧
    (∀ e ∈ closes, e = .close) ∧
    (op = true → closes = []) ∧
    (l.unmatched = true → l.state.leaf ≠ .none → closes ≠ []) ∧
    closes.length ≤ (if l.state.leaf == .none then 0 else 1) + l.state.containers.length ∧
    (∀ e ∈ pushes, isPush e = true ∧ isPushPosLt b e) ∧
    ListFollowedByItem pushes ∧
    LeafOpen b leafEvs ∧
    (blankAt b c = true → pushes = [] ∧ leafEvs = []) ∧
    (blankAt b c = false → ∃ e ∈ pushes ++ leafEvs, isActiveEvent b e = true))

theorem openBlocks_split (b : List Char) (lc : Bool) (l : Line) (c : Cur)
    (ml pt op : Bool) (hpt : PT b c) (hlok : LOK l)
    (hop_ok : op = true → l.unmatched = false ∧ LastQI l.state.containers ∧ pt = false) :
    OpenBlocksSpec b lc l c pt op (openBlocks b lc l c ml pt op) := by
  have hfin :
      let at_ := (nonspace b c).1
      let blank := at_ == b.length
      let r : State × List Event :=
        if !op && lc && !blank then ((l.setLeaf (l.state.leaf.feed (b.drop at_))).state, [.paraLine at_ b.length])
        else if pt && !blank then ((l.setLeaf (l.state.leaf.feed (b.drop at_))).state, [.paraLine at_ b.length])
        else
          let pre := l.closeEvents
          let l1 := l.closeUnmatched
          if blank then (l1.state, pre)
          else (((l1.makeRoom none).setLeaf (.para (Defs.start.feed (b.drop at_)))).state,
            pre ++ l1.roomEvents none ++ [.para at_ b.length])
      OpenBlocksSpec b lc l c pt op r := by
    dsimp only
    by_cases h1 : (!op && lc && !((nonspace b c).1 == b.length)) = true
    · simp only [h1, ↓reduceIte]
      have hopf : op = false := by revert h1; cases op <;> simp
      have hlc_t : lc = true := by revert h1; cases lc <;> simp
      have hnb : blankAt b c = false := by
        unfold blankAt; revert h1; cases ((nonspace b c).1 == b.length) <;> simp
      exact Or.inl ⟨hopf, hnb, rfl, Or.inl ⟨Or.inl hlc_t, _, _, rfl⟩⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (pt && !((nonspace b c).1 == b.length)) = true
      · simp only [h2, ↓reduceIte]
        have hpt_t : pt = true := by revert h2; cases pt <;> simp
        have hopf : op = false := by
          cases hop : op
          · rfl
          · have := (hop_ok hop).2.2; rw [hpt_t] at this; exact Bool.noConfusion this
        have hnb : blankAt b c = false := by
          unfold blankAt; revert h2; cases ((nonspace b c).1 == b.length) <;> simp
        exact Or.inl ⟨hopf, hnb, rfl, Or.inl ⟨Or.inr hpt_t, _, _, rfl⟩⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases hbl : ((nonspace b c).1 == b.length) = true
        · simp only [hbl, ↓reduceIte]
          have hb_true : blankAt b c = true := hbl
          right
          refine ⟨l.closeEvents, [], [], by simp, closeEvents_close l,
            fun hop => closeEvents_nil l (hop_ok hop).1,
            fun hu hl => closeEvents_ne_nil_of_leaf l hu hl,
            closeEvents_len_le l hlok,
            fun _ h => by simp at h, trivial, .nil,
            fun _ => ⟨rfl, rfl⟩,
            fun hnb => by rw [hb_true] at hnb; exact Bool.noConfusion hnb⟩
        · simp only [hbl, Bool.false_eq_true, ↓reduceIte]
          have hnb : blankAt b c = false := by unfold blankAt; cases h : ((nonspace b c).1 == b.length) <;> simp_all
          have hlt : (nonspace b c).1 < b.length := nonspace_lt_of_not_blank b c hpt hnb
          have hcl_eq : l.closeEvents ++ l.closeUnmatched.roomEvents none = l.roomEvents none := by
            unfold Line.roomEvents; simp only [Line.closeUnmatched]
            by_cases hu : l.unmatched = true
            · simp [hu, Line.closeEvents]
            · simp [hu, Line.closeEvents]
          right
          refine ⟨l.roomEvents none, [], [.para (nonspace b c).1 b.length],
            by rw [← hcl_eq]; simp,
            roomEvents_close l none,
            fun hop => roomEvents_nil l (hop_ok hop).1 (hop_ok hop).2.1 none,
            fun hu hl => roomEvents_ne_nil_of_leaf l none hu hl,
            roomEvents_len_le l none hlok,
            fun _ h => by simp at h, trivial, .para _ _ hlt,
            fun hb => by rw [hb] at hnb; exact Bool.noConfusion hnb,
            fun _ => ⟨.para (nonspace b c).1 b.length, List.mem_cons_self, rfl⟩⟩
  unfold openBlocks
  dsimp only
  split
  · rename_i hind
    split
    · rename_i hcond
      have hnb : blankAt b c = false := by
        unfold blankAt; revert hcond; cases ((nonspace b c).1 == b.length) <;> simp
      have hlt : (advCols b 4 c).start < b.length :=
        Nat.lt_of_le_of_lt (advCols_start_le b 4 c hpt hind) (nonspace_lt_of_not_blank b c hpt hnb)
      right
      refine ⟨l.roomEvents none, [], [.indented (advCols b 4 c).start b.length (advCols b 4 c).leftover],
        by simp, roomEvents_close l none,
        fun hop => roomEvents_nil l (hop_ok hop).1 (hop_ok hop).2.1 none,
        fun hu hl => roomEvents_ne_nil_of_leaf l none hu hl,
        roomEvents_len_le l none hlok,
        fun _ h => by simp at h, trivial, .indented _ _ _ hlt,
        fun hb => by rw [hb] at hnb; exact Bool.noConfusion hnb,
        fun _ => ⟨_, List.mem_cons_self, rfl⟩⟩
    · exact hfin
  · split
    · rename_i hq
      have hlt : (nonspace b c).1 < b.length := lt_length_of_drop_head hq
      have hnb : blankAt b c = false := by unfold blankAt; exact beq_false_of_ne (by omega)
      have ⟨hpt_q, _⟩ := pt_quoteCursor b c hq
      have hlok_q : LOK ((l.makeRoom none).push .quote) :=
        lok_push _ .quote (lok_makeRoom l none hlok) (makeRoom_unmatched l none)
      have hrec := openBlocks_split b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true
        hpt_q hlok_q (fun _ => ⟨makeRoom_unmatched l none, by simp [Line.push, LastQI], rfl⟩)
      rcases hrec with ⟨hf, _⟩ | ⟨cl, ps, lf, heq, _, hcl0, _, _, hps, hlbi, hlf, _, _⟩
      · simp at hf
      · have hcl_nil : cl = [] := hcl0 rfl
        rw [hcl_nil, List.nil_append] at heq
        right
        refine ⟨l.roomEvents none, .quote (nonspace b c).1 :: ps, lf,
          by simp [heq], roomEvents_close l none,
          fun hop => roomEvents_nil l (hop_ok hop).1 (hop_ok hop).2.1 none,
          fun hu hl => roomEvents_ne_nil_of_leaf l none hu hl,
          roomEvents_len_le l none hlok,
          fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨rfl, hlt⟩
            · exact hps e he',
          hlbi, hlf,
          fun hb => by rw [hb] at hnb; exact Bool.noConfusion hnb,
          fun _ => ⟨.quote (nonspace b c).1, List.mem_cons_self, rfl⟩⟩
    · split
      · rename_i lv st en hatx
        have hlt := atx_pos_lt b _ lv st en hatx
        have hnb : blankAt b c = false := by unfold blankAt; exact beq_false_of_ne (by omega)
        right
        refine ⟨l.roomEvents none, [], [.atx (nonspace b c).1 lv st en],
          by simp, roomEvents_close l none,
          fun hop => roomEvents_nil l (hop_ok hop).1 (hop_ok hop).2.1 none,
          fun hu hl => roomEvents_ne_nil_of_leaf l none hu hl,
          roomEvents_len_le l none hlok,
          fun _ h => by simp at h, trivial, .atx _ _ _ _ hlt,
          fun hb => by rw [hb] at hnb; exact Bool.noConfusion hnb,
          fun _ => ⟨_, List.mem_cons_self, rfl⟩⟩
      · split
        · rename_i ch n info hfen
          have hlt := openFence_pos_lt b _ ch n info hfen
          have hnb : blankAt b c = false := by unfold blankAt; exact beq_false_of_ne (by omega)
          right
          refine ⟨l.roomEvents none, [], [.fence (nonspace b c).1 info],
            by simp, roomEvents_close l none,
            fun hop => roomEvents_nil l (hop_ok hop).1 (hop_ok hop).2.1 none,
            fun hu hl => roomEvents_ne_nil_of_leaf l none hu hl,
            roomEvents_len_le l none hlok,
            fun _ h => by simp at h, trivial, .fence _ _ hlt,
            fun hb => by rw [hb] at hnb; exact Bool.noConfusion hnb,
            fun _ => ⟨_, List.mem_cons_self, rfl⟩⟩
        · split
          · rename_i hm
            have hlt := mathOpen_pos_lt b _ .closed hm
            have hnb : blankAt b c = false := by unfold blankAt; exact beq_false_of_ne (by omega)
            right
            refine ⟨l.roomEvents none, [],
              [.math (nonspace b c).1, .mathLine ((nonspace b c).1 + 2) (mathCloseAt b (nonspace b c).1) 0,
               .mathEnd (mathCloseAt b (nonspace b c).1)],
              by simp, roomEvents_close l none,
              fun hop => roomEvents_nil l (hop_ok hop).1 (hop_ok hop).2.1 none,
              fun hu hl => roomEvents_ne_nil_of_leaf l none hu hl,
              roomEvents_len_le l none hlok,
              fun _ h => by simp at h, trivial, .mathClosed _ _ _ _ _ hlt,
              fun hb => by rw [hb] at hnb; exact Bool.noConfusion hnb,
              fun _ => ⟨_, List.mem_cons_self, rfl⟩⟩
          · rename_i hm
            have hlt := mathOpen_pos_lt b _ .openBlock hm
            have hnb : blankAt b c = false := by unfold blankAt; exact beq_false_of_ne (by omega)
            right
            refine ⟨l.roomEvents none, [],
              [.math (nonspace b c).1, .mathLine ((nonspace b c).1 + 2) b.length 0],
              by simp, roomEvents_close l none,
              fun hop => roomEvents_nil l (hop_ok hop).1 (hop_ok hop).2.1 none,
              fun hu hl => roomEvents_ne_nil_of_leaf l none hu hl,
              roomEvents_len_le l none hlok,
              fun _ h => by simp at h, trivial, .mathOpen _ _ _ _ hlt,
              fun hb => by rw [hb] at hnb; exact Bool.noConfusion hnb,
              fun _ => ⟨_, List.mem_cons_self, rfl⟩⟩
          · split
            · rename_i h hht
              have hlt := htmlStartAt_pos_lt b _ (!ml) h hht
              have hnb : blankAt b c = false := by unfold blankAt; exact beq_false_of_ne (by omega)
              split
              · right
                refine ⟨l.roomEvents none, [], [.html (nonspace b c).1, .htmlEnd],
                  by simp, roomEvents_close l none,
                  fun hop => roomEvents_nil l (hop_ok hop).1 (hop_ok hop).2.1 none,
                  fun hu hl => roomEvents_ne_nil_of_leaf l none hu hl,
                  roomEvents_len_le l none hlok,
                  fun _ h => by simp at h, trivial, .htmlClosed _ hlt,
                  fun hb => by rw [hb] at hnb; exact Bool.noConfusion hnb,
                  fun _ => ⟨_, List.mem_cons_self, rfl⟩⟩
              · right
                refine ⟨l.roomEvents none, [], [.html (nonspace b c).1],
                  by simp, roomEvents_close l none,
                  fun hop => roomEvents_nil l (hop_ok hop).1 (hop_ok hop).2.1 none,
                  fun hu hl => roomEvents_ne_nil_of_leaf l none hu hl,
                  roomEvents_len_le l none hlok,
                  fun _ h => by simp at h, trivial, .htmlOpen _ hlt,
                  fun hb => by rw [hb] at hnb; exact Bool.noConfusion hnb,
                  fun _ => ⟨_, List.mem_cons_self, rfl⟩⟩
            · split
              · rename_i hset
                simp only [Bool.and_eq_true] at hset
                obtain ⟨⟨hpt_t, hiset⟩, hht⟩ := hset
                have hopf : op = false := by
                  cases hop : op
                  · rfl
                  · have := (hop_ok hop).2.2; rw [hpt_t] at this; exact Bool.noConfusion this
                have hnb : blankAt b c = false := by
                  unfold blankAt
                  by_cases hlt : (nonspace b c).1 < b.length
                  · exact beq_false_of_ne (by omega)
                  · exfalso
                    rw [List.drop_eq_nil_of_le (by omega)] at hiset
                    simp [isSetext] at hiset
                have hpara : l.state.leaf.isPara = true := by
                  cases hlf : l.state.leaf <;> simp [Leaf.hasText, Leaf.isPara, hlf] at hht ⊢
                exact Or.inl ⟨hopf, hnb, rfl, Or.inr ⟨hpt_t, hpara, _, rfl⟩⟩
              · split
                · rename_i hth
                  have hlt := isThematic_pos_lt b _ hth
                  have hnb : blankAt b c = false := by unfold blankAt; exact beq_false_of_ne (by omega)
                  right
                  refine ⟨l.roomEvents none, [], [.rule (nonspace b c).1],
                    by simp, roomEvents_close l none,
                    fun hop => roomEvents_nil l (hop_ok hop).1 (hop_ok hop).2.1 none,
                    fun hu hl => roomEvents_ne_nil_of_leaf l none hu hl,
                    roomEvents_len_le l none hlok,
                    fun _ h => by simp at h, trivial, .rule _ hlt,
                    fun hb => by rw [hb] at hnb; exact Bool.noConfusion hnb,
                    fun _ => ⟨_, List.mem_cons_self, rfl⟩⟩
                · cases hlm : listMarker b c pt with
                  | none => exact hfin
                  | some m =>
                    dsimp only
                    have hlt := listMarker_pos_lt b c pt m hlm
                    have hnb : blankAt b c = false := by
                      unfold blankAt
                      have h1 : (nonspace b c).1 < b.length := by
                        have hml := listMarker_len b c pt m hlm
                        have hmpos : 1 ≤ m.len := by
                          unfold listMarker at hlm; simp only at hlm
                          split at hlm
                          · simp at hlm
                          · split at hlm
                            · simp at hlm
                            · split at hlm
                              · injection hlm with hlm; subst hlm; simp
                              · simp at hlm
                        omega
                      exact beq_false_of_ne (by omega)
                    obtain ⟨_, hpt_m, _⟩ := listMarker_facts b c pt m hlm hpt
                    let l' := l.makeRoom (some m.kind)
                    let fresh := l'.state.containers.getLast? != some (.list m.kind)
                    let l'' := if fresh then l'.push (.list m.kind) else l'
                    let l3 := l''.push (.item m.width true)
                    have hu'' : l''.unmatched = false := by
                      simp only [l'']; split <;> exact makeRoom_unmatched l (some m.kind)
                    have hlok'' : LOK l'' := by
                      simp only [l'']; split
                      · exact lok_push l' (.list m.kind) (lok_makeRoom l (some m.kind) hlok) (makeRoom_unmatched l (some m.kind))
                      · exact lok_makeRoom l (some m.kind) hlok
                    have hlok3 : LOK l3 := lok_push l'' (.item m.width true) hlok'' hu''
                    have hrec := openBlocks_split b lc l3 m.cur false false true hpt_m hlok3
                      (fun _ => ⟨hu'', by simp [l3, Line.push, LastQI], rfl⟩)
                    rcases hrec with ⟨hf, _⟩ | ⟨cl, ps, lf, heq, _, hcl0, _, _, hps, hlbi, hlf, _, _⟩
                    · simp at hf
                    · have hcl_nil : cl = [] := hcl0 rfl
                      rw [hcl_nil, List.nil_append] at heq
                      dsimp only [l3, l'', l', fresh] at heq
                      right
                      by_cases hfr : ((l.makeRoom (some m.kind)).state.containers.getLast? != some (.list m.kind)) = true
                      · simp only [hfr, ↓reduceIte] at heq ⊢
                        refine ⟨l.roomEvents (some m.kind),
                          .list c.pos (match m.kind with | .ordered _ => true | .bullet _ => false) ::
                          .item c.pos (nonspace b c).1 ((nonspace b c).1 + m.len) :: ps, lf,
                          by rw [heq]; simp only [List.cons_append, List.nil_append, List.append_assoc]; rfl,
                          roomEvents_close l (some m.kind),
                          fun hop => roomEvents_nil l (hop_ok hop).1 (hop_ok hop).2.1 (some m.kind),
                          fun hu hl => roomEvents_ne_nil_of_leaf l (some m.kind) hu hl,
                          roomEvents_len_le l (some m.kind) hlok,
                          fun e he => by
                            rcases List.mem_cons.mp he with rfl | he1
                            · exact ⟨rfl, hlt⟩
                            · rcases List.mem_cons.mp he1 with rfl | he2
                              · exact ⟨rfl, hlt⟩
                              · exact hps e he2,
                          hlbi, hlf,
                          fun hb => by rw [hb] at hnb; exact Bool.noConfusion hnb,
                          fun _ => ⟨_, List.mem_cons_self, rfl⟩⟩
                      · simp only [hfr, Bool.false_eq_true, ↓reduceIte] at heq ⊢
                        refine ⟨l.roomEvents (some m.kind),
                          .item c.pos (nonspace b c).1 ((nonspace b c).1 + m.len) :: ps, lf,
                          by simp [heq], roomEvents_close l (some m.kind),
                          fun hop => roomEvents_nil l (hop_ok hop).1 (hop_ok hop).2.1 (some m.kind),
                          fun hu hl => roomEvents_ne_nil_of_leaf l (some m.kind) hu hl,
                          roomEvents_len_le l (some m.kind) hlok,
                          fun e he => by
                            rcases List.mem_cons.mp he with rfl | he1
                            · exact ⟨rfl, hlt⟩
                            · exact hps e he1,
                          hlbi, hlf,
                          fun hb => by rw [hb] at hnb; exact Bool.noConfusion hnb,
                          fun _ => ⟨_, List.mem_cons_self, rfl⟩⟩
termination_by b.length - c.pos
decreasing_by
  · have := quote_cursor_gt b c
    have := nonspace_ge b c
    have := lt_length_of_drop_head (by assumption)
    simp only [quoteCursor]
    omega
  · have := listMarker_cursor_gt b c pt m hlm
    omega

private theorem closeScan_all_space : ∀ (pd : Bool) (s : List Char), s.all isSpace = true → closeScan pd s = false
  | _, [], _ => by simp [closeScan]
  | pd, ch :: r, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hns : ch ≠ '\\' ∧ ch ≠ '$' := by
      unfold isSpace at hall
      simp only [Bool.or_eq_true, beq_iff_eq] at hall
      rcases hall.1 with rfl | rfl <;> decide
    have heq : closeScan pd (ch :: r) = closeScan false r := by
      rw [closeScan.eq_def]; split <;> simp_all
    rw [heq]
    exact closeScan_all_space false r hall.2

private theorem closingFence_nil (ch : Char) : closingFence [] ch = 0 := by
  simp [closingFence, runOf]

private theorem makeRoom_quote_lt (l : Line) (item : Option ListKind) (hlok : LOK l) (hu : l.unmatched = true)
    (q : Nat) (hq : q < l.matched) (hqu : l.state.containers[q]? = some .quote) :
    q < (l.makeRoom item).state.containers.length := by
  unfold Line.makeRoom Line.closeUnmatched
  simp only [hu, ↓reduceIte, length_setLastEmptyFalse]
  have hml := hlok.1 hu
  have hlen : (l.state.containers.take l.matched).length = l.matched := by rw [List.length_take]; omega
  cases hgl : (l.state.containers.take l.matched).getLast? with
  | none => dsimp only; omega
  | some c =>
    cases c with
    | list k =>
      by_cases hne : (some k != item) = true
      · simp only [hne, ↓reduceIte, List.length_dropLast, hlen]
        have hqne : q ≠ l.matched - 1 := by
          intro heq
          have hlast : (l.state.containers.take l.matched)[l.matched - 1]? = some (.list k) := by
            have := List.getLast?_eq_getElem? (l := l.state.containers.take l.matched)
            rw [hlen, hgl] at this; exact this.symm
          rw [List.getElem?_take_of_lt (by omega), ← heq, hqu] at hlast
          simp at hlast
        omega
      · simp only [hne, Bool.false_eq_true, ↓reduceIte, hlen]; omega
    | _ => dsimp only; omega

private theorem openBlocks_quote_lt_kept (b : List Char) (lc : Bool) (l : Line) (c : Cur)
    (ml pt : Bool) (hlok : LOK l) (hu : l.unmatched = true)
    (q : Nat) (hq : q < l.matched) (hqu : l.state.containers[q]? = some .quote) :
    q < (openBlocks b lc l c ml pt false).1.containers.length -
      (openBlocks b lc l c ml pt false).2.countP isPush := by
  have hmk := fun item => makeRoom_quote_lt l item hlok hu q hq hqu
  have hrcp := fun item => countP_isPush_closes _ (roomEvents_close l item)
  have hml := hlok.1 hu
  have hfin :
      let at_ := (nonspace b c).1
      let blank := at_ == b.length
      let r : State × List Event :=
        if !false && lc && !blank then ((l.setLeaf (l.state.leaf.feed (b.drop at_))).state, [.paraLine at_ b.length])
        else if pt && !blank then ((l.setLeaf (l.state.leaf.feed (b.drop at_))).state, [.paraLine at_ b.length])
        else
          let pre := l.closeEvents
          let l1 := l.closeUnmatched
          if blank then (l1.state, pre)
          else (((l1.makeRoom none).setLeaf (.para (Defs.start.feed (b.drop at_)))).state,
            pre ++ l1.roomEvents none ++ [.para at_ b.length])
      q < r.1.containers.length - r.2.countP isPush := by
    dsimp only
    split
    · simp [Line.setLeaf, isPush]; omega
    · split
      · simp [Line.setLeaf, isPush]; omega
      · split
        · simp only [countP_isPush_closes _ (closeEvents_close l), Nat.sub_zero, Line.closeUnmatched, hu, ↓reduceIte,
            List.length_take]
          omega
        · simp only [Line.setLeaf, countP_isPush_append, countP_isPush_closes _ (closeEvents_close l),
            countP_isPush_closes _ (roomEvents_close _ _), List.countP_cons, List.countP_nil, isPush,
            Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
          have hcu : l.closeUnmatched.makeRoom none = l.makeRoom none := by
            unfold Line.makeRoom Line.closeUnmatched; simp [hu]
          rw [hcu]; exact hmk none
  unfold openBlocks; dsimp only
  split
  · split
    · simp only [Line.setLeaf, countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
      exact hmk none
    · simpa only [apply_ite Prod.fst, apply_ite Prod.snd] using hfin
  · split
    · have hlok1 := lok_push _ .quote (lok_makeRoom l none hlok) (makeRoom_unmatched l none)
      have hrec := openBlocks_kept_go b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true hlok1
        (fun _ => ⟨makeRoom_unmatched l none, by simp [Line.push, LastQI]⟩)
      unfold KeptSpec at hrec
      have hrec_eq : (openBlocks b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true).1.containers.length -
          (openBlocks b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true).2.countP isPush =
          (l.makeRoom none).state.containers.length + 1 := by
        rw [hrec.2.2.1 rfl]; simp [Line.push]
      have hrec1 := hrec.1; have hmk0 := hmk none
      simp only [countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush, ↓reduceIte, Nat.zero_add]
      omega
    · split
      · simp only [countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush, Bool.false_eq_true,
          ↓reduceIte, Nat.add_zero, Nat.sub_zero]
        exact hmk none
      · split
        · simp only [Line.setLeaf, countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush,
            Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
          exact hmk none
        · split
          · simp only [countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush, Bool.false_eq_true,
              ↓reduceIte, Nat.add_zero, Nat.sub_zero]
            exact hmk none
          · simp only [Line.setLeaf, countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush,
              Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
            exact hmk none
          · split
            · split
              · simp only [countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush,
                  Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
                exact hmk none
              · simp only [Line.setLeaf, countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush,
                  Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
                exact hmk none
            · split
              · simp [Line.setLeaf, isPush]; omega
              · split
                · simp only [countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush,
                    Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
                  exact hmk none
                · cases hlm : listMarker b c pt with
                  | none => simpa only [apply_ite Prod.fst, apply_ite Prod.snd] using hfin
                  | some m =>
                    dsimp only
                    let l' := l.makeRoom (some m.kind)
                    let fresh := l'.state.containers.getLast? != some (.list m.kind)
                    let l'' := if fresh then l'.push (.list m.kind) else l'
                    let l3 := l''.push (.item m.width true)
                    have hu'' : l''.unmatched = false := by
                      simp only [l'']; split <;> exact makeRoom_unmatched l (some m.kind)
                    have hlok'' : LOK l'' := by
                      simp only [l'']; split
                      · exact lok_push l' (.list m.kind) (lok_makeRoom l (some m.kind) hlok) (makeRoom_unmatched l (some m.kind))
                      · exact lok_makeRoom l (some m.kind) hlok
                    have hlok3 : LOK l3 := lok_push l'' (.item m.width true) hlok'' hu''
                    have hrec := openBlocks_kept_go b lc l3 m.cur false false true hlok3
                      (fun _ => ⟨hu'', by simp [l3, Line.push, LastQI]⟩)
                    unfold KeptSpec at hrec
                    have hrec_eq := hrec.2.2.1 rfl
                    have hrec1 := hrec.1; have hmk0 := hmk (some m.kind)
                    dsimp only [l3, l'', l', fresh] at hrec_eq hrec1
                    by_cases hfr : ((l.makeRoom (some m.kind)).state.containers.getLast? != some (.list m.kind)) = true
                    · simp only [hfr, ↓reduceIte, Line.push, List.length_append, List.length_singleton] at hrec_eq hrec1 ⊢
                      simp only [countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush, ↓reduceIte]
                      omega
                    · simp only [hfr, Bool.false_eq_true, ↓reduceIte, Line.push, List.length_append, List.length_singleton] at hrec_eq hrec1 ⊢
                      simp only [countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush, ↓reduceIte]
                      omega

theorem quote_kept_of_matched (st : State) (b : List Char) (q : Nat)
    (hm : q < (matchContainers b st.containers ⟨0, 0, false⟩ 0).2)
    (hq : st.containers[q]? = some .quote) :
    q < (step st b).containers.length - (events st b).countP isPush ∧
    (step st b).containers[q]? = some .quote := by
  have hlt : q < (step st b).containers.length - (events st b).countP isPush := by
    unfold step events advance
    dsimp only
    have hmc_le := matchContainers_le b st.containers ⟨0, 0, false⟩ 0
    simp only [Nat.zero_add] at hmc_le
    generalize hmc : matchContainers b st.containers ⟨0, 0, false⟩ 0 = mc at hm hmc_le ⊢
    rcases mc with ⟨c, matched⟩
    dsimp only at hm hmc_le ⊢
    have hle_cp := countP_isPush_leafEvents b st c
    cases hc : (if (matched == st.containers.length) = true then leafStep b st c else Sum.inr st) with
    | inl o =>
      cases o with
      | none =>
        have hcp0 : (if (matched == st.containers.length) = true then leafEvents b st c else []).countP isPush = 0 := by
          split; exact hle_cp; rfl
        simp only [hcp0, Nat.sub_zero]; omega
      | some st' =>
        have hcp0 : (if (matched == st.containers.length) = true then leafEvents b st c else []).countP isPush = 0 := by
          split; exact hle_cp; rfl
        have hcs_eq : st'.containers = st.containers := by
          split at hc
          · unfold leafStep at hc; cases hlf : st.leaf <;> simp only [hlf] at hc
            all_goals try split at hc
            all_goals try split at hc
            all_goals simp at hc
            all_goals rw [← hc]
          · simp at hc
        simp only [hcp0, Nat.sub_zero, hcs_eq]; omega
    | inr st' =>
      have hcs_eq : st'.containers = st.containers := by
        split at hc
        · unfold leafStep at hc; cases hlf : st.leaf <;> simp only [hlf] at hc
          all_goals try split at hc
          all_goals try split at hc
          all_goals simp at hc
          all_goals rw [← hc]
        · simp at hc; rw [← hc]
      have hcp0 : (if (matched == st.containers.length) = true then leafEvents b st c else []).countP isPush = 0 := by
        split; exact hle_cp; rfl
      simp only [countP_isPush_append, hcp0, Nat.zero_add]
      exact openBlocks_quote_lt_kept b _ ⟨st', matched, true⟩ c _ _
        ⟨fun _ => by rw [hcs_eq]; exact hmc_le, fun h => by simp at h⟩ rfl q hm (by rw [hcs_eq]; exact hq)
  refine ⟨hlt, ?_⟩
  have hpres := (advance_kept_cKey st b).2.2 q hlt
  rw [hq] at hpres
  cases h0 : (step st b).containers[q]? with
  | none => rw [h0] at hpres; simp at hpres
  | some c => rw [h0] at hpres; cases c <;> simp [cKey] at hpres; rfl

def AdvanceSpec (st : State) (b : List Char) : Prop :=
  let st' := (advance st b).1
  let evs := (advance st b).2
  let K := st'.containers.length - evs.countP isPush
  ((LeafCont b evs ∧ st'.containers = st.containers ∧
    (∀ p < K,
      let r := matchContainers b (st.containers.take p) ⟨0, 0, false⟩ 0
      (r.2 = p ∧ blankAt b r.1 = true ∧ keepsBlank st'.leaf = false →
        (∀ e ∈ evs, isActiveEvent b e = false) ∧
        (∀ q, p ≤ q → q < st'.containers.length → st'.containers[q]? ≠ some .quote)) ∧
      ((!(r.2 == p && blankAt b r.1) = true ∨ keepsBlank st'.leaf = true) →
        keepsBlank st'.leaf = true ∨
        (∃ q, p ≤ q ∧ q < st'.containers.length ∧ st'.containers[q]? = some .quote) ∨
        (∃ e ∈ evs, isActiveEvent b e = true)))) ∨
   (∃ closes pushes leafEvs,
    evs = closes ++ pushes ++ leafEvs ∧
    (∀ e ∈ closes, e = .close) ∧
    (st.leaf ≠ .none → closes ≠ []) ∧
    closes.length ≤ (if st.leaf == .none then 0 else 1) + st.containers.length ∧
    (∀ e ∈ pushes, isPush e = true ∧ isPushPosLt b e) ∧
    ListFollowedByItem pushes ∧
    LeafOpen b leafEvs ∧
    (∀ p < K,
      let r := matchContainers b (st.containers.take p) ⟨0, 0, false⟩ 0
      (r.2 = p ∧ blankAt b r.1 = true ∧ keepsBlank st'.leaf = false →
        pushes = [] ∧ leafEvs = [] ∧
        (∀ q, p ≤ q → q < st'.containers.length → st'.containers[q]? ≠ some .quote)) ∧
      ((!(r.2 == p && blankAt b r.1) = true ∨ keepsBlank st'.leaf = true) →
        keepsBlank st'.leaf = true ∨
        (∃ q, p ≤ q ∧ q < st'.containers.length ∧ st'.containers[q]? = some .quote) ∨
        (∃ e ∈ pushes ++ leafEvs, isActiveEvent b e = true)))))

private theorem content_false_implies_blank_and_no_quote (st : State) (b : List Char) (p : Nat)
    (hpK : p < (step st b).containers.length - (events st b).countP isPush)
    (hr2 : (matchContainers b (st.containers.take p) ⟨0, 0, false⟩ 0).2 = p)
    (hrb : blankAt b (matchContainers b (st.containers.take p) ⟨0, 0, false⟩ 0).1 = true) :
    blankAt b (matchContainers b st.containers ⟨0, 0, false⟩ 0).1 = true ∧
    ∀ q, p ≤ q → q < (matchContainers b st.containers ⟨0, 0, false⟩ 0).2 → st.containers[q]? ≠ some .quote := by
  have hle_mc : p ≤ (matchContainers b st.containers ⟨0, 0, false⟩ 0).2 := by
    rcases kept_le_matched_or_lazy st b with hle | ⟨_, hnb⟩
    · omega
    · exfalso
      have hcur : (matchContainers b (st.containers.take p) ⟨0, 0, false⟩ 0).1.pos ≤
          (matchContainers b st.containers ⟨0, 0, false⟩ 0).1.pos := by
        by_cases hmp : p ≤ (matchContainers b st.containers ⟨0, 0, false⟩ 0).2
        · have hsp := matchContainers_take_split b p st.containers ⟨0, 0, false⟩ 0 (by omega)
          rw [Nat.zero_add] at hsp
          have := matchContainers_cur_mono b (st.containers.drop p)
            (matchContainers b (st.containers.take p) ⟨0, 0, false⟩ 0).1 p
          rw [← hsp.2] at this; exact this
        · exfalso
          -- If matched < p, then matchContainers on take p also has .2 < p, contradicting hr2 = p!
          have hstop : ∀ (k : Nat) (cs : List Container) (c : Cur) (m : Nat),
              (matchContainers b cs c m).2 < m + k →
              (matchContainers b (cs.take k) c m).2 = (matchContainers b cs c m).2 := by
            intro k; induction k with
            | zero => intro cs c m h; have := matchContainers_ge b cs c m; omega
            | succ k ih =>
              intro cs c m h; cases cs with
              | nil => simp [matchContainers]
              | cons x rest =>
                simp only [List.take_succ_cons]
                cases x with
                | quote =>
                  unfold matchContainers at h ⊢; dsimp only at h ⊢; split at h
                  · rename_i hc; simp only [hc, ↓reduceIte]; exact ih rest _ (m + 1) (by omega)
                  · rename_i hc; simp only [hc]; rfl
                | list _ => unfold matchContainers at h ⊢; exact ih rest c (m + 1) (by omega)
                | item w e =>
                  unfold matchContainers at h ⊢; split at h
                  · rename_i h1; simp only [h1]; rfl
                  · rename_i h1; simp only [h1]; split at h
                    · rename_i h2; simp only [h2, ↓reduceIte]; exact ih rest _ (m + 1) (by omega)
                    · rename_i h2; simp only [h2, ↓reduceIte]; split at h
                      · rename_i h3; simp only [h3, ↓reduceIte]; exact ih rest _ (m + 1) (by omega)
                      · rename_i h3; simp only [h3]; rfl
          have := hstop p st.containers ⟨0, 0, false⟩ 0 (by omega)
          omega
      have h1 := matchContainers_cur_le b (st.containers.take p) ⟨0, 0, false⟩ 0 (Nat.zero_le _)
      have h2 := matchContainers_cur_le b st.containers ⟨0, 0, false⟩ 0 (Nat.zero_le _)
      have := blankAt_of_drop_blank b _ h1 hrb _ hcur h2
      rw [this] at hnb; exact Bool.noConfusion hnb
  have hsp := matchContainers_take_split b p st.containers ⟨0, 0, false⟩ 0 (by omega)
  rw [Nat.zero_add] at hsp
  have h1 := matchContainers_cur_le b (st.containers.take p) ⟨0, 0, false⟩ 0 (Nat.zero_le _)
  have hbnq := matchContainers_blank_no_quote b (st.containers.drop p)
    (matchContainers b (st.containers.take p) ⟨0, 0, false⟩ 0).1 p h1 hrb
  rw [← hsp.2] at hbnq
  refine ⟨hbnq.1, fun q hqp hqm => ?_⟩
  have hsub := hbnq.2 (q - p) (by omega)
  rw [List.getElem?_drop] at hsub
  have : p + (q - p) = q := by omega
  rwa [this] at hsub

private theorem content_true_implies_nonblank_or_quote (st : State) (b : List Char) (p : Nat)
    (hpK : p < (step st b).containers.length - (events st b).countP isPush)
    (hct : !((matchContainers b (st.containers.take p) ⟨0, 0, false⟩ 0).2 == p &&
      blankAt b (matchContainers b (st.containers.take p) ⟨0, 0, false⟩ 0).1) = true) :
    blankAt b (matchContainers b st.containers ⟨0, 0, false⟩ 0).1 = false ∨
    (∃ q, p ≤ q ∧ q < (step st b).containers.length ∧ (step st b).containers[q]? = some .quote) := by
  rcases kept_le_matched_or_lazy st b with hle | ⟨_, hnb⟩
  · have hsp := matchContainers_take_split b p st.containers ⟨0, 0, false⟩ 0 (by omega)
    rw [Nat.zero_add] at hsp
    have hnb_p : blankAt b (matchContainers b (st.containers.take p) ⟨0, 0, false⟩ 0).1 = false := by
      rw [hsp.1] at hct
      simp only [beq_self_eq_true, Bool.true_and, Bool.not_eq_true'] at hct
      exact hct
    by_cases hex : ∃ q < (matchContainers b st.containers ⟨0, 0, false⟩ 0).2 - p, (st.containers.drop p)[q]? = some .quote
    · obtain ⟨q, hqlt, hqeq⟩ := hex
      rw [List.getElem?_drop] at hqeq
      have hqk := quote_kept_of_matched st b (p + q) (by omega) hqeq
      have hle_len : (step st b).containers.length - (events st b).countP isPush ≤ (step st b).containers.length :=
        Nat.sub_le _ _
      exact Or.inr ⟨p + q, by omega, by omega, hqk.2⟩
    · left
      have hpt_p : PT b (matchContainers b (st.containers.take p) ⟨0, 0, false⟩ 0).1 :=
        pt_matchContainers b (st.containers.take p) ⟨0, 0, false⟩ 0 ⟨fun h => by simp at h, Nat.zero_le _⟩
      have hres := matchContainers_no_quote_nonblank b (st.containers.drop p)
        (matchContainers b (st.containers.take p) ⟨0, 0, false⟩ 0).1 p hpt_p hnb_p
        (fun q hq hqu => hex ⟨q, by rw [hsp.2]; exact hq, hqu⟩)
      rwa [← hsp.2] at hres
  · exact Or.inl hnb

def FenceWF (st : State) : Prop :=
  ∀ ch n ind, st.leaf = .fence ch n ind → 3 ≤ n

private theorem openFence_ge3 (b : List Char) (at_ : Nat) (ch : Char) (n : Nat) (info : Option (Nat × Nat))
    (h : openFence b at_ = some (ch, n, info)) : 3 ≤ n := by
  unfold openFence at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · simp at h
      · split at h
        · simp at h
        · injection h with h; simp only [Prod.mk.injEq] at h; omega
    · simp at h
  · simp at h

private theorem openBlocks_fenceWF (b : List Char) (lc : Bool) (l : Line) (c : Cur)
    (ml pt op : Bool) (hf : FenceWF l.state) : FenceWF (openBlocks b lc l c ml pt op).1 := by
  have hfin :
      let at_ := (nonspace b c).1
      let blank := at_ == b.length
      let r : State × List Event :=
        if !op && lc && !blank then ((l.setLeaf (l.state.leaf.feed (b.drop at_))).state, [.paraLine at_ b.length])
        else if pt && !blank then ((l.setLeaf (l.state.leaf.feed (b.drop at_))).state, [.paraLine at_ b.length])
        else
          let pre := l.closeEvents
          let l1 := l.closeUnmatched
          if blank then (l1.state, pre)
          else (((l1.makeRoom none).setLeaf (.para (Defs.start.feed (b.drop at_)))).state,
            pre ++ l1.roomEvents none ++ [.para at_ b.length])
      FenceWF r.1 := by
    dsimp only
    split
    · intro ch n ind h; simp only [Line.setLeaf] at h; cases hlf : l.state.leaf <;> simp [hlf, Leaf.feed] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; exact hf _ _ _ hlf
    · split
      · intro ch n ind h; simp only [Line.setLeaf] at h; cases hlf : l.state.leaf <;> simp [hlf, Leaf.feed] at h
        obtain ⟨rfl, rfl, rfl⟩ := h; exact hf _ _ _ hlf
      · split
        · intro ch n ind h; unfold Line.closeUnmatched at h; split at h
          · simp at h
          · exact hf ch n ind h
        · intro ch n ind h; simp [Line.setLeaf] at h
  unfold openBlocks; dsimp only
  split
  · split
    · intro ch n ind h; simp [Line.setLeaf] at h
    · exact hfin
  · split
    · rename_i hq
      exact openBlocks_fenceWF b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true
        (by intro ch n ind h; simp [Line.push, Line.makeRoom, Line.closeUnmatched] at h
            split at h
            · simp at h
            · exact hf ch n ind h)
    · split
      · intro ch n ind h; simp [Line.makeRoom, Line.closeUnmatched] at h
        split at h
        · simp at h
        · exact hf ch n ind h
      · split
        · rename_i ch0 n0 info0 hof
          intro ch n ind h; simp only [Line.setLeaf] at h; injection h with h1 h2; subst h2
          exact openFence_ge3 b _ ch0 n0 info0 hof
        · split
          · intro ch n ind h; simp [Line.makeRoom, Line.closeUnmatched] at h
            split at h
            · simp at h
            · exact hf ch n ind h
          · intro ch n ind h; simp [Line.setLeaf] at h
          · split
            · split
              · intro ch n ind h; simp [Line.makeRoom, Line.closeUnmatched] at h
                split at h
                · simp at h
                · exact hf ch n ind h
              · intro ch n ind h; simp [Line.setLeaf] at h
            · split
              · intro ch n ind h; simp [Line.setLeaf] at h
              · split
                · intro ch n ind h; simp [Line.makeRoom, Line.closeUnmatched] at h
                  split at h
                  · simp at h
                  · exact hf ch n ind h
                · cases hlm : listMarker b c pt with
                  | none => exact hfin
                  | some m =>
                    dsimp only
                    exact openBlocks_fenceWF b lc _ m.cur false false true (by
                      intro ch n ind h
                      simp only [Line.push] at h
                      split at h
                      · simp only [Line.makeRoom, Line.closeUnmatched] at h
                        split at h
                        · simp at h
                        · exact hf ch n ind h
                      · simp only [Line.makeRoom, Line.closeUnmatched] at h
                        split at h
                        · simp at h
                        · exact hf ch n ind h)
termination_by b.length - c.pos
decreasing_by
  · have := quote_cursor_gt b c; have := nonspace_ge b c; have := lt_length_of_drop_head (by assumption)
    simp only [quoteCursor]; omega
  · have := listMarker_cursor_gt b c pt m hlm; omega

theorem step_fenceWF (st : State) (b : List Char) (hf : FenceWF st) : FenceWF (step st b) := by
  unfold step advance; dsimp only
  cases hc : (if ((matchContainers b st.containers ⟨0, 0, false⟩ 0).2 == st.containers.length) = true then
      leafStep b st (matchContainers b st.containers ⟨0, 0, false⟩ 0).1 else Sum.inr st) with
  | inl o =>
    cases o with
    | none => exact hf
    | some st' =>
      intro ch n ind h
      split at hc
      · unfold leafStep at hc; cases hlf : st.leaf <;> simp only [hlf] at hc
        all_goals try split at hc
        all_goals try split at hc
        all_goals simp at hc
        all_goals (rw [← hc] at h; simp at h)
      · simp at hc
  | inr st' =>
    have hf' : FenceWF st' := by
      split at hc
      · unfold leafStep at hc; cases hlf : st.leaf <;> simp only [hlf] at hc
        all_goals try split at hc
        all_goals try split at hc
        all_goals simp at hc
        all_goals (rw [← hc]; first | exact hf | (intro _ _ _ h0; simp at h0))
      · simp at hc; rw [← hc]; exact hf
    exact openBlocks_fenceWF b _ ⟨st', _, true⟩ _ _ _ false hf'

theorem stateBefore_fenceWF (lines : List (List Char)) (n : Nat) : FenceWF (stateBefore lines n) := by
  simp only [stateBefore]
  generalize lines.take n = xs
  suffices ∀ st, FenceWF st → FenceWF (xs.foldl (fun s l => step s (lineText l)) st) by
    exact this State.init (fun _ _ _ h => by simp [State.init] at h)
  induction xs with
  | nil => intro st h; exact h
  | cons x xs ih => intro st h; exact ih _ (step_fenceWF st _ h)

theorem advance_split (st : State) (b : List Char) (hf : FenceWF st) : AdvanceSpec st b := by
  have hcf_all := content_false_implies_blank_and_no_quote st b
  have hct_all := content_true_implies_nonblank_or_quote st b
  have hpt : PT b (matchContainers b st.containers ⟨0, 0, false⟩ 0).1 :=
    pt_matchContainers b st.containers ⟨0, 0, false⟩ 0 ⟨fun h => by simp at h, Nat.zero_le _⟩
  have hmc_le := matchContainers_le b st.containers ⟨0, 0, false⟩ 0
  simp only [Nat.zero_add] at hmc_le
  -- Helper to close the p < K obligations when we have LeafCont
  have hleaf_case : ∀ (c : Cur) (matched : Nat),
      matchContainers b st.containers ⟨0, 0, false⟩ 0 = (c, matched) →
      matched = st.containers.length →
      LeafCont b (leafEvents b st c) →
      ∀ (st' : State),
        (advance st b = (st', leafEvents b st c)) →
        st'.containers = st.containers →
        (blankAt b c = true → keepsBlank st'.leaf = false → ∀ e ∈ leafEvents b st c, isActiveEvent b e = false) →
        (blankAt b c = false → keepsBlank st'.leaf = true ∨ ∃ e ∈ leafEvents b st c, isActiveEvent b e = true) →
        AdvanceSpec st b := by
    intro c matched hmc hmeq hlc st' hadv hcs_eq hbl_ok hnb_ok
    unfold AdvanceSpec; rw [hadv]; dsimp only
    left
    refine ⟨hlc, hcs_eq, fun p hpK => ?_⟩
    have hK_eq : st'.containers.length - (leafEvents b st c).countP isPush =
        (step st b).containers.length - (events st b).countP isPush := by
      unfold step events; rw [hadv]
    refine ⟨fun ⟨hr2, hrb, hkb⟩ => ?_, fun hct => ?_⟩
    · have ⟨hbc, hnq⟩ := hcf_all p (hK_eq ▸ hpK) hr2 hrb
      rw [hmc] at hbc hnq; dsimp only at hbc hnq
      refine ⟨hbl_ok hbc hkb, fun q hqp hqlt => ?_⟩
      rw [hcs_eq] at hqlt ⊢
      exact hnq q hqp (by omega)
    · rcases hct with hct | hkb
      · rcases hct_all p (hK_eq ▸ hpK) hct with hnb | hq
        · rw [hmc] at hnb; dsimp only at hnb
          rcases hnb_ok hnb with hkb | hact
          · exact Or.inl hkb
          · exact Or.inr (Or.inr hact)
        · unfold step at hq; rw [hadv] at hq; exact Or.inr (Or.inl hq)
      · exact Or.inl hkb
  -- Helper to close the p < K obligations when we have openBlocks
  have hob_case : ∀ (c : Cur) (matched : Nat) (st1 : State) (pre : List Event) (lc ml pt : Bool),
      matchContainers b st.containers ⟨0, 0, false⟩ 0 = (c, matched) →
      advance st b = ((openBlocks b lc ⟨st1, matched, true⟩ c ml pt false).1,
        pre ++ (openBlocks b lc ⟨st1, matched, true⟩ c ml pt false).2) →
      st1.containers = st.containers →
      (pre = [] ∧ st1.leaf = st.leaf ∨ pre = [.close] ∧ st1.leaf = .none ∧ st.leaf ≠ .none) →
      (lc = true ∨ pt = true → st1.leaf.isPara = true) →
      AdvanceSpec st b := by
    intro c matched st1 pre lc ml pt hmc hadv hcs1 hpre hlcpt
    have hpt_c : PT b c := by rw [hmc] at hpt; exact hpt
    have hmc_le_c : matched ≤ st.containers.length := by rw [hmc] at hmc_le; exact hmc_le
    have hlok : LOK ⟨st1, matched, true⟩ := ⟨fun _ => by rw [hcs1]; exact hmc_le_c, fun h => by simp at h⟩
    have hob := openBlocks_split b lc ⟨st1, matched, true⟩ c ml pt false hpt_c hlok (by simp)
    unfold AdvanceSpec; rw [hadv]; dsimp only
    rcases hob with ⟨_, hnb, hcs_ob, ⟨hlc_or, p0, q0, heq⟩ | ⟨hpt_t, hpara1, lv0, heq⟩⟩ |
      ⟨cl, ps, lf, heq, hcl, _, hcl_ne, hcl_len, hps, hlbi, hlf_o, hbl_o, hnb_o⟩
    · have hpre_nil : pre = [] := by
        rcases hpre with ⟨rfl, _⟩ | ⟨_, hnone, _⟩
        · rfl
        · have := hlcpt hlc_or; rw [hnone] at this; simp [Leaf.isPara] at this
      rw [hpre_nil, List.nil_append, heq]
      left
      refine ⟨.paraLine p0 q0, by rw [hcs_ob, hcs1], fun p hpK => ?_⟩
      have hK_eq : (openBlocks b lc ⟨st1, matched, true⟩ c ml pt false).1.containers.length -
          ([Event.paraLine p0 q0]).countP isPush =
          (step st b).containers.length - (events st b).countP isPush := by
        unfold step events; rw [hadv, hpre_nil, List.nil_append, heq]
      refine ⟨fun ⟨hr2, hrb, _⟩ => ?_, fun _ => Or.inr (Or.inr ⟨.paraLine p0 q0, List.mem_cons_self, rfl⟩)⟩
      exfalso
      have ⟨hbc, _⟩ := hcf_all p (hK_eq ▸ hpK) hr2 hrb
      rw [hmc] at hbc; dsimp only at hbc; rw [hbc] at hnb; exact Bool.noConfusion hnb
    · have hpre_nil : pre = [] := by
        rcases hpre with ⟨rfl, _⟩ | ⟨_, hnone, _⟩
        · rfl
        · rw [hnone] at hpara1; simp [Leaf.isPara] at hpara1
      rw [hpre_nil, List.nil_append, heq]
      left
      refine ⟨.setext lv0, by rw [hcs_ob, hcs1], fun p hpK => ?_⟩
      have hK_eq : (openBlocks b lc ⟨st1, matched, true⟩ c ml pt false).1.containers.length -
          ([Event.setext lv0]).countP isPush =
          (step st b).containers.length - (events st b).countP isPush := by
        unfold step events; rw [hadv, hpre_nil, List.nil_append, heq]
      refine ⟨fun ⟨hr2, hrb, _⟩ => ?_, fun _ => Or.inr (Or.inr ⟨.setext lv0, List.mem_cons_self, rfl⟩)⟩
      exfalso
      have ⟨hbc, _⟩ := hcf_all p (hK_eq ▸ hpK) hr2 hrb
      rw [hmc] at hbc; dsimp only at hbc; rw [hbc] at hnb; exact Bool.noConfusion hnb
    · right
      refine ⟨pre ++ cl, ps, lf, by simp [heq],
        fun e he => by
          rcases List.mem_append.mp he with h1 | h2
          · rcases hpre with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · simp at h1
            · simpa using h1
          · exact hcl e h2,
        fun hlf_ne => by
          rcases hpre with ⟨rfl, hlf1⟩ | ⟨rfl, _⟩
          · exact hcl_ne rfl (by rw [hlf1]; exact hlf_ne)
          · exact List.cons_ne_nil _ _,
        by
          rcases hpre with ⟨rfl, hlf1⟩ | ⟨rfl, hlf1, hne⟩
          · simpa [hlf1, hcs1] using hcl_len
          · have hst_ne : (st.leaf == .none) = false := by simpa using hne
            simp only [List.length_append, List.length_cons, List.length_nil, hst_ne, Bool.false_eq_true, ↓reduceIte]
            simp only [hlf1, beq_self_eq_true, ↓reduceIte, Nat.zero_add, hcs1] at hcl_len
            omega,
        hps, hlbi, hlf_o, fun p hpK => ?_⟩
      have hK_eq : (openBlocks b lc ⟨st1, matched, true⟩ c ml pt false).1.containers.length -
          (pre ++ (openBlocks b lc ⟨st1, matched, true⟩ c ml pt false).2).countP isPush =
          (step st b).containers.length - (events st b).countP isPush := by
        unfold step events; rw [hadv]
      refine ⟨fun ⟨hr2, hrb, _⟩ => ?_, fun hct => ?_⟩
      · have ⟨hbc, hnq⟩ := hcf_all p (hK_eq ▸ hpK) hr2 hrb
        rw [hmc] at hbc hnq; dsimp only at hbc hnq
        obtain ⟨rfl, rfl⟩ := hbl_o hbc
        refine ⟨rfl, rfl, fun q hqp hqlt => ?_⟩
        have hcp0 : (events st b).countP isPush = 0 := by
          unfold events; rw [hadv, heq]
          simp only [List.append_nil, countP_isPush_append]
          have h1 : pre.countP isPush = 0 := by
            rcases hpre with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
          rw [h1, countP_isPush_closes cl hcl]
        have hqK : q < (step st b).containers.length - (events st b).countP isPush := by
          unfold step; rw [hadv, hcp0]; dsimp only; omega
        have hpres := (advance_kept_cKey st b).2.2 q hqK
        have hle_m : (step st b).containers.length - (events st b).countP isPush ≤ matched := by
          rcases kept_le_matched_or_lazy st b with hle | ⟨_, hnb'⟩
          · rw [hmc] at hle; exact hle
          · rw [hmc] at hnb'; dsimp only at hnb'; rw [hbc] at hnb'; exact Bool.noConfusion hnb'
        have hq_old := hnq q hqp (by omega)
        intro hq_new
        have hstep_eq : (step st b).containers[q]? = some .quote := by
          unfold step; rw [hadv]; exact hq_new
        rw [hstep_eq] at hpres
        cases h0 : st.containers[q]? with
        | none => rw [h0] at hpres; simp at hpres
        | some x =>
          rw [h0] at hpres; cases x <;> simp [cKey] at hpres
          exact hq_old h0
      · rcases hct with hct | hkb
        · rcases hct_all p (hK_eq ▸ hpK) hct with hnb | hq
          · rw [hmc] at hnb; dsimp only at hnb
            exact Or.inr (Or.inr (hnb_o hnb))
          · unfold step at hq; rw [hadv] at hq; exact Or.inr (Or.inl hq)
        · exact Or.inl hkb
  -- Now dispatch by hall and st.leaf
  generalize hmc : matchContainers b st.containers ⟨0, 0, false⟩ 0 = mc at hpt hmc_le
  rcases mc with ⟨c, matched⟩
  dsimp only at hpt hmc_le
  by_cases hall : (matched == st.containers.length) = true
  · have hmeq : matched = st.containers.length := by simpa [beq_iff_eq] using hall
    cases hlf : st.leaf with
    | fence ch n ind =>
      by_cases hcl : (indentOf b c ≤ 3 && n ≤ closingFence (b.drop (nonspace b c).1) ch) = true
      · apply hleaf_case c matched hmc hmeq (by unfold leafEvents; simp [hlf, hcl]; exact .fenceEnd) ⟨st.containers, .none⟩
        · unfold advance; rw [hmc]; simp [hall, leafStep, leafEvents, hlf, hcl]
        · rfl
        · intro hbc _
          exfalso
          have h3 : 3 ≤ n := hf ch n ind hlf
          have hns : (nonspace b c).1 = b.length := by unfold blankAt at hbc; simpa [beq_iff_eq] using hbc
          simp only [hns, List.drop_length, closingFence_nil, Bool.and_eq_true, decide_eq_true_eq] at hcl
          omega
        · intro _; exact Or.inr ⟨.fenceEnd, by unfold leafEvents; simp [hlf, hcl], rfl⟩
      · apply hleaf_case c matched hmc hmeq (by unfold leafEvents; simp [hlf, hcl]; exact .code _ _ _ _) st
        · unfold advance; rw [hmc]; simp [hall, leafStep, leafEvents, hlf, hcl]
        · rfl
        · intro _ hkb; simp [hlf, keepsBlank] at hkb
        · intro _; left; simp [hlf, keepsBlank]
    | math =>
      by_cases hcl : closeScan (!prevNotDollar b c.start) (b.drop c.start) = true
      · apply hleaf_case c matched hmc hmeq (by unfold leafEvents; simp [hlf, hcl]; exact .mathEnd _ _ _ _) ⟨st.containers, .none⟩
        · unfold advance; rw [hmc]; simp [hall, leafStep, leafEvents, hlf, hcl]
        · rfl
        · intro hbc _
          exfalso
          have hpos_le : c.pos ≤ c.start := by unfold Cur.start; split <;> omega
          have hall_sp : (b.drop c.start).all isSpace = true := by
            rw [blankAt_iff_drop_all b c hpt.2, List.all_eq_true] at hbc
            rw [List.all_eq_true]; intro ch hmem
            have hsub : b.drop c.start = (b.drop c.pos).drop (c.start - c.pos) := by rw [List.drop_drop]; congr 1; omega
            rw [hsub] at hmem; exact hbc ch (List.mem_of_mem_drop hmem)
          rw [closeScan_all_space _ _ hall_sp] at hcl; exact Bool.noConfusion hcl
        · intro _; exact Or.inr ⟨.mathLine c.start ((mathCloser b c.start).getD b.length) c.leftover,
            by unfold leafEvents; simp [hlf, hcl], rfl⟩
      · apply hleaf_case c matched hmc hmeq (by unfold leafEvents; simp [hlf, hcl]; exact .mathLine _ _ _) st
        · unfold advance; rw [hmc]; simp [hall, leafStep, leafEvents, hlf, hcl]
        · rfl
        · intro _ hkb; simp [hlf, keepsBlank] at hkb
        · intro _; left; simp [hlf, keepsBlank]
    | html h =>
      by_cases heb : (h.endsAtBlank && blankAt b c) = true
      · apply hob_case c matched ⟨st.containers, .none⟩ [.close] false false false hmc
        · unfold advance; rw [hmc]; simp [hall, leafStep, leafEvents, hlf, heb, Leaf.isPara]
        · rfl
        · exact Or.inr ⟨rfl, rfl, by rw [hlf]; simp⟩
        · intro h0; simp at h0
      · by_cases hon : h.endsOn (b.drop c.pos) = true
        · apply hleaf_case c matched hmc hmeq (by unfold leafEvents; simp [hlf, heb, hon]; exact .htmlEnd) ⟨st.containers, .none⟩
          · unfold advance; rw [hmc]; simp [hall, leafStep, leafEvents, hlf, heb, hon]
          · rfl
          · intro hbc _
            exfalso
            rw [blankAt_iff_drop_all b c hpt.2] at hbc
            have hnb := html_endsOn_nonblank h (b.drop c.pos) hon
            rw [hbc] at hnb; exact Bool.noConfusion hnb
          · intro _; exact Or.inr ⟨.htmlEnd, by unfold leafEvents; simp [hlf, heb, hon], rfl⟩
        · apply hleaf_case c matched hmc hmeq (by unfold leafEvents; simp [hlf, heb, hon]; exact .nil) st
          · unfold advance; rw [hmc]; simp [hall, leafStep, leafEvents, hlf, heb, hon]
          · rfl
          · intro _ hkb; simp [hlf, keepsBlank] at hkb
          · intro _; left; simp [hlf, keepsBlank]
    | indented =>
      by_cases hind : 4 ≤ indentOf b c
      · apply hleaf_case c matched hmc hmeq (by unfold leafEvents; simp [hlf, hind]; exact .code _ _ _ _) st
        · unfold advance; rw [hmc]; simp [hall, leafStep, leafEvents, hlf, hind]
        · rfl
        · intro hbc _ e he
          unfold leafEvents at he; simp only [hlf, hind, ↓reduceIte, List.mem_singleton] at he; subst he
          simp only [isActiveEvent, Bool.not_eq_false']
          rw [blankAt_iff_drop_all b c hpt.2, List.all_eq_true] at hbc
          rw [List.all_eq_true]; intro ch hmem
          have hmem' := List.mem_of_mem_take hmem
          have hge := advCols_ge b 4 c
          have hpos : c.pos ≤ (advCols b 4 c).start := by unfold Cur.start; split <;> omega
          have hsub : b.drop (advCols b 4 c).start = (b.drop c.pos).drop ((advCols b 4 c).start - c.pos) := by
            rw [List.drop_drop]; congr 1; omega
          rw [hsub] at hmem'
          exact hbc ch (List.mem_of_mem_drop hmem')
        · intro hnb
          right
          refine ⟨.code (advCols b 4 c).start b.length (advCols b 4 c).leftover false,
            by unfold leafEvents; simp [hlf, hind], ?_⟩
          simp only [isActiveEvent, Bool.not_eq_true']
          have htake : (b.drop (advCols b 4 c).start).take (b.length - (advCols b 4 c).start) =
              b.drop (advCols b 4 c).start := List.take_of_length_le (by simp)
          rw [htake]
          exact advCols_preserves_nonblank b 4 c hpt hind hnb
      · by_cases hbc : blankAt b c = true
        · apply hleaf_case c matched hmc hmeq (by unfold leafEvents; simp [hlf, hind, hbc]; exact .blank) st
          · unfold advance; rw [hmc]; simp [hall, leafStep, leafEvents, hlf, hind, hbc]
          · rfl
          · intro _ _ e he; unfold leafEvents at he; simp [hlf, hind, hbc] at he; subst he; rfl
          · intro hnb; rw [hbc] at hnb; exact Bool.noConfusion hnb
        · apply hob_case c matched ⟨st.containers, .none⟩ [.close] false false false hmc
          · unfold advance; rw [hmc]; simp [hall, leafStep, leafEvents, hlf, hind, hbc, Leaf.isPara]
          · rfl
          · exact Or.inr ⟨rfl, rfl, by rw [hlf]; simp⟩
          · intro h0; simp at h0
    | para d =>
      by_cases hbc : blankAt b c = true
      · apply hob_case c matched ⟨st.containers, .none⟩ [.close] false false false hmc
        · unfold advance; rw [hmc]; simp [hall, leafStep, leafEvents, hlf, hbc, Leaf.isPara]
        · rfl
        · exact Or.inr ⟨rfl, rfl, by rw [hlf]; simp⟩
        · intro h0; simp at h0
      · apply hob_case c matched st [] false true true hmc
        · unfold advance; rw [hmc]; simp [hall, leafStep, leafEvents, hlf, hbc, Leaf.isPara]
        · rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · intro _; simp [hlf, Leaf.isPara]
    | none =>
      apply hob_case c matched st [] false false false hmc
      · unfold advance; rw [hmc]; simp [hall, leafStep, leafEvents, hlf, Leaf.isPara]
      · rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · intro h0; simp at h0
  · apply hob_case c matched st [] st.leaf.isPara st.leaf.isPara false hmc
    · unfold advance; rw [hmc]; simp [hall]
    · rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · intro h0; rcases h0 with h0 | h0; exact h0; simp at h0

/-! ### No top-level item invariant -/

def NoTopItem (cs : List Container) : Prop :=
  ∀ w e, cs[0]? ≠ some (.item w e)

private theorem noTopItem_take (cs : List Container) (m : Nat) (h : NoTopItem cs) : NoTopItem (cs.take m) := by
  intro w e
  cases m with
  | zero => simp
  | succ m => rw [List.getElem?_take_of_lt (Nat.zero_lt_succ m)]; exact h w e

private theorem noTopItem_setLastEmptyFalse (cs : List Container) (h : NoTopItem cs) :
    NoTopItem (setLastEmptyFalse cs) := by
  intro w e h0
  have hck := congrArg (fun l => l[0]?) (cKey_setLastEmptyFalse cs)
  simp only [List.getElem?_map, h0, Option.map_some, cKey] at hck
  cases hc0 : cs[0]? with
  | none => rw [hc0] at hck; simp at hck
  | some c =>
    rw [hc0] at hck
    cases c with
    | item w0 e0 => exact h w0 e0 hc0
    | quote => simp [cKey] at hck
    | list _ => simp [cKey] at hck

private theorem noTopItem_makeRoom (l : Line) (item : Option ListKind) (h : NoTopItem l.state.containers) :
    NoTopItem (l.makeRoom item).state.containers := by
  unfold Line.makeRoom
  apply noTopItem_setLastEmptyFalse
  have h1 : NoTopItem l.closeUnmatched.state.containers := by
    unfold Line.closeUnmatched; split
    · exact noTopItem_take _ _ h
    · exact h
  generalize l.closeUnmatched.state.containers = cs at h1 ⊢
  cases cs.getLast? with
  | none => exact h1
  | some c =>
    cases c with
    | list k =>
      dsimp only
      by_cases hne : (some k != item) = true
      · simp only [hne, ↓reduceIte, List.dropLast_eq_take]; exact noTopItem_take _ _ h1
      · simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact h1
    | _ => exact h1

private theorem openBlocks_noTopItem (b : List Char) (lc : Bool) (l : Line) (c : Cur)
    (ml pt op : Bool) (h : NoTopItem l.state.containers) :
    NoTopItem (openBlocks b lc l c ml pt op).1.containers := by
  have hfin :
      let at_ := (nonspace b c).1
      let blank := at_ == b.length
      let r : State × List Event :=
        if !op && lc && !blank then ((l.setLeaf (l.state.leaf.feed (b.drop at_))).state, [.paraLine at_ b.length])
        else if pt && !blank then ((l.setLeaf (l.state.leaf.feed (b.drop at_))).state, [.paraLine at_ b.length])
        else
          let pre := l.closeEvents
          let l1 := l.closeUnmatched
          if blank then (l1.state, pre)
          else (((l1.makeRoom none).setLeaf (.para (Defs.start.feed (b.drop at_)))).state,
            pre ++ l1.roomEvents none ++ [.para at_ b.length])
      NoTopItem r.1.containers := by
    dsimp only
    split
    · exact h
    · split
      · exact h
      · split
        · unfold Line.closeUnmatched; split
          · exact noTopItem_take _ _ h
          · exact h
        · exact noTopItem_makeRoom l.closeUnmatched none (by unfold Line.closeUnmatched; split; exact noTopItem_take _ _ h; exact h)
  unfold openBlocks; dsimp only
  split
  · split
    · exact noTopItem_makeRoom l none h
    · exact hfin
  · split
    · rename_i hq
      apply openBlocks_noTopItem b lc _ (quoteCursor b c) false false true
      intro w e h0
      simp only [Line.push] at h0
      cases hm : (l.makeRoom none).state.containers with
      | nil => rw [hm] at h0; simp at h0
      | cons x xs =>
        rw [hm] at h0; simp only [List.cons_append, List.getElem?_cons_zero] at h0
        exact noTopItem_makeRoom l none h w e (by rw [hm]; exact h0)
    · split
      · exact noTopItem_makeRoom l none h
      · split
        · exact noTopItem_makeRoom l none h
        · split
          · exact noTopItem_makeRoom l none h
          · exact noTopItem_makeRoom l none h
          · split
            · split <;> exact noTopItem_makeRoom l none h
            · split
              · exact h
              · split
                · exact noTopItem_makeRoom l none h
                · cases hlm : listMarker b c pt with
                  | none => exact hfin
                  | some m =>
                    dsimp only
                    apply openBlocks_noTopItem b lc _ m.cur false false true
                    intro w e h0
                    have hmr := noTopItem_makeRoom l (some m.kind) h
                    cases hm : (l.makeRoom (some m.kind)).state.containers with
                    | nil =>
                      simp only [hm, List.getLast?_nil, bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte,
                        Line.push, List.nil_append, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at h0
                    | cons x xs =>
                      simp only [Line.push] at h0
                      split at h0
                      · rw [hm] at h0; simp only [List.cons_append, List.getElem?_cons_zero] at h0
                        exact hmr w e (by rw [hm]; exact h0)
                      · rw [hm] at h0; simp only [List.cons_append, List.getElem?_cons_zero] at h0
                        exact hmr w e (by rw [hm]; exact h0)
termination_by b.length - c.pos
decreasing_by
  · have := quote_cursor_gt b c; have := nonspace_ge b c; have := lt_length_of_drop_head (by assumption)
    simp only [quoteCursor]; omega
  · have := listMarker_cursor_gt b c pt m hlm; omega

theorem step_noTopItem (st : State) (b : List Char) (h : NoTopItem st.containers) :
    NoTopItem (step st b).containers := by
  unfold step advance; dsimp only
  cases hc : (if ((matchContainers b st.containers ⟨0, 0, false⟩ 0).2 == st.containers.length) = true then
      leafStep b st (matchContainers b st.containers ⟨0, 0, false⟩ 0).1 else Sum.inr st) with
  | inl o =>
    cases o with
    | none => exact h
    | some st' =>
      have hcs : st'.containers = st.containers := by
        split at hc
        · unfold leafStep at hc; cases hlf : st.leaf <;> simp only [hlf] at hc
          all_goals try split at hc
          all_goals try split at hc
          all_goals simp at hc
          all_goals rw [← hc]
        · simp at hc
      rw [hcs]; exact h
  | inr st' =>
    have hcs : st'.containers = st.containers := by
      split at hc
      · unfold leafStep at hc; cases hlf : st.leaf <;> simp only [hlf] at hc
        all_goals try split at hc
        all_goals try split at hc
        all_goals simp at hc
        all_goals rw [← hc]
      · simp at hc; rw [← hc]
    exact openBlocks_noTopItem b _ ⟨st', _, true⟩ _ _ _ false (by rw [hcs]; exact h)

theorem stateBefore_noTopItem (lines : List (List Char)) (n : Nat) :
    NoTopItem (stateBefore lines n).containers := by
  simp only [stateBefore]
  generalize lines.take n = xs
  suffices ∀ st, NoTopItem st.containers → NoTopItem (xs.foldl (fun s l => step s (lineText l)) st).containers by
    exact this State.init (fun _ _ h => by simp [State.init] at h)
  induction xs with
  | nil => intro st h; exact h
  | cons x xs ih => intro st h; exact ih _ (step_noTopItem st _ h)

/-! ### Container invariant and closeTop / closeAll preservation -/

def OutContOK (lines : List (List Char)) (out : List Tree) : Prop :=
  ContainersAtFrom lines 0 out ∧
  ∀ t ∈ out, isContainer t.tag = true → KindAt lines t

def OpenCont (lines : List (List Char)) (n p : Nat) (bl : Bld) (u : Node) : Prop :=
  isContainerKind u.kind = true ∧
  ContainersAtFrom lines (p + 1) u.children ∧
  (∀ o, u.kind = .list o → u.children ≠ [] ∨ p + 1 < bl.stack.length) ∧
  ∃ k < n, ∃ k' < n,
    k ≤ k' ∧
    kept lines k ≤ p ∧
    ((stateAfter lines k).containers[p]?.map tagOf) = some (kindTag u.kind) ∧
    (∀ j < n, k < j → p < kept lines j) ∧
    u.lstart = lineStart lines k ∧
    lineStart lines k ≤ u.start ∧ u.start < lineEnd lines k ∧
    (k' = k ∨ contentAt lines p k' = true) ∧
    (∀ j < n, k' < j → contentAt lines p j = false) ∧
    effStop (bl.stack.take (bl.stack.length - p)) = lineEnd lines k'

def ContInvAt (lines : List (List Char)) (n d : Nat) (bl : Bld) : Prop :=
  OutContOK lines bl.out ∧
  ∀ p < d, ∀ u, bl.stack.reverse[p]? = some u → OpenCont lines n p bl u

theorem containersAtFrom_leaf (lines : List (List Char)) (p : Nat) (t : Tree)
    (hnc : isContainer t.tag = false) (hcs : t.children = []) :
    ContainersAtFrom lines p [t] := by
  rw [containersAtFrom_singleton]
  exact ⟨fun hc => by rw [hnc] at hc; simp at hc, by rw [hcs]; exact containersAtFrom_nil _ _⟩

private theorem fits_last_stop_le {lo hi : Nat} {cs : List Tree} (hf : Fits lo hi cs) :
    (cs.getLast?.map Tree.stop).getD 0 ≤ hi := by
  cases hgl : cs.getLast? with
  | none => simp
  | some t => simp only [Option.map_some, Option.getD_some]; exact (hf.last hgl).2.1

private theorem nodeEffStop_closeTop_attach (pos : Nat) (v w : Node) (rest : List Node) (out : List Tree)
    (hpre : PreInv pos ⟨v :: w :: rest, out⟩) (hgood : BldGoodStack (v :: w :: rest))
    (hlist : ∀ o, v.kind = .list o → v.children ≠ []) :
    let bl' := Bld.closeTop ⟨v :: w :: rest, out⟩
    ∃ w', bl'.stack = w' :: rest ∧ bl'.out = out ∧
      w'.kind = (match w'.kind, w.kind with | .item x, .item _ => .item x | _, _ => w.kind) ∧
      isContainerKind w'.kind = true ∧
      kindTag w'.kind = kindTag w.kind ∧
      w'.lstart = w.lstart ∧ w'.start = w.start ∧
      (∀ o, w.kind = .list o → w'.children ≠ []) ∧
      max (nodeEffStop v) (nodeEffStop w) = nodeEffStop w' := by
  have hst := hpre.1
  have hv_ok := hpre.2 v List.mem_cons_self
  have hw_ok := hpre.2 w (List.mem_cons_of_mem _ List.mem_cons_self)
  have hw_cont : isContainerKind w.kind = true := hgood.1 w List.mem_cons_self
  have hfits_v : Fits v.start pos v.children := hst.1
  have hbelow_v := hst.2
  have hw_le_v : w.start ≤ v.start := hbelow_v.1
  have hfits_w : Fits w.start v.start w.children := hbelow_v.2.1
  have hw_last_le : (w.children.getLast?.map Tree.stop).getD 0 ≤ v.start := fits_last_stop_le hfits_w
  have hattach_ok : ∀ (t : Tree), v.start ≤ t.stop → t.stop = nodeEffStop v →
      let w' : Node := { w with children := w.children ++ [t] }
      w'.kind = (match w'.kind, w.kind with | .item x, .item _ => .item x | _, _ => w.kind) ∧
      isContainerKind w'.kind = true ∧
      kindTag w'.kind = kindTag w.kind ∧
      w'.lstart = w.lstart ∧ w'.start = w.start ∧
      (∀ o, w.kind = .list o → w'.children ≠ []) ∧
      max (nodeEffStop v) (nodeEffStop w) = nodeEffStop w' := by
    intro t hts hteq
    dsimp only
    refine ⟨by cases w.kind <;> rfl, hw_cont, rfl, rfl, rfl, fun _ _ => by simp, ?_⟩
    rw [nodeEffStop_attach w t hw_cont (by omega), hteq, Nat.max_comm]
  cases hvk : v.kind with
  | quote =>
    simp only [Bld.closeTop, hvk, Bld.attach]
    have hfl := fits_last_stop_le hfits_v
    have hv_stop : v.stop = pos := hv_ok.2
    have hveff : v.stop = nodeEffStop v := by simp only [nodeEffStop, hvk]; omega
    exact ⟨_, rfl, trivial, hattach_ok (.mk .quote v.start v.stop v.children) (by have := hv_ok.1.2.1; simp only [Tree.stop]; omega) hveff⟩
  | list o =>
    simp only [Bld.closeTop, hvk, Bld.attach]
    have hne := hlist o hvk
    cases hgl : v.children.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne
    | some t =>
      have hts := hfits_v.last hgl
      have hveff : (v.children.getLast?.map Tree.stop).getD v.stop = nodeEffStop v := by
        simp [nodeEffStop, hvk, hgl]
      exact ⟨_, rfl, trivial, by
        simpa only [hgl] using hattach_ok (.mk (.list o) v.start ((v.children.getLast?.map Tree.stop).getD v.stop) v.children)
          (by change v.start ≤ (v.children.getLast?.map Tree.stop).getD v.stop; simp [hgl]; omega) hveff⟩
  | item last =>
    simp only [Bld.closeTop, hvk, Bld.attach]
    have hkok := hv_ok.1.2.2; simp only [KindOK, hvk] at hkok
    have hveff : max last ((v.children.getLast?.map Tree.stop).getD last) = nodeEffStop v := by
      simp [nodeEffStop, hvk]
    exact ⟨_, rfl, trivial, hattach_ok (.mk .item v.start (max last ((v.children.getLast?.map Tree.stop).getD last)) v.children)
      (by change v.start ≤ max last ((v.children.getLast?.map Tree.stop).getD last); omega) hveff⟩
  | fence ls =>
    simp only [Bld.closeTop, hvk, Bld.attach]
    have hveff : v.stop = nodeEffStop v := by simp [nodeEffStop, hvk]
    exact ⟨_, rfl, trivial, hattach_ok (.mk .fence v.start v.stop [] ls) (by have := hv_ok.1.2.1; simp only [Tree.stop]; omega) hveff⟩
  | indented last ls bs =>
    simp only [Bld.closeTop, hvk, Bld.attach]
    have hkok := hv_ok.1.2.2; simp only [KindOK, hvk] at hkok
    have hveff : last = nodeEffStop v := by simp [nodeEffStop, hvk]
    exact ⟨_, rfl, trivial, hattach_ok (.mk .indented v.start last [] ls) (by change v.start ≤ last; omega) hveff⟩
  | math cl ls =>
    simp only [Bld.closeTop, hvk, Bld.attach]
    have hveff : v.stop = nodeEffStop v := by simp [nodeEffStop, hvk]
    exact ⟨_, rfl, trivial, hattach_ok (.mk (.math cl) v.start v.stop [] ls) (by have := hv_ok.1.2.1; simp only [Tree.stop]; omega) hveff⟩
  | html =>
    simp only [Bld.closeTop, hvk, Bld.attach]
    have hveff : v.stop = nodeEffStop v := by simp [nodeEffStop, hvk]
    exact ⟨_, rfl, trivial, hattach_ok (.mk .html v.start v.stop []) (by have := hv_ok.1.2.1; simp only [Tree.stop]; omega) hveff⟩
  | para ls =>
    have hkok := hv_ok.1.2.2; simp only [KindOK, hvk] at hkok
    obtain ⟨hls_ne, hlinesOK, hv_le_ls⟩ := hkok
    have hnot_list : ∀ o, w.kind ≠ .list o := by
      intro o hwk
      have hbad := hgood.2
      simp only [hvk, hwk] at hbad
    let d := definitionLines (ls.map (·.text))
    have hd_le : d ≤ ls.length := by simpa [d] using definitionLines_le (ls.map (·.text))
    have hgl_ls : ls.getLast? = some (ls.getLast hls_ne) := List.getLast?_eq_some_getLast hls_ne
    have hveff : nodeEffStop v = (ls.getLast hls_ne).stop := by simp [nodeEffStop, hvk, hgl_ls]
    have hv_last_ge : v.start ≤ (ls.getLast hls_ne).stop := by
      have h1 := hv_le_ls _ (List.getLast_mem hls_ne)
      have h2 := LinesOK.mem hlinesOK (List.getLast_mem hls_ne)
      omega
    have hv_last_le : (ls.getLast hls_ne).stop ≤ pos := (LinesOK.mem hlinesOK (List.getLast_mem hls_ne)).2.2.2
    -- First compute defsBlock on ⟨w :: rest, out⟩
    have hdefs : ∃ w1, Bld.defsBlock v ls d ⟨w :: rest, out⟩ = ⟨w1 :: rest, out⟩ ∧
        w1.children = w.children ∧ w1.lstart = w.lstart ∧ w1.start = w.start ∧ w1.stop = w.stop ∧
        isContainerKind w1.kind = true ∧ kindTag w1.kind = kindTag w.kind ∧
        (∀ o, w1.kind ≠ .list o) ∧
        (w1.kind = (match w1.kind, w.kind with | .item x, .item _ => .item x | _, _ => w.kind)) ∧
        (d = ls.length → max (nodeEffStop v) (nodeEffStop w) = nodeEffStop w1) ∧
        (nodeEffStop w ≤ nodeEffStop w1 ∧ nodeEffStop w1 ≤ max (nodeEffStop v) (nodeEffStop w)) := by
      unfold Bld.defsBlock
      cases hget : ls[d - 1]? with
      | none =>
        refine ⟨w, rfl, rfl, rfl, rfl, rfl, hw_cont, rfl, hnot_list, by cases w.kind <;> rfl, ?_, Nat.le_refl _, Nat.le_max_right _ _⟩
        intro hdeq
        exfalso
        have hpos : 0 < ls.length := List.length_pos_iff.mpr hls_ne
        have hlt : d - 1 < ls.length := by omega
        rw [List.getElem?_eq_getElem hlt] at hget; simp at hget
      | some last =>
        by_cases h0d : 0 < d
        · simp only [h0d, ↓reduceIte, Bld.mapTop]
          have hlast_le : last.stop ≤ (ls.getLast hls_ne).stop :=
            (LinesOK.last_ge hls_ne hlinesOK).2 last (List.mem_of_getElem? hget)
          refine ⟨bumpItem last.stop w, rfl,
            by unfold bumpItem; split <;> rfl,
            by unfold bumpItem; split <;> rfl,
            by unfold bumpItem; split <;> rfl,
            by unfold bumpItem; split <;> rfl,
            by unfold bumpItem; cases hwk : w.kind <;> simp [isContainerKind, hwk] at hw_cont ⊢,
            by unfold bumpItem; cases hwk : w.kind <;> simp [kindTag, hwk],
            fun o => by unfold bumpItem; cases hwk : w.kind <;> simp [hwk]; exact fun _ => hnot_list _ hwk,
            by unfold bumpItem; cases hwk : w.kind <;> simp [hwk],
            ?_, ?_⟩
          · intro hdeq
            have hlast_eq : last = ls.getLast hls_ne := by
              have h1 : ls[d - 1]? = ls.getLast? := by rw [hdeq, List.getLast?_eq_getElem?]
              rw [hget, hgl_ls] at h1; exact Option.some.inj h1
            rw [nodeEffStop_bumpItem, hlast_eq, hveff]
            cases hwk : w.kind with
            | item _ => rw [Nat.max_comm]
            | quote =>
              dsimp only
              have hws : w.stop = pos := hw_ok.2
              have hwge : pos ≤ nodeEffStop w := by simp only [nodeEffStop, hwk]; omega
              omega
            | list o => exact absurd hwk (hnot_list o)
            | _ => simp [isContainerKind, hwk] at hw_cont
          · rw [nodeEffStop_bumpItem, hveff]
            cases hwk : w.kind <;> simp <;> omega
        · simp only [h0d, ↓reduceIte]
          refine ⟨w, rfl, rfl, rfl, rfl, rfl, hw_cont, rfl, hnot_list, by cases w.kind <;> rfl, ?_, Nat.le_refl _, Nat.le_max_right _ _⟩
          intro hdeq
          exfalso; have := List.length_pos_iff.mpr hls_ne; omega
    obtain ⟨w1, hw1_eq, hw1_cs, hw1_ls, hw1_st, _, hw1_cont, hw1_tag, hw1_nl, hw1_k, hw1_all, hw1_ge, hw1_le⟩ := hdefs
    dsimp only [d] at hw1_eq hw1_all
    simp only [Bld.closeTop, hvk, Bld.paragraph]
    rw [hw1_eq]
    unfold Bld.paraBlock
    cases hdrop : ls.drop (definitionLines (ls.map (·.text))) with
    | nil =>
      have hdeq : definitionLines (ls.map (·.text)) = ls.length := by
        have := congrArg List.length hdrop; simp at this; omega
      exact ⟨w1, rfl, rfl, hw1_k, hw1_cont, hw1_tag, hw1_ls, hw1_st, fun o hwk => absurd hwk (hnot_list o), hw1_all hdeq⟩
    | cons first rest_ls =>
      simp only [Bld.attach]
      have hgl_drop : (first :: rest_ls).getLast (List.cons_ne_nil _ _) = ls.getLast hls_ne := by
        have h1 : (first :: rest_ls).getLast? = ls.getLast? := by
          rw [← hdrop, List.getLast?_drop]
          have hlt : definitionLines (ls.map (·.text)) < ls.length := by
            have := congrArg List.length hdrop; simp at this; omega
          simp [Nat.not_le.mpr hlt]
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hgl_ls] at h1
        exact Option.some.inj h1
      refine ⟨_, rfl, trivial, hw1_k, hw1_cont, hw1_tag, hw1_ls, hw1_st,
        fun o hwk => absurd hwk (hnot_list o), ?_⟩
      rw [nodeEffStop_attach w1 _ hw1_cont (by rw [hw1_cs, hgl_drop]; simp only [Tree.stop]; omega)]
      simp only [hgl_drop, hveff, Tree.stop]
      omega

private theorem bldGoodStack_closeTop_pub (bl : Bld) (h : BldGoodStack bl.stack) :
    BldGoodStack bl.closeTop.stack := by
  obtain ⟨htail, _⟩ := h
  cases hs : bl.stack with
  | nil => simp [Bld.closeTop, hs, BldGoodStack]
  | cons n rest =>
    have hrest : ∀ m ∈ rest, isContainerKind m.kind = true := by simpa [hs] using htail
    have hcont_attach : ∀ (t : Tree) (l : Nat) (ns : List Node) (out : List Tree),
        (∀ m ∈ ns, isContainerKind m.kind = true) → BldGoodStack (Bld.attach t l ⟨ns, out⟩).stack := by
      intro t l ns out hns
      cases ns with
      | nil => simp [Bld.attach, BldGoodStack]
      | cons p ps =>
        simp only [Bld.attach]
        refine ⟨fun m hm => hns m (List.mem_cons_of_mem _ hm), ?_⟩
        have hp := hns p List.mem_cons_self
        cases ps with
        | nil => trivial
        | cons q qs => cases hk : p.kind <;> simp [hk, isContainerKind] at hp ⊢
    have hcont_bump : ∀ (s : Nat) (ns : List Node) (out : List Tree),
        (∀ m ∈ ns, isContainerKind m.kind = true) →
        ∀ m ∈ (Bld.mapTop (bumpItem s) ⟨ns, out⟩).stack, isContainerKind m.kind = true := by
      intro s ns out hns m hm
      cases ns with
      | nil => simp [Bld.mapTop] at hm
      | cons p ps =>
        simp only [Bld.mapTop] at hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · have hp := hns p List.mem_cons_self; unfold bumpItem; split <;> simp_all [isContainerKind]
        · exact hns m (List.mem_cons_of_mem _ hm')
    simp only [Bld.closeTop, hs]
    cases n.kind with
    | para ls =>
      have h1 : ∀ m ∈ (Bld.defsBlock n ls (definitionLines (ls.map (·.text))) ⟨rest, bl.out⟩).stack,
          isContainerKind m.kind = true := by
        unfold Bld.defsBlock; dsimp only
        split
        · split
          · intro m hm; simp [Bld.attach] at hm
          · exact hrest
        · split
          · exact hcont_bump _ _ _ hrest
          · exact hrest
        · exact hrest
      unfold Bld.paragraph Bld.paraBlock; dsimp only
      split
      · refine ⟨fun m hm => h1 m (List.mem_of_mem_tail hm), ?_⟩
        generalize hbl1 : Bld.defsBlock n ls (definitionLines (ls.map (·.text))) ⟨rest, bl.out⟩ = bl1 at h1 ⊢
        cases hst : bl1.stack with
        | nil => trivial
        | cons p ps =>
          cases ps with
          | nil => trivial
          | cons q qs =>
            have hp := h1 p (by rw [hst]; exact List.mem_cons_self)
            cases hk : p.kind <;> simp [hk, isContainerKind] at hp ⊢
      · exact hcont_attach _ _ _ _ h1
    | _ => exact hcont_attach _ _ _ _ hrest

theorem contInvAt_closeTop (lines : List (List Char)) (n d pos : Nat) (bl : Bld)
    (hn : n ≤ lines.length) (hpre : PreInv pos bl) (hgood : BldGoodStack bl.stack)
    (hinv : ContInvAt lines n d bl) (hle : d ≤ bl.stack.length) (hne : bl.stack ≠ [])
    (hleaf_top : d < bl.stack.length → ∀ v rest, bl.stack = v :: rest → isContainerKind v.kind = false)
    (hcan : d = bl.stack.length → n = lines.length ∨ kept lines n ≤ d - 1) :
    ContInvAt lines n (if d < bl.stack.length then d else d - 1) bl.closeTop := by
  rcases bl with ⟨st, out⟩
  cases st with
  | nil => exact absurd rfl hne
  | cons v rest =>
    simp only [List.length_cons] at hle hcan ⊢
    -- Helper: if v is a container at depth d - 1, build its ContainerRule
    have hclose_rule : d = rest.length + 1 →
        let t : Tree := match v.kind with
          | .quote => .mk .quote v.start v.stop v.children
          | .list o => .mk (.list o) v.start ((v.children.getLast?.map Tree.stop).getD v.stop) v.children
          | .item last => .mk .item v.start (max last ((v.children.getLast?.map Tree.stop).getD last)) v.children
          | _ => .mk .para v.start v.stop []
        ContainerRule lines t rest.length ∧
        (rest.length = 0 → ContainerRule lines (t.snap v.lstart) 0 ∧ KindAt lines (t.snap v.lstart)) ∧
        ContainersAtFrom lines (rest.length + 1) t.children := by
      intro hdeq
      have hv_rev : (v :: rest).reverse[rest.length]? = some v := by simp
      have hv_oc := hinv.2 rest.length (by omega) v hv_rev
      obtain ⟨hv_ck, hv_cs, hv_list, k, hk, k', hk', hkk', hkept_k, htag_k, hmid, hv_ls, hv_st_ge, hv_st_lt,
        hc_k', hc_after, heff⟩ := hv_oc
      have hv_take : (v :: rest).take ((v :: rest).length - rest.length) = [v] := by simp
      rw [hv_take, effStop_cons, effStop_nil, Nat.max_zero] at heff
      have hJ_lt : n - 1 < lines.length := by omega
      have hJ1 : (n - 1) + 1 = n := by omega
      have hend : (n - 1) + 1 = lines.length ∨ kept lines ((n - 1) + 1) ≤ rest.length := by
        rw [hJ1]; rcases hcan hdeq with h1 | h2; exact Or.inl h1; exact Or.inr (by omega)
      have hv_ok := hpre.2 v List.mem_cons_self
      have hfits_v : Fits v.start pos v.children := hpre.1.1
      have ht_stop : (match v.kind with
          | .quote => Tree.mk .quote v.start v.stop v.children
          | .list o => .mk (.list o) v.start ((v.children.getLast?.map Tree.stop).getD v.stop) v.children
          | .item last => .mk .item v.start (max last ((v.children.getLast?.map Tree.stop).getD last)) v.children
          | _ => .mk .para v.start v.stop []).stop = lineEnd lines k' := by
        cases hvk : v.kind with
        | quote =>
          have hfl := fits_last_stop_le hfits_v; have hv_st := hv_ok.2
          simp only [nodeEffStop, hvk] at heff; simp only [Tree.stop]; omega
        | list o =>
          have hne_cs : v.children ≠ [] := by
            rcases hv_list o hvk with h1 | h2
            · exact h1
            · simp at h2
          cases hgl : v.children.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne_cs
          | some t => simp only [nodeEffStop, hvk, hgl] at heff; simpa [Tree.stop, hgl] using heff
        | item last => simp only [nodeEffStop, hvk] at heff; simpa [Tree.stop] using heff
        | _ => simp [isContainerKind, hvk] at hv_ck
      have ht_tag : (match v.kind with
          | .quote => Tree.mk .quote v.start v.stop v.children
          | .list o => .mk (.list o) v.start ((v.children.getLast?.map Tree.stop).getD v.stop) v.children
          | .item last => .mk .item v.start (max last ((v.children.getLast?.map Tree.stop).getD last)) v.children
          | _ => .mk .para v.start v.stop []).tag = kindTag v.kind := by
        cases hvk : v.kind <;> simp [isContainerKind, hvk, kindTag, Tree.tag] at hv_ck ⊢
      have ht_start : (match v.kind with
          | .quote => Tree.mk .quote v.start v.stop v.children
          | .list o => .mk (.list o) v.start ((v.children.getLast?.map Tree.stop).getD v.stop) v.children
          | .item last => .mk .item v.start (max last ((v.children.getLast?.map Tree.stop).getD last)) v.children
          | _ => .mk .para v.start v.stop []).start = v.start := by
        cases hvk : v.kind <;> simp [isContainerKind, hvk, Tree.start] at hv_ck ⊢
      have ht_cs : (match v.kind with
          | .quote => Tree.mk .quote v.start v.stop v.children
          | .list o => .mk (.list o) v.start ((v.children.getLast?.map Tree.stop).getD v.stop) v.children
          | .item last => .mk .item v.start (max last ((v.children.getLast?.map Tree.stop).getD last)) v.children
          | _ => .mk .para v.start v.stop []).children = v.children := by
        cases hvk : v.kind <;> simp [isContainerKind, hvk, Tree.children] at hv_ck ⊢
      have hcr : ContainerRule lines _ rest.length :=
        ⟨k, by omega, n - 1, hJ_lt, k', by omega, hkept_k, by rw [ht_tag]; exact htag_k,
         by simpa [hJ1] using hmid, hend, by rw [ht_start]; exact hv_st_ge, by rw [ht_start]; exact hv_st_lt,
         hkk', hc_k', by simpa [hJ1] using hc_after, ht_stop⟩
      refine ⟨hcr, ?_, by rw [ht_cs]; exact hv_cs⟩
      intro hr0
      have hsnap_cr : ContainerRule lines ((match v.kind with
          | .quote => Tree.mk .quote v.start v.stop v.children
          | .list o => .mk (.list o) v.start ((v.children.getLast?.map Tree.stop).getD v.stop) v.children
          | .item last => .mk .item v.start (max last ((v.children.getLast?.map Tree.stop).getD last)) v.children
          | _ => .mk .para v.start v.stop []).snap v.lstart) 0 := by
        refine ⟨k, by omega, n - 1, hJ_lt, k', by omega, by omega, ?_, ?_, ?_, ?_, ?_, hkk', ?_, ?_, ?_⟩
        · simp only [Tree.snap]; rw [hr0] at htag_k
          cases hvk : v.kind <;> simp [isContainerKind, hvk, Tree.tag, kindTag] at hv_ck htag_k ⊢ <;> exact htag_k
        · rw [hr0] at hmid; simpa [hJ1] using hmid
        · rw [hr0] at hend; exact hend
        · simp only [Tree.snap]; cases hvk : v.kind <;> simp [Tree.start, hv_ls]
        · simp only [Tree.snap]; cases hvk : v.kind <;> (simp [Tree.start, hv_ls]; omega)
        · rw [hr0] at hc_k'; exact hc_k'
        · rw [hr0] at hc_after; simpa [hJ1] using hc_after
        · simp only [Tree.snap]; cases hvk : v.kind <;> simpa [Tree.stop, hvk] using ht_stop
      refine ⟨hsnap_cr, containerRule_zero_implies_kindAt lines _ hsnap_cr ?_ ?_⟩
      · intro k1 hk1 hge hlt
        have hst_eq : ((match v.kind with
            | .quote => Tree.mk .quote v.start v.stop v.children
            | .list o => .mk (.list o) v.start ((v.children.getLast?.map Tree.stop).getD v.stop) v.children
            | .item last => .mk .item v.start (max last ((v.children.getLast?.map Tree.stop).getD last)) v.children
            | _ => .mk .para v.start v.stop []).snap v.lstart).start = lineStart lines k := by
          cases hvk : v.kind <;> simp [Tree.snap, Tree.start, hv_ls]
        rw [hst_eq] at hge hlt ⊢
        by_cases hlt1 : k1 < k
        · exfalso; have := lineStart_mono lines (show k1 + 1 ≤ k by omega); unfold lineEnd at hlt; omega
        · by_cases hlt2 : k < k1
          · exfalso; have := lineStart_mono lines (show k + 1 ≤ k1 by omega); unfold lineEnd at hv_st_lt; omega
          · have : k1 = k := by omega
            subst this; rfl
      · have hnti := stateBefore_noTopItem lines (k + 1)
        rw [← stateAfter_eq_stateBefore] at hnti
        rw [hr0] at htag_k
        cases h0 : (stateAfter lines k).containers[0]? with
        | none => rw [h0] at htag_k; simp at htag_k
        | some c =>
          rw [h0] at htag_k
          cases c with
          | quote =>
            simp only [Option.map_some, tagOf, Option.some.injEq] at htag_k
            left; cases hvk : v.kind <;> simp [isContainerKind, hvk, kindTag, Tree.snap, Tree.tag] at hv_ck htag_k ⊢
          | list K =>
            simp only [Option.map_some, tagOf, Option.some.injEq] at htag_k
            right; refine ⟨ordered K, ?_⟩
            cases hvk : v.kind <;> simp [isContainerKind, hvk, kindTag, Tree.snap, Tree.tag] at hv_ck htag_k ⊢
            exact htag_k.symm
          | item w e => exact absurd h0 (hnti w e)
    -- Now split on whether rest is [] or w :: rest'
    cases rest with
    | nil =>
      simp only [List.length_nil] at hle hcan ⊢
      -- bl.stack = [v], so d ≤ 1
      by_cases hlt : d < 1
      · have hd0 : d = 0 := by omega
        subst hd0
        simp only [Nat.zero_add, Nat.zero_lt_one, ↓reduceIte]
        -- v is a top-level leaf!
        refine ⟨?_, fun p hp => by omega⟩
        -- When v is a top-level leaf, Bld.closeTop attaches leaf trees to out
        have hattach_leaf : ∀ (t : Tree), isContainer t.tag = false → t.children = [] →
            OutContOK lines (out ++ [t.snap v.lstart]) := by
          intro t hnc hcs
          have htag_snap : (t.snap v.lstart).tag = t.tag := by cases t; rfl
          have hcs_snap : (t.snap v.lstart).children = t.children := by cases t; rfl
          refine ⟨(containersAtFrom_append _ _ _ _).mpr ⟨hinv.1.1,
            containersAtFrom_leaf lines 0 _ (by rw [htag_snap]; exact hnc) (by rw [hcs_snap]; exact hcs)⟩,
            fun u hu huc => ?_⟩
          rcases List.mem_append.mp hu with hu1 | hu2
          · exact hinv.1.2 u hu1 huc
          · simp only [List.mem_singleton] at hu2; subst hu2; rw [htag_snap, hnc] at huc; simp at huc
        have hvc : isContainerKind v.kind = false := hleaf_top (by simp) v [] rfl
        cases hvk : v.kind with
        | quote | list _ | item _ => simp [isContainerKind, hvk] at hvc
        | fence _ => simpa [Bld.closeTop, hvk, Bld.attach] using hattach_leaf _ rfl rfl
        | indented _ _ _ => simpa [Bld.closeTop, hvk, Bld.attach] using hattach_leaf _ rfl rfl
        | math _ _ => simpa [Bld.closeTop, hvk, Bld.attach] using hattach_leaf _ rfl rfl
        | html => simpa [Bld.closeTop, hvk, Bld.attach] using hattach_leaf _ rfl rfl
        | para ls =>
          simp only [Bld.closeTop, hvk, Bld.paragraph, Bld.paraBlock]
          have hout1 : OutContOK lines (Bld.defsBlock v ls (definitionLines (ls.map (·.text))) ⟨[], out⟩).out := by
            unfold Bld.defsBlock; dsimp only
            split
            · split
              · simpa [Bld.attach] using hattach_leaf _ rfl rfl
              · exact hinv.1
            · split
              · simp [Bld.mapTop]; exact hinv.1
              · exact hinv.1
            · exact hinv.1
          have hst1 : (Bld.defsBlock v ls (definitionLines (ls.map (·.text))) ⟨[], out⟩).stack = [] := by
            unfold Bld.defsBlock; dsimp only; split <;> (try split) <;> simp [Bld.attach, Bld.mapTop]
          generalize hbl1 : Bld.defsBlock v ls (definitionLines (ls.map (·.text))) ⟨[], out⟩ = bl1 at hout1 hst1 ⊢
          cases hdrop : ls.drop (definitionLines (ls.map (·.text))) with
          | nil => exact hout1
          | cons first rest_ls =>
            cases bl1 with
            | mk s1 out1 =>
              simp only at hst1; subst hst1
              simp only [Bld.attach]
              refine ⟨(containersAtFrom_append _ _ _ _).mpr ⟨hout1.1,
                containersAtFrom_leaf lines 0 _ rfl rfl⟩, fun u hu huc => ?_⟩
              rcases List.mem_append.mp hu with hu1 | hu2
              · exact hout1.2 u hu1 huc
              · simp at hu2; subst hu2; simp [Tree.snap, Tree.tag, isContainer] at huc
      · have hd1 : d = 1 := by omega
        subst hd1
        simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]
        obtain ⟨_, h0, hcs⟩ := hclose_rule rfl
        obtain ⟨hcr0, hka0⟩ := h0 rfl
        have hv_oc := hinv.2 0 (by omega) v (by simp)
        have hv_ck := hv_oc.1
        refine ⟨?_, fun p hp => by omega⟩
        have hfin_out : ∀ (t : Tree), ContainerRule lines (t.snap v.lstart) 0 → KindAt lines (t.snap v.lstart) →
            ContainersAtFrom lines 1 (t.snap v.lstart).children →
            OutContOK lines (out ++ [t.snap v.lstart]) := by
          intro t hcr hka hcs'
          refine ⟨(containersAtFrom_append _ _ _ _).mpr ⟨hinv.1.1,
            (containersAtFrom_singleton _ _ _).mpr ⟨fun _ => hcr, hcs'⟩⟩, fun u hu huc => ?_⟩
          rcases List.mem_append.mp hu with hu1 | hu2
          · exact hinv.1.2 u hu1 huc
          · simp only [List.mem_singleton] at hu2; subst hu2; exact hka
        cases hvk : v.kind with
        | quote =>
          simp only [Bld.closeTop, hvk, Bld.attach]
          exact hfin_out _ (by simpa [hvk] using hcr0) (by simpa [hvk] using hka0) (by simpa [hvk, Tree.snap, Tree.children] using hcs)
        | list o =>
          simp only [Bld.closeTop, hvk, Bld.attach]
          exact hfin_out _ (by simpa [hvk] using hcr0) (by simpa [hvk] using hka0) (by simpa [hvk, Tree.snap, Tree.children] using hcs)
        | item last =>
          simp only [Bld.closeTop, hvk, Bld.attach]
          exact hfin_out _ (by simpa [hvk] using hcr0) (by simpa [hvk] using hka0) (by simpa [hvk, Tree.snap, Tree.children] using hcs)
        | _ => simp [isContainerKind, hvk] at hv_ck
    | cons w rest' =>
      simp only [List.length_cons] at hle hcan ⊢
      -- bl.stack = v :: w :: rest', length = rest'.length + 2
      have hv_list : ∀ o, v.kind = .list o → v.children ≠ [] := by
        intro o hvk
        by_cases hdeq : d = rest'.length + 2
        · have hv_oc := hinv.2 (rest'.length + 1) (by omega) v (by simp)
          rcases hv_oc.2.2.1 o hvk with h1 | h2
          · exact h1
          · simp at h2
        · exfalso
          have hvc := hleaf_top (by simp; omega) v (w :: rest') rfl
          simp [isContainerKind, hvk] at hvc
      obtain ⟨w', hw'_st, hw'_out, _, hw'_ck, hw'_tag, hw'_ls, hw'_start, hw'_list, hw'_eff⟩ :=
        nodeEffStop_closeTop_attach pos v w rest' out hpre hgood hv_list
      have hnd_lt : (if d < rest'.length + 1 + 1 then d else d - 1) ≤ rest'.length + 1 := by split <;> omega
      have hw'_cs : (if d < rest'.length + 1 + 1 then d else d - 1) = rest'.length + 1 →
          ContainersAtFrom lines (rest'.length + 1) w'.children := by
        intro hdw
        have hw_rev : (v :: w :: rest').reverse[rest'.length]? = some w := by
          simp
        have hw_oc := hinv.2 rest'.length (by split at hdw <;> omega) w hw_rev
        have hw_cs0 := hw_oc.2.1
        have hattach_cs : ∀ (t : Tree), w' = { w with children := w.children ++ [t] } →
            (isContainer t.tag = true → ContainerRule lines t (rest'.length + 1)) →
            ContainersAtFrom lines (rest'.length + 2) t.children →
            ContainersAtFrom lines (rest'.length + 1) w'.children := by
          intro t hweq htr htcs
          rw [hweq]
          exact (containersAtFrom_append _ _ _ _).mpr ⟨hw_cs0, (containersAtFrom_singleton _ _ _).mpr ⟨htr, htcs⟩⟩
        have hclose_eq : (Bld.closeTop ⟨v :: w :: rest', out⟩).stack = w' :: rest' := hw'_st
        by_cases hdeq : d = rest'.length + 2
        · obtain ⟨hcr, _, htcs⟩ := hclose_rule hdeq
          have hv_oc := hinv.2 (rest'.length + 1) (by omega) v (by simp)
          have hv_ck := hv_oc.1
          cases hvk : v.kind with
          | quote =>
            simp only [Bld.closeTop, hvk, Bld.attach] at hclose_eq
            injection hclose_eq with hw_eq _
            exact hattach_cs _ hw_eq.symm (fun _ => by simpa [hvk] using hcr) (by simpa [hvk] using htcs)
          | list o =>
            simp only [Bld.closeTop, hvk, Bld.attach] at hclose_eq
            injection hclose_eq with hw_eq _
            exact hattach_cs _ hw_eq.symm (fun _ => by simpa [hvk] using hcr) (by simpa [hvk] using htcs)
          | item last =>
            simp only [Bld.closeTop, hvk, Bld.attach] at hclose_eq
            injection hclose_eq with hw_eq _
            exact hattach_cs _ hw_eq.symm (fun _ => by simpa [hvk] using hcr) (by simpa [hvk] using htcs)
          | _ => simp [isContainerKind, hvk] at hv_ck
        · have hvc := hleaf_top (by simp; omega) v (w :: rest') rfl
          cases hvk : v.kind with
          | quote | list _ | item _ => simp [isContainerKind, hvk] at hvc
          | fence _ =>
            simp only [Bld.closeTop, hvk, Bld.attach] at hclose_eq; injection hclose_eq with hw_eq _
            exact hattach_cs _ hw_eq.symm (fun h => by simp [Tree.tag, isContainer] at h) (containersAtFrom_nil _ _)
          | indented _ _ _ =>
            simp only [Bld.closeTop, hvk, Bld.attach] at hclose_eq; injection hclose_eq with hw_eq _
            exact hattach_cs _ hw_eq.symm (fun h => by simp [Tree.tag, isContainer] at h) (containersAtFrom_nil _ _)
          | math _ _ =>
            simp only [Bld.closeTop, hvk, Bld.attach] at hclose_eq; injection hclose_eq with hw_eq _
            exact hattach_cs _ hw_eq.symm (fun h => by simp [Tree.tag, isContainer] at h) (containersAtFrom_nil _ _)
          | html =>
            simp only [Bld.closeTop, hvk, Bld.attach] at hclose_eq; injection hclose_eq with hw_eq _
            exact hattach_cs _ hw_eq.symm (fun h => by simp [Tree.tag, isContainer] at h) (containersAtFrom_nil _ _)
          | para ls =>
            simp only [Bld.closeTop, hvk, Bld.paragraph] at hclose_eq
            have hw1 : ∃ w1, Bld.defsBlock v ls (definitionLines (ls.map (·.text))) ⟨w :: rest', out⟩ = ⟨w1 :: rest', out⟩ ∧
                w1.children = w.children := by
              unfold Bld.defsBlock; dsimp only
              cases ls[definitionLines (ls.map (·.text)) - 1]? with
              | none => exact ⟨w, rfl, rfl⟩
              | some last =>
                by_cases h0d : 0 < definitionLines (ls.map (·.text))
                · simp only [h0d, ↓reduceIte, Bld.mapTop]
                  exact ⟨bumpItem last.stop w, rfl, by unfold bumpItem; split <;> rfl⟩
                · simp only [h0d, ↓reduceIte]; exact ⟨w, rfl, rfl⟩
            obtain ⟨w1, hw1_eq, hw1_cs⟩ := hw1
            rw [hw1_eq] at hclose_eq
            unfold Bld.paraBlock at hclose_eq
            cases hdrop : ls.drop (definitionLines (ls.map (·.text))) with
            | nil =>
              rw [hdrop] at hclose_eq; simp only at hclose_eq
              injection hclose_eq with hw_eq _
              rw [← hw_eq, hw1_cs]; exact hw_cs0
            | cons first rest_ls =>
              rw [hdrop] at hclose_eq; simp only [Bld.attach] at hclose_eq
              injection hclose_eq with hw_eq _
              rw [← hw_eq]; simp only [hw1_cs]
              exact (containersAtFrom_append _ _ _ _).mpr ⟨hw_cs0, containersAtFrom_leaf lines _ _ rfl rfl⟩
      refine ⟨by rw [hw'_out]; exact hinv.1, fun p hp u hu => ?_⟩
      rw [hw'_st] at hu
      have hp_lt_d : p < d := by split at hp <;> omega
      have heff_inv : ∀ p0, p0 < rest'.length + 1 →
          effStop ((w' :: rest').take ((w' :: rest').length - p0)) =
          effStop ((v :: w :: rest').take ((v :: w :: rest').length - p0)) := by
        intro p0 hp0
        have h1 : (w' :: rest').length - p0 = (rest'.length - p0) + 1 := by simp; omega
        have h2 : (v :: w :: rest').length - p0 = (rest'.length - p0) + 2 := by simp; omega
        rw [h1, h2, List.take_succ_cons, List.take_succ_cons, List.take_succ_cons,
          effStop_cons, effStop_cons, effStop_cons, ← Nat.max_assoc, hw'_eff]
      by_cases hpw : p = rest'.length
      · subst hpw
        have huw' : u = w' := by
          have : (w' :: rest').reverse[rest'.length]? = some w' := by simp
          rw [this] at hu; exact (Option.some.inj hu).symm
        subst huw'
        have hw_rev : (v :: w :: rest').reverse[rest'.length]? = some w := by
          simp
        have hw_oc := hinv.2 rest'.length hp_lt_d w hw_rev
        obtain ⟨hw_ck0, _, _, k, hk, k', hk', hkk', hkept_k, htag_k, hmid, hw_ls, hw_st_ge, hw_st_lt, hc_k', hc_after, heff⟩ := hw_oc
        refine ⟨hw'_ck, hw'_cs (by omega), fun o hwk => Or.inl (hw'_list o (by
          cases h : w.kind <;> simp [h] at hw'_tag hwk
          · rw [hwk] at hw'_tag; simp [kindTag] at hw'_tag
          · rw [hwk] at hw'_tag; simp [kindTag] at hw'_tag; rw [hw'_tag]
          · rw [hwk] at hw'_tag; simp [kindTag] at hw'_tag
          · simp [isContainerKind, h] at hw_ck0
          · simp [isContainerKind, h] at hw_ck0
          · simp [isContainerKind, h] at hw_ck0
          · simp [isContainerKind, h] at hw_ck0
          · simp [isContainerKind, h] at hw_ck0)),
          k, hk, k', hk', hkk', hkept_k, by rw [hw'_tag]; exact htag_k, hmid,
          by rw [hw'_ls]; exact hw_ls, by rw [hw'_start]; exact hw_st_ge, by rw [hw'_start]; exact hw_st_lt,
          hc_k', hc_after, ?_⟩
        rw [hw'_st, heff_inv rest'.length (Nat.lt_succ_self _)]
        exact heff
      · have hp_lt_r : p < rest'.length := by omega
        have hu_orig : (v :: w :: rest').reverse[p]? = some u := by
          simp only [List.reverse_cons, List.append_assoc] at hu ⊢
          rw [List.getElem?_append_left (by simp; omega)] at hu ⊢
          exact hu
        have hu_oc := hinv.2 p hp_lt_d u hu_orig
        obtain ⟨hu_ck, hu_cs, hu_list, k, hk, k', hk', hkk', hkept_k, htag_k, hmid, hu_ls, hu_st_ge, hu_st_lt, hc_k', hc_after, heff⟩ := hu_oc
        refine ⟨hu_ck, hu_cs, fun o huk => Or.inr (by rw [hw'_st]; simp; omega),
          k, hk, k', hk', hkk', hkept_k, htag_k, hmid, hu_ls, hu_st_ge, hu_st_lt, hc_k', hc_after, ?_⟩
        rw [hw'_st, heff_inv p (by omega)]
        exact heff

theorem contInvAt_closeAll (lines : List (List Char)) (d pos : Nat) (bl : Bld)
    (hpre : PreInv pos bl) (hgood : BldGoodStack bl.stack)
    (hinv : ContInvAt lines lines.length d bl) (hle : d ≤ bl.stack.length) (hle1 : bl.stack.length ≤ d + 1)
    (hleaf_top : d < bl.stack.length → ∀ v rest, bl.stack = v :: rest → isContainerKind v.kind = false) :
    OutContOK lines bl.closeAll.out := by
  induction bl using Bld.closeAll.induct generalizing d with
  | case1 bl hb =>
    rw [Bld.closeAll]; simp only [hb, dite_true]; exact hinv.1
  | case2 bl hb ih =>
    rw [Bld.closeAll]; simp only [hb, dite_false]
    have hpre' : PreInv pos bl.closeTop := by
      have hi := close_inv (hpre.inv ⟨pos, pos, []⟩ rfl (Nat.le_refl _))
      refine ⟨hi.stack, fun n hn => ?_⟩
      obtain ⟨hk, _, _⟩ := hi.nodes n hn
      have hs : n.stop = pos := hi.phase n hn
      exact ⟨by simpa [frontier, hs] using hk, hs⟩
    have hgood' := bldGoodStack_closeTop_pub bl hgood
    have hinv' := contInvAt_closeTop lines lines.length d pos bl (Nat.le_refl _) hpre hgood hinv hle hb hleaf_top
      (fun _ => Or.inl rfl)
    have hlen' : bl.closeTop.stack.length = bl.stack.length - 1 := by
      cases hs : bl.stack with
      | nil => exact absurd hs hb
      | cons v rest =>
        simp only [Bld.closeTop, hs, List.length_cons, Nat.add_sub_cancel]
        cases v.kind <;> simp [Bld.attach_length, Bld.paragraph_length]
    apply ih (if d < bl.stack.length then d else d - 1) hpre' hgood' hinv'
    · split <;> omega
    · split <;> omega
    · intro hlt; exfalso; split at hlt <;> omega

theorem contInvAt_closes (lines : List (List Char)) (n : Nat) (hn : n < lines.length)
    (c : Ctx) (hcls : c.ls = lineStart lines n) :
    ∀ (closes : List Event) (d : Nat) (bl : Bld),
    (∀ e ∈ closes, e = .close) →
    PreInv c.ls bl →
    BldGoodStack bl.stack →
    ContInvAt lines n d bl →
    d ≤ bl.stack.length →
    bl.stack.length ≤ d + 1 →
    (d < bl.stack.length → ∀ v rest, bl.stack = v :: rest → isContainerKind v.kind = false) →
    closes.length ≤ bl.stack.length →
    kept lines n ≤ bl.stack.length - closes.length →
    PreInv c.ls (bl.applyAll c closes) ∧
    BldGoodStack (bl.applyAll c closes).stack ∧
    (bl.applyAll c closes).stack.length = bl.stack.length - closes.length ∧
    ContInvAt lines n (min d (bl.stack.length - closes.length)) (bl.applyAll c closes)
  | [], d, bl, _, hpre, hgood, hinv, hle, _, _, _, _ => by
    simp only [Bld.applyAll, List.foldl_nil, List.length_nil, Nat.sub_zero, Nat.min_eq_left hle]
    exact ⟨hpre, hgood, trivial, hinv⟩
  | e :: rest, d, bl, hcl, hpre, hgood, hinv, hle, hle1, hleaf_top, hcl_le, hkept_le => by
    have he : e = .close := hcl e List.mem_cons_self
    subst he
    have hne : bl.stack ≠ [] := by intro h0; rw [h0] at hcl_le; simp at hcl_le
    have hpre' : PreInv c.ls bl.closeTop := by
      have hi := close_inv (hpre.inv ⟨c.ls, c.ls, []⟩ rfl (Nat.le_refl _))
      refine ⟨hi.stack, fun m hm => ?_⟩
      obtain ⟨hk, _, _⟩ := hi.nodes m hm
      have hs : m.stop = c.ls := hi.phase m hm
      exact ⟨by simpa [frontier, hs] using hk, hs⟩
    have hgood' := bldGoodStack_closeTop_pub bl hgood
    have hlen' : bl.closeTop.stack.length = bl.stack.length - 1 := by
      cases hs : bl.stack with
      | nil => exact absurd hs hne
      | cons v rs =>
        simp only [Bld.closeTop, hs, List.length_cons, Nat.add_sub_cancel]
        cases v.kind <;> simp [Bld.attach_length, Bld.paragraph_length]
    have hinv' := contInvAt_closeTop lines n d c.ls bl (by omega) hpre hgood hinv hle hne hleaf_top
      (fun hdeq => Or.inr (by simp at hkept_le; omega))
    have hstep := contInvAt_closes lines n hn c hcls rest (if d < bl.stack.length then d else d - 1) bl.closeTop
      (fun x hx => hcl x (List.mem_cons_of_mem _ hx)) hpre' hgood' hinv'
      (by split <;> omega) (by split <;> omega)
      (fun hlt => by exfalso; split at hlt <;> omega)
      (by simp at hcl_le ⊢; omega) (by simp at hkept_le ⊢; omega)
    simp only [Bld.applyAll, List.foldl_cons, Bld.apply] at hstep ⊢
    refine ⟨hstep.1, hstep.2.1, by rw [hstep.2.2.1, hlen']; simp; omega, ?_⟩
    have hmin_eq : min (if d < bl.stack.length then d else d - 1) (bl.closeTop.stack.length - rest.length) =
        min d (bl.stack.length - (Event.close :: rest).length) := by
      rw [hlen']; simp; split <;> omega
    rw [hmin_eq] at hstep
    exact hstep.2.2.2

private theorem below_children_last_le : ∀ {out : List Tree} {v : Node} {ns : List Node} {pos : Nat},
    v.start ≤ pos → Below out v ns →
    ∀ u ∈ ns, (u.children.getLast?.map Tree.stop).getD 0 ≤ pos
  | _, _, [], _, _, _, _, hu => by simp at hu
  | _, _, w :: ws, pos, hvle, ⟨hwle, hfits, hbelow⟩, u, hu => by
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact Nat.le_trans (fits_last_stop_le hfits) hvle
    · exact below_children_last_le (Nat.le_trans hwle hvle) hbelow u hu'

theorem stackOK_children_last_le {pos : Nat} {out : List Tree} {ns : List Node}
    (hst : StackOK pos out ns) (hnd : ∀ u ∈ ns, NodeOK u pos ∧ u.stop = pos) :
    ∀ u ∈ ns, (u.children.getLast?.map Tree.stop).getD 0 ≤ pos := by
  cases ns with
  | nil => intro _ hu; simp at hu
  | cons v vs =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact fits_last_stop_le hst.1
    · have hvle : v.start ≤ pos := by
        have h1 := (hnd v List.mem_cons_self).1.2.1
        have h2 := (hnd v List.mem_cons_self).2
        omega
      exact below_children_last_le hvle hst.2 u hu'

theorem nodeEffStop_le_of_preInv {pos : Nat} {bl : Bld} (hpre : PreInv pos bl) :
    ∀ u ∈ bl.stack, nodeEffStop u ≤ pos := by
  have hcs := stackOK_children_last_le hpre.1 hpre.2
  intro u hu
  obtain ⟨⟨_, _, hkind⟩, hstop⟩ := hpre.2 u hu
  have hcu := hcs u hu
  cases huk : u.kind with
  | para ls =>
    simp only [nodeEffStop, huk]
    cases hgl : ls.getLast? with
    | none => simp
    | some l =>
      simp only [Option.map_some, Option.getD_some]
      exact para_lines_le hkind ls huk l (List.mem_of_getLast? hgl)
  | quote => simp only [nodeEffStop, huk]; omega
  | fence _ => simp only [nodeEffStop, huk]; omega
  | math _ _ => simp only [nodeEffStop, huk]; omega
  | html => simp only [nodeEffStop, huk]; omega
  | indented last _ _ =>
    simp only [nodeEffStop, huk]
    simp only [KindOK, huk] at hkind; omega
  | item last =>
    simp only [nodeEffStop, huk]
    simp only [KindOK, huk] at hkind
    cases hgl : u.children.getLast? with
    | none => simp only [Option.map_none, Option.getD_none]; omega
    | some t => rw [hgl] at hcu; simp only [Option.map_some, Option.getD_some] at hcu ⊢; omega
  | list _ => simp only [nodeEffStop, huk]; exact hcu

theorem effStop_take_le_of_preInv {pos : Nat} {bl : Bld} (hpre : PreInv pos bl) (k : Nat) :
    effStop (bl.stack.take k) ≤ pos :=
  effStop_le_of_all fun u hu => nodeEffStop_le_of_preInv hpre u (List.mem_of_mem_take hu)

theorem stackAbs_length_eq {st : State} {bl : Bld} (hcorr : stackAbs bl = absOf st) :
    bl.stack.length = st.containers.length + (if st.leaf == .none then 0 else 1) := by
  have := congrArg List.length hcorr
  simp only [stackAbs, absOf, List.length_map, List.length_append, List.length_reverse] at this
  cases h : st.leaf <;> simp [leafAbs, h] at this ⊢ <;> omega

theorem stackAbs_leaf_top {st : State} {bl : Bld} (hcorr : stackAbs bl = absOf st)
    (hl : st.leaf ≠ .none) :
    ∀ v rest, bl.stack = v :: rest → isContainerKind v.kind = false := by
  intro v rest hst
  rw [stackAbs, hst, List.map_cons, absOf] at hcorr
  cases hlf : st.leaf with
  | none => exact absurd hlf hl
  | para _ | fence _ _ _ | indented | math | html _ =>
    simp only [hlf, leafAbs, List.singleton_append] at hcorr
    injection hcorr with h1 _
    cases hvk : v.kind <;> simp [nodeAbs, hvk, isContainerKind] at h1 ⊢

theorem stackAbs_rev_tag {st : State} {bl : Bld} (hcorr : stackAbs bl = absOf st)
    (p : Nat) (hp : p < st.containers.length) (u : Node) (hu : bl.stack.reverse[p]? = some u) :
    (st.containers[p]?.map tagOf) = some (kindTag u.kind) ∧
    (st.containers[p]? = some .quote ↔ u.kind = .quote) := by
  have hrev := congrArg List.reverse hcorr
  simp only [stackAbs, absOf, ← List.map_reverse, List.reverse_append, List.reverse_reverse] at hrev
  have hidx := congrArg (fun l => l[p]?) hrev
  simp only [List.getElem?_map, hu, Option.map_some] at hidx
  rw [List.getElem?_append_left (by simp; omega)] at hidx
  simp only [List.getElem?_map] at hidx
  cases hc : st.containers[p]? with
  | none => rw [hc] at hidx; simp at hidx
  | some c =>
    rw [hc] at hidx; simp only [Option.map_some, Option.some.injEq] at hidx
    cases c with
    | quote =>
      cases huk : u.kind <;> simp [cAbs, nodeAbs, huk, tagOf, kindTag] at hidx ⊢
    | list K =>
      cases huk : u.kind <;> simp [cAbs, nodeAbs, huk, tagOf, kindTag] at hidx ⊢
      exact hidx.symm
    | item _ _ =>
      cases huk : u.kind <;> simp [cAbs, nodeAbs, huk, tagOf, kindTag] at hidx ⊢

theorem stackAbs_keepsBlank_top {st : State} {bl : Bld} (hcorr : stackAbs bl = absOf st)
    (hkb : keepsBlank st.leaf = true) :
    ∃ v rest, bl.stack = v :: rest ∧
      (v.kind = .html ∨ (∃ ls, v.kind = .fence ls) ∨ (∃ cl ls, v.kind = .math cl ls)) := by
  cases hst : bl.stack with
  | nil =>
    rw [stackAbs, hst, List.map_nil, absOf] at hcorr
    cases hlf : st.leaf <;> simp [keepsBlank, hlf, leafAbs] at hkb hcorr
  | cons v rest =>
    refine ⟨v, rest, rfl, ?_⟩
    rw [stackAbs, hst, List.map_cons, absOf] at hcorr
    cases hlf : st.leaf <;> simp [keepsBlank, hlf, leafAbs] at hkb hcorr
    · cases hvk : v.kind <;> simp [nodeAbs, hvk] at hcorr; exact Or.inr (Or.inl ⟨_, rfl⟩)
    · cases hvk : v.kind <;> simp [nodeAbs, hvk] at hcorr; exact Or.inr (Or.inr ⟨_, _, rfl⟩)
    · cases hvk : v.kind <;> simp [nodeAbs, hvk] at hcorr; exact Or.inl rfl

theorem stackAbs_no_keepsBlank_top {st : State} {bl : Bld} (hcorr : stackAbs bl = absOf st)
    (hkb : keepsBlank st.leaf = false) :
    st.leaf = .none ∨
    ∃ v rest, bl.stack = v :: rest ∧
      ((∃ ls, v.kind = .para ls) ∨ (∃ l ls bs, v.kind = .indented l ls bs)) := by
  cases hlf : st.leaf with
  | none => exact Or.inl rfl
  | fence _ _ _ | math | html _ => simp [keepsBlank, hlf] at hkb
  | para _ =>
    right
    cases hst : bl.stack with
    | nil => rw [stackAbs, hst, List.map_nil, absOf, hlf, leafAbs] at hcorr; simp at hcorr
    | cons v rest =>
      refine ⟨v, rest, rfl, Or.inl ?_⟩
      rw [stackAbs, hst, List.map_cons, absOf, hlf, leafAbs] at hcorr
      injection hcorr with h1 _
      cases hvk : v.kind <;> simp [nodeAbs, hvk] at h1
      exact ⟨_, rfl⟩
  | indented =>
    right
    cases hst : bl.stack with
    | nil => rw [stackAbs, hst, List.map_nil, absOf, hlf, leafAbs] at hcorr; simp at hcorr
    | cons v rest =>
      refine ⟨v, rest, rfl, Or.inr ?_⟩
      rw [stackAbs, hst, List.map_cons, absOf, hlf, leafAbs] at hcorr
      injection hcorr with h1 _
      cases hvk : v.kind <;> simp [nodeAbs, hvk] at h1
      exact ⟨_, _, _, rfl⟩

theorem stackAbs_para_top {st : State} {bl : Bld} (hcorr : stackAbs bl = absOf st)
    {d : Defs} (hlf : st.leaf = .para d) :
    ∃ v rest ls, bl.stack = v :: rest ∧ v.kind = .para ls ∧ paraDefs ls = d := by
  cases hst : bl.stack with
  | nil => rw [stackAbs, hst, List.map_nil, absOf, hlf, leafAbs] at hcorr; simp at hcorr
  | cons v rest =>
    rw [stackAbs, hst, List.map_cons, absOf, hlf, leafAbs] at hcorr
    injection hcorr with h1 _
    cases hvk : v.kind <;> simp [nodeAbs, hvk] at h1
    exact ⟨v, rest, _, rfl, hvk, h1⟩

def isStopSensitive : Kind → Bool
  | .quote | .fence _ | .math _ _ | .html => true
  | _ => false

theorem nodeEffStop_endLine_eq (le : Nat) (u : Node) (hns : isStopSensitive u.kind = false) :
    nodeEffStop { u with stop := le } = nodeEffStop u := by
  cases huk : u.kind <;> simp [isStopSensitive, huk, nodeEffStop] at hns ⊢

theorem nodeEffStop_endLine_ge (le : Nat) (u : Node) (hs : isStopSensitive u.kind = true) :
    le ≤ nodeEffStop { u with stop := le } := by
  cases huk : u.kind <;> simp [isStopSensitive, huk, nodeEffStop] at hs ⊢
  exact Nat.le_max_left _ _

theorem effStop_map_endLine_unchanged (le : Nat) : ∀ (ns : List Node),
    (∀ u ∈ ns, isStopSensitive u.kind = false) →
    effStop (ns.map fun u => { u with stop := le }) = effStop ns
  | [], _ => rfl
  | u :: us, hall => by
    simp only [List.map_cons, effStop_cons]
    rw [nodeEffStop_endLine_eq le u (hall u List.mem_cons_self),
        effStop_map_endLine_unchanged le us (fun x hx => hall x (List.mem_cons_of_mem _ hx))]

theorem effStop_map_endLine_ge (le : Nat) : ∀ (ns : List Node),
    (∃ u ∈ ns, isStopSensitive u.kind = true) →
    le ≤ effStop (ns.map fun u => { u with stop := le })
  | [], ⟨_, hu, _⟩ => by simp at hu
  | u :: us, ⟨x, hx, hs⟩ => by
    simp only [List.map_cons, effStop_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Nat.le_trans (nodeEffStop_endLine_ge le x hs) (Nat.le_max_left _ _)
    · exact Nat.le_trans (effStop_map_endLine_ge le us ⟨x, hx', hs⟩) (Nat.le_max_right _ _)

theorem leafOpen_not_mem_setext {b : List Char} {es : List Event} (h : LeafOpen b es) (lv : Nat) :
    Event.setext lv ∉ es := by
  cases h <;> simp

private theorem roomEvents_append_ne_setext (l : Line) (item : Option ListKind) (e : Event) (rest : List Event) (lv : Nat)
    (hne : e ≠ .setext lv) : l.roomEvents item ++ e :: rest ≠ [.setext lv] := by
  intro h
  cases hre : l.roomEvents item with
  | nil => rw [hre] at h; simp at h; exact hne h.1
  | cons x xs =>
    have hx : x = .close := roomEvents_close l item x (by rw [hre]; exact List.mem_cons_self)
    rw [hre, hx] at h; simp at h

private theorem closeEvents_ne_setext (l : Line) (lv : Nat) : l.closeEvents ≠ [.setext lv] := by
  intro h
  have := closeEvents_close l (.setext lv) (by rw [h]; exact List.mem_cons_self)
  cases this

private theorem close_room_append_ne_setext (l : Line) (e : Event) (rest : List Event) (lv : Nat)
    (hne : e ≠ .setext lv) : l.closeEvents ++ l.closeUnmatched.roomEvents none ++ e :: rest ≠ [.setext lv] := by
  intro h
  rw [List.append_assoc] at h
  cases hce : l.closeEvents with
  | nil => rw [hce, List.nil_append] at h; exact roomEvents_append_ne_setext _ _ _ _ lv hne h
  | cons x xs =>
    have hx := closeEvents_close l x (by rw [hce]; exact List.mem_cons_self)
    rw [hce, hx] at h; simp at h

theorem openBlocks_setext_hasText (b : List Char) (lc : Bool) (l : Line) (c : Cur) (pt op fi : Bool) (lv : Nat)
    (h : (openBlocks b lc l c pt op fi).2 = [.setext lv]) :
    ∃ d, l.state.leaf = .para d ∧ d.hasText = true := by
  unfold openBlocks at h
  dsimp only at h
  split at h
  · split at h
    · exact absurd h (roomEvents_append_ne_setext _ _ _ _ lv (by intro he; cases he))
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · exact absurd h (closeEvents_ne_setext _ lv)
          · exact absurd h (close_room_append_ne_setext _ _ _ lv (by intro he; cases he))
  · split at h
    · dsimp only at h; rw [List.append_assoc] at h
      exact absurd h (roomEvents_append_ne_setext _ _ _ _ lv (by intro he; cases he))
    · split at h
      · exact absurd h (roomEvents_append_ne_setext _ _ _ _ lv (by intro he; cases he))
      · split at h
        · exact absurd h (roomEvents_append_ne_setext _ _ _ _ lv (by intro he; cases he))
        · split at h
          · exact absurd h (roomEvents_append_ne_setext _ _ _ _ lv (by intro he; cases he))
          · exact absurd h (roomEvents_append_ne_setext _ _ _ _ lv (by intro he; cases he))
          · split at h
            · dsimp only at h; split at h
              · exact absurd h (roomEvents_append_ne_setext _ _ _ _ lv (by intro he; cases he))
              · exact absurd h (roomEvents_append_ne_setext _ _ _ _ lv (by intro he; cases he))
            · split at h
              · rename_i hcond
                simp only [Bool.and_eq_true] at hcond
                cases hlf : l.state.leaf with
                | para d => rw [hlf] at hcond; exact ⟨d, rfl, hcond.2⟩
                | _ => rw [hlf] at hcond; simp [Leaf.hasText] at hcond
              · split at h
                · exact absurd h (roomEvents_append_ne_setext _ _ _ _ lv (by intro he; cases he))
                · split at h
                  · dsimp only at h
                    cases hre : l.roomEvents _ with
                    | nil =>
                      rw [hre, List.nil_append] at h
                      split at h <;> simp at h
                    | cons x xs =>
                      have hx := roomEvents_close l _ x (by rw [hre]; exact List.mem_cons_self)
                      rw [hre, hx] at h; simp at h
                  · split at h
                    · simp at h
                    · split at h
                      · simp at h
                      · split at h
                        · exact absurd h (closeEvents_ne_setext _ lv)
                        · exact absurd h (close_room_append_ne_setext _ _ _ lv (by intro he; cases he))

theorem advance_setext_hasText (st : State) (b : List Char) (lv : Nat)
    (hevs : (advance st b).2 = [.setext lv]) :
    ∃ d, st.leaf = .para d ∧ d.hasText = true := by
  unfold advance at hevs
  dsimp only at hevs
  generalize hmc : matchContainers b st.containers ⟨0, 0, false⟩ 0 = mc at hevs
  by_cases hm : (mc.2 == st.containers.length) = true
  · simp only [hm, ↓reduceIte] at hevs
    have hle_ne : ∀ e ∈ leafEvents b st mc.1, e ≠ .setext lv := by
      unfold leafEvents
      cases st.leaf <;> simp <;>
        (try by_cases h4 : 4 ≤ indentOf b mc.1 <;> simp [h4]) <;>
        (try by_cases hbl : blankAt b mc.1 = true <;> simp [hbl]) <;>
        repeat (first | split <;> simp | intro _ _; split <;> simp)
    cases hls : leafStep b st mc.1 with
    | inl o =>
      cases o <;> simp only [hls] at hevs <;>
        exact absurd rfl (hle_ne (.setext lv) (by rw [hevs]; exact List.mem_cons_self))
    | inr st1 =>
      simp only [hls] at hevs
      have hob : (openBlocks b (!true && st1.leaf.isPara) ⟨st1, mc.2, true⟩ mc.1 st1.leaf.isPara
          (true && st1.leaf.isPara) false).2 = [.setext lv] := by
        cases hle : leafEvents b st mc.1 with
        | nil => rw [hle, List.nil_append] at hevs; exact hevs
        | cons x xs =>
          rw [hle, List.cons_append] at hevs
          injection hevs with hx _
          exact absurd hx (hle_ne x (by rw [hle]; exact List.mem_cons_self))
      obtain ⟨d, hd, hht⟩ := openBlocks_setext_hasText _ _ _ _ _ _ _ lv hob
      have hleaf_eq : st1.leaf = st.leaf ∨ st1.leaf = .none := by
        unfold leafStep at hls
        cases hlf : st.leaf <;> simp [hlf] at hls
        · subst hls; exact Or.inr hlf
        · split at hls
          · injection hls with h1; rw [← h1]; exact Or.inr rfl
          · injection hls with h1; rw [← h1]; exact Or.inl hlf
        · split at hls <;> simp at hls
        · split at hls <;> simp at hls
        · split at hls
          · injection hls with h1; rw [← h1]; exact Or.inr rfl
          · split at hls <;> simp at hls
        · split at hls
          · simp at hls
          · injection hls with h1; rw [← h1]; exact Or.inr rfl
      rcases hleaf_eq with h1 | h2
      · rw [h1] at hd; exact ⟨d, hd, hht⟩
      · rw [h2] at hd; cases hd
  · simp only [hm, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hevs
    exact openBlocks_setext_hasText _ _ _ _ _ _ _ lv hevs

private theorem openBlocks_head_not_leaf (b : List Char) (lc : Bool) (l : Line) (c : Cur)
    (ml pt op : Bool) (hpt : PT b c) (hlok : LOK l)
    (hop_ok : op = true → l.unmatched = false ∧ LastQI l.state.containers ∧ pt = false) :
    (∀ p q lo sh, (openBlocks b lc l c ml pt op).2 ≠ [.code p q lo sh]) ∧
    ((openBlocks b lc l c ml pt op).2 ≠ [.fenceEnd]) ∧
    ((openBlocks b lc l c ml pt op).2 ≠ [.htmlEnd]) ∧
    (∀ p q lo e, (openBlocks b lc l c ml pt op).2 ≠ [.mathLine p q lo, .mathEnd e]) := by
  have hsp := openBlocks_split b lc l c ml pt op hpt hlok hop_ok
  have hne : ∀ (es : List Event),
      (∀ p q, es ≠ [.paraLine p q]) →
      (∀ lv, es ≠ [.setext lv]) →
      (es = [.code 0 0 0 false] ∨ True) →
      (∀ closes pushes leafEvs,
        es = closes ++ pushes ++ leafEvs →
        (∀ e ∈ closes, e = .close) →
        (∀ e ∈ pushes, isPush e = true ∧ isPushPosLt b e) →
        LeafOpen b leafEvs →
        False) →
      (openBlocks b lc l c ml pt op).2 = es → False := by
    intro es h1 h2 _ h3 heq
    rcases hsp with ⟨_, _, _, ⟨_, p, q, hpl⟩ | ⟨_, _, lv, hse⟩⟩ | ⟨closes, pushes, leafEvs, hevs, hcl, _, _, _, hp, _, hlo, _, _⟩
    · rw [heq] at hpl; exact h1 p q hpl
    · rw [heq] at hse; exact h2 lv hse
    · rw [heq] at hevs; exact h3 closes pushes leafEvs hevs hcl hp hlo
  have h_no_split : ∀ (e0 : Event) (tl : List Event),
      e0 ≠ .close → isPush e0 = false →
      (∀ leafEvs, LeafOpen b leafEvs → leafEvs ≠ e0 :: tl) →
      ∀ closes pushes leafEvs,
        e0 :: tl = closes ++ pushes ++ leafEvs →
        (∀ e ∈ closes, e = .close) →
        (∀ e ∈ pushes, isPush e = true ∧ isPushPosLt b e) →
        LeafOpen b leafEvs → False := by
    intro e0 tl hnc hnp hnl closes pushes leafEvs hevs hcl hp hlo
    cases closes with
    | cons x xs =>
      have hx := hcl x List.mem_cons_self
      rw [hx] at hevs; simp at hevs; exact hnc hevs.1
    | nil =>
      cases pushes with
      | cons x xs =>
        have hx := (hp x List.mem_cons_self).1
        simp at hevs; rw [← hevs.1] at hx; rw [hnp] at hx; simp at hx
      | nil =>
        simp at hevs; exact hnl leafEvs hlo hevs.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q lo sh h
    exact hne _ (by intros; simp) (by intros; simp) (Or.inr trivial)
      (h_no_split _ _ (by intro h0; cases h0) rfl (fun le hlo => by cases hlo <;> simp)) h
  · intro h
    exact hne _ (by intros; simp) (by intros; simp) (Or.inr trivial)
      (h_no_split _ _ (by intro h0; cases h0) rfl (fun le hlo => by cases hlo <;> simp)) h
  · intro h
    exact hne _ (by intros; simp) (by intros; simp) (Or.inr trivial)
      (h_no_split _ _ (by intro h0; cases h0) rfl (fun le hlo => by cases hlo <;> simp)) h
  · intro p q lo e h
    exact hne _ (by intros; simp) (by intros; simp) (Or.inr trivial)
      (h_no_split _ _ (by intro h0; cases h0) rfl (fun le hlo => by cases hlo <;> simp)) h

theorem advance_leafCont_leaf (st : State) (b : List Char) :
    (∀ p q, (advance st b).2 = [.paraLine p q] → ∃ d, st.leaf = .para d) ∧
    (∀ p q lo sh, (advance st b).2 = [.code p q lo sh] →
      st.leaf = .indented ∨ ∃ ch n ind, st.leaf = .fence ch n ind) ∧
    ((advance st b).2 = [.fenceEnd] → ∃ ch n ind, st.leaf = .fence ch n ind) ∧
    ((advance st b).2 = [.htmlEnd] → ∃ h, st.leaf = .html h) ∧
    (∀ p q lo, (advance st b).2 = [.mathLine p q lo] → st.leaf = .math) ∧
    (∀ p q lo e, (advance st b).2 = [.mathLine p q lo, .mathEnd e] → st.leaf = .math) := by
  have hob_only : ∀ (lc : Bool) (l : Line) (c : Cur) (ml pt : Bool),
      PT b c → LOK l →
      (∀ p q, (openBlocks b lc l c ml pt false).2 = [.paraLine p q] → lc = true ∨ pt = true) := by
    intro lc l c ml pt hpt hlok p q h
    have hsp := openBlocks_split b lc l c ml pt false hpt hlok (by intro hf; simp at hf)
    rcases hsp with ⟨_, _, _, ⟨h1, _, _, _⟩ | ⟨_, _, lv, heq⟩⟩ | ⟨closes, pushes, leafEvs, hevs, hcl, _, _, _, hp, _, hlo, _, _⟩
    · exact h1
    · rw [h] at heq; simp at heq
    · rw [h] at hevs
      have hmem : Event.paraLine p q ∈ closes ++ pushes ++ leafEvs := by rw [← hevs]; exact List.mem_cons_self
      rcases List.mem_append.mp hmem with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact absurd (hcl _ h1) (by intro hx; cases hx)
        · have := (hp _ h2).1; simp [isPush] at this
      · cases hlo <;> simp at h3
  have hle_props : ∀ c,
      (∀ p q, Event.paraLine p q ∉ leafEvents b st c) ∧
      (∀ p q lo sh, Event.code p q lo sh ∈ leafEvents b st c →
        st.leaf = .indented ∨ ∃ ch n ind, st.leaf = .fence ch n ind) ∧
      (Event.fenceEnd ∈ leafEvents b st c → ∃ ch n ind, st.leaf = .fence ch n ind) ∧
      (Event.htmlEnd ∈ leafEvents b st c → ∃ h, st.leaf = .html h) ∧
      (∀ p q lo, Event.mathLine p q lo ∈ leafEvents b st c → st.leaf = .math) ∧
      (∀ e, Event.mathEnd e ∈ leafEvents b st c → st.leaf = .math) := by
    intro c
    unfold leafEvents
    cases hlf : st.leaf <;> simp <;>
      (try by_cases h4 : 4 ≤ indentOf b c <;> simp [h4]) <;>
      (try by_cases hbl : blankAt b c = true <;> simp [hbl]) <;>
      (repeat (first | split <;> simp | constructor))
  unfold advance
  dsimp only
  generalize hmc : matchContainers b st.containers ⟨0, 0, false⟩ 0 = mc
  have hpt : PT b mc.1 := by
    rw [← hmc]; exact pt_matchContainers b st.containers ⟨0, 0, false⟩ 0 ⟨fun h => by simp at h, Nat.zero_le _⟩
  have hle : mc.2 ≤ st.containers.length := by
    rw [← hmc]; have := matchContainers_le b st.containers ⟨0, 0, false⟩ 0; omega
  have hlok_t : LOK ⟨st, mc.2, true⟩ := ⟨fun _ => hle, fun h => by simp at h⟩
  have hlp := hle_props mc.1
  by_cases hm : (mc.2 == st.containers.length) = true
  · simp only [hm, ↓reduceIte]
    cases hls : leafStep b st mc.1 with
    | inl o =>
      cases o <;> dsimp only <;>
        exact ⟨fun p q h => absurd (by rw [h]; exact List.mem_cons_self) (hlp.1 p q),
          fun p q lo sh h => hlp.2.1 p q lo sh (by rw [h]; exact List.mem_cons_self),
          fun h => hlp.2.2.1 (by rw [h]; exact List.mem_cons_self),
          fun h => hlp.2.2.2.1 (by rw [h]; exact List.mem_cons_self),
          fun p q lo h => hlp.2.2.2.2.1 p q lo (by rw [h]; exact List.mem_cons_self),
          fun p q lo e h => hlp.2.2.2.2.2 e (by rw [h]; simp)⟩
    | inr st1 =>
      dsimp only
      have hst1_len : st1.containers.length = st.containers.length := by
        unfold leafStep at hls
        cases hlf : st.leaf <;> simp [hlf] at hls
        · subst hls; rfl
        · split at hls <;> (injection hls with h1; rw [← h1])
        · split at hls <;> simp at hls
        · split at hls <;> simp at hls
        · split at hls
          · injection hls with h1; rw [← h1]
          · split at hls <;> simp at hls
        · split at hls
          · simp at hls
          · injection hls with h1; rw [← h1]
      have hst1_leaf : st1.leaf = st.leaf ∨ st1.leaf = .none := by
        unfold leafStep at hls
        cases hlf : st.leaf <;> simp [hlf] at hls
        · subst hls; exact Or.inr hlf
        · split at hls
          · injection hls with h1; rw [← h1]; exact Or.inr rfl
          · injection hls with h1; rw [← h1]; exact Or.inl hlf
        · split at hls <;> simp at hls
        · split at hls <;> simp at hls
        · split at hls
          · injection hls with h1; rw [← h1]; exact Or.inr rfl
          · split at hls <;> simp at hls
        · split at hls
          · simp at hls
          · injection hls with h1; rw [← h1]; exact Or.inr rfl
      have hlok1 : LOK ⟨st1, mc.2, true⟩ := ⟨fun _ => by dsimp; omega, fun h => by simp at h⟩
      have hnot := openBlocks_head_not_leaf b (!true && st1.leaf.isPara) ⟨st1, mc.2, true⟩ mc.1
        st1.leaf.isPara (true && st1.leaf.isPara) false hpt hlok1 (by intro hf; simp at hf)
      have hle_eq_nil_or_close : ∀ e ∈ leafEvents b st mc.1, e = .close := by
        unfold leafStep at hls; unfold leafEvents
        cases hlf : st.leaf <;> simp [hlf] at hls ⊢
        · split at hls <;> simp_all
        · split at hls <;> simp at hls
        · split at hls
          · simp_all
          · split at hls <;> simp at hls
        · split at hls
          · simp at hls
          · rename_i hni
            have h1 : ¬(4 ≤ indentOf b mc.1) := fun h => hni (Or.inl h)
            have h2 : ¬(blankAt b mc.1 = true) := fun h => hni (Or.inr h)
            simp [h1, h2]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p q h
        have hob : (openBlocks b (!true && st1.leaf.isPara) ⟨st1, mc.2, true⟩ mc.1
            st1.leaf.isPara (true && st1.leaf.isPara) false).2 = [.paraLine p q] := by
          cases hle0 : leafEvents b st mc.1 with
          | nil => rw [hle0, List.nil_append] at h; exact h
          | cons x xs =>
            rw [hle0, List.cons_append] at h; injection h with hx _
            have := hle_eq_nil_or_close x (by rw [hle0]; exact List.mem_cons_self); rw [this] at hx; cases hx
        have hor := hob_only _ _ _ _ _ hpt hlok1 p q hob
        simp only [Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, false_or] at hor
        rcases hst1_leaf with h1 | h2
        · rw [h1] at hor; cases hlf : st.leaf <;> simp [hlf, Leaf.isPara] at hor; exact ⟨_, rfl⟩
        · rw [h2] at hor; simp [Leaf.isPara] at hor
      · intro p q lo sh h
        cases hle0 : leafEvents b st mc.1 with
        | nil => rw [hle0, List.nil_append] at h; exact absurd h (hnot.1 p q lo sh)
        | cons x xs =>
          rw [hle0, List.cons_append] at h; injection h with hx _
          have := hle_eq_nil_or_close x (by rw [hle0]; exact List.mem_cons_self); rw [this] at hx; cases hx
      · intro h
        cases hle0 : leafEvents b st mc.1 with
        | nil => rw [hle0, List.nil_append] at h; exact absurd h hnot.2.1
        | cons x xs =>
          rw [hle0, List.cons_append] at h; injection h with hx _
          have := hle_eq_nil_or_close x (by rw [hle0]; exact List.mem_cons_self); rw [this] at hx; cases hx
      · intro h
        cases hle0 : leafEvents b st mc.1 with
        | nil => rw [hle0, List.nil_append] at h; exact absurd h hnot.2.2.1
        | cons x xs =>
          rw [hle0, List.cons_append] at h; injection h with hx _
          have := hle_eq_nil_or_close x (by rw [hle0]; exact List.mem_cons_self); rw [this] at hx; cases hx
      · intro p q lo h
        cases hle0 : leafEvents b st mc.1 with
        | nil =>
          rw [hle0, List.nil_append] at h
          have hsp := openBlocks_split b (!true && st1.leaf.isPara) ⟨st1, mc.2, true⟩ mc.1
            st1.leaf.isPara (true && st1.leaf.isPara) false hpt hlok1 (by intro hf; simp at hf)
          rcases hsp with ⟨_, _, _, ⟨_, _, _, hpl⟩ | ⟨_, _, _, hse⟩⟩ | ⟨closes, pushes, leafEvs, hevs, hcl, _, _, _, hp, _, hlo, _, _⟩
          · rw [h] at hpl; simp at hpl
          · rw [h] at hse; simp at hse
          · rw [h] at hevs
            cases closes with
            | cons x _ => rw [hcl x List.mem_cons_self] at hevs; simp at hevs
            | nil =>
              cases pushes with
              | cons x _ => have := (hp x List.mem_cons_self).1; simp at hevs; rw [← hevs.1] at this; simp [isPush] at this
              | nil => simp at hevs; cases hlo <;> simp at hevs
        | cons x xs =>
          rw [hle0, List.cons_append] at h; injection h with hx _
          have := hle_eq_nil_or_close x (by rw [hle0]; exact List.mem_cons_self); rw [this] at hx; cases hx
      · intro p q lo e h
        cases hle0 : leafEvents b st mc.1 with
        | nil => rw [hle0, List.nil_append] at h; exact absurd h (hnot.2.2.2 p q lo e)
        | cons x xs =>
          rw [hle0, List.cons_append] at h; injection h with hx _
          have := hle_eq_nil_or_close x (by rw [hle0]; exact List.mem_cons_self); rw [this] at hx; cases hx
  · simp only [hm, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    have hnot := openBlocks_head_not_leaf b (!false && st.leaf.isPara) ⟨st, mc.2, true⟩ mc.1
      st.leaf.isPara (false && st.leaf.isPara) false hpt hlok_t (by intro hf; simp at hf)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p q h
      have hor := hob_only _ _ _ _ _ hpt hlok_t p q h
      simp only [Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, or_false] at hor
      cases hlf : st.leaf <;> simp [hlf, Leaf.isPara] at hor; exact ⟨_, rfl⟩
    · intro p q lo sh h; exact absurd h (hnot.1 p q lo sh)
    · intro h; exact absurd h hnot.2.1
    · intro h; exact absurd h hnot.2.2.1
    · intro p q lo h
      have hsp := openBlocks_split b (!false && st.leaf.isPara) ⟨st, mc.2, true⟩ mc.1
        st.leaf.isPara (false && st.leaf.isPara) false hpt hlok_t (by intro hf; simp at hf)
      rcases hsp with ⟨_, _, _, ⟨_, _, _, hpl⟩ | ⟨_, _, _, hse⟩⟩ | ⟨closes, pushes, leafEvs, hevs, hcl, _, _, _, hp, _, hlo, _, _⟩
      · rw [h] at hpl; simp at hpl
      · rw [h] at hse; simp at hse
      · rw [h] at hevs
        cases closes with
        | cons x _ => rw [hcl x List.mem_cons_self] at hevs; simp at hevs
        | nil =>
          cases pushes with
          | cons x _ => have := (hp x List.mem_cons_self).1; simp at hevs; rw [← hevs.1] at this; simp [isPush] at this
          | nil => simp at hevs; cases hlo <;> simp at hevs
    · intro p q lo e h; exact absurd h (hnot.2.2.2 p q lo e)

private theorem effStop_map_endLine_min (le : Nat) : ∀ (ns : List Node),
    min le (effStop ns) ≤ effStop (ns.map fun u => { u with stop := le })
  | [] => by simp [effStop_nil]
  | u :: us => by
    simp only [List.map_cons, effStop_cons]
    have ih := effStop_map_endLine_min le us
    cases hs : isStopSensitive u.kind with
    | true =>
      have hu := nodeEffStop_endLine_ge le u hs
      omega
    | false =>
      have hu := nodeEffStop_endLine_eq le u hs
      omega

private theorem stack_rev_getElem_of_take {ns : List Node} {p : Nat} {u : Node}
    (hu : u ∈ ns.take (ns.length - p)) :
    ∃ i < ns.length - p, ns[i]? = some u := by
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hu
  have hlt : i < ns.length - p := by simp at hi; omega
  have hlt2 : i < ns.length := by omega
  refine ⟨i, hlt, ?_⟩
  rw [List.getElem?_eq_getElem hlt2]
  simp only [List.getElem_take] at heq
  rw [heq]

private theorem mem_take_of_rev_getElem {ns : List Node} {p q : Nat} {u : Node}
    (hpq : p ≤ q) (hq : q < ns.length) (hu : ns.reverse[q]? = some u) :
    u ∈ ns.take (ns.length - p) := by
  have hi : ns.length - 1 - q < ns.length := by omega
  have hrev : ns.reverse[q]? = ns[ns.length - 1 - q]? := by
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem hi, List.getElem_reverse]
  rw [hrev, List.getElem?_eq_getElem hi] at hu
  injection hu with heq
  have htake : (ns.take (ns.length - p))[ns.length - 1 - q]? = some u := by
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hi, heq]
  exact List.mem_of_getElem? htake

private theorem endLine_effStop_unchanged {st' : State} {bl3 : Bld} (le : Nat)
    (hcorr : stackAbs bl3 = absOf st')
    (p : Nat) (hp : p < st'.containers.length)
    (hkb : keepsBlank st'.leaf = false)
    (hnq : ∀ q, p ≤ q → q < st'.containers.length → st'.containers[q]? ≠ some .quote) :
    effStop ((bl3.endLine le).stack.take ((bl3.endLine le).stack.length - p)) =
    effStop (bl3.stack.take (bl3.stack.length - p)) := by
  simp only [Bld.endLine, List.length_map, ← List.map_take]
  apply effStop_map_endLine_unchanged
  intro u hu
  obtain ⟨i, hi, hget⟩ := stack_rev_getElem_of_take hu
  have hlen := stackAbs_length_eq hcorr
  by_cases htop : st'.leaf ≠ .none ∧ i = 0
  · obtain ⟨hlf, rfl⟩ := htop
    rcases stackAbs_no_keepsBlank_top hcorr hkb with h0 | ⟨v, rest, hst, hvk⟩
    · exact absurd h0 hlf
    · rw [hst] at hget; simp at hget; subst hget
      rcases hvk with ⟨ls, h⟩ | ⟨l, ls, bs, h⟩ <;> simp [isStopSensitive, h]
  · have hq_lt : bl3.stack.length - 1 - i < st'.containers.length := by
      cases hlf : st'.leaf with
      | none => simp [hlf] at hlen; omega
      | _ =>
        have hi0 : i ≠ 0 := fun h0 => htop ⟨(by rw [hlf]; intro h; cases h), h0⟩
        simp [hlf] at hlen; omega
    have hpq : p ≤ bl3.stack.length - 1 - i := by omega
    have hrev : bl3.stack.reverse[bl3.stack.length - 1 - i]? = some u := by
      have hi_lt : i < bl3.stack.length := by omega
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_reverse]
      have hidx : bl3.stack.length - 1 - (bl3.stack.length - 1 - i) = i := by omega
      simp only [hidx]
      rw [List.getElem?_eq_getElem hi_lt] at hget
      exact hget
    have htag := stackAbs_rev_tag hcorr (bl3.stack.length - 1 - i) hq_lt u hrev
    have hneq_q : u.kind ≠ .quote := fun hq => hnq _ hpq hq_lt (htag.2.mpr hq)
    have hrev_abs := congrArg List.reverse hcorr
    simp only [stackAbs, absOf, ← List.map_reverse, List.reverse_append, List.reverse_reverse] at hrev_abs
    have hidx := congrArg (fun l => l[bl3.stack.length - 1 - i]?) hrev_abs
    simp only [List.getElem?_map, hrev, Option.map_some] at hidx
    rw [List.getElem?_append_left (by simp; omega)] at hidx
    simp only [List.getElem?_map] at hidx
    cases hc : st'.containers[bl3.stack.length - 1 - i]? with
    | none => rw [hc] at hidx; simp at hidx
    | some c0 =>
      rw [hc] at hidx; simp only [Option.map_some, Option.some.injEq] at hidx
      cases c0 <;> cases huk : u.kind <;> simp [cAbs, nodeAbs, huk, isStopSensitive] at hidx hneq_q ⊢

private theorem endLine_effStop_eq_le {st' : State} {bl3 : Bld} (le : Nat)
    (hpre4 : PreInv le (bl3.endLine le))
    (hcorr : stackAbs bl3 = absOf st')
    (p : Nat) (hp : p < st'.containers.length)
    (hact : keepsBlank st'.leaf = true ∨
      (∃ q, p ≤ q ∧ q < st'.containers.length ∧ st'.containers[q]? = some .quote) ∨
      le ≤ effStop (bl3.stack.take (bl3.stack.length - p))) :
    effStop ((bl3.endLine le).stack.take ((bl3.endLine le).stack.length - p)) = le := by
  have hle_ub := effStop_take_le_of_preInv hpre4 ((bl3.endLine le).stack.length - p)
  have hge_lb : le ≤ effStop ((bl3.endLine le).stack.take ((bl3.endLine le).stack.length - p)) := by
    simp only [Bld.endLine, List.length_map, ← List.map_take]
    rcases hact with hkb | ⟨q, hpq, hq, hqq⟩ | hge
    · obtain ⟨v, rest, hst, hvk⟩ := stackAbs_keepsBlank_top hcorr hkb
      apply effStop_map_endLine_ge
      have hlen := stackAbs_length_eq hcorr
      have hsub : 1 ≤ bl3.stack.length - p := by
        cases hlf : st'.leaf <;> simp [keepsBlank, hlf] at hkb hlen <;> omega
      refine ⟨v, ?_, ?_⟩
      · rw [hst]; cases hk : (v :: rest).length - p with
        | zero => rw [hst] at hsub; omega
        | succ m => simp
      · rcases hvk with h1 | ⟨ls, h2⟩ | ⟨cl, ls, h3⟩
        · simp [isStopSensitive, h1]
        · simp [isStopSensitive, h2]
        · simp [isStopSensitive, h3]
    · have hlen := stackAbs_length_eq hcorr
      have hq_lt : q < bl3.stack.length := by omega
      cases hu : bl3.stack.reverse[q]? with
      | none => rw [List.getElem?_eq_getElem (by simp; omega)] at hu; simp at hu
      | some u =>
        have htag := stackAbs_rev_tag hcorr q hq u hu
        have huq : u.kind = .quote := htag.2.mp hqq
        apply effStop_map_endLine_ge
        exact ⟨u, mem_take_of_rev_getElem hpq hq_lt hu, by simp [isStopSensitive, huq]⟩
    · have := effStop_map_endLine_min le (bl3.stack.take (bl3.stack.length - p))
      omega
  omega

private theorem mapTop_preserves_rev {f : Node → Node} {bl : Bld}
    (hf : ∀ v, (f v).lstart = v.lstart ∧ (f v).start = v.start ∧ (f v).children = v.children ∧
      isContainerKind (f v).kind = isContainerKind v.kind ∧ kindTag (f v).kind = kindTag v.kind ∧
      (∀ o, (f v).kind = .list o ↔ v.kind = .list o))
    (p : Nat) (u : Node) (hu : (bl.mapTop f).stack.reverse[p]? = some u) :
    ∃ u0, bl.stack.reverse[p]? = some u0 ∧
      u.lstart = u0.lstart ∧ u.start = u0.start ∧ u.children = u0.children ∧
      isContainerKind u.kind = isContainerKind u0.kind ∧ kindTag u.kind = kindTag u0.kind ∧
      (∀ o, u.kind = .list o ↔ u0.kind = .list o) := by
  cases hst : bl.stack with
  | nil => simp [Bld.mapTop, hst] at hu
  | cons v rest =>
    simp only [Bld.mapTop, hst, List.reverse_cons] at hu ⊢
    by_cases hlt : p < rest.length
    · rw [List.getElem?_append_left (by simp; omega)] at hu ⊢
      exact ⟨u, hu, rfl, rfl, rfl, rfl, rfl, fun _ => Iff.rfl⟩
    · by_cases heq : p = rest.length
      · subst heq
        rw [List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self] at hu ⊢
        simp only [List.getElem?_cons_zero] at hu ⊢
        injection hu with huf; subst huf
        have hfv := hf v
        exact ⟨v, rfl, hfv.1, hfv.2.1, hfv.2.2.1, hfv.2.2.2.1, hfv.2.2.2.2.1, hfv.2.2.2.2.2⟩
      · rw [List.getElem?_eq_none (by simp; omega)] at hu; simp at hu

private theorem contInvAt_leafCont (lines : List (List Char)) (n : Nat) (st : State)
    (b : List Char) (c : Ctx) (bl : Bld) (evs : List Event)
    (hcorr : stackAbs bl = absOf st)
    (hinv : ContInvAt lines n st.containers.length bl)
    (hlc : LeafCont b evs) (hadv : (advance st b).2 = evs) (hcb : c.b = b) :
    let bl3 := bl.applyAll c evs
    OutContOK lines bl3.out ∧
    st.containers.length ≤ bl3.stack.length ∧
    ∀ p < st.containers.length, ∀ u, bl3.stack.reverse[p]? = some u →
      isContainerKind u.kind = true ∧
      ContainersAtFrom lines (p + 1) u.children ∧
      (∀ o, u.kind = .list o → u.children ≠ [] ∨ p + 1 < bl3.stack.length) ∧
      (∃ u0, bl.stack.reverse[p]? = some u0 ∧ kindTag u.kind = kindTag u0.kind ∧
        u.lstart = u0.lstart ∧ u.start = u0.start) ∧
      ((∀ e ∈ evs, isActiveEvent b e = false) →
        effStop (bl3.stack.take (bl3.stack.length - p)) = effStop (bl.stack.take (bl.stack.length - p))) ∧
      ((∃ e ∈ evs, isActiveEvent b e = true) →
        c.le ≤ effStop (bl3.stack.take (bl3.stack.length - p)) ∨
        ∃ v ∈ bl3.stack.take (bl3.stack.length - p), isStopSensitive v.kind = true) := by
  have hlen_bl := stackAbs_length_eq hcorr
  have hleaf_info := advance_leafCont_leaf st b
  have hmap_cont : ∀ (f : Node → Node),
      (∀ v, (f v).lstart = v.lstart ∧ (f v).start = v.start ∧ (f v).children = v.children ∧
        isContainerKind (f v).kind = isContainerKind v.kind ∧ kindTag (f v).kind = kindTag v.kind ∧
        (∀ o, (f v).kind = .list o ↔ v.kind = .list o)) →
      OutContOK lines (bl.mapTop f).out ∧
      st.containers.length ≤ (bl.mapTop f).stack.length ∧
      ∀ p < st.containers.length, ∀ u, (bl.mapTop f).stack.reverse[p]? = some u →
        isContainerKind u.kind = true ∧
        ContainersAtFrom lines (p + 1) u.children ∧
        (∀ o, u.kind = .list o → u.children ≠ [] ∨ p + 1 < (bl.mapTop f).stack.length) ∧
        (∃ u0, bl.stack.reverse[p]? = some u0 ∧ kindTag u.kind = kindTag u0.kind ∧
          u.lstart = u0.lstart ∧ u.start = u0.start) := by
    intro f hf
    refine ⟨by cases hst : bl.stack <;> simp [Bld.mapTop, hst, hinv.1],
      by rw [Bld.mapTop_length]; omega, fun p hp u hu => ?_⟩
    obtain ⟨u0, hu0, hls, hst, hcs, hck, htag, hlo⟩ := mapTop_preserves_rev hf p u hu
    have hoc := hinv.2 p hp u0 hu0
    refine ⟨by rw [hck]; exact hoc.1, by rw [hcs]; exact hoc.2.1, fun o huk => ?_,
      ⟨u0, hu0, htag, hls, hst⟩⟩
    rcases hoc.2.2.1 o ((hlo o).mp huk) with h1 | h2
    · exact Or.inl (by rw [hcs]; exact h1)
    · exact Or.inr (by rw [Bld.mapTop_length]; exact h2)
  have hclose_leaf : ∀ (v : Node) (rest : List Node) (t : Tree),
      bl.stack = v :: rest →
      rest.length = st.containers.length →
      isContainer t.tag = false → t.children = [] → t.stop = c.le →
      let bl3 := Bld.attach t v.lstart ⟨rest, bl.out⟩
      OutContOK lines bl3.out ∧
      st.containers.length ≤ bl3.stack.length ∧
      ∀ p < st.containers.length, ∀ u, bl3.stack.reverse[p]? = some u →
        isContainerKind u.kind = true ∧
        ContainersAtFrom lines (p + 1) u.children ∧
        (∀ o, u.kind = .list o → u.children ≠ [] ∨ p + 1 < bl3.stack.length) ∧
        (∃ u0, bl.stack.reverse[p]? = some u0 ∧ kindTag u.kind = kindTag u0.kind ∧
          u.lstart = u0.lstart ∧ u.start = u0.start) ∧
        c.le ≤ effStop (bl3.stack.take (bl3.stack.length - p)) := by
    intro v rest t hst hrlen hnt htc hts
    cases rest with
    | nil =>
      simp only [List.length_nil] at hrlen
      simp only [Bld.attach]
      refine ⟨?_, by omega, fun p hp => by omega⟩
      have htsnap : (t.snap v.lstart).tag = t.tag := by cases t; rfl
      have hcsnap : (t.snap v.lstart).children = t.children := by cases t; rfl
      refine ⟨(containersAtFrom_append _ _ _ _).mpr ⟨hinv.1.1,
        containersAtFrom_leaf lines 0 _ (by rw [htsnap]; exact hnt) (by rw [hcsnap]; exact htc)⟩,
        fun u hu huc => ?_⟩
      rcases List.mem_append.mp hu with hu1 | hu2
      · exact hinv.1.2 u hu1 huc
      · simp at hu2; subst hu2; rw [htsnap, hnt] at huc; simp at huc
    | cons w rest' =>
      simp only [Bld.attach]
      refine ⟨hinv.1, by simp [← hrlen], fun p hp u hu => ?_⟩
      have hw_rev : bl.stack.reverse[rest'.length]? = some w := by rw [hst]; simp
      have hw_oc := hinv.2 rest'.length (by simp at hrlen; omega) w hw_rev
      have htake_ge : c.le ≤ effStop (({ w with children := w.children ++ [t] } :: rest').take
          (({ w with children := w.children ++ [t] } :: rest').length - p)) := by
        have hsub : 1 ≤ ({ w with children := w.children ++ [t] } :: rest').length - p := by simp at hrlen ⊢; omega
        cases hk : ({ w with children := w.children ++ [t] } :: rest').length - p with
        | zero => omega
        | succ m =>
          rw [List.take_succ_cons, effStop_cons]
          have hw_le : c.le ≤ nodeEffStop { w with children := w.children ++ [t] } := by
            have hwck := hw_oc.1
            cases hwk : w.kind <;> simp [isContainerKind, hwk] at hwck
            · simp [nodeEffStop, hts]; exact Nat.le_max_right _ _
            · simp [nodeEffStop, hts]
            · simp [nodeEffStop, hts]; exact Nat.le_max_right _ _
          exact Nat.le_trans hw_le (Nat.le_max_left _ _)
      by_cases hpw : p = rest'.length
      · subst hpw
        have hu_eq : u = { w with children := w.children ++ [t] } := by
          have : ({ w with children := w.children ++ [t] } :: rest').reverse[rest'.length]? =
              some { w with children := w.children ++ [t] } := by simp
          rw [this] at hu; exact (Option.some.inj hu).symm
        subst hu_eq
        refine ⟨hw_oc.1,
          (containersAtFrom_append _ _ _ _).mpr ⟨hw_oc.2.1, containersAtFrom_leaf lines _ t hnt htc⟩,
          fun o _ => Or.inl (by simp),
          ⟨w, hw_rev, rfl, rfl, rfl⟩, htake_ge⟩
      · have hp_lt : p < rest'.length := by simp at hrlen; omega
        have hu_orig : bl.stack.reverse[p]? = some u := by
          rw [hst]; simp only [List.reverse_cons, List.append_assoc] at hu ⊢
          rw [List.getElem?_append_left (by simp; omega)] at hu ⊢; exact hu
        have hu_oc := hinv.2 p hp u hu_orig
        refine ⟨hu_oc.1, hu_oc.2.1, fun o _ => Or.inr (by simp; omega),
          ⟨u, hu_orig, rfl, rfl, rfl⟩, htake_ge⟩
  cases hlc with
  | nil =>
    simp only [Bld.applyAll, List.foldl_nil]
    refine ⟨hinv.1, by omega, fun p hp u hu => ?_⟩
    have hoc := hinv.2 p hp u hu
    exact ⟨hoc.1, hoc.2.1, hoc.2.2.1, ⟨u, hu, rfl, rfl, rfl⟩, fun _ => trivial, fun ⟨_, he, _⟩ => by simp at he⟩
  | blank =>
    simp only [Bld.applyAll, List.foldl_cons, List.foldl_nil, Bld.apply]
    have hmf : ∀ v, (blankCodeLine ⟨c.ls + c.b.length, c.ls + c.b.length, 0⟩ v).lstart = v.lstart ∧
        (blankCodeLine ⟨c.ls + c.b.length, c.ls + c.b.length, 0⟩ v).start = v.start ∧
        (blankCodeLine ⟨c.ls + c.b.length, c.ls + c.b.length, 0⟩ v).children = v.children ∧
        isContainerKind (blankCodeLine ⟨c.ls + c.b.length, c.ls + c.b.length, 0⟩ v).kind = isContainerKind v.kind ∧
        kindTag (blankCodeLine ⟨c.ls + c.b.length, c.ls + c.b.length, 0⟩ v).kind = kindTag v.kind ∧
        (∀ o, (blankCodeLine ⟨c.ls + c.b.length, c.ls + c.b.length, 0⟩ v).kind = .list o ↔ v.kind = .list o) := by
      intro v; unfold blankCodeLine; cases hv : v.kind <;> simp [hv, isContainerKind, kindTag]
    obtain ⟨hout, hlen, hall⟩ := hmap_cont _ hmf
    refine ⟨hout, hlen, fun p hp u hu => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hall p hp u hu
    refine ⟨h1, h2, h3, h4, fun _ => ?_, fun ⟨e, he, ha⟩ => by simp at he; subst he; simp [isActiveEvent] at ha⟩
    cases hst : bl.stack with
    | nil => simp [Bld.mapTop, hst]
    | cons v rest =>
      simp only [Bld.mapTop, hst, List.length_cons]
      have hsub : 1 ≤ rest.length + 1 - p := by rw [hst] at hlen_bl; simp at hlen_bl; omega
      cases hk : rest.length + 1 - p with
      | zero => omega
      | succ m =>
        rw [List.take_succ_cons, List.take_succ_cons, effStop_cons, effStop_cons]
        have hne : nodeEffStop (blankCodeLine ⟨c.ls + c.b.length, c.ls + c.b.length, 0⟩ v) = nodeEffStop v := by
          unfold blankCodeLine; cases hv : v.kind <;> simp [hv, nodeEffStop]
        rw [hne]
  | code p0 q0 lo sh =>
    simp only [Bld.applyAll, List.foldl_cons, List.foldl_nil, Bld.apply]
    let ls : LineSpan := ⟨c.ls + p0, c.ls + max p0 q0, lo⟩
    let blnk := ((c.b.drop p0).take (q0 - p0)).all isSpace
    have hmf : ∀ v, (codeLine c.le blnk ls v).lstart = v.lstart ∧
        (codeLine c.le blnk ls v).start = v.start ∧
        (codeLine c.le blnk ls v).children = v.children ∧
        isContainerKind (codeLine c.le blnk ls v).kind = isContainerKind v.kind ∧
        kindTag (codeLine c.le blnk ls v).kind = kindTag v.kind ∧
        (∀ o, (codeLine c.le blnk ls v).kind = .list o ↔ v.kind = .list o) := by
      intro v; unfold codeLine; cases hv : v.kind <;> simp [hv, isContainerKind, kindTag]
      split <;> simp
    obtain ⟨hout, hlen, hall⟩ := hmap_cont _ hmf
    refine ⟨hout, hlen, fun p hp u hu => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hall p hp u hu
    refine ⟨h1, h2, h3, h4, ?_, ?_⟩
    · intro hinact
      have hblnk : blnk = true := by
        have := hinact (.code p0 q0 lo sh) List.mem_cons_self
        simp only [isActiveEvent, Bool.not_eq_false'] at this
        simpa [blnk, hcb] using this
      cases hst : bl.stack with
      | nil => simp [Bld.mapTop, hst]
      | cons v rest =>
        simp only [Bld.mapTop, hst, List.length_cons]
        have hsub : 1 ≤ rest.length + 1 - p := by rw [hst] at hlen_bl; simp at hlen_bl; omega
        cases hk : rest.length + 1 - p with
        | zero => omega
        | succ m =>
          rw [List.take_succ_cons, List.take_succ_cons, effStop_cons, effStop_cons]
          have hne : nodeEffStop (codeLine c.le blnk ls v) = nodeEffStop v := by
            unfold codeLine; rw [hblnk]; cases hv : v.kind <;> simp [hv, nodeEffStop]
          rw [hne]
    · intro ⟨e, he, ha⟩
      simp at he; subst he
      have hblnk : blnk = false := by
        simp only [isActiveEvent, Bool.not_eq_true'] at ha
        simpa [blnk, hcb] using ha
      have hlf := hleaf_info.2.1 p0 q0 lo sh hadv
      cases hst : bl.stack with
      | nil => rw [hst] at hlen_bl; simp at hlen_bl; omega
      | cons v rest =>
        have hsub : 1 ≤ (bl.mapTop (codeLine c.le blnk ls)).stack.length - p := by
          rw [Bld.mapTop_length, hst]; simp; rw [hst] at hlen_bl; simp at hlen_bl; omega
        rcases hlf with hind | ⟨ch, nn, ind, hfen⟩
        · left
          rw [stackAbs, hst, List.map_cons, absOf, hind, leafAbs] at hcorr
          injection hcorr with h1 _
          cases hvk : v.kind <;> simp [nodeAbs, hvk] at h1
          simp only [Bld.mapTop, hst, List.length_cons]
          cases hk : rest.length + 1 - p with
          | zero => rw [Bld.mapTop_length, hst] at hsub; simp at hsub; omega
          | succ m =>
            rw [List.take_succ_cons, effStop_cons]
            have hne : nodeEffStop (codeLine c.le blnk ls v) = c.le := by
              unfold codeLine; rw [hvk, hblnk]; simp [nodeEffStop]
            rw [hne]
            exact Nat.le_max_left _ _
        · right
          rw [stackAbs, hst, List.map_cons, absOf, hfen, leafAbs] at hcorr
          injection hcorr with h1 _
          cases hvk : v.kind <;> simp [nodeAbs, hvk] at h1
          refine ⟨codeLine c.le blnk ls v, ?_, by simp [codeLine, hvk, isStopSensitive]⟩
          simp only [Bld.mapTop, hst, List.length_cons]
          cases hk : rest.length + 1 - p with
          | zero => rw [Bld.mapTop_length, hst] at hsub; simp at hsub; omega
          | succ m => rw [List.take_succ_cons]; exact List.mem_cons_self
  | paraLine p0 q0 =>
    simp only [Bld.applyAll, List.foldl_cons, List.foldl_nil, Bld.apply]
    let pl : PLine := ⟨c.ls, c.ls + p0, c.le, (c.b.drop p0).take (q0 - p0)⟩
    have hmf : ∀ v, (addLine pl v).lstart = v.lstart ∧ (addLine pl v).start = v.start ∧
        (addLine pl v).children = v.children ∧ isContainerKind (addLine pl v).kind = isContainerKind v.kind ∧
        kindTag (addLine pl v).kind = kindTag v.kind ∧ (∀ o, (addLine pl v).kind = .list o ↔ v.kind = .list o) := by
      intro v; unfold addLine; cases hv : v.kind <;> simp [hv, isContainerKind, kindTag]
    obtain ⟨hout, hlen, hall⟩ := hmap_cont _ hmf
    refine ⟨hout, hlen, fun p hp u hu => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hall p hp u hu
    refine ⟨h1, h2, h3, h4, fun hinact => by
      have := hinact (.paraLine p0 q0) List.mem_cons_self; simp [isActiveEvent] at this, fun _ => ?_⟩
    left
    obtain ⟨d, hd⟩ := hleaf_info.1 p0 q0 hadv
    obtain ⟨v, rest, ls, hst, hvk, _⟩ := stackAbs_para_top hcorr hd
    simp only [Bld.mapTop, hst, List.length_cons]
    have hsub : 1 ≤ rest.length + 1 - p := by rw [hst] at hlen_bl; simp at hlen_bl; omega
    cases hk : rest.length + 1 - p with
    | zero => omega
    | succ m =>
      rw [List.take_succ_cons, effStop_cons]
      have hne : nodeEffStop (addLine pl v) = c.le := by
        unfold addLine; rw [hvk]; simp [nodeEffStop, pl]
      rw [hne]
      exact Nat.le_max_left _ _
  | setext lv =>
    simp only [Bld.applyAll, List.foldl_cons, List.foldl_nil, Bld.apply]
    obtain ⟨d, hd, hht⟩ := advance_setext_hasText st b lv hadv
    obtain ⟨v, rest, ls, hst, hvk, hdefs⟩ := stackAbs_para_top hcorr hd
    have hd_lt : definitionLines (ls.map (·.text)) < ls.length := by
      have := definitionLines_lt_of_hasText _ (by simpa [paraDefs] using hdefs ▸ hht)
      simpa [List.length_map] using this
    have hrlen : rest.length = st.containers.length := by
      rw [hst, hd] at hlen_bl; simp at hlen_bl; omega
    simp only [Bld.setext, hst, hvk, Bld.paragraph]
    cases hdrop : ls.drop (definitionLines (ls.map (·.text))) with
    | nil =>
      exfalso; have := congrArg List.length hdrop; simp at this; omega
    | cons first rest_ls =>
      cases rest with
      | nil =>
        simp only [List.length_nil] at hrlen
        refine ⟨?_, by simp [Bld.paraBlock, Bld.attach_length, Bld.defsBlock_length, ← hrlen], fun p hp => by omega⟩
        have hattach_leaf : ∀ (out0 : List Tree) (t : Tree) (ls0 : Nat),
            OutContOK lines out0 → isContainer t.tag = false → t.children = [] →
            OutContOK lines (out0 ++ [t.snap ls0]) := by
          intro out0 t ls0 ho hnt htc
          have htsnap : (t.snap ls0).tag = t.tag := by cases t; rfl
          have hcsnap : (t.snap ls0).children = t.children := by cases t; rfl
          refine ⟨(containersAtFrom_append _ _ _ _).mpr ⟨ho.1,
            containersAtFrom_leaf lines 0 _ (by rw [htsnap]; exact hnt) (by rw [hcsnap]; exact htc)⟩,
            fun u hu huc => ?_⟩
          rcases List.mem_append.mp hu with hu1 | hu2
          · exact ho.2 u hu1 huc
          · simp at hu2; subst hu2; rw [htsnap, hnt] at huc; simp at huc
        have hout1 : OutContOK lines (Bld.defsBlock v ls (definitionLines (ls.map (·.text))) ⟨[], bl.out⟩).out := by
          unfold Bld.defsBlock; dsimp only
          split
          · split
            · simpa [Bld.attach] using hattach_leaf _ _ _ hinv.1 rfl rfl
            · exact hinv.1
          · split
            · simp [Bld.mapTop]; exact hinv.1
            · exact hinv.1
          · exact hinv.1
        have hst1 : (Bld.defsBlock v ls (definitionLines (ls.map (·.text))) ⟨[], bl.out⟩).stack = [] := by
          unfold Bld.defsBlock; dsimp only; split <;> (try split) <;> simp [Bld.attach, Bld.mapTop]
        generalize hbl1 : Bld.defsBlock v ls (definitionLines (ls.map (·.text))) ⟨[], bl.out⟩ = bl1 at hout1 hst1 ⊢
        cases bl1 with
        | mk s1 out1 =>
          simp only at hst1; subst hst1
          simpa [Bld.paraBlock, Bld.attach] using hattach_leaf out1 _ first.lstart hout1 rfl rfl
      | cons w rest' =>
        have hw1 : ∃ w1, Bld.defsBlock v ls (definitionLines (ls.map (·.text))) ⟨w :: rest', bl.out⟩ = ⟨w1 :: rest', bl.out⟩ ∧
            w1.lstart = w.lstart ∧ w1.start = w.start ∧ w1.children = w.children ∧
            isContainerKind w1.kind = isContainerKind w.kind ∧ kindTag w1.kind = kindTag w.kind ∧
            (∀ o, w1.kind = .list o ↔ w.kind = .list o) := by
          unfold Bld.defsBlock; dsimp only
          cases ls[definitionLines (ls.map (·.text)) - 1]? with
          | none => exact ⟨w, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => Iff.rfl⟩
          | some last =>
            by_cases h0 : 0 < definitionLines (ls.map (·.text))
            · simp only [h0, ↓reduceIte, Bld.mapTop]
              exact ⟨bumpItem last.stop w, rfl, by unfold bumpItem; split <;> rfl,
                by unfold bumpItem; split <;> rfl, by unfold bumpItem; split <;> rfl,
                by unfold bumpItem; cases hw : w.kind <;> simp [hw, isContainerKind],
                by unfold bumpItem; cases hw : w.kind <;> simp [hw, kindTag],
                fun o => by unfold bumpItem; cases hw : w.kind <;> simp [hw]⟩
            · simp only [h0, ↓reduceIte]; exact ⟨w, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => Iff.rfl⟩
        obtain ⟨w1, hw1_eq, hw1_ls, hw1_st, hw1_cs, hw1_ck, hw1_tag, _⟩ := hw1
        rw [hw1_eq]
        simp only [Bld.paraBlock, Bld.attach]
        refine ⟨hinv.1, by simp [← hrlen], fun p hp u hu => ?_⟩
        have hw_rev : bl.stack.reverse[rest'.length]? = some w := by rw [hst]; simp
        have hw_oc := hinv.2 rest'.length (by simp at hrlen; omega) w hw_rev
        have htake_ge : c.le ≤ effStop (({ w1 with children := w1.children ++ [.mk (.heading lv) first.start c.le []] } :: rest').take
            (({ w1 with children := w1.children ++ [.mk (.heading lv) first.start c.le []] } :: rest').length - p)) := by
          have hsub : 1 ≤ ({ w1 with children := w1.children ++ [.mk (.heading lv) first.start c.le []] } :: rest').length - p := by
            simp at hrlen ⊢; omega
          cases hk : ({ w1 with children := w1.children ++ [.mk (.heading lv) first.start c.le []] } :: rest').length - p with
          | zero => omega
          | succ m =>
            rw [List.take_succ_cons, effStop_cons]
            have hw1_ck' : isContainerKind w1.kind = true := by rw [hw1_ck]; exact hw_oc.1
            have hw_le : c.le ≤ nodeEffStop { w1 with children := w1.children ++ [.mk (.heading lv) first.start c.le []] } := by
              cases hwk : w1.kind <;> simp [isContainerKind, hwk] at hw1_ck'
              · simp [nodeEffStop, Tree.stop]; exact Nat.le_max_right _ _
              · simp [nodeEffStop, Tree.stop]
              · simp [nodeEffStop, Tree.stop]; exact Nat.le_max_right _ _
            exact Nat.le_trans hw_le (Nat.le_max_left _ _)
        by_cases hpw : p = rest'.length
        · subst hpw
          have hu_eq : u = { w1 with children := w1.children ++ [.mk (.heading lv) first.start c.le []] } := by
            have : ({ w1 with children := w1.children ++ [.mk (.heading lv) first.start c.le []] } :: rest').reverse[rest'.length]? =
                some { w1 with children := w1.children ++ [.mk (.heading lv) first.start c.le []] } := by simp
            rw [this] at hu; exact (Option.some.inj hu).symm
          subst hu_eq
          refine ⟨by rw [hw1_ck]; exact hw_oc.1,
            (containersAtFrom_append _ _ _ _).mpr ⟨by rw [hw1_cs]; exact hw_oc.2.1, containersAtFrom_leaf lines _ _ rfl rfl⟩,
            fun o _ => Or.inl (by simp),
            ⟨w, by rwa [← hst], hw1_tag, hw1_ls, hw1_st⟩,
            fun hinact => by have := hinact (.setext lv) List.mem_cons_self; simp [isActiveEvent] at this,
            fun _ => Or.inl htake_ge⟩
        · have hp_lt : p < rest'.length := by simp at hrlen; omega
          have hu_orig : bl.stack.reverse[p]? = some u := by
            rw [hst]; simp only [List.reverse_cons, List.append_assoc] at hu ⊢
            rw [List.getElem?_append_left (by simp; omega)] at hu ⊢; exact hu
          have hu_oc := hinv.2 p hp u hu_orig
          refine ⟨hu_oc.1, hu_oc.2.1, fun o _ => Or.inr (by simp; omega),
            ⟨u, by rwa [← hst], rfl, rfl, rfl⟩,
            fun hinact => by have := hinact (.setext lv) List.mem_cons_self; simp [isActiveEvent] at this,
            fun _ => Or.inl htake_ge⟩
  | fenceEnd =>
    simp only [Bld.applyAll, List.foldl_cons, List.foldl_nil, Bld.apply, Bld.closeLine]
    obtain ⟨ch, nn, ind, hfen⟩ := hleaf_info.2.2.1 hadv
    cases hst : bl.stack with
    | nil => rw [stackAbs, hst, List.map_nil, absOf, hfen, leafAbs] at hcorr; simp at hcorr
    | cons v rest =>
      rw [stackAbs, hst, List.map_cons, absOf, hfen, leafAbs] at hcorr
      injection hcorr with h1 _
      cases hvk : v.kind <;> simp [nodeAbs, hvk] at h1
      have hrlen : rest.length = st.containers.length := by rw [hst, hfen] at hlen_bl; simp at hlen_bl; omega
      simp only [Bld.mapTop, hst, Bld.closeTop, hvk]
      obtain ⟨h1, h2, h3⟩ := hclose_leaf v rest (.mk .fence v.start c.le [] _) hst hrlen rfl rfl rfl
      exact ⟨h1, h2, fun p hp u hu => let ⟨a, b, c0, d, e⟩ := h3 p hp u hu;
        ⟨a, b, c0, by rwa [← hst], fun hinact => by have := hinact .fenceEnd List.mem_cons_self; simp [isActiveEvent] at this, fun _ => Or.inl e⟩⟩
  | htmlEnd =>
    simp only [Bld.applyAll, List.foldl_cons, List.foldl_nil, Bld.apply, Bld.closeLine]
    obtain ⟨hh, hht⟩ := hleaf_info.2.2.2.1 hadv
    cases hst : bl.stack with
    | nil => rw [stackAbs, hst, List.map_nil, absOf, hht, leafAbs] at hcorr; simp at hcorr
    | cons v rest =>
      rw [stackAbs, hst, List.map_cons, absOf, hht, leafAbs] at hcorr
      injection hcorr with h1 _
      cases hvk : v.kind <;> simp [nodeAbs, hvk] at h1
      have hrlen : rest.length = st.containers.length := by rw [hst, hht] at hlen_bl; simp at hlen_bl; omega
      simp only [Bld.mapTop, hst, Bld.closeTop, hvk]
      obtain ⟨h1, h2, h3⟩ := hclose_leaf v rest (.mk .html v.start c.le []) hst hrlen rfl rfl rfl
      exact ⟨h1, h2, fun p hp u hu => let ⟨a, b, c0, d, e⟩ := h3 p hp u hu;
        ⟨a, b, c0, by rwa [← hst], fun hinact => by have := hinact .htmlEnd List.mem_cons_self; simp [isActiveEvent] at this, fun _ => Or.inl e⟩⟩
  | mathLine p0 q0 lo =>
    simp only [Bld.applyAll, List.foldl_cons, List.foldl_nil, Bld.apply]
    let ls : LineSpan := ⟨c.ls + p0, c.ls + max p0 q0, lo⟩
    have hmf : ∀ v, (mathLine ls v).lstart = v.lstart ∧ (mathLine ls v).start = v.start ∧
        (mathLine ls v).children = v.children ∧ isContainerKind (mathLine ls v).kind = isContainerKind v.kind ∧
        kindTag (mathLine ls v).kind = kindTag v.kind ∧ (∀ o, (mathLine ls v).kind = .list o ↔ v.kind = .list o) := by
      intro v; unfold mathLine; cases hv : v.kind <;> simp [hv, isContainerKind, kindTag]
    obtain ⟨hout, hlen, hall⟩ := hmap_cont _ hmf
    refine ⟨hout, hlen, fun p hp u hu => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hall p hp u hu
    refine ⟨h1, h2, h3, h4, fun hinact => by
      have := hinact (.mathLine p0 q0 lo) List.mem_cons_self; simp [isActiveEvent] at this, fun _ => ?_⟩
    right
    have hm := hleaf_info.2.2.2.2.1 p0 q0 lo hadv
    cases hst : bl.stack with
    | nil => rw [stackAbs, hst, List.map_nil, absOf, hm, leafAbs] at hcorr; simp at hcorr
    | cons v rest =>
      rw [stackAbs, hst, List.map_cons, absOf, hm, leafAbs] at hcorr
      injection hcorr with h1 _
      cases hvk : v.kind <;> simp [nodeAbs, hvk] at h1
      have hsub : 1 ≤ rest.length + 1 - p := by rw [hst, hm] at hlen_bl; simp at hlen_bl; omega
      simp only [Bld.mapTop, hst, List.length_cons]
      refine ⟨mathLine ls v, ?_, by simp [mathLine, hvk, isStopSensitive]⟩
      cases hk : rest.length + 1 - p with
      | zero => omega
      | succ m => rw [List.take_succ_cons]; exact List.mem_cons_self
  | mathEnd p0 q0 lo e0 =>
    simp only [Bld.applyAll, List.foldl_cons, List.foldl_nil, Bld.apply, Bld.closeLine]
    have hm := hleaf_info.2.2.2.2.2 p0 q0 lo e0 hadv
    cases hst : bl.stack with
    | nil => rw [stackAbs, hst, List.map_nil, absOf, hm, leafAbs] at hcorr; simp at hcorr
    | cons v rest =>
      rw [stackAbs, hst, List.map_cons, absOf, hm, leafAbs] at hcorr
      injection hcorr with h1 _
      cases hvk : v.kind <;> simp [nodeAbs, hvk] at h1
      have hrlen : rest.length = st.containers.length := by rw [hst, hm] at hlen_bl; simp at hlen_bl; omega
      simp only [Bld.mapTop, hst, mathLine, closeMath, Bld.closeTop, hvk]
      obtain ⟨h1, h2, h3⟩ := hclose_leaf v rest (.mk (.math true) v.start c.le [] _) hst hrlen rfl rfl rfl
      exact ⟨h1, h2, fun p hp u hu => let ⟨a, b, c0, d, e⟩ := h3 p hp u hu;
        ⟨a, b, c0, by rwa [← hst], fun hinact => by have := hinact (.mathLine p0 q0 lo) List.mem_cons_self; simp [isActiveEvent] at this, fun _ => Or.inl e⟩⟩

private theorem contInvAt_pushes (c : Ctx) (b : List Char) (hb : b.length ≤ c.le - c.ls) :
    ∀ (pushes : List Event) (bl : Bld),
    (∀ e ∈ pushes, isPush e = true ∧ isPushPosLt b e) →
    ListFollowedByItem pushes →
    let bl' := bl.applyAll c pushes
    bl'.out = bl.out ∧
    bl'.stack.length = bl.stack.length + pushes.length ∧
    (∀ p < bl.stack.length, bl'.stack.reverse[p]? = bl.stack.reverse[p]?) ∧
    (∀ p, bl.stack.length ≤ p → p < bl'.stack.length → ∀ u, bl'.stack.reverse[p]? = some u →
      isContainerKind u.kind = true ∧ u.children = [] ∧
      (∀ o, u.kind = .list o → p + 1 < bl'.stack.length) ∧
      u.lstart = c.ls ∧ c.ls ≤ u.start ∧ u.start < c.le) ∧
    (pushes ≠ [] → ∀ p < bl'.stack.length, c.le ≤ effStop (bl'.stack.take (bl'.stack.length - p)))
  | [], bl, _, _ => by
    simp only [Bld.applyAll, List.foldl_nil, List.length_nil, Nat.add_zero]
    exact ⟨trivial, trivial, fun _ _ => trivial, fun _ h1 h2 => by omega, fun h => absurd rfl h⟩
  | e :: rest, bl, hp, hlfi => by
    have he := hp e List.mem_cons_self
    have hrest : ∀ x ∈ rest, isPush x = true ∧ isPushPosLt b x := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have hstep_push : ∀ (k : Kind) (pos : Nat),
        isContainerKind k = true → pos < b.length →
        (bl.apply c e = bl.push c k pos) →
        ListFollowedByItem rest →
        ((∀ o, k = .list o → rest ≠ []) ∧ (rest = [] → c.le ≤ nodeEffStop ⟨k, c.ls, c.ls + pos, c.le, []⟩)) →
        let bl' := bl.applyAll c (e :: rest)
        bl'.out = bl.out ∧
        bl'.stack.length = bl.stack.length + (e :: rest).length ∧
        (∀ p < bl.stack.length, bl'.stack.reverse[p]? = bl.stack.reverse[p]?) ∧
        (∀ p, bl.stack.length ≤ p → p < bl'.stack.length → ∀ u, bl'.stack.reverse[p]? = some u →
          isContainerKind u.kind = true ∧ u.children = [] ∧
          (∀ o, u.kind = .list o → p + 1 < bl'.stack.length) ∧
          u.lstart = c.ls ∧ c.ls ≤ u.start ∧ u.start < c.le) ∧
        (e :: rest ≠ [] → ∀ p < bl'.stack.length, c.le ≤ effStop (bl'.stack.take (bl'.stack.length - p))) := by
      intro k pos hck hpos happ hlfi_r ⟨hlist_ne, htop_ge⟩
      have ih := contInvAt_pushes c b hb rest (bl.push c k pos) hrest hlfi_r
      simp only [Bld.applyAll, List.foldl_cons, happ] at ih ⊢
      have hlen1 : (bl.push c k pos).stack.length = bl.stack.length + 1 := by simp [Bld.push]
      have hlen' : (List.foldl (Bld.apply c) (bl.push c k pos) rest).stack.length = bl.stack.length + (e :: rest).length := by
        rw [ih.2.1, hlen1]; simp; omega
      refine ⟨by rw [ih.1]; rfl, hlen', fun p hp0 => ?_, fun p hp1 hp2 u hu => ?_, fun _ p hp0 => ?_⟩
      · rw [ih.2.2.1 p (by omega)]
        simp only [Bld.push, List.reverse_cons]
        rw [List.getElem?_append_left (by simp; omega)]
      · by_cases hpeq : p = bl.stack.length
        · subst hpeq
          rw [ih.2.2.1 bl.stack.length (by omega)] at hu
          simp only [Bld.push, List.reverse_cons] at hu
          rw [List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self] at hu
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
          subst hu
          refine ⟨hck, rfl, fun o hko => ?_, rfl, Nat.le_add_right _ _, by dsimp; omega⟩
          have hne := hlist_ne o hko
          have : 0 < rest.length := List.length_pos_iff.mpr hne
          rw [hlen']; simp; omega
        · exact ih.2.2.2.1 p (by omega) hp2 u hu
      · cases hrest_nil : rest with
        | nil =>
          subst hrest_nil
          simp only [List.foldl_nil, Bld.push, List.length_cons] at hp0 ⊢
          have hsub : 1 ≤ bl.stack.length + 1 - p := by omega
          cases hk : bl.stack.length + 1 - p with
          | zero => omega
          | succ m =>
            rw [List.take_succ_cons, effStop_cons]
            exact Nat.le_trans (htop_ge rfl) (Nat.le_max_left _ _)
        | cons r rs =>
          subst hrest_nil
          exact ih.2.2.2.2 (List.cons_ne_nil _ _) p hp0
    cases e with
    | quote p0 =>
      exact hstep_push .quote p0 rfl he.2 rfl hlfi
        ⟨fun _ h => (by cases h), fun _ => by simp [nodeEffStop]⟩
    | item p0 a0 s0 =>
      exact hstep_push (.item c.le) p0 rfl he.2 rfl hlfi
        ⟨fun _ h => (by cases h), fun _ => by simp [nodeEffStop]⟩
    | list p0 o =>
      cases rest with
      | nil => simp [ListFollowedByItem] at hlfi
      | cons e2 rest2 =>
        cases e2 with
        | item _ _ _ =>
          exact hstep_push (.list o) p0 rfl he.2 rfl hlfi
            ⟨fun _ _ => List.cons_ne_nil _ _, fun h => absurd h (List.cons_ne_nil _ _)⟩
        | _ => simp [ListFollowedByItem] at hlfi
    | _ => simp [isPush] at he

private theorem contInvAt_leafOpen (lines : List (List Char)) (b : List Char) (c : Ctx) (bl : Bld) (es : List Event)
    (hout : OutContOK lines bl.out)
    (hcont : ∀ u ∈ bl.stack, isContainerKind u.kind = true)
    (hlo : LeafOpen b es) :
    let bl3 := bl.applyAll c es
    OutContOK lines bl3.out ∧
    bl.stack.length ≤ bl3.stack.length ∧
    (es ≠ [] → ∀ p < bl.stack.length, c.le ≤ effStop (bl3.stack.take (bl3.stack.length - p))) ∧
    (∀ p < bl.stack.length, ∀ u, bl3.stack.reverse[p]? = some u →
      ∃ u0, bl.stack.reverse[p]? = some u0 ∧
        u.kind = u0.kind ∧ u.lstart = u0.lstart ∧ u.start = u0.start ∧
        (u.children = u0.children ∨ ∃ t, u.children = u0.children ++ [t] ∧ isContainer t.tag = false ∧ t.children = [])) := by
  have hpush_leaf : ∀ (v : Node),
      c.le ≤ nodeEffStop v →
      let bl3 : Bld := ⟨v :: bl.stack, bl.out⟩
      OutContOK lines bl3.out ∧
      bl.stack.length ≤ bl3.stack.length ∧
      (∀ p < bl.stack.length, c.le ≤ effStop (bl3.stack.take (bl3.stack.length - p))) ∧
      (∀ p < bl.stack.length, ∀ u, bl3.stack.reverse[p]? = some u →
        ∃ u0, bl.stack.reverse[p]? = some u0 ∧
          u.kind = u0.kind ∧ u.lstart = u0.lstart ∧ u.start = u0.start ∧
          (u.children = u0.children ∨ ∃ t, u.children = u0.children ++ [t] ∧ isContainer t.tag = false ∧ t.children = [])) := by
    intro v hvge
    refine ⟨hout, by simp, fun p hp => ?_, fun p hp u hu => ?_⟩
    · simp only [List.length_cons]
      have hsub : 1 ≤ bl.stack.length + 1 - p := by omega
      cases hk : bl.stack.length + 1 - p with
      | zero => omega
      | succ m => rw [List.take_succ_cons, effStop_cons]; exact Nat.le_trans hvge (Nat.le_max_left _ _)
    · simp only [List.reverse_cons] at hu
      rw [List.getElem?_append_left (by simp; omega)] at hu
      exact ⟨u, hu, rfl, rfl, rfl, Or.inl rfl⟩
  have hattach_leaf : ∀ (t : Tree) (ls0 : Nat),
      isContainer t.tag = false → t.children = [] → t.stop = c.le →
      let bl3 := bl.attach t ls0
      OutContOK lines bl3.out ∧
      bl.stack.length ≤ bl3.stack.length ∧
      (∀ p < bl.stack.length, c.le ≤ effStop (bl3.stack.take (bl3.stack.length - p))) ∧
      (∀ p < bl.stack.length, ∀ u, bl3.stack.reverse[p]? = some u →
        ∃ u0, bl.stack.reverse[p]? = some u0 ∧
          u.kind = u0.kind ∧ u.lstart = u0.lstart ∧ u.start = u0.start ∧
          (u.children = u0.children ∨ ∃ t0, u.children = u0.children ++ [t0] ∧ isContainer t0.tag = false ∧ t0.children = [])) := by
    intro t ls0 hnt htc hts
    rcases bl with ⟨st, out⟩
    cases st with
    | nil =>
      simp only [Bld.attach, List.length_nil]
      refine ⟨?_, Nat.le_refl _, fun p hp => by omega, fun p hp => by omega⟩
      have htsnap : (t.snap ls0).tag = t.tag := by cases t; rfl
      have hcsnap : (t.snap ls0).children = t.children := by cases t; rfl
      refine ⟨(containersAtFrom_append _ _ _ _).mpr ⟨hout.1,
        containersAtFrom_leaf lines 0 _ (by rw [htsnap]; exact hnt) (by rw [hcsnap]; exact htc)⟩,
        fun u hu huc => ?_⟩
      rcases List.mem_append.mp hu with hu1 | hu2
      · exact hout.2 u hu1 huc
      · simp at hu2; subst hu2; rw [htsnap, hnt] at huc; simp at huc
    | cons w rest =>
      simp only [Bld.attach, List.length_cons]
      have hw_ck : isContainerKind w.kind = true := hcont w List.mem_cons_self
      refine ⟨hout, Nat.le_refl _, fun p hp => ?_, fun p hp u hu => ?_⟩
      · have hsub : 1 ≤ rest.length + 1 - p := by omega
        cases hk : rest.length + 1 - p with
        | zero => omega
        | succ m =>
          rw [List.take_succ_cons, effStop_cons]
          have hw_le : c.le ≤ nodeEffStop { w with children := w.children ++ [t] } := by
            cases hwk : w.kind <;> simp [isContainerKind, hwk] at hw_ck
            · simp [nodeEffStop, hts]; exact Nat.le_max_right _ _
            · simp [nodeEffStop, hts]
            · simp [nodeEffStop, hts]; exact Nat.le_max_right _ _
          exact Nat.le_trans hw_le (Nat.le_max_left _ _)
      · by_cases hpw : p = rest.length
        · subst hpw
          have hu_eq : u = { w with children := w.children ++ [t] } := by
            have : ({ w with children := w.children ++ [t] } :: rest).reverse[rest.length]? =
                some { w with children := w.children ++ [t] } := by simp
            rw [this] at hu; exact (Option.some.inj hu).symm
          subst hu_eq
          exact ⟨w, by simp, rfl, rfl, rfl, Or.inr ⟨t, rfl, hnt, htc⟩⟩
        · have hp_lt : p < rest.length := by omega
          simp only [List.reverse_cons] at hu ⊢
          rw [List.getElem?_append_left (by simp; omega)] at hu ⊢
          exact ⟨u, hu, rfl, rfl, rfl, Or.inl rfl⟩
  cases hlo with
  | nil =>
    simp only [Bld.applyAll, List.foldl_nil]
    exact ⟨hout, Nat.le_refl _, fun h => absurd rfl h, fun _ _ u hu => ⟨u, hu, rfl, rfl, rfl, Or.inl rfl⟩⟩
  | para p0 q0 _ =>
    simp only [Bld.applyAll, List.foldl_cons, List.foldl_nil, Bld.apply, Bld.push]
    obtain ⟨h1, h2, h3, h4⟩ := hpush_leaf ⟨.para [⟨c.ls, c.ls + p0, c.le, (c.b.drop p0).take (q0 - p0)⟩], c.ls, c.ls + p0, c.le, []⟩ (by simp [nodeEffStop])
    exact ⟨h1, h2, fun _ => h3, h4⟩
  | indented p0 q0 lo _ =>
    simp only [Bld.applyAll, List.foldl_cons, List.foldl_nil, Bld.apply, Bld.push]
    obtain ⟨h1, h2, h3, h4⟩ := hpush_leaf ⟨.indented c.le [⟨c.ls + p0, c.ls + max p0 q0, lo⟩] [], c.ls, c.ls + p0, c.le, []⟩ (by simp [nodeEffStop])
    exact ⟨h1, h2, fun _ => h3, h4⟩
  | atx p0 lv s e _ =>
    simp only [Bld.applyAll, List.foldl_cons, List.foldl_nil, Bld.apply]
    obtain ⟨h1, h2, h3, h4⟩ := hattach_leaf (.mk (.heading lv) (c.ls + p0) c.le []) c.ls rfl rfl rfl
    exact ⟨h1, h2, fun _ => h3, h4⟩
  | rule p0 _ =>
    simp only [Bld.applyAll, List.foldl_cons, List.foldl_nil, Bld.apply]
    obtain ⟨h1, h2, h3, h4⟩ := hattach_leaf (.mk .rule (c.ls + p0) c.le []) c.ls rfl rfl rfl
    exact ⟨h1, h2, fun _ => h3, h4⟩
  | fence p0 info _ =>
    simp only [Bld.applyAll, List.foldl_cons, List.foldl_nil, Bld.apply, Bld.push]
    obtain ⟨h1, h2, h3, h4⟩ := hpush_leaf ⟨.fence [], c.ls, c.ls + p0, c.le, []⟩ (by simp [nodeEffStop])
    exact ⟨h1, h2, fun _ => h3, h4⟩
  | mathOpen p0 p2 q lo _ =>
    simp only [Bld.applyAll, List.foldl_cons, List.foldl_nil, Bld.apply, Bld.push, Bld.mapTop, mathLine]
    obtain ⟨h1, h2, h3, h4⟩ := hpush_leaf ⟨.math false [⟨c.ls + p2, c.ls + max p2 q, lo⟩], c.ls, c.ls + p0, c.le, []⟩ (by simp [nodeEffStop])
    exact ⟨h1, h2, fun _ => h3, h4⟩
  | mathClosed p0 p2 q lo e _ =>
    simp only [Bld.applyAll, List.foldl_cons, List.foldl_nil, Bld.apply, Bld.push, Bld.mapTop, mathLine, closeMath,
      Bld.closeLine, Bld.closeTop]
    obtain ⟨h1, h2, h3, h4⟩ := hattach_leaf (.mk (.math true) (c.ls + p0) c.le [] [⟨c.ls + p2, c.ls + max p2 q, lo⟩]) c.ls rfl rfl rfl
    exact ⟨h1, h2, fun _ => h3, h4⟩
  | htmlOpen p0 _ =>
    simp only [Bld.applyAll, List.foldl_cons, List.foldl_nil, Bld.apply, Bld.push]
    obtain ⟨h1, h2, h3, h4⟩ := hpush_leaf ⟨.html, c.ls, c.ls + p0, c.le, []⟩ (by simp [nodeEffStop])
    exact ⟨h1, h2, fun _ => h3, h4⟩
  | htmlClosed p0 _ =>
    simp only [Bld.applyAll, List.foldl_cons, List.foldl_nil, Bld.apply, Bld.push, Bld.closeLine, Bld.mapTop, Bld.closeTop]
    obtain ⟨h1, h2, h3, h4⟩ := hattach_leaf (.mk .html (c.ls + p0) c.le []) c.ls rfl rfl rfl
    exact ⟨h1, h2, fun _ => h3, h4⟩

private theorem leafOpen_stack_len {b : List Char} {c : Ctx} {bl : Bld} {es : List Event}
    (hcont : ∀ u ∈ bl.stack, isContainerKind u.kind = true) (hlo : LeafOpen b es) :
    ((bl.applyAll c es).stack.length = bl.stack.length ∧
      ∀ u ∈ (bl.applyAll c es).stack, isContainerKind u.kind = true) ∨
    ((bl.applyAll c es).stack.length = bl.stack.length + 1 ∧
      ∃ v rest, (bl.applyAll c es).stack = v :: rest ∧ isContainerKind v.kind = false) := by
  have hattach_cont : ∀ (t : Tree) (ls : Nat),
      (bl.attach t ls).stack.length = bl.stack.length ∧
      ∀ u ∈ (bl.attach t ls).stack, isContainerKind u.kind = true := by
    intro t ls
    rcases bl with ⟨st, out⟩
    cases st with
    | nil => simp [Bld.attach]
    | cons w rest =>
      refine ⟨by simp [Bld.attach], fun u hu => ?_⟩
      simp only [Bld.attach] at hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hcont w List.mem_cons_self
      · exact hcont u (List.mem_cons_of_mem _ hu')
  cases hlo with
  | nil => exact Or.inl ⟨rfl, hcont⟩
  | para _ _ _ => exact Or.inr ⟨by simp [Bld.applyAll, Bld.apply, Bld.push], _, _, rfl, rfl⟩
  | indented _ _ _ _ => exact Or.inr ⟨by simp [Bld.applyAll, Bld.apply, Bld.push], _, _, rfl, rfl⟩
  | atx _ _ _ _ _ => exact Or.inl (hattach_cont _ _)
  | rule _ _ => exact Or.inl (hattach_cont _ _)
  | fence _ _ _ => exact Or.inr ⟨by simp [Bld.applyAll, Bld.apply, Bld.push], _, _, rfl, rfl⟩
  | mathOpen _ _ _ _ _ => exact Or.inr ⟨by simp [Bld.applyAll, Bld.apply, Bld.push, Bld.mapTop, mathLine], _, _, rfl, rfl⟩
  | mathClosed _ _ _ _ _ _ =>
    exact Or.inl (by simpa [Bld.applyAll, Bld.apply, Bld.push, Bld.mapTop, mathLine, closeMath, Bld.closeLine, Bld.closeTop] using hattach_cont _ _)
  | htmlOpen _ _ => exact Or.inr ⟨by simp [Bld.applyAll, Bld.apply, Bld.push], _, _, rfl, rfl⟩
  | htmlClosed _ _ =>
    exact Or.inl (by simpa [Bld.applyAll, Bld.apply, Bld.push, Bld.closeLine, Bld.mapTop, Bld.closeTop] using hattach_cont _ _)

private theorem stackAbs_all_cont_leaf_none {st : State} {bl : Bld}
    (hcorr : stackAbs bl = absOf st) (hcont : ∀ u ∈ bl.stack, isContainerKind u.kind = true) :
    st.leaf = .none := by
  exact Classical.byContradiction fun hne => by
    cases hst : bl.stack with
    | nil =>
      have := stackAbs_length_eq hcorr
      rw [hst] at this; simp at this
      cases hlf : st.leaf <;> simp [hlf] at hne this
    | cons v rest =>
      have h1 := stackAbs_leaf_top hcorr hne v rest hst
      have h2 := hcont v (by rw [hst]; exact List.mem_cons_self)
      rw [h1] at h2; simp at h2

private theorem stackAbs_noncont_top_leaf_ne {st : State} {bl : Bld}
    (hcorr : stackAbs bl = absOf st) {v : Node} {rest : List Node}
    (hst : bl.stack = v :: rest) (hnc : isContainerKind v.kind = false) :
    st.leaf ≠ .none := by
  intro h0
  rw [stackAbs, hst, List.map_cons, absOf, h0, leafAbs, List.nil_append] at hcorr
  have hmem : nodeAbs v ∈ (st.containers.map cAbs).reverse := by rw [← hcorr]; exact List.mem_cons_self
  rw [List.mem_reverse, List.mem_map] at hmem
  obtain ⟨c, _, hc⟩ := hmem
  cases c <;> cases hvk : v.kind <;> simp [cAbs, nodeAbs, hvk, isContainerKind] at hc hnc

private theorem contentAt_iff (lines : List (List Char)) (p n : Nat) :
    let st := stateBefore lines n
    let b := textOf lines n
    let st' := stateAfter lines n
    let r := matchContainers b (st.containers.take p) ⟨0, 0, false⟩ 0
    (contentAt lines p n = false ↔ r.2 = p ∧ blankAt b r.1 = true ∧ keepsBlank st'.leaf = false) ∧
    (contentAt lines p n = true ↔ (!(r.2 == p && blankAt b r.1) = true ∨ keepsBlank st'.leaf = true)) := by
  dsimp only
  simp only [contentAt]
  constructor
  · constructor
    · intro h
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
    · intro ⟨h1, h2, h3⟩
      simp [h1, h2, h3]
  · constructor
    · intro h
      simp only [Bool.or_eq_true] at h
      exact h
    · intro h
      simp only [Bool.or_eq_true]
      exact h

private theorem lineText_len_le : ∀ s : List Char, (lineText s).length ≤ s.length := by
  intro s
  induction s using lineText.induct with
  | case1 | case2 | case3 | case4 => simp [lineText]
  | case5 c r _ _ _ ih =>
    have h : lineText (c :: r) = c :: lineText r := by
      conv => lhs; unfold lineText
      split <;> simp_all
    rw [h]; simp; omega

theorem contInvAt_step (lines : List (List Char)) (n : Nat) (hn : n < lines.length) (bl : Bld)
    (hpre : PreInv (lineStart lines n) bl)
    (hpre4 : PreInv (lineEnd lines n) ((bl.applyAll ⟨lineStart lines n, lineEnd lines n, textOf lines n⟩
      (advance (stateBefore lines n) (textOf lines n)).2).endLine (lineEnd lines n)))
    (hcorr : stackAbs bl = absOf (stateBefore lines n))
    (hgood : BldGoodStack bl.stack)
    (hinv : ContInvAt lines n (stateBefore lines n).containers.length bl) :
    ContInvAt lines (n + 1) (stateBefore lines (n + 1)).containers.length
      ((bl.applyAll ⟨lineStart lines n, lineEnd lines n, textOf lines n⟩
        (advance (stateBefore lines n) (textOf lines n)).2).endLine (lineEnd lines n)) := by
  let st := stateBefore lines n
  let b := textOf lines n
  let c : Ctx := ⟨lineStart lines n, lineEnd lines n, b⟩
  let st' := (advance st b).1
  let evs := (advance st b).2
  let bl3 := bl.applyAll c evs
  let bl4 := bl3.endLine c.le
  have hst'_eq : st' = stateAfter lines n := by
    unfold stateAfter; rw [take_succ_of_lt lines n hn, List.foldl_append]; rfl
  have hst'_next : stateBefore lines (n + 1) = st' := by rw [hst'_eq, stateAfter_eq_stateBefore]
  rw [hst'_next]
  have hcorr3 : stackAbs bl3 = absOf st' := by
    rw [applyAll_abs, hcorr]; exact (advance_corr st b).symm
  have hlen_bl : bl.stack.length = st.containers.length + (if st.leaf == .none then 0 else 1) :=
    stackAbs_length_eq hcorr
  have hlen_bl3 : bl3.stack.length = st'.containers.length + (if st'.leaf == .none then 0 else 1) :=
    stackAbs_length_eq hcorr3
  have hle_eq : c.le = lineStart lines n + (lines.getD n []).length := lineEnd_eq lines n hn
  have hb_le : b.length ≤ c.le - c.ls := by
    have hlt := lineText_len_le (lines.getD n [])
    change (lineText (lines.getD n [])).length ≤ c.le - lineStart lines n
    omega
  have hK_eq : kept lines n = st'.containers.length - evs.countP isPush := by
    unfold kept; rw [← hst'_eq]; rfl
  have hadv := advance_split st b (stateBefore_fenceWF lines n)
  unfold AdvanceSpec at hadv
  dsimp only at hadv
  rcases hadv with ⟨hlc, hcont_eq, hpc⟩ |
    ⟨closes, pushes, leafEvs, hevs, hcl, hlf_cl, hcl_le, hp, hlfi, hlo, hpc⟩
  · -- Case 1: LeafCont
    have hK_full : kept lines n = st'.containers.length := by
      rw [hK_eq, leafCont_countP_isPush hlc, Nat.sub_zero]
    obtain ⟨hout3, hlen3, hall3⟩ := contInvAt_leafCont lines n st b c bl evs hcorr hinv hlc rfl rfl
    refine ⟨hout3, fun p hp' u4 hu4 => ?_⟩
    have hp_st : p < st.containers.length := by change p < (advance st b).1.containers.length at hp'; rw [hcont_eq] at hp'; exact hp'
    have hu4_map : bl4.stack.reverse = bl3.stack.reverse.map (fun u => { u with stop := c.le }) := by
      simp [bl4, Bld.endLine, List.map_reverse]
    rw [hu4_map, List.getElem?_map] at hu4
    cases hu3 : bl3.stack.reverse[p]? with
    | none => rw [hu3] at hu4; simp at hu4
    | some u3 =>
      rw [hu3] at hu4; simp only [Option.map_some, Option.some.injEq] at hu4; subst hu4
      obtain ⟨hck3, hcs3, hlist3, ⟨u0, hu0, htag3, hls3, hst3⟩, hinact3, hact3⟩ := hall3 p hp_st u3 hu3
      obtain ⟨_, _, _, k, hk, k', hk', hkk', hkept_k, htag_k, hmid, hu0_ls, hu0_st_ge, hu0_st_lt,
        hc_k', hc_after, heff0⟩ := hinv.2 p hp_st u0 hu0
      have hmid' : ∀ j < n + 1, k < j → p < kept lines j := by
        intro j hj hkj
        by_cases hjn : j < n
        · exact hmid j hjn hkj
        · have : j = n := by omega
          subst this; omega
      have hlist4 : ∀ o, u3.kind = .list o → u3.children ≠ [] ∨ p + 1 < bl4.stack.length := by
        intro o ho; simpa [bl4, Bld.endLine] using hlist3 o ho
      have hpK : p < st'.containers.length - evs.countP isPush := by omega
      have hpc_p := hpc p hpK
      cases hcn : contentAt lines p n with
      | false =>
        have hc_iff := (contentAt_iff lines p n).1.mp hcn
        rw [← hst'_eq] at hc_iff
        obtain ⟨hinact, hnq⟩ := hpc_p.1 hc_iff
        have heff4 : effStop (bl4.stack.take (bl4.stack.length - p)) = lineEnd lines k' := by
          rw [endLine_effStop_unchanged c.le hcorr3 p hp' hc_iff.2.2 hnq, hinact3 hinact, heff0]
        refine ⟨hck3, hcs3, hlist4, k, by omega, k', by omega, hkk', hkept_k, by rw [htag3]; exact htag_k,
          hmid', by rw [hls3]; exact hu0_ls, by rw [hst3]; exact hu0_st_ge, by rw [hst3]; exact hu0_st_lt,
          hc_k', fun j hj hkj => ?_, heff4⟩
        by_cases hjn : j < n
        · exact hc_after j hjn hkj
        · have : j = n := by omega
          subst this; exact hcn
      | true =>
        have hc_iff := (contentAt_iff lines p n).2.mp hcn
        rw [← hst'_eq] at hc_iff
        have hact := hpc_p.2 hc_iff
        have heff4 : effStop (bl4.stack.take (bl4.stack.length - p)) = lineEnd lines n := by
          rcases hact with hkb | hq | ha
          · exact endLine_effStop_eq_le c.le hpre4 hcorr3 p hp' (Or.inl hkb)
          · exact endLine_effStop_eq_le c.le hpre4 hcorr3 p hp' (Or.inr (Or.inl hq))
          · rcases hact3 ha with hge | ⟨v, hv, hsv⟩
            · exact endLine_effStop_eq_le c.le hpre4 hcorr3 p hp' (Or.inr (Or.inr hge))
            · have hub : effStop (bl4.stack.take (bl4.stack.length - p)) ≤ c.le :=
                effStop_take_le_of_preInv hpre4 (bl4.stack.length - p)
              have hlb : c.le ≤ effStop (bl4.stack.take (bl4.stack.length - p)) := by
                simp only [bl4, Bld.endLine, List.length_map, ← List.map_take]
                exact effStop_map_endLine_ge c.le _ ⟨v, hv, hsv⟩
              change effStop (bl4.stack.take (bl4.stack.length - p)) = c.le
              omega
        exact ⟨hck3, hcs3, hlist4, k, by omega, n, by omega, by omega, hkept_k, by rw [htag3]; exact htag_k,
          hmid', by rw [hls3]; exact hu0_ls, by rw [hst3]; exact hu0_st_ge, by rw [hst3]; exact hu0_st_lt,
          Or.inr hcn, fun j hj hnj => by omega, heff4⟩
  · -- Case 2: closes ++ pushes ++ leafEvs
    have hcountP : evs.countP isPush = pushes.length := by
      change (advance st b).2.countP isPush = pushes.length
      rw [hevs, countP_isPush_append, countP_isPush_append,
        countP_isPush_closes closes hcl, pushes_countP_isPush pushes (fun e he => (hp e he).1),
        leafOpen_countP_isPush hlo]
      omega
    let bl1 := bl.applyAll c closes
    let bl2 := bl1.applyAll c pushes
    have hbl3_eq : bl3 = bl2.applyAll c leafEvs := by
      change bl.applyAll c (advance st b).2 = ((bl.applyAll c closes).applyAll c pushes).applyAll c leafEvs
      rw [hevs]; simp only [Bld.applyAll, List.foldl_append]
    have hcl_le_bl : closes.length ≤ bl.stack.length := by omega
    have hbl1_len_le : bl.stack.length - closes.length ≤ st.containers.length := by
      cases hlf : st.leaf with
      | none => rw [hlf] at hlen_bl; simp at hlen_bl; omega
      | _ =>
        have hne : closes ≠ [] := hlf_cl (by rw [hlf]; intro h; cases h)
        have hpos : 0 < closes.length := List.length_pos_iff.mpr hne
        rw [hlf] at hlen_bl; simp at hlen_bl; omega
    have hbl1_len_ge_K : kept lines n ≤ bl.stack.length - closes.length := by
      -- We first determine bl1.stack.length = kept lines n from stackAbs
      have hlen1 : bl1.stack.length = bl.stack.length - closes.length := by
        have hsub : ∀ (es : List Event) (b0 : Bld), (∀ e ∈ es, e = .close) → es.length ≤ b0.stack.length →
            (b0.applyAll c es).stack.length = b0.stack.length - es.length := by
          intro es; induction es with
          | nil => intro b0 _ _; simp [Bld.applyAll]
          | cons e rs ih =>
            intro b0 he hle
            have h1 : e = .close := he e List.mem_cons_self
            subst h1
            have hne : b0.stack ≠ [] := by intro h0; rw [h0] at hle; simp at hle
            have hct : b0.closeTop.stack.length = b0.stack.length - 1 := by
              cases hs : b0.stack with
              | nil => exact absurd hs hne
              | cons v vs =>
                simp only [Bld.closeTop, hs, List.length_cons, Nat.add_sub_cancel]
                cases v.kind <;> simp [Bld.attach_length, Bld.paragraph_length]
            have h1 := ih b0.closeTop (fun x hx => he x (List.mem_cons_of_mem _ hx)) (by rw [hct]; simp at hle; omega)
            simp only [Bld.applyAll, List.foldl_cons, Bld.apply] at h1 ⊢
            rw [h1, hct]; simp; omega
        exact hsub closes bl hcl hcl_le_bl
      -- Show every node in bl1.stack is a container
      have hbl1_cont : ∀ u ∈ bl1.stack, isContainerKind u.kind = true := by
        have hgood1 : BldGoodStack bl1.stack := by
          have hsub : ∀ (es : List Event) (b0 : Bld), (∀ e ∈ es, e = .close) → BldGoodStack b0.stack →
              BldGoodStack (b0.applyAll c es).stack := by
            intro es; induction es with
            | nil => intro _ _ h; exact h
            | cons e rs ih =>
              intro b0 he hg
              rw [he e List.mem_cons_self]
              exact ih b0.closeTop (fun x hx => he x (List.mem_cons_of_mem _ hx)) (bldGoodStack_closeTop_pub b0 hg)
          exact hsub closes bl hcl hgood
        cases hst1 : bl1.stack with
        | nil => intro _ hu; simp at hu
        | cons v vs =>
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · -- top of bl1.stack is a container because bl1.stack.length ≤ st.containers.length
            have hcorr1 : stackAbs bl1 = (absOf st).drop closes.length := by
              have hsub : ∀ (es : List Event) (b0 : Bld), (∀ e ∈ es, e = .close) →
                  stackAbs (b0.applyAll c es) = (stackAbs b0).drop es.length := by
                intro es; induction es with
                | nil => intro _ _; simp [Bld.applyAll]
                | cons e rs ih =>
                  intro b0 he
                  rw [he e List.mem_cons_self]
                  have h1 := ih b0.closeTop (fun x hx => he x (List.mem_cons_of_mem _ hx))
                  simp only [Bld.applyAll, List.foldl_cons, Bld.apply, List.length_cons] at h1 ⊢
                  rw [h1, stackAbs_closeTop]; cases stackAbs b0 <;> simp
              rw [hsub closes bl hcl, hcorr]
            have hmem : nodeAbs u ∈ (st.containers.map cAbs).reverse := by
              have h1 : nodeAbs u ∈ (absOf st).drop closes.length := by
                rw [← hcorr1, stackAbs, hst1]; exact List.mem_cons_self
              have h2 : (absOf st).drop closes.length =
                  ((st.containers.map cAbs).reverse).drop (closes.length - (leafAbs st.leaf).length) := by
                rw [absOf, List.drop_append]
                have hle_lf : (leafAbs st.leaf).length ≤ closes.length := by
                  cases hlf : st.leaf with
                  | none => simp [leafAbs]
                  | _ =>
                    have hne : closes ≠ [] := hlf_cl (by rw [hlf]; intro h; cases h)
                    have := List.length_pos_iff.mpr hne
                    simp [leafAbs]; omega
                simp [List.drop_eq_nil_of_le hle_lf]
              rw [h2] at h1
              exact List.mem_of_mem_drop h1
            rw [List.mem_reverse, List.mem_map] at hmem
            obtain ⟨c0, _, hc0⟩ := hmem
            cases c0 <;> cases huk : u.kind <;> simp [cAbs, nodeAbs, huk, isContainerKind] at hc0 ⊢
          · exact hgood1.1 u (by rw [hst1]; exact hu')
      obtain ⟨_, hlen2, hrev2_old, hrev2_new, _⟩ := contInvAt_pushes c b hb_le pushes bl1 hp hlfi
      have hbl2_cont : ∀ u ∈ bl2.stack, isContainerKind u.kind = true := by
        intro u hu
        obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hu
        let p := bl2.stack.length - 1 - i
        have hp_lt : p < bl2.stack.length := by omega
        have hrev : bl2.stack.reverse[p]? = some u := by
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_reverse]
          have hidx : bl2.stack.length - 1 - p = i := by omega
          simp only [hidx]; exact congrArg some heq
        by_cases hp1 : p < bl1.stack.length
        · rw [hrev2_old p hp1] at hrev
          exact hbl1_cont u (List.mem_reverse.mp (List.mem_of_getElem? hrev))
        · exact (hrev2_new p (by omega) hp_lt u hrev).1
      have hlen2' : bl2.stack.length = bl1.stack.length + pushes.length := hlen2
      rcases leafOpen_stack_len hbl2_cont hlo with ⟨hlen3_eq, hbl3_cont⟩ | ⟨hlen3_eq, v, rest, hst3, hv_nc⟩
      · have hlf_none := stackAbs_all_cont_leaf_none (by rwa [← hbl3_eq]) hbl3_cont
        rw [← hbl3_eq] at hlen3_eq
        simp only [hlf_none, beq_self_eq_true, ↓reduceIte, Nat.add_zero] at hlen_bl3
        omega
      · have hlf_ne := stackAbs_noncont_top_leaf_ne (by rwa [← hbl3_eq]) hst3 hv_nc
        rw [← hbl3_eq] at hlen3_eq
        have hbeq : (st'.leaf == .none) = false := by
          cases hlf : st'.leaf <;> simp [hlf] at hlf_ne ⊢
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hlen_bl3
        omega
    -- Now run contInvAt_closes!
    have hleaf_top : st.containers.length < bl.stack.length → ∀ v rest, bl.stack = v :: rest → isContainerKind v.kind = false := by
      intro hlt v rest hst
      have hlf_ne : st.leaf ≠ .none := by intro h0; rw [h0] at hlen_bl; simp at hlen_bl; omega
      exact stackAbs_leaf_top hcorr hlf_ne v rest hst
    obtain ⟨hpre1, hgood1, hlen1, hinv1⟩ :=
      contInvAt_closes lines n hn c rfl closes st.containers.length bl hcl hpre hgood hinv
        (by change st.containers.length ≤ bl.stack.length; omega)
        (by change bl.stack.length ≤ st.containers.length + 1; split at hlen_bl <;> omega)
        hleaf_top hcl_le_bl hbl1_len_ge_K
    have hmin_eq : min st.containers.length (bl.stack.length - closes.length) = bl1.stack.length := by
      rw [hlen1]; omega
    rw [hmin_eq] at hinv1
    obtain ⟨hout2, hlen2, hrev2_old, hrev2_new, hpush_ge⟩ := contInvAt_pushes c b hb_le pushes bl1 hp hlfi
    have hlen2' : bl2.stack.length = bl1.stack.length + pushes.length := hlen2
    have hbl2_cont : ∀ u ∈ bl2.stack, isContainerKind u.kind = true := by
      intro u hu
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hu
      let p := bl2.stack.length - 1 - i
      have hp_lt : p < bl2.stack.length := by omega
      have hrev : bl2.stack.reverse[p]? = some u := by
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_reverse]
        have hidx : bl2.stack.length - 1 - p = i := by omega
        simp only [hidx]; exact congrArg some heq
      by_cases hp1 : p < bl1.stack.length
      · rw [hrev2_old p hp1] at hrev
        exact (hinv1.2 p hp1 u hrev).1
      · exact (hrev2_new p (by omega) hp_lt u hrev).1
    have hbl12_eq : bl1.stack.length = kept lines n ∧ bl2.stack.length = st'.containers.length := by
      rcases leafOpen_stack_len hbl2_cont hlo with ⟨hlen3_eq, hbl3_cont⟩ | ⟨hlen3_eq, v, rest, hst3, hv_nc⟩
      · have hlf_none := stackAbs_all_cont_leaf_none (by rwa [← hbl3_eq]) hbl3_cont
        rw [← hbl3_eq] at hlen3_eq
        simp only [hlf_none, beq_self_eq_true, ↓reduceIte, Nat.add_zero] at hlen_bl3
        omega
      · have hlf_ne := stackAbs_noncont_top_leaf_ne (by rwa [← hbl3_eq]) hst3 hv_nc
        rw [← hbl3_eq] at hlen3_eq
        have hbeq : (st'.leaf == .none) = false := by
          cases hlf : st'.leaf <;> simp [hlf] at hlf_ne ⊢
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hlen_bl3
        omega
    obtain ⟨hbl1_eq_K, hbl2_eq_len⟩ := hbl12_eq
    obtain ⟨hout3, hlen3_ge, hlo_ge, hlo_rev⟩ :=
      contInvAt_leafOpen lines b c bl2 leafEvs (by rw [hout2]; exact hinv1.1) hbl2_cont hlo
    rw [← hbl3_eq] at hout3 hlen3_ge hlo_ge hlo_rev
    refine ⟨hout3, fun p hp' u4 hu4 => ?_⟩
    have hu4_map : bl4.stack.reverse = bl3.stack.reverse.map (fun u => { u with stop := c.le }) := by
      simp [bl4, Bld.endLine, List.map_reverse]
    rw [hu4_map, List.getElem?_map] at hu4
    cases hu3 : bl3.stack.reverse[p]? with
    | none => rw [hu3] at hu4; simp at hu4
    | some u3 =>
      rw [hu3] at hu4; simp only [Option.map_some, Option.some.injEq] at hu4; subst hu4
      obtain ⟨u2, hu2, hu3_k, hu3_ls, hu3_st, hu3_cs⟩ := hlo_rev p (by omega) u3 hu3
      have hcs3 : ContainersAtFrom lines (p + 1) u2.children → ContainersAtFrom lines (p + 1) u3.children := by
        intro hc2
        rcases hu3_cs with heq | ⟨t, heq, hnt, htc⟩
        · rw [heq]; exact hc2
        · rw [heq]; exact (containersAtFrom_append _ _ _ _).mpr ⟨hc2, containersAtFrom_leaf lines _ t hnt htc⟩
      have hlist3 : (∀ o, u2.kind = .list o → u2.children ≠ [] ∨ p + 1 < bl2.stack.length) →
          ∀ o, u3.kind = .list o → u3.children ≠ [] ∨ p + 1 < bl4.stack.length := by
        intro hl2 o ho
        rcases hl2 o (by rw [← hu3_k]; exact ho) with h1 | h2
        · left; rcases hu3_cs with heq | ⟨t, heq, _, _⟩
          · rw [heq]; exact h1
          · rw [heq]; simp
        · right; simp only [bl4, Bld.endLine, List.length_map]; omega
      by_cases hpK : p < kept lines n
      · -- Kept container: p < K
        rw [hrev2_old p (by omega)] at hu2
        obtain ⟨hck1, hcs1, hlist1, k, hk, k', hk', hkk', hkept_k, htag_k, hmid, hu1_ls, hu1_st_ge, hu1_st_lt,
          hc_k', hc_after, heff1⟩ := hinv1.2 p (by omega) u2 hu2
        have hlist2 : ∀ o, u2.kind = .list o → u2.children ≠ [] ∨ p + 1 < bl2.stack.length := by
          intro o ho; rcases hlist1 o ho with h1 | h2; exact Or.inl h1; exact Or.inr (by omega)
        have hmid' : ∀ j < n + 1, k < j → p < kept lines j := by
          intro j hj hkj
          by_cases hjn : j < n
          · exact hmid j hjn hkj
          · have : j = n := by omega
            subst this; exact hpK
        have hpc_p := hpc p (by change p < st'.containers.length - evs.countP isPush; omega)
        cases hcn : contentAt lines p n with
        | false =>
          have hc_iff := (contentAt_iff lines p n).1.mp hcn
          rw [← hst'_eq] at hc_iff
          obtain ⟨hpush_nil, hlo_nil, hnq⟩ := hpc_p.1 hc_iff
          have hbl3_eq_bl1 : bl3 = bl1 := by
            rw [hbl3_eq, hlo_nil]; simp only [Bld.applyAll, List.foldl_nil, bl2, hpush_nil]
          have heff4 : effStop (bl4.stack.take (bl4.stack.length - p)) = lineEnd lines k' := by
            rw [endLine_effStop_unchanged c.le hcorr3 p hp' hc_iff.2.2 hnq, hbl3_eq_bl1, heff1]
          refine ⟨by rw [hu3_k]; exact hck1, hcs3 hcs1, hlist3 hlist2, k, by omega, k', by omega, hkk', hkept_k,
            by rw [hu3_k]; exact htag_k, hmid', by rw [hu3_ls]; exact hu1_ls, by rw [hu3_st]; exact hu1_st_ge,
            by rw [hu3_st]; exact hu1_st_lt, hc_k', fun j hj hkj => ?_, heff4⟩
          by_cases hjn : j < n
          · exact hc_after j hjn hkj
          · have : j = n := by omega
            subst this; exact hcn
        | true =>
          have hc_iff := (contentAt_iff lines p n).2.mp hcn
          rw [← hst'_eq] at hc_iff
          have hact := hpc_p.2 hc_iff
          have heff4 : effStop (bl4.stack.take (bl4.stack.length - p)) = lineEnd lines n := by
            rcases hact with hkb | hq | ⟨e, he, _⟩
            · exact endLine_effStop_eq_le c.le hpre4 hcorr3 p hp' (Or.inl hkb)
            · exact endLine_effStop_eq_le c.le hpre4 hcorr3 p hp' (Or.inr (Or.inl hq))
            · apply endLine_effStop_eq_le c.le hpre4 hcorr3 p hp'
              right; right
              by_cases hlo_ne : leafEvs ≠ []
              · exact hlo_ge hlo_ne p (by omega)
              · have hlo_nil : leafEvs = [] := Classical.not_not.mp hlo_ne
                have hpush_ne : pushes ≠ [] := by
                  intro hp0; rw [hp0, hlo_nil] at he; simp at he
                have hbl3_eq2 : bl3 = bl2 := by rw [hbl3_eq, hlo_nil]; rfl
                change c.le ≤ effStop (bl3.stack.take (bl3.stack.length - p))
                rw [hbl3_eq2]; exact hpush_ge hpush_ne p (by omega)
          exact ⟨by rw [hu3_k]; exact hck1, hcs3 hcs1, hlist3 hlist2, k, by omega, n, by omega, by omega, hkept_k,
            by rw [hu3_k]; exact htag_k, hmid', by rw [hu3_ls]; exact hu1_ls, by rw [hu3_st]; exact hu1_st_ge,
            by rw [hu3_st]; exact hu1_st_lt, Or.inr hcn, fun j hj hnj => by omega, heff4⟩
      · -- Newly pushed container: K ≤ p < st'.containers.length
        have hpush_ne : pushes ≠ [] := by
          intro hp0
          have hlen2' : bl2.stack.length = bl1.stack.length + pushes.length := hlen2
          rw [hp0] at hlen2'; simp at hlen2'; omega
        obtain ⟨hck2, hcs2, hlist2, hu2_ls, hu2_st_ge, hu2_st_lt⟩ := hrev2_new p (by omega) (by omega) u2 hu2
        have htag_n : ((stateAfter lines n).containers[p]?.map tagOf) = some (kindTag u3.kind) := by
          rw [← hst'_eq]; exact (stackAbs_rev_tag hcorr3 p hp' u3 hu3).1
        have heff4 : effStop (bl4.stack.take (bl4.stack.length - p)) = lineEnd lines n := by
          apply endLine_effStop_eq_le c.le hpre4 hcorr3 p hp'
          right; right
          by_cases hlo_ne : leafEvs ≠ []
          · exact hlo_ge hlo_ne p (by omega)
          · have hlo_nil : leafEvs = [] := Classical.not_not.mp hlo_ne
            have hbl3_eq2 : bl3 = bl2 := by rw [hbl3_eq, hlo_nil]; rfl
            change c.le ≤ effStop (bl3.stack.take (bl3.stack.length - p))
            rw [hbl3_eq2]; exact hpush_ge hpush_ne p (by omega)
        exact ⟨by rw [hu3_k]; exact hck2, hcs3 (by rw [hcs2]; exact containersAtFrom_nil _ _),
          hlist3 (fun o ho => Or.inr (hlist2 o ho)),
          n, by omega, n, by omega, Nat.le_refl _, by omega, htag_n,
          fun j hj hnj => by omega, by rw [hu3_ls]; exact hu2_ls, by rw [hu3_st]; exact hu2_st_ge,
          by rw [hu3_st]; exact hu2_st_lt, Or.inl rfl, fun j hj hnj => by omega, heff4⟩

private theorem bldGoodStack_of_corr_pub (st : State) (bl : Bld) (hcorr : stackAbs bl = absOf st)
    (hnl : NoLeafAfterList st) : BldGoodStack bl.stack := by
  cases hst : bl.stack with
  | nil => simp [BldGoodStack]
  | cons v rest =>
    have hrest_cont : ∀ m ∈ rest, isContainerKind m.kind = true := by
      intro m hm
      have hmem : nodeAbs m ∈ (stackAbs bl).tail := by
        rw [stackAbs, hst]; simp; exact ⟨m, hm, rfl⟩
      rw [hcorr, absOf] at hmem
      have hsub : nodeAbs m ∈ (st.containers.map cAbs).reverse := by
        cases hlf : st.leaf with
        | none => simp only [hlf, leafAbs, List.nil_append] at hmem; exact List.mem_of_mem_tail hmem
        | _ => simp only [hlf, leafAbs, List.singleton_append, List.tail_cons] at hmem; exact hmem
      rw [List.mem_reverse, List.mem_map] at hsub
      obtain ⟨c0, _, hc0⟩ := hsub
      cases c0 <;> cases hmk : m.kind <;> simp [cAbs, nodeAbs, hmk, isContainerKind] at hc0 ⊢
    refine ⟨hrest_cont, ?_⟩
    cases hrest : rest with
    | nil => trivial
    | cons w ws =>
      subst hrest
      have hvc : isContainerKind v.kind = true ∨ st.leaf ≠ .none := by
        cases hlf : st.leaf with
        | none =>
          left
          rw [stackAbs, hst, List.map_cons, absOf, hlf, leafAbs, List.nil_append] at hcorr
          have hmem : nodeAbs v ∈ (st.containers.map cAbs).reverse := by rw [← hcorr]; exact List.mem_cons_self
          rw [List.mem_reverse, List.mem_map] at hmem
          obtain ⟨c0, _, hc0⟩ := hmem
          cases c0 <;> cases hvk : v.kind <;> simp [cAbs, nodeAbs, hvk, isContainerKind] at hc0 ⊢
        | _ => right; intro h; cases h
      rcases hvc with h1 | hlf_ne
      · cases hvk : v.kind <;> simp [isContainerKind, hvk] at h1 ⊢
      · cases hvk : v.kind with
        | para _ =>
          cases hwk : w.kind <;> simp [hvk, hwk]
          rename_i o
          rw [stackAbs, hst, List.map_cons, List.map_cons, absOf] at hcorr
          have hlf_abs : ∃ x, leafAbs st.leaf = [x] := by
            cases hlf : st.leaf <;> simp [hlf, leafAbs] at hlf_ne ⊢
          obtain ⟨x, hx⟩ := hlf_abs
          rw [hx, List.singleton_append] at hcorr
          injection hcorr with _ htail
          have hgl : (st.containers.map cAbs).getLast? = some (nodeAbs w) := by
            have := congrArg List.head? htail
            simp only [List.head?_cons, List.head?_reverse] at this
            exact this.symm
          rw [List.getLast?_map] at hgl
          cases hglc : st.containers.getLast? with
          | none => rw [hglc] at hgl; simp at hgl
          | some c0 =>
            rw [hglc] at hgl; simp only [Option.map_some, Option.some.injEq] at hgl
            cases c0 with
            | list k => exact hnl hlf_ne k hglc
            | _ => simp [cAbs, nodeAbs, hwk] at hgl
        | _ => simp [hvk]

private theorem buildFrom_contInv (lines : List (List Char)) :
    ∀ n ≤ lines.length,
      ContInvAt lines n (stateBefore lines n).containers.length
        (buildFrom State.init ⟨[], []⟩ 0 (lines.take n))
  | 0, _ => ⟨⟨containersAtFrom_nil _ _, fun _ h => by simp [buildFrom] at h⟩, fun _ hp => by simp [stateBefore, State.init] at hp⟩
  | n + 1, hn => by
    rw [take_succ_of_lt lines n (by omega), buildFrom_append, buildFrom_line]
    have hpre : PreInv (lineStart lines n) (buildFrom State.init ⟨[], []⟩ 0 (lines.take n)) := by
      have := buildFrom_pre line_shape (lines.take n) State.init ⟨[], []⟩ 0 ⟨Fits.nil, fun _ h => by simp at h⟩
      simpa [lineStart] using this
    have hpre4 : PreInv (lineEnd lines n)
        (buildFrom State.init ⟨[], []⟩ 0 (lines.take (n + 1))) := by
      have := buildFrom_pre line_shape (lines.take (n + 1)) State.init ⟨[], []⟩ 0 ⟨Fits.nil, fun _ h => by simp at h⟩
      simpa [lineEnd, lineStart] using this
    rw [take_succ_of_lt lines n (by omega), buildFrom_append, buildFrom_line] at hpre4
    have hcorr : stackAbs (buildFrom State.init ⟨[], []⟩ 0 (lines.take n)) = absOf (stateBefore lines n) :=
      prefix_corr lines n
    have hgood := bldGoodStack_of_corr_pub _ _ hcorr (stateBefore_wf_and_noLeaf lines n).2
    have hih := buildFrom_contInv lines n (by omega)
    have hle : (List.take n (List.map List.length lines)).sum + (lines[n]?.getD []).length = lineEnd lines n := by
      simpa [lineStart] using (lineEnd_eq lines n (by omega)).symm
    have hpre4' : PreInv (lineEnd lines n)
        (((buildFrom State.init ⟨[], []⟩ 0 (lines.take n)).applyAll
          ⟨lineStart lines n, lineEnd lines n, textOf lines n⟩
          (advance (stateBefore lines n) (textOf lines n)).2).endLine (lineEnd lines n)) := by
      simpa [lineStart, stateBefore, stepAll, textOf, hle] using hpre4
    have hstep := contInvAt_step lines n (by omega) _ hpre hpre4' hcorr hgood hih
    simpa [lineStart, stateBefore, stepAll, textOf, hle] using hstep

theorem t2b_outContOK (lines : List (List Char)) : OutContOK lines (build lines) := by
  have hinv := buildFrom_contInv lines lines.length (Nat.le_refl _)
  rw [List.take_length] at hinv
  have hpre : PreInv (lines.map List.length).sum (buildFrom State.init ⟨[], []⟩ 0 lines) := by
    have := buildFrom_pre line_shape lines State.init ⟨[], []⟩ 0 ⟨Fits.nil, fun _ h => by simp at h⟩
    simpa using this
  have hcorr : stackAbs (buildFrom State.init ⟨[], []⟩ 0 lines) = absOf (stateBefore lines lines.length) := by
    simpa [List.take_length] using prefix_corr lines lines.length
  have hgood := bldGoodStack_of_corr_pub _ _ hcorr (stateBefore_wf_and_noLeaf lines lines.length).2
  have hlen := stackAbs_length_eq hcorr
  have hleaf_top : (stateBefore lines lines.length).containers.length <
      (buildFrom State.init ⟨[], []⟩ 0 lines).stack.length →
      ∀ v rest, (buildFrom State.init ⟨[], []⟩ 0 lines).stack = v :: rest → isContainerKind v.kind = false := by
    intro hlt v rest hst
    have hne : (stateBefore lines lines.length).leaf ≠ .none := by
      intro h0; rw [h0] at hlen; simp at hlen; omega
    exact stackAbs_leaf_top hcorr hne v rest hst
  exact contInvAt_closeAll lines (stateBefore lines lines.length).containers.length
    (lines.map List.length).sum _ hpre hgood hinv (by omega) (by split at hlen <;> omega) hleaf_top

theorem t2b_container_rules_proof : ContainerRules build := fun lines t hmem hc =>
  (t2b_outContOK lines).1 t hmem hc

theorem t2b_top_container_kind_proof : ∀ lines, ∀ t ∈ build lines, isContainer t.tag = true → KindAt lines t :=
  fun lines t hmem hc => (t2b_outContOK lines).2 t hmem hc

end StrataParse.Model
