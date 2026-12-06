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

end StrataParse.Model
