import AnthologyParse.BuildFits
import AnthologyParse.Cursor

namespace AnthologyParse.Model

def PT (b : List Char) (c : Cur) : Prop := (c.part = true → b[c.pos]? = some '\t') ∧ c.pos ≤ b.length

theorem pt_advCols (b : List Char) : ∀ (n : Nat) (c : Cur), PT b c → PT b (advCols b n c)
  | 0, c, h => h
  | n + 1, c, h => by
    unfold advCols
    split
    · rename_i hb
      have hl := (List.getElem?_eq_some_iff.mp hb).1
      split
      · exact pt_advCols b n _ ⟨fun h => by simp at h, by simp; omega⟩
      · exact pt_advCols b n _ ⟨fun _ => hb, by simp; omega⟩
    · rename_i x _ hb
      have hl := (List.getElem?_eq_some_iff.mp hb).1
      exact pt_advCols b n _ ⟨fun h => by simp at h, by simp; omega⟩
    · exact h

theorem nsGo_le (l : List Char) (p col : Nat) : (nsGo l p col).1 ≤ p + l.length := by
  fun_induction nsGo l p col <;> simp_all <;> omega

theorem nonspace_le (b : List Char) (c : Cur) (h : c.pos ≤ b.length) : (nonspace b c).1 ≤ b.length := by
  have := nsGo_le (b.drop c.pos) c.pos c.col
  simp only [List.length_drop] at this
  unfold nonspace
  omega

theorem pt_toNonspace (b : List Char) (c : Cur) (h : PT b c) : PT b (toNonspace b c) :=
  ⟨fun h => by simp [toNonspace] at h, nonspace_le b c h.2⟩

theorem pt_advBytes (b : List Char) (c : Cur) (n : Nat) (h : c.pos + n ≤ b.length) : PT b (advBytes c n) :=
  ⟨fun h => by simp [advBytes] at h, h⟩

theorem pt_spaceScan (b : List Char) (start : Cur) : ∀ (n : Nat) (c : Cur), PT b c → PT b (spaceScan b start n c)
  | 0, c, h => h
  | n + 1, c, h => by
    unfold spaceScan
    split
    · exact pt_spaceScan b start n _ (pt_advCols b 1 c h)
    · exact h

theorem pt_markerRest (b : List Char) (start : Cur) (h : PT b start) : PT b (markerRest b start).1 := by
  unfold markerRest
  simp only
  split
  · split
    · exact pt_advCols b 1 start h
    · exact h
  · exact pt_spaceScan b start 6 start h

theorem markerKind_len {s : List Char} {i : Bool} {k : ListKind} {e : Nat} (h : markerKind s i = some (k, e)) :
    e + 1 ≤ s.length := by
  unfold markerKind at h
  split at h
  · rename_i m t
    split at h
    · cases h; simp
    · dsimp only at h
      split at h
      · split at h
        · rename_i d hd
          have := (List.getElem?_eq_some_iff.mp hd).1
          split at h
          · split at h
            · cases h
            · cases h; omega
          · cases h
        · cases h
      · cases h
  · cases h

theorem listMarker_facts (b : List Char) (c : Cur) (i : Bool) (m : Marker) (h : listMarker b c i = some m)
    (_hc : PT b c) : (nonspace b c).1 < b.length ∧ PT b m.cur ∧ c.pos < m.cur.pos := by
  have hgt := listMarker_cursor_gt b c i m h
  unfold listMarker at h
  simp only at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i kind extra hk
      have hlen := markerKind_len hk
      simp only [List.length_drop] at hlen
      split at h
      · injection h with h
        subst h
        refine ⟨by omega, ?_, hgt.1⟩
        exact pt_markerRest b _ (pt_advBytes b _ _ (by simp [toNonspace]; omega))
      · simp at h

theorem pt_quoteCursor (b : List Char) (c : Cur) (hq : (b.drop (nonspace b c).1).head? = some '>') :
    PT b (quoteCursor b c) ∧ (nonspace b c).1 < (quoteCursor b c).pos := by
  have hl := lt_length_of_drop_head hq
  have h1 : PT b (advBytes (toNonspace b c) 1) := pt_advBytes b _ _ (by simp [toNonspace]; omega)
  unfold quoteCursor
  split
  · exact ⟨pt_advCols b 1 _ h1, by have := advCols_ge b 1 (advBytes (toNonspace b c) 1); simp_all [advBytes, toNonspace]; omega⟩
  · exact ⟨h1, by simp [advBytes, toNonspace]⟩

theorem pt_matchContainers (b : List Char) :
    ∀ (cs : List Container) (c : Cur) (k : Nat), PT b c → PT b (matchContainers b cs c k).1
  | [], _, _, h => h
  | .quote :: rest, c, k, h => by
    unfold matchContainers
    dsimp only
    split
    · rename_i hc
      have hq : (b.drop (nonspace b c).1).head? = some '>' := by
        rw [List.head?_drop]; simp_all
      have := (pt_quoteCursor b c hq).1
      unfold quoteCursor at this
      exact pt_matchContainers b rest _ _ this
    · exact h
  | .list _ :: rest, c, k, h => by
    unfold matchContainers
    exact pt_matchContainers b rest _ _ h
  | .item w e :: rest, c, k, h => by
    unfold matchContainers
    split
    · exact h
    · split
      · exact pt_matchContainers b rest _ _ (pt_advCols b w c h)
      · split
        · exact pt_matchContainers b rest _ _ (pt_toNonspace b c h)
        · exact h

theorem advCols_start_le (b : List Char) : ∀ (n : Nat) (c : Cur), PT b c → n ≤ indentOf b c →
    (advCols b n c).start ≤ (nonspace b c).1 := by
  have base : ∀ c : Cur, PT b c → c.start ≤ (nonspace b c).1 := by
    intro c h
    unfold Cur.start
    split
    · rename_i hp
      have := nonspace_moves_part b c (h.1 hp)
      omega
    · have := nonspace_ge b c
      omega
  intro n
  induction n with
  | zero => intro c h _; exact base c h
  | succ n ih =>
    intro c h hn
    unfold advCols
    split
    · rename_i hb
      have hl := (List.getElem?_eq_some_iff.mp hb).1
      split
      · rename_i hc
        have hc' : (c.col + 1) % 4 = 0 := by simpa using hc
        have e := nonspace_tab_step b c hb hc'
        rw [← e]
        refine ih ⟨c.pos + 1, c.col + 1, false⟩ ⟨fun h => by simp at h, by simp; omega⟩ ?_
        unfold indentOf at hn ⊢
        rw [e]
        simp only at hn ⊢
        omega
      · rename_i hc
        have hc' : ¬ (c.col + 1) % 4 = 0 := by simpa using hc
        have e := nonspace_tab_part b c hb hc'
        rw [← e]
        refine ih ⟨c.pos, c.col + 1, true⟩ ⟨fun _ => hb, by simp; omega⟩ ?_
        unfold indentOf at hn ⊢
        rw [e]
        simp only at hn ⊢
        omega
    · rename_i x hx hb
      have hl := (List.getElem?_eq_some_iff.mp hb).1
      by_cases hs : x = ' '
      · subst hs
        have e := nonspace_space b c hb
        rw [← e]
        refine ih ⟨c.pos + 1, c.col + 1, false⟩ ⟨fun h => by simp at h, by simp; omega⟩ ?_
        unfold indentOf at hn ⊢
        rw [e]
        simp only at hn ⊢
        omega
      · have ht : x ≠ '\t' := fun e => hx e
        unfold indentOf at hn
        rw [nonspace_other b c x hb hs ht] at hn
        simp at hn
    · exact base c h

end AnthologyParse.Model
