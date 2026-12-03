import StrataParse.Openers

namespace StrataParse.Model

def ClosesMath (evs : List Event) : Prop := ∃ p, Event.mathEnd p ∈ evs

theorem math_events (st : State) (b : List Char) (hm : st.leaf = .math) (ha : AllMatch st b)
    (hn : ¬ Closer false (content st b)) :
    eventsWith maxNesting st b = [.mathLine (contentStart st b) b.length] := by
  have hp := prev_ok st b
  unfold PrevOk at hp
  have hc : closeScan false (content st b) = false := by
    cases h : closeScan false (content st b)
    · rfl
    · exact absurd ((closeScan_iff false _).mp h) hn
  unfold eventsWith advanceWith
  rw [matchContainers_eq]
  unfold AllMatch at ha
  unfold content contentStart at hc
  unfold contentStart at hp ⊢
  simp only [ha, beq_self_eq_true, ↓reduceIte, leafStep, leafEvents, hm, Cur.start]
  simp [hp, hc]

theorem s7_unclosed_math_emits_no_end (ls : List (List Char)) (h : ∀ l ∈ ls, ¬ Closer false l) :
    ∀ l ∈ ls, eventsWith maxNesting ⟨[], .math⟩ l = [.mathLine 0 l.length] ∧
      ¬ ClosesMath (eventsWith maxNesting ⟨[], .math⟩ l) := by
  intro l hl
  have he := math_events ⟨[], .math⟩ l rfl (top_level_all_match l _) (by rw [top_level_content]; exact h l hl)
  refine ⟨he, ?_⟩
  rw [he]
  rintro ⟨p, hp⟩
  simp at hp

theorem roomEvents_head (l : Line) (i : Option ListKind) (hu : l.unmatched = true) (hl : l.state.leaf ≠ .none) :
    (l.roomEvents i).head? = some .close := by
  unfold Line.roomEvents Line.closeEvents
  have : (l.state.leaf == .none) = false := by simpa using hl
  simp [hu, this]

theorem openBlocks_events_head (cap : Nat) (b : List Char) (l : Line) (c : Cur) (ml o : Bool)
    (hu : l.unmatched = true) (hl : l.state.leaf ≠ .none) :
    (openBlocks cap b false l c ml false o).2.head? = some .close := by
  have hr := roomEvents_head l
  have hc : l.closeEvents.head? = some .close := by
    have := hr none hu hl
    unfold Line.roomEvents at this
    unfold Line.closeEvents at this ⊢
    have h2 : (l.state.leaf == .none) = false := by simpa using hl
    simp [hu, h2]
  rw [openBlocks]
  simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals first
    | (simp only [List.head?_append, hr _ hu hl]; rfl)
    | (simp only [List.append_assoc, List.head?_append, hc]; rfl)
    | simp_all

theorem s8_container_end_closes_math_without_end (st : State) (b : List Char) (hm : st.leaf = .math)
    (hlt : matchedOf st b < st.containers.length) :
    (eventsWith maxNesting st b).head? = some .close := by
  unfold eventsWith advanceWith
  rw [matchContainers_eq]
  unfold matchedOf at hlt
  have hne : ((matchContainers b st.containers ⟨0, 0, false⟩ 0).2 == st.containers.length) = false := by
    simp; omega
  simp only [matchedOf, hne, Bool.false_eq_true, ↓reduceIte, List.nil_append, Bool.not_false, Bool.true_and,
    hm, Leaf.isPara]
  exact openBlocks_events_head _ _ _ _ _ _ rfl (by simp [hm])

theorem dash_facts (b sp : List Char) (at_ : Nat) (hs : b.drop at_ = '-' :: '-' :: '-' :: sp) (hsp : Spaces sp) :
    atx b at_ = none ∧ openFence b at_ = none ∧ mathOpen b at_ = none ∧ (∀ x, htmlStartAt b at_ x = none) ∧
      isThematic ('-' :: '-' :: '-' :: sp) = true := by
  have hg : b[at_]? = some '-' := by rw [← List.head?_drop, hs]; rfl
  refine ⟨by simp [atx, hs, runOf], by simp [openFence, hg], by simp [mathOpen, hs, runOf],
    fun x => by simp [htmlStartAt, hg], ?_⟩
  have hsp' : ∀ x ∈ sp, isSpace x = true := hsp
  simp only [isThematic, Bool.true_or, Bool.or_true, Bool.true_and, List.all_cons, BEq.rfl]
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · rw [List.all_eq_true]
    intro x hx
    simp [hsp' x hx]
  · simp only [List.filter_cons, BEq.rfl, ↓reduceIte, List.length_cons, decide_eq_true_eq]
    omega

def s11Events (st : State) (b : List Char) : List Event := [.rule (blockAt st b)]

theorem s11_rule_after_closed_math (st : State) (b sp : List Char) (ha : AllMatch st b) (hl : st.leaf = .none)
    (hi : indentAt st b < 4) (hr : Room st) (hs : lineRest st b = '-' :: '-' :: '-' :: sp) (hsp : Spaces sp) :
    advance st b = (⟨setLastEmptyFalse st.containers, .none⟩, s11Events st b) := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := dash_facts b sp _ hs hsp
  have hnb' := blank_false_of_rest hs
  have hlm : ∀ i, listMarker b (cursorOf st b) i = listMarker b (cursorOf st b) i := fun _ => rfl
  have hleaf : leafStep b st (cursorOf st b) = .inr st := by simp [leafStep, hl]
  have hle : leafEvents b st (cursorOf st b) = [] := by simp [leafEvents, hl]
  have e1 : Leaf.isPara .none = false := rfl
  unfold indentAt at hi
  have hi' : ¬ 4 ≤ indentOf b (cursorOf st b) := by omega
  unfold advance advanceWith s11Events
  rw [matchContainers_eq]
  unfold AllMatch at ha
  unfold lineRest at hs
  unfold blockAt at hs f1 f2 f3 f4 ⊢
  simp only [ha, beq_self_eq_true, ↓reduceIte, hleaf, hle, hl, e1, List.nil_append, Prod.mk.injEq]
  rw [openBlocks]
  simp only [hi', ↓reduceIte, hs, f1, f2, f3, f4, f5, Bool.false_eq_true,
    Bool.and_false, Bool.false_and, List.head?_cons, Option.some.injEq]
  refine ⟨?_, ?_⟩
  · simp [makeRoom_start st hr]
  · simp [makeRoom_start st hr, Line.roomEvents, Line.closeEvents, Line.closeUnmatched, hl]
    split
    · rename_i k hk
      exact absurd hk (hr.2 k)
    · rfl

theorem advance_fst (st : State) (b : List Char) : (advance st b).1 = step st b := rfl

theorem advance_snd (st : State) (b : List Char) : (advance st b).2 = eventsWith maxNesting st b := rfl

theorem drop_get_cons {b : List Char} {i : Nat} {x : Char} (h : b[i]? = some x) :
    b.drop i = x :: b.drop (i + 1) := by
  have hl := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons hl.1, hl.2]

theorem prev_after {b : List Char} {i : Nat} {x : Char} (h : b[i]? = some x) :
    prevNotDollar b (i + 1) = (x != '$') := by
  unfold prevNotDollar
  by_cases hx : x = '$' <;> simp [h, hx, bne]

theorem runOf_get : ∀ (l : List Char) (k : Nat), k < runOf l '$' → l[k]? = some '$'
  | [], k, h => by simp [runOf] at h
  | y :: r, k, h => by
    by_cases hy : y = '$'
    · subst hy
      cases k with
      | zero => rfl
      | succ k =>
        have : k < runOf r '$' := by
          unfold runOf at h ⊢
          simp at h
          omega
        simpa using runOf_get r k this
    · have : runOf (y :: r) '$' = 0 := by simp [runOf, hy]
      omega

theorem dollar_run_prev {b : List Char} {i : Nat} (h : b[i]? = some '$') :
    prevNotDollar b (i + runOf (b.drop i) '$') = false := by
  have hn : 1 ≤ runOf (b.drop i) '$' := by rw [drop_get_cons h]; simp [runOf]
  have hg := runOf_get (b.drop i) (runOf (b.drop i) '$' - 1) (by omega)
  rw [List.getElem?_drop] at hg
  unfold prevNotDollar
  have e : i + runOf (b.drop i) '$' - 1 = i + (runOf (b.drop i) '$' - 1) := by omega
  simp [e, hg]
  omega

theorem mathCloser_isSome (b : List Char) (i : Nat) :
    (mathCloser b i).isSome = closeScan (!prevNotDollar b i) (b.drop i) := by
  fun_induction mathCloser b i with
  | case1 i h =>
    rw [List.drop_eq_nil_of_le (by simpa using h)]
    simp [closeScan]
  | case2 i h ih =>
    rw [ih, drop_get_cons h, closeScan]
    cases h1 : b[i + 1]? with
    | none =>
      have : b.length ≤ i + 1 := by simpa using h1
      simp [List.drop_eq_nil_of_le this, List.drop_eq_nil_of_le (show b.length ≤ i + 2 by omega), closeScan]
    | some y =>
      rw [drop_get_cons h1]
      simp [prevNotDollar, h1, bne]
  | case3 i h hc =>
    rw [drop_get_cons h, closeScan]
    rw [drop_get_cons h] at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    simp only [hc.1.1, hc.1.2]
    simp
    left
    simpa using hc.2
  | case4 i h hc ih =>
    rw [ih, dollar_run_prev h]
    rw [drop_get_cons h] at hc ⊢
    rw [closeScan]
    have e : (b.drop (i + 1)).tail = b.drop (i + 2) := by simp [List.tail_drop]
    rw [e] at ⊢
    have hd : b.drop (i + runOf ('$' :: b.drop (i + 1)) '$') =
        (b.drop (i + 1)).drop (runOf ('$' :: b.drop (i + 1)) '$' - 1) := by
      have hn : 1 ≤ runOf ('$' :: b.drop (i + 1)) '$' := by simp [runOf]
      rw [List.drop_drop]
      congr 1
      omega
    rw [hd]
    have hc' : ¬ (runOf ('$' :: b.drop (i + 1)) '$' == 2 && !!prevNotDollar b i && restBlank (b.drop (i + 2))) = true := by
      simpa [List.tail_drop] using hc
    simp only [Bool.not_not] at hc' ⊢
    simp [hc']
  | case5 i x hx1 hx2 h ih =>
    rw [ih, drop_get_cons h, prev_after h]
    have e : ∀ pd, closeScan pd (x :: b.drop (i + 1)) = closeScan false (b.drop (i + 1)) := by
      intro pd
      rw [closeScan.eq_def]
      split <;> simp_all
    have hx : (x != '$') = true := by simpa [bne] using hx2
    rw [e, hx]
    rfl

theorem mathCloser_some (b : List Char) (i p : Nat) (h : mathCloser b i = some p) :
    i ≤ p ∧ b[p]? = some '$' ∧ runOf (b.drop p) '$' = 2 ∧ prevNotDollar b p = true ∧
      Spaces (b.drop (p + 2)) := by
  fun_induction mathCloser b i with
  | case1 i _ => simp at h
  | case2 i _ ih => have := ih h; exact ⟨by omega, this.2⟩
  | case3 i hg hc =>
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨Nat.le_refl _, hg, hc.1.1, hc.1.2, (restBlank_iff _).mp hc.2⟩
  | case4 i _ _ ih => have := ih h; exact ⟨by omega, this.2⟩
  | case5 i x _ _ _ ih => have := ih h; exact ⟨by omega, this.2⟩

theorem math_close_consistent (b : List Char) (st : State) (c : Cur) (hm : st.leaf = .math) :
    leafStep b st c = .inl (some ⟨st.containers, .none⟩) ↔ ∃ p, Event.mathEnd p ∈ leafEvents b st c := by
  unfold leafStep leafEvents
  simp only [hm]
  split <;> simp_all

end StrataParse.Model
