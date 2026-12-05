import StrataParse.ShapeOB
import StrataParse.Openers

namespace StrataParse.Model

def EventOK (n : Nat) : Event → Prop
  | .quote a | .list a _ | .rule a | .math a | .mathEnd a | .html a | .limit a => a ≤ n
  | .item p m q => p ≤ n ∧ m ≤ q ∧ q ≤ n
  | .para a e | .paraLine a e | .code a e _ | .indented a e | .mathLine a e => a ≤ e ∧ e ≤ n
  | .atx a _ s e => a ≤ s ∧ s ≤ e ∧ e ≤ n
  | .fence a info => a ≤ n ∧ ∀ s e, info = some (s, e) → s ≤ e ∧ e ≤ n
  | .close | .setext _ | .blank | .fenceEnd | .htmlEnd => True

def AllOK (n : Nat) (es : List Event) : Prop := ∀ e ∈ es, EventOK n e

theorem AllOK.append {n : Nat} {xs ys : List Event} (hx : AllOK n xs) (hy : AllOK n ys) : AllOK n (xs ++ ys) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact hx e h
  · exact hy e h

theorem AllOK.nil (n : Nat) : AllOK n [] := fun _ h => by simp at h

theorem AllOK.one {n : Nat} {e : Event} (h : EventOK n e) : AllOK n [e] := by
  intro x hx
  rw [List.mem_singleton.mp hx]
  exact h

theorem AllOK.closes {n : Nat} {es : List Event} (h : ∀ e ∈ es, e = .close) : AllOK n es := by
  intro e he
  rw [h e he]
  exact trivial

theorem allOK_closeEvents (n : Nat) (l : Line) : AllOK n l.closeEvents := AllOK.closes (closeEvents_close l)

theorem allOK_roomEvents (n : Nat) (l : Line) (i : Option ListKind) : AllOK n (l.roomEvents i) :=
  AllOK.closes (roomEvents_close l i)

theorem start_le (b : List Char) (c : Cur) (h : PT b c) : c.start ≤ b.length := by
  unfold Cur.start
  split
  · rename_i hp
    have := (List.getElem?_eq_some_iff.mp (h.1 hp)).1
    omega
  · exact h.2

theorem ite_le_of {c : Prop} [Decidable c] {a b n : Nat} (ha : c → a ≤ n) (hb : ¬ c → b ≤ n) :
    (if c then a else b) ≤ n := by
  split
  · exact ha ‹c›
  · exact hb ‹¬ c›

theorem le_ite_of {c : Prop} [Decidable c] {a b n : Nat} (ha : c → n ≤ a) (hb : ¬ c → n ≤ b) :
    n ≤ (if c then a else b) := by
  split
  · exact ha ‹c›
  · exact hb ‹¬ c›

theorem trimEnd_le (b : List Char) (start : Nat) : ∀ n, trimEnd b start n ≤ n
  | 0 => by simp [trimEnd]
  | n + 1 => by
    rw [trimEnd]
    exact ite_le_of (fun _ => Nat.le_succ_of_le (trimEnd_le b start n)) (fun _ => Nat.le_refl _)

theorem trimEnd_ge (b : List Char) (start : Nat) : ∀ n, start ≤ n → start ≤ trimEnd b start n
  | 0, h => by simp [trimEnd]; omega
  | n + 1, h => by
    rw [trimEnd]
    refine le_ite_of (fun hc => trimEnd_ge b start n ?_) (fun _ => h)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    omega

theorem hashEnd_le (b : List Char) (start : Nat) : ∀ n, hashEnd b start n ≤ n
  | 0 => by simp [hashEnd]
  | n + 1 => by
    rw [hashEnd]
    exact ite_le_of (fun _ => Nat.le_succ_of_le (hashEnd_le b start n)) (fun _ => Nat.le_refl _)

theorem hashEnd_ge (b : List Char) (start : Nat) : ∀ n, start ≤ n → start ≤ hashEnd b start n
  | 0, h => by simp [hashEnd]; omega
  | n + 1, h => by
    rw [hashEnd]
    refine le_ite_of (fun hc => hashEnd_ge b start n ?_) (fun _ => h)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    omega

theorem skipSpaces_le (b : List Char) (i : Nat) (h : i ≤ b.length) : skipSpaces b i ≤ b.length := by
  fun_induction skipSpaces b i with
  | case1 i c hc hs ih =>
    have := (List.getElem?_eq_some_iff.mp hc).1
    exact ih (by omega)
  | case2 => exact h
  | case3 => exact h

theorem atx_ok (b : List Char) (at_ : Nat) (lv s e : Nat) (h : atx b at_ = some (lv, s, e)) :
    at_ ≤ s ∧ s ≤ e ∧ e ≤ b.length := by
  unfold atx at h
  generalize hr : runOf (b.drop at_) '#' = r at h
  have hrl := runOf_le (b.drop at_) '#'
  rw [hr, List.length_drop] at hrl
  have key : 1 ≤ r → at_ ≤ skipSpaces b (at_ + r) ∧ skipSpaces b (at_ + r) ≤ b.length := by
    intro h1
    have hlt : at_ < b.length := by
      rcases Nat.lt_or_ge at_ b.length with hl | hl
      · exact hl
      · rw [List.drop_eq_nil_of_le hl] at hr
        simp [runOf] at hr
        omega
    exact ⟨Nat.le_trans (by omega) (skipSpaces_ge b _), skipSpaces_le b _ (by omega)⟩
  have fin : ∀ st, at_ ≤ st → st ≤ b.length → ∀ (c : Prop) [Decidable c],
      at_ ≤ st ∧ st ≤ trimEnd b st (if c then hashEnd b st (trimEnd b st b.length) else trimEnd b st b.length) ∧
        trimEnd b st (if c then hashEnd b st (trimEnd b st b.length) else trimEnd b st b.length) ≤ b.length := by
    intro st h0 h1 c _
    have t0 := trimEnd_ge b st b.length h1
    have t1 := trimEnd_le b st b.length
    have c0 := hashEnd_ge b st (trimEnd b st b.length) t0
    have c1 := hashEnd_le b st (trimEnd b st b.length)
    have x0 : st ≤ (if c then hashEnd b st (trimEnd b st b.length) else trimEnd b st b.length) :=
      le_ite_of (fun _ => c0) (fun _ => t0)
    have x1 : (if c then hashEnd b st (trimEnd b st b.length) else trimEnd b st b.length) ≤ b.length :=
      ite_le_of (fun _ => by omega) (fun _ => t1)
    exact ⟨h0, trimEnd_ge b st _ x0, Nat.le_trans (trimEnd_le b st _) x1⟩
  have pos : ∀ (x : Bool), ¬ ((!(decide (1 ≤ r) && decide (r ≤ 6))) || x) = true → 1 ≤ r := by
    intro x hn
    cases r with
    | zero => simp at hn
    | succ k => omega
  cases hb : b[at_ + r]? <;> simp only [hb] at h <;> split at h
  · cases h
  · rename_i hn
    have ⟨k0, k1⟩ := key (pos _ hn)
    injection h with h
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact fin _ k0 k1 _
  · cases h
  · rename_i hn
    have ⟨k0, k1⟩ := key (pos _ hn)
    injection h with h
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact fin _ k0 k1 _

theorem fence_ok (b : List Char) (at_ : Nat) (ch : Char) (n : Nat) (info : Option (Nat × Nat))
    (h : openFence b at_ = some (ch, n, info)) : ∀ s e, info = some (s, e) → s ≤ e ∧ e ≤ b.length := by
  intro s e hi
  unfold openFence at h
  split at h
  · split at h
    · simp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · injection h with h
          simp only [Prod.mk.injEq] at h
          obtain ⟨-, -, rfl⟩ := h
          split at hi
          · rename_i hlt
            injection hi with hi
            simp only [Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl⟩ := hi
            exact ⟨by omega, trimEnd_le _ _ _⟩
          · cases hi
    · cases h
  · cases h

theorem mathCloser_ok (b : List Char) (i r : Nat) (h : mathCloser b i = some r) : i ≤ r ∧ r < b.length := by
  fun_induction mathCloser b i with
  | case1 => simp at h
  | case2 i _ ih => have := ih h; omega
  | case3 i hg _ =>
    simp only [Option.some.injEq] at h
    subst h
    have := (List.getElem?_eq_some_iff.mp hg).1
    omega
  | case4 i hg _ ih =>
    have := ih h
    have := runOf_pos_of_get hg
    omega
  | case5 i x _ _ _ ih => have := ih h; omega

theorem mathCloser_getD (b : List Char) (i : Nat) (h : i ≤ b.length) :
    i ≤ (mathCloser b i).getD b.length ∧ (mathCloser b i).getD b.length ≤ b.length := by
  cases hm : mathCloser b i with
  | none => simp [h]
  | some r =>
    have := mathCloser_ok b i r hm
    simp only [Option.getD_some]
    omega

theorem runOf_pos_fits {b : List Char} {at_ n : Nat} (h : runOf (b.drop at_) '$' = n) (hn : 1 ≤ n) :
    at_ + n ≤ b.length := by
  have := runOf_le (b.drop at_) '$'
  simp only [List.length_drop] at this
  cases n with
  | zero => omega
  | succ k =>
    have : at_ < b.length := by
      rcases Nat.lt_or_ge at_ b.length with hl | hl
      · exact hl
      · simp [List.drop_eq_nil_of_le hl, runOf] at h
    omega

theorem math_closed_ok (b : List Char) (at_ : Nat) (h : mathOpen b at_ = some .closed) :
    at_ + 2 ≤ mathCloseAt b at_ ∧ mathCloseAt b at_ ≤ b.length := by
  unfold mathOpen at h
  simp only at h
  unfold mathCloseAt
  split at h
  · rename_i h4
    have hr : runOf (b.drop at_) '$' = 4 := by simp_all
    have := runOf_pos_fits hr (by decide)
    simp [hr]
    omega
  · split at h
    · cases h
    · rename_i h2
      have hr : runOf (b.drop at_) '$' = 2 := by simp_all
      have h2l := runOf_pos_fits hr (by decide)
      simp only [hr]
      have := mathCloser_getD b (at_ + 2) h2l
      simp only [show ((2 : Nat) == 4) = false from rfl, Bool.false_eq_true, ite_false]
      omega

theorem math_open_ok (b : List Char) (at_ : Nat) (h : mathOpen b at_ = some .openBlock) : at_ + 2 ≤ b.length := by
  unfold mathOpen at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i h2
      have hr : runOf (b.drop at_) '$' = 2 := by simp_all
      exact runOf_pos_fits hr (by decide)

theorem pt_stripCols (b : List Char) : ∀ (n : Nat) (c : Cur), PT b c → PT b (stripCols b n c)
  | 0, c, h => h
  | n + 1, c, h => by
    unfold stripCols
    split
    · exact pt_stripCols b n _ (pt_advCols b 1 c h)
    · exact h

theorem AllOK.two {n : Nat} {a b : Event} (ha : EventOK n a) (hb : EventOK n b) : AllOK n [a, b] := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ha
  · rw [List.mem_singleton.mp hx]; exact hb

theorem allOK_append_iff {n : Nat} {xs ys : List Event} : AllOK n (xs ++ ys) ↔ AllOK n xs ∧ AllOK n ys := by
  simp only [AllOK, List.mem_append, or_imp, forall_and]

theorem allOK_cons {n : Nat} {e : Event} {es : List Event} : AllOK n (e :: es) ↔ EventOK n e ∧ AllOK n es := by
  simp only [AllOK, List.mem_cons, forall_eq_or_imp]

theorem allOK_nil_iff {n : Nat} : AllOK n [] ↔ True := iff_true_intro (AllOK.nil n)

theorem leaf_ok (b : List Char) (st : State) (c : Cur) (h : PT b c) : AllOK b.length (leafEvents b st c) := by
  have hs := start_le b c h
  have hm := mathCloser_getD b c.start hs
  have h4 := start_le b _ (pt_advCols b 4 c h)
  have hst := fun k => start_le b _ (pt_stripCols b k c h)
  unfold leafEvents
  split <;> (try dsimp only) <;> (repeat' split) <;>
    (try simp only [allOK_cons, allOK_nil_iff, EventOK, Nat.le_refl, and_true])
  all_goals first | omega | exact hst _

theorem listMarker_len (b : List Char) (c : Cur) (i : Bool) (m : Marker) (h : listMarker b c i = some m) :
    (nonspace b c).1 + m.len ≤ b.length := by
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
        simp only
        omega
      · simp at h

theorem ob_ok (cap : Nat) (b : List Char) (c : Cur) (l : Line) (lc ml pt o : Bool) (hpt : PT b c) :
    AllOK b.length (openBlocks cap b lc l c ml pt o).2 := by
  have hle := nonspace_le b c hpt.2
  have hge := nonspace_ge b c
  have hind := start_le b _ (pt_advCols b 4 c hpt)
  have hcl := hpt.2
  rw [openBlocks]
  simp only
  split
  · repeat' split
    all_goals simp only [allOK_append_iff, allOK_cons, allOK_nil_iff, allOK_roomEvents, allOK_closeEvents, EventOK, and_true,
        true_and]
    all_goals omega
  · split
    · rename_i hq
      have ⟨hqp, hqg⟩ := pt_quoteCursor b c hq
      have hqe := hqp.2
      have hrec : ∀ l', AllOK b.length (openBlocks cap b lc l' (quoteCursor b c) false false true).2 :=
        fun l' => ob_ok cap b (quoteCursor b c) l' lc false false true hqp
      split
      · simp only [allOK_append_iff, allOK_cons, allOK_nil_iff, allOK_roomEvents, EventOK, and_true,
        true_and]
        omega
      · simp only [allOK_append_iff, allOK_cons, allOK_nil_iff, allOK_roomEvents, EventOK, hrec, and_true, true_and]
        omega
    · split
      · rename_i lv st en hat
        have := atx_ok b _ lv st en hat
        split
        all_goals simp only [allOK_append_iff, allOK_cons, allOK_nil_iff, allOK_roomEvents, EventOK, and_true,
        true_and]
        all_goals omega
      · split
        · rename_i ch n info hf
          have := fence_ok b _ ch n info hf
          split
          · simp only [allOK_append_iff, allOK_cons, allOK_nil_iff, allOK_roomEvents, EventOK, and_true,
        true_and]
            omega
          · simp only [allOK_append_iff, allOK_cons, allOK_nil_iff, allOK_roomEvents, EventOK, and_true,
        true_and]
            exact ⟨hle, this⟩
        · split
          · rename_i hm
            have := math_closed_ok b _ hm
            split
            all_goals simp only [allOK_append_iff, allOK_cons, allOK_nil_iff, allOK_roomEvents, EventOK, and_true,
        true_and]
            all_goals omega
          · rename_i hm
            have := math_open_ok b _ hm
            split
            all_goals simp only [allOK_append_iff, allOK_cons, allOK_nil_iff, allOK_roomEvents, EventOK, and_true,
        true_and]
            all_goals omega
          · split
            · repeat' split
              all_goals simp only [allOK_append_iff, allOK_cons, allOK_nil_iff, allOK_roomEvents, EventOK, and_true,
        true_and]
              all_goals omega
            · split
              · exact AllOK.one trivial
              · split
                · repeat' split
                  all_goals simp only [allOK_append_iff, allOK_cons, allOK_nil_iff, allOK_roomEvents, EventOK, and_true,
        true_and]
                  all_goals omega
                · split
                  · rename_i m hmk
                    obtain ⟨_, hmc, hmp⟩ := listMarker_facts b c pt m hmk hpt
                    have hml := listMarker_len b c pt m hmk
                    have hme := hmc.2
                    have hrec : ∀ l', AllOK b.length (openBlocks cap b lc l' m.cur false false true).2 :=
                      fun l' => ob_ok cap b m.cur l' lc false false true hmc
                    repeat' split
                    all_goals simp only [allOK_append_iff, allOK_cons, allOK_nil_iff, allOK_roomEvents, EventOK, hrec,
                      and_true, true_and]
                    all_goals omega
                  · repeat' split
                    all_goals simp only [allOK_append_iff, allOK_cons, allOK_nil_iff, allOK_roomEvents, allOK_closeEvents, EventOK, and_true,
        true_and]
                    all_goals omega
termination_by b.length - c.pos
decreasing_by
  all_goals omega

theorem events_in_line (st : State) (b : List Char) : ∀ e ∈ (advance st b).2, EventOK b.length e := by
  unfold advance advanceWith
  have hpt : PT b (matchContainers b st.containers ⟨0, 0, false⟩ 0).1 :=
    pt_matchContainers b _ _ _ ⟨fun h => by simp at h, Nat.zero_le _⟩
  generalize matchContainers b st.containers ⟨0, 0, false⟩ 0 = r at hpt
  obtain ⟨c, matched⟩ := r
  simp only
  have hleaf := leaf_ok b st c hpt
  have hob := fun (l : Line) (lc ml pt : Bool) => ob_ok maxNesting b c l lc ml pt false hpt
  by_cases hall : (matched == st.containers.length) = true
  · simp only [hall, ite_true]
    split
    · exact hleaf
    · exact hleaf
    · exact AllOK.append hleaf (hob _ _ _ _)
  · simp only [hall, Bool.false_eq_true, ite_false]
    exact AllOK.append (AllOK.nil _) (hob _ _ _ _)

end StrataParse.Model
