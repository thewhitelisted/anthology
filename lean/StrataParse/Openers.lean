import StrataParse.Rules

namespace StrataParse.Model

def blockAt (st : State) (b : List Char) : Nat := (nonspace b (cursorOf st b)).1

def indentAt (st : State) (b : List Char) : Nat := indentOf b (cursorOf st b)

def lineRest (st : State) (b : List Char) : List Char := b.drop (blockAt st b)

def Room (st : State) : Prop := st.containers.length < maxNesting ∧ ∀ k, st.containers.getLast? ≠ some (.list k)

def Clean (x : List Char) : Prop :=
  x ≠ [] ∧ x.head? ≠ some '$' ∧ x.getLast? ≠ some '$' ∧ backslashRun x % 2 = 0 ∧ ¬ Pair x

theorem openScan_none_iff (pd : Bool) (s : List Char) : openScan pd s = none ↔ ¬ PairAt Any pd s := by
  match s with
  | [] => simp [openScan, pair_nil]
  | x :: r =>
    by_cases h1 : x = '\\'
    · subst h1
      rw [openScan, pair_cons_backslash]
      exact openScan_none_iff _ _
    · by_cases h2 : x = '$'
      · subst h2
        rw [openScan, pair_cons_dollar]
        by_cases hc : (runOf ('$' :: r) '$' == 2 && !pd) = true
        · simp only [hc, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
          simp [hc, Any]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          rw [openScan_none_iff true]
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true, not_and] at hc
          constructor
          · rintro h (⟨a, b, -⟩ | h')
            · exact hc a b
            · exact h h'
          · intro h h'
            exact h (Or.inr h')
      · rw [pair_cons_other h1 h2]
        have : openScan pd (x :: r) = openScan false r := by
          rw [openScan.eq_def]; simp
        rw [this]
        exact openScan_none_iff false r
termination_by s.length
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem takeWhile_append_of_not {p : Char → Bool} :
    ∀ {x : List Char} (t : List Char), (∃ a ∈ x, p a = false) → (x ++ t).takeWhile p = x.takeWhile p
  | [], _, ⟨_, h, _⟩ => by simp at h
  | y :: x, t, ⟨a, ha, hpa⟩ => by
    by_cases hy : p y = true
    · simp only [List.cons_append, List.takeWhile_cons, hy, ↓reduceIte, List.cons.injEq, true_and]
      rcases List.mem_cons.mp ha with rfl | ha
      · simp [hy] at hpa
      · exact takeWhile_append_of_not t ⟨a, ha, hpa⟩
    · simp [hy]

theorem dropWhile_ne_nil {p : Char → Bool} :
    ∀ {x : List Char}, (∃ a ∈ x, p a = false) → x.dropWhile p ≠ []
  | [], ⟨_, h, _⟩ => by simp at h
  | y :: x, ⟨a, ha, hpa⟩ => by
    by_cases hy : p y = true
    · simp only [List.dropWhile_cons, hy, ↓reduceIte]
      rcases List.mem_cons.mp ha with rfl | ha
      · simp [hy] at hpa
      · exact dropWhile_ne_nil ⟨a, ha, hpa⟩
    · simp [hy]

theorem exists_not_dollar {x : List Char} (hx : x ≠ []) (hl : x.getLast? ≠ some '$') :
    ∃ a ∈ x, (a == '$') = false := by
  refine ⟨x.getLast hx, List.getLast_mem hx, ?_⟩
  rw [List.getLast?_eq_some_getLast hx] at hl
  simpa using hl

theorem runOf_le (l : List Char) (c : Char) : runOf l c ≤ l.length := by
  unfold runOf
  induction l with
  | nil => simp
  | cons y r ih =>
    by_cases h : (y == c) = true
    · simp only [List.takeWhile_cons, h, ↓reduceIte, List.length_cons]; omega
    · simp [h]

theorem backslashRun_two (y : Char) (r : List Char) :
    backslashRun ('\\' :: y :: r) % 2 = backslashRun r % 2 := by
  have := backslashRun_append ['\\', y] r
  simp only [List.cons_append, List.nil_append] at this
  rw [this]
  split
  · rw [backslashRun_all (q := r) ‹_›]
    by_cases hy : y = '\\'
    · subst hy
      have : backslashRun ['\\', '\\'] = 2 := rfl
      omega
    · have : backslashRun ['\\', y] = 0 := by
        have := backslashRun_append ['\\'] [y]
        simp only [List.cons_append, List.nil_append] at this
        rw [this]; simp [hy, backslashRun_single_ne hy]
      omega
  · rfl

theorem dollar_split (r : List Char) :
    '$' :: r = ('$' :: r).takeWhile (· == '$') ++ r.drop (runOf ('$' :: r) '$' - 1) := by
  have hn1 : 1 ≤ runOf ('$' :: r) '$' := by simp [runOf]
  have hD : r.drop (runOf ('$' :: r) '$' - 1) = ('$' :: r).drop (runOf ('$' :: r) '$') := by
    obtain ⟨k, hk⟩ : ∃ k, runOf ('$' :: r) '$' = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hn1).symm⟩
    rw [hk]; simp
  rw [hD]
  unfold runOf
  rw [drop_takeWhile_length]
  exact List.takeWhile_append_dropWhile.symm

theorem openScan_append (t : List Char) (x : List Char) (pd : Bool) (hx : x ≠ [])
    (hl : x.getLast? ≠ some '$') (hb : backslashRun x % 2 = 0) (hn : ¬ PairAt Any pd x) :
    openScan pd (x ++ t) = openScan false t := by
  match x, hx with
  | y :: r, _ =>
    by_cases h1 : y = '\\'
    · subst h1
      match hr0 : r with
      | [] => exact absurd hb (by rw [backslashRun_single_bs]; decide)
      | z :: r' =>
        have e : openScan pd ('\\' :: z :: r' ++ t) = openScan (some z == some '$') (r' ++ t) := by
          rw [List.cons_append, List.cons_append, openScan]
          rfl
        rw [e]
        by_cases hr : r' = []
        · subst hr
          have : z ≠ '$' := by intro e; subst e; simp at hl
          have hz : (z == '$') = false := by simpa using this
          simp only [List.nil_append, Option.some_beq_some, hz]
        · rw [pair_cons_backslash] at hn
          exact openScan_append t r' _ hr (getLast?_cons_ne (getLast?_cons_ne hl (by simp)) hr)
            (by rw [← backslashRun_two z r']; exact hb) hn
    · by_cases h2 : y = '$'
      · subst h2
        have hne := exists_not_dollar (x := '$' :: r) (by simp) hl
        have hrun : runOf ('$' :: (r ++ t)) '$' = runOf ('$' :: r) '$' := by
          unfold runOf
          rw [← List.cons_append, takeWhile_append_of_not t hne]
        have hsplit := dollar_split r
        have hT := dollars_of_takeWhile ('$' :: r)
        generalize hD : r.drop (runOf ('$' :: r) '$' - 1) = D at hsplit
        have hDne : D ≠ [] := by
          have := dropWhile_ne_nil hne
          rw [← drop_takeWhile_length] at this
          intro h
          apply this
          have hn1 : 1 ≤ runOf ('$' :: r) '$' := by simp [runOf]
          obtain ⟨k, hk⟩ : ∃ k, runOf ('$' :: r) '$' = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hn1).symm⟩
          unfold runOf at hk hD
          rw [hk] at hD ⊢
          simpa [← hD] using h
        rw [pair_cons_dollar, hD] at hn
        rw [List.cons_append, openScan, hrun]
        have hc : ¬ ((runOf ('$' :: r) '$' == 2 && !pd) = true) := by
          intro h
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h
          exact hn (Or.inl ⟨h.1, h.2, trivial⟩)
        rw [Bool.eq_false_iff.mpr hc]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hle : runOf ('$' :: r) '$' - 1 ≤ r.length := by
          have := runOf_le ('$' :: r) '$'
          simp only [List.length_cons] at this
          omega
        rw [List.drop_append_of_le_length hle]
        have hl' : D.getLast? ≠ some '$' := by
          rw [hsplit, getLast?_append_ne hDne] at hl; exact hl
        have hb' : backslashRun D % 2 = 0 := by
          rw [hsplit, backslashRun_append, backslashRun_dollars hT] at hb
          split at hb
          · rw [backslashRun_all ‹_›]; simpa using hb
          · exact hb
        have hn' : ¬ PairAt Any true D := fun h => hn (Or.inr h)
        rw [← hD] at hDne hl' hb' hn'
        exact openScan_append t _ true hDne hl' hb' hn'
      · have e : openScan pd (y :: (r ++ t)) = openScan false (r ++ t) := by
          rw [openScan.eq_def]; simp
        rw [List.cons_append, e]
        by_cases hr : r = []
        · subst hr; rfl
        · rw [pair_cons_other h1 h2] at hn
          exact openScan_append t r false hr (getLast?_cons_ne hl hr)
            (by rwa [backslashRun_cons_ne h1] at hb) hn
termination_by x.length
decreasing_by
  all_goals simp_wf
  all_goals (first | omega | (subst_vars; simp only [List.length_cons] at *; omega))

end StrataParse.Model
