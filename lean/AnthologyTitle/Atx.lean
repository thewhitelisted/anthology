import AnthologyTitle.Lines

namespace AnthologyTitle

open AnthologyParse.Model (isSpace trimEnd hashEnd skipSpaces runOf atx spaceChar nsGo nonspace
  indentOf lineText)

def AllSpace (l : List Char) : Prop := ∀ c ∈ l, isSpace c = true

def AllHash (l : List Char) : Prop := ∀ c ∈ l, c = '#'

def EndsPlain (test : Char → Bool) (l : List Char) : Prop := ∀ c, l.getLast? = some c → test c = false

theorem getElem?_mid (x : List Char) (c : Char) (r : List Char) :
    (x ++ c :: r)[x.length]? = some c := by simp

theorem trimEnd_stop (x r : List Char) (st : Nat) (h : st ≥ x.length ∨ EndsPlain isSpace x) :
    trimEnd (x ++ r) st x.length = x.length := by
  rcases List.eq_nil_or_concat x with rfl | ⟨y, c, rfl⟩
  · rfl
  · simp only [List.concat_eq_append] at *
    rw [show (y ++ [c]).length = y.length + 1 by simp] at *
    rw [trimEnd]
    rcases h with h | h
    · simp [Nat.not_lt.2 h]
    · have hc : isSpace c = false := h c (by simp)
      simp [hc]

theorem hashEnd_stop (x r : List Char) (st : Nat)
    (h : st ≥ x.length ∨ EndsPlain (· == '#') x) :
    hashEnd (x ++ r) st x.length = x.length := by
  rcases List.eq_nil_or_concat x with rfl | ⟨y, c, rfl⟩
  · rfl
  · simp only [List.concat_eq_append] at *
    rw [show (y ++ [c]).length = y.length + 1 by simp] at *
    rw [hashEnd]
    rcases h with h | h
    · simp [Nat.not_lt.2 h]
    · have hc : (c == '#') = false := h c (by simp)
      simp at hc
      simp [hc]

theorem trimEnd_run (x g r : List Char) (st : Nat) (hg : AllSpace g) (hs : st ≤ x.length)
    (h : st ≥ x.length ∨ EndsPlain isSpace x) :
    trimEnd (x ++ g ++ r) st (x ++ g).length = x.length := by
  induction hn : g.length generalizing g r with
  | zero =>
    have := List.length_eq_zero_iff.1 hn
    subst this
    simpa using trimEnd_stop x r st h
  | succ n ih =>
    rcases List.eq_nil_or_concat g with rfl | ⟨y, c, rfl⟩
    · simp at hn
    · simp only [List.concat_eq_append] at *
      have hc : isSpace c = true := hg c (by simp)
      have := ih y (c :: r) (fun d hd => hg d (by simp [hd])) (by simpa using hn)
      rw [show (x ++ (y ++ [c])).length = (x ++ y).length + 1 by simp; omega, trimEnd]
      rw [show x ++ (y ++ [c]) ++ r = (x ++ y) ++ c :: r by simp, getElem?_mid]
      have hlt : st < (x ++ y).length + 1 := by simp; omega
      simp only [hlt, decide_true, hc, Bool.and_self, ↓reduceIte]
      exact this

theorem hashEnd_run (x g r : List Char) (st : Nat) (hg : AllHash g) (hs : st ≤ x.length)
    (h : st ≥ x.length ∨ EndsPlain (· == '#') x) :
    hashEnd (x ++ g ++ r) st (x ++ g).length = x.length := by
  induction hn : g.length generalizing g r with
  | zero =>
    have := List.length_eq_zero_iff.1 hn
    subst this
    simpa using hashEnd_stop x r st h
  | succ n ih =>
    rcases List.eq_nil_or_concat g with rfl | ⟨y, c, rfl⟩
    · simp at hn
    · simp only [List.concat_eq_append] at *
      have hc : c = '#' := hg c (by simp)
      have := ih y (c :: r) (fun d hd => hg d (by simp [hd])) (by simpa using hn)
      rw [show (x ++ (y ++ [c])).length = (x ++ y).length + 1 by simp; omega, hashEnd]
      rw [show x ++ (y ++ [c]) ++ r = (x ++ y) ++ c :: r by simp, getElem?_mid]
      have hlt : st < (x ++ y).length + 1 := by simp; omega
      simp only [hlt, decide_true, hc, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      simpa [hc] using this

theorem skipSpaces_at {b : List Char} {i : Nat} {c : Char} (h : b[i]? = some c) :
    skipSpaces b i = if isSpace c then skipSpaces b (i + 1) else i := by
  rw [skipSpaces]
  split <;> simp_all [isSpace, spaceChar]

theorem skipSpaces_past {b : List Char} {i : Nat} (h : b[i]? = none) : skipSpaces b i = i := by
  rw [skipSpaces]
  split <;> simp_all

theorem skipSpaces_run (x g r : List Char) (hg : AllSpace g)
    (hr : ∀ c, r.head? = some c → isSpace c = false) :
    skipSpaces (x ++ g ++ r) x.length = (x ++ g).length := by
  induction g generalizing x with
  | nil =>
    cases r with
    | nil => simpa using skipSpaces_past (b := x) (i := x.length) (by simp)
    | cons c r =>
      have hc := hr c rfl
      simp only [List.append_nil]
      rw [skipSpaces_at (getElem?_mid x c r)]
      simp [hc]
  | cons c g ih =>
    have hc := hg c (by simp)
    have := ih (x ++ [c]) (fun d hd => hg d (by simp [hd]))
    simp only [List.append_assoc, List.cons_append]
    rw [skipSpaces_at (getElem?_mid x c (g ++ r)), hc]
    simpa using this

theorem split_end (test : Char → Bool) (l : List Char) :
    ∃ x g, l = x ++ g ∧ (∀ c ∈ g, test c = true) ∧ EndsPlain test x := by
  induction hn : l.length generalizing l with
  | zero =>
    have := List.length_eq_zero_iff.1 hn
    subst this
    exact ⟨[], [], rfl, by simp, by simp [EndsPlain]⟩
  | succ n ih =>
    rcases List.eq_nil_or_concat l with rfl | ⟨y, c, rfl⟩
    · simp at hn
    · simp only [List.concat_eq_append] at *
      by_cases hc : test c = true
      · obtain ⟨x, g, rfl, hg, hx⟩ := ih y (by simpa using hn)
        refine ⟨x, g ++ [c], by simp, ?_, hx⟩
        intro d hd
        rcases List.mem_append.1 hd with hd | hd
        · exact hg d hd
        · rw [List.mem_singleton.1 hd]; exact hc
      · refine ⟨y ++ [c], [], by simp, by simp, ?_⟩
        intro d hd
        simp at hd
        subst hd
        simpa using hc

theorem split_start (l : List Char) :
    ∃ g x, l = g ++ x ∧ AllSpace g ∧ ∀ c, x.head? = some c → isSpace c = false := by
  induction l with
  | nil => exact ⟨[], [], rfl, by simp [AllSpace], by simp⟩
  | cons c l ih =>
    by_cases hc : isSpace c = true
    · obtain ⟨g, x, rfl, hg, hx⟩ := ih
      refine ⟨c :: g, x, rfl, ?_, hx⟩
      intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hc
      · exact hg d hd
    · refine ⟨[], c :: l, rfl, by simp [AllSpace], ?_⟩
      intro d hd
      simp at hd
      subst hd
      simpa using hc

def NotClosed (name : List Char) : Prop :=
  ∃ body hashes, name = body ++ hashes ∧ AllHash hashes ∧ body ≠ [] ∧ EndsPlain isSpace body ∧
    EndsPlain (· == '#') body

structure Closing (name tail : List Char) : Prop where
  parts : ∃ a m z, tail = a ++ m ++ z ∧ AllSpace a ∧ AllHash m ∧ AllSpace z ∧ (m ≠ [] → a ≠ []) ∧
    (m = [] → NotClosed name)

theorem ends_append {test : Char → Bool} {x name : List Char} (hn : name ≠ [])
    (h : EndsPlain test name) : EndsPlain test (x ++ name) := by
  intro c hc
  apply h c
  rw [List.getLast?_append] at hc
  cases hl : name.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 hl) hn
  | some d => simpa [hl] using hc

def spaceAt (b : List Char) (i : Nat) : Bool :=
  match b[i]? with
  | some c => isSpace c
  | none => false

def atxEnd (b : List Char) (start : Nat) : Nat :=
  let e := trimEnd b start b.length
  let closing := hashEnd b start e
  let e := if closing < e && (closing == start || spaceAt b (closing - 1)) then closing else e
  trimEnd b start e

theorem spaceAt_some {b : List Char} {i : Nat} {c : Char} (h : b[i]? = some c) :
    spaceAt b i = isSpace c := by simp [spaceAt, h]

theorem atxEnd_closing (x name tail : List Char) (hn : name ≠ []) (h1 : EndsPlain isSpace name)
    (ht : Closing name tail) :
    atxEnd (x ++ name ++ tail) x.length = (x ++ name).length := by
  obtain ⟨a, m, z, rfl, ha, hm, hz, hma, hbare⟩ := ht.parts
  have last : ∀ {t : Char → Bool}, EndsPlain t name → EndsPlain t (x ++ name) :=
    fun h => ends_append hn h
  have t1 := trimEnd_run (x ++ name) a (m ++ z) x.length ha (by simp) (.inr (last h1))
  by_cases hm0 : m = []
  · subst hm0
    have t2 := trimEnd_run (x ++ name) (a ++ z) [] x.length
      (by intro c hc; exact (List.mem_append.1 hc).elim (ha c) (hz c)) (by simp)
      (.inr (last h1))
    have t4 := trimEnd_stop (x ++ name) (a ++ z) x.length (.inr (last h1))
    obtain ⟨body, hs, rfl, hhs, hb0, hb1, hb2⟩ := hbare rfl
    have t3 := hashEnd_run (x ++ body) hs (a ++ z) x.length hhs (by simp)
      (.inr (ends_append hb0 hb2))
    obtain ⟨y, d, hy⟩ := (List.eq_nil_or_concat body).resolve_left hb0
    have hd : isSpace d = false := hb1 d (by simp [hy])
    have t5 : (x ++ body ++ hs ++ a ++ z)[(x ++ body).length - 1]? = some d := by
      have : x ++ body ++ hs ++ a ++ z = (x ++ y) ++ d :: (hs ++ a ++ z) := by simp [hy]
      rw [this, show (x ++ body).length - 1 = (x ++ y).length by simp [hy]]
      exact getElem?_mid _ _ _
    have hne : ((x ++ body).length == x.length) = false := by simpa using hb0
    unfold atxEnd
    simp only [List.append_nil, ← List.append_assoc] at t1 t2 t3 t4 t5 ⊢
    rw [t2, t3, spaceAt_some t5]
    simp only [hne, hd, Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact t4
  · have ha0 := hma hm0
    have mlast : EndsPlain isSpace (x ++ name ++ a ++ m) := by
      intro c hc
      rw [List.getLast?_append] at hc
      cases hl : m.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.1 hl) hm0
      | some d =>
        have := hm d (List.mem_of_getLast? hl)
        simp [hl] at hc
        rw [← hc, this]; decide
    have alast : EndsPlain (· == '#') (x ++ name ++ a) := by
      intro c hc
      rw [List.getLast?_append] at hc
      cases hl : a.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.1 hl) ha0
      | some d =>
        have hd := ha d (List.mem_of_getLast? hl)
        simp [hl] at hc
        rw [← hc]
        by_cases e : d = '#'
        · rw [e] at hd; exact absurd hd (by decide)
        · simpa using e
    have t2 := trimEnd_run (x ++ name ++ a ++ m) z [] x.length hz (by simp) (.inr mlast)
    have t3 := hashEnd_run (x ++ name ++ a) m z x.length hm (by simp) (.inr alast)
    obtain ⟨y, d, hy⟩ := (List.eq_nil_or_concat a).resolve_left ha0
    have hd : isSpace d = true := ha d (by simp [hy])
    have t5 : (x ++ name ++ a ++ m ++ z)[(x ++ name ++ a).length - 1]? = some d := by
      have : x ++ name ++ a ++ m ++ z = (x ++ name ++ y) ++ d :: (m ++ z) := by simp [hy]
      rw [this, show (x ++ name ++ a).length - 1 = (x ++ name ++ y).length by simp [hy]; omega]
      exact getElem?_mid _ _ _
    have hlt : (x ++ name ++ a).length < (x ++ name ++ a ++ m).length := by
      have := List.length_pos_iff.2 hm0
      simp; omega
    unfold atxEnd
    simp only [List.append_nil, ← List.append_assoc] at t1 t2 t3 t5 ⊢
    rw [t2, t3, spaceAt_some t5]
    simp only [hlt, decide_true, hd, Bool.or_true, Bool.and_self, ↓reduceIte]
    exact t1

theorem atxEnd_shape (x r : List Char) (h : x.length < atxEnd (x ++ r) x.length) :
    ∃ name tail, r = name ++ tail ∧ name ≠ [] ∧ EndsPlain isSpace name ∧ Closing name tail ∧
      atxEnd (x ++ r) x.length = (x ++ name).length := by
  obtain ⟨u, z, rfl, hz, hu⟩ := split_end isSpace r
  have pre : ∀ {t : Char → Bool} {w : List Char}, EndsPlain t w →
      x.length ≥ (x ++ w).length ∨ EndsPlain t (x ++ w) := by
    intro t w hw
    by_cases h0 : w = []
    · left; simp [h0]
    · right
      intro c hc
      apply hw c
      rw [List.getLast?_append] at hc
      cases hl : w.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.1 hl) h0
      | some d => simpa [hl] using hc
  have t1 := trimEnd_run (x ++ u) z [] x.length hz (by simp) (pre hu)
  obtain ⟨k, m, rfl, hm, hk⟩ := split_end (· == '#') u
  have hm' : AllHash m := fun c hc => by simpa using hm c hc
  have t2 := hashEnd_run (x ++ k) m z x.length hm' (by simp) (pre hk)
  have t3 := trimEnd_stop (x ++ (k ++ m)) z x.length (pre hu)
  have whole : ∀ n, n = (x ++ (k ++ m)).length → x.length < n → NotClosed (k ++ m) →
      ∃ name tail, k ++ m ++ z = name ++ tail ∧ name ≠ [] ∧ EndsPlain isSpace name ∧
        Closing name tail ∧ n = (x ++ name).length := by
    intro n hn hx hclosed
    refine ⟨k ++ m, z, rfl, ?_, hu, ⟨[], [], z, rfl, by simp [AllSpace], by simp [AllHash], hz,
      by simp, fun _ => hclosed⟩, hn⟩
    intro h0
    rw [h0] at hn
    simp at hn
    omega
  simp only [List.append_nil, ← List.append_assoc] at t1 t2 t3 whole h ⊢
  generalize hval : atxEnd (x ++ k ++ m ++ z) x.length = n at h ⊢
  unfold atxEnd at hval
  simp only at hval
  rw [t1, t2] at hval
  split at hval
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hc
    obtain ⟨name, a, rfl, ha, hname⟩ := split_end isSpace k
    have t4 := trimEnd_run (x ++ name) a (m ++ z) x.length ha (by simp) (pre hname)
    simp only [← List.append_assoc] at t4 hval hc ⊢
    rw [t4] at hval
    have hn0 : name ≠ [] := by
      rintro rfl
      simp at hval
      omega
    refine ⟨name, a ++ m ++ z, by simp, hn0, hname, ⟨a, m, z, rfl, ha, hm', hz, ?_, ?_⟩, hval.symm⟩
    rotate_left
    · rintro rfl
      exact absurd hc.1 (by simp)
    rintro hm0 rfl
    rcases hc.2 with hc | hc
    · exact hn0 (by simpa using hc)
    · obtain ⟨y, d, hy⟩ := (List.eq_nil_or_concat name).resolve_left hn0
      have hd : isSpace d = false := hname d (by simp [hy])
      have e1 : x ++ name ++ [] ++ m ++ z = (x ++ y) ++ d :: (m ++ z) := by simp [hy]
      have e2 : (x ++ name ++ []).length - 1 = (x ++ y).length := by simp [hy]
      rw [e1, e2, spaceAt_some (getElem?_mid (x ++ y) d (m ++ z))] at hc
      simp [hd] at hc
  · rename_i hc
    rw [t3] at hval
    refine whole n hval.symm h ?_
    have hkm : k ++ m ≠ [] := by
      intro h0
      rw [show x ++ k ++ m = x ++ (k ++ m) by simp, h0] at hval
      simp at hval
      omega
    by_cases hm0 : m = []
    · subst hm0
      exact ⟨k, [], rfl, hm', by simpa using hkm, by simpa using hu, hk⟩
    · have hlt : (x ++ k).length < (x ++ k ++ m).length := by
        have := List.length_pos_iff.2 hm0
        simp; omega
      simp only [hlt, decide_true, Bool.true_and, Bool.or_eq_true, beq_iff_eq, not_or,
        Bool.not_eq_true] at hc
      have hk0 : k ≠ [] := by
        rintro rfl
        exact hc.1 (by simp)
      refine ⟨k, m, rfl, hm', hk0, ?_, hk⟩
      intro d hd
      obtain ⟨y, e, hy⟩ := (List.eq_nil_or_concat k).resolve_left hk0
      have he : e = d := by simpa [hy] using hd
      have e1 : x ++ k ++ m ++ z = (x ++ y) ++ e :: (m ++ z) := by simp [hy]
      have e2 : (x ++ k).length - 1 = (x ++ y).length := by simp [hy]
      have := hc.2
      rw [e1, e2, spaceAt_some (getElem?_mid (x ++ y) e (m ++ z)), he] at this
      exact this

theorem nsGo_run (lead r : List Char) (c : Char) (p col : Nat) (h : AllSpace lead)
    (hc : isSpace c = false) :
    (nsGo (lead ++ c :: r) p col).1 = p + lead.length ∧
      ∀ r', nsGo (lead ++ c :: r') p col = nsGo (lead ++ c :: r) p col := by
  induction lead generalizing p col with
  | nil =>
    have h1 : c ≠ ' ' := by rintro rfl; exact absurd hc (by decide)
    have h2 : c ≠ '\t' := by rintro rfl; exact absurd hc (by decide)
    simp [nsGo, h1, h2]
  | cons d lead ih =>
    have hd := h d (by simp)
    have hl : AllSpace lead := fun e he => h e (by simp [he])
    simp only [isSpace, Bool.or_eq_true, beq_iff_eq] at hd
    rcases hd with rfl | rfl
    · have := ih (p + 1) (col + 1) hl
      simp only [List.cons_append, nsGo]
      exact ⟨by rw [this.1]; simp; omega, this.2⟩
    · have := ih (p + 1) (col + 4 - col % 4) hl
      simp only [List.cons_append, nsGo]
      exact ⟨by rw [this.1]; simp; omega, this.2⟩

theorem atx_level_one (lead gap r : List Char) (hg : AllSpace gap) (hg0 : gap ≠ [])
    (hr : ∀ c, r.head? = some c → isSpace c = false) :
    atx (lead ++ '#' :: gap ++ r) lead.length =
      some (1, (lead ++ '#' :: gap).length,
        atxEnd (lead ++ '#' :: gap ++ r) (lead ++ '#' :: gap).length) := by
  obtain ⟨d, g, rfl⟩ := List.exists_cons_of_ne_nil hg0
  have hd : isSpace d = true := hg d (by simp)
  have hd' : d ≠ '#' := by rintro rfl; exact absurd hd (by decide)
  have h1 : runOf ((lead ++ '#' :: d :: g ++ r).drop lead.length) '#' = 1 := by
    simp [runOf, hd']
  have h2 : (lead ++ '#' :: d :: g ++ r)[lead.length + 1]? = some d := by
    simp
  have h3 : skipSpaces (lead ++ '#' :: d :: g ++ r) (lead.length + 1) =
      (lead ++ '#' :: d :: g).length := by
    have := skipSpaces_run (lead ++ ['#']) (d :: g) r hg hr
    simpa using this
  unfold atx
  simp only [h1, h2, h3, hd]
  rfl

theorem atx_some {b : List Char} {at_ lv s e : Nat} (h : atx b at_ = some (lv, s, e)) :
    runOf (b.drop at_) '#' = lv ∧ skipSpaces b (at_ + lv) = s ∧ atxEnd b s = e ∧
      ∀ c, b[at_ + lv]? = some c → isSpace c = true := by
  by_cases hq : 1 ≤ runOf (b.drop at_) '#' ∧ runOf (b.drop at_) '#' ≤ 6 ∧
      ∀ c, b[at_ + runOf (b.drop at_) '#']? = some c → isSpace c = true
  · have : atx b at_ = some (runOf (b.drop at_) '#', skipSpaces b (at_ + runOf (b.drop at_) '#'),
        atxEnd b (skipSpaces b (at_ + runOf (b.drop at_) '#'))) := by
      unfold atx
      cases hb : b[at_ + runOf (b.drop at_) '#']? with
      | none => simp only [hb, hq.1, hq.2.1]; rfl
      | some c => simp only [hb, hq.1, hq.2.1, hq.2.2 c hb]; rfl
    rw [this] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, hq.2.2⟩
  · exfalso
    have : atx b at_ = none := by
      unfold atx
      cases hb : b[at_ + runOf (b.drop at_) '#']? with
      | none =>
        simp only [hb]
        rw [ite_eq_left]
        simp only [hb, reduceCtorEq, false_implies, implies_true, and_true] at hq
        simp only [Bool.or_false, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega
      | some c =>
        simp only [hb]
        rw [ite_eq_left]
        simp only [hb, Option.some.injEq, forall_eq'] at hq
        simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : 1 ≤ runOf (b.drop at_) '#' <;> by_cases h2 : runOf (b.drop at_) '#' ≤ 6 <;>
          simp_all
    rw [this] at h
    cases h

theorem atx_shape {w : List Char} {at_ s e : Nat} (h : atx w at_ = some (1, s, e)) (hse : s < e)
    (hat : at_ ≤ w.length) :
    ∃ gap name tail, w = w.take at_ ++ '#' :: gap ++ name ++ tail ∧ AllSpace gap ∧ gap ≠ [] ∧
      name ≠ [] ∧ (∀ c, name.head? = some c → isSpace c = false) ∧ EndsPlain isSpace name ∧
      Closing name tail ∧ s = at_ + 1 + gap.length ∧ e = s + name.length := by
  have hw : w = w.take at_ ++ w.drop at_ := (List.take_append_drop _ _).symm
  have hlen : (w.take at_).length = at_ := by simp [hat]
  generalize w.take at_ = lead at *
  generalize w.drop at_ = rest at *
  subst hw
  subst hlen
  obtain ⟨hrun, hsk, hend, hsp⟩ := atx_some h
  simp only [List.drop_left] at hrun
  obtain ⟨c, rest, rfl⟩ : ∃ c r, rest = c :: r := by
    cases rest with
    | nil => simp [runOf] at hrun
    | cons c r => exact ⟨c, r, rfl⟩
  have hc : c = '#' := by
    by_cases hc : c = '#'
    · exact hc
    · simp [runOf, hc] at hrun
  subst hc
  obtain ⟨gap, r, rfl, hg, hr⟩ := split_start rest
  by_cases hg0 : gap = []
  · subst hg0
    exfalso
    cases r with
    | nil =>
      have h1 := skipSpaces_past (b := lead ++ ['#']) (i := lead.length + 1) (by simp)
      simp only [List.append_nil] at hsk hend
      rw [h1] at hsk
      subst hsk
      have h2 := atxEnd_shape (lead ++ ['#']) [] (by simpa [hend] using hse)
      obtain ⟨name, tail, h3, h4, _⟩ := h2
      simp at h3
      exact h4 h3.1
    | cons d r =>
      have h1 := hsp d (by simp)
      rw [hr d rfl] at h1
      cases h1
  · have key := atx_level_one lead gap r hg hg0 hr
    have e1 : lead ++ '#' :: (gap ++ r) = lead ++ '#' :: gap ++ r := by simp
    rw [e1, key] at h
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h
    obtain ⟨hs, he⟩ := h
    have hlt : (lead ++ '#' :: gap).length <
        atxEnd (lead ++ '#' :: gap ++ r) (lead ++ '#' :: gap).length := by omega
    obtain ⟨name, tail, rfl, hn0, hnl, ht, hv⟩ := atxEnd_shape _ _ hlt
    refine ⟨gap, name, tail, by simp, hg, hg0, hn0, ?_, hnl, ht, ?_, ?_⟩
    · intro c hc
      apply hr c
      cases name with
      | nil => exact absurd rfl hn0
      | cons x n => simpa using hc
    · rw [← hs]; simp; omega
    · rw [← he, hv, ← hs]; simp; omega

end AnthologyTitle
