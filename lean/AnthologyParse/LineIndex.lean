import AnthologyParse.GateA

namespace AnthologyParse.Model

def isEol (c : Char) : Bool := c == '\n' || c == '\r'

def lastEolBefore (s : List Char) : Nat → Nat
  | 0 => 0
  | i + 1 => if s[i]?.map isEol = some true then i + 1 else lastEolBefore s i

def lineStartAt (s : List Char) (pos : Nat) : Nat :=
  let e := min pos s.length
  let e := if 0 < e ∧ e < s.length ∧ s[e]? = some '\n' ∧ s[e - 1]? = some '\r' then e - 1 else e
  lastEolBefore s e

def contentEnd (s : List Char) (pos : Nat) : Nat :=
  let f := lineStartAt s pos
  f + ((s.drop f).takeWhile fun c => !isEol c).length

def nextLineStart (s : List Char) (pos : Nat) : Nat :=
  let e := contentEnd s pos
  match s[e]? with
  | some '\r' => if s[e + 1]? = some '\n' then e + 2 else e + 1
  | some _ => e + 1
  | none => e

def lineSpans (s : List Char) (pos : Nat) : List (Nat × Nat) :=
  if _h : pos < s.length ∧ pos < nextLineStart s pos then
    (pos, nextLineStart s pos) :: lineSpans s (nextLineStart s pos)
  else []
termination_by s.length - pos
decreasing_by omega

def spansOf : Nat → List (List Char) → List (Nat × Nat)
  | _, [] => []
  | p, l :: ls => (p, p + l.length) :: spansOf (p + l.length) ls

def firstLen (r : List Char) : Nat :=
  let m := (r.takeWhile fun c => !isEol c).length
  match r[m]? with
  | some '\r' => if r[m + 1]? = some '\n' then m + 2 else m + 1
  | some _ => m + 1
  | none => m

theorem breakLine_firstLen : ∀ r : List Char, (breakLine r).1.length = firstLen r
  | [] => by simp [breakLine, firstLen]
  | '\n' :: r => by simp [breakLine, firstLen, isEol]
  | '\r' :: [] => by simp [breakLine, firstLen, isEol]
  | '\r' :: x :: r => by
    by_cases hx : x = '\n'
    · subst hx; simp [breakLine, firstLen, isEol]
    · simp [breakLine, firstLen, isEol, hx]
  | c :: r => by
    by_cases h1 : c = '\n'
    · subst h1; simp [breakLine, firstLen, isEol]
    by_cases h2 : c = '\r'
    · subst h2
      cases r with
      | nil => simp [breakLine, firstLen, isEol]
      | cons x xs =>
        by_cases hx : x = '\n'
        · subst hx; simp [breakLine, firstLen, isEol]
        · simp [breakLine, firstLen, isEol, hx]
    have hc : isEol c = false := by simp [isEol, h1, h2]
    rw [breakLine_cons_plain c r h1 h2, List.length_cons, breakLine_firstLen r]
    unfold firstLen
    simp only [List.takeWhile_cons, hc, Bool.not_false, ↓reduceIte, List.length_cons,
      List.getElem?_cons_succ]
    split <;> (try split) <;> simp_all <;> omega

theorem lastEolBefore_eq (s : List Char) (p : Nat) (hp : p = 0 ∨ s[p - 1]?.map isEol = some true) :
    lastEolBefore s p = p := by
  rcases hp with rfl | hp
  · rfl
  · cases p with
    | zero => rfl
    | succ i =>
      simp only [Nat.add_sub_cancel] at hp
      simp only [lastEolBefore, hp, ↓reduceIte]

theorem Ends_or (A B : List Char) (hA : A ≠ []) (h : Stable A B) :
    B = [] ∨ A.getLast? = some '\n' ∨ (A.getLast? = some '\r' ∧ B.head? ≠ some '\n') := by
  rcases h with h | h | h
  · exact absurd h hA
  · exact Or.inl h
  · exact Or.inr h

theorem nextLineStart_at (pre rest : List Char) (hr : rest ≠ []) (h : Stable pre rest) :
    nextLineStart (pre ++ rest) pre.length = pre.length + (breakLine rest).1.length := by
  have hlen : pre.length < (pre ++ rest).length := by simp; exact List.length_pos_iff.mpr hr
  have hls : lineStartAt (pre ++ rest) pre.length = pre.length := by
    unfold lineStartAt
    simp only [Nat.min_eq_left (Nat.le_of_lt hlen)]
    by_cases hp : pre = []
    · subst hp; simp [lastEolBefore]
    have hlast : (pre ++ rest)[pre.length - 1]? = pre.getLast? := by
      rw [List.getElem?_append_left (by have := List.length_pos_iff.mpr hp; omega), List.getLast?_eq_getElem?]
    have hcrlf : ¬ (0 < pre.length ∧ pre.length < (pre ++ rest).length ∧ (pre ++ rest)[pre.length]? = some '\n' ∧
        (pre ++ rest)[pre.length - 1]? = some '\r') := by
      rintro ⟨-, -, h1, h2⟩
      rw [hlast] at h2
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, ← List.head?_eq_getElem?] at h1
      rcases Ends_or pre rest hp h with h3 | h3 | h3
      · exact hr h3
      · rw [h3] at h2; cases h2
      · exact h3.2 h1
    simp only [hcrlf, ↓reduceIte]
    apply lastEolBefore_eq
    right
    rw [hlast]
    rcases Ends_or pre rest hp h with h3 | h3 | h3
    · exact absurd h3 hr
    · rw [h3]; rfl
    · rw [h3.1]; rfl
  unfold nextLineStart contentEnd
  simp only [hls, List.drop_left]
  rw [breakLine_firstLen]
  unfold firstLen
  have hg : ∀ k, (pre ++ rest)[pre.length + k]? = rest[k]? := fun k => by
    rw [List.getElem?_append_right (by omega)]; congr 1; omega
  simp only [hg, Nat.add_assoc]
  split <;> (try split) <;> simp_all <;> omega

theorem breakLine_ends (r : List Char) (hr : r ≠ []) :
    (breakLine r).2 = [] ∨ Stable (breakLine r).1 (breakLine r).2 := by
  induction r with
  | nil => exact absurd rfl hr
  | cons c t ih =>
    by_cases h1 : c = '\n'
    · subst h1; right; right; right; left; simp [breakLine]
    by_cases h2 : c = '\r'
    · subst h2
      cases t with
      | nil => left; rfl
      | cons x xs =>
        by_cases hx : x = '\n'
        · subst hx; right; right; right; left; simp [breakLine]
        · right; right; right; right; simp [breakLine, hx]
    rw [breakLine_cons_plain c t h1 h2]
    cases t with
    | nil => left; simp [breakLine]
    | cons x xs =>
      rcases ih (by simp) with h | h
      · left; exact h
      · right
        show Stable (c :: (breakLine (x :: xs)).1) (breakLine (x :: xs)).2
        rcases h with h | h | h | h
        · exfalso
          have := breakLine_shorter (x :: xs) (by simp)
          have e := breakLine_append (x :: xs)
          rw [h, List.nil_append] at e
          rw [e] at this
          simp at this
        · exact Or.inr (Or.inl h)
        · right; right; left
          rw [List.getLast?_cons_of_ne_nil (by intro e; rw [e] at h; simp at h)]; exact h
        · right; right; right
          rw [List.getLast?_cons_of_ne_nil (by intro e; rw [e] at h; simp at h)]; exact h

theorem lineSpans_eq : ∀ (n : Nat) (pre rest : List Char), rest.length ≤ n → Stable pre rest →
    lineSpans (pre ++ rest) pre.length = spansOf pre.length (toLines rest)
  | 0, pre, rest, hn, _ => by
    have : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [lineSpans, toLines_nil]; simp [spansOf]
  | n + 1, pre, rest, hn, h => by
    by_cases hr : rest = []
    · subst hr; rw [lineSpans, toLines_nil]; simp [spansOf]
    have hnls := nextLineStart_at pre rest hr h
    have hpos : 0 < (breakLine rest).1.length := by
      have e := breakLine_append rest
      have := breakLine_shorter rest hr
      have := congrArg List.length e
      simp at this; omega
    rw [lineSpans, toLines_cons_eq rest hr]
    have hlt : pre.length < (pre ++ rest).length := by simp; exact List.length_pos_iff.mpr hr
    have hc : pre.length < nextLineStart (pre ++ rest) pre.length := by rw [hnls]; omega
    simp only [hlt, hc, and_self, dite_true]
    rw [hnls]
    simp only [spansOf, List.cons.injEq, true_and]
    have e : pre ++ rest = (pre ++ (breakLine rest).1) ++ (breakLine rest).2 := by
      rw [List.append_assoc, breakLine_append]
    have hl : pre.length + (breakLine rest).1.length = (pre ++ (breakLine rest).1).length := by simp
    rw [e, hl]
    refine lineSpans_eq n (pre ++ (breakLine rest).1) (breakLine rest).2 ?_ ?_
    · have := breakLine_shorter rest hr; omega
    · rcases breakLine_ends rest hr with h2 | h2
      · exact Or.inr (Or.inl h2)
      · rcases h2 with h2 | h2 | h2 | h2
        · exact absurd h2 (by intro e; rw [e] at hpos; simp at hpos)
        · exact Or.inr (Or.inl h2)
        · right; right; left
          rw [List.getLast?_append, h2]; rfl
        · right; right; right
          rw [List.getLast?_append, h2.1]; exact ⟨rfl, h2.2⟩

theorem lineSpans_toLines (s : List Char) : lineSpans s 0 = spansOf 0 (toLines s) :=
  lineSpans_eq s.length [] s (Nat.le_refl _) (Or.inl rfl)

end AnthologyParse.Model
