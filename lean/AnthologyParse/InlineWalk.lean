import AnthologyParse.InlineSpec
import AnthologyParse.InlineProof

namespace AnthologyParse.Inline

def inertChar (c : Char) : Bool :=
  c != '\\' && c != '`' && c != '$' && c != '<' && c != '[' && c != '!' && c != ']' &&
    c != '#' && c != '@' && c != '*' && c != '_'

theorem scan_inert_step (tokens : Bool) (chars : List Char) (f i : Nat)
    (br : List BracketOpener) (D : List DelimRun) (out : List InlineSpan) (c : Char)
    (hc : chars[i]? = some c) (hi : inertChar c = true) :
    scanLoopFuel .correct tokens chars (f + 1) i br D out =
      scanLoopFuel .correct tokens chars f (i + 1) br D out := by
  simp only [inertChar, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := hi
  conv => lhs; unfold scanLoopFuel
  rw [hc]
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, EmphasisPolicy.correct]

theorem scan_inert_walk (tokens : Bool) (chars : List Char)
    (br : List BracketOpener) (D : List DelimRun) (out : List InlineSpan) :
    ∀ k f i, (∀ j, j < k → ∃ c, chars[i + j]? = some c ∧ inertChar c = true) →
      scanLoopFuel .correct tokens chars (f + k) i br D out =
        scanLoopFuel .correct tokens chars f (i + k) br D out := by
  intro k
  induction k with
  | zero => intro f i _; rfl
  | succ k ih =>
    intro f i h
    obtain ⟨c, hc, hin⟩ := h 0 (by omega)
    have hstep := scan_inert_step tokens chars (f + k) i br D out c (by simpa using hc) hin
    rw [show f + (k + 1) = f + k + 1 by omega, hstep]
    rw [ih f (i + 1) (fun j hj => by
      obtain ⟨c', hc', hin'⟩ := h (j + 1) (by omega)
      exact ⟨c', by rw [show i + 1 + j = i + (j + 1) by omega]; exact hc', hin'⟩)]
    rw [show i + 1 + k = i + (k + 1) by omega]

theorem scan_end_step (tokens : Bool) (chars : List Char) (f i : Nat)
    (br : List BracketOpener) (D : List DelimRun) (out : List InlineSpan)
    (hc : chars[i]? = none) :
    scanLoopFuel .correct tokens chars (f + 1) i br D out = finishScan .correct D out := by
  conv => lhs; unfold scanLoopFuel
  rw [hc]

theorem scan_escape_step (tokens : Bool) (chars : List Char) (f i : Nat)
    (br : List BracketOpener) (D : List DelimRun) (out : List InlineSpan)
    (hc : chars[i]? = some '\\') :
    scanLoopFuel .correct tokens chars (f + 1) i br D out =
      scanLoopFuel .correct tokens chars f (i + escapedLen chars i) br D out := by
  conv => lhs; unfold scanLoopFuel
  rw [hc]
  simp [EmphasisPolicy.correct]

def delimOf (c : Char) : DelimChar :=
  if c == '*' then .star else if c == '_' then .underscore else .tilde

def pushedRun (chars : List Char) (c : Char) (i : Nat) : DelimRun :=
  let len := runLen chars i c
  let nb := runNeighbours .correct chars i len
  { ch := delimOf c, start := i, len := len, origLen := len,
    canOpen := canOpenWith .correct (delimOf c) nb.1 nb.2,
    canClose := canCloseWith .correct (delimOf c) nb.1 nb.2 }

theorem scan_delim_step (tokens : Bool) (chars : List Char) (f i : Nat)
    (br : List BracketOpener) (D : List DelimRun) (out : List InlineSpan) (c : Char)
    (hc : chars[i]? = some c) (hd : c = '*' ∨ c = '_') :
    scanLoopFuel .correct tokens chars (f + 1) i br D out =
      scanLoopFuel .correct tokens chars f (i + runLen chars i c) br
        (if (pushedRun chars c i).canOpen || (pushedRun chars c i).canClose then
          D ++ [pushedRun chars c i] else D) out := by
  conv => lhs; unfold scanLoopFuel
  rw [hc]
  rcases hd with rfl | rfl <;>
    simp [EmphasisPolicy.correct, pushedRun, delimOf]

theorem runLenFuel_eq (chars : List Char) (c : Char) :
    ∀ k fuel i, k ≤ fuel → (∀ j, j < k → chars[i + j]? = some c) →
      chars[i + k]? ≠ some c → runLenFuel chars c fuel i = k := by
  intro k
  induction k with
  | zero =>
    intro fuel i _ _ hne
    cases fuel with
    | zero => rfl
    | succ f =>
      unfold runLenFuel
      simp only [Nat.add_zero] at hne
      cases h : chars[i]? with
      | none => rfl
      | some x =>
        have hx : (x == c) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; subst heq; exact hne h
        simp [hx]
  | succ k ih =>
    intro fuel i hk hall hne
    cases fuel with
    | zero => omega
    | succ f =>
      unfold runLenFuel
      have h0 := hall 0 (by omega)
      simp only [Nat.add_zero] at h0
      rw [h0]
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [ih f (i + 1) (by omega) (fun j hj => by
        have := hall (j + 1) (by omega)
        rwa [show i + (j + 1) = i + 1 + j by omega] at this)
        (by rwa [show i + 1 + k = i + (k + 1) by omega])]
      omega

theorem runLen_eq (chars : List Char) (c : Char) (i k : Nat)
    (hall : ∀ j, j < k → chars[i + j]? = some c) (hne : chars[i + k]? ≠ some c) :
    runLen chars i c = k := by
  unfold runLen
  apply runLenFuel_eq chars c k _ i _ hall hne
  by_cases hk : k = 0
  · omega
  · have := hall (k - 1) (by omega)
    have hlt := (List.getElem?_eq_some_iff.mp this).1
    omega

theorem alnum_facts (c : Char) (h : isAsciiAlnum c = true) :
    isInlineWhitespace c = false ∧ isInlinePunct c = false ∧ inertChar c = true ∧
      isAsciiPunct c = false ∧ isTagChar c = true ∧ isEmailLocalChar c = true ∧
      c ≠ '*' ∧ c ≠ '_' ∧ c ≠ ' ' ∧ c ≠ '\\' ∧ c ≠ '(' ∧ c ≠ ')' ∧ c ≠ '@' ∧ c ≠ '>' ∧
      c ≠ '<' ∧ c ≠ ':' ∧ c ≠ '.' ∧ c ≠ '-' ∧ c ≠ '\n' ∧ c ≠ ' ' ∧
      isAsciiControl c = false ∧ isSpaceTabOrEol c = false := by
  have hn : (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨
      (97 ≤ c.toNat ∧ c.toNat ≤ 122) := by
    unfold isAsciiAlnum isAsciiAlpha isAsciiDigit at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  have hne : ∀ d : Char, (d.toNat < 48 ∨ (57 < d.toNat ∧ d.toNat < 65) ∨
      (90 < d.toNat ∧ d.toNat < 97) ∨ 122 < d.toNat) → c ≠ d := by
    intro d hd heq; subst heq; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hne _ (by decide), hne _ (by decide), hne _ (by decide),
    hne _ (by decide), hne _ (by decide), hne _ (by decide), hne _ (by decide),
    hne _ (by decide), hne _ (by decide), hne _ (by decide), hne _ (by decide),
    hne _ (by decide), hne _ (by decide), hne _ (by decide), ?_, ?_⟩
  · unfold isInlineWhitespace
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Bool.and_eq_false_iff,
      decide_eq_false_iff_not, Nat.not_le]
    omega
  · unfold isInlinePunct isAsciiPunct
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
    omega
  · simp only [inertChar, Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne _ (by decide), hne _ (by decide)⟩, hne _ (by decide)⟩, hne _ (by decide)⟩,
      hne _ (by decide)⟩, hne _ (by decide)⟩, hne _ (by decide)⟩, hne _ (by decide)⟩,
      hne _ (by decide)⟩, hne _ (by decide)⟩, hne _ (by decide)⟩
  · unfold isAsciiPunct
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
    omega
  · unfold isTagChar; simp [h]
  · unfold isEmailLocalChar; simp [h]
  · unfold isAsciiControl
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt, beq_eq_false_iff_ne]
    omega
  · unfold isSpaceTabOrEol
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨⟨⟨hne ' ' (by decide), hne '\t' (by decide)⟩, hne '\n' (by decide)⟩, hne '\r' (by decide)⟩


theorem getElem?_mid {α : Type} (p w s : List α) (j : Nat) (hj : j < w.length) :
    (p ++ w ++ s)[p.length + j]? = w[j]? := by
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
  simp

theorem getElem?_suffix {α : Type} (p w s : List α) (j : Nat) :
    (p ++ w ++ s)[p.length + w.length + j]? = s[j]? := by
  rw [List.getElem?_append_right (by simp)]
  simp

theorem getElem?_prefix {α : Type} (p w s : List α) (j : Nat) (hj : j < p.length) :
    (p ++ w ++ s)[j]? = p[j]? := by
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left hj]

def optCls (o : Option Char) : Bool × Bool := (optWhitespace o, optPunct o)

theorem optCls_alnum (c : Char) (h : isAsciiAlnum c = true) : optCls (some c) = (false, false) := by
  have := alnum_facts c h
  simp [optCls, optWhitespace, optPunct, this.1, this.2.1]

theorem optCls_none : optCls none = (true, false) := rfl

theorem optCls_space : optCls (some ' ') = (true, false) := by decide

theorem optCls_backslash : optCls (some '\\') = (false, true) := by decide

theorem pushedRun_eq (chars : List Char) (c : Char) (i k : Nat) (b a : Option Char)
    (hk : runLen chars i c = k) (hb : (if i == 0 then none else chars[i - 1]?) = b)
    (ha : chars[i + k]? = a) :
    pushedRun chars c i =
      { ch := delimOf c, start := i, len := k, origLen := k,
        canOpen := canOpenWith .correct (delimOf c) b a,
        canClose := canCloseWith .correct (delimOf c) b a } := by
  simp only [pushedRun, runNeighbours, EmphasisPolicy.correct, ↓reduceIte, hk, ha]
  rw [hb]

theorem delimOf_toChar (d : DelimChar) (hd : d = .star ∨ d = .underscore) :
    delimOf d.toChar = d := by
  rcases hd with rfl | rfl <;> rfl


theorem gA {α : Type} (l r : List α) (k : Nat) : (l ++ r)[l.length + k]? = r[k]? := by
  rw [List.getElem?_append_right (by omega)]; simp

theorem gB {α : Type} (l r : List α) (k : Nat) (h : k < l.length) : (l ++ r)[k]? = l[k]? :=
  List.getElem?_append_left h

theorem flank_vals (d : DelimChar) (hd : d = .star ∨ d = .underscore) (b a : Option Char) :
    canOpenWith .correct d b a =
      ((!(optCls a).1 && (!(optCls a).2 || (optCls b).1 || (optCls b).2)) &&
        (d == .star || !(!(optCls b).1 && (!(optCls b).2 || (optCls a).1 || (optCls a).2)) ||
          (optCls b).2)) ∧
    canCloseWith .correct d b a =
      ((!(optCls b).1 && (!(optCls b).2 || (optCls a).1 || (optCls a).2)) &&
        (d == .star || !(!(optCls a).1 && (!(optCls a).2 || (optCls b).1 || (optCls b).2)) ||
          (optCls a).2)) := by
  rcases hd with rfl | rfl
  · simp [canOpenWith, canCloseWith, EmphasisPolicy.correct, leftFlanking, rightFlanking, optCls]
  · simp [canOpenWith, canCloseWith, EmphasisPolicy.correct, leftFlanking, rightFlanking, optCls,
      show (DelimChar.underscore == DelimChar.star) = false from rfl]

theorem flank_at (d : DelimChar) (hd : d = .star ∨ d = .underscore) (b a : Option Char)
    (cb ca : Bool × Bool) (hb : optCls b = cb) (ha : optCls a = ca) :
    canOpenWith .correct d b a =
      ((!ca.1 && (!ca.2 || cb.1 || cb.2)) && (d == .star || !(!cb.1 && (!cb.2 || ca.1 || ca.2)) || cb.2)) ∧
    canCloseWith .correct d b a =
      ((!cb.1 && (!cb.2 || ca.1 || ca.2)) && (d == .star || !(!ca.1 && (!ca.2 || cb.1 || cb.2)) || ca.2)) := by
  rw [← hb, ← ha]; exact flank_vals d hd b a

theorem flank_none_alnum (d : DelimChar) (hd : d = .star ∨ d = .underscore) (a : Char)
    (ha : isAsciiAlnum a = true) :
    canOpenWith .correct d none (some a) = true ∧ canCloseWith .correct d none (some a) = false := by
  rw [(flank_at d hd none (some a) _ _ optCls_none (optCls_alnum _ ha)).1,
    (flank_at d hd none (some a) _ _ optCls_none (optCls_alnum _ ha)).2]
  rcases hd with rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem flank_alnum_none (d : DelimChar) (hd : d = .star ∨ d = .underscore) (b : Char)
    (hb : isAsciiAlnum b = true) :
    canOpenWith .correct d (some b) none = false ∧ canCloseWith .correct d (some b) none = true := by
  rw [(flank_at d hd (some b) none _ _ (optCls_alnum _ hb) optCls_none).1,
    (flank_at d hd (some b) none _ _ (optCls_alnum _ hb) optCls_none).2]
  rcases hd with rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem flank_space_alnum (d : DelimChar) (hd : d = .star ∨ d = .underscore) (a : Char)
    (ha : isAsciiAlnum a = true) :
    canOpenWith .correct d (some ' ') (some a) = true ∧
      canCloseWith .correct d (some ' ') (some a) = false := by
  rw [(flank_at d hd (some ' ') (some a) _ _ optCls_space (optCls_alnum _ ha)).1,
    (flank_at d hd (some ' ') (some a) _ _ optCls_space (optCls_alnum _ ha)).2]
  rcases hd with rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem flank_bs_alnum (d : DelimChar) (hd : d = .star ∨ d = .underscore) (a : Char)
    (ha : isAsciiAlnum a = true) :
    canOpenWith .correct d (some '\\') (some a) = true ∧
      canCloseWith .correct d (some '\\') (some a) = false := by
  rw [(flank_at d hd (some '\\') (some a) _ _ optCls_backslash (optCls_alnum _ ha)).1,
    (flank_at d hd (some '\\') (some a) _ _ optCls_backslash (optCls_alnum _ ha)).2]
  rcases hd with rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem flank_alnum_alnum (d : DelimChar) (hd : d = .star ∨ d = .underscore) (b a : Char)
    (hb : isAsciiAlnum b = true) (ha : isAsciiAlnum a = true) :
    canOpenWith .correct d (some b) (some a) = (d == .star) ∧
      canCloseWith .correct d (some b) (some a) = (d == .star) := by
  rw [(flank_at d hd (some b) (some a) _ _ (optCls_alnum _ hb) (optCls_alnum _ ha)).1,
    (flank_at d hd (some b) (some a) _ _ (optCls_alnum _ hb) (optCls_alnum _ ha)).2]
  rcases hd with rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem toChar_delim (d : DelimChar) (hd : d = .star ∨ d = .underscore) :
    (d.toChar = '*' ∨ d.toChar = '_') := by
  rcases hd with rfl | rfl <;> simp [DelimChar.toChar]

theorem alnum_ne_delim (c : Char) (h : isAsciiAlnum c = true) (d : DelimChar)
    (hd : d = .star ∨ d = .underscore) : c ≠ d.toChar := by
  have := alnum_facts c h
  rcases hd with rfl | rfl
  · exact this.2.2.2.2.2.2.1
  · exact this.2.2.2.2.2.2.2.1

theorem inert_at (chars : List Char) (w : List Char) (base : Nat)
    (hal : ∀ c ∈ w, isAsciiAlnum c = true)
    (hidx : ∀ j, j < w.length → chars[base + j]? = w[j]?) :
    ∀ j, j < w.length → ∃ c, chars[base + j]? = some c ∧ inertChar c = true := by
  intro j hj
  refine ⟨w[j], by rw [hidx j hj, List.getElem?_eq_getElem hj], ?_⟩
  exact (alnum_facts _ (hal _ (List.getElem_mem hj))).2.2.1

theorem delim_step_eval (tokens : Bool) (chars : List Char) (f i k : Nat)
    (br : List BracketOpener) (D : List DelimRun) (out : List InlineSpan)
    (d : DelimChar) (hd : d = .star ∨ d = .underscore) (b a : Option Char)
    (hc : chars[i]? = some d.toChar) (hk : runLen chars i d.toChar = k)
    (hb : (if i == 0 then none else chars[i - 1]?) = b) (ha : chars[i + k]? = a) :
    scanLoopFuel .correct tokens chars (f + 1) i br D out =
      scanLoopFuel .correct tokens chars f (i + k) br
        (if canOpenWith .correct d b a || canCloseWith .correct d b a then
          D ++ [{ ch := d, start := i, len := k, origLen := k,
                  canOpen := canOpenWith .correct d b a,
                  canClose := canCloseWith .correct d b a }] else D) out := by
  rw [scan_delim_step tokens chars f i br D out d.toChar hc (toChar_delim d hd),
    pushedRun_eq chars d.toChar i k b a hk hb ha, hk, delimOf_toChar d hd]

theorem run_rep (chars : List Char) (x : Char) (i n : Nat)
    (hall : ∀ j, j < n → chars[i + j]? = some x) (hne : chars[i + n]? ≠ some x) :
    runLen chars i x = n := runLen_eq chars x i n hall hne

theorem pc_rep (tokens : Bool) (d : DelimChar) (hd : d = .star ∨ d = .underscore)
    (w : List Char) (hw : PlainWord w) (n : Nat) (hn : 1 ≤ n) :
    scanInlinesWith .correct tokens (List.replicate n d.toChar ++ w ++ List.replicate n d.toChar) =
      finishScan .correct
        [{ ch := d, start := 0, len := n, origLen := n, canOpen := true, canClose := false },
         { ch := d, start := w.length + n, len := n, origLen := n, canOpen := false,
           canClose := true }] [] := by
  obtain ⟨hne, hal⟩ := hw
  have hL : 0 < w.length := List.length_pos_iff.mpr hne
  generalize hchars : List.replicate n d.toChar ++ w ++ List.replicate n d.toChar = chars
  have hlen : chars.length = w.length + 2 * n := by rw [← hchars]; simp; omega
  have hpre : ∀ j, j < n → chars[0 + j]? = some d.toChar := by
    intro j hj
    rw [← hchars, Nat.zero_add, getElem?_prefix _ _ _ j (by simp; omega)]
    simp [hj]
  have hmid : ∀ j, j < w.length → chars[n + j]? = w[j]? := by
    intro j hj
    have := getElem?_mid (List.replicate n d.toChar) w (List.replicate n d.toChar) j hj
    rw [← hchars]; simpa using this
  have hsuf : ∀ j, j < n → chars[(w.length + n) + j]? = some d.toChar := by
    intro j hj
    have := getElem?_suffix (List.replicate n d.toChar) w (List.replicate n d.toChar) j
    simp only [List.length_replicate] at this
    rw [← hchars, show w.length + n + j = n + w.length + j by omega, this]
    simp [hj]
  have hend : chars[w.length + n + n]? = none := by
    apply List.getElem?_eq_none; omega
  have hw0 : isAsciiAlnum (w[0]'hL) = true := hal _ (List.getElem_mem hL)
  have hwl : isAsciiAlnum (w[w.length - 1]'(by omega)) = true := hal _ (List.getElem_mem _)
  have hgw0 : chars[0 + n]? = some (w[0]'hL) := by
    rw [Nat.zero_add, show n = n + 0 by rfl, hmid 0 hL, List.getElem?_eq_getElem hL]
  have hr0 : runLen chars 0 d.toChar = n :=
    run_rep chars d.toChar 0 n hpre (by
      rw [hgw0]; intro h; injection h with h; exact alnum_ne_delim _ hw0 d hd h)
  have hr1 : runLen chars (w.length + n) d.toChar = n :=
    run_rep chars d.toChar (w.length + n) n hsuf (by rw [hend]; simp)
  unfold scanInlinesWith
  rw [hlen, show w.length + 2 * n + 1 = (w.length + 2 * n) + 1 by rfl]
  rw [delim_step_eval tokens chars (w.length + 2 * n) 0 n [] [] [] d hd none (some (w[0]'hL))
    (by simpa using hpre 0 hn) hr0 (by simp) hgw0]
  rw [(flank_none_alnum d hd _ hw0).1, (flank_none_alnum d hd _ hw0).2]
  simp only [Bool.or_false, ↓reduceIte, List.nil_append, Nat.zero_add]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show w.length + 2 * (m + 1) = (2 * m + 1 + 1) + w.length by omega,
    scan_inert_walk tokens chars [] _ [] w.length (2 * m + 1 + 1) (m + 1) (inert_at chars w (m + 1) hal hmid)]
  rw [show m + 1 + w.length = w.length + (m + 1) by omega,
    delim_step_eval tokens chars (2 * m + 1) (w.length + (m + 1)) (m + 1) [] _ [] d hd
      (some (w[w.length - 1]'(by omega))) none (by simpa using hsuf 0 hn) hr1
      (by
        have : (w.length + (m + 1) == 0) = false := by simp
        rw [this]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show w.length + (m + 1) - 1 = m + 1 + (w.length - 1) by omega, hmid _ (by omega),
          List.getElem?_eq_getElem (by omega)])
      hend]
  rw [(flank_alnum_none d hd _ hwl).1, (flank_alnum_none d hd _ hwl).2]
  simp only [Bool.false_or, ↓reduceIte]
  rw [scan_end_step tokens chars (2 * m) _ [] _ [] hend]
  rfl


theorem scan_alnum_walk (tokens : Bool) (chars w : List Char) (base f : Nat)
    (br : List BracketOpener) (D : List DelimRun) (out : List InlineSpan)
    (hal : ∀ c ∈ w, isAsciiAlnum c = true)
    (hidx : ∀ j, j < w.length → chars[base + j]? = w[j]?) :
    scanLoopFuel .correct tokens chars (f + w.length) base br D out =
      scanLoopFuel .correct tokens chars f (base + w.length) br D out :=
  scan_inert_walk tokens chars br D out w.length f base (inert_at chars w base hal hidx)

theorem plain_word_ends (w : List Char) (hw : PlainWord w) :
    ∃ h : 0 < w.length, isAsciiAlnum (w[0]'h) = true ∧
      isAsciiAlnum (w[w.length - 1]'(by omega)) = true := by
  have hL : 0 < w.length := List.length_pos_iff.mpr hw.1
  exact ⟨hL, hw.2 _ (List.getElem_mem hL), hw.2 _ (List.getElem_mem _)⟩

theorem pc_d (tokens : Bool) (u v : List Char) (hu : PlainWord u) (hv : PlainWord v) :
    scanInlinesWith .correct tokens (['*'] ++ u ++ [' ', '*'] ++ v ++ ['*']) =
      [emSpan .emphasis .star (u.length + 2) (u.length + v.length + 4) 1] := by
  obtain ⟨hu0, hua, hub⟩ := plain_word_ends u hu
  obtain ⟨hv0, hva, hvb⟩ := plain_word_ends v hv
  have hnest : ['*'] ++ u ++ [' ', '*'] ++ v ++ ['*'] = ['*'] ++ (u ++ ([' ', '*'] ++ (v ++ ['*']))) := by
    simp
  rw [hnest]
  generalize hR : [emSpan .emphasis .star (u.length + 2) (u.length + v.length + 4) 1] = R
  generalize hchars : ['*'] ++ (u ++ ([' ', '*'] ++ (v ++ ['*']))) = chars
  have hlen : chars.length = u.length + v.length + 4 := by rw [← hchars]; simp; omega
  have h0 : chars[0]? = some '*' := by rw [← hchars]; rfl
  have hu' : ∀ j, j < u.length → chars[1 + j]? = u[j]? := by
    intro j hj; rw [← hchars]; exact (gA ['*'] _ j).trans (gB _ _ _ hj)
  have hsp : chars[1 + u.length]? = some ' ' := by
    rw [← hchars]; exact (gA ['*'] _ _).trans ((gA u _ 0).trans rfl)
  have hs2 : chars[u.length + 2]? = some '*' := by
    rw [← hchars, show u.length + 2 = 1 + (u.length + 1) by omega]
    exact (gA ['*'] _ _).trans ((gA u _ 1).trans rfl)
  have hv' : ∀ j, j < v.length → chars[(u.length + 3) + j]? = v[j]? := by
    intro j hj
    rw [← hchars, show u.length + 3 + j = 1 + (u.length + (2 + j)) by omega]
    exact (gA ['*'] _ _).trans ((gA u _ _).trans ((gA [' ', '*'] _ _).trans (gB _ _ _ hj)))
  have hs3 : chars[u.length + v.length + 3]? = some '*' := by
    rw [← hchars, show u.length + v.length + 3 = 1 + (u.length + (2 + (v.length + 0))) by omega]
    exact (gA ['*'] _ _).trans ((gA u _ _).trans ((gA [' ', '*'] _ _).trans ((gA v _ 0).trans rfl)))
  have hend : chars[u.length + v.length + 4]? = none := by
    apply List.getElem?_eq_none; omega
  have hsd : DelimChar.star = .star ∨ DelimChar.star = .underscore := Or.inl rfl
  unfold scanInlinesWith
  rw [hlen, show u.length + v.length + 4 + 1 = (u.length + v.length + 4) + 1 by rfl]
  rw [delim_step_eval tokens chars _ 0 1 [] [] [] .star hsd none (some (u[0]'hu0)) h0
    (run_rep chars '*' 0 1 (fun j hj => by rw [show j = 0 by omega]; exact h0)
      (by rw [show 0 + 1 = 1 + 0 by rfl, hu' 0 hu0, List.getElem?_eq_getElem hu0]; intro h
          injection h with h; exact (alnum_facts _ hua).2.2.2.2.2.2.1 h))
    (by simp) (by rw [show 0 + 1 = 1 + 0 by rfl, hu' 0 hu0, List.getElem?_eq_getElem hu0])]
  rw [(flank_none_alnum _ hsd _ hua).1, (flank_none_alnum _ hsd _ hua).2]
  simp only [Bool.or_false, ↓reduceIte, List.nil_append, Nat.zero_add]
  rw [show u.length + v.length + 4 = (v.length + 4) + u.length by omega,
    scan_alnum_walk tokens chars u 1 _ [] _ [] hu.2 hu']
  rw [show v.length + 4 = (v.length + 3) + 1 by omega,
    scan_inert_step tokens chars _ (1 + u.length) [] _ [] ' ' hsp (by decide)]
  rw [show 1 + u.length + 1 = u.length + 2 by omega, show v.length + 3 = (v.length + 2) + 1 by omega,
    delim_step_eval tokens chars _ (u.length + 2) 1 [] _ [] .star hsd (some ' ') (some (v[0]'hv0)) hs2
      (run_rep chars '*' _ 1 (fun j hj => by rw [show j = 0 by omega]; exact hs2)
        (by rw [show u.length + 2 + 1 = u.length + 3 + 0 by omega, hv' 0 hv0,
              List.getElem?_eq_getElem hv0]; intro h
            injection h with h; exact (alnum_facts _ hva).2.2.2.2.2.2.1 h))
      (by
        have : (u.length + 2 == 0) = false := by simp
        rw [this]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show u.length + 2 - 1 = 1 + u.length by omega, hsp])
      (by rw [show u.length + 2 + 1 = u.length + 3 + 0 by omega, hv' 0 hv0,
            List.getElem?_eq_getElem hv0])]
  rw [(flank_space_alnum _ hsd _ hva).1, (flank_space_alnum _ hsd _ hva).2]
  simp only [Bool.or_false, ↓reduceIte]
  rw [show v.length + 2 = 2 + v.length by omega, show u.length + 2 + 1 = u.length + 3 by omega,
    scan_alnum_walk tokens chars v (u.length + 3) _ [] _ [] hv.2 hv']
  rw [show u.length + 3 + v.length = u.length + v.length + 3 by omega, show (2 : Nat) = 1 + 1 by rfl,
    delim_step_eval tokens chars 1 (u.length + v.length + 3) 1 [] _ [] .star hsd
      (some (v[v.length - 1]'(by omega))) none hs3
      (run_rep chars '*' _ 1 (fun j hj => by rw [show j = 0 by omega]; exact hs3)
        (by rw [hend]; simp))
      (by
        have : (u.length + v.length + 3 == 0) = false := by simp
        rw [this]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show u.length + v.length + 3 - 1 = u.length + 3 + (v.length - 1) by omega,
          hv' _ (by omega), List.getElem?_eq_getElem (by omega)])
      hend]
  rw [(flank_alnum_none _ hsd _ hvb).1, (flank_alnum_none _ hsd _ hvb).2]
  simp only [Bool.false_or, ↓reduceIte]
  rw [scan_end_step tokens chars 0 _ [] _ [] hend, ← hR]
  rfl


theorem before_eq (chars : List Char) (i : Nat) (hi : 0 < i) (c : Char) (h : chars[i - 1]? = some c) :
    (if i == 0 then none else chars[i - 1]?) = some c := by
  have : (i == 0) = false := by simp; omega
  rw [this]; simpa using h

theorem pc_ef (tokens : Bool) (d : DelimChar) (hd : d = .star ∨ d = .underscore)
    (u v w : List Char) (hu : PlainWord u) (hv : PlainWord v) (hw : PlainWord w) :
    scanInlinesWith .correct tokens (u ++ [d.toChar] ++ v ++ [d.toChar] ++ w) =
      finishScan .correct
        ((if (d == .star || d == .star) then
          [{ ch := d, start := u.length, len := 1, origLen := 1, canOpen := d == .star,
             canClose := d == .star }] else []) ++
         (if (d == .star || d == .star) then
          [{ ch := d, start := u.length + v.length + 1, len := 1, origLen := 1,
             canOpen := d == .star, canClose := d == .star }] else [])) [] := by
  obtain ⟨hu0, hua, hub⟩ := plain_word_ends u hu
  obtain ⟨hv0, hva, hvb⟩ := plain_word_ends v hv
  obtain ⟨hw0, hwa, hwb⟩ := plain_word_ends w hw
  have hnest : u ++ [d.toChar] ++ v ++ [d.toChar] ++ w = u ++ ([d.toChar] ++ (v ++ ([d.toChar] ++ w))) := by
    simp
  rw [hnest]
  generalize hR : finishScan .correct _ [] = R
  generalize hchars : u ++ ([d.toChar] ++ (v ++ ([d.toChar] ++ w))) = chars
  have hlen : chars.length = u.length + v.length + w.length + 2 := by rw [← hchars]; simp; omega
  have hu' : ∀ j, j < u.length → chars[0 + j]? = u[j]? := by
    intro j hj; rw [← hchars, Nat.zero_add]; exact gB _ _ _ hj
  have hx1 : chars[u.length]? = some d.toChar := by
    rw [← hchars, show u.length = u.length + 0 by rfl]; exact (gA u _ 0).trans rfl
  have hv' : ∀ j, j < v.length → chars[(u.length + 1) + j]? = v[j]? := by
    intro j hj
    rw [← hchars, show u.length + 1 + j = u.length + (1 + j) by omega]
    exact (gA u _ _).trans ((gA [d.toChar] _ _).trans (gB _ _ _ hj))
  have hx2 : chars[u.length + v.length + 1]? = some d.toChar := by
    rw [← hchars, show u.length + v.length + 1 = u.length + (1 + (v.length + 0)) by omega]
    exact (gA u _ _).trans ((gA [d.toChar] _ _).trans ((gA v _ 0).trans rfl))
  have hw' : ∀ j, j < w.length → chars[(u.length + v.length + 1 + 1) + j]? = w[j]? := by
    intro j hj
    rw [← hchars, show u.length + v.length + 1 + 1 + j = u.length + (1 + (v.length + (1 + j))) by omega]
    exact (gA u _ _).trans ((gA [d.toChar] _ _).trans ((gA v _ _).trans (gA [d.toChar] _ _)))
  have hend : chars[u.length + v.length + 1 + 1 + w.length]? = none := by
    apply List.getElem?_eq_none; omega
  have hne : ∀ c, isAsciiAlnum c = true → some c ≠ some d.toChar := by
    intro c hc h; injection h with h; exact alnum_ne_delim c hc d hd h
  unfold scanInlinesWith
  rw [hlen, show u.length + v.length + w.length + 2 + 1 = (v.length + w.length + 3) + u.length by omega,
    scan_alnum_walk tokens chars u 0 _ [] [] [] hu.2 hu', Nat.zero_add]
  rw [show v.length + w.length + 3 = (v.length + w.length + 2) + 1 by omega,
    delim_step_eval tokens chars _ u.length 1 [] [] [] d hd (some (u[u.length - 1]'(by omega)))
      (some (v[0]'hv0)) hx1
      (run_rep chars _ _ 1 (fun j hj => by rw [show j = 0 by omega]; exact hx1)
        (by rw [hv' 0 hv0, List.getElem?_eq_getElem hv0]; exact hne _ hva))
      (before_eq chars _ hu0 _ (by
        have h := hu' (u.length - 1) (by omega)
        rw [Nat.zero_add] at h
        rw [h]; exact List.getElem?_eq_getElem _))
      (by rw [show u.length + 1 = u.length + 1 + 0 by rfl, hv' 0 hv0, List.getElem?_eq_getElem hv0])]
  rw [(flank_alnum_alnum d hd _ _ hub hva).1, (flank_alnum_alnum d hd _ _ hub hva).2]
  rw [show v.length + w.length + 2 = (w.length + 2) + v.length by omega,
    scan_alnum_walk tokens chars v (u.length + 1) _ [] _ [] hv.2 hv']
  rw [show w.length + 2 = (w.length + 1) + 1 by omega, show u.length + 1 + v.length = u.length + v.length + 1 by omega,
    delim_step_eval tokens chars _ (u.length + v.length + 1) 1 [] _ [] d hd
      (some (v[v.length - 1]'(by omega))) (some (w[0]'hw0)) hx2
      (run_rep chars _ _ 1 (fun j hj => by rw [show j = 0 by omega]; exact hx2)
        (by rw [hw' 0 hw0, List.getElem?_eq_getElem hw0]; exact hne _ hwa))
      (before_eq chars _ (by omega) _ (by
        rw [show u.length + v.length + 1 - 1 = u.length + 1 + (v.length - 1) by omega,
          hv' _ (by omega), List.getElem?_eq_getElem (by omega)]))
      (by rw [show u.length + v.length + 1 + 1 = u.length + v.length + 1 + 1 + 0 by rfl, hw' 0 hw0,
            List.getElem?_eq_getElem hw0])]
  rw [(flank_alnum_alnum d hd _ _ hvb hwa).1, (flank_alnum_alnum d hd _ _ hvb hwa).2]
  rw [show w.length + 1 = 1 + w.length by omega,
    scan_alnum_walk tokens chars w (u.length + v.length + 1 + 1) _ [] _ [] hw.2 hw']
  rw [scan_end_step tokens chars 0 _ [] _ [] hend, ← hR]
  rcases hd with rfl | rfl <;> rfl

theorem parametric_completeness_proof : ParametricCompleteness .correct := by
  intro tokens d u v w hd hu hv hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := pc_rep tokens d hd w hw 1 (by omega)
    simp only [List.replicate_one] at this
    rw [this]; rcases hd with rfl | rfl <;> rfl
  · have := pc_rep tokens d hd w hw 2 (by omega)
    simp only [List.replicate] at this
    rw [show [d.toChar, d.toChar] ++ w ++ [d.toChar, d.toChar] =
      d.toChar :: d.toChar :: [] ++ w ++ d.toChar :: d.toChar :: [] by rfl, this]
    rcases hd with rfl | rfl <;> rfl
  · have := pc_rep tokens d hd w hw 3 (by omega)
    simp only [List.replicate] at this
    rw [this]; rcases hd with rfl | rfl <;> rfl
  · exact pc_d tokens u v hu hv
  · rw [show ['_'] = [DelimChar.underscore.toChar] by rfl,
      pc_ef tokens .underscore (Or.inr rfl) u v w hu hv hw]
    rfl
  · rw [show ['*'] = [DelimChar.star.toChar] by rfl,
      pc_ef tokens .star (Or.inl rfl) u v w hu hv hw]
    rfl


theorem scan_text_walk (tokens : Bool) (chars t : List Char) (base f : Nat)
    (br : List BracketOpener) (D : List DelimRun) (out : List InlineSpan)
    (hin : ∀ c ∈ t, inertChar c = true)
    (hidx : ∀ j, j < t.length → chars[base + j]? = t[j]?) :
    scanLoopFuel .correct tokens chars (f + t.length) base br D out =
      scanLoopFuel .correct tokens chars f (base + t.length) br D out :=
  scan_inert_walk tokens chars br D out t.length f base (fun j hj =>
    ⟨t[j], by rw [hidx j hj, List.getElem?_eq_getElem hj], hin _ (List.getElem_mem hj)⟩)

theorem plainText_inert (t : List Char) (ht : PlainText t) : ∀ c ∈ t, inertChar c = true := by
  intro c hc
  rcases ht c hc with h | h
  · exact (alnum_facts c h).2.2.1
  · subst h; decide

theorem escapedLen_delim (chars : List Char) (i : Nat) (d : DelimChar)
    (hd : d = .star ∨ d = .underscore) (h : chars[i + 1]? = some d.toChar) :
    escapedLen chars i = 2 := by
  unfold escapedLen; rw [h]; rcases hd with rfl | rfl <;> rfl

theorem escapes_a (tokens : Bool) (d : DelimChar) (hd : d = .star ∨ d = .underscore)
    (pre w : List Char) (hpre : PlainText pre) (hw : PlainWord w) :
    scanInlinesWith .correct tokens (pre ++ [d.toChar] ++ w ++ ['\\', d.toChar]) = [] := by
  obtain ⟨hw0, hwa, _⟩ := plain_word_ends w hw
  have hnest : pre ++ [d.toChar] ++ w ++ ['\\', d.toChar] =
      pre ++ ([d.toChar] ++ (w ++ ['\\', d.toChar])) := by simp
  rw [hnest]
  generalize hchars : pre ++ ([d.toChar] ++ (w ++ ['\\', d.toChar])) = chars
  have hlen : chars.length = pre.length + w.length + 3 := by rw [← hchars]; simp; omega
  have hp' : ∀ j, j < pre.length → chars[0 + j]? = pre[j]? := by
    intro j hj; rw [← hchars, Nat.zero_add]; exact gB _ _ _ hj
  have hx : chars[pre.length]? = some d.toChar := by
    rw [← hchars, show pre.length = pre.length + 0 by rfl]; exact (gA pre _ 0).trans rfl
  have hw' : ∀ j, j < w.length → chars[(pre.length + 1) + j]? = w[j]? := by
    intro j hj
    rw [← hchars, show pre.length + 1 + j = pre.length + (1 + j) by omega]
    exact (gA pre _ _).trans ((gA [d.toChar] _ _).trans (gB _ _ _ hj))
  have hbs : chars[pre.length + 1 + w.length]? = some '\\' := by
    rw [← hchars, show pre.length + 1 + w.length = pre.length + (1 + (w.length + 0)) by omega]
    exact (gA pre _ _).trans ((gA [d.toChar] _ _).trans ((gA w _ 0).trans rfl))
  have hx2 : chars[pre.length + 1 + w.length + 1]? = some d.toChar := by
    rw [← hchars, show pre.length + 1 + w.length + 1 = pre.length + (1 + (w.length + 1)) by omega]
    exact (gA pre _ _).trans ((gA [d.toChar] _ _).trans ((gA w _ 1).trans rfl))
  have hend : chars[pre.length + 1 + w.length + 2]? = none := by
    apply List.getElem?_eq_none; omega
  unfold scanInlinesWith
  rw [hlen, show pre.length + w.length + 3 + 1 = (w.length + 4) + pre.length by omega,
    scan_text_walk tokens chars pre 0 _ [] [] [] (plainText_inert pre hpre) hp', Nat.zero_add]
  rw [show w.length + 4 = (w.length + 3) + 1 by omega,
    scan_delim_step tokens chars _ pre.length [] [] [] d.toChar hx (toChar_delim d hd)]
  rw [run_rep chars _ _ 1 (fun j hj => by rw [show j = 0 by omega]; exact hx)
      (by rw [show pre.length + 1 = pre.length + 1 + 0 by rfl, hw' 0 hw0,
            List.getElem?_eq_getElem hw0]
          intro h; injection h with h; exact alnum_ne_delim _ hwa d hd h)]
  generalize hD : (if (pushedRun chars d.toChar pre.length).canOpen ||
      (pushedRun chars d.toChar pre.length).canClose then [] ++ [pushedRun chars d.toChar pre.length]
      else []) = D
  have hD1 : D.length ≤ 1 := by
    rw [← hD]; split <;> simp
  rw [show w.length + 3 = 3 + w.length by omega,
    scan_alnum_walk tokens chars w (pre.length + 1) _ [] D [] hw.2 hw']
  rw [show (3 : Nat) = 2 + 1 by rfl, scan_escape_step tokens chars 2 _ [] D [] hbs,
    escapedLen_delim chars _ d hd hx2]
  rw [show pre.length + 1 + w.length + 2 = pre.length + 1 + w.length + 2 by rfl,
    scan_end_step tokens chars 1 _ [] D [] hend]
  show sortInlines ([] ++ (processEmphasisWith .correct D).2) = []
  rw [processEmphasis_singleton_empty D hD1]
  rfl

theorem escapes_b (tokens : Bool) (d : DelimChar) (hd : d = .star ∨ d = .underscore)
    (pre w : List Char) (hpre : PlainText pre) (hw : PlainWord w) :
    scanInlinesWith .correct tokens (pre ++ ['\\', '\\', d.toChar] ++ w ++ [d.toChar]) =
      [emSpan .emphasis d (pre.length + 2) (pre.length + w.length + 4) 1] := by
  obtain ⟨hw0, hwa, hwb⟩ := plain_word_ends w hw
  have hnest : pre ++ ['\\', '\\', d.toChar] ++ w ++ [d.toChar] =
      pre ++ (['\\', '\\', d.toChar] ++ (w ++ [d.toChar])) := by simp
  rw [hnest]
  generalize hR : [emSpan .emphasis d (pre.length + 2) (pre.length + w.length + 4) 1] = R
  generalize hchars : pre ++ (['\\', '\\', d.toChar] ++ (w ++ [d.toChar])) = chars
  have hlen : chars.length = pre.length + w.length + 4 := by rw [← hchars]; simp; omega
  have hp' : ∀ j, j < pre.length → chars[0 + j]? = pre[j]? := by
    intro j hj; rw [← hchars, Nat.zero_add]; exact gB _ _ _ hj
  have hb0 : chars[pre.length]? = some '\\' := by
    rw [← hchars, show pre.length = pre.length + 0 by rfl]; exact (gA pre _ 0).trans rfl
  have hb1 : chars[pre.length + 1]? = some '\\' := by
    rw [← hchars]; exact (gA pre _ 1).trans rfl
  have hx : chars[pre.length + 2]? = some d.toChar := by
    rw [← hchars]; exact (gA pre _ 2).trans rfl
  have hw' : ∀ j, j < w.length → chars[(pre.length + 2 + 1) + j]? = w[j]? := by
    intro j hj
    rw [← hchars, show pre.length + 2 + 1 + j = pre.length + (3 + j) by omega]
    exact (gA pre _ _).trans ((gA ['\\', '\\', d.toChar] _ _).trans (gB _ _ _ hj))
  have hx2 : chars[pre.length + w.length + 3]? = some d.toChar := by
    rw [← hchars, show pre.length + w.length + 3 = pre.length + (3 + (w.length + 0)) by omega]
    exact (gA pre _ _).trans ((gA ['\\', '\\', d.toChar] _ _).trans ((gA w _ 0).trans rfl))
  have hend : chars[pre.length + w.length + 3 + 1]? = none := by
    apply List.getElem?_eq_none; omega
  unfold scanInlinesWith
  rw [hlen, show pre.length + w.length + 4 + 1 = (w.length + 5) + pre.length by omega,
    scan_text_walk tokens chars pre 0 _ [] [] [] (plainText_inert pre hpre) hp', Nat.zero_add]
  rw [show w.length + 5 = (w.length + 4) + 1 by omega, scan_escape_step tokens chars _ _ [] [] [] hb0]
  rw [show escapedLen chars pre.length = 2 by unfold escapedLen; rw [hb1]; rfl]
  rw [show w.length + 4 = (w.length + 3) + 1 by omega,
    delim_step_eval tokens chars _ (pre.length + 2) 1 [] [] [] d hd (some '\\') (some (w[0]'hw0)) hx
      (run_rep chars _ _ 1 (fun j hj => by rw [show j = 0 by omega]; exact hx)
        (by rw [show pre.length + 2 + 1 = pre.length + 2 + 1 + 0 by rfl, hw' 0 hw0,
              List.getElem?_eq_getElem hw0]
            intro h; injection h with h; exact alnum_ne_delim _ hwa d hd h))
      (before_eq chars _ (by omega) _ (by rw [show pre.length + 2 - 1 = pre.length + 1 by omega]; exact hb1))
      (by rw [show pre.length + 2 + 1 = pre.length + 2 + 1 + 0 by rfl, hw' 0 hw0,
            List.getElem?_eq_getElem hw0])]
  rw [(flank_bs_alnum d hd _ hwa).1, (flank_bs_alnum d hd _ hwa).2]
  simp only [Bool.or_false, ↓reduceIte, List.nil_append]
  rw [show w.length + 3 = 3 + w.length by omega,
    scan_alnum_walk tokens chars w (pre.length + 2 + 1) _ [] _ [] hw.2 hw']
  rw [show pre.length + 2 + 1 + w.length = pre.length + w.length + 3 by omega,
    show (3 : Nat) = 2 + 1 by rfl,
    delim_step_eval tokens chars 2 (pre.length + w.length + 3) 1 [] _ [] d hd
      (some (w[w.length - 1]'(by omega))) none hx2
      (run_rep chars _ _ 1 (fun j hj => by rw [show j = 0 by omega]; exact hx2) (by rw [hend]; simp))
      (before_eq chars _ (by omega) _ (by
        rw [show pre.length + w.length + 3 - 1 = pre.length + 2 + 1 + (w.length - 1) by omega,
          hw' _ (by omega), List.getElem?_eq_getElem (by omega)]))
      hend]
  rw [(flank_alnum_none d hd _ hwb).1, (flank_alnum_none d hd _ hwb).2]
  simp only [Bool.false_or, ↓reduceIte]
  rw [show (2 : Nat) = 1 + 1 by rfl, scan_end_step tokens chars 1 _ [] _ [] hend, ← hR]
  rcases hd with rfl | rfl <;> rfl

theorem escapes_both_ways_proof : EscapesBothWays .correct := by
  intro tokens d pre w hd hpre hw
  refine ⟨?_, escapes_b tokens d hd pre w hpre hw⟩
  rw [escapes_a tokens d hd pre w hpre hw]
  intro x hx; cases hx


theorem scan_email_step (tokens : Bool) (chars : List Char) (f i stop : Nat)
    (br : List BracketOpener) (D : List DelimRun) (out : List InlineSpan)
    (hc : chars[i]? = some '<') (ha : autolinkEnd chars i = none)
    (he : emailAutolinkEnd chars i = some stop) :
    scanLoopFuel .correct tokens chars (f + 1) i br D out =
      scanLoopFuel .correct tokens chars f stop br D
        ({ kind := .emailAutolink, span := ⟨i, stop⟩, content := ⟨i + 1, stop - 1⟩,
           marker := none } :: out) := by
  conv => lhs; unfold scanLoopFuel
  rw [hc]
  simp [ha, he, EmphasisPolicy.correct]

theorem schemeEnd_walk (chars : List Char) :
    ∀ k fuel i, k ≤ fuel →
      (∀ j, j < k → ∃ c, chars[i + j]? = some c ∧ isAsciiAlnum c = true) →
      (∀ c, chars[i + k]? = some c → (isAsciiAlnum c || c == '+' || c == '.' || c == '-') = false) →
      autolinkSchemeEndFuel chars fuel i = i + k := by
  intro k
  induction k with
  | zero =>
    intro fuel i _ _ hstop
    cases fuel with
    | zero => rfl
    | succ f =>
      unfold autolinkSchemeEndFuel
      cases h : chars[i]? with
      | none => rfl
      | some c =>
        have := hstop c (by simpa using h)
        simp [this]
  | succ k ih =>
    intro fuel i hk hall hstop
    cases fuel with
    | zero => omega
    | succ f =>
      unfold autolinkSchemeEndFuel
      obtain ⟨c, hc, hal⟩ := hall 0 (by omega)
      simp only [Nat.add_zero] at hc
      rw [hc]
      simp only [hal, Bool.true_or, ↓reduceIte]
      rw [ih f (i + 1) (by omega) (fun j hj => by
        obtain ⟨c', h1, h2⟩ := hall (j + 1) (by omega)
        exact ⟨c', by rw [show i + 1 + j = i + (j + 1) by omega]; exact h1, h2⟩)
        (by rw [show i + 1 + k = i + (k + 1) by omega]; exact hstop)]
      omega

theorem emailLocalEnd_walk (chars : List Char) :
    ∀ k fuel i, k ≤ fuel →
      (∀ j, j < k → ∃ c, chars[i + j]? = some c ∧ isEmailLocalChar c = true) →
      (∀ c, chars[i + k]? = some c → isEmailLocalChar c = false) →
      emailLocalEndFuel chars fuel i = i + k := by
  intro k
  induction k with
  | zero =>
    intro fuel i _ _ hstop
    cases fuel with
    | zero => rfl
    | succ f =>
      unfold emailLocalEndFuel
      cases h : chars[i]? with
      | none => rfl
      | some c =>
        have := hstop c (by simpa using h)
        simp [this]
  | succ k ih =>
    intro fuel i hk hall hstop
    cases fuel with
    | zero => omega
    | succ f =>
      unfold emailLocalEndFuel
      obtain ⟨c, hc, hal⟩ := hall 0 (by omega)
      simp only [Nat.add_zero] at hc
      rw [hc]
      simp only [hal, ↓reduceIte]
      rw [ih f (i + 1) (by omega) (fun j hj => by
        obtain ⟨c', h1, h2⟩ := hall (j + 1) (by omega)
        exact ⟨c', by rw [show i + 1 + j = i + (j + 1) by omega]; exact h1, h2⟩)
        (by rw [show i + 1 + k = i + (k + 1) by omega]; exact hstop)]
      omega

theorem emailLabel_one (chars : List Char) (k f : Nat) (a s : Char) (ha : chars[k]? = some a)
    (hal : isAsciiAlnum a = true) (hs : chars[k + 1]? = some s)
    (hsn : (isAsciiAlnum s || s == '-') = false) :
    emailLabelEndFuel chars (f + 2) k = k + 1 := by
  unfold emailLabelEndFuel
  rw [ha]; simp only [hal, Bool.true_or, ↓reduceIte]
  unfold emailLabelEndFuel
  rw [hs]; simp [hsn]

theorem emailLabelOk_one (chars : List Char) (k : Nat) (a : Char) (ha : chars[k]? = some a)
    (hne : a ≠ '-') : emailLabelOk chars k (k + 1) = true := by
  unfold emailLabelOk
  simp only [Nat.add_sub_cancel, ha]
  simp [hne]

theorem email_autolink_recognised_proof : EmailAutolinkRecognised .correct := by
  intro tokens u hu
  obtain ⟨hu0, hua, _⟩ := plain_word_ends u hu
  have hnest : ['<'] ++ u ++ ['@', 'b', '.', 'c', '>'] = ['<'] ++ (u ++ ['@', 'b', '.', 'c', '>']) := by
    simp
  rw [hnest]
  generalize hR : [emailSpan 0 (u.length + 6)] = R
  generalize hchars : ['<'] ++ (u ++ ['@', 'b', '.', 'c', '>']) = chars
  have hlen : chars.length = u.length + 6 := by rw [← hchars]; simp <;> omega
  have h0 : chars[0]? = some '<' := by rw [← hchars]; rfl
  have hu' : ∀ j, j < u.length → chars[1 + j]? = u[j]? := by
    intro j hj; rw [← hchars]; exact (gA ['<'] _ j).trans (gB _ _ _ hj)
  have htail : ∀ k, chars[1 + u.length + k]? = (['@', 'b', '.', 'c', '>'] : List Char)[k]? := by
    intro k; rw [← hchars, Nat.add_assoc]; exact (gA ['<'] _ _).trans (gA u _ k)
  have hloc : ∀ j, j < u.length → ∃ c, chars[1 + j]? = some c ∧ isAsciiAlnum c = true :=
    fun j hj => ⟨u[j], by rw [hu' j hj, List.getElem?_eq_getElem hj], hu.2 _ (List.getElem_mem hj)⟩
  have hat : chars[1 + u.length]? = some '@' := by simpa using htail 0
  have hal : autolinkEnd chars 0 = none := by
    unfold autolinkEnd
    rw [show (0 : Nat) + 1 = 1 + 0 by rfl, hu' 0 hu0, List.getElem?_eq_getElem hu0]
    simp only
    split
    · rfl
    · rw [schemeEnd_walk chars u.length _ 1 (by rw [hlen]; omega) hloc
        (by intro c hc; rw [hat] at hc; injection hc with hc; subst hc; decide)]
      rw [hat]
      simp
  have hem : emailAutolinkEnd chars 0 = some (u.length + 6) := by
    unfold emailAutolinkEnd
    rw [emailLocalEnd_walk chars u.length _ (0 + 1) (by rw [hlen]; omega)
      (fun j hj => by
        obtain ⟨c, h1, h2⟩ := hloc j hj
        exact ⟨c, by rw [Nat.zero_add]; exact h1, (alnum_facts c h2).2.2.2.2.2.1⟩)
      (by intro c hc; rw [Nat.zero_add, hat] at hc; injection hc with hc; subst hc; decide)]
    dsimp only
    rw [Nat.zero_add, hat]
    have hlt : (1 < 1 + u.length) = True := by simp; omega
    simp only [hlt, beq_self_eq_true, decide_true, Bool.and_self, ↓reduceIte]
    rw [hlen, show u.length + 6 - (1 + u.length + 1) = 3 + 1 by omega]
    unfold emailDomainEndFuel
    have hb : chars[1 + u.length + 1]? = some 'b' := htail 1
    have hd : chars[1 + u.length + 2]? = some '.' := htail 2
    have hc : chars[1 + u.length + 3]? = some 'c' := htail 3
    have hg : chars[1 + u.length + 4]? = some '>' := htail 4
    dsimp only
    rw [hlen, show u.length + 6 - (1 + u.length + 1) = 2 + 2 by omega, emailLabel_one chars _ 2 'b' '.' hb rfl
      (by rw [show 1 + u.length + 1 + 1 = 1 + u.length + 2 by omega]; exact hd) rfl,
      emailLabelOk_one chars _ 'b' hb (by decide)]
    simp only [↓reduceIte]
    rw [show 1 + u.length + 1 + 1 = 1 + u.length + 2 by omega, hd]
    simp only
    unfold emailDomainEndFuel
    rw [hlen, show u.length + 6 - (1 + u.length + 2 + 1) = 0 + 2 by omega,
      emailLabel_one chars _ 0 'c' '>' (by rw [show 1 + u.length + 2 + 1 = 1 + u.length + 3 by omega]; exact hc)
        rfl (by rw [show 1 + u.length + 2 + 1 + 1 = 1 + u.length + 4 by omega]; exact hg) rfl]
    dsimp only
    rw [emailLabelOk_one chars _ 'c'
        (by rw [show 1 + u.length + 2 + 1 = 1 + u.length + 3 by omega]; exact hc) (by decide)]
    simp only [↓reduceIte]
    rw [show 1 + u.length + 2 + 1 + 1 = 1 + u.length + 4 by omega, hg]
    simp only [Option.some.injEq]
    omega
  unfold scanInlinesWith
  rw [hlen, show u.length + 6 + 1 = (u.length + 6) + 1 by rfl,
    scan_email_step tokens chars _ 0 _ [] [] [] h0 hal hem]
  rw [show u.length + 6 = (u.length + 5) + 1 by omega,
    scan_end_step tokens chars _ _ [] [] _ (List.getElem?_eq_none (by omega)), ← hR]
  rfl


theorem scan_open_step (tokens : Bool) (chars : List Char) (f i : Nat)
    (br : List BracketOpener) (D : List DelimRun) (out : List InlineSpan)
    (hc : chars[i]? = some '[') :
    scanLoopFuel .correct tokens chars (f + 1) i br D out =
      scanLoopFuel .correct tokens chars f (i + 1)
        ({ bracketIdx := i, image := false, delimStackLen := D.length, active := true } :: br) D out := by
  conv => lhs; unfold scanLoopFuel
  rw [hc]
  simp

theorem scan_close_link_step (tokens : Bool) (chars : List Char) (f i e : Nat)
    (b : BracketOpener) (rest : List BracketOpener) (D : List DelimRun) (out : List InlineSpan)
    (hc : chars[i]? = some ']') (hact : b.active = true)
    (hd : destinationEnd .correct chars (i + 1) = some e) :
    scanLoopFuel .correct tokens chars (f + 1) i (b :: rest) D out =
      scanLoopFuel .correct tokens chars f e (if b.image then rest else deactivateLinks rest)
        (D.take b.delimStackLen)
        ((processEmphasisWith .correct (D.drop b.delimStackLen)).2 ++
          ({ kind := .link, span := ⟨if b.image then b.bracketIdx - 1 else b.bracketIdx, e⟩,
             content := ⟨b.bracketIdx + 1, i⟩, marker := none } :: out)) := by
  have hd' : destinationEnd {} chars (i + 1) = some e := hd
  conv => lhs; unfold scanLoopFuel
  rw [hc]
  simp [hact, hd', EmphasisPolicy.correct]

theorem bareTarget_walk (chars : List Char) :
    ∀ k fuel i, k ≤ fuel →
      (∀ j, j < k → ∃ c, chars[i + j]? = some c ∧ c ≠ '\\' ∧ c ≠ '(' ∧ c ≠ ')' ∧
        destinationBreak .correct c = false) →
      chars[i + k]? = some ')' →
      bareTargetEndFuel .correct chars fuel i 0 = some (i + k) := by
  intro k
  induction k with
  | zero =>
    intro fuel i _ _ hstop
    cases fuel with
    | zero => rfl
    | succ f =>
      unfold bareTargetEndFuel
      simp only [Nat.add_zero] at hstop
      rw [hstop]; rfl
  | succ k ih =>
    intro fuel i hk hall hstop
    cases fuel with
    | zero => omega
    | succ f =>
      unfold bareTargetEndFuel
      obtain ⟨c, hc, h1, h2, h3, h4⟩ := hall 0 (by omega)
      simp only [Nat.add_zero] at hc
      rw [hc]
      have hih := ih f (i + 1) (by omega) (fun j hj => by
        obtain ⟨c', h1', h2'⟩ := hall (j + 1) (by omega)
        exact ⟨c', by rw [show i + 1 + j = i + (j + 1) by omega]; exact h1', h2'⟩)
        (by rw [show i + 1 + k = i + (k + 1) by omega]; exact hstop)
      rw [show i + (k + 1) = i + 1 + k by omega, ← hih]
      split <;> simp_all

theorem dest_plain (c : Char) (h : isAsciiAlnum c = true ∨ c = ' ') :
    c ≠ '\\' ∧ c ≠ '(' ∧ c ≠ ')' ∧ destinationBreak .correct c = false ∧ isSpaceTabOrEol c = false ∧
      c ≠ '<' := by
  rcases h with h | rfl
  · have := alnum_facts c h
    refine ⟨this.2.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2.2.2.1, ?_,
      this.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, this.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    simp [destinationBreak, EmphasisPolicy.correct, this.2.2.2.2.2.2.2.2.1,
      this.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · decide

theorem bare_destination_ascii_space_proof : BareDestinationAsciiSpace .correct := by
  intro tokens u v hu hv
  obtain ⟨hu0, hua, _⟩ := plain_word_ends u hu
  have hnest : ['[', 'a', ']', '('] ++ u ++ [' '] ++ v ++ [')'] =
      ['[', 'a', ']', '('] ++ (u ++ ([' '] ++ (v ++ [')']))) := by simp
  rw [hnest]
  generalize hR : [linkSpan 0 (u.length + v.length + 6)] = R
  generalize hT : some ((⟨4, u.length + v.length + 5⟩ : Span), u.length + v.length + 5) = T
  generalize hchars : ['[', 'a', ']', '('] ++ (u ++ ([' '] ++ (v ++ [')']))) = chars
  have hlen : chars.length = u.length + v.length + 6 := by rw [← hchars]; simp <;> omega
  have hpre : ∀ k, k < 4 → chars[k]? = (['[', 'a', ']', '('] : List Char)[k]? := by
    intro k hk; rw [← hchars]; exact gB _ _ _ hk
  have hu' : ∀ j, j < u.length → chars[4 + j]? = u[j]? := by
    intro j hj; rw [← hchars]; exact (gA ['[', 'a', ']', '('] _ j).trans (gB _ _ _ hj)
  have hsp : chars[4 + u.length]? = some ' ' := by
    rw [← hchars, show 4 + u.length = 4 + (u.length + 0) by rfl]
    exact (gA ['[', 'a', ']', '('] _ _).trans ((gA u _ 0).trans rfl)
  have hv' : ∀ j, j < v.length → chars[4 + u.length + 1 + j]? = v[j]? := by
    intro j hj
    rw [← hchars, show 4 + u.length + 1 + j = 4 + (u.length + (1 + j)) by omega]
    exact (gA ['[', 'a', ']', '('] _ _).trans ((gA u _ _).trans ((gA [' '] _ _).trans (gB _ _ _ hj)))
  have hrp : chars[u.length + v.length + 5]? = some ')' := by
    rw [← hchars, show u.length + v.length + 5 = 4 + (u.length + (1 + (v.length + 0))) by omega]
    exact (gA ['[', 'a', ']', '('] _ _).trans ((gA u _ _).trans ((gA [' '] _ _).trans
      ((gA v _ 0).trans rfl)))
  have hplain : ∀ j, j < u.length + 1 + v.length → ∃ c, chars[4 + j]? = some c ∧ c ≠ '\\' ∧
      c ≠ '(' ∧ c ≠ ')' ∧ destinationBreak .correct c = false := by
    intro j hj
    by_cases h1 : j < u.length
    · refine ⟨u[j], by rw [hu' j h1, List.getElem?_eq_getElem h1], ?_⟩
      have := dest_plain _ (Or.inl (hu.2 _ (List.getElem_mem h1)))
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
    · by_cases h2 : j = u.length
      · subst h2; refine ⟨' ', hsp, by decide⟩
      · have hj' : j - (u.length + 1) < v.length := by omega
        refine ⟨v[j - (u.length + 1)], ?_, ?_⟩
        · rw [show 4 + j = 4 + u.length + 1 + (j - (u.length + 1)) by omega, hv' _ hj',
            List.getElem?_eq_getElem hj']
        · have := dest_plain _ (Or.inl (hv.2 _ (List.getElem_mem hj')))
          exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
  have hskip : skipWs chars (3 + 1) = 4 := by
    unfold skipWs
    rw [hlen, show u.length + v.length + 6 - (3 + 1) = (u.length + v.length + 1) + 1 by omega]
    unfold skipWsFuel
    rw [show (3 + 1 : Nat) = 4 + 0 by rfl, hu' 0 hu0, List.getElem?_eq_getElem hu0]
    simp [(dest_plain _ (Or.inl hua)).2.2.2.2.1]
  have hlt : linkTarget .correct chars 3 = T := by
    rw [← hT]
    unfold linkTarget
    dsimp only
    rw [hskip, show (4 : Nat) = 4 + 0 by rfl, hu' 0 hu0, List.getElem?_eq_getElem hu0]
    have hnlt : (some (u[0]'hu0) == some '<') = false := by
      simp [(dest_plain _ (Or.inl hua)).2.2.2.2.2]
    rw [hnlt]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bareTarget_walk chars (u.length + 1 + v.length) _ (4 + 0) (by rw [hlen]; omega) hplain
      (by rw [show 4 + 0 + (u.length + 1 + v.length) = u.length + v.length + 5 by omega]; exact hrp)]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · congr 1; omega
    · omega
  refine ⟨?_, hlt⟩
  have hskip2 : skipWs chars (u.length + v.length + 5) = u.length + v.length + 5 := by
    unfold skipWs
    rw [hlen, show u.length + v.length + 6 - (u.length + v.length + 5) = 0 + 1 by omega]
    unfold skipWsFuel
    rw [hrp]; simp [isSpaceTabOrEol]
  have hde : destinationEnd .correct chars (2 + 1) = some (u.length + v.length + 6) := by
    unfold destinationEnd
    rw [show (2 + 1 : Nat) = 3 by rfl, hpre 3 (by omega)]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]
    rw [hlt, ← hT]
    dsimp only
    rw [hskip2]
    simp only [gt_iff_lt, Nat.lt_irrefl, ↓reduceIte, hrp]
    rfl
  unfold scanInlinesWith
  rw [hlen, show u.length + v.length + 6 + 1 = (u.length + v.length + 6) + 1 by rfl,
    scan_open_step tokens chars _ 0 [] [] [] (by simpa using hpre 0 (by omega))]
  rw [show u.length + v.length + 6 = (u.length + v.length + 5) + 1 by omega,
    scan_inert_step tokens chars _ (0 + 1) _ [] [] 'a' (by simpa using hpre 1 (by omega)) (by decide)]
  rw [show u.length + v.length + 5 = (u.length + v.length + 4) + 1 by omega,
    show (0 + 1 + 1 : Nat) = 2 by rfl,
    scan_close_link_step tokens chars _ 2 _ _ [] [] [] (by simpa using hpre 2 (by omega)) rfl hde]
  rw [show u.length + v.length + 4 = (u.length + v.length + 3) + 1 by omega,
    scan_end_step tokens chars _ _ _ _ _ (List.getElem?_eq_none (by omega)), ← hR]
  rfl

end AnthologyParse.Inline
