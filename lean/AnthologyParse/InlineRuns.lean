import AnthologyParse.InlineWalk

namespace AnthologyParse.Inline

def RunOK (chars : List Char) (m : DelimChar) (s e : Nat) : Prop :=
  s < e ∧ (∀ k, s ≤ k → k < e → chars[k]? = some m.toChar) ∧ chars[e]? ≠ some m.toChar ∧
    escapedAt chars s = false ∧
    (0 < s → chars[s - 1]? = some m.toChar → escapedAt chars (s - 1) = true)

def PosOK (chars : List Char) (i : Nat) : Prop :=
  (∀ c, chars[i]? = some c → isAsciiPunct c = true → escapedAt chars i = false) ∧
  (0 < i → ∀ c, chars[i - 1]? = some c → chars[i]? = some c → (c = '*' ∨ c = '_') →
    escapedAt chars (i - 1) = true)

theorem backslashesBefore_succ (chars : List Char) (j : Nat) :
    backslashesBeforeFuel chars (j + 1) (j + 1) =
      if chars[j]? == some '\\' then backslashesBeforeFuel chars j j + 1 else 0 := rfl

theorem escapedAt_zero (chars : List Char) : escapedAt chars 0 = false := rfl

theorem escapedAt_of_prev (chars : List Char) (j : Nat) (hj : 0 < j)
    (h : chars[j - 1]? ≠ some '\\') : escapedAt chars j = false := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  unfold escapedAt
  rw [backslashesBefore_succ]
  simp only [Nat.add_sub_cancel] at h
  simp [h]

theorem escapedAt_succ_bs (chars : List Char) (j : Nat) (h : chars[j]? = some '\\') :
    escapedAt chars (j + 1) = !escapedAt chars j := by
  unfold escapedAt
  rw [backslashesBefore_succ, h]
  simp only [beq_self_eq_true, ↓reduceIte]
  cases Nat.mod_two_eq_zero_or_one (backslashesBeforeFuel chars j j) with
  | inl h0 => simp [h0, Nat.add_mod]
  | inr h1 => simp [h1, Nat.add_mod]

theorem posOK_zero (chars : List Char) : PosOK chars 0 :=
  ⟨fun _ _ _ => escapedAt_zero chars, fun h => absurd h (Nat.lt_irrefl 0)⟩

theorem posOK_of_last (chars : List Char) (n : Nat) (hn : 0 < n) (ch : Char)
    (hlast : chars[n - 1]? = some ch) (hbs : ch ≠ '\\')
    (hrun : ch = '*' ∨ ch = '_' → chars[n]? ≠ some ch) : PosOK chars n := by
  refine ⟨fun _ _ _ => escapedAt_of_prev chars n hn (by rw [hlast]; intro h; injection h with h; exact hbs h), ?_⟩
  intro _ c hc1 hc2 hcd
  rw [hlast] at hc1; injection hc1 with hc1; subst hc1
  exact absurd hc2 (hrun hcd)

theorem bs_punct : isAsciiPunct '\\' = true := by decide

theorem posOK_escape2 (chars : List Char) (i : Nat) (hpos : PosOK chars i)
    (hc : chars[i]? = some '\\') (c' : Char) (hn : chars[i + 1]? = some c')
    (hp : isAsciiPunct c' = true) : PosOK chars (i + 2) := by
  have hi : escapedAt chars i = false := hpos.1 '\\' hc bs_punct
  have hi1 : escapedAt chars (i + 1) = true := by rw [escapedAt_succ_bs chars i hc, hi]; rfl
  refine ⟨?_, ?_⟩
  · intro c hc2 _
    by_cases hb : c' = '\\'
    · subst hb
      rw [show i + 2 = (i + 1) + 1 by omega, escapedAt_succ_bs chars (i + 1) hn, hi1]; rfl
    · exact escapedAt_of_prev chars (i + 2) (by omega) (by
        rw [show i + 2 - 1 = i + 1 by omega, hn]; intro h; injection h with h; exact hb h)
  · intro _ c hc1 _ _
    rw [show i + 2 - 1 = i + 1 by omega] at hc1 ⊢
    exact hi1

theorem posOK_escape1 (chars : List Char) (i : Nat)
    (hc : chars[i]? = some '\\') (hnp : ∀ c', chars[i + 1]? = some c' → isAsciiPunct c' = false) :
    PosOK chars (i + 1) := by
  refine ⟨fun c hc' hp => (by rw [hnp c hc'] at hp; cases hp), ?_⟩
  intro _ c hc1 _ hcd
  rw [show i + 1 - 1 = i by omega, hc] at hc1
  injection hc1 with hc1; subst hc1
  rcases hcd with h | h <;> cases h

theorem runLen_spec (chars : List Char) (i : Nat) (c : Char) :
    ∀ j, j < runLen chars i c → chars[i + j]? = some c := by
  unfold runLen
  generalize chars.length - i = fuel
  induction fuel generalizing i with
  | zero => intro j hj; simp [runLenFuel] at hj
  | succ f ih =>
    intro j hj
    unfold runLenFuel at hj
    cases h : chars[i]? with
    | none => simp [h] at hj
    | some x =>
      simp only [h] at hj
      by_cases hx : x = c
      · subst hx
        simp only [beq_self_eq_true, ↓reduceIte] at hj
        cases j with
        | zero => simpa using h
        | succ j =>
          have := ih (i + 1) j (by omega)
          rw [show i + (j + 1) = i + 1 + j by omega]; exact this
      · simp [beq_eq_false_iff_ne.mpr hx] at hj

theorem runStart_eq (chars : List Char) (m : DelimChar) (s e k : Nat) (hr : RunOK chars m s e)
    (hsk : s ≤ k) (hke : k < e) (hm : m.toChar ≠ '\\') : runStart chars m.toChar k = s := by
  unfold runStart
  have key : ∀ n f, n ≤ f → s + n < e + 1 → runStartFuel chars m.toChar f (s + n) = s := by
    intro n
    induction n with
    | zero =>
      intro f _ _
      simp only [Nat.add_zero]
      cases f with
      | zero => rfl
      | succ f =>
        cases s with
        | zero => rfl
        | succ s' =>
          unfold runStartFuel
          by_cases hc : chars[s']? = some m.toChar
          · have := hr.2.2.2.2 (by omega) (by simpa using hc)
            simp only [Nat.add_sub_cancel] at this
            simp [hc, this]
          · simp [hc]
    | succ n ih =>
      intro f hf hlt
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      rw [show s + (n + 1) = (s + n) + 1 by omega]
      unfold runStartFuel
      have hc : chars[s + n]? = some m.toChar := hr.2.1 (s + n) (by omega) (by omega)
      have hne : escapedAt chars (s + n) = false := by
        cases n with
        | zero => simpa using hr.2.2.2.1
        | succ n' =>
          apply escapedAt_of_prev chars _ (by omega)
          rw [show s + (n' + 1) - 1 = s + n' by omega, hr.2.1 (s + n') (by omega) (by omega)]
          intro h; injection h with h; exact hm h
      simp only [hc, beq_self_eq_true, hne, Bool.not_false, Bool.and_self, ↓reduceIte]
      exact ih f' (by omega) (by omega)
  have := key (k - s) k (by omega) (by omega)
  rwa [show s + (k - s) = k by omega] at this

theorem runEnd_eq (chars : List Char) (m : DelimChar) (s e k : Nat) (hr : RunOK chars m s e)
    (hsk : s ≤ k) (hke : k < e) : runEnd chars m.toChar k = e := by
  unfold runEnd
  rw [runLen_eq chars m.toChar k (e - k) (fun j hj => hr.2.1 (k + j) (by omega) (by omega))
    (by rw [show k + (e - k) = e by omega]; exact hr.2.2.1)]
  omega

theorem delim_ne_bs (m : DelimChar) (hm : m = .star ∨ m = .underscore) : m.toChar ≠ '\\' := by
  rcases hm with rfl | rfl <;> decide


theorem findOpenerIdx_matches (stack : List DelimRun) (closer : DelimRun) :
    ∀ k idx, findOpenerIdx .correct stack closer k = some idx →
      idx < k ∧ ∃ op, stack[idx]? = some op ∧ openerMatches .correct op closer = true := by
  intro k
  unfold findOpenerIdx
  simp only [EmphasisPolicy.correct, ↓reduceIte]
  induction k with
  | zero => intro idx h; simp [findNearestOpenerIdx] at h
  | succ k ih =>
    intro idx h
    unfold findNearestOpenerIdx at h
    cases hd : stack[k]? with
    | none =>
      simp only [hd] at h
      have := ih idx h; exact ⟨by omega, this.2⟩
    | some d =>
      simp only [hd] at h
      split at h
      · next hm => injection h with h; subst h; exact ⟨by omega, d, hd, hm⟩
      · have := ih idx h; exact ⟨by omega, this.2⟩

def tailHit (l : InlineSpan) (k : Nat) : Prop := l.content.stop ≤ k ∧ k < l.span.stop

def DelimGood (chars : List Char) (links : List InlineSpan) (hi : Nat) (d : DelimRun) : Prop :=
  (∃ s e, RunOK chars d.ch s e ∧ s ≤ d.start ∧ d.start + d.len ≤ e ∧ e - s = d.origLen ∧
    d.canOpen = canOpenWith .correct d.ch (charBefore chars s) chars[e]? ∧
    d.canClose = canCloseWith .correct d.ch (charBefore chars s) chars[e]?) ∧
  0 < d.len ∧ d.start + d.len ≤ hi ∧ (d.ch = .star ∨ d.ch = .underscore) ∧
  (∀ l ∈ links, l.kind = .link → ∀ k, d.start ≤ k → k < d.start + d.len → ¬ tailHit l k)

def EmphFacts (chars : List Char) (x : InlineSpan) : Prop :=
  ∃ m s e s' e', x.marker = some m ∧ (m = .star ∨ m = .underscore) ∧
    RunOK chars m s e ∧ RunOK chars m s' e' ∧
    s ≤ x.span.start ∧ x.span.start < x.content.start ∧ x.content.start ≤ e ∧
    s' ≤ x.content.stop ∧ x.content.stop < x.span.stop ∧ x.span.stop ≤ e' ∧
    canOpenWith .correct m (charBefore chars s) chars[e]? = true ∧
    canCloseWith .correct m (charBefore chars s') chars[e']? = true ∧
    (!(canCloseWith .correct m (charBefore chars s) chars[e]? ||
        canOpenWith .correct m (charBefore chars s') chars[e']?) ||
      ((e - s) + (e' - s')) % 3 != 0 || ((e - s) % 3 == 0 && (e' - s') % 3 == 0)) = true

def EmphGood (chars : List Char) (links : List InlineSpan) (hi : Nat) (x : InlineSpan) : Prop :=
  x.span.stop ≤ hi ∧
  (isEmphasisKind x.kind = true →
    EmphFacts chars x ∧ (∀ k, delimByte x k → k < hi) ∧
    (∀ l ∈ links, l.kind = .link → ∀ k, delimByte x k → ¬ tailHit l k))

theorem processEmphasisFuel_good (chars : List Char) (links : List InlineSpan) (hi : Nat) :
    ∀ fuel stack idx acc,
      (∀ d ∈ stack, DelimGood chars links hi d) →
      (∀ x ∈ acc, EmphGood chars links hi x) →
      ∀ x ∈ (processEmphasisFuel .correct fuel stack idx acc).2, EmphGood chars links hi x := by
  intro fuel
  induction fuel with
  | zero =>
    intro stack idx acc _ hacc x hx
    simp [processEmphasisFuel] at hx
    exact hacc x hx
  | succ f ih =>
    intro stack idx acc hst hacc x hx
    unfold processEmphasisFuel at hx
    cases hc : stack[idx]? with
    | none => simp [hc] at hx; exact hacc x hx
    | some closer =>
      simp only [hc] at hx
      split at hx
      · next hcl =>
        cases hf : findOpenerIdx .correct stack closer idx with
        | none => simp only [hf] at hx; exact ih stack (idx + 1) acc hst hacc x hx
        | some openIdx =>
          simp only [hf] at hx
          cases ho : stack[openIdx]? with
          | none => simp only [ho] at hx; exact ih stack (idx + 1) acc hst hacc x hx
          | some opener =>
            simp only [ho] at hx
            obtain ⟨_, op', hop', hmatch⟩ := findOpenerIdx_matches stack closer idx openIdx hf
            rw [ho] at hop'; injection hop' with hop'; subst hop'
            have hopG := hst opener (List.mem_of_getElem? ho)
            have hclG := hst closer (List.mem_of_getElem? hc)
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcl
            unfold openerMatches at hmatch
            simp only [EmphasisPolicy.correct, Bool.not_true, Bool.and_eq_true,
              Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, Bool.false_or] at hmatch
            obtain ⟨⟨⟨⟨hopOpen, _⟩, hchEq⟩, hopLen⟩, hro3⟩ := hmatch
            obtain ⟨⟨s, e, hr, hs, he, horig, hco, hcc⟩, hlenPos, hhi, hch, hnt⟩ := hopG
            obtain ⟨⟨s', e', hr', hs', he', horig', hco', hcc'⟩, hlenPos', hhi', _, hnt'⟩ := hclG
            have hdrop : EmphasisPolicy.correct.dropInnerDelims = true := rfl
            have hexact : EmphasisPolicy.correct.exactCloseStop = true := rfl
            simp only [hdrop, hexact, ↓reduceIte, List.append_nil] at hx
            generalize huse : (if (EmphasisPolicy.correct.preferStrong && decide (opener.len ≥ 2) &&
              decide (closer.len ≥ 2)) = true then 2 else 1) = use at hx
            have huseB : (use = 1 ∨ use = 2) ∧ use ≤ opener.len ∧ use ≤ closer.len := by
              rw [← huse]
              split
              · next ht =>
                simp only [EmphasisPolicy.correct, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at ht
                exact ⟨Or.inr rfl, ht.1, ht.2⟩
              · exact ⟨Or.inl rfl, by omega, by omega⟩
            apply ih _ _ _ _ _ x hx
            · intro d hd
              simp only [List.mem_append] at hd
              rcases hd with ((h1 | h2) | h3) | h4
              · exact hst d (List.mem_of_mem_take h1)
              · by_cases hgt : opener.len > use
                · simp only [hgt, ↓reduceIte, List.mem_singleton] at h2
                  subst h2
                  refine ⟨⟨s, e, hr, hs, by dsimp only; omega, horig, hco, hcc⟩, by dsimp only; omega,
                    by dsimp only; omega, hch, ?_⟩
                  intro l hl hlk k hk1 hk2
                  exact hnt l hl hlk k hk1 (by dsimp only at hk2; omega)
                · simp [hgt] at h2
              · by_cases hgt : closer.len > use
                · simp only [hgt, ↓reduceIte, List.mem_singleton] at h3
                  subst h3
                  refine ⟨⟨s', e', hr', by dsimp only; omega,
                    by dsimp only; omega, horig', hco', hcc'⟩, by dsimp only; omega,
                    by dsimp only; omega, by rw [← hchEq]; exact hch, ?_⟩
                  intro l hl hlk k hk1 hk2
                  exact hnt' l hl hlk k (by dsimp only at hk1; omega) (by dsimp only at hk1 hk2; omega)
                · simp [hgt] at h3
              · exact hst d (List.mem_of_mem_drop h4)
            · intro y hy
              simp only [List.mem_cons] at hy
              rcases hy with rfl | hy
              · refine ⟨by dsimp only; omega, fun _ => ⟨?_, ?_, ?_⟩⟩
                · rw [← hchEq] at hr' hco' hcc'
                  refine ⟨opener.ch, s, e, s', e', rfl, hch, hr, hr', by dsimp only; omega,
                    by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
                    by dsimp only; omega, by dsimp only; omega, by rw [← hco]; exact hopOpen,
                    by rw [← hcc']; exact hcl.1, ?_⟩
                  rw [← hcc, ← hco', horig, horig']
                  unfold ruleOfThreeAllowsWith at hro3
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at hro3
                  revert hro3
                  cases opener.canClose <;> cases closer.canOpen <;> simp
                · intro k hk
                  unfold delimByte at hk
                  dsimp only at hk
                  omega
                · intro l hl hlk k hk
                  unfold delimByte at hk
                  dsimp only at hk
                  rcases hk with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
                  · exact hnt l hl hlk k (by omega) (by omega)
                  · exact hnt' l hl hlk k (by omega) (by omega)
              · exact hacc y hy
      · exact ih stack (idx + 1) acc hst hacc x hx


theorem findCodeCloseFuel_last (chars : List Char) (openLen fuel i close : Nat)
    (h : findCodeCloseFuel chars openLen fuel i = some close) :
    chars[close]? = some '`' ∧ runLen chars close '`' = openLen := by
  induction fuel generalizing i with
  | zero => cases h
  | succ f ih =>
    unfold findCodeCloseFuel at h
    cases hc : chars[i]? with
    | none => simp [hc] at h
    | some c =>
      simp only [hc] at h
      split at h
      · next heq =>
        split at h
        · next hlen =>
          injection h with h; subst h
          exact ⟨by rw [hc, beq_iff_eq.mp heq], beq_iff_eq.mp hlen⟩
        · exact ih _ h
      · exact ih _ h

theorem findDisplayMathCloseFuel_last (chars : List Char) (fuel i close : Nat)
    (h : findDisplayMathCloseFuel chars fuel i = some close) : chars[close + 1]? = some '$' := by
  induction fuel generalizing i with
  | zero => cases h
  | succ f ih =>
    unfold findDisplayMathCloseFuel at h
    cases hc : chars[i]? with
    | none => simp [hc] at h
    | some c =>
      simp only [hc] at h
      split at h
      · cases h
      · exact ih _ h
      · split at h
        · next hnext => injection h with h; subst h; exact beq_iff_eq.mp hnext
        · exact ih _ h
      · exact ih _ h

theorem findInlineMathCloseFuel_last (chars : List Char) (fuel i close : Nat)
    (h : findInlineMathCloseFuel chars fuel i = some close) : chars[close]? = some '$' := by
  induction fuel generalizing i with
  | zero => cases h
  | succ f ih =>
    unfold findInlineMathCloseFuel at h
    split at h
    · cases h
    · exact ih _ h
    · next heq =>
      dsimp only at h
      repeat' (first | (injection h with h; subst h; exact heq) | exact ih _ h | split at h)
    · exact ih _ h


theorem autolinkBodyEndFuel_last (chars : List Char) (fuel i stop : Nat)
    (h : autolinkBodyEndFuel chars fuel i = some stop) : chars[stop - 1]? = some '>' := by
  induction fuel generalizing i with
  | zero => cases h
  | succ f ih =>
    unfold autolinkBodyEndFuel at h
    split at h
    · cases h
    · next heq => injection h with h; subst h; rw [Nat.add_sub_cancel]; exact heq
    · split at h
      · cases h
      · exact ih _ h


theorem autolinkEnd_last (chars : List Char) (i stop : Nat)
    (h : autolinkEnd chars i = some stop) : chars[stop - 1]? = some '>' := by
  unfold autolinkEnd at h
  cases hc : chars[i + 1]? with
  | none => simp [hc] at h
  | some c =>
    simp only [hc] at h
    split at h
    · cases h
    · split at h
      · exact autolinkBodyEndFuel_last chars _ _ stop h
      · cases h

theorem emailDomainEndFuel_last (chars : List Char) (fuel j stop : Nat)
    (h : emailDomainEndFuel chars fuel j = some stop) : chars[stop - 1]? = some '>' := by
  induction fuel generalizing j with
  | zero => cases h
  | succ f ih =>
    unfold emailDomainEndFuel at h
    dsimp only at h
    split at h
    · split at h
      · next heq => injection h with h; subst h; rw [Nat.add_sub_cancel]; exact heq
      · exact ih _ h
      · cases h
    · cases h

theorem emailAutolinkEnd_last (chars : List Char) (i stop : Nat)
    (h : emailAutolinkEnd chars i = some stop) : chars[stop - 1]? = some '>' := by
  unfold emailAutolinkEnd at h
  dsimp only at h
  split at h
  · exact emailDomainEndFuel_last chars _ _ stop h
  · cases h

theorem startsWithAt_get (chars : List Char) :
    ∀ (cs : List Char) (i k : Nat), startsWithAt chars i cs = true → k < cs.length →
      chars[i + k]? = cs[k]? := by
  intro cs
  induction cs with
  | nil => intro i k _ hk; simp at hk
  | cons c cs ih =>
    intro i k h hk
    simp only [startsWithAt, Bool.and_eq_true, beq_iff_eq] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      have := ih (i + 1) k h.2 (by simp at hk; omega)
      rw [show i + (k + 1) = i + 1 + k by omega, this]; rfl

theorem findSeqFuel_last (chars : List Char) (seq : List Char) (hs : seq ≠ []) :
    ∀ fuel i stop, findSeqFuel chars seq fuel i = some stop →
      chars[stop - 1]? = seq[seq.length - 1]? := by
  intro fuel
  induction fuel with
  | zero => intro i stop h; cases h
  | succ f ih =>
    intro i stop h
    unfold findSeqFuel at h
    split at h
    · split at h
      · next hst =>
        injection h with h; subst h
        have hl : 0 < seq.length := List.length_pos_iff.mpr hs
        rw [show i + seq.length - 1 = i + (seq.length - 1) by omega]
        exact startsWithAt_get chars seq i _ hst (by omega)
      · exact ih _ _ h
    · cases h

theorem findSeq_last (chars seq : List Char) (hs : seq ≠ []) (i stop : Nat)
    (h : findSeq chars seq i = some stop) : chars[stop - 1]? = seq[seq.length - 1]? :=
  findSeqFuel_last chars seq hs _ i stop h

theorem htmlOpenTagLoopFuel_last (chars : List Char) (fuel j stop : Nat)
    (h : htmlOpenTagLoopFuel chars fuel j = some stop) : chars[stop - 1]? = some '>' := by
  induction fuel generalizing j with
  | zero => cases h
  | succ f ih =>
    unfold htmlOpenTagLoopFuel at h
    dsimp only at h
    split at h
    · next hgt => injection h with h; subst h; rw [Nat.add_sub_cancel]; exact beq_iff_eq.mp hgt
    · split at h
      · next hsl =>
        injection h with h; subst h
        rw [show skipWs chars j + 2 - 1 = skipWs chars j + 1 by omega]
        exact startsWithAt_get chars ['/', '>'] _ 1 hsl (by simp)
      · split at h
        · cases h
        · split at h
          · cases h
          · exact ih _ h

theorem htmlEnd_last (chars : List Char) (i stop : Nat)
    (h : htmlEnd chars i = some stop) : chars[stop - 1]? = some '>' := by
  unfold htmlEnd at h
  split at h
  · split at h
    · next hm => injection h with h; subst h
                 exact startsWithAt_get chars ['<', '!', '-', '-', '>'] i 4 hm (by simp)
    · split at h
      · next hm => injection h with h; subst h
                   exact startsWithAt_get chars ['<', '!', '-', '-', '-', '>'] i 5 hm (by simp)
      · exact findSeq_last chars ['-', '-', '>'] (by simp) _ stop h
  · split at h
    · exact findSeq_last chars [']', ']', '>'] (by simp) _ stop h
    · split at h
      · cases hc : chars[i + 2]? with
        | none => simp [hc] at h
        | some c =>
          simp only [hc] at h
          split at h
          · exact findSeq_last chars ['>'] (by simp) _ stop h
          · cases h
      · split at h
        · exact findSeq_last chars ['?', '>'] (by simp) _ stop h
        · split at h
          · cases ht : tagNameEnd chars (i + 2) with
            | none => simp [ht] at h
            | some tn =>
              simp only [ht] at h
              split at h
              · next hgt => injection h with h; subst h; rw [Nat.add_sub_cancel]; exact beq_iff_eq.mp hgt
              · cases h
          · cases ht : tagNameEnd chars (i + 1) with
            | none => simp [ht] at h
            | some j =>
              simp only [ht] at h
              exact htmlOpenTagLoopFuel_last chars _ j stop h

theorem destinationEnd_last (chars : List Char) (paren stop : Nat)
    (h : destinationEnd .correct chars paren = some stop) : chars[stop - 1]? = some ')' := by
  unfold destinationEnd at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · next hcl => injection h with h; subst h; rw [Nat.add_sub_cancel]; exact beq_iff_eq.mp hcl
        · cases h
      · cases h

theorem findTokenCloseFuel_last (chars : List Char) (fuel i close : Nat)
    (h : findTokenCloseFuel chars fuel i = some close) : chars[close]? = some ')' := by
  induction fuel generalizing i with
  | zero => cases h
  | succ f ih =>
    unfold findTokenCloseFuel at h
    split at h
    · cases h
    · next heq => injection h with h; subst h; exact heq
    · cases h
    · exact ih _ h


theorem wordEndFuel_spec (chars : List Char) :
    ∀ fuel i, (∀ k, i ≤ k → k < wordEndFuel chars fuel i → ∃ c, chars[k]? = some c ∧ isTagChar c = true) ∧
      (chars.length - i ≤ fuel → ∀ c, chars[wordEndFuel chars fuel i]? = some c → isTagChar c = false) ∧
      i ≤ wordEndFuel chars fuel i := by
  intro fuel
  induction fuel with
  | zero =>
    intro i
    refine ⟨fun k h1 h2 => by simp [wordEndFuel] at h2; omega, ?_, by simp [wordEndFuel]⟩
    intro h c hc
    simp only [wordEndFuel] at hc
    have := (List.getElem?_eq_some_iff.mp hc).1
    omega
  | succ f ih =>
    intro i
    unfold wordEndFuel
    cases hc : chars[i]? with
    | none =>
      simp only
      refine ⟨fun k h1 h2 => by omega, fun _ c h => by simp [hc] at h, Nat.le_refl _⟩
    | some c =>
      dsimp only
      split
      · next ht =>
        obtain ⟨h1, h2, h3⟩ := ih (i + 1)
        refine ⟨?_, fun hf => h2 (by omega), by omega⟩
        intro k hk1 hk2
        by_cases hk : k = i
        · subst hk; exact ⟨c, hc, ht⟩
        · exact h1 k (by omega) hk2
      · next ht =>
        refine ⟨fun k h1 h2 => by omega, fun _ c' h => ?_, Nat.le_refl _⟩
        rw [hc] at h; injection h with h; subst h; simpa using ht

theorem trimTrailing_spec (chars : List Char) (start : Nat) :
    ∀ fuel stop, start ≤ stop → stop - start ≤ fuel →
      start ≤ trimTrailingUnderscoresFuel chars start fuel stop ∧
      trimTrailingUnderscoresFuel chars start fuel stop ≤ stop ∧
      (∀ k, trimTrailingUnderscoresFuel chars start fuel stop ≤ k → k < stop → chars[k]? = some '_') ∧
      (start < trimTrailingUnderscoresFuel chars start fuel stop →
        chars[trimTrailingUnderscoresFuel chars start fuel stop - 1]? ≠ some '_') := by
  intro fuel
  induction fuel with
  | zero =>
    intro stop h1 h2
    have : stop = start := by omega
    subst this
    simp [trimTrailingUnderscoresFuel]
    intro k h1 h2; omega
  | succ f ih =>
    intro stop h1 h2
    unfold trimTrailingUnderscoresFuel
    split
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      obtain ⟨a, b, c, d⟩ := ih (stop - 1) (by omega) (by omega)
      refine ⟨a, by omega, ?_, d⟩
      intro k hk1 hk2
      by_cases hk : k = stop - 1
      · subst hk; exact hcond.2
      · exact c k hk1 (by omega)
    · next hcond =>
      refine ⟨h1, Nat.le_refl _, fun k h1 h2 => by omega, fun hlt => ?_⟩
      intro heq
      apply hcond
      simp [heq]; omega

theorem tagChar_facts (c : Char) (h : isTagChar c = true) :
    c ≠ '\\' ∧ c ≠ '*' ∧ c ≠ '[' ∧ c ≠ ']' ∧ c ≠ '`' ∧ c ≠ '$' ∧ c ≠ '<' ∧ c ≠ '!' ∧ c ≠ '#' ∧
      c ≠ '@' := by
  unfold isTagChar at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  have hne : ∀ d : Char, d.toNat < 128 → ¬ isAsciiAlnum d = true → d ≠ '_' → d ≠ '-' → d ≠ '/' →
      c ≠ d := by
    intro d hd hna h1 h2 h3 heq
    subst heq
    rcases h with (((h | h) | h) | h) | ⟨h, _⟩
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact hna h
    · omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact hne _ (by decide) (by decide) (by decide) (by decide) (by decide)

def SInv (chars : List Char) (i : Nat) (D : List DelimRun) (out : List InlineSpan) : Prop :=
  PosOK chars i ∧ (∀ d ∈ D, DelimGood chars out i d) ∧ (∀ x ∈ out, EmphGood chars out i x)

theorem delimGood_mono (chars : List Char) (links links' : List InlineSpan) (hi hi' : Nat)
    (d : DelimRun) (h : DelimGood chars links hi d) (hle : hi ≤ hi')
    (hl : ∀ l ∈ links', l.kind = .link → l ∈ links) : DelimGood chars links' hi' d :=
  ⟨h.1, h.2.1, by have := h.2.2.1; omega, h.2.2.2.1,
    fun l hl' hk => h.2.2.2.2 l (hl l hl' hk) hk⟩

theorem emphGood_mono (chars : List Char) (links links' : List InlineSpan) (hi hi' : Nat)
    (x : InlineSpan) (h : EmphGood chars links hi x) (hle : hi ≤ hi')
    (hl : ∀ l ∈ links', l.kind = .link → l ∈ links) : EmphGood chars links' hi' x :=
  ⟨by have := h.1; omega, fun he => ⟨(h.2 he).1, fun k hk => by have := (h.2 he).2.1 k hk; omega,
    fun l hl' hk => (h.2 he).2.2 l (hl l hl' hk) hk⟩⟩

theorem sinv_skip (chars : List Char) (i next : Nat) (D : List DelimRun) (out : List InlineSpan)
    (h : SInv chars i D out) (hle : i ≤ next) (hpos : PosOK chars next) : SInv chars next D out :=
  ⟨hpos, fun d hd => delimGood_mono chars out out i next d (h.2.1 d hd) hle (fun _ hl _ => hl),
    fun x hx => emphGood_mono chars out out i next x (h.2.2 x hx) hle (fun _ hl _ => hl)⟩

theorem sinv_item (chars : List Char) (i next : Nat) (D : List DelimRun) (out : List InlineSpan)
    (item : InlineSpan) (h : SInv chars i D out) (hle : i ≤ next) (hpos : PosOK chars next)
    (hstop : item.span.stop ≤ next) (hk : isEmphasisKind item.kind = false) (hl : item.kind ≠ .link) :
    SInv chars next D (item :: out) := by
  have hlinks : ∀ l ∈ item :: out, l.kind = .link → l ∈ out := by
    intro l hl' hk'
    simp only [List.mem_cons] at hl'
    rcases hl' with rfl | hl'
    · exact absurd hk' hl
    · exact hl'
  refine ⟨hpos, fun d hd => delimGood_mono chars out _ i next d (h.2.1 d hd) hle hlinks, ?_⟩
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact ⟨hstop, fun he => by rw [hk] at he; cases he⟩
  · exact emphGood_mono chars out _ i next x (h.2.2 x hx) hle hlinks

theorem posOK_skip (chars : List Char) (i : Nat) (c : Char) (hc : chars[i]? = some c)
    (h1 : c ≠ '\\') (h2 : c ≠ '*') (h3 : c ≠ '_') : PosOK chars (i + 1) :=
  posOK_of_last chars (i + 1) (by omega) c (by simpa using hc) h1
    (by rintro (rfl | rfl) <;> contradiction)

theorem posOK_after (chars : List Char) (n : Nat) (hn : 0 < n) (ch : Char)
    (hlast : chars[n - 1]? = some ch) (h1 : ch ≠ '\\') (h2 : ch ≠ '*') (h3 : ch ≠ '_') :
    PosOK chars n :=
  posOK_of_last chars n hn ch hlast h1 (by rintro (rfl | rfl) <;> contradiction)


theorem processEmphasisFuel_kind :
    ∀ fuel stack idx acc, ∀ x ∈ (processEmphasisFuel .correct fuel stack idx acc).2,
      x ∈ acc ∨ isEmphasisKind x.kind = true := by
  intro fuel
  induction fuel with
  | zero => intro stack idx acc x hx; simp [processEmphasisFuel] at hx; exact Or.inl hx
  | succ f ih =>
    intro stack idx acc x hx
    unfold processEmphasisFuel at hx
    cases hc : stack[idx]? with
    | none => simp [hc] at hx; exact Or.inl hx
    | some closer =>
      simp only [hc] at hx
      split at hx
      · cases hf : findOpenerIdx .correct stack closer idx with
        | none => simp only [hf] at hx; exact ih _ _ _ x hx
        | some openIdx =>
          simp only [hf] at hx
          cases ho : stack[openIdx]? with
          | none => simp only [ho] at hx; exact ih _ _ _ x hx
          | some opener =>
            simp only [ho] at hx
            rcases ih _ _ _ x hx with h | h
            · simp only [List.mem_cons] at h
              rcases h with rfl | h
              · right; dsimp only; split <;> rfl
              · exact Or.inl h
            · exact Or.inr h
      · exact ih _ _ _ x hx

theorem labelEmph_kind (D : List DelimRun) :
    ∀ x ∈ (processEmphasisWith .correct D).2, isEmphasisKind x.kind = true := by
  intro x hx
  rcases processEmphasisFuel_kind _ D 0 [] x hx with h | h
  · cases h
  · exact h

theorem sinv_link (chars : List Char) (i e : Nat) (D : List DelimRun) (out : List InlineSpan)
    (k ls bi : Nat) (h : SInv chars i D out) (hie : i < e) (hlast : chars[e - 1]? = some ')') :
    SInv chars e (D.take k)
      ((processEmphasisWith .correct (D.drop k)).2 ++
        ({ kind := .link, span := ⟨ls, e⟩, content := ⟨bi, i⟩, marker := none } :: out)) := by
  let l : InlineSpan := { kind := .link, span := ⟨ls, e⟩, content := ⟨bi, i⟩, marker := none }
  have hpe : ∀ x ∈ (processEmphasisWith .correct (D.drop k)).2, EmphGood chars out i x := by
    intro x hx
    apply processEmphasisFuel_good chars out i _ (D.drop k) 0 []
      (fun d hd => h.2.1 d (List.mem_of_mem_drop hd)) (by simp) x hx
  have hlinks : ∀ y ∈ (processEmphasisWith .correct (D.drop k)).2 ++ l :: out, y.kind = .link →
      y = l ∨ y ∈ out := by
    intro y hy hk
    simp only [List.mem_append, List.mem_cons] at hy
    rcases hy with hy | rfl | hy
    · have := labelEmph_kind _ y hy; rw [hk] at this; cases this
    · exact Or.inl rfl
    · exact Or.inr hy
  refine ⟨posOK_after chars e (by omega) ')' hlast (by decide) (by decide) (by decide), ?_, ?_⟩
  · intro d hd
    have hg := h.2.1 d (List.mem_of_mem_take hd)
    refine ⟨hg.1, hg.2.1, by have := hg.2.2.1; omega, hg.2.2.2.1, ?_⟩
    intro y hy hk j hj1 hj2
    rcases hlinks y hy hk with rfl | hy
    · intro ht; have := hg.2.2.1; change i ≤ j ∧ j < e at ht; omega
    · exact hg.2.2.2.2 y hy hk j hj1 hj2
  · intro x hx
    have hfix : ∀ x, EmphGood chars out i x → EmphGood chars
        ((processEmphasisWith .correct (D.drop k)).2 ++ l :: out) e x := by
      intro x hg
      refine ⟨by have := hg.1; omega, fun he => ⟨(hg.2 he).1, fun j hj => by
        have := (hg.2 he).2.1 j hj; omega, ?_⟩⟩
      intro y hy hk j hj
      rcases hlinks y hy hk with rfl | hy
      · intro ht; have := (hg.2 he).2.1 j hj; change i ≤ j ∧ j < e at ht; omega
      · exact (hg.2 he).2.2 y hy hk j hj
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact hfix x (hpe x hx)
    · exact ⟨Nat.le_refl _, fun he => by cases he⟩
    · exact hfix x (h.2.2 x hx)

theorem sinv_delim (chars : List Char) (i : Nat) (D : List DelimRun) (out : List InlineSpan)
    (c : Char) (dch : DelimChar) (hc : chars[i]? = some c) (hdch : (dch = .star ∨ dch = .underscore) ∧ dch.toChar = c)
    (h : SInv chars i D out) :
    let len := runLen chars i c
    let nb := runNeighbours .correct chars i len
    let co := canOpenWith .correct dch nb.1 nb.2
    let cc := canCloseWith .correct dch nb.1 nb.2
    SInv chars (i + len)
      (if co || cc then
        D ++ [{ ch := dch, start := i, len := len, origLen := len, canOpen := co, canClose := cc }]
       else D) out := by
  intro len nb co cc
  obtain ⟨hpos, hle, hne⟩ := runLen_bounds chars i c hc
  have hspec := runLen_spec chars i c
  have hcp : isAsciiPunct c = true := by rcases hdch with ⟨rfl | rfl, rfl⟩ <;> decide
  have hcbs : c ≠ '\\' := by rcases hdch with ⟨rfl | rfl, rfl⟩ <;> decide
  have hposN : PosOK chars (i + len) :=
    posOK_of_last chars (i + len) (by omega) c
      (by rw [show i + len - 1 = i + (len - 1) by omega]; exact hspec _ (by omega)) hcbs
      (fun _ => hne)
  have hbase := sinv_skip chars i (i + len) D out h (by omega) hposN
  refine ⟨hposN, ?_, hbase.2.2⟩
  intro d hd
  rcases mem_ite_append_singleton' hd with hd | rfl
  · exact hbase.2.1 d hd
  · refine ⟨⟨i, i + len, ⟨by omega, ?_, ?_, ?_, ?_⟩, Nat.le_refl _, Nat.le_refl _, by simp, ?_, ?_⟩,
      by dsimp only; omega, Nat.le_refl _, hdch.1, ?_⟩
    · intro k hk1 hk2; rw [hdch.2, show k = i + (k - i) by omega]; exact hspec _ (by omega)
    · rw [hdch.2]; exact hne
    · exact h.1.1 c hc hcp
    · intro hi hprev
      rw [hdch.2] at hprev
      exact h.1.2 hi c hprev hc (by rcases hdch with ⟨rfl | rfl, rfl⟩ <;> decide)
    · rfl
    · rfl
    · intro l hl hk k hk1 _ ht
      have := (h.2.2 l hl).1
      unfold tailHit at ht
      dsimp only at hk1
      omega


theorem tagStop_posOK (chars : List Char) (i : Nat) (closes : Bool) (hi : i < chars.length)
    (hgt : i + 1 < (if closes = true then trailingUnderscoreStart chars (i + 1) (wordEnd chars (i + 1))
      else wordEnd chars (i + 1))) :
    PosOK chars (if closes = true then trailingUnderscoreStart chars (i + 1) (wordEnd chars (i + 1))
      else wordEnd chars (i + 1)) := by
  obtain ⟨hw1, hw2, hw3⟩ := wordEndFuel_spec chars (chars.length - (i + 1)) (i + 1)
  have hw2' := hw2 (Nat.le_refl _)
  have hwle := (wordEndFuel_bounds chars (chars.length - (i + 1)) (i + 1) (by omega)).2
  unfold wordEnd at hgt ⊢
  generalize hraw : wordEndFuel chars (chars.length - (i + 1)) (i + 1) = raw at hw1 hw2' hw3 hgt hwle ⊢
  cases closes with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hgt ⊢
    obtain ⟨ch, hch, htag⟩ := hw1 (raw - 1) (by omega) (by omega)
    have hf := tagChar_facts ch htag
    refine posOK_of_last chars raw (by omega) ch hch hf.1 ?_
    rintro (rfl | rfl)
    · exact absurd rfl hf.2.1
    · intro h; have := hw2' '_' h; simp [isTagChar] at this
  | true =>
    simp only [↓reduceIte] at hgt ⊢
    unfold trailingUnderscoreStart at hgt ⊢
    obtain ⟨t1, t2, _, t4⟩ := trimTrailing_spec chars (i + 1) (raw - (i + 1)) raw (by omega) (by omega)
    generalize hr : trimTrailingUnderscoresFuel chars (i + 1) (raw - (i + 1)) raw = r at t1 t2 t4 hgt ⊢
    obtain ⟨ch, hch, htag⟩ := hw1 (r - 1) (by omega) (by omega)
    have hf := tagChar_facts ch htag
    refine posOK_after chars r (by omega) ch hch hf.1 hf.2.1 ?_
    intro heq; subst heq; exact t4 hgt hch

theorem finishScan_runs (chars : List Char) (i : Nat) (D : List DelimRun) (out : List InlineSpan)
    (h : SInv chars i D out) :
    ∀ x ∈ finishScan .correct D out, isEmphasisKind x.kind = true →
      EmphFacts chars x ∧ ∀ l ∈ finishScan .correct D out, l.kind = .link →
        ∀ k, delimByte x k → ¬ tailHit l k := by
  have hEq : (processEmphasisFuel .correct ((totalDelimChars D + 1) * (D.length + 1)) D 0 out).2 =
      out.reverse ++ (processEmphasisWith .correct D).2 := by
    unfold processEmphasisWith
    exact processEmphasisFuel_acc_eq _ D 0 out
  have hfin : finishScan .correct D out = sortInlines (out.reverse ++ (processEmphasisWith .correct D).2) := rfl
  have hgood := processEmphasisFuel_good chars out i ((totalDelimChars D + 1) * (D.length + 1)) D 0 out
    h.2.1 h.2.2
  have hkind := processEmphasisFuel_kind ((totalDelimChars D + 1) * (D.length + 1)) D 0 out
  intro x hx he
  rw [hfin, mem_sortInlines', ← hEq] at hx
  have hg := (hgood x hx).2 he
  refine ⟨hg.1, ?_⟩
  intro l hl hlk
  rw [hfin, mem_sortInlines', ← hEq] at hl
  rcases hkind l hl with hl' | hl'
  · exact hg.2.2 l hl' hlk
  · rw [hlk] at hl'; cases hl'

theorem scanLoopFuel_runs (tokens : Bool) (chars : List Char)
    (fuel i : Nat) (brackets : List BracketOpener) (delims : List DelimRun)
    (out : List InlineSpan) :
    SInv chars i delims out →
    ∀ x ∈ scanLoopFuel .correct tokens chars fuel i brackets delims out, isEmphasisKind x.kind = true →
      EmphFacts chars x ∧ ∀ l ∈ scanLoopFuel .correct tokens chars fuel i brackets delims out,
        l.kind = .link → ∀ k, delimByte x k → ¬ tailHit l k := by
  fun_induction scanLoopFuel .correct tokens chars fuel i brackets delims out
  all_goals intro hinv
  · exact finishScan_runs chars _ _ _ hinv
  · exact finishScan_runs chars _ _ _ hinv
  · next fuel i brackets delims out c hc hbs step ih =>
    have hc' : chars[i]? = some '\\' := by rw [hc, beq_iff_eq.mp hbs]
    apply ih
    apply sinv_skip chars i _ delims out hinv (by simp only [step, EmphasisPolicy.correct, ↓reduceIte]; unfold escapedLen; split <;> (try split) <;> omega)
    simp only [step, EmphasisPolicy.correct, ↓reduceIte]
    unfold escapedLen
    cases hn : chars[i + 1]? with
    | none => exact posOK_escape1 chars i hc' (fun c' h => by rw [hn] at h; cases h)
    | some c' =>
      dsimp only
      split
      · next hp => exact posOK_escape2 chars i hinv.1 hc' c' hn hp
      · next hp => exact posOK_escape1 chars i hc' (fun c'' h => by
          rw [hn] at h; injection h with h; subst h; simpa using hp)
  · next fuel i brackets delims out c hc _ hbt openLen close hcl item next ih =>
    have hget : chars[i]? = some '`' := by rw [hc, beq_iff_eq.mp hbt]
    have ⟨hpos, _, _⟩ := runLen_bounds chars i '`' hget
    have ⟨hcl1, _⟩ := findCodeCloseFuel_bounds chars openLen _ (i + openLen) close hcl
    have ⟨hcc, hcr⟩ := findCodeCloseFuel_last chars openLen _ (i + openLen) close hcl
    have hlast : chars[close + openLen - 1]? = some '`' := by
      have := runLen_spec chars close '`' (openLen - 1) (by omega)
      rwa [show close + (openLen - 1) = close + openLen - 1 by omega] at this
    exact ih (sinv_item chars i next delims out item hinv (by simp [next, EmphasisPolicy.correct]; omega)
      (by simp only [next, EmphasisPolicy.correct, ↓reduceIte]
          exact posOK_after chars _ (by omega) '`' hlast (by decide) (by decide) (by decide))
      (by simp [item, next, EmphasisPolicy.correct]) rfl (by simp [item]))
  · next fuel i brackets delims out c hc _ hbt openLen _ ih =>
    have hget : chars[i]? = some '`' := by rw [hc, beq_iff_eq.mp hbt]
    have ⟨hpos, _, _⟩ := runLen_bounds chars i '`' hget
    have hlast : chars[i + openLen - 1]? = some '`' := by
      have := runLen_spec chars i '`' (openLen - 1) (by omega)
      rwa [show i + (openLen - 1) = i + openLen - 1 by omega] at this
    exact ih (sinv_skip chars i _ delims out hinv (by omega)
      (posOK_after chars _ (by omega) '`' hlast (by decide) (by decide) (by decide)))
  · next fuel i brackets delims out c hc _ _ _ h2 close hcl item next ih =>
    have ⟨hcl1, _⟩ := findDisplayMathCloseFuel_bounds chars _ (i + 2) close hcl
    have hlast := findDisplayMathCloseFuel_last chars _ (i + 2) close hcl
    exact ih (sinv_item chars i next delims out item hinv (by simp [next, EmphasisPolicy.correct]; omega)
      (by simp only [next, EmphasisPolicy.correct, ↓reduceIte]
          exact posOK_after chars _ (by omega) '$' (by simpa using hlast) (by decide) (by decide) (by decide))
      (by simp [item, next, EmphasisPolicy.correct]) rfl (by simp [item]))
  · next fuel i brackets delims out c hc _ _ _ h2 _ ih =>
    exact ih (sinv_skip chars i _ delims out hinv (by omega)
      (posOK_after chars _ (by omega) '$' (by simpa using beq_iff_eq.mp h2) (by decide) (by decide) (by decide)))
  · next fuel i brackets delims out c hc _ _ hd _ _ _ _ ih =>
    have := beq_iff_eq.mp hd; subst this
    exact ih (sinv_skip chars i _ delims out hinv (by omega)
      (posOK_skip chars i _ hc (by decide) (by decide) (by decide)))
  · next fuel i brackets delims out c hc _ _ hd _ _ _ _ close hcl item next ih =>
    have := beq_iff_eq.mp hd; subst this
    have ⟨hcl1, _⟩ := findInlineMathCloseFuel_bounds chars _ (i + 1) close hcl
    have hlast := findInlineMathCloseFuel_last chars _ (i + 1) close hcl
    exact ih (sinv_item chars i next delims out item hinv (by simp [next, EmphasisPolicy.correct]; omega)
      (by simp only [next, EmphasisPolicy.correct, ↓reduceIte]
          exact posOK_after chars _ (by omega) '$' (by simpa using hlast) (by decide) (by decide) (by decide))
      (by simp [item, next, EmphasisPolicy.correct]) rfl (by simp [item]))
  · next fuel i brackets delims out c hc _ _ hd _ _ _ _ _ ih =>
    have := beq_iff_eq.mp hd; subst this
    exact ih (sinv_skip chars i _ delims out hinv (by omega)
      (posOK_skip chars i _ hc (by decide) (by decide) (by decide)))
  · next fuel i brackets delims out c hc _ _ hd _ _ ih =>
    have := beq_iff_eq.mp hd; subst this
    exact ih (sinv_skip chars i _ delims out hinv (by omega)
      (posOK_skip chars i _ hc (by decide) (by decide) (by decide)))
  · next fuel i brackets delims out c hc _ _ _ _ stop ha item next ih =>
    have ⟨ha1, _⟩ := autolinkEnd_bounds chars i stop ha
    have hlast := autolinkEnd_last chars i stop ha
    exact ih (sinv_item chars i next delims out item hinv (by simp [next, EmphasisPolicy.correct]; omega)
      (by simp only [next, EmphasisPolicy.correct, ↓reduceIte]
          exact posOK_after chars _ (by omega) '>' hlast (by decide) (by decide) (by decide))
      (by simp [item, next, EmphasisPolicy.correct]) rfl (by simp [item]))
  · next fuel i brackets delims out c hc _ _ _ _ _ stop he item next ih =>
    have he' : emailAutolinkEnd chars i = some stop := by simpa [EmphasisPolicy.correct] using he
    have ⟨he1, _⟩ := emailAutolinkEnd_bounds chars i stop he'
    have hlast := emailAutolinkEnd_last chars i stop he'
    exact ih (sinv_item chars i next delims out item hinv (by simp [next, EmphasisPolicy.correct]; omega)
      (by simp only [next, EmphasisPolicy.correct, ↓reduceIte]
          exact posOK_after chars _ (by omega) '>' hlast (by decide) (by decide) (by decide))
      (by simp [item, next, EmphasisPolicy.correct]) rfl (by simp [item]))
  · next fuel i brackets delims out c hc _ _ _ _ _ _ stop hh item next ih =>
    have ⟨hh1, _⟩ := htmlEnd_bounds chars i stop hh
    have hlast := htmlEnd_last chars i stop hh
    exact ih (sinv_item chars i next delims out item hinv (by simp [next, EmphasisPolicy.correct]; omega)
      (by simp only [next, EmphasisPolicy.correct, ↓reduceIte]
          exact posOK_after chars _ (by omega) '>' hlast (by decide) (by decide) (by decide))
      (by simp [item, next, EmphasisPolicy.correct]) rfl (by simp [item]))
  · next fuel i brackets delims out c hc _ _ _ hd _ _ _ ih =>
    have := beq_iff_eq.mp hd; subst this
    exact ih (sinv_skip chars i _ delims out hinv (by omega)
      (posOK_skip chars i _ hc (by decide) (by decide) (by decide)))
  · next fuel i brackets delims out c hc _ _ _ _ hd b ih =>
    have := beq_iff_eq.mp hd; subst this
    exact ih (sinv_skip chars i _ delims out hinv (by omega)
      (posOK_skip chars i _ hc (by decide) (by decide) (by decide)))
  · next fuel i brackets delims out c hc _ _ _ _ _ hbang b ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hbang
    exact ih (sinv_skip chars i _ delims out hinv (by omega)
      (posOK_after chars _ (by omega) '[' (by simpa using hbang.2) (by decide) (by decide) (by decide)))
  · next fuel i delims out c hc _ _ _ _ _ _ hd ih =>
    have := beq_iff_eq.mp hd; subst this
    exact ih (sinv_skip chars i _ delims out hinv (by omega)
      (posOK_skip chars i _ hc (by decide) (by decide) (by decide)))
  · next fuel i delims out c hc _ _ _ _ _ _ hd opener rest _ ih =>
    have := beq_iff_eq.mp hd; subst this
    exact ih (sinv_skip chars i _ delims out hinv (by omega)
      (posOK_skip chars i _ hc (by decide) (by decide) (by decide)))
  · next fuel i delims out c hc _ _ _ _ _ _ hd opener rest _ _ ih =>
    have := beq_iff_eq.mp hd; subst this
    exact ih (sinv_skip chars i _ delims out hinv (by omega)
      (posOK_skip chars i _ hc (by decide) (by decide) (by decide)))
  · next fuel i delims out c hc _ _ _ _ _ _ _ opener rest _ destEnd hdest linkStart linkItem rest' next _ below above labelEmph ih =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    have ⟨hd1, _⟩ := destinationEnd_bounds .correct chars (i + 1) destEnd hdest
    have hlast := destinationEnd_last chars (i + 1) destEnd hdest
    exact ih (sinv_link chars i destEnd delims out opener.delimStackLen linkStart (opener.bracketIdx + 1)
      hinv (by omega) hlast)
  · next hsc _ => simp [EmphasisPolicy.correct] at hsc
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ rawStop r cand closes stop hword item next _ ih =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    have hgt : i + 1 < stop := by
      simp only [isPriorityWord, Bool.or_eq_true] at hword
      rcases hword with (h | h) | h
      · exact sliceEqWord_gt chars (i + 1) stop 'h' ['i', 'g', 'h'] h
      · exact sliceEqWord_gt chars (i + 1) stop 'm' ['e', 'd'] h
      · exact sliceEqWord_gt chars (i + 1) stop 'l' ['o', 'w'] h
    exact ih (sinv_item chars i next delims out item hinv (by simp [next, EmphasisPolicy.correct]; omega)
      (by simp only [next, EmphasisPolicy.correct, ↓reduceIte]; exact tagStop_posOK chars i closes hlt hgt)
      (by simp [item, next, EmphasisPolicy.correct]) rfl (by simp [item]))
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ hd _ _ _ _ _ _ _ ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hd
    have := hd.1.1; subst this
    exact ih (sinv_skip chars i _ delims out hinv (by omega)
      (posOK_skip chars i _ hc (by decide) (by decide) (by decide)))
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ _ rawStop r cand closes stop hlet item next _ ih =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    have hgt : i + 1 < stop := sliceHasLetter_gt chars (i + 1) stop hlet
    exact ih (sinv_item chars i next delims out item hinv (by simp [next, EmphasisPolicy.correct]; omega)
      (by simp only [next, EmphasisPolicy.correct, ↓reduceIte]; exact tagStop_posOK chars i closes hlt hgt)
      (by simp [item, next, EmphasisPolicy.correct]) rfl (by simp [item]))
  · next i brackets delims out c hc _ _ _ _ _ _ _ _ hd _ _ _ _ _ _ _ ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hd
    have := hd.1; subst this
    exact ih (sinv_skip chars i _ delims out hinv (by omega)
      (posOK_skip chars i _ hc (by decide) (by decide) (by decide)))
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ _ hd nameEnd hname close hcl item next ih =>
    have ⟨hcl1, _⟩ := findTokenCloseFuel_bounds chars _ (nameEnd + 1) close hcl
    have hng : nameEnd > i + 1 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hname; exact hname.1
    have hlast := findTokenCloseFuel_last chars _ (nameEnd + 1) close hcl
    exact ih (sinv_item chars i next delims out item hinv (by simp [next, EmphasisPolicy.correct]; omega)
      (by simp only [next, EmphasisPolicy.correct, ↓reduceIte]
          exact posOK_after chars _ (by omega) ')' (by simpa using hlast) (by decide) (by decide) (by decide))
      (by simp [item, next, EmphasisPolicy.correct]) rfl (by simp [item]))
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ _ hd _ _ _ ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hd
    have := hd.1.1; subst this
    exact ih (sinv_skip chars i _ delims out hinv (by omega)
      (posOK_skip chars i _ hc (by decide) (by decide) (by decide)))
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ _ hd _ _ ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hd
    have := hd.1.1; subst this
    exact ih (sinv_skip chars i _ delims out hinv (by omega)
      (posOK_skip chars i _ hc (by decide) (by decide) (by decide)))
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ _ _ hdelim dch len nb escaped co cc extraOut delims' ih =>
    have hdchOk : (dch = .star ∨ dch = .underscore) ∧ dch.toChar = c := by
      simp only [EmphasisPolicy.correct, Bool.false_and, Bool.or_false,
        Bool.or_eq_true, beq_iff_eq] at hdelim
      rcases hdelim with rfl | rfl
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr rfl, rfl⟩
    have hextra : extraOut = [] := by
      dsimp only [extraOut, EmphasisPolicy.correct]
      simp
    rw [hextra, List.nil_append] at ih
    exact ih (sinv_delim chars i delims out c dch hc hdchOk hinv)
  · next fuel i brackets delims out c hc h1 _ _ _ _ _ _ _ _ _ hdelim ih =>
    have hb : c ≠ '\\' := fun h => h1 (by simp [h])
    simp only [EmphasisPolicy.correct, Bool.false_and, Bool.or_false, Bool.or_eq_true, beq_iff_eq,
      not_or] at hdelim
    exact ih (sinv_skip chars i _ delims out hinv (by omega)
      (posOK_skip chars i _ hc hb hdelim.1 hdelim.2))

theorem scan_runs (tokens : Bool) (chars : List Char) :
    ∀ x ∈ scanInlinesWith .correct tokens chars, isEmphasisKind x.kind = true →
      EmphFacts chars x ∧ ∀ l ∈ scanInlinesWith .correct tokens chars,
        l.kind = .link → ∀ k, delimByte x k → ¬ tailHit l k :=
  scanLoopFuel_runs tokens chars _ 0 [] [] []
    ⟨posOK_zero chars, by simp, by simp⟩

theorem delimiter_fidelity_proof : DelimiterFidelity .correct := by
  intro tokens chars x hx he
  obtain ⟨⟨m, s, e, s', e', hm, _, hr, hr', h1, h2, h3, h4, h5, h6, _⟩, _⟩ := scan_runs tokens chars x hx he
  refine ⟨m, hm, fun k hk => ?_⟩
  rcases hk with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
  · exact hr.2.1 k (by omega) (by omega)
  · exact hr'.2.1 k (by omega) (by omega)

theorem flanking_soundness_proof : FlankingSoundness .correct := by
  intro tokens chars x m' hx he hm'
  obtain ⟨⟨m, s, e, s', e', hm, hmd, hr, hr', h1, h2, h3, h4, h5, h6, hop, hcl, _⟩, _⟩ :=
    scan_runs tokens chars x hx he
  rw [hm] at hm'; injection hm' with hm'; subst hm'
  have hbs := delim_ne_bs m hmd
  unfold openerRunFlanks closerRunFlanks
  dsimp only
  rw [runStart_eq chars m s e _ hr h1 (by omega) hbs, runEnd_eq chars m s e _ hr h1 (by omega),
    runStart_eq chars m s' e' _ hr' h4 (by omega) hbs, runEnd_eq chars m s' e' _ hr' h4 (by omega)]
  exact ⟨hop, hcl⟩

theorem rule_of_three_on_output_proof : RuleOfThreeOnOutput .correct := by
  intro tokens chars x m' hx he hm'
  obtain ⟨⟨m, s, e, s', e', hm, hmd, hr, hr', h1, h2, h3, h4, h5, h6, _, _, hro3⟩, _⟩ :=
    scan_runs tokens chars x hx he
  rw [hm] at hm'; injection hm' with hm'; subst hm'
  have hbs := delim_ne_bs m hmd
  unfold ruleOfThreeHolds
  dsimp only
  rw [runStart_eq chars m s e _ hr h1 (by omega) hbs, runEnd_eq chars m s e _ hr h1 (by omega),
    runStart_eq chars m s' e' _ hr' h4 (by omega) hbs, runEnd_eq chars m s' e' _ hr' h4 (by omega)]
  exact hro3

theorem link_destination_opaque_proof : LinkDestinationOpaque .correct := by
  intro tokens chars l e hl he hlk hemp k hk
  exact (scan_runs tokens chars e he hemp).2 l hl hlk k hk

end AnthologyParse.Inline
