import AnthologyParse.InlineRuns

namespace AnthologyParse.Inline

def QR (r : Nat) (d : DelimRun) : Prop := d.start + d.len < r ∨ r < d.start

def PInv (r : Nat) (S : List DelimRun) (idx : Nat) : Prop :=
  ∀ j (hj : j < S.length), QR r S[j] ∨ (S[j].start = r ∧ j < idx)

theorem split4_get {α : Type} (S : List α) (o idx : Nat) (L1 L2 : List α) (ho : o < idx)
    (hidx : idx < S.length) (k : Nat)
    (hk : k < (S.take o ++ L1 ++ L2 ++ S.drop (idx + 1)).length) :
    (∃ h : k < o, (S.take o ++ L1 ++ L2 ++ S.drop (idx + 1))[k] = S[k]'(by omega)) ∨
    (∃ _ : o ≤ k, ∃ h2 : k - o < L1.length,
      (S.take o ++ L1 ++ L2 ++ S.drop (idx + 1))[k] = L1[k - o]) ∨
    (∃ _ : o + L1.length ≤ k, ∃ h2 : k - o - L1.length < L2.length,
      (S.take o ++ L1 ++ L2 ++ S.drop (idx + 1))[k] = L2[k - o - L1.length]) ∨
    (∃ _ : o + L1.length + L2.length ≤ k,
      ∃ h2 : idx + 1 + (k - o - L1.length - L2.length) < S.length,
      (S.take o ++ L1 ++ L2 ++ S.drop (idx + 1))[k] = S[idx + 1 + (k - o - L1.length - L2.length)]) := by
  have hlt : (S.take o).length = o := List.length_take_of_le (by omega)
  simp only [List.length_append, hlt, List.length_drop] at hk
  by_cases h1 : k < o
  · left; refine ⟨h1, ?_⟩
    rw [List.getElem_append_left (by simp [hlt]; omega), List.getElem_append_left (by simp [hlt]; omega),
      List.getElem_append_left (by simp [hlt]; omega)]
    exact List.getElem_take
  · by_cases h2 : k < o + L1.length
    · right; left; refine ⟨by omega, by omega, ?_⟩
      rw [List.getElem_append_left (by simp [hlt]; omega), List.getElem_append_left (by simp [hlt]; omega),
        List.getElem_append_right (by simp [hlt]; omega)]
      simp [hlt]
    · by_cases h3 : k < o + L1.length + L2.length
      · right; right; left; refine ⟨by omega, by omega, ?_⟩
        rw [List.getElem_append_left (by simp [hlt]; omega), List.getElem_append_right (by simp [hlt]; omega)]
        simp [hlt]
        congr 1; omega
      · right; right; right; refine ⟨by omega, by omega, ?_⟩
        rw [List.getElem_append_right (by simp [hlt]; omega)]
        simp only [List.length_append, hlt, List.getElem_drop]
        congr 1; omega


theorem pe_match_shape (stack : List DelimRun) (idx openIdx : Nat) (closer opener : DelimRun)
    (hf : findOpenerIdx .correct stack closer idx = some openIdx)
    (hc : stack[idx]? = some closer) (ho : stack[openIdx]? = some opener) :
    openIdx < idx ∧ idx < stack.length ∧ openIdx < stack.length ∧
      stack[openIdx]'(by have := (List.getElem?_eq_some_iff.mp ho).1; omega) = opener ∧
      stack[idx]'(by have := (List.getElem?_eq_some_iff.mp hc).1; omega) = closer ∧
      openerMatches .correct opener closer = true := by
  obtain ⟨hlt, op, hop, hm⟩ := findOpenerIdx_matches stack closer idx openIdx hf
  rw [ho] at hop; injection hop with hop; subst hop
  exact ⟨hlt, (List.getElem?_eq_some_iff.mp hc).1, (List.getElem?_eq_some_iff.mp ho).1,
    (List.getElem?_eq_some_iff.mp ho).2, (List.getElem?_eq_some_iff.mp hc).2, hm⟩

theorem pe_after (r : Nat) :
    ∀ fuel S idx acc, PInv r S idx →
      ∀ x ∈ (processEmphasisFuel .correct fuel S idx acc).2, x ∈ acc ∨ x.content.stop ≠ r := by
  intro fuel
  induction fuel with
  | zero => intro S idx acc _ x hx; simp [processEmphasisFuel] at hx; exact Or.inl hx
  | succ f ih =>
    intro S idx acc hinv x hx
    unfold processEmphasisFuel at hx
    cases hc : S[idx]? with
    | none => simp [hc] at hx; exact Or.inl hx
    | some closer =>
      simp only [hc] at hx
      have hinvS : PInv r S (idx + 1) := fun j hj => by
        rcases hinv j hj with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, by omega⟩
      split at hx
      · next hcl =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcl
        cases hf : findOpenerIdx .correct S closer idx with
        | none => simp only [hf] at hx; exact ih S (idx + 1) acc hinvS x hx
        | some openIdx =>
          simp only [hf] at hx
          cases ho : S[openIdx]? with
          | none => simp only [ho] at hx; exact ih S (idx + 1) acc hinvS x hx
          | some opener =>
            simp only [ho] at hx
            obtain ⟨hoi, hidx, hol, hoget, hcget, _⟩ := pe_match_shape S idx openIdx closer opener hf hc ho
            have hdrop : EmphasisPolicy.correct.dropInnerDelims = true := rfl
            have hexact : EmphasisPolicy.correct.exactCloseStop = true := rfl
            simp only [hdrop, hexact, ↓reduceIte, List.append_nil] at hx
            generalize huse : (if (EmphasisPolicy.correct.preferStrong && decide (opener.len ≥ 2) &&
              decide (closer.len ≥ 2)) = true then 2 else 1) = use at hx
            have hcQ : QR r closer := by
              rcases hinv idx hidx with h | ⟨_, h2⟩
              · rwa [hcget] at h
              · omega
            generalize hoR : (if opener.len > use then [{ opener with len := opener.len - use }] else []) = oR at hx
            generalize hcR : (if closer.len > use then
              [{ closer with start := closer.start + use, len := closer.len - use, tail := false }]
              else []) = cR at hx
            have hoRl : oR.length ≤ 1 := by rw [← hoR]; split <;> simp
            have hcRl : cR.length ≤ 1 := by rw [← hcR]; split <;> simp
            have hnew : PInv r (S.take openIdx ++ oR ++ cR ++ S.drop (idx + 1)) (openIdx + oR.length + 0) := by
              intro k hk
              rcases split4_get S openIdx idx oR cR hoi hidx k hk with ⟨h1, hg⟩ | ⟨_, h2, hg⟩ |
                ⟨_, h2, hg⟩ | ⟨_, h2, hg⟩
              · rw [hg]
                rcases hinv k (by omega) with h | ⟨h3, _⟩
                · exact Or.inl h
                · exact Or.inr ⟨h3, by omega⟩
              · rw [hg]
                have hmem : oR[k - openIdx] ∈ oR := List.getElem_mem h2
                generalize oR[k - openIdx] = y at hmem ⊢
                subst hoR
                rcases mem_ite_singleton' hmem with heq
                rw [heq]
                rcases hinv openIdx hol with h | ⟨h3, _⟩
                · left; rw [hoget] at h; rcases h with h | h
                  · left; dsimp only; omega
                  · right; exact h
                · right; rw [hoget] at h3; exact ⟨h3, by omega⟩
              · rw [hg]
                have hmem : cR[k - openIdx - oR.length] ∈ cR := List.getElem_mem h2
                generalize cR[k - openIdx - oR.length] = y at hmem ⊢
                subst hcR
                rcases mem_ite_singleton' hmem with heq
                rw [heq]
                left
                have hcuse : use ≤ closer.len := by
                  rw [← huse]; split
                  · next ht => simp [EmphasisPolicy.correct] at ht; omega
                  · omega
                rcases hcQ with h | h
                · left; dsimp only; omega
                · right; dsimp only; omega
              · rw [hg]
                rcases hinv _ h2 with h | ⟨_, h3⟩
                · exact Or.inl h
                · omega
            rcases ih _ _ _ (by simpa using hnew) x hx with h | h
            · simp only [List.mem_cons] at h
              rcases h with rfl | h
              · right
                dsimp only
                rcases hcQ with h | h <;> omega
              · exact Or.inl h
            · exact Or.inr h
      · exact ih S (idx + 1) acc hinvS x hx


theorem total_append (a b : List DelimRun) :
    totalDelimChars (a ++ b) = totalDelimChars a + totalDelimChars b := by
  induction a with
  | nil => simp [totalDelimChars]
  | cons x xs ih => simp only [List.cons_append, totalDelimChars, ih]; omega

theorem total_take_drop (S : List DelimRun) (n : Nat) :
    totalDelimChars S = totalDelimChars (S.take n) + totalDelimChars (S.drop n) := by
  rw [← total_append, List.take_append_drop]

theorem total_drop_cons (S : List DelimRun) (n : Nat) (h : n < S.length) :
    totalDelimChars (S.drop n) = S[n].len + totalDelimChars (S.drop (n + 1)) := by
  rw [List.drop_eq_getElem_cons h]; rfl

theorem total_drop_mono (S : List DelimRun) (a b : Nat) (h : a ≤ b) :
    totalDelimChars (S.drop b) ≤ totalDelimChars (S.drop a) := by
  have := total_take_drop (S.drop a) (b - a)
  rw [List.drop_drop, show a + (b - a) = b by omega] at this
  omega

theorem total_match (S : List DelimRun) (o idx use : Nat) (ho : o < idx) (hidx : idx < S.length)
    (oR cR : List DelimRun)
    (hoR : totalDelimChars oR + use ≤ S[o].len) (hcR : totalDelimChars cR + use ≤ S[idx].len) :
    totalDelimChars (S.take o ++ oR ++ cR ++ S.drop (idx + 1)) + 2 * use ≤ totalDelimChars S := by
  have h1 := total_take_drop S o
  have h2 := total_drop_cons S o (by omega)
  have h3 := total_drop_mono S (o + 1) idx (by omega)
  have h4 := total_drop_cons S idx hidx
  rw [total_append, total_append, total_append]
  omega

def mu (S : List DelimRun) (idx L : Nat) : Nat := totalDelimChars S * (L + 1) + (S.length - idx)

theorem mu_match (S S' : List DelimRun) (idx idx' L use : Nat) (huse : 1 ≤ use)
    (ht : totalDelimChars S' + 2 * use ≤ totalDelimChars S) (hl : S'.length ≤ L) :
    mu S' idx' L + 1 ≤ mu S idx L := by
  unfold mu
  have : (totalDelimChars S' + 2) * (L + 1) ≤ totalDelimChars S * (L + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul] at this
  have h2 : S'.length - idx' ≤ L := by omega
  omega

theorem findNearest_local (p : EmphasisPolicy) (P X Y : List DelimRun) (cl : DelimRun) :
    ∀ k, k ≤ P.length → findNearestOpenerIdx p (P ++ X) cl k = findNearestOpenerIdx p (P ++ Y) cl k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    unfold findNearestOpenerIdx
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega), ih (by omega)]

theorem openerMatches_closer (d c1 c2 : DelimRun) (hch : c1.ch = c2.ch) (hop : c1.canOpen = c2.canOpen)
    (hcl : c1.canClose = c2.canClose) (hor : c1.origLen = c2.origLen) :
    openerMatches .correct d c1 = openerMatches .correct d c2 := by
  unfold openerMatches ruleOfThreeAllowsWith
  rw [hch, hop, hcl, hor]

theorem findNearest_closer (p : EmphasisPolicy) (hp : p = .correct) (S : List DelimRun) (c1 c2 : DelimRun)
    (hch : c1.ch = c2.ch) (hop : c1.canOpen = c2.canOpen) (hcl : c1.canClose = c2.canClose)
    (hor : c1.origLen = c2.origLen) :
    ∀ k, findNearestOpenerIdx p S c1 k = findNearestOpenerIdx p S c2 k := by
  subst hp
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold findNearestOpenerIdx
    rw [ih]
    cases S[k]? with
    | none => rfl
    | some d => simp only [openerMatches_closer d c1 c2 hch hop hcl hor]


def uEmph (r : Nat) (y : InlineSpan) : Prop :=
  isEmphasisKind y.kind = true ∧ y.marker = some .underscore ∧ y.content.stop = r

def SameRun (c1 c2 : DelimRun) : Prop :=
  c1.ch = c2.ch ∧ c1.start = c2.start ∧ c1.len = c2.len ∧ c1.origLen = c2.origLen ∧
    c1.canOpen = c2.canOpen ∧ c1.canClose = c2.canClose

theorem pinv_after_c (r : Nat) (P B : List DelimRun) (c : DelimRun) (hcr : c.start = r)
    (hP : ∀ d ∈ P, d.start + d.len < r) (hB : ∀ d ∈ B, r < d.start) :
    PInv r (P ++ c :: B) (P.length + 1) := by
  intro j hj
  by_cases h1 : j < P.length
  · left; left
    rw [List.getElem_append_left h1]
    exact hP _ (List.getElem_mem h1)
  · by_cases h2 : j = P.length
    · subst h2; right
      rw [List.getElem_append_right (by omega)]
      simp [hcr]
    · left; right
      simp only [List.length_append, List.length_cons] at hj
      rw [List.getElem_append_right (by omega)]
      have hj' : j - P.length - 1 < B.length := by omega
      obtain ⟨m, hm⟩ : ∃ m, j - P.length = m + 1 := ⟨j - P.length - 1, by omega⟩
      simp only [hm, List.getElem_cons_succ]
      exact hB _ (List.getElem_mem _)

theorem mem_pe_acc (fuel : Nat) (S : List DelimRun) (idx : Nat) (acc : List InlineSpan) (y : InlineSpan)
    (hy : y ∈ acc) : y ∈ (processEmphasisFuel .correct fuel S idx acc).2 := by
  rw [processEmphasisFuel_acc_eq]
  exact List.mem_append_left _ (List.mem_reverse.mpr hy)

theorem pe_sim (r : Nat) (c1 c2 : DelimRun) (hs : SameRun c1 c2) (hcr : c1.start = r)
    (hch : c1.ch = .underscore) :
    ∀ f1 f2 P B1 B2 idx acc L, idx ≤ P.length →
      (∀ d ∈ P, d.start + d.len < r) → (∀ d ∈ B1, r < d.start) →
      (∀ x ∈ acc, x.content.stop ≠ r) →
      (P ++ c2 :: B2).length ≤ L → mu (P ++ c2 :: B2) idx L < f2 →
      (∃ x ∈ (processEmphasisFuel .correct f1 (P ++ c1 :: B1) idx acc).2,
        isEmphasisKind x.kind = true ∧ x.content.stop = r) →
      ∃ y ∈ (processEmphasisFuel .correct f2 (P ++ c2 :: B2) idx acc).2, uEmph r y := by
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6⟩ := hs
  intro f1
  induction f1 with
  | zero =>
    intro f2 P B1 B2 idx acc L _ _ _ hacc _ _ hex
    obtain ⟨x, hx, _, hxs⟩ := hex
    simp [processEmphasisFuel] at hx
    exact absurd hxs (hacc x hx)
  | succ g ih =>
    intro f2 P B1 B2 idx acc L hidx hP hB1 hacc hL hmu hex
    obtain ⟨x, hx, hxe, hxs⟩ := hex
    obtain ⟨h, rfl⟩ : ∃ h, f2 = h + 1 := ⟨f2 - 1, by omega⟩
    have hpe1 : ∀ acc', (∀ x ∈ acc', x.content.stop ≠ r) →
        x ∈ (processEmphasisFuel .correct g (P ++ c1 :: B1) (P.length + 1) acc').2 → False := by
      intro acc' hacc' hx'
      rcases pe_after r g _ _ acc' (pinv_after_c r P B1 c1 hcr hP hB1) x hx' with h' | h'
      · exact hacc' x h' hxs
      · exact h' hxs
    unfold processEmphasisFuel at hx ⊢
    by_cases hlt : idx < P.length
    · rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hx ⊢
      simp only at hx ⊢
      have hmuS : mu (P ++ c2 :: B2) (idx + 1) L < h := by
        unfold mu at hmu ⊢; simp only [List.length_append, List.length_cons] at hmu ⊢; omega
      split at hx
      · next hcond =>
        simp only [hcond, ↓reduceIte]
        have hfeq : findOpenerIdx .correct (P ++ c1 :: B1) P[idx] idx =
            findOpenerIdx .correct (P ++ c2 :: B2) P[idx] idx :=
          findNearest_local _ P _ _ _ idx (by omega)
        rw [hfeq] at hx
        cases hf : findOpenerIdx .correct (P ++ c2 :: B2) P[idx] idx with
        | none =>
          simp only [hf] at hx ⊢
          exact ih h P B1 B2 (idx + 1) acc L (by omega) hP hB1 hacc hL hmuS ⟨x, hx, hxe, hxs⟩
        | some o =>
          simp only [hf] at hx ⊢
          obtain ⟨hol, _⟩ := findOpenerIdx_matches _ _ idx o hf
          rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)] at hx ⊢
          simp only at hx ⊢
          have hdrop : EmphasisPolicy.correct.dropInnerDelims = true := rfl
          have hexact : EmphasisPolicy.correct.exactCloseStop = true := rfl
          simp only [hdrop, hexact, ↓reduceIte, List.append_nil] at hx ⊢
          generalize huse : (if (EmphasisPolicy.correct.preferStrong && decide (P[o].len ≥ 2) &&
            decide (P[idx].len ≥ 2)) = true then 2 else 1) = use at hx ⊢
          have huseB : (use = 1 ∨ use = 2) ∧ use ≤ P[o].len ∧ use ≤ P[idx].len := by
            have := (Bool.and_eq_true _ _).mp hcond
            simp only [decide_eq_true_eq] at this
            rw [← huse]
            split
            · next ht =>
              simp only [EmphasisPolicy.correct, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at ht
              exact ⟨Or.inr rfl, ht.1, ht.2⟩
            · have h0 : 0 < P[o].len := by
                obtain ⟨_, op, hop, hm⟩ := findOpenerIdx_matches _ _ idx o hf
                rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)] at hop
                injection hop with hop; subst hop
                unfold openerMatches at hm
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
                exact hm.1.2
              exact ⟨Or.inl rfl, by omega, by omega⟩
          generalize hoR : (if P[o].len > use then [{ P[o] with len := P[o].len - use }] else []) = oR at hx ⊢
          generalize hcR : (if P[idx].len > use then
            [{ P[idx] with start := P[idx].start + use, len := P[idx].len - use, tail := false }]
            else []) = cR at hx ⊢
          have htotO : totalDelimChars oR + use ≤ P[o].len := by
            rw [← hoR]; split <;> simp [totalDelimChars] <;> omega
          have htotC : totalDelimChars cR + use ≤ P[idx].len := by
            rw [← hcR]; split <;> simp [totalDelimChars] <;> omega
          rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)] at hx ⊢
          have hre : ∀ (B : List DelimRun) (c : DelimRun),
              List.take o P ++ oR ++ cR ++ (List.drop (idx + 1) P ++ c :: B) =
                (List.take o P ++ oR ++ cR ++ List.drop (idx + 1) P) ++ c :: B := by
            intro B c; simp [List.append_assoc]
          rw [hre] at hx ⊢
          simp only [List.length_nil, Nat.add_zero] at hx ⊢
          have hoRl : oR.length ≤ 1 := by rw [← hoR]; split <;> simp
          have hcRl : cR.length ≤ 1 := by rw [← hcR]; split <;> simp
          have hP' : ∀ d ∈ List.take o P ++ oR ++ cR ++ List.drop (idx + 1) P, d.start + d.len < r := by
            intro d hd
            simp only [List.mem_append] at hd
            rcases hd with ((h1 | h2) | h3) | h4
            · exact hP d (List.mem_of_mem_take h1)
            · rw [← hoR] at h2
              have := mem_ite_singleton' h2; subst this
              have := hP _ (List.getElem_mem (show o < P.length by omega)); dsimp only; omega
            · rw [← hcR] at h3
              have := mem_ite_singleton' h3; subst this
              have := hP _ (List.getElem_mem hlt); dsimp only; omega
            · exact hP d (List.mem_of_mem_drop h4)
          have hlenP' : (List.take o P ++ oR ++ cR ++ List.drop (idx + 1) P).length =
              o + oR.length + cR.length + (P.length - (idx + 1)) := by
            simp [List.length_take]; omega
          have hcl0 : P[idx].start < r := by have := hP _ (List.getElem_mem hlt); omega
          have htot : totalDelimChars ((List.take o P ++ oR ++ cR ++ List.drop (idx + 1) P) ++ c2 :: B2) +
              2 * use ≤ totalDelimChars (P ++ c2 :: B2) := by
            have hm := total_match (P ++ c2 :: B2) o idx use (by omega)
              (by simp; omega) oR cR
              (by rw [List.getElem_append_left (by omega)]; exact htotO)
              (by rw [List.getElem_append_left hlt]; exact htotC)
            rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
              hre] at hm
            exact hm
          apply ih h _ B1 B2 _ _ L (by rw [hlenP']; omega) hP' hB1 _ _ _ ⟨x, hx, hxe, hxs⟩
          · intro y hy
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hy
            · dsimp only; omega
            · exact hacc y hy
          · simp only [List.length_append, List.length_cons, hlenP'] at hL ⊢; omega
          · have := mu_match (P ++ c2 :: B2) _ idx (o + oR.length) L use (by omega) htot
              (by simp only [List.length_append, List.length_cons, hlenP'] at hL ⊢; omega)
            omega
      · next hcond =>
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact ih h P B1 B2 (idx + 1) acc L (by omega) hP hB1 hacc hL hmuS ⟨x, hx, hxe, hxs⟩
    · obtain rfl : idx = P.length := by omega
      have hg1 : (P ++ c1 :: B1)[P.length]? = some c1 := by simp
      have hg2 : (P ++ c2 :: B2)[P.length]? = some c2 := by simp
      rw [hg1] at hx; rw [hg2]
      simp only at hx ⊢
      rw [hs6, hs3] at hx
      split at hx
      · next hcond =>
        simp only [hcond, ↓reduceIte]
        have hfeq : findOpenerIdx .correct (P ++ c1 :: B1) c1 P.length =
            findOpenerIdx .correct (P ++ c2 :: B2) c2 P.length := by
          show findNearestOpenerIdx .correct (P ++ c1 :: B1) c1 P.length =
            findNearestOpenerIdx .correct (P ++ c2 :: B2) c2 P.length
          rw [findNearest_local _ P (c1 :: B1) (c2 :: B2) c1 P.length (Nat.le_refl _),
            findNearest_closer _ rfl _ c1 c2 hs1 hs5 hs6 hs4]
        rw [hfeq] at hx
        cases hf : findOpenerIdx .correct (P ++ c2 :: B2) c2 P.length with
        | none =>
          simp only [hf] at hx
          exact (hpe1 acc hacc hx).elim
        | some o =>
          obtain ⟨hol, op, hop, hm⟩ := findOpenerIdx_matches _ _ _ o hf
          simp only
          rw [hop]
          simp only
          refine ⟨_, mem_pe_acc _ _ _ _ _ List.mem_cons_self, ?_, ?_, ?_⟩
          · dsimp only; split <;> rfl
          · unfold openerMatches at hm
            simp only [Bool.and_eq_true, beq_iff_eq] at hm
            simp only [hm.1.1.2, ← hs1, hch]
          · simp only [← hs2, hcr]
      · exact (hpe1 acc hacc hx).elim


theorem mem_finishScan_out (D : List DelimRun) (out : List InlineSpan) (x : InlineSpan) (hx : x ∈ out) :
    x ∈ finishScan .correct D out := by
  show x ∈ sortInlines (out.reverse ++ (processEmphasisWith .correct D).2)
  rw [mem_sortInlines']
  exact List.mem_append_left _ (List.mem_reverse.mpr hx)

theorem scan_mono (tokens : Bool) (chars : List Char)
    (fuel i : Nat) (brackets : List BracketOpener) (delims : List DelimRun)
    (out : List InlineSpan) :
    ∀ x ∈ out, x ∈ scanLoopFuel .correct tokens chars fuel i brackets delims out := by
  fun_induction scanLoopFuel .correct tokens chars fuel i brackets delims out
  all_goals intro x hx
  all_goals first
    | exact mem_finishScan_out _ _ x hx
    | (rename_i ih; exact ih x (by simp [hx]))


theorem pinv_all (r : Nat) (S : List DelimRun) (h : ∀ d ∈ S, QR r d) (idx : Nat) : PInv r S idx :=
  fun _ hj => Or.inl (h _ (List.getElem_mem hj))

theorem finishScan_noNew (r : Nat) (D : List DelimRun) (out : List InlineSpan) (hD : ∀ d ∈ D, QR r d) :
    ∀ x ∈ finishScan .correct D out, x.content.stop = r → x ∈ out := by
  intro x hx hs
  have hEq : (processEmphasisFuel .correct ((totalDelimChars D + 1) * (D.length + 1)) D 0 out).2 =
      out.reverse ++ (processEmphasisWith .correct D).2 := by
    unfold processEmphasisWith
    exact processEmphasisFuel_acc_eq _ D 0 out
  have hfin : finishScan .correct D out = sortInlines (out.reverse ++ (processEmphasisWith .correct D).2) := rfl
  rw [hfin, mem_sortInlines', ← hEq] at hx
  rcases pe_after r _ D 0 out (pinv_all r D hD 0) x hx with h | h
  · exact h
  · exact absurd hs h

theorem scan_noNew (r : Nat) (tokens : Bool) (chars : List Char)
    (fuel i : Nat) (brackets : List BracketOpener) (delims : List DelimRun)
    (out : List InlineSpan) :
    (∀ d ∈ delims, QR r d) → r < i →
    ∀ x ∈ scanLoopFuel .correct tokens chars fuel i brackets delims out,
      isEmphasisKind x.kind = true → x.content.stop = r → x ∈ out := by
  fun_induction scanLoopFuel .correct tokens chars fuel i brackets delims out
  all_goals intro hD hr
  · exact fun x hx _ hs => finishScan_noNew r _ _ hD x hx hs
  · exact fun x hx _ hs => finishScan_noNew r _ _ hD x hx hs
  · next fuel i brackets delims out c hc hbs step ih =>
    exact ih hD (by omega)
  · next fuel i brackets delims out c hc _ hbt openLen close hcl item next ih =>
    have hget : chars[i]? = some '`' := by rw [hc, beq_iff_eq.mp hbt]
    have ⟨hpos, _, _⟩ := runLen_bounds chars i '`' hget
    have ⟨hcl1, _⟩ := findCodeCloseFuel_bounds chars openLen _ (i + openLen) close hcl
    intro x hx he hs
    rcases List.mem_cons.mp (ih hD (by simp [next, EmphasisPolicy.correct]; omega) x hx he hs) with rfl | h
    · simp [item, isEmphasisKind] at he
    · exact h
  · next fuel i brackets delims out c hc _ hbt openLen _ ih =>
    exact ih hD (by omega)
  · next fuel i brackets delims out c hc _ _ _ h2 close hcl item next ih =>
    have ⟨hcl1, _⟩ := findDisplayMathCloseFuel_bounds chars _ (i + 2) close hcl
    intro x hx he hs
    rcases List.mem_cons.mp (ih hD (by simp [next, EmphasisPolicy.correct]; omega) x hx he hs) with rfl | h
    · simp [item, isEmphasisKind] at he
    · exact h
  · next fuel i brackets delims out c hc _ _ _ h2 _ ih =>
    exact ih hD (by omega)
  · next fuel i brackets delims out c hc _ _ hd _ _ _ _ ih =>
    exact ih hD (by omega)
  · next fuel i brackets delims out c hc _ _ hd _ _ _ _ close hcl item next ih =>
    have ⟨hcl1, _⟩ := findInlineMathCloseFuel_bounds chars _ (i + 1) close hcl
    intro x hx he hs
    rcases List.mem_cons.mp (ih hD (by simp [next, EmphasisPolicy.correct]; omega) x hx he hs) with rfl | h
    · simp [item, isEmphasisKind] at he
    · exact h
  · next fuel i brackets delims out c hc _ _ hd _ _ _ _ _ ih =>
    exact ih hD (by omega)
  · next fuel i brackets delims out c hc _ _ hd _ _ ih =>
    exact ih hD (by omega)
  · next fuel i brackets delims out c hc _ _ _ _ stop ha item next ih =>
    have ⟨ha1, _⟩ := autolinkEnd_bounds chars i stop ha
    intro x hx he hs
    rcases List.mem_cons.mp (ih hD (by simp [next, EmphasisPolicy.correct]; omega) x hx he hs) with rfl | h
    · simp [item, isEmphasisKind] at he
    · exact h
  · next fuel i brackets delims out c hc _ _ _ _ _ stop he' item next ih =>
    have he'' : emailAutolinkEnd chars i = some stop := by simpa [EmphasisPolicy.correct] using he'
    have ⟨he1, _⟩ := emailAutolinkEnd_bounds chars i stop he''
    intro x hx he hs
    rcases List.mem_cons.mp (ih hD (by simp [next, EmphasisPolicy.correct]; omega) x hx he hs) with rfl | h
    · simp [item, isEmphasisKind] at he
    · exact h
  · next fuel i brackets delims out c hc _ _ _ _ _ _ stop hh item next ih =>
    have ⟨hh1, _⟩ := htmlEnd_bounds chars i stop hh
    intro x hx he hs
    rcases List.mem_cons.mp (ih hD (by simp [next, EmphasisPolicy.correct]; omega) x hx he hs) with rfl | h
    · simp [item, isEmphasisKind] at he
    · exact h
  · next fuel i brackets delims out c hc _ _ _ hd _ _ _ ih =>
    exact ih hD (by omega)
  · next fuel i brackets delims out c hc _ _ _ _ hd b ih =>
    exact ih hD (by omega)
  · next fuel i brackets delims out c hc _ _ _ _ _ hbang b ih =>
    exact ih hD (by omega)
  · next fuel i delims out c hc _ _ _ _ _ _ hd ih =>
    exact ih hD (by omega)
  · next fuel i delims out c hc _ _ _ _ _ _ hd opener rest _ ih =>
    exact ih hD (by omega)
  · next fuel i delims out c hc _ _ _ _ _ _ hd opener rest _ _ ih =>
    exact ih hD (by omega)
  · next fuel i delims out c hc _ _ _ _ _ _ _ opener rest _ destEnd hdest linkStart linkItem rest' next _ below above labelEmph ih =>
    have ⟨hd1, _⟩ := destinationEnd_bounds .correct chars (i + 1) destEnd hdest
    intro x hx he hs
    have := ih (fun d hd => hD d (List.mem_of_mem_take hd)) (by simp [next, EmphasisPolicy.correct]; omega)
      x hx he hs
    simp only [List.mem_append, List.mem_cons] at this
    rcases this with h | rfl | h
    · have hEq : (processEmphasisFuel .correct ((totalDelimChars above + 1) * (above.length + 1)) above 0 []).2 =
          labelEmph := rfl
      rw [← hEq] at h
      rcases pe_after r _ above 0 [] (pinv_all r above (fun d hd => hD d (List.mem_of_mem_drop hd)) 0)
        x h with h' | h'
      · cases h'
      · exact absurd hs h'
    · simp [linkItem, isEmphasisKind] at he
    · exact h
  · next hsc _ => simp [EmphasisPolicy.correct] at hsc
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ rawStop r' cand closes stop hword item next _ ih =>
    have hgt : i + 1 < stop := by
      simp only [isPriorityWord, Bool.or_eq_true] at hword
      rcases hword with (h | h) | h
      · exact sliceEqWord_gt chars (i + 1) stop 'h' ['i', 'g', 'h'] h
      · exact sliceEqWord_gt chars (i + 1) stop 'm' ['e', 'd'] h
      · exact sliceEqWord_gt chars (i + 1) stop 'l' ['o', 'w'] h
    intro x hx he hs
    rcases List.mem_cons.mp (ih hD (by simp [next, EmphasisPolicy.correct]; omega) x hx he hs) with rfl | h
    · simp [item, isEmphasisKind] at he
    · exact h
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ hd _ _ _ _ _ _ _ ih =>
    exact ih hD (by omega)
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ _ rawStop r' cand closes stop hlet item next _ ih =>
    have hgt : i + 1 < stop := sliceHasLetter_gt chars (i + 1) stop hlet
    intro x hx he hs
    rcases List.mem_cons.mp (ih hD (by simp [next, EmphasisPolicy.correct]; omega) x hx he hs) with rfl | h
    · simp [item, isEmphasisKind] at he
    · exact h
  · next i brackets delims out c hc _ _ _ _ _ _ _ _ hd _ _ _ _ _ _ _ ih =>
    exact ih hD (by omega)
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ _ hd nameEnd hname close hcl item next ih =>
    have ⟨hcl1, _⟩ := findTokenCloseFuel_bounds chars _ (nameEnd + 1) close hcl
    have hng : nameEnd > i + 1 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hname; exact hname.1
    intro x hx he hs
    rcases List.mem_cons.mp (ih hD (by simp [next, EmphasisPolicy.correct]; omega) x hx he hs) with rfl | h
    · simp [item, isEmphasisKind] at he
    · exact h
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ _ hd _ _ _ ih =>
    exact ih hD (by omega)
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ _ hd _ _ ih =>
    exact ih hD (by omega)
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ _ _ hdelim dch len nb escaped co cc extraOut delims' ih =>
    have ⟨hpos, _, _⟩ := runLen_bounds chars i c hc
    have hextra : extraOut = [] := by
      dsimp only [extraOut, EmphasisPolicy.correct]
      simp
    rw [hextra, List.nil_append] at ih
    refine ih ?_ (by omega)
    intro d hd
    rcases mem_ite_append_singleton' hd with hd | rfl
    · exact hD d hd
    · right; exact hr
  · next fuel i brackets delims out c hc h1 _ _ _ _ _ _ _ _ _ hdelim ih =>
    exact ih hD (by omega)


theorem pe_with_sim (r : Nat) (c1 c2 : DelimRun) (hs : SameRun c1 c2) (hcr : c1.start = r)
    (hch : c1.ch = .underscore) (P B1 B2 : List DelimRun) (hP : ∀ d ∈ P, d.start + d.len < r)
    (hB : ∀ d ∈ B1, r < d.start)
    (hx : ∃ x ∈ (processEmphasisWith .correct (P ++ c1 :: B1)).2,
      isEmphasisKind x.kind = true ∧ x.content.stop = r) :
    ∃ y ∈ (processEmphasisWith .correct (P ++ c2 :: B2)).2, uEmph r y := by
  unfold processEmphasisWith at hx ⊢
  refine pe_sim r c1 c2 hs hcr hch _ _ P B1 B2 0 [] (P ++ c2 :: B2).length (by omega) hP hB
    (by simp) (Nat.le_refl _) ?_ hx
  unfold mu
  generalize totalDelimChars (P ++ c2 :: B2) = t
  generalize (P ++ c2 :: B2).length = l
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
  omega

def BrPair (n : Nat) (x y : BracketOpener) : Prop :=
  x.bracketIdx = y.bracketIdx ∧ x.image = y.image ∧ x.active = y.active ∧
    ((x.delimStackLen = y.delimStackLen ∧ x.delimStackLen ≤ n) ∨
      (n < x.delimStackLen ∧ n < y.delimStackLen))

inductive BrRel (n : Nat) : List BracketOpener → List BracketOpener → Prop
  | nil : BrRel n [] []
  | cons {x y : BracketOpener} {xs ys : List BracketOpener} :
      BrPair n x y → BrRel n xs ys → BrRel n (x :: xs) (y :: ys)

theorem brRel_refl (n : Nat) (b : List BracketOpener) : BrRel n b b := by
  induction b with
  | nil => exact BrRel.nil
  | cons x xs ih =>
    refine BrRel.cons ⟨rfl, rfl, rfl, ?_⟩ ih
    by_cases h : x.delimStackLen ≤ n
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨by omega, by omega⟩

theorem brRel_deactivate (n : Nat) (b1 b2 : List BracketOpener) (h : BrRel n b1 b2) :
    BrRel n (deactivateLinks b1) (deactivateLinks b2) := by
  induction h with
  | nil => exact BrRel.nil
  | cons hxy _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hxy
    refine BrRel.cons ?_ ih
    unfold BrPair
    rw [h2]
    split
    · exact ⟨h1, h2, h3, h4⟩
    · exact ⟨h1, rfl, rfl, h4⟩

theorem scan_at_end (tokens : Bool) (chars : List Char) (f i : Nat) (br : List BracketOpener)
    (D : List DelimRun) (out : List InlineSpan) (h : chars.length ≤ i) :
    scanLoopFuel .correct tokens chars f i br D out = finishScan .correct D out := by
  cases f with
  | zero => rfl
  | succ g =>
    unfold scanLoopFuel
    rw [List.getElem?_eq_none h]

theorem finish_sim (r : Nat) (c1 c2 : DelimRun) (hs : SameRun c1 c2) (hcr : c1.start = r)
    (hch : c1.ch = .underscore) (A B1 B2 : List DelimRun) (out1 out2 : List InlineSpan)
    (hA : ∀ d ∈ A, d.start + d.len < r) (hB : ∀ d ∈ B1, r < d.start) (x : InlineSpan)
    (hx : x ∈ finishScan .correct (A ++ c1 :: B1) out1) (he : isEmphasisKind x.kind = true)
    (hs' : x.content.stop = r) (hn : x ∉ out1) :
    ∃ y ∈ finishScan .correct (A ++ c2 :: B2) out2, uEmph r y := by
  have hfin : ∀ D out, finishScan .correct D out =
      sortInlines (out.reverse ++ (processEmphasisWith .correct D).2) := fun _ _ => rfl
  rw [hfin, mem_sortInlines', List.mem_append, List.mem_reverse] at hx
  rcases hx with hx | hx
  · exact absurd hx hn
  · obtain ⟨y, hy, hu⟩ := pe_with_sim r c1 c2 hs hcr hch A B1 B2 hA hB ⟨x, hx, he, hs'⟩
    refine ⟨y, ?_, hu⟩
    rw [hfin, mem_sortInlines', List.mem_append]
    exact Or.inr hy

theorem notin_item (x item : InlineSpan) (out : List InlineSpan) (hk : isEmphasisKind item.kind = false)
    (he : isEmphasisKind x.kind = true) (hn : x ∉ out) : x ∉ item :: out := by
  intro h
  rcases List.mem_cons.mp h with rfl | h
  · rw [hk] at he; cases he
  · exact hn h

theorem take_mid {α : Type} (A B : List α) (c : α) (k : Nat) (hk : A.length < k) :
    (A ++ c :: B).take k = A ++ c :: B.take (k - A.length - 1) := by
  rw [List.take_append, List.take_of_length_le (by omega)]
  obtain ⟨m, hm⟩ : ∃ m, k - A.length = m + 1 := ⟨k - A.length - 1, by omega⟩
  rw [hm, List.take_succ_cons]
  congr 3
theorem drop_mid {α : Type} (A B : List α) (c : α) (k : Nat) (hk : A.length < k) :
    (A ++ c :: B).drop k = B.drop (k - A.length - 1) := by
  rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append]
  obtain ⟨m, hm⟩ : ∃ m, k - A.length = m + 1 := ⟨k - A.length - 1, by omega⟩
  rw [hm, List.drop_succ_cons]
  congr 1
theorem take_low {α : Type} (A B : List α) (c : α) (k : Nat) (hk : k ≤ A.length) :
    (A ++ c :: B).take k = A.take k := by
  rw [List.take_append, show k - A.length = 0 by omega, List.take_zero, List.append_nil]
theorem drop_low {α : Type} (A B : List α) (c : α) (k : Nat) (hk : k ≤ A.length) :
    (A ++ c :: B).drop k = A.drop k ++ c :: B := by
  rw [List.drop_append, show k - A.length = 0 by omega, List.drop_zero]

theorem word_walk (tokens : Bool) (chars : List Char) (e : Nat)
    (he : ∀ c, chars[e]? = some c → c ≠ '_') (br : List BracketOpener) (out : List InlineSpan) :
    ∀ n k f D, e - k = n → k ≤ e →
      (∀ j, k ≤ j → j < e → ∃ c, chars[j]? = some c ∧ isTagChar c = true) → chars.length < f + k →
      ∃ f' Δ, scanLoopFuel .correct tokens chars f k br D out =
          scanLoopFuel .correct tokens chars f' e br (D ++ Δ) out ∧
        (∀ d ∈ Δ, k ≤ d.start) ∧ f + k ≤ f' + e ∧ f' ≤ f := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro k f D hn hke htag hf
    by_cases hk : k = e
    · subst hk
      exact ⟨f, [], by rw [List.append_nil], by simp, by omega, by omega⟩
    · obtain ⟨c, hc, ht⟩ := htag k (Nat.le_refl _) (by omega)
      have hlt : k < chars.length := (List.getElem?_eq_some_iff.mp hc).1
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      by_cases hu : c = '_'
      · subst hu
        have ⟨hpos, _, _⟩ := runLen_bounds chars k '_' hc
        have hle : k + runLen chars k '_' ≤ e := by
          false_or_by_contra
          have := runLen_spec chars k '_' (e - k) (by omega)
          rw [show k + (e - k) = e by omega] at this
          exact he '_' this rfl
        rw [scan_delim_step tokens chars g k br D out '_' hc (Or.inr rfl)]
        obtain ⟨f', Δ, heq, hΔ, hf', hle'⟩ := ih (e - (k + runLen chars k '_')) (by omega)
          (k + runLen chars k '_') g _ rfl hle
          (fun j h1 h2 => htag j (by omega) h2) (by omega)
        rw [heq]
        split
        · refine ⟨f', pushedRun chars '_' k :: Δ, by simp, ?_, by omega, by omega⟩
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · simp [pushedRun]
          · have := hΔ d hd; omega
        · exact ⟨f', Δ, rfl, fun d hd => by have := hΔ d hd; omega, by omega, by omega⟩
      · have hin : inertChar c = true := by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := tagChar_facts c ht
          simp [inertChar, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hu]
        rw [scan_inert_step tokens chars g k br D out c hc hin]
        obtain ⟨f', Δ, heq, hΔ, hf', hle'⟩ := ih (e - (k + 1)) (by omega) (k + 1) g D rfl (by omega)
          (fun j h1 h2 => htag j (by omega) h2) (by omega)
        exact ⟨f', Δ, heq, fun d hd => by have := hΔ d hd; omega, by omega, by omega⟩

theorem word_facts (chars : List Char) (i : Nat) :
    i + 1 ≤ trailingUnderscoreStart chars (i + 1) (wordEnd chars (i + 1)) ∧
    trailingUnderscoreStart chars (i + 1) (wordEnd chars (i + 1)) ≤ wordEnd chars (i + 1) ∧
    (∀ j, i + 1 ≤ j → j < wordEnd chars (i + 1) → ∃ c, chars[j]? = some c ∧ isTagChar c = true) ∧
    (∀ c, chars[wordEnd chars (i + 1)]? = some c → c ≠ '_') ∧
    (∀ k, trailingUnderscoreStart chars (i + 1) (wordEnd chars (i + 1)) ≤ k → k < wordEnd chars (i + 1) →
      chars[k]? = some '_') := by
  obtain ⟨hw1, hw2, hw3⟩ := wordEndFuel_spec chars (chars.length - (i + 1)) (i + 1)
  have hw2' := hw2 (Nat.le_refl _)
  unfold wordEnd
  have ht := trimTrailing_spec chars (i + 1) (wordEndFuel chars (chars.length - (i + 1)) (i + 1) - (i + 1))
    (wordEndFuel chars (chars.length - (i + 1)) (i + 1)) hw3 (Nat.le_refl _)
  unfold trailingUnderscoreStart
  refine ⟨ht.1, ht.2.1, hw1, fun c hc h => ?_, ht.2.2.1⟩
  subst h
  have := hw2' '_' hc
  simp [isTagChar] at this

theorem tag_lands (tokens : Bool) (chars : List Char) (f i : Nat) (br : List BracketOpener)
    (D : List DelimRun) (out : List InlineSpan) (hf : chars.length < f + 1 + i)
    (P : Nat → Bool) (mk : Nat → InlineSpan) (hk : ∀ s, isEmphasisKind (mk s).kind = false) (cl : Bool) :
    ∃ f' Δ out',
      (if P (if cl = true then trailingUnderscoreStart chars (i + 1) (wordEnd chars (i + 1))
          else wordEnd chars (i + 1)) = true then
        scanLoopFuel .correct tokens chars f
          (if cl = true then trailingUnderscoreStart chars (i + 1) (wordEnd chars (i + 1))
            else wordEnd chars (i + 1)) br D
          (mk (if cl = true then trailingUnderscoreStart chars (i + 1) (wordEnd chars (i + 1))
            else wordEnd chars (i + 1)) :: out)
      else scanLoopFuel .correct tokens chars f (i + 1) br D out) =
        scanLoopFuel .correct tokens chars f' (wordEnd chars (i + 1)) br (D ++ Δ) out' ∧
      (∀ d ∈ Δ, i < d.start) ∧ (∀ z ∈ out', z ∈ out ∨ isEmphasisKind z.kind = false) ∧
      f + 1 + i ≤ f' + wordEnd chars (i + 1) ∧ f' ≤ f := by
  obtain ⟨h1, h2, h3, h4, _⟩ := word_facts chars i
  have hs : i + 1 ≤ (if cl = true then trailingUnderscoreStart chars (i + 1) (wordEnd chars (i + 1))
      else wordEnd chars (i + 1)) ∧ (if cl = true then trailingUnderscoreStart chars (i + 1)
      (wordEnd chars (i + 1)) else wordEnd chars (i + 1)) ≤ wordEnd chars (i + 1) := by
    split <;> omega
  generalize (if cl = true then trailingUnderscoreStart chars (i + 1) (wordEnd chars (i + 1))
    else wordEnd chars (i + 1)) = s at hs ⊢
  split
  · obtain ⟨f', Δ, heq, hΔ, hf', hle⟩ := word_walk tokens chars _ h4 br (mk s :: out) _ s f D rfl hs.2
      (fun j hj1 hj2 => h3 j (by omega) hj2) (by omega)
    refine ⟨f', Δ, mk s :: out, heq, fun d hd => by have := hΔ d hd; omega, ?_, by omega, hle⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inr (hk s)
    · exact Or.inl hz
  · obtain ⟨f', Δ, heq, hΔ, hf', hle⟩ := word_walk tokens chars _ h4 br out _ (i + 1) f D rfl
      (by omega) (fun j hj1 hj2 => h3 j hj1 hj2) (by omega)
    exact ⟨f', Δ, out, heq, fun d hd => by have := hΔ d hd; omega, fun z hz => Or.inl hz, by omega, hle⟩

theorem hash_lands (tokens : Bool) (chars : List Char) (f i : Nat) (br : List BracketOpener)
    (D : List DelimRun) (out : List InlineSpan) (hc : chars[i]? = some '#')
    (hb : boundaryBefore EmphasisPolicy.correct.boundarySkipsDelims chars i = true)
    (hf : chars.length < f + 1 + i) :
    ∃ f' Δ out', scanLoopFuel .correct tokens chars (f + 1) i br D out =
        scanLoopFuel .correct tokens chars f' (wordEnd chars (i + 1)) br (D ++ Δ) out' ∧
      (∀ d ∈ Δ, i < d.start) ∧ (∀ z ∈ out', z ∈ out ∨ isEmphasisKind z.kind = false) ∧
      f + 1 + i ≤ f' + wordEnd chars (i + 1) ∧ f' ≤ f := by
  have hres : EmphasisPolicy.correct.respectAtomicPrecedence = true := rfl
  rw [scanLoopFuel.eq_def]
  dsimp only
  rw [hc]
  simp only [hb, hres, ↓reduceIte, Bool.false_eq_true, Bool.and_true,
    show ('#' == '\\') = false by decide, show ('#' == '`') = false by decide,
    show ('#' == '$') = false by decide, show ('#' == '<') = false by decide,
    show ('#' == '[') = false by decide, show ('#' == '!') = false by decide,
    show ('#' == ']') = false by decide, show ('#' == '#') = true by decide, Bool.false_and]
  exact tag_lands tokens chars f i br D out hf (sliceHasLetter chars (i + 1))
    (fun s => { kind := .tag, span := ⟨i, s⟩, content := ⟨i + 1, s⟩, marker := none }) (fun _ => rfl) _

theorem bang_lands (tokens : Bool) (chars : List Char) (f i : Nat) (br : List BracketOpener)
    (D : List DelimRun) (out : List InlineSpan) (hc : chars[i]? = some '!')
    (hn : ¬ chars[i + 1]? = some '[')
    (hb : (tokens && boundaryBefore EmphasisPolicy.correct.boundarySkipsDelims chars i) = true)
    (hf : chars.length < f + 1 + i) :
    ∃ f' Δ out', scanLoopFuel .correct tokens chars (f + 1) i br D out =
        scanLoopFuel .correct tokens chars f' (wordEnd chars (i + 1)) br (D ++ Δ) out' ∧
      (∀ d ∈ Δ, i < d.start) ∧ (∀ z ∈ out', z ∈ out ∨ isEmphasisKind z.kind = false) ∧
      f + 1 + i ≤ f' + wordEnd chars (i + 1) ∧ f' ≤ f := by
  have hres : EmphasisPolicy.correct.respectAtomicPrecedence = true := rfl
  have hn' : (chars[i + 1]? == some '[') = false := by simpa using hn
  rw [scanLoopFuel.eq_def]
  dsimp only
  rw [hc]
  simp only [hb, hres, hn', ↓reduceIte, Bool.false_eq_true, Bool.true_and,
    show ('!' == '\\') = false by decide, show ('!' == '`') = false by decide,
    show ('!' == '$') = false by decide, show ('!' == '<') = false by decide,
    show ('!' == '[') = false by decide, show ('!' == '!') = true by decide,
    show ('!' == ']') = false by decide, Bool.and_false]
  exact tag_lands tokens chars f i br D out hf (isPriorityWord chars (i + 1))
    (fun s => { kind := .priority, span := ⟨i, s⟩, content := ⟨i, s⟩, marker := none }) (fun _ => rfl) _

def GSP (r : Nat) (c1 c2 : DelimRun) (tokens : Bool) (chars : List Char) (fuel : Nat) : Prop :=
  ∀ i br1 D1 out1, ∀ A B1, D1 = A ++ c1 :: B1 → ∀ f2 br2 B2 out2,
    chars.length < fuel + i → chars.length < f2 + i → r < i →
    (∀ d ∈ A, d.start + d.len < r) → (∀ d ∈ B1, r < d.start) → BrRel A.length br1 br2 →
    ∀ x ∈ scanLoopFuel .correct tokens chars fuel i br1 D1 out1,
      isEmphasisKind x.kind = true → x.content.stop = r → x ∉ out1 →
      ∃ y ∈ scanLoopFuel .correct tokens chars f2 i br2 (A ++ c2 :: B2) out2, uEmph r y

theorem gs_land (r : Nat) (c1 c2 : DelimRun) (tokens : Bool) (chars : List Char) (fuel i e g : Nat)
    (IHN : ∀ f < fuel + 1, GSP r c1 c2 tokens chars f) (A B1 B2 : List DelimRun)
    (br1 br2 : List BracketOpener) (out1 out2 : List InlineSpan)
    (hf1 : chars.length < fuel + 1 + i) (hf2 : chars.length < g + 1 + i) (hri : r < i)
    (hA : ∀ d ∈ A, d.start + d.len < r) (hB : ∀ d ∈ B1, r < d.start) (hbr : BrRel A.length br1 br2)
    (x : InlineSpan) (hx0 : x ∈ scanLoopFuel .correct tokens chars (fuel + 1) i br1 (A ++ c1 :: B1) out1)
    (he : isEmphasisKind x.kind = true) (hs' : x.content.stop = r) (hn : x ∉ out1)
    (L : ∀ f br D out, chars.length < f + 1 + i → ∃ f' Δ out',
      scanLoopFuel .correct tokens chars (f + 1) i br D out =
        scanLoopFuel .correct tokens chars f' e br (D ++ Δ) out' ∧
      (∀ d ∈ Δ, i < d.start) ∧ (∀ z ∈ out', z ∈ out ∨ isEmphasisKind z.kind = false) ∧
      f + 1 + i ≤ f' + e ∧ f' ≤ f) :
    ∃ y ∈ scanLoopFuel .correct tokens chars (g + 1) i br2 (A ++ c2 :: B2) out2, uEmph r y := by
  obtain ⟨f1', Δ1, out1', heq1, hΔ1, hout1, hfl1, hle1⟩ := L fuel br1 _ out1 hf1
  obtain ⟨f2', Δ2, out2', heq2, hΔ2, _, hfl2, _⟩ := L g br2 _ out2 hf2
  rw [heq1] at hx0
  rw [heq2]
  have hy := IHN f1' (by omega) e br1 _ out1' A (B1 ++ Δ1) (by simp) f2' br2 (B2 ++ Δ2) out2'
    (by omega) (by omega) (by omega) hA
    (fun d hd => by
      rcases List.mem_append.mp hd with hd | hd
      · exact hB d hd
      · have := hΔ1 d hd; omega) hbr x hx0 he hs'
    (fun hm => by
      rcases hout1 x hm with h | h
      · exact hn h
      · rw [h] at he; cases he)
  simpa using hy

theorem gs_core (r : Nat) (c1 c2 : DelimRun) (hs : SameRun c1 c2) (hcr : c1.start = r)
    (hch : c1.ch = .underscore) (tokens : Bool) (chars : List Char) :
    ∀ fuel i br1 D1 out1, (∀ f < fuel, GSP r c1 c2 tokens chars f) →
      ∀ A B1, D1 = A ++ c1 :: B1 → ∀ f2 br2 B2 out2,
        chars.length < fuel + i → chars.length < f2 + i → r < i →
        (∀ d ∈ A, d.start + d.len < r) → (∀ d ∈ B1, r < d.start) → BrRel A.length br1 br2 →
        ∀ x ∈ scanLoopFuel .correct tokens chars fuel i br1 D1 out1,
          isEmphasisKind x.kind = true → x.content.stop = r → x ∉ out1 →
          ∃ y ∈ scanLoopFuel .correct tokens chars f2 i br2 (A ++ c2 :: B2) out2, uEmph r y := by
  intro fuel i br1 D1 out1
  fun_induction scanLoopFuel .correct tokens chars fuel i br1 D1 out1
  all_goals intro IHN A B1 hD f2 br2 B2 out2 hf1 hf2 hri hA hB hbr x hx he hs' hn
  · subst hD
    rw [scan_at_end tokens chars f2 _ br2 _ out2 (by omega)]
    exact finish_sim r c1 c2 hs hcr hch A B1 B2 _ out2 hA hB x hx he hs' hn
  · next fuel i brackets delims out hnone =>
    subst hD
    rw [scan_at_end tokens chars f2 _ br2 _ out2 (List.getElem?_eq_none_iff.mp hnone)]
    exact finish_sim r c1 c2 hs hcr hch A B1 B2 _ out2 hA hB x hx he hs' hn
  · next fuel i brackets delims out c hc hbs step ih =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by omega⟩
    have hstep : 1 ≤ step := by
      simp only [step, EmphasisPolicy.correct, ↓reduceIte]; unfold escapedLen; split <;> (try split) <;> omega
    unfold scanLoopFuel
    rw [hc]
    simp only [hbs, ↓reduceIte]
    exact ih (fun f hf => IHN f (by omega)) A B1 hD g br2 B2 out2 (by omega) (by omega) (by omega) hA hB hbr x hx he hs' hn
  · next fuel i brackets delims out c hc h0 hbt openLen close hcl item next ih =>
    have hget : chars[i]? = some '`' := by rw [hc, beq_iff_eq.mp hbt]
    have ⟨hpos, _, _⟩ := runLen_bounds chars i '`' hget
    have ⟨hcl1, _⟩ := findCodeCloseFuel_bounds chars openLen _ (i + openLen) close hcl
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    unfold scanLoopFuel
    rw [hc]
    simp only [openLen] at hcl
    simp only [h0, hbt, ↓reduceIte, hcl]
    exact ih (fun f hf => IHN f (by omega)) A B1 hD g br2 B2 _ (by simp [next, EmphasisPolicy.correct]; omega)
      (by simp [next, EmphasisPolicy.correct]; omega) (by simp [next, EmphasisPolicy.correct]; omega)
      hA hB hbr x hx he hs' (notin_item x item out (by rfl) he hn)
  · next fuel i brackets delims out c hc h0 hbt openLen hcl ih =>
    have hget : chars[i]? = some '`' := by rw [hc, beq_iff_eq.mp hbt]
    have ⟨hpos, _, _⟩ := runLen_bounds chars i '`' hget
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    unfold scanLoopFuel
    rw [hc]
    simp only [openLen] at hcl
    simp only [h0, hbt, ↓reduceIte, hcl]
    exact ih (fun f hf => IHN f (by omega)) A B1 hD g br2 B2 _ (by omega) (by omega) (by omega) hA hB hbr x hx he hs' hn
  · next fuel i brackets delims out c hc h0 h1 hd h2 close hcl item next ih =>
    have ⟨hcl1, _⟩ := findDisplayMathCloseFuel_bounds chars _ (i + 2) close hcl
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    unfold scanLoopFuel
    rw [hc]
    simp only [h0, h1, hd, h2, ↓reduceIte, hcl]
    exact ih (fun f hf => IHN f (by omega)) A B1 hD g br2 B2 _ (by simp [next, EmphasisPolicy.correct]; omega)
      (by simp [next, EmphasisPolicy.correct]; omega) (by simp [next, EmphasisPolicy.correct]; omega)
      hA hB hbr x hx he hs' (notin_item x item out (by rfl) he hn)
  · next fuel i brackets delims out c hc h0 h1 hd h2 hcl ih =>
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    unfold scanLoopFuel
    rw [hc]
    simp only [h0, h1, hd, h2, ↓reduceIte, hcl]
    exact ih (fun f hf => IHN f (by omega)) A B1 hD g br2 B2 _ (by omega) (by omega) (by omega) hA hB hbr x hx he hs' hn
  · next fuel i brackets delims out c hc h0 h1 hd h2 nc hnc hws ih =>
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    unfold scanLoopFuel
    rw [hc]
    rw [hnc] at h2
    simp only [h0, h1, hd, h2, ↓reduceIte, Bool.false_eq_true, hnc, hws]
    exact ih (fun f hf => IHN f (by omega)) A B1 hD g br2 B2 _ (by omega) (by omega) (by omega) hA hB hbr x hx he hs' hn
  · next fuel i brackets delims out c hc h0 h1 hd h2 nc hnc hws close hcl item next ih =>
    have ⟨hcl1, _⟩ := findInlineMathCloseFuel_bounds chars _ (i + 1) close hcl
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    unfold scanLoopFuel
    rw [hc]
    rw [hnc] at h2
    simp only [h0, h1, hd, h2, ↓reduceIte, Bool.false_eq_true, hnc, hws, hcl]
    exact ih (fun f hf => IHN f (by omega)) A B1 hD g br2 B2 _ (by simp [next, EmphasisPolicy.correct]; omega)
      (by simp [next, EmphasisPolicy.correct]; omega) (by simp [next, EmphasisPolicy.correct]; omega)
      hA hB hbr x hx he hs' (notin_item x item out (by rfl) he hn)
  · next fuel i brackets delims out c hc h0 h1 hd h2 nc hnc hws hcl ih =>
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    unfold scanLoopFuel
    rw [hc]
    rw [hnc] at h2
    simp only [h0, h1, hd, h2, ↓reduceIte, Bool.false_eq_true, hnc, hws, hcl]
    exact ih (fun f hf => IHN f (by omega)) A B1 hD g br2 B2 _ (by omega) (by omega) (by omega) hA hB hbr x hx he hs' hn
  · next fuel i brackets delims out c hc h0 h1 hd h2 hnone ih =>
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    unfold scanLoopFuel
    rw [hc]
    simp only [h0, h1, hd, ↓reduceIte, hnone]
    exact ih (fun f hf => IHN f (by omega)) A B1 hD g br2 B2 _ (by omega) (by omega) (by omega) hA hB hbr x hx he hs' hn
  · next fuel i brackets delims out c hc h0 h1 h2 hl stop ha item next ih =>
    have ⟨ha1, _⟩ := autolinkEnd_bounds chars i stop ha
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    unfold scanLoopFuel
    rw [hc]
    simp only [h0, h1, h2, hl, ↓reduceIte, ha]
    exact ih (fun f hf => IHN f (by omega)) A B1 hD g br2 B2 _ (by simp [next, EmphasisPolicy.correct]; omega)
      (by simp [next, EmphasisPolicy.correct]; omega) (by simp [next, EmphasisPolicy.correct]; omega)
      hA hB hbr x hx he hs' (notin_item x item out (by rfl) he hn)
  · next fuel i brackets delims out c hc h0 h1 h2 hl ha stop he' item next ih =>
    have he'' : emailAutolinkEnd chars i = some stop := by simpa [EmphasisPolicy.correct] using he'
    have ⟨he1, _⟩ := emailAutolinkEnd_bounds chars i stop he''
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    unfold scanLoopFuel
    rw [hc]
    simp only [h0, h1, h2, hl, ↓reduceIte, ha, he']
    exact ih (fun f hf => IHN f (by omega)) A B1 hD g br2 B2 _ (by simp [next, EmphasisPolicy.correct]; omega)
      (by simp [next, EmphasisPolicy.correct]; omega) (by simp [next, EmphasisPolicy.correct]; omega)
      hA hB hbr x hx he hs' (notin_item x item out (by rfl) he hn)
  · next fuel i brackets delims out c hc h0 h1 h2 hl ha hem stop hh item next ih =>
    have ⟨hh1, _⟩ := htmlEnd_bounds chars i stop hh
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    unfold scanLoopFuel
    rw [hc]
    simp only [h0, h1, h2, hl, ↓reduceIte, ha, hem, hh]
    exact ih (fun f hf => IHN f (by omega)) A B1 hD g br2 B2 _ (by simp [next, EmphasisPolicy.correct]; omega)
      (by simp [next, EmphasisPolicy.correct]; omega) (by simp [next, EmphasisPolicy.correct]; omega)
      hA hB hbr x hx he hs' (notin_item x item out (by rfl) he hn)
  · next fuel i brackets delims out c hc h0 h1 h2 hl ha hem hh ih =>
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    unfold scanLoopFuel
    rw [hc]
    simp only [h0, h1, h2, hl, ↓reduceIte, ha, hem, hh]
    exact ih (fun f hf => IHN f (by omega)) A B1 hD g br2 B2 _ (by omega) (by omega) (by omega) hA hB hbr x hx he hs' hn
  · next fuel i brackets delims out c hc h0 h1 h2 h3 hd b ih =>
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    unfold scanLoopFuel
    rw [hc]
    simp only [h0, h1, h2, h3, hd, ↓reduceIte, Bool.false_eq_true]
    subst hD
    refine ih (fun f hf => IHN f (by omega)) A B1 rfl g _ B2 _ (by omega) (by omega) (by omega) hA hB
      (BrRel.cons ⟨rfl, rfl, rfl, Or.inr ⟨by simp [b], by simp⟩⟩ hbr) x hx he hs' hn
  · next fuel i brackets delims out c hc h0 h1 h2 h3 h4 hbang b ih =>
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    unfold scanLoopFuel
    rw [hc]
    simp only [h0, h1, h2, h3, h4, hbang, ↓reduceIte, Bool.false_eq_true]
    subst hD
    refine ih (fun f hf => IHN f (by omega)) A B1 rfl g _ B2 _ (by omega) (by omega) (by omega) hA hB
      (BrRel.cons ⟨rfl, rfl, rfl, Or.inr ⟨by simp [b], by simp⟩⟩ hbr) x hx he hs' hn
  · next fuel i delims out c hc h0 h1 h2 h3 h4 h5 hd ih =>
    cases hbr
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    unfold scanLoopFuel
    rw [hc]
    simp only [h0, h1, h2, h3, h4, h5, hd, ↓reduceIte, Bool.false_eq_true]
    exact ih (fun f hf => IHN f (by omega)) A B1 hD g [] B2 _ (by omega) (by omega) (by omega) hA hB BrRel.nil x hx he hs' hn
  · next fuel i delims out c hc h0 h1 h2 h3 h4 h5 hd opener rest hact ih =>
    cases hbr with
    | cons hp hrest =>
    obtain ⟨_, _, hpa, _⟩ := hp
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    unfold scanLoopFuel
    rw [hc]
    simp only [h0, h1, h2, h3, h4, h5, hd, ↓reduceIte, Bool.false_eq_true, ← hpa, hact]
    exact ih (fun f hf => IHN f (by omega)) A B1 hD g _ B2 _ (by omega) (by omega) (by omega) hA hB hrest x hx he hs' hn
  · next fuel i delims out c hc h0 h1 h2 h3 h4 h5 hd opener rest hact hdest ih =>
    cases hbr with
    | cons hp hrest =>
    obtain ⟨_, _, hpa, _⟩ := hp
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    unfold scanLoopFuel
    rw [hc]
    simp only [h0, h1, h2, h3, h4, h5, hd, ↓reduceIte, Bool.false_eq_true, ← hpa, hact, hdest]
    exact ih (fun f hf => IHN f (by omega)) A B1 hD g _ B2 _ (by omega) (by omega) (by omega) hA hB hrest x hx he hs' hn
  · next fuel i delims out c hc h0 h1 h2 h3 h4 h5 hd opener rest hact destEnd hdest linkStart linkItem rest' next hscope below above labelEmph ih =>
    have ⟨hd1, _⟩ := destinationEnd_bounds .correct chars (i + 1) destEnd hdest
    cases hbr with
    | cons hp hrest =>
    rename_i y ys
    obtain ⟨_, hpim, hpa, hpd⟩ := hp
    have hsc : EmphasisPolicy.correct.scopeLinkLabels = true := rfl
    have hres : EmphasisPolicy.correct.resumeAtDestEnd = true := rfl
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    unfold scanLoopFuel
    rw [hc]
    simp only [h0, h1, h2, h3, h4, h5, hd, ↓reduceIte, Bool.false_eq_true, ← hpa, hact, hdest, hsc, hres]
    have hnext : next = destEnd := by simp [next, hres]
    have hrel : BrRel A.length rest' (if y.image then ys else deactivateLinks ys) := by
      simp only [rest', ← hpim]
      split
      · exact hrest
      · exact brRel_deactivate _ _ _ hrest
    subst hD
    rcases hpd with ⟨hk, hkn⟩ | ⟨hk1, hk2⟩
    · have hbelow : below = A.take opener.delimStackLen := take_low A B1 c1 _ hkn
      have habove : above = A.drop opener.delimStackLen ++ c1 :: B1 := drop_low A B1 c1 _ hkn
      have hQ : ∀ d ∈ below, QR r d := by
        intro d hd'
        rw [hbelow] at hd'
        exact Or.inl (hA d (List.mem_of_mem_take hd'))
      have hmem := scan_noNew r tokens chars fuel next rest' below _ hQ (by omega) x hx he hs'
      simp only [List.mem_append, List.mem_cons] at hmem
      rcases hmem with hl | rfl | hl
      · have hl' : x ∈ (processEmphasisWith .correct (A.drop opener.delimStackLen ++ c1 :: B1)).2 := by
          rw [← habove]; exact hl
        obtain ⟨z, hz, hu⟩ := pe_with_sim r c1 c2 hs hcr hch _ B1 B2
          (fun d hd' => hA d (List.mem_of_mem_drop hd')) hB ⟨x, hl', he, hs'⟩
        refine ⟨z, scan_mono tokens chars g _ _ _ _ z (List.mem_append_left _ ?_), hu⟩
        rw [← hk, drop_low A B2 c2 _ hkn]
        exact hz
      · simp [linkItem, isEmphasisKind] at he
      · exact absurd hl hn
    · have hbelow : below = A ++ c1 :: B1.take (opener.delimStackLen - A.length - 1) := take_mid A B1 c1 _ hk1
      have habove : above = B1.drop (opener.delimStackLen - A.length - 1) := drop_mid A B1 c1 _ hk1
      have hnl : x ∉ labelEmph := by
        intro hl
        have hl' : x ∈ (processEmphasisFuel .correct ((totalDelimChars above + 1) * (above.length + 1)) above 0 []).2 := hl
        rcases pe_after r _ above 0 [] (pinv_all r above (fun d hd' => by
            rw [habove] at hd'; exact Or.inr (hB d (List.mem_of_mem_drop hd'))) 0) x hl' with h' | h'
        · cases h'
        · exact h' hs'
      rw [take_mid A B2 c2 _ hk2]
      exact ih (fun f hf => IHN f (by omega)) A _ hbelow g _ _ _ (by omega) (by omega) (by omega) hA
        (fun d hd' => hB d (List.mem_of_mem_take hd')) hrel x hx he hs' (by
          simp only [List.mem_append, List.mem_cons, not_or]
          exact ⟨hnl, fun h => by rw [h] at he; simp [linkItem, isEmphasisKind] at he, hn⟩)
  · next hsc _ => simp [EmphasisPolicy.correct] at hsc
  · next fuel i brackets delims out c hc h0 h1 h2 h3 h4 h5 h6 hb rawStop r' cand closes stop hword item next _ _ =>
    have hx0 : x ∈ scanLoopFuel .correct tokens chars (fuel + 1) i brackets delims out := by
      rw [scanLoopFuel.eq_def]; dsimp only; rw [hc]
      simp only [h0, h1, h2, h3, h4, h5, h6, hb, ↓reduceIte, Bool.false_eq_true]
      show x ∈ (if isPriorityWord chars (i + 1) stop = true then
        scanLoopFuel .correct tokens chars fuel next brackets delims (item :: out)
        else scanLoopFuel .correct tokens chars fuel (i + 1) brackets delims out)
      simp only [hword, ↓reduceIte]
      exact hx
    have hc' : c = '!' := by simp only [Bool.and_eq_true, beq_iff_eq] at hb; exact hb.1.1
    subst hc'
    have hb' : (tokens && boundaryBefore EmphasisPolicy.correct.boundarySkipsDelims chars i) = true := by
      simpa using hb
    have hn' : ¬ chars[i + 1]? = some '[' := by simpa using h5
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    subst hD
    exact gs_land r c1 c2 tokens chars fuel i _ g IHN A B1 B2 _ br2 out out2 hf1 hf2 hri hA hB hbr x hx0
      he hs' hn (fun f br D out hf => bang_lands tokens chars f i br D out hc hn' hb' hf)
  · next fuel i brackets delims out c hc h0 h1 h2 h3 h4 h5 h6 hb rawStop r' cand closes stop hword _ _ =>
    have hx0 : x ∈ scanLoopFuel .correct tokens chars (fuel + 1) i brackets delims out := by
      rw [scanLoopFuel.eq_def]; dsimp only; rw [hc]
      simp only [h0, h1, h2, h3, h4, h5, h6, hb, ↓reduceIte, Bool.false_eq_true]
      show x ∈ (if isPriorityWord chars (i + 1) stop = true then
        scanLoopFuel .correct tokens chars fuel
          (if EmphasisPolicy.correct.respectAtomicPrecedence = true then stop else i + 1) brackets delims
          ({ kind := .priority, span := ⟨i, stop⟩, content := ⟨i, stop⟩, marker := none } :: out)
        else scanLoopFuel .correct tokens chars fuel (i + 1) brackets delims out)
      simp only [hword, ↓reduceIte, Bool.false_eq_true]
      exact hx
    have hc' : c = '!' := by simp only [Bool.and_eq_true, beq_iff_eq] at hb; exact hb.1.1
    subst hc'
    have hb' : (tokens && boundaryBefore EmphasisPolicy.correct.boundarySkipsDelims chars i) = true := by
      simpa using hb
    have hn' : ¬ chars[i + 1]? = some '[' := by simpa using h5
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    subst hD
    exact gs_land r c1 c2 tokens chars fuel i _ g IHN A B1 B2 _ br2 out out2 hf1 hf2 hri hA hB hbr x hx0
      he hs' hn (fun f br D out hf => bang_lands tokens chars f i br D out hc hn' hb' hf)
  · next fuel i brackets delims out c hc h0 h1 h2 h3 h4 h5 h6 h7 hb rawStop r' cand closes stop hword item next _ _ =>
    have hx0 : x ∈ scanLoopFuel .correct tokens chars (fuel + 1) i brackets delims out := by
      rw [scanLoopFuel.eq_def]; dsimp only; rw [hc]
      simp only [h0, h1, h2, h3, h4, h5, h6, h7, hb, ↓reduceIte, Bool.false_eq_true]
      show x ∈ (if sliceHasLetter chars (i + 1) stop = true then
        scanLoopFuel .correct tokens chars fuel next brackets delims (item :: out)
        else scanLoopFuel .correct tokens chars fuel (i + 1) brackets delims out)
      simp only [hword, ↓reduceIte]
      exact hx
    have hc' : c = '#' := by simp only [Bool.and_eq_true, beq_iff_eq] at hb; exact hb.1
    subst hc'
    have hb' : boundaryBefore EmphasisPolicy.correct.boundarySkipsDelims chars i = true := by
      simpa using hb
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    subst hD
    exact gs_land r c1 c2 tokens chars fuel i _ g IHN A B1 B2 _ br2 out out2 hf1 hf2 hri hA hB hbr x hx0
      he hs' hn (fun f br D out hf => hash_lands tokens chars f i br D out hc hb' hf)
  · next fuel i brackets delims out c hc h0 h1 h2 h3 h4 h5 h6 h7 hb rawStop r' cand closes stop hword _ _ =>
    have hx0 : x ∈ scanLoopFuel .correct tokens chars (fuel + 1) i brackets delims out := by
      rw [scanLoopFuel.eq_def]; dsimp only; rw [hc]
      simp only [h0, h1, h2, h3, h4, h5, h6, h7, hb, ↓reduceIte, Bool.false_eq_true]
      show x ∈ (if sliceHasLetter chars (i + 1) stop = true then
        scanLoopFuel .correct tokens chars fuel
          (if EmphasisPolicy.correct.respectAtomicPrecedence = true then stop else i + 1) brackets delims
          ({ kind := .tag, span := ⟨i, stop⟩, content := ⟨i + 1, stop⟩, marker := none } :: out)
        else scanLoopFuel .correct tokens chars fuel (i + 1) brackets delims out)
      simp only [hword, ↓reduceIte, Bool.false_eq_true]
      exact hx
    have hc' : c = '#' := by simp only [Bool.and_eq_true, beq_iff_eq] at hb; exact hb.1
    subst hc'
    have hb' : boundaryBefore EmphasisPolicy.correct.boundarySkipsDelims chars i = true := by
      simpa using hb
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    subst hD
    exact gs_land r c1 c2 tokens chars fuel i _ g IHN A B1 B2 _ br2 out out2 hf1 hf2 hri hA hB hbr x hx0
      he hs' hn (fun f br D out hf => hash_lands tokens chars f i br D out hc hb' hf)
  · next fuel i brackets delims out c hc h0 h1 h2 h3 h4 h5 h6 h7 h8 hd nameEnd hname close hcl item next ih =>
    have ⟨hcl1, _⟩ := findTokenCloseFuel_bounds chars _ (nameEnd + 1) close hcl
    have hng : nameEnd > i + 1 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hname; exact hname.1
    simp only [nameEnd] at hname hcl
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    unfold scanLoopFuel
    rw [hc]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, hd, hname, hcl, ↓reduceIte, Bool.false_eq_true]
    exact ih (fun f hf => IHN f (by omega)) A B1 hD g br2 B2 _ (by simp [next, EmphasisPolicy.correct]; omega)
      (by simp [next, EmphasisPolicy.correct]; omega) (by simp [next, EmphasisPolicy.correct]; omega)
      hA hB hbr x hx he hs' (notin_item x item out (by rfl) he hn)
  · next fuel i brackets delims out c hc h0 h1 h2 h3 h4 h5 h6 h7 h8 hd nameEnd hname hcl ih =>
    simp only [nameEnd] at hname hcl
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    unfold scanLoopFuel
    rw [hc]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, hd, hname, hcl, ↓reduceIte, Bool.false_eq_true]
    exact ih (fun f hf => IHN f (by omega)) A B1 hD g br2 B2 _ (by omega) (by omega) (by omega)
      hA hB hbr x hx he hs' hn
  · next fuel i brackets delims out c hc h0 h1 h2 h3 h4 h5 h6 h7 h8 hd nameEnd hname ih =>
    simp only [nameEnd] at hname
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    unfold scanLoopFuel
    rw [hc]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, hd, hname, ↓reduceIte, Bool.false_eq_true]
    exact ih (fun f hf => IHN f (by omega)) A B1 hD g br2 B2 _ (by omega) (by omega) (by omega)
      hA hB hbr x hx he hs' hn
  · next fuel i brackets delims out c hc h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 hdelim dch len nb escaped co cc extraOut delims' ih =>
    have hcase : c = '*' ∨ c = '_' := by
      simp only [EmphasisPolicy.correct, Bool.false_and, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hdelim
      exact hdelim
    have ⟨hpos, _, _⟩ := runLen_bounds chars i c hc
    have hextra : extraOut = [] := by
      dsimp only [extraOut, EmphasisPolicy.correct]
      simp
    have hdl : delims' = if (pushedRun chars c i).canOpen || (pushedRun chars c i).canClose then
        delims ++ [pushedRun chars c i] else delims := by
      rcases hcase with rfl | rfl <;> rfl
    rw [hextra, List.nil_append] at ih
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    rw [scan_delim_step tokens chars g i br2 _ out2 c hc hcase]
    subst hD
    have hlen : len = runLen chars i c := rfl
    by_cases hp : ((pushedRun chars c i).canOpen || (pushedRun chars c i).canClose) = true
    · simp only [hp, ↓reduceIte] at hdl
      simp only [hp, ↓reduceIte]
      have := ih (fun f hf => IHN f (by omega)) A (B1 ++ [pushedRun chars c i]) (by rw [hdl]; simp) g br2
        (B2 ++ [pushedRun chars c i]) out2 (by omega) (by omega) (by omega) hA
        (fun d hd => by
          rcases List.mem_append.mp hd with hd | hd
          · exact hB d hd
          · simp only [List.mem_singleton] at hd; subst hd; simp [pushedRun]; omega)
        hbr x hx he hs' hn
      simpa [hlen] using this
    · simp only [hp, ↓reduceIte, Bool.false_eq_true] at hdl
      simp only [hp, ↓reduceIte, Bool.false_eq_true]
      have := ih (fun f hf => IHN f (by omega)) A B1 hdl g br2 B2 out2 (by omega) (by omega) (by omega)
        hA hB hbr x hx he hs' hn
      simpa [hlen] using this
  · next fuel i brackets delims out c hc h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 hdelim ih =>
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by have := (List.getElem?_eq_some_iff.mp hc).1; omega⟩
    unfold scanLoopFuel
    rw [hc]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hdelim, ↓reduceIte, Bool.false_eq_true]
    exact ih (fun f hf => IHN f (by omega)) A B1 hD g br2 B2 _ (by omega) (by omega) (by omega)
      hA hB hbr x hx he hs' hn

theorem gs_all (r : Nat) (c1 c2 : DelimRun) (hs : SameRun c1 c2) (hcr : c1.start = r)
    (hch : c1.ch = .underscore) (tokens : Bool) (chars : List Char) :
    ∀ fuel, GSP r c1 c2 tokens chars fuel := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | _ n ih => exact fun i br1 D1 out1 => gs_core r c1 c2 hs hcr hch tokens chars n i br1 D1 out1 ih

theorem tail_close (tokens : Bool) (chars : List Char) (fuel i : Nat) (br : List BracketOpener)
    (D : List DelimRun) (out : List InlineSpan) (item : InlineSpan)
    (hfuel : chars.length < fuel + 1 + i) (hD : ∀ d ∈ D, d.start + d.len ≤ i)
    (hout : ∀ x ∈ out, isEmphasisKind x.kind = true → x.content.stop ≤ i)
    (hr : i + 1 < trailingUnderscoreStart chars (i + 1) (wordEnd chars (i + 1)))
    (hlt : trailingUnderscoreStart chars (i + 1) (wordEnd chars (i + 1)) < wordEnd chars (i + 1))
    (hcc : (tailCandidate .correct chars (trailingUnderscoreStart chars (i + 1) (wordEnd chars (i + 1)))
      (wordEnd chars (i + 1))).canClose = true)
    (hem : emphasisClosesAt (trailingUnderscoreStart chars (i + 1) (wordEnd chars (i + 1)))
      (scanLoopFuel .correct tokens chars fuel (wordEnd chars (i + 1)) br
        (D ++ [tailCandidate .correct chars (trailingUnderscoreStart chars (i + 1) (wordEnd chars (i + 1)))
          (wordEnd chars (i + 1))]) out) = true) :
    ∃ e ∈ scanLoopFuel .correct tokens chars fuel
      (trailingUnderscoreStart chars (i + 1) (wordEnd chars (i + 1))) br D (item :: out),
      uEmph (trailingUnderscoreStart chars (i + 1) (wordEnd chars (i + 1))) e := by
  obtain ⟨_, _, h3, h4, h5⟩ := word_facts chars i
  generalize hraw : wordEnd chars (i + 1) = raw at *
  generalize hrr : trailingUnderscoreStart chars (i + 1) raw = r at *
  have hu : chars[r]? = some '_' := h5 r (Nat.le_refl _) hlt
  have hlen : raw ≤ chars.length := by
    obtain ⟨c, hc, _⟩ := h3 (raw - 1) (by omega) (by omega)
    have := (List.getElem?_eq_some_iff.mp hc).1
    omega
  have hrun : runLen chars r '_' = raw - r :=
    runLen_eq chars '_' r (raw - r) (fun j hj => h5 (r + j) (by omega) (by omega))
      (fun h => h4 '_' (by rwa [show r + (raw - r) = raw by omega] at h) rfl)
  obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 1 := ⟨fuel - 1, by omega⟩
  have hsame : SameRun (tailCandidate .correct chars r raw) (pushedRun chars '_' r) := by
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> simp [pushedRun, tailCandidate, hrun, delimOf]
  have hpush : (pushedRun chars '_' r).canClose = true := by rw [← hsame.2.2.2.2.2]; exact hcc
  rw [scan_delim_step tokens chars g r br D (item :: out) '_' hu (Or.inr rfl)]
  simp only [hpush, Bool.or_true, ↓reduceIte]
  rw [hrun, show r + (raw - r) = raw by omega]
  obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp hem
  simp only [Bool.and_eq_true, beq_iff_eq] at hxe
  exact gs_all r _ _ hsame rfl rfl tokens chars (g + 1) raw br _ out D [] (by simp) g br [] (item :: out)
    (by omega) (by omega) hlt (fun d hd => by have := hD d hd; omega) (by simp) (brRel_refl _ _) x hx hxe.1
    hxe.2 (fun hm => by have := hout x hm hxe.1; omega)

def Tagish (t : InlineSpan) : Prop := t.kind = .tag ∨ t.kind = .priority

theorem inv_item (out : List InlineSpan) (item : InlineSpan) (i next : Nat) (hle : i ≤ next)
    (hk : isEmphasisKind item.kind = false)
    (hout : ∀ x ∈ out, isEmphasisKind x.kind = true → x.content.stop ≤ i) :
    ∀ x ∈ item :: out, isEmphasisKind x.kind = true → x.content.stop ≤ next := by
  intro x hx he
  rcases List.mem_cons.mp hx with rfl | hx
  · rw [hk] at he; cases he
  · have := hout x hx he; omega

theorem notin_tag (t item : InlineSpan) (out : List InlineSpan) (hk : ¬ Tagish item) (ht : Tagish t)
    (hn : t ∉ out) : t ∉ item :: out := by
  intro h
  rcases List.mem_cons.mp h with rfl | h
  · exact hk ht
  · exact hn h

theorem finish_notag (D : List DelimRun) (out : List InlineSpan) (t : InlineSpan)
    (ht : t ∈ finishScan .correct D out) (hk : Tagish t) : t ∈ out := by
  have hfin : finishScan .correct D out = sortInlines (out.reverse ++ (processEmphasisWith .correct D).2) := rfl
  rw [hfin, mem_sortInlines', List.mem_append, List.mem_reverse] at ht
  rcases ht with h | h
  · exact h
  · have := labelEmph_kind D t h
    rcases hk with h' | h' <;> rw [h'] at this <;> cases this

theorem tag_main (tokens : Bool) (chars : List Char) :
    ∀ fuel i br D out, chars.length < fuel + i → (∀ d ∈ D, d.start + d.len ≤ i) →
      (∀ x ∈ out, isEmphasisKind x.kind = true → x.content.stop ≤ i) →
      ∀ t ∈ scanLoopFuel .correct tokens chars fuel i br D out, Tagish t →
        chars[t.span.stop]? = some '_' → t ∉ out →
        ∃ e ∈ scanLoopFuel .correct tokens chars fuel i br D out, uEmph t.span.stop e := by
  intro fuel i br D out
  fun_induction scanLoopFuel .correct tokens chars fuel i br D out
  all_goals intro hf hD hout t ht hk hu hn
  · exact absurd (finish_notag _ _ t ht hk) hn
  · exact absurd (finish_notag _ _ t ht hk) hn
  · next fuel i brackets delims out c hc hbs step ih =>
    have hstep : 1 ≤ step := by
      simp only [step, EmphasisPolicy.correct, ↓reduceIte]; unfold escapedLen; split <;> (try split) <;> omega
    exact ih (by omega) (fun d hd => by have := hD d hd; omega) (fun x hx he => by have := hout x hx he; omega) t ht hk hu hn
  · next fuel i brackets delims out c hc _ hbt openLen close hcl item next ih =>
    have hget : chars[i]? = some '`' := by rw [hc, beq_iff_eq.mp hbt]
    have ⟨hpos, _, _⟩ := runLen_bounds chars i '`' hget
    have ⟨hcl1, _⟩ := findCodeCloseFuel_bounds chars openLen _ (i + openLen) close hcl
    have hnx : i < next := by simp [next, EmphasisPolicy.correct]; omega
    exact ih (by omega) (fun d hd => by have := hD d hd; omega) (inv_item out item i next (by omega) rfl hout)
      t ht hk hu (notin_tag t item out (by simp [Tagish, item]) hk hn)
  · next fuel i brackets delims out c hc _ hbt openLen _ ih =>
    have hget : chars[i]? = some '`' := by rw [hc, beq_iff_eq.mp hbt]
    have ⟨hpos, _, _⟩ := runLen_bounds chars i '`' hget
    exact ih (by omega) (fun d hd => by have := hD d hd; omega) (fun x hx he => by have := hout x hx he; omega) t ht hk hu hn
  · next fuel i brackets delims out c hc _ _ _ h2 close hcl item next ih =>
    have ⟨hcl1, _⟩ := findDisplayMathCloseFuel_bounds chars _ (i + 2) close hcl
    have hnx : i < next := by simp [next, EmphasisPolicy.correct]; omega
    exact ih (by omega) (fun d hd => by have := hD d hd; omega) (inv_item out item i next (by omega) rfl hout)
      t ht hk hu (notin_tag t item out (by simp [Tagish, item]) hk hn)
  · next fuel i brackets delims out c hc _ _ _ h2 _ ih =>
    exact ih (by omega) (fun d hd => by have := hD d hd; omega) (fun x hx he => by have := hout x hx he; omega) t ht hk hu hn
  · next fuel i brackets delims out c hc _ _ hd _ _ _ _ ih =>
    exact ih (by omega) (fun d hd => by have := hD d hd; omega) (fun x hx he => by have := hout x hx he; omega) t ht hk hu hn
  · next fuel i brackets delims out c hc _ _ hd _ _ _ _ close hcl item next ih =>
    have ⟨hcl1, _⟩ := findInlineMathCloseFuel_bounds chars _ (i + 1) close hcl
    have hnx : i < next := by simp [next, EmphasisPolicy.correct]; omega
    exact ih (by omega) (fun d hd => by have := hD d hd; omega) (inv_item out item i next (by omega) rfl hout)
      t ht hk hu (notin_tag t item out (by simp [Tagish, item]) hk hn)
  · next fuel i brackets delims out c hc _ _ hd _ _ _ _ _ ih =>
    exact ih (by omega) (fun d hd => by have := hD d hd; omega) (fun x hx he => by have := hout x hx he; omega) t ht hk hu hn
  · next fuel i brackets delims out c hc _ _ hd _ _ ih =>
    exact ih (by omega) (fun d hd => by have := hD d hd; omega) (fun x hx he => by have := hout x hx he; omega) t ht hk hu hn
  · next fuel i brackets delims out c hc _ _ _ _ stop ha item next ih =>
    have ⟨ha1, _⟩ := autolinkEnd_bounds chars i stop ha
    have hnx : i < next := by simp [next, EmphasisPolicy.correct]; omega
    exact ih (by omega) (fun d hd => by have := hD d hd; omega) (inv_item out item i next (by omega) rfl hout)
      t ht hk hu (notin_tag t item out (by simp [Tagish, item]) hk hn)
  · next fuel i brackets delims out c hc _ _ _ _ _ stop he' item next ih =>
    have he'' : emailAutolinkEnd chars i = some stop := by simpa [EmphasisPolicy.correct] using he'
    have ⟨he1, _⟩ := emailAutolinkEnd_bounds chars i stop he''
    have hnx : i < next := by simp [next, EmphasisPolicy.correct]; omega
    exact ih (by omega) (fun d hd => by have := hD d hd; omega) (inv_item out item i next (by omega) rfl hout)
      t ht hk hu (notin_tag t item out (by simp [Tagish, item]) hk hn)
  · next fuel i brackets delims out c hc _ _ _ _ _ _ stop hh item next ih =>
    have ⟨hh1, _⟩ := htmlEnd_bounds chars i stop hh
    have hnx : i < next := by simp [next, EmphasisPolicy.correct]; omega
    exact ih (by omega) (fun d hd => by have := hD d hd; omega) (inv_item out item i next (by omega) rfl hout)
      t ht hk hu (notin_tag t item out (by simp [Tagish, item]) hk hn)
  · next fuel i brackets delims out c hc _ _ _ hd _ _ _ ih =>
    exact ih (by omega) (fun d hd => by have := hD d hd; omega) (fun x hx he => by have := hout x hx he; omega) t ht hk hu hn
  · next fuel i brackets delims out c hc _ _ _ _ hd b ih =>
    exact ih (by omega) (fun d hd => by have := hD d hd; omega) (fun x hx he => by have := hout x hx he; omega) t ht hk hu hn
  · next fuel i brackets delims out c hc _ _ _ _ _ hbang b ih =>
    exact ih (by omega) (fun d hd => by have := hD d hd; omega) (fun x hx he => by have := hout x hx he; omega) t ht hk hu hn
  · next fuel i delims out c hc _ _ _ _ _ _ hd ih =>
    exact ih (by omega) (fun d hd => by have := hD d hd; omega) (fun x hx he => by have := hout x hx he; omega) t ht hk hu hn
  · next fuel i delims out c hc _ _ _ _ _ _ hd opener rest _ ih =>
    exact ih (by omega) (fun d hd => by have := hD d hd; omega) (fun x hx he => by have := hout x hx he; omega) t ht hk hu hn
  · next fuel i delims out c hc _ _ _ _ _ _ hd opener rest _ _ ih =>
    exact ih (by omega) (fun d hd => by have := hD d hd; omega) (fun x hx he => by have := hout x hx he; omega) t ht hk hu hn
  · next fuel i delims out c hc _ _ _ _ _ _ _ opener rest _ destEnd hdest linkStart linkItem rest' next _ below above labelEmph ih =>
    have ⟨hd1, _⟩ := destinationEnd_bounds .correct chars (i + 1) destEnd hdest
    have hnx : next = destEnd := by simp [next, EmphasisPolicy.correct]
    have hlab : ∀ x ∈ labelEmph, x.content.stop ≤ i := by
      intro x hx
      false_or_by_contra
      rename_i hgt
      have hx' : x ∈ (processEmphasisFuel .correct ((totalDelimChars above + 1) * (above.length + 1))
          above 0 []).2 := hx
      rcases pe_after x.content.stop _ above 0 [] (pinv_all _ above (fun d hd => by
          have := hD d (List.mem_of_mem_drop hd); left; omega) 0) x hx' with h | h
      · cases h
      · exact h rfl
    refine ih (by omega) (fun d hd => by have := hD d (List.mem_of_mem_take hd); omega) ?_ t ht hk hu ?_
    · intro x hx he
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · have := hlab x hx; omega
      · simp [linkItem, isEmphasisKind] at he
      · have := hout x hx he; omega
    · simp only [List.mem_append, List.mem_cons, not_or]
      refine ⟨fun h => ?_, fun h => ?_, hn⟩
      · have := labelEmph_kind above t h
        rcases hk with h' | h' <;> rw [h'] at this <;> cases this
      · rw [h] at hk; rcases hk with h' | h' <;> simp [linkItem] at h'
  · next hsc _ => simp [EmphasisPolicy.correct] at hsc
  · next fuel i brackets delims out c hc h0 h1 h2 h3 h4 h5 h6 hb rawStop r' cand closes stop hword item next _ ih =>
    have htt : EmphasisPolicy.correct.tagTrailing = .closesOpen := rfl
    have hgt : i + 1 < stop := by
      simp only [isPriorityWord, Bool.or_eq_true] at hword
      rcases hword with (h | h) | h
      · exact sliceEqWord_gt chars (i + 1) _ 'h' ['i', 'g', 'h'] h
      · exact sliceEqWord_gt chars (i + 1) _ 'm' ['e', 'd'] h
      · exact sliceEqWord_gt chars (i + 1) _ 'l' ['o', 'w'] h
    have hnx : next = stop := by simp [next, EmphasisPolicy.correct]
    by_cases hti : t = item
    · subst hti
      obtain ⟨_, _, _, h4, _⟩ := word_facts chars i
      by_cases hcl : closes = true
      · have hst : stop = r' := by simp only [stop, hcl, ↓reduceIte]
        have hcl2 := hcl
        simp only [closes, htt, Bool.and_eq_true, decide_eq_true_eq] at hcl2
        obtain ⟨⟨⟨hlt, hcc⟩, hpw⟩, hem⟩ := hcl2
        have hr : i + 1 < r' := by
          have hpw' : isPriorityWord chars (i + 1) stop = true := by rw [hst]; exact hpw
          rw [← hst]
          revert hpw'
          generalize stop = stop'
          intro hword
          simp only [isPriorityWord, Bool.or_eq_true] at hword
          rcases hword with (h | h) | h
          · exact sliceEqWord_gt chars (i + 1) _ 'h' ['i', 'g', 'h'] h
          · exact sliceEqWord_gt chars (i + 1) _ 'm' ['e', 'd'] h
          · exact sliceEqWord_gt chars (i + 1) _ 'l' ['o', 'w'] h
        have key := tail_close tokens chars fuel i brackets delims out item hf hD hout hr hlt hcc hem
        show ∃ e ∈ scanLoopFuel .correct tokens chars fuel next brackets delims (item :: out), uEmph stop e
        rw [hnx, hst]
        exact key
      · have hst : stop = rawStop := by simp only [stop, hcl, ↓reduceIte, Bool.false_eq_true]
        have hu' : chars[stop]? = some '_' := hu
        rw [hst] at hu'
        exact absurd rfl (h4 '_' hu')
    · exact ih (by omega) (fun d hd => by have := hD d hd; omega)
        (inv_item out item i next (by omega) rfl hout) t ht hk hu
        (fun h => (List.mem_cons.mp h).elim hti hn)
  · next fuel i brackets delims out c hc h0 h1 h2 h3 h4 h5 h6 hb rawStop r' cand closes stop hword _ ih =>
    exact ih (by omega) (fun d hd => by have := hD d hd; omega) (fun x hx he => by have := hout x hx he; omega) t ht hk hu hn
  · next fuel i brackets delims out c hc h0 h1 h2 h3 h4 h5 h6 h7 hb rawStop r' cand closes stop hword item next _ ih =>
    have htt : EmphasisPolicy.correct.tagTrailing = .closesOpen := rfl
    have hgt : i + 1 < stop := by
      exact sliceHasLetter_gt chars (i + 1) _ hword
    have hnx : next = stop := by simp [next, EmphasisPolicy.correct]
    by_cases hti : t = item
    · subst hti
      obtain ⟨_, _, _, h4, _⟩ := word_facts chars i
      by_cases hcl : closes = true
      · have hst : stop = r' := by simp only [stop, hcl, ↓reduceIte]
        have hcl2 := hcl
        simp only [closes, htt, Bool.and_eq_true, decide_eq_true_eq] at hcl2
        obtain ⟨⟨⟨hlt, hcc⟩, hpw⟩, hem⟩ := hcl2
        have hr : i + 1 < r' := by
          have hpw' : sliceHasLetter chars (i + 1) stop = true := by rw [hst]; exact hpw
          rw [← hst]
          revert hpw'
          generalize stop = stop'
          intro hword
          exact sliceHasLetter_gt chars (i + 1) _ hword
        have key := tail_close tokens chars fuel i brackets delims out item hf hD hout hr hlt hcc hem
        show ∃ e ∈ scanLoopFuel .correct tokens chars fuel next brackets delims (item :: out), uEmph stop e
        rw [hnx, hst]
        exact key
      · have hst : stop = rawStop := by simp only [stop, hcl, ↓reduceIte, Bool.false_eq_true]
        have hu' : chars[stop]? = some '_' := hu
        rw [hst] at hu'
        exact absurd rfl (h4 '_' hu')
    · exact ih (by omega) (fun d hd => by have := hD d hd; omega)
        (inv_item out item i next (by omega) rfl hout) t ht hk hu
        (fun h => (List.mem_cons.mp h).elim hti hn)
  · next fuel i brackets delims out c hc h0 h1 h2 h3 h4 h5 h6 h7 hb rawStop r' cand closes stop hword _ ih =>
    exact ih (by omega) (fun d hd => by have := hD d hd; omega) (fun x hx he => by have := hout x hx he; omega) t ht hk hu hn
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ _ hd nameEnd hname close hcl item next ih =>
    have ⟨hcl1, _⟩ := findTokenCloseFuel_bounds chars _ (nameEnd + 1) close hcl
    have hng : nameEnd > i + 1 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hname; exact hname.1
    have hnx : i < next := by simp [next, EmphasisPolicy.correct]; omega
    exact ih (by omega) (fun d hd => by have := hD d hd; omega) (inv_item out item i next (by omega) rfl hout)
      t ht hk hu (notin_tag t item out (by simp [Tagish, item]) hk hn)
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ _ hd _ _ _ ih =>
    exact ih (by omega) (fun d hd => by have := hD d hd; omega) (fun x hx he => by have := hout x hx he; omega) t ht hk hu hn
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ _ hd _ _ ih =>
    exact ih (by omega) (fun d hd => by have := hD d hd; omega) (fun x hx he => by have := hout x hx he; omega) t ht hk hu hn
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ _ _ hdelim dch len nb escaped co cc extraOut delims' ih =>
    have ⟨hpos, _, _⟩ := runLen_bounds chars i c hc
    have hextra : extraOut = [] := by
      dsimp only [extraOut, EmphasisPolicy.correct]
      simp
    rw [hextra, List.nil_append] at ih
    refine ih (by omega) ?_ (fun x hx he => by have := hout x hx he; omega) t ht hk hu hn
    intro d hd
    rcases mem_ite_append_singleton' hd with hd | rfl
    · have := hD d hd; omega
    · simp only [len]; omega
  · next fuel i brackets delims out c hc h1 _ _ _ _ _ _ _ _ _ hdelim ih =>
    exact ih (by omega) (fun d hd => by have := hD d hd; omega) (fun x hx he => by have := hout x hx he; omega) t ht hk hu hn

theorem tag_trailing_sound_proof : TagTrailingSound .correct := by
  intro tokens chars t ht hk hu
  obtain ⟨e, he, h1, h2, h3⟩ := tag_main tokens chars (chars.length + 1) 0 [] [] [] (by omega) (by simp)
    (by simp) t ht hk hu (by simp)
  exact List.any_eq_true.mpr ⟨e, he, by simp [h1, h2, h3]⟩

end AnthologyParse.Inline
