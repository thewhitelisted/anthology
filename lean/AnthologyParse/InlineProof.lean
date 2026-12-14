import AnthologyParse.InlineSpec

namespace AnthologyParse.Inline

private theorem mem_ite_singleton' {α : Type} {P : Prop} [Decidable P] {x y : α}
    (h : x ∈ if P then [y] else []) : x = y := by
  by_cases hP : P
  · simp [hP] at h; exact h
  · simp [hP] at h

private theorem mem_ite_append_singleton' {α : Type} {b : Bool} {xs : List α} {x y : α}
    (h : x ∈ if b then xs ++ [y] else xs) : x ∈ xs ∨ x = y := by
  cases b <;> simp at h
  · exact Or.inl h
  · exact h

private theorem mem_ite_false' {α : Type} {b : Bool} {xs : List α} {x : α}
    (hb : b = false) (h : x ∈ if b = true then xs else []) : False := by
  simp [hb] at h

private theorem mem_insertInlineSorted' {x y : InlineSpan} {xs : List InlineSpan} :
    x ∈ insertInlineSorted y xs ↔ x = y ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertInlineSorted]
  | cons z zs ih =>
    unfold insertInlineSorted
    split
    · simp
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

private theorem mem_sortInlines' {x : InlineSpan} {xs : List InlineSpan} :
    x ∈ sortInlines xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sortInlines]
  | cons y ys ih =>
    simp only [sortInlines, mem_insertInlineSorted', List.mem_cons, ih]

private theorem runLenFuel_le (chars : List Char) (ch : Char) (fuel i : Nat) :
    i + runLenFuel chars ch fuel i ≤ max i chars.length ∧
    (chars.length - i ≤ fuel → chars[i + runLenFuel chars ch fuel i]? ≠ some ch) := by
  induction fuel generalizing i with
  | zero =>
    simp only [runLenFuel, Nat.add_zero]
    refine ⟨Nat.le_max_left _ _, fun hle => ?_⟩
    have hge : chars.length ≤ i := by omega
    rw [List.getElem?_eq_none hge]
    simp
  | succ f ih =>
    unfold runLenFuel
    cases hc : chars[i]? with
    | none =>
      simp only [Nat.add_zero]
      exact ⟨Nat.le_max_left _ _, fun _ => by simp [hc]⟩
    | some c =>
      have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
      dsimp only
      split
      · have ⟨h1, h2⟩ := ih (i + 1)
        refine ⟨by omega, fun hle => ?_⟩
        have h2' := h2 (by omega)
        have hidx : i + (1 + runLenFuel chars ch f (i + 1)) = (i + 1) + runLenFuel chars ch f (i + 1) := by omega
        rw [hidx]
        exact h2'
      · next hne =>
        simp only [Nat.add_zero]
        refine ⟨Nat.le_max_left _ _, fun _ => ?_⟩
        rw [hc]
        intro hEq
        injection hEq with hEq
        exact hne (beq_iff_eq.mpr hEq)

private theorem runLen_bounds (chars : List Char) (i : Nat) (ch : Char) (h : chars[i]? = some ch) :
    1 ≤ runLen chars i ch ∧
    i + runLen chars i ch ≤ chars.length ∧
    chars[i + runLen chars i ch]? ≠ some ch := by
  have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp h).1
  have ⟨h1, h2⟩ := runLenFuel_le chars ch (chars.length - i) i
  have hpos : 1 ≤ runLen chars i ch := by
    unfold runLen
    have hsub : ∃ k, chars.length - i = k + 1 := ⟨chars.length - i - 1, by omega⟩
    rcases hsub with ⟨k, hk⟩
    rw [hk]
    unfold runLenFuel
    rw [h]
    simp
  refine ⟨hpos, ?_, h2 (Nat.le_refl _)⟩
  unfold runLen
  omega

private theorem startsWithAt_nonempty_bounds (chars : List Char) (i : Nat) (c : Char) (cs : List Char)
    (h : startsWithAt chars i (c :: cs) = true) : i + (c :: cs).length ≤ chars.length := by
  induction cs generalizing i c with
  | nil =>
    simp only [startsWithAt, Bool.and_true, beq_iff_eq] at h
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp h).1
    simp; omega
  | cons c2 cs2 ih =>
    conv at h => lhs; unfold startsWithAt
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have := ih (i + 1) c2 h.2
    simp at this ⊢
    omega

private theorem skipWsFuel_bounds (chars : List Char) (fuel i : Nat) (hle : i ≤ chars.length) :
    i ≤ skipWsFuel chars fuel i ∧ skipWsFuel chars fuel i ≤ chars.length := by
  induction fuel generalizing i with
  | zero => exact ⟨Nat.le_refl _, hle⟩
  | succ f ih =>
    unfold skipWsFuel
    cases hc : chars[i]? with
    | none => exact ⟨Nat.le_refl _, hle⟩
    | some c =>
      have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
      dsimp only
      split
      · have ⟨h1, h2⟩ := ih (i + 1) (by omega)
        exact ⟨by omega, h2⟩
      · exact ⟨Nat.le_refl _, hle⟩

private theorem skipWs_bounds (chars : List Char) (i : Nat) (hle : i ≤ chars.length) :
    i ≤ skipWs chars i ∧ skipWs chars i ≤ chars.length :=
  skipWsFuel_bounds chars (chars.length - i) i hle

private theorem findSeqFuel_bounds (chars : List Char) (c : Char) (cs : List Char) (fuel i stop : Nat)
    (h : findSeqFuel chars (c :: cs) fuel i = some stop) :
    i + (c :: cs).length ≤ stop ∧ stop ≤ chars.length := by
  induction fuel generalizing i with
  | zero => cases h
  | succ f ih =>
    unfold findSeqFuel at h
    split at h
    · split at h
      · next _ hmatch =>
        injection h with h
        subst h
        exact ⟨Nat.le_refl _, startsWithAt_nonempty_bounds chars i c cs hmatch⟩
      · have ⟨h1, h2⟩ := ih (i + 1) h
        exact ⟨by omega, h2⟩
    · cases h

private theorem findSeq_bounds (chars : List Char) (c : Char) (cs : List Char) (i stop : Nat)
    (h : findSeq chars (c :: cs) i = some stop) :
    i + (c :: cs).length ≤ stop ∧ stop ≤ chars.length :=
  findSeqFuel_bounds chars c cs (chars.length - i) i stop h

private theorem findCodeCloseFuel_bounds (chars : List Char) (openLen fuel i close : Nat)
    (h : findCodeCloseFuel chars openLen fuel i = some close) :
    i ≤ close ∧ close + openLen ≤ chars.length := by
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
        have hget : chars[i]? = some '`' := by rw [hc, beq_iff_eq.mp heq]
        have ⟨_, hle, _⟩ := runLen_bounds chars i '`' hget
        split at h
        · next hlen =>
          injection h with h
          subst h
          rw [← beq_iff_eq.mp hlen]
          exact ⟨Nat.le_refl _, hle⟩
        · have ⟨h1, h2⟩ := ih (i + runLen chars i '`') h
          exact ⟨by omega, h2⟩
      · have ⟨h1, h2⟩ := ih (i + 1) h
        exact ⟨by omega, h2⟩

private theorem findDisplayMathCloseFuel_bounds (chars : List Char) (fuel i close : Nat)
    (h : findDisplayMathCloseFuel chars fuel i = some close) :
    i ≤ close ∧ close + 2 ≤ chars.length := by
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
      · have ⟨h1, h2⟩ := ih (i + 2) h; exact ⟨by omega, h2⟩
      · split at h
        · next hnext =>
          injection h with h
          have hlt : i + 1 < chars.length := (List.getElem?_eq_some_iff.mp (beq_iff_eq.mp hnext)).1
          omega
        · have ⟨h1, h2⟩ := ih (i + 1) h; exact ⟨by omega, h2⟩
      · have ⟨h1, h2⟩ := ih (i + 1) h; exact ⟨by omega, h2⟩

private theorem findInlineMathCloseFuel_bounds (chars : List Char) (fuel i close : Nat)
    (h : findInlineMathCloseFuel chars fuel i = some close) :
    i ≤ close ∧ close + 1 ≤ chars.length := by
  fun_induction findInlineMathCloseFuel chars fuel i with
  | case1 => cases h
  | case2 => cases h
  | case3 _ _ _ ih => have ⟨h1, h2⟩ := ih h; exact ⟨by omega, h2⟩
  | case4 _ i hc _ _ _ =>
    injection h with h
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    omega
  | case5 _ _ _ _ _ _ ih => have ⟨h1, h2⟩ := ih h; exact ⟨by omega, h2⟩
  | case6 _ _ _ _ _ _ ih => have ⟨h1, h2⟩ := ih h; exact ⟨by omega, h2⟩

private theorem autolinkSchemeEndFuel_bounds (chars : List Char) (fuel i : Nat) (hle : i ≤ chars.length) :
    i ≤ autolinkSchemeEndFuel chars fuel i ∧ autolinkSchemeEndFuel chars fuel i ≤ chars.length := by
  induction fuel generalizing i with
  | zero => exact ⟨Nat.le_refl _, hle⟩
  | succ f ih =>
    unfold autolinkSchemeEndFuel
    cases hc : chars[i]? with
    | none => exact ⟨Nat.le_refl _, hle⟩
    | some c =>
      have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
      dsimp only
      split
      · have ⟨h1, h2⟩ := ih (i + 1) (by omega); exact ⟨by omega, h2⟩
      · exact ⟨Nat.le_refl _, hle⟩

private theorem autolinkBodyEndFuel_bounds (chars : List Char) (fuel i stop : Nat)
    (h : autolinkBodyEndFuel chars fuel i = some stop) :
    i < stop ∧ stop ≤ chars.length := by
  induction fuel generalizing i with
  | zero => cases h
  | succ f ih =>
    unfold autolinkBodyEndFuel at h
    cases hc : chars[i]? with
    | none => simp [hc] at h
    | some c =>
      have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
      simp only [hc] at h
      split at h
      · cases h
      · injection h with h; omega
      · split at h
        · cases h
        · have ⟨h1, h2⟩ := ih (i + 1) h; exact ⟨by omega, h2⟩

private theorem autolinkEnd_bounds (chars : List Char) (i stop : Nat)
    (h : autolinkEnd chars i = some stop) :
    i + 2 ≤ stop ∧ stop ≤ chars.length := by
  unfold autolinkEnd at h
  cases hc : chars[i + 1]? with
  | none => simp [hc] at h
  | some c =>
    have hlt : i + 1 < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    simp only [hc] at h
    split at h
    · cases h
    · split at h
      · have ⟨h1, _⟩ := autolinkSchemeEndFuel_bounds chars (chars.length - (i + 1)) (i + 1) (by omega)
        have ⟨h2, h3⟩ := autolinkBodyEndFuel_bounds chars _ _ stop h
        exact ⟨by omega, h3⟩
      · cases h

private theorem emailLabelEndFuel_bounds (chars : List Char) (fuel i : Nat) (hle : i ≤ chars.length) :
    i ≤ emailLabelEndFuel chars fuel i ∧ emailLabelEndFuel chars fuel i ≤ chars.length := by
  induction fuel generalizing i with
  | zero => exact ⟨Nat.le_refl _, hle⟩
  | succ f ih =>
    unfold emailLabelEndFuel
    cases hc : chars[i]? with
    | none => exact ⟨Nat.le_refl _, hle⟩
    | some c =>
      have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
      dsimp only
      split
      · have ⟨h1, h2⟩ := ih (i + 1) (by omega); exact ⟨by omega, h2⟩
      · exact ⟨Nat.le_refl _, hle⟩

private theorem emailDomainEndFuel_bounds (chars : List Char) (fuel j stop : Nat)
    (h : emailDomainEndFuel chars fuel j = some stop) :
    j < stop ∧ stop ≤ chars.length := by
  induction fuel generalizing j with
  | zero => cases h
  | succ f ih =>
    unfold emailDomainEndFuel at h
    dsimp only at h
    split at h
    · next hok =>
      have hlt : j < emailLabelEndFuel chars (chars.length - j) j := by
        simp only [emailLabelOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        exact hok.1.1.1
      split at h
      · next hc =>
        injection h with h
        have := (List.getElem?_eq_some_iff.mp hc).1
        omega
      · have ⟨h1, h2⟩ := ih _ h; exact ⟨by omega, h2⟩
      · cases h
    · cases h

private theorem emailAutolinkEnd_bounds (chars : List Char) (i stop : Nat)
    (h : emailAutolinkEnd chars i = some stop) :
    i + 2 ≤ stop ∧ stop ≤ chars.length := by
  unfold emailAutolinkEnd at h
  dsimp only at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have ⟨h1, h2⟩ := emailDomainEndFuel_bounds chars _ _ stop h
    exact ⟨by omega, h2⟩
  · cases h

private theorem tagNameLoopFuel_bounds (chars : List Char) (fuel i : Nat) (hle : i ≤ chars.length) :
    i ≤ tagNameLoopFuel chars fuel i ∧ tagNameLoopFuel chars fuel i ≤ chars.length := by
  induction fuel generalizing i with
  | zero => exact ⟨Nat.le_refl _, hle⟩
  | succ f ih =>
    unfold tagNameLoopFuel
    cases hc : chars[i]? with
    | none => exact ⟨Nat.le_refl _, hle⟩
    | some c =>
      have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
      dsimp only
      split
      · have ⟨h1, h2⟩ := ih (i + 1) (by omega); exact ⟨by omega, h2⟩
      · exact ⟨Nat.le_refl _, hle⟩

private theorem tagNameEnd_bounds (chars : List Char) (i stop : Nat)
    (h : tagNameEnd chars i = some stop) :
    i < stop ∧ stop ≤ chars.length := by
  unfold tagNameEnd at h
  cases hc : chars[i]? with
  | none => simp [hc] at h
  | some c =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    simp only [hc] at h
    split at h
    · injection h with h; subst h
      have ⟨h1, h2⟩ := tagNameLoopFuel_bounds chars (chars.length - (i + 1)) (i + 1) (by omega)
      exact ⟨by omega, h2⟩
    · cases h

private theorem unquotedAttrEndFuel_bounds (chars : List Char) (fuel i : Nat) (hle : i ≤ chars.length) :
    i ≤ unquotedAttrEndFuel chars fuel i ∧ unquotedAttrEndFuel chars fuel i ≤ chars.length := by
  induction fuel generalizing i with
  | zero => exact ⟨Nat.le_refl _, hle⟩
  | succ f ih =>
    unfold unquotedAttrEndFuel
    cases hc : chars[i]? with
    | none => exact ⟨Nat.le_refl _, hle⟩
    | some c =>
      have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
      dsimp only
      split
      · have ⟨h1, h2⟩ := ih (i + 1) (by omega); exact ⟨by omega, h2⟩
      · exact ⟨Nat.le_refl _, hle⟩

private theorem attrNameLoopFuel_bounds (chars : List Char) (fuel i : Nat) (hle : i ≤ chars.length) :
    i ≤ attrNameLoopFuel chars fuel i ∧ attrNameLoopFuel chars fuel i ≤ chars.length := by
  induction fuel generalizing i with
  | zero => exact ⟨Nat.le_refl _, hle⟩
  | succ f ih =>
    unfold attrNameLoopFuel
    cases hc : chars[i]? with
    | none => exact ⟨Nat.le_refl _, hle⟩
    | some c =>
      have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
      dsimp only
      split
      · have ⟨h1, h2⟩ := ih (i + 1) (by omega); exact ⟨by omega, h2⟩
      · exact ⟨Nat.le_refl _, hle⟩

private theorem attributeEnd_bounds (chars : List Char) (i stop : Nat)
    (h : attributeEnd chars i = some stop) :
    i < stop ∧ stop ≤ chars.length := by
  unfold attributeEnd at h
  cases hc : chars[i]? with
  | none => simp [hc] at h
  | some first =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    simp only [hc] at h
    split at h
    · cases h
    · have ⟨hj1, hj2⟩ := attrNameLoopFuel_bounds chars (chars.length - (i + 1)) (i + 1) (by omega)
      have ⟨hk1, hk2⟩ := skipWs_bounds chars (attrNameLoopFuel chars (chars.length - (i + 1)) (i + 1)) hj2
      split at h
      · injection h with h; subst h; exact ⟨by omega, hj2⟩
      · next hkeq =>
        have hklt : skipWs chars (attrNameLoopFuel chars (chars.length - (i + 1)) (i + 1)) < chars.length := by
          cases hkc : chars[skipWs chars (attrNameLoopFuel chars (chars.length - (i + 1)) (i + 1))]? with
          | none => exfalso; exact hkeq (by simp [hkc])
          | some kc => exact (List.getElem?_eq_some_iff.mp hkc).1
        have ⟨hv1, hv2⟩ := skipWs_bounds chars (skipWs chars (attrNameLoopFuel chars (chars.length - (i + 1)) (i + 1)) + 1) (by omega)
        generalize hveq : skipWs chars (skipWs chars (attrNameLoopFuel chars (chars.length - (i + 1)) (i + 1)) + 1) = v at hv1 hv2 h
        split at h
        · cases h
        · have ⟨h1, h2⟩ := findSeq_bounds chars '"' [] (v + 1) stop h; simp at h1; exact ⟨by omega, h2⟩
        · have ⟨h1, h2⟩ := findSeq_bounds chars '\'' [] (v + 1) stop h; simp at h1; exact ⟨by omega, h2⟩
        · have ⟨he1, he2⟩ := unquotedAttrEndFuel_bounds chars (chars.length - v) v hv2
          split at h
          · injection h with h; subst h; exact ⟨by omega, he2⟩
          · cases h

private theorem htmlOpenTagLoopFuel_bounds (chars : List Char) (fuel j stop : Nat)
    (hjle : j ≤ chars.length) (h : htmlOpenTagLoopFuel chars fuel j = some stop) :
    j < stop ∧ stop ≤ chars.length := by
  induction fuel generalizing j with
  | zero => cases h
  | succ f ih =>
    unfold htmlOpenTagLoopFuel at h
    dsimp only at h
    have ⟨hk1, hk2⟩ := skipWs_bounds chars j hjle
    split at h
    · next hgt =>
      injection h with h; subst h
      have hlt : skipWs chars j < chars.length := (List.getElem?_eq_some_iff.mp (beq_iff_eq.mp hgt)).1
      exact ⟨by omega, by omega⟩
    · split at h
      · next hsc =>
        injection h with h; subst h
        have hle := startsWithAt_nonempty_bounds chars (skipWs chars j) '/' ['>'] hsc
        simp at hle
        exact ⟨by omega, hle⟩
      · split at h
        · cases h
        · cases ha : attributeEnd chars (skipWs chars j) with
          | none => simp [ha] at h
          | some j' =>
            simp only [ha] at h
            have ⟨ha1, ha2⟩ := attributeEnd_bounds chars (skipWs chars j) j' ha
            have ⟨h1, h2⟩ := ih j' ha2 h
            exact ⟨by omega, h2⟩

private theorem htmlEnd_bounds (chars : List Char) (i stop : Nat)
    (h : htmlEnd chars i = some stop) :
    i < stop ∧ stop ≤ chars.length := by
  unfold htmlEnd at h
  split at h
  · split at h
    · next hm => injection h with h; subst h; have := startsWithAt_nonempty_bounds chars i '<' ['!','-','-','>'] hm; simp at this; exact ⟨by omega, this⟩
    · split at h
      · next hm => injection h with h; subst h; have := startsWithAt_nonempty_bounds chars i '<' ['!','-','-','-','>'] hm; simp at this; exact ⟨by omega, this⟩
      · have ⟨h1, h2⟩ := findSeq_bounds chars '-' ['-', '>'] (i + 4) stop h; simp at h1; exact ⟨by omega, h2⟩
  · split at h
    · have ⟨h1, h2⟩ := findSeq_bounds chars ']' [']', '>'] (i + 9) stop h; simp at h1; exact ⟨by omega, h2⟩
    · split at h
      · cases hc : chars[i + 2]? with
        | none => simp [hc] at h
        | some c =>
          simp only [hc] at h
          split at h
          · have ⟨h1, h2⟩ := findSeq_bounds chars '>' [] (i + 2) stop h; simp at h1; exact ⟨by omega, h2⟩
          · cases h
      · split at h
        · have ⟨h1, h2⟩ := findSeq_bounds chars '?' ['>'] (i + 2) stop h; simp at h1; exact ⟨by omega, h2⟩
        · split at h
          · cases ht : tagNameEnd chars (i + 2) with
            | none => simp [ht] at h
            | some tn =>
              simp only [ht] at h
              have ⟨ht1, ht2⟩ := tagNameEnd_bounds chars (i + 2) tn ht
              have ⟨hj1, _⟩ := skipWs_bounds chars tn ht2
              split at h
              · next hgt =>
                injection h with h; subst h
                have hlt : skipWs chars tn < chars.length := (List.getElem?_eq_some_iff.mp (beq_iff_eq.mp hgt)).1
                exact ⟨by omega, by omega⟩
              · cases h
          · cases ht : tagNameEnd chars (i + 1) with
            | none => simp [ht] at h
            | some j =>
              simp only [ht] at h
              have ⟨ht1, ht2⟩ := tagNameEnd_bounds chars (i + 1) j ht
              have ⟨h1, h2⟩ := htmlOpenTagLoopFuel_bounds chars _ j stop ht2 h
              exact ⟨by omega, h2⟩

private theorem angleTargetEndFuel_bounds (chars : List Char) (fuel i stop : Nat)
    (h : angleTargetEndFuel chars fuel i = some stop) :
    i ≤ stop ∧ stop < chars.length := by
  induction fuel generalizing i with
  | zero => cases h
  | succ f ih =>
    unfold angleTargetEndFuel at h
    cases hc : chars[i]? with
    | none => simp [hc] at h
    | some c =>
      have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
      simp only [hc] at h
      split at h
      · cases h
      · have ⟨h1, h2⟩ := ih (i + escapedLen chars i) h; exact ⟨by omega, h2⟩
      · injection h with h; omega
      · cases h
      · cases h
      · have ⟨h1, h2⟩ := ih (i + 1) h; exact ⟨by omega, h2⟩

private theorem escapedLen_le (chars : List Char) (i : Nat) (hlt : i < chars.length) :
    i + escapedLen chars i ≤ chars.length := by
  unfold escapedLen
  cases hnext : chars[i + 1]? with
  | none => dsimp only; omega
  | some nc =>
    have hlt2 : i + 1 < chars.length := (List.getElem?_eq_some_iff.mp hnext).1
    dsimp only; split <;> omega

private theorem bareTargetEndFuel_bounds (p : EmphasisPolicy) (chars : List Char) (fuel i depth stop : Nat)
    (hle : i ≤ chars.length) (h : bareTargetEndFuel p chars fuel i depth = some stop) :
    i ≤ stop ∧ stop ≤ chars.length := by
  fun_induction bareTargetEndFuel p chars fuel i depth
  all_goals try (cases h; done)
  all_goals try (injection h with h; exact ⟨by omega, by omega⟩)
  · next _ i _ hc ih =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    have ⟨h1, h2⟩ := ih (escapedLen_le chars i hlt) h
    exact ⟨by omega, h2⟩
  · next _ i _ hc _ ih =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    have ⟨h1, h2⟩ := ih (by omega) h
    exact ⟨by omega, h2⟩
  · next _ i _ hc _ ih =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    have ⟨h1, h2⟩ := ih (by omega) h
    exact ⟨by omega, h2⟩
  · next _ i _ _ _ _ _ hc _ ih =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    have ⟨h1, h2⟩ := ih (by omega) h
    exact ⟨by omega, h2⟩

private theorem titleEndFuel_bounds (chars : List Char) (openQ closeQ : Char) (fuel i stop : Nat)
    (h : titleEndFuel chars openQ closeQ fuel i = some stop) :
    i ≤ stop ∧ stop < chars.length := by
  induction fuel generalizing i with
  | zero => cases h
  | succ f ih =>
    unfold titleEndFuel at h
    cases hc : chars[i]? with
    | none => simp [hc] at h
    | some c =>
      have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
      simp only [hc] at h
      split at h
      · cases h
      · have ⟨h1, h2⟩ := ih (i + escapedLen chars i) h; exact ⟨by omega, h2⟩
      · split at h
        · injection h with h; omega
        · split at h
          · cases h
          · have ⟨h1, h2⟩ := ih (i + 1) h; exact ⟨by omega, h2⟩

private theorem linkTarget_bounds (p : EmphasisPolicy) (chars : List Char) (paren atEnd : Nat)
    (t : Span) (hplt : paren < chars.length) (h : linkTarget p chars paren = some (t, atEnd)) :
    paren + 1 ≤ atEnd ∧ atEnd ≤ chars.length := by
  unfold linkTarget at h
  have ⟨hj01, hj02⟩ := skipWs_bounds chars (paren + 1) (by omega)
  generalize skipWs chars (paren + 1) = j0 at hj01 hj02 h
  dsimp only at h
  split at h
  · cases hangle : angleTargetEndFuel chars (chars.length - (j0 + 1)) (j0 + 1) with
    | none => simp [hangle] at h
    | some k =>
      simp only [hangle, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      have ⟨h1, h2⟩ := angleTargetEndFuel_bounds chars _ (j0 + 1) k hangle
      exact ⟨by omega, by omega⟩
  · cases hbare : bareTargetEndFuel p chars (chars.length - j0) j0 0 with
    | none => simp [hbare] at h
    | some e =>
      simp only [hbare, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      have ⟨h1, h2⟩ := bareTargetEndFuel_bounds p chars _ j0 0 e hj02 hbare
      exact ⟨by omega, by omega⟩

private theorem destinationEnd_bounds (p : EmphasisPolicy) (chars : List Char) (paren stop : Nat)
    (h : destinationEnd p chars paren = some stop) :
    paren + 2 ≤ stop ∧ stop ≤ chars.length := by
  unfold destinationEnd at h
  dsimp only at h
  split at h
  · cases h
  · next hp =>
    have hplt : paren < chars.length := by
      cases hpc : chars[paren]? with
      | none => exfalso; exact hp (by simp [hpc])
      | some pc => exact (List.getElem?_eq_some_iff.mp hpc).1
    split at h
    · cases h
    · next t atEnd ha =>
      have ⟨hat1, hat2⟩ := linkTarget_bounds p chars paren atEnd t hplt ha
      have ⟨hj11, hj12⟩ := skipWs_bounds chars atEnd hat2
      generalize hj1eq : skipWs chars atEnd = j1 at hj11 hj12 h
      split at h
      · next jClose hj2 =>
        split at h
        · next hcl =>
          injection h with h; subst h
          have hcllt : jClose < chars.length := (List.getElem?_eq_some_iff.mp (beq_iff_eq.mp hcl)).1
          have hjClose : atEnd ≤ jClose := by
            split at hj2
            · cases hq : chars[j1]? with
              | none => simp [hq] at hj2; omega
              | some q =>
                simp only [hq] at hj2
                split at hj2
                · cases ht : titleEndFuel chars '"' '"' (chars.length - (j1 + 1)) (j1 + 1) with
                  | none => simp [ht] at hj2
                  | some k =>
                    simp only [ht, Option.map_some, Option.some.injEq] at hj2
                    have ⟨h1, h2⟩ := titleEndFuel_bounds chars '"' '"' _ (j1 + 1) k ht
                    have ⟨h3, _⟩ := skipWs_bounds chars (k + 1) (by omega)
                    omega
                · cases ht : titleEndFuel chars '\'' '\'' (chars.length - (j1 + 1)) (j1 + 1) with
                  | none => simp [ht] at hj2
                  | some k =>
                    simp only [ht, Option.map_some, Option.some.injEq] at hj2
                    have ⟨h1, h2⟩ := titleEndFuel_bounds chars '\'' '\'' _ (j1 + 1) k ht
                    have ⟨h3, _⟩ := skipWs_bounds chars (k + 1) (by omega)
                    omega
                · cases ht : titleEndFuel chars '(' ')' (chars.length - (j1 + 1)) (j1 + 1) with
                  | none => simp [ht] at hj2
                  | some k =>
                    simp only [ht, Option.map_some, Option.some.injEq] at hj2
                    have ⟨h1, h2⟩ := titleEndFuel_bounds chars '(' ')' _ (j1 + 1) k ht
                    have ⟨h3, _⟩ := skipWs_bounds chars (k + 1) (by omega)
                    omega
                · injection hj2 with hj2; omega
            · injection hj2 with hj2; omega
          exact ⟨by omega, by omega⟩
        · cases h
      · cases h

private theorem wordEndFuel_bounds (chars : List Char) (fuel i : Nat) (hle : i ≤ chars.length) :
    i ≤ wordEndFuel chars fuel i ∧ wordEndFuel chars fuel i ≤ chars.length := by
  induction fuel generalizing i with
  | zero => exact ⟨Nat.le_refl _, hle⟩
  | succ f ih =>
    unfold wordEndFuel
    cases hc : chars[i]? with
    | none => exact ⟨Nat.le_refl _, hle⟩
    | some c =>
      have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
      dsimp only
      split
      · have ⟨h1, h2⟩ := ih (i + 1) (by omega); exact ⟨by omega, h2⟩
      · exact ⟨Nat.le_refl _, hle⟩

private theorem trimTrailingUnderscoresFuel_bounds (chars : List Char) (start fuel stop : Nat)
    (hle : stop ≤ chars.length) :
    trimTrailingUnderscoresFuel chars start fuel stop ≤ chars.length := by
  induction fuel generalizing stop with
  | zero => exact hle
  | succ f ih =>
    unfold trimTrailingUnderscoresFuel
    split
    · exact ih (stop - 1) (by omega)
    · exact hle

private theorem tagStop_le (chars : List Char) (start : Nat) (closes : Bool)
    (hle : start ≤ chars.length) :
    (if closes = true then trailingUnderscoreStart chars start (wordEnd chars start)
      else wordEnd chars start) ≤ chars.length := by
  have ⟨_, hw2⟩ := wordEndFuel_bounds chars (chars.length - start) start hle
  split
  · exact trimTrailingUnderscoresFuel_bounds chars start _ _ hw2
  · exact hw2

private theorem lowerEndFuel_bounds (chars : List Char) (fuel i : Nat) (hle : i ≤ chars.length) :
    i ≤ lowerEndFuel chars fuel i ∧ lowerEndFuel chars fuel i ≤ chars.length := by
  induction fuel generalizing i with
  | zero => exact ⟨Nat.le_refl _, hle⟩
  | succ f ih =>
    unfold lowerEndFuel
    cases hc : chars[i]? with
    | none => exact ⟨Nat.le_refl _, hle⟩
    | some c =>
      have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
      dsimp only
      split
      · have ⟨h1, h2⟩ := ih (i + 1) (by omega); exact ⟨by omega, h2⟩
      · exact ⟨Nat.le_refl _, hle⟩

private theorem findTokenCloseFuel_bounds (chars : List Char) (fuel i close : Nat)
    (h : findTokenCloseFuel chars fuel i = some close) :
    i ≤ close ∧ close < chars.length := by
  induction fuel generalizing i with
  | zero => cases h
  | succ f ih =>
    unfold findTokenCloseFuel at h
    cases hc : chars[i]? with
    | none => simp [hc] at h
    | some c =>
      have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
      simp only [hc] at h
      split at h
      · cases h
      · injection h with h; omega
      · cases h
      · have ⟨h1, h2⟩ := ih (i + 1) h; exact ⟨by omega, h2⟩

private theorem sliceHasLetter_gt (chars : List Char) (a b : Nat)
    (h : sliceHasLetter chars a b = true) : a < b := by
  unfold sliceHasLetter at h
  by_cases hlt : a < b
  · exact hlt
  · exfalso
    have hsub : b - a = 0 := by omega
    simp [hsub] at h

private theorem sliceEqWord_gt (chars : List Char) (a b : Nat) (c : Char) (cs : List Char)
    (h : sliceEqWord chars a b (c :: cs) = true) : a < b := by
  unfold sliceEqWord at h
  by_cases hlt : a < b
  · exact hlt
  · exfalso
    have hsub : b - a = 0 := by omega
    simp [hsub] at h

private def SpanValid (n : Nat) (x : InlineSpan) : Prop :=
  x.span.start < x.span.stop ∧
  x.span.stop ≤ n ∧
  x.span.start ≤ x.content.start ∧
  x.content.start ≤ x.content.stop ∧
  x.content.stop ≤ x.span.stop ∧
  (x.kind = .emphasis →
    x.span.start + 1 = x.content.start ∧
    x.content.start < x.content.stop ∧
    x.content.stop + 1 = x.span.stop ∧
    (x.marker = some .star ∨ x.marker = some .underscore)) ∧
  (x.kind = .strong →
    x.span.start + 2 = x.content.start ∧
    x.content.start < x.content.stop ∧
    x.content.stop + 2 = x.span.stop ∧
    (x.marker = some .star ∨ x.marker = some .underscore))

private def PairValid (x y : InlineSpan) : Prop :=
  spansWellNested x.span y.span = true ∧
  (isEmphasisKind x.kind = true →
    x.span.start < y.span.start →
    y.span.stop < x.span.stop →
    x.content.start ≤ y.span.start ∧ y.span.stop ≤ x.content.stop) ∧
  (isAtomicKind x.kind = true →
    isEmphasisKind y.kind = true →
    ¬ (x.span.start < y.span.start ∧ y.span.start < x.span.stop) ∧
    ¬ (x.span.start < y.span.stop ∧ y.span.stop < x.span.stop) ∧
    ¬ (x.span.start ≤ y.span.start ∧ y.span.stop ≤ x.span.stop)) ∧
  (x.kind = .link →
    isEmphasisKind y.kind = true →
    y.span.start < x.content.stop →
    x.content.start < y.span.stop →
    (x.content.start ≤ y.span.start ∧ y.span.stop ≤ x.content.stop) ∨
    (y.span.start < x.span.start ∧ x.span.stop < y.span.stop))

private theorem pairValid_disjoint {x y : InlineSpan}
    (h : x.span.stop ≤ y.span.start ∨ y.span.stop ≤ x.span.start)
    (hx : x.span.start < x.span.stop ∧ x.span.start ≤ x.content.start ∧ x.content.stop ≤ x.span.stop)
    (hy : y.span.start < y.span.stop) :
    PairValid x y := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold spansWellNested
    rcases h with h | h <;> simp [h]
  · intro _ h1 h2; omega
  · intro _ _
    refine ⟨by omega, by omega, by omega⟩
  · intro _ _ h1 h2; omega

private theorem pairValid_refl {n : Nat} {x : InlineSpan} (_hx : SpanValid n x) :
    PairValid x x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold spansWellNested
    simp
  · intro _ h1 _; omega
  · intro ha he
    cases hk : x.kind <;> simp [hk, isAtomicKind, isEmphasisKind] at ha he
  · intro hl he
    rw [hl] at he
    cases he

private def DelimStackValid (n : Nat) (stack : List DelimRun) : Prop :=
  (∀ d ∈ stack, 0 < d.len ∧ d.start + d.len ≤ n ∧ (d.ch = .star ∨ d.ch = .underscore)) ∧
  (∀ a b, a < b → (ha : a < stack.length) → (hb : b < stack.length) →
    stack[a].start + stack[a].len ≤ stack[b].start ∧
    (stack[a].ch = stack[b].ch → stack[a].start + stack[a].len < stack[b].start))

private def DisjointFromStack (xs : List InlineSpan) (stack : List DelimRun) : Prop :=
  ∀ y ∈ xs, ∀ d ∈ stack, y.span.stop ≤ d.start ∨ d.start + d.len ≤ y.span.start

private theorem findNearestOpenerIdx_spec (p : EmphasisPolicy) (stack : List DelimRun) (closer : DelimRun) :
    ∀ k idx, findNearestOpenerIdx p stack closer k = some idx →
      idx < k ∧
      ∃ op, stack[idx]? = some op ∧ op.ch = closer.ch ∧ op.len > 0 := by
  intro k
  induction k with
  | zero => intro idx h; simp [findNearestOpenerIdx] at h
  | succ k ih =>
    intro idx h
    unfold findNearestOpenerIdx at h
    cases hd : stack[k]? with
    | none =>
      simp only [hd] at h
      have ⟨h1, h2⟩ := ih idx h
      exact ⟨by omega, h2⟩
    | some d =>
      simp only [hd] at h
      split at h
      · next hcond =>
        injection h with h; subst h
        unfold openerMatches at hcond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        exact ⟨by omega, d, hd, hcond.1.1.2, hcond.1.2⟩
      · have ⟨h1, h2⟩ := ih idx h
        exact ⟨by omega, h2⟩

private theorem findOpenerIdx_spec (p : EmphasisPolicy) (hp : p.nearestOpener = true)
    (stack : List DelimRun) (closer : DelimRun) :
    ∀ k idx, findOpenerIdx p stack closer k = some idx →
      idx < k ∧
      ∃ op, stack[idx]? = some op ∧ op.ch = closer.ch ∧ op.len > 0 := by
  intro k idx h
  unfold findOpenerIdx at h
  rw [ite_eq_left_iff.mpr (fun h' => absurd hp h')] at h
  exact findNearestOpenerIdx_spec p stack closer k idx h

private theorem processEmphasisFuel_acc_eq :
    ∀ fuel stack idx acc,
      (processEmphasisFuel .correct fuel stack idx acc).2 =
        acc.reverse ++ (processEmphasisFuel .correct fuel stack idx []).2 := by
  intro fuel
  induction fuel with
  | zero => intro stack idx acc; simp [processEmphasisFuel]
  | succ f ih =>
    intro stack idx acc
    unfold processEmphasisFuel
    cases hc : stack[idx]? with
    | none => simp
    | some c =>
      dsimp only
      split
      · cases hf : findOpenerIdx .correct stack c idx with
        | none => exact ih stack (idx + 1) acc
        | some oi =>
          dsimp only
          cases ho : stack[oi]? with
          | none => exact ih stack (idx + 1) acc
          | some op =>
            dsimp only
            rw [ih _ _ (_ :: acc), ih _ _ [_]]
            simp [List.append_assoc]
      · exact ih stack (idx + 1) acc

private theorem processEmphasisFuel_inv (n lo hi : Nat) :
    ∀ fuel stack idx acc,
      DelimStackValid n stack →
      (∀ d ∈ stack, lo ≤ d.start ∧ d.start + d.len ≤ hi) →
      (∀ x ∈ acc, SpanValid n x ∧ lo ≤ x.span.start ∧ x.span.stop ≤ hi) →
      (∀ x ∈ acc, ∀ y ∈ acc, PairValid x y) →
      DisjointFromStack acc stack →
      let res := (processEmphasisFuel .correct fuel stack idx acc).2
      (∀ x ∈ res, SpanValid n x ∧ lo ≤ x.span.start ∧ x.span.stop ≤ hi) ∧
      (∀ x ∈ res, ∀ y ∈ res, PairValid x y) := by
  intro fuel
  induction fuel with
  | zero =>
    intro stack idx acc _ _ hacc hpair _
    refine ⟨fun x hx => hacc x (List.mem_reverse.mp hx), fun x hx y hy =>
      hpair x (List.mem_reverse.mp hx) y (List.mem_reverse.mp hy)⟩
  | succ f ih =>
    intro stack idx acc hst hrange hacc hpair hdisj
    unfold processEmphasisFuel
    cases hc : stack[idx]? with
    | none =>
      dsimp only
      refine ⟨fun x hx => hacc x (List.mem_reverse.mp hx), fun x hx y hy =>
        hpair x (List.mem_reverse.mp hx) y (List.mem_reverse.mp hy)⟩
    | some closer =>
      dsimp only
      split
      · cases hf : findOpenerIdx .correct stack closer idx with
        | none => exact ih stack (idx + 1) acc hst hrange hacc hpair hdisj
        | some openIdx =>
          dsimp only
          cases ho : stack[openIdx]? with
          | none => exact ih stack (idx + 1) acc hst hrange hacc hpair hdisj
          | some opener =>
            dsimp only
            have ⟨hltIdx, op', hop', hchEq, _⟩ := findOpenerIdx_spec .correct rfl stack closer idx openIdx hf
            rw [ho] at hop'
            injection hop' with hop'
            subst hop'
            have hidxLt : idx < stack.length := (List.getElem?_eq_some_iff.mp hc).1
            have hopLt : openIdx < stack.length := (List.getElem?_eq_some_iff.mp ho).1
            have hopGet : stack[openIdx] = opener := (List.getElem?_eq_some_iff.mp ho).2
            have hclGet : stack[idx] = closer := (List.getElem?_eq_some_iff.mp hc).2
            have hopMem : opener ∈ stack := List.mem_of_getElem? ho
            have hclMem : closer ∈ stack := List.mem_of_getElem? hc
            have hopValid := hst.1 opener hopMem
            have hclValid := hst.1 closer hclMem
            have hopRange := hrange opener hopMem
            have hclRange := hrange closer hclMem
            have hsep := hst.2 openIdx idx hltIdx hopLt hidxLt
            rw [hopGet, hclGet] at hsep
            have hstrict : opener.start + opener.len < closer.start := hsep.2 hchEq
            let use := if (EmphasisPolicy.correct.preferStrong && decide (opener.len ≥ 2) && decide (closer.len ≥ 2)) = true then 2 else 1
            have huseBounds : (use = 1 ∨ use = 2) ∧ use ≤ opener.len ∧ use ≤ closer.len := by
              have h1 := hopValid.1
              have h2' := hclValid.1
              dsimp only [use]
              split
              · next ht =>
                simp only [EmphasisPolicy.correct, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at ht
                exact ⟨Or.inr rfl, ht.1, ht.2⟩
              · exact ⟨Or.inl rfl, by omega, by omega⟩
            have husePos : 1 ≤ use := by rcases huseBounds.1 with h | h <;> omega
            let newSpan : InlineSpan :=
              { kind := if use == 2 then InlineKind.strong else InlineKind.emphasis
                span := ⟨opener.start + opener.len - use,
                  if EmphasisPolicy.correct.exactCloseStop then closer.start + use else closer.start + use + 1⟩
                content := ⟨opener.start + opener.len, closer.start⟩
                marker := some opener.ch }
            have hnewStop : newSpan.span.stop = closer.start + use := by
              simp [newSpan, EmphasisPolicy.correct]
            have hnewValid : SpanValid n newSpan ∧ lo ≤ newSpan.span.start ∧ newSpan.span.stop ≤ hi := by
              refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
              · simp [newSpan, EmphasisPolicy.correct]; omega
              · rw [hnewStop]; omega
              · simp [newSpan]
              · simp [newSpan]; omega
              · rw [hnewStop]; simp [newSpan]
              · intro hk
                rcases huseBounds.1 with hu1 | hu2
                · refine ⟨by simp [newSpan, hu1]; omega, by simp [newSpan]; omega,
                    by rw [hnewStop]; simp [newSpan, hu1], ?_⟩
                  rcases hopValid.2.2 with h | h <;> simp [newSpan, h]
                · simp [newSpan, hu2] at hk
              · intro hk
                rcases huseBounds.1 with hu1 | hu2
                · simp [newSpan, hu1] at hk
                · refine ⟨by simp [newSpan, hu2]; omega, by simp [newSpan]; omega,
                    by rw [hnewStop]; simp [newSpan, hu2], ?_⟩
                  rcases hopValid.2.2 with h | h <;> simp [newSpan, h]
              · simp [newSpan]; omega
              · rw [hnewStop]; omega
            let openerRest := if opener.len > use then [{ opener with len := opener.len - use }] else []
            let closerRest := if closer.len > use then [{ closer with start := closer.start + use, len := closer.len - use, tail := false }] else []
            let newStack := ((stack.take openIdx ++ openerRest) ++
                (if EmphasisPolicy.correct.dropInnerDelims then [] else (stack.drop (openIdx + 1)).take (idx - (openIdx + 1)))) ++
              closerRest ++ stack.drop (idx + 1)
            have hnewStackEq : newStack = stack.take openIdx ++ openerRest ++ closerRest ++ stack.drop (idx + 1) := by
              simp [newStack, EmphasisPolicy.correct]
            have hleftStop : ∀ d ∈ stack.take openIdx ++ openerRest,
                d.start + d.len ≤ newSpan.span.start := by
              intro d hd
              simp only [List.mem_append] at hd
              rcases hd with h1 | h2
              · rcases List.getElem_of_mem h1 with ⟨j, hj, rfl⟩
                have hjlen : j < openIdx := by simp [List.length_take] at hj; omega
                have hjst : j < stack.length := by omega
                have hget : (stack.take openIdx)[j] = stack[j] := List.getElem_take
                rw [hget]
                have hlt := (hst.2 j openIdx hjlen hjst hopLt).1
                rw [hopGet] at hlt
                simp [newSpan]; omega
              · have heq := mem_ite_singleton' h2
                subst heq
                simp [newSpan]; omega
            have hrightStart : ∀ d ∈ closerRest ++ stack.drop (idx + 1),
                newSpan.span.stop ≤ d.start := by
              intro d hd
              simp only [List.mem_append] at hd
              rcases hd with h1 | h2
              · have heq := mem_ite_singleton' h1
                subst heq
                rw [hnewStop]; simp
              · rcases List.getElem_of_mem h2 with ⟨j, hj, rfl⟩
                have hjst : idx + 1 + j < stack.length := by simp [List.length_drop] at hj; omega
                have hget : (stack.drop (idx + 1))[j] = stack[idx + 1 + j] := List.getElem_drop
                rw [hget]
                have hlt := (hst.2 idx (idx + 1 + j) (by omega) hidxLt hjst).1
                rw [hclGet] at hlt
                rw [hnewStop]; omega
            have hnewSt : DelimStackValid n newStack := by
              rw [hnewStackEq]
              refine ⟨?_, ?_⟩
              · intro d hd
                simp only [List.mem_append] at hd
                rcases hd with ((h1 | h2) | h3) | h4
                · exact hst.1 d (List.mem_of_mem_take h1)
                · have heq := mem_ite_singleton' h2; subst heq
                  have hgt : opener.len > use := by
                    by_cases hgt : opener.len > use
                    · exact hgt
                    · exfalso; simp [openerRest, hgt] at h2
                  have := hopValid.2.1
                  exact ⟨by dsimp only; omega, by dsimp only; omega, hopValid.2.2⟩
                · have heq := mem_ite_singleton' h3; subst heq
                  have hgt : closer.len > use := by
                    by_cases hgt : closer.len > use
                    · exact hgt
                    · exfalso; simp [closerRest, hgt] at h3
                  have := hclValid.2.1
                  exact ⟨by dsimp only; omega, by dsimp only; omega, hclValid.2.2⟩
                · exact hst.1 d (List.mem_of_mem_drop h4)
              · intro a b hab ha hb
                have hlenTake : (stack.take openIdx).length = openIdx := List.length_take_of_le (by omega)
                have hsplit : ∀ k (hk : k < (stack.take openIdx ++ openerRest ++ closerRest ++ stack.drop (idx + 1)).length),
                    (∃ h1 : k < openIdx,
                      (stack.take openIdx ++ openerRest ++ closerRest ++ stack.drop (idx + 1))[k] = stack[k]'(by omega)) ∨
                    (k = openIdx ∧ opener.len > use ∧
                      (stack.take openIdx ++ openerRest ++ closerRest ++ stack.drop (idx + 1))[k] =
                        { opener with len := opener.len - use }) ∨
                    (k = openIdx + openerRest.length ∧ closer.len > use ∧
                      (stack.take openIdx ++ openerRest ++ closerRest ++ stack.drop (idx + 1))[k] =
                        { closer with start := closer.start + use, len := closer.len - use, tail := false }) ∨
                    (openIdx + openerRest.length + closerRest.length ≤ k ∧
                      ∃ j, k = openIdx + openerRest.length + closerRest.length + j ∧
                        ∃ hj : idx + 1 + j < stack.length,
                          (stack.take openIdx ++ openerRest ++ closerRest ++ stack.drop (idx + 1))[k] = stack[idx + 1 + j]'hj) := by
                  intro k hk
                  simp only [List.length_append, hlenTake] at hk
                  by_cases h1 : k < openIdx
                  · left; refine ⟨h1, ?_⟩
                    rw [List.getElem_append_left (by simp [List.length_append, hlenTake]; omega)]
                    rw [List.getElem_append_left (by simp [List.length_append, hlenTake]; omega)]
                    rw [List.getElem_append_left (by simp [hlenTake]; omega)]
                    exact List.getElem_take
                  · by_cases h2 : k < openIdx + openerRest.length
                    · right; left
                      have hgt : opener.len > use := by
                        by_cases hgt : opener.len > use
                        · exact hgt
                        · exfalso; simp [openerRest, hgt] at h2; omega
                      have hopRL : openerRest.length = 1 := by simp [openerRest, hgt]
                      have hkeq : k = openIdx := by omega
                      refine ⟨hkeq, hgt, ?_⟩
                      rw [List.getElem_append_left (by simp [List.length_append, hlenTake]; omega)]
                      rw [List.getElem_append_left (by simp [List.length_append, hlenTake]; omega)]
                      rw [List.getElem_append_right (by simp [hlenTake]; omega)]
                      simp [openerRest, hgt, hlenTake, hkeq]
                    · by_cases h3 : k < openIdx + openerRest.length + closerRest.length
                      · right; right; left
                        have hgt : closer.len > use := by
                          by_cases hgt : closer.len > use
                          · exact hgt
                          · exfalso; simp [closerRest, hgt] at h3; omega
                        have hclRL : closerRest.length = 1 := by simp [closerRest, hgt]
                        have hkeq : k = openIdx + openerRest.length := by omega
                        refine ⟨hkeq, hgt, ?_⟩
                        rw [List.getElem_append_left (by simp [List.length_append, hlenTake]; omega)]
                        rw [List.getElem_append_right (by simp [List.length_append, hlenTake]; omega)]
                        simp [closerRest, hgt, hlenTake, hkeq]
                      · right; right; right
                        refine ⟨by omega, k - (openIdx + openerRest.length + closerRest.length), by omega, ?_, ?_⟩
                        · simp [List.length_drop] at hk; omega
                        · rw [List.getElem_append_right (by simp [List.length_append, hlenTake]; omega)]
                          simp only [List.length_append, hlenTake]
                          exact List.getElem_drop
                rcases hsplit a ha with ⟨ha1, hga⟩ | ⟨hae, hgtA, hga⟩ | ⟨hae, hgtA, hga⟩ | ⟨hgeA, ja, hae, hja, hga⟩ <;>
                rcases hsplit b hb with ⟨hb1, hgb⟩ | ⟨hbe, hgtB, hgb⟩ | ⟨hbe, hgtB, hgb⟩ | ⟨hgeB, jb, hbe, hjb, hgb⟩ <;>
                simp only [hga, hgb]
                · exact hst.2 a b hab (by omega) (by omega)
                · have h := hst.2 a openIdx ha1 (by omega) hopLt
                  rw [hopGet] at h
                  exact ⟨by omega, fun heq => by have := h.2 heq; omega⟩
                · have h := hst.2 a idx (by omega) (by omega) hidxLt
                  rw [hclGet] at h
                  exact ⟨by omega, fun _ => by omega⟩
                · exact hst.2 a (idx + 1 + jb) (by omega) (by omega) hjb
                · omega
                · omega
                · exact ⟨by omega, fun _ => by omega⟩
                · have h := hst.2 openIdx (idx + 1 + jb) (by omega) hopLt hjb
                  rw [hopGet] at h
                  exact ⟨by omega, fun _ => by omega⟩
                · omega
                · have : openerRest.length ≤ 1 := by dsimp only [openerRest]; split <;> simp
                  omega
                · omega
                · have h := hst.2 idx (idx + 1 + jb) (by omega) hidxLt hjb
                  rw [hclGet] at h
                  exact ⟨by omega, fun heq => by have := h.2 heq; omega⟩
                · omega
                · omega
                · omega
                · exact hst.2 (idx + 1 + ja) (idx + 1 + jb) (by omega) hja hjb
            have hnewRange : ∀ d ∈ newStack, lo ≤ d.start ∧ d.start + d.len ≤ hi := by
              rw [hnewStackEq]
              intro d hd
              simp only [List.mem_append] at hd
              rcases hd with ((h1 | h2) | h3) | h4
              · exact hrange d (List.mem_of_mem_take h1)
              · have heq := mem_ite_singleton' h2; subst heq
                have := hopRange.2
                exact ⟨hopRange.1, by dsimp only; omega⟩
              · have heq := mem_ite_singleton' h3; subst heq
                have := hclRange.1; have := hclRange.2
                exact ⟨by dsimp only; omega, by dsimp only; omega⟩
              · exact hrange d (List.mem_of_mem_drop h4)
            have hnewDisj : DisjointFromStack (newSpan :: acc) newStack := by
              rw [hnewStackEq]
              intro y hy d hd
              simp only [List.mem_cons] at hy
              rcases hy with rfl | hy
              · simp only [List.mem_append] at hd
                rcases hd with ((h1 | h2) | h3) | h4
                · right; exact hleftStop d (List.mem_append_left _ h1)
                · right; exact hleftStop d (List.mem_append_right _ h2)
                · left; exact hrightStart d (List.mem_append_left _ h3)
                · left; exact hrightStart d (List.mem_append_right _ h4)
              · simp only [List.mem_append] at hd
                rcases hd with ((h1 | h2) | h3) | h4
                · exact hdisj y hy d (List.mem_of_mem_take h1)
                · have heq := mem_ite_singleton' h2; subst heq
                  rcases hdisj y hy opener hopMem with h | h
                  · left; exact h
                  · right; simp; omega
                · have heq := mem_ite_singleton' h3; subst heq
                  rcases hdisj y hy closer hclMem with h | h
                  · left; simp; omega
                  · right; simp; omega
                · exact hdisj y hy d (List.mem_of_mem_drop h4)
            have hnewPair : ∀ x ∈ newSpan :: acc, ∀ y ∈ newSpan :: acc, PairValid x y := by
              intro x hx y hy
              simp only [List.mem_cons] at hx hy
              rcases hx with rfl | hx <;> rcases hy with rfl | hy
              · exact pairValid_refl hnewValid.1
              · have hyV := (hacc y hy).1
                have hdOp := hdisj y hy opener hopMem
                have hdCl := hdisj y hy closer hclMem
                rcases hdOp with hLeft | hAfterOp
                · exact pairValid_disjoint (Or.inr (by simp [newSpan]; omega))
                    ⟨hnewValid.1.1, hnewValid.1.2.2.1, hnewValid.1.2.2.2.2.1⟩ hyV.1
                · rcases hdCl with hInside | hRight
                  · refine ⟨?_, ?_, ?_, ?_⟩
                    · unfold spansWellNested
                      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
                      exact Or.inl (Or.inr ⟨by simp [newSpan]; omega, by rw [hnewStop]; omega⟩)
                    · intro _ _ _
                      exact ⟨by simp [newSpan]; omega, by simp [newSpan]; omega⟩
                    · intro ha _
                      rcases huseBounds.1 with hu | hu <;> simp [newSpan, hu, isAtomicKind] at ha
                    · intro hl _
                      rcases huseBounds.1 with hu | hu <;> simp [newSpan, hu] at hl
                  · exact pairValid_disjoint (Or.inl (by rw [hnewStop]; omega))
                      ⟨hnewValid.1.1, hnewValid.1.2.2.1, hnewValid.1.2.2.2.2.1⟩ hyV.1
              · have hxV := (hacc x hx).1
                have hdOp := hdisj x hx opener hopMem
                have hdCl := hdisj x hx closer hclMem
                rcases hdOp with hLeft | hAfterOp
                · exact pairValid_disjoint (Or.inl (by simp [newSpan]; omega))
                    ⟨hxV.1, hxV.2.2.1, hxV.2.2.2.2.1⟩ hnewValid.1.1
                · rcases hdCl with hInside | hRight
                  · refine ⟨?_, ?_, ?_, ?_⟩
                    · unfold spansWellNested
                      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
                      exact Or.inr ⟨by simp [newSpan]; omega, by rw [hnewStop]; omega⟩
                    · intro _ h1 h2; rw [hnewStop] at h2; simp [newSpan] at h1; omega
                    · intro _ _
                      refine ⟨by simp [newSpan]; omega, by rw [hnewStop]; omega, by simp [newSpan]; omega⟩
                    · intro _ _ _ _
                      right
                      exact ⟨by simp [newSpan]; omega, by rw [hnewStop]; omega⟩
                  · exact pairValid_disjoint (Or.inr (by rw [hnewStop]; omega))
                      ⟨hxV.1, hxV.2.2.1, hxV.2.2.2.2.1⟩ hnewValid.1.1
              · exact hpair x hx y hy
            exact ih newStack _ (newSpan :: acc) hnewSt hnewRange
              (fun x hx => by simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact hnewValid; exact hacc x hx)
              hnewPair hnewDisj
      · exact ih stack (idx + 1) acc hst hrange hacc hpair hdisj

private def BracketLinkStart (b : BracketOpener) : Nat :=
  if b.image then b.bracketIdx - 1 else b.bracketIdx

private def BracketValid (i : Nat) (delims : List DelimRun)
    (out : List InlineSpan) (b : BracketOpener) : Prop :=
  b.bracketIdx < i ∧
  b.delimStackLen ≤ delims.length ∧
  (∀ k, k < b.delimStackLen → (hkl : k < delims.length) →
    delims[k].start + delims[k].len ≤ BracketLinkStart b) ∧
  (∀ k, b.delimStackLen ≤ k → (hkl : k < delims.length) →
    b.bracketIdx + 1 ≤ delims[k].start) ∧
  (∀ y ∈ out, y.span.stop ≤ BracketLinkStart b ∨ b.bracketIdx + 1 ≤ y.span.start)

private def BracketsMonotone : List BracketOpener → Prop
  | [] => True
  | [_] => True
  | b1 :: b2 :: rest =>
    b2.delimStackLen ≤ b1.delimStackLen ∧
    b2.bracketIdx + 1 ≤ BracketLinkStart b1 ∧
    BracketsMonotone (b2 :: rest)

private theorem deactivateLinks_inv (i : Nat) (delims : List DelimRun) (out : List InlineSpan) :
    ∀ bs,
      (∀ b ∈ bs, BracketValid i delims out b) →
      BracketsMonotone bs →
      (∀ b ∈ deactivateLinks bs, BracketValid i delims out b) ∧
      BracketsMonotone (deactivateLinks bs) := by
  intro bs
  induction bs with
  | nil => intro _ _; exact ⟨by simp [deactivateLinks], trivial⟩
  | cons b1 rest ih =>
    intro hbr hmono
    cases rest with
    | nil =>
      refine ⟨?_, trivial⟩
      intro b hb
      simp only [deactivateLinks, List.mem_singleton] at hb
      subst hb
      have h1 := hbr b1 List.mem_cons_self
      cases hi : b1.image <;> simp [hi, BracketValid, BracketLinkStart] at h1 ⊢ <;> exact h1
    | cons b2 rest' =>
      have ⟨hbr', hmono'⟩ := ih (fun b hb => hbr b (List.mem_cons_of_mem _ hb)) hmono.2.2
      refine ⟨?_, ?_⟩
      · intro b hb
        simp only [deactivateLinks, List.mem_cons] at hb
        rcases hb with rfl | hb
        · have h1 := hbr b1 List.mem_cons_self
          cases hi : b1.image <;> simp [hi, BracketValid, BracketLinkStart] at h1 ⊢ <;> exact h1
        · exact hbr' b (by simpa [deactivateLinks] using hb)
      · simp only [deactivateLinks, BracketsMonotone]
        have h1 := hmono.1
        have h2 := hmono.2.1
        cases hi1 : b1.image <;> cases hi2 : b2.image
        · simp [BracketLinkStart, hi1] at h2 ⊢; exact ⟨h1, h2, by simpa [deactivateLinks, hi2] using hmono'⟩
        · simp [BracketLinkStart, hi1] at h2 ⊢; exact ⟨h1, h2, by simpa [deactivateLinks, hi2] using hmono'⟩
        · simp [BracketLinkStart, hi1] at h2 ⊢; exact ⟨h1, h2, by simpa [deactivateLinks, hi2] using hmono'⟩
        · simp [BracketLinkStart, hi1] at h2 ⊢; exact ⟨h1, h2, by simpa [deactivateLinks, hi2] using hmono'⟩

private theorem finishScan_inv (chars : List Char) (delims : List DelimRun) (out : List InlineSpan)
    (hst : DelimStackValid chars.length delims)
    (hout : ∀ x ∈ out, SpanValid chars.length x)
    (hpair : ∀ x ∈ out, ∀ y ∈ out, PairValid x y)
    (hdisj : DisjointFromStack out delims) :
    (∀ x ∈ finishScan .correct delims out, SpanValid chars.length x) ∧
    (∀ x ∈ finishScan .correct delims out, ∀ y ∈ finishScan .correct delims out, PairValid x y) := by
  have ⟨h1, h2⟩ := processEmphasisFuel_inv chars.length 0 chars.length
    ((totalDelimChars delims + 1) * (delims.length + 1)) delims 0 out
    hst (fun d hd => ⟨Nat.zero_le _, (hst.1 d hd).2.1⟩)
    (fun x hx => ⟨hout x hx, Nat.zero_le _, (hout x hx).2.1⟩)
    hpair hdisj
  have hEq : (processEmphasisFuel .correct ((totalDelimChars delims + 1) * (delims.length + 1)) delims 0 out).2 =
      out.reverse ++ (processEmphasisWith .correct delims).2 := by
    unfold processEmphasisWith
    exact processEmphasisFuel_acc_eq _ delims 0 out
  have hfin : finishScan .correct delims out = sortInlines (out.reverse ++ (processEmphasisWith .correct delims).2) := rfl
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [hfin, mem_sortInlines', ← hEq] at hx
    exact (h1 x hx).1
  · intro x hx y hy
    rw [hfin, mem_sortInlines', ← hEq] at hx hy
    exact h2 x hx y hy

private theorem delimStackValid_take (n k : Nat) (stack : List DelimRun)
    (hst : DelimStackValid n stack) : DelimStackValid n (stack.take k) := by
  refine ⟨fun d hd => hst.1 d (List.mem_of_mem_take hd), ?_⟩
  intro a b hab ha hb
  have ha' : a < stack.length := by simp [List.length_take] at ha; omega
  have hb' : b < stack.length := by simp [List.length_take] at hb; omega
  simp only [List.getElem_take]
  exact hst.2 a b hab ha' hb'

private theorem delimStackValid_drop (n k : Nat) (stack : List DelimRun)
    (hst : DelimStackValid n stack) : DelimStackValid n (stack.drop k) := by
  refine ⟨fun d hd => hst.1 d (List.mem_of_mem_drop hd), ?_⟩
  intro a b hab ha hb
  have ha' : k + a < stack.length := by simp [List.length_drop] at ha; omega
  have hb' : k + b < stack.length := by simp [List.length_drop] at hb; omega
  simp only [List.getElem_drop]
  exact hst.2 (k + a) (k + b) (by omega) ha' hb'

private theorem atomic_step_inv (chars : List Char) (i next : Nat)
    (brackets : List BracketOpener) (delims : List DelimRun) (out : List InlineSpan)
    (item : InlineSpan)
    (hnext : i < next ∧ next ≤ chars.length)
    (hitemSpan : item.span.start = i ∧ item.span.stop = next)
    (hitemValid : SpanValid chars.length item)
    (hdel : ∀ d ∈ delims, d.start + d.len ≤ i ∧ chars[d.start + d.len]? ≠ some d.ch.toChar)
    (hout : ∀ x ∈ out, SpanValid chars.length x ∧ x.span.stop ≤ i)
    (hpair : ∀ x ∈ out, ∀ y ∈ out, PairValid x y)
    (hdisj : DisjointFromStack out delims)
    (hbr : ∀ b ∈ brackets, BracketValid i delims out b) :
    (∀ d ∈ delims, d.start + d.len ≤ next ∧ chars[d.start + d.len]? ≠ some d.ch.toChar) ∧
    (∀ x ∈ item :: out, SpanValid chars.length x ∧ x.span.stop ≤ next) ∧
    (∀ x ∈ item :: out, ∀ y ∈ item :: out, PairValid x y) ∧
    DisjointFromStack (item :: out) delims ∧
    (∀ b ∈ brackets, BracketValid next delims (item :: out) b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d hd; have := hdel d hd; exact ⟨by omega, this.2⟩
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨hitemValid, by omega⟩
    · have := hout x hx; exact ⟨this.1, by omega⟩
  · intro x hx y hy
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact pairValid_refl hitemValid
    · have hyV := hout y hy
      exact pairValid_disjoint (Or.inr (by omega)) ⟨hitemValid.1, hitemValid.2.2.1, hitemValid.2.2.2.2.1⟩ hyV.1.1
    · have hxV := hout x hx
      exact pairValid_disjoint (Or.inl (by omega)) ⟨hxV.1.1, hxV.1.2.2.1, hxV.1.2.2.2.2.1⟩ hitemValid.1
    · exact hpair x hx y hy
  · intro y hy d hd
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · right; have := (hdel d hd).1; omega
    · exact hdisj y hy d hd
  · intro b hb
    have hbb := hbr b hb
    have hbi := hbb.1
    refine ⟨by omega, hbb.2.1, hbb.2.2.1, hbb.2.2.2.1, ?_⟩
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · right; omega
    · exact hbb.2.2.2.2 y hy

private theorem skip_step_inv (chars : List Char) (i next : Nat)
    (brackets : List BracketOpener) (delims : List DelimRun) (out : List InlineSpan)
    (hnext : i ≤ next)
    (hdel : ∀ d ∈ delims, d.start + d.len ≤ i ∧ chars[d.start + d.len]? ≠ some d.ch.toChar)
    (hout : ∀ x ∈ out, SpanValid chars.length x ∧ x.span.stop ≤ i)
    (hbr : ∀ b ∈ brackets, BracketValid i delims out b) :
    (∀ d ∈ delims, d.start + d.len ≤ next ∧ chars[d.start + d.len]? ≠ some d.ch.toChar) ∧
    (∀ x ∈ out, SpanValid chars.length x ∧ x.span.stop ≤ next) ∧
    (∀ b ∈ brackets, BracketValid next delims out b) := by
  refine ⟨fun d hd => ⟨by have := (hdel d hd).1; omega, (hdel d hd).2⟩,
    fun x hx => ⟨(hout x hx).1, by have := (hout x hx).2; omega⟩,
    fun b hb => ⟨by have := (hbr b hb).1; omega, (hbr b hb).2.1, (hbr b hb).2.2.1, (hbr b hb).2.2.2.1, (hbr b hb).2.2.2.2⟩⟩

private theorem scanLoopFuel_inv (tokens : Bool) (chars : List Char)
    (fuel i : Nat) (brackets : List BracketOpener) (delims : List DelimRun)
    (out : List InlineSpan) :
    i ≤ chars.length →
    DelimStackValid chars.length delims →
    (∀ d ∈ delims, d.start + d.len ≤ i ∧ chars[d.start + d.len]? ≠ some d.ch.toChar) →
    (∀ x ∈ out, SpanValid chars.length x ∧ x.span.stop ≤ i) →
    (∀ x ∈ out, ∀ y ∈ out, PairValid x y) →
    DisjointFromStack out delims →
    (∀ b ∈ brackets, BracketValid i delims out b) →
    BracketsMonotone brackets →
    let res := scanLoopFuel .correct tokens chars fuel i brackets delims out
    (∀ x ∈ res, SpanValid chars.length x) ∧
    (∀ x ∈ res, ∀ y ∈ res, PairValid x y) := by
  fun_induction scanLoopFuel .correct tokens chars fuel i brackets delims out
  all_goals intro hile hst hdel hout hpair hdisj hbr hmono
  · exact finishScan_inv chars _ _ hst (fun x hx => (hout x hx).1) hpair hdisj
  · exact finishScan_inv chars _ _ hst (fun x hx => (hout x hx).1) hpair hdisj
  · next fuel i brackets delims out c hc _ step ih =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    have hstep : i + step ≤ chars.length := by
      dsimp only [step, EmphasisPolicy.correct, ↓reduceIte]
      exact escapedLen_le chars i hlt
    have ⟨hd', ho', hb'⟩ := skip_step_inv chars i (i + step) brackets delims out (by omega) hdel hout hbr
    exact ih hstep hst hd' ho' hpair hdisj hb' hmono
  · next fuel i brackets delims out c hc _ hbt openLen close hcl item next ih =>
    have hget : chars[i]? = some '`' := by rw [hc, beq_iff_eq.mp hbt]
    have ⟨hpos, _, _⟩ := runLen_bounds chars i '`' hget
    have ⟨hcl1, hcl2⟩ := findCodeCloseFuel_bounds chars openLen _ (i + openLen) close hcl
    have hnextEq : next = close + openLen := by simp [next, EmphasisPolicy.correct]
    have hitemValid : SpanValid chars.length item := by
      refine ⟨by simp [item]; omega, by simp [item]; omega, by simp [item],
        by simp [item]; omega, by simp [item], by simp [item], by simp [item]⟩
    have ⟨hd', ho', hp', hdj', hb'⟩ := atomic_step_inv chars i next brackets delims out item
      ⟨by omega, by omega⟩ ⟨rfl, by simp [item, hnextEq]⟩ hitemValid hdel hout hpair hdisj hbr
    exact ih (by omega) hst hd' ho' hp' hdj' hb' hmono
  · next fuel i brackets delims out c hc _ hbt openLen _ ih =>
    have hget : chars[i]? = some '`' := by rw [hc, beq_iff_eq.mp hbt]
    have ⟨_, hle, _⟩ := runLen_bounds chars i '`' hget
    have ⟨hd', ho', hb'⟩ := skip_step_inv chars i (i + openLen) brackets delims out (by omega) hdel hout hbr
    exact ih hle hst hd' ho' hpair hdisj hb' hmono
  · next fuel i brackets delims out c hc _ _ _ h2 close hcl item next ih =>
    have ⟨hcl1, hcl2⟩ := findDisplayMathCloseFuel_bounds chars _ (i + 2) close hcl
    have hnextEq : next = close + 2 := by simp [next, EmphasisPolicy.correct]
    have hitemValid : SpanValid chars.length item := by
      refine ⟨by simp [item]; omega, by simp [item]; omega, by simp [item],
        by simp [item]; omega, by simp [item], by simp [item], by simp [item]⟩
    have ⟨hd', ho', hp', hdj', hb'⟩ := atomic_step_inv chars i next brackets delims out item
      ⟨by omega, by omega⟩ ⟨rfl, by simp [item, hnextEq]⟩ hitemValid hdel hout hpair hdisj hbr
    exact ih (by omega) hst hd' ho' hp' hdj' hb' hmono
  · next fuel i brackets delims out c hc _ _ _ h2 _ ih =>
    have hlt2 : i + 1 < chars.length := (List.getElem?_eq_some_iff.mp (beq_iff_eq.mp h2)).1
    have ⟨hd', ho', hb'⟩ := skip_step_inv chars i (i + 2) brackets delims out (by omega) hdel hout hbr
    exact ih (by omega) hst hd' ho' hpair hdisj hb' hmono
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ ih =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    have ⟨hd', ho', hb'⟩ := skip_step_inv chars i (i + 1) brackets delims out (by omega) hdel hout hbr
    exact ih (by omega) hst hd' ho' hpair hdisj hb' hmono
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ close hcl item next ih =>
    have ⟨hcl1, hcl2⟩ := findInlineMathCloseFuel_bounds chars _ (i + 1) close hcl
    have hnextEq : next = close + 1 := by simp [next, EmphasisPolicy.correct]
    have hitemValid : SpanValid chars.length item := by
      refine ⟨by simp [item]; omega, by simp [item]; omega, by simp [item],
        by simp [item]; omega, by simp [item], by simp [item], by simp [item]⟩
    have ⟨hd', ho', hp', hdj', hb'⟩ := atomic_step_inv chars i next brackets delims out item
      ⟨by omega, by omega⟩ ⟨rfl, by simp [item, hnextEq]⟩ hitemValid hdel hout hpair hdisj hbr
    exact ih (by omega) hst hd' ho' hp' hdj' hb' hmono
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ ih =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    have ⟨hd', ho', hb'⟩ := skip_step_inv chars i (i + 1) brackets delims out (by omega) hdel hout hbr
    exact ih (by omega) hst hd' ho' hpair hdisj hb' hmono
  · next fuel i brackets delims out c hc _ _ _ _ _ ih =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    have ⟨hd', ho', hb'⟩ := skip_step_inv chars i (i + 1) brackets delims out (by omega) hdel hout hbr
    exact ih (by omega) hst hd' ho' hpair hdisj hb' hmono
  · next fuel i brackets delims out c hc _ _ _ _ stop ha item next ih =>
    have ⟨ha1, ha2⟩ := autolinkEnd_bounds chars i stop ha
    have hnextEq : next = stop := by simp [next, EmphasisPolicy.correct]
    have hitemValid : SpanValid chars.length item := by
      refine ⟨by simp [item]; omega, by simp [item]; omega, by simp [item],
        by simp [item]; omega, by simp [item], by simp [item], by simp [item]⟩
    have ⟨hd', ho', hp', hdj', hb'⟩ := atomic_step_inv chars i next brackets delims out item
      ⟨by omega, by omega⟩ ⟨rfl, by simp [item, hnextEq]⟩ hitemValid hdel hout hpair hdisj hbr
    exact ih (by omega) hst hd' ho' hp' hdj' hb' hmono
  · next fuel i brackets delims out c hc _ _ _ _ _ stop he item next ih =>
    have he' : emailAutolinkEnd chars i = some stop := by simpa [EmphasisPolicy.correct] using he
    have ⟨he1, he2⟩ := emailAutolinkEnd_bounds chars i stop he'
    have hnextEq : next = stop := by simp [next, EmphasisPolicy.correct]
    have hitemValid : SpanValid chars.length item := by
      refine ⟨by simp [item]; omega, by simp [item]; omega, by simp [item],
        by simp [item]; omega, by simp [item], by simp [item], by simp [item]⟩
    have ⟨hd', ho', hp', hdj', hb'⟩ := atomic_step_inv chars i next brackets delims out item
      ⟨by omega, by omega⟩ ⟨rfl, by simp [item, hnextEq]⟩ hitemValid hdel hout hpair hdisj hbr
    exact ih (by omega) hst hd' ho' hp' hdj' hb' hmono
  · next fuel i brackets delims out c hc _ _ _ _ _ _ stop hh item next ih =>
    have ⟨hh1, hh2⟩ := htmlEnd_bounds chars i stop hh
    have hnextEq : next = stop := by simp [next, EmphasisPolicy.correct]
    have hitemValid : SpanValid chars.length item := by
      refine ⟨by simp [item]; omega, by simp [item]; omega, by simp [item],
        by simp [item]; omega, by simp [item], by simp [item], by simp [item]⟩
    have ⟨hd', ho', hp', hdj', hb'⟩ := atomic_step_inv chars i next brackets delims out item
      ⟨by omega, by omega⟩ ⟨rfl, by simp [item, hnextEq]⟩ hitemValid hdel hout hpair hdisj hbr
    exact ih (by omega) hst hd' ho' hp' hdj' hb' hmono
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ ih =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    have ⟨hd', ho', hb'⟩ := skip_step_inv chars i (i + 1) brackets delims out (by omega) hdel hout hbr
    exact ih (by omega) hst hd' ho' hpair hdisj hb' hmono
  · next fuel i brackets delims out c hc _ _ _ _ _ b ih =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    have ⟨hd', ho', hb'⟩ := skip_step_inv chars i (i + 1) brackets delims out (by omega) hdel hout hbr
    apply ih (by omega) hst hd' ho' hpair hdisj
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · refine ⟨by simp [b], by simp [b], ?_, ?_, ?_⟩
        · intro k hk hkl
          have hd := (hdel delims[k] (List.getElem_mem hkl)).1
          simp [b, BracketLinkStart]; omega
        · intro k hk hkl; simp [b] at hk; omega
        · intro y hy; left; have := (hout y hy).2; simp [b, BracketLinkStart]; omega
      · exact hb' x hx
    · cases brackets with
      | nil => trivial
      | cons b2 rest =>
        have hb2 := hbr b2 List.mem_cons_self
        refine ⟨hb2.2.1, ?_, hmono⟩
        simp [b, BracketLinkStart]; exact hb2.1
  · next fuel i brackets delims out c hc _ _ _ _ _ hbang b ih =>
    have hlt2 : i + 1 < chars.length := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hbang
      exact (List.getElem?_eq_some_iff.mp hbang.2).1
    have ⟨hd', ho', hb'⟩ := skip_step_inv chars i (i + 2) brackets delims out (by omega) hdel hout hbr
    apply ih (by omega) hst hd' ho' hpair hdisj
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · refine ⟨by simp [b], by simp [b], ?_, ?_, ?_⟩
        · intro k hk hkl
          have hd := (hdel delims[k] (List.getElem_mem hkl)).1
          simp [b, BracketLinkStart]; omega
        · intro k hk hkl; simp [b] at hk; omega
        · intro y hy; left; have := (hout y hy).2; simp [b, BracketLinkStart]; omega
      · exact hb' x hx
    · cases brackets with
      | nil => trivial
      | cons b2 rest =>
        have hb2 := hbr b2 List.mem_cons_self
        refine ⟨hb2.2.1, ?_, hmono⟩
        simp [b, BracketLinkStart]; exact hb2.1
  · next fuel i delims out c hc _ _ _ _ _ _ _ ih =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    have ⟨hd', ho', hb'⟩ := skip_step_inv chars i (i + 1) [] delims out (by omega) hdel hout hbr
    exact ih (by omega) hst hd' ho' hpair hdisj hb' trivial
  · next fuel i delims out c hc _ _ _ _ _ _ _ opener rest _ ih =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    have ⟨hd', ho', hb'⟩ := skip_step_inv chars i (i + 1) (opener :: rest) delims out (by omega) hdel hout hbr
    have hmono' : BracketsMonotone rest := by cases rest <;> first | trivial | exact hmono.2.2
    exact ih (by omega) hst hd' ho' hpair hdisj (fun b hb => hb' b (List.mem_cons_of_mem _ hb)) hmono'
  · next fuel i delims out c hc _ _ _ _ _ _ _ opener rest _ _ ih =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    have ⟨hd', ho', hb'⟩ := skip_step_inv chars i (i + 1) (opener :: rest) delims out (by omega) hdel hout hbr
    have hmono' : BracketsMonotone rest := by cases rest <;> first | trivial | exact hmono.2.2
    exact ih (by omega) hst hd' ho' hpair hdisj (fun b hb => hb' b (List.mem_cons_of_mem _ hb)) hmono'
  · next fuel i delims out c hc _ _ _ _ _ _ _ opener rest _ destEnd hdest linkStart linkItem rest' _ _ below above labelEmph ih =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    have ⟨hd1, hd2⟩ := destinationEnd_bounds .correct chars (i + 1) destEnd hdest
    have hopValid := hbr opener List.mem_cons_self
    have hopBrLt : opener.bracketIdx < i := hopValid.1
    have hlsEq : linkStart = BracketLinkStart opener := rfl
    have hlsLe : linkStart ≤ opener.bracketIdx := by
      dsimp only [linkStart]; split <;> omega
    have hlinkValid : SpanValid chars.length linkItem := by
      refine ⟨by simp [linkItem]; omega, by simp [linkItem]; omega, by simp [linkItem]; omega,
        by simp [linkItem]; omega, by simp [linkItem]; omega, by simp [linkItem], by simp [linkItem]⟩
    have hbelowSt : DelimStackValid chars.length below := delimStackValid_take chars.length opener.delimStackLen delims hst
    have haboveSt : DelimStackValid chars.length above := delimStackValid_drop chars.length opener.delimStackLen delims hst
    have haboveRange : ∀ d ∈ above, opener.bracketIdx + 1 ≤ d.start ∧ d.start + d.len ≤ i := by
      intro d hd
      rcases List.getElem_of_mem hd with ⟨j, hj, rfl⟩
      have hj' : opener.delimStackLen + j < delims.length := by simp [above, List.length_drop] at hj; omega
      simp only [above, List.getElem_drop]
      exact ⟨hopValid.2.2.2.1 (opener.delimStackLen + j) (by omega) hj',
        (hdel delims[opener.delimStackLen + j] (List.getElem_mem hj')).1⟩
    have hbelowStop : ∀ d ∈ below, d.start + d.len ≤ linkStart := by
      intro d hd
      rcases List.getElem_of_mem hd with ⟨j, hj, rfl⟩
      have hdlLe := hopValid.2.1
      have hj1 : j < opener.delimStackLen := by simp [below, List.length_take] at hj; omega
      have hj2 : j < delims.length := by omega
      simp only [below, List.getElem_take]
      exact hopValid.2.2.1 j hj1 hj2
    have hlabelOut : ∀ x ∈ out, opener.bracketIdx + 1 ≤ x.span.start →
        SpanValid chars.length x ∧ opener.bracketIdx + 1 ≤ x.span.start ∧ x.span.stop ≤ i :=
      fun x hx hge => ⟨(hout x hx).1, hge, (hout x hx).2⟩
    let innerOut := out.filter (fun y => decide (opener.bracketIdx + 1 ≤ y.span.start))
    have hinnerSub : ∀ y ∈ innerOut, y ∈ out ∧ opener.bracketIdx + 1 ≤ y.span.start := by
      intro y hy; simp only [innerOut, List.mem_filter, decide_eq_true_eq] at hy; exact hy
    have ⟨hlemphV, hlemphPair⟩ := processEmphasisFuel_inv chars.length (opener.bracketIdx + 1) i
      ((totalDelimChars above + 1) * (above.length + 1)) above 0 innerOut
      haboveSt haboveRange
      (fun x hx => hlabelOut x (hinnerSub x hx).1 (hinnerSub x hx).2)
      (fun x hx y hy => hpair x (hinnerSub x hx).1 y (hinnerSub y hy).1)
      (fun y hy d hd => hdisj y (hinnerSub y hy).1 d (List.mem_of_mem_drop hd))
    have hlemphAcc : (processEmphasisFuel .correct ((totalDelimChars above + 1) * (above.length + 1)) above 0 innerOut).2 =
        innerOut.reverse ++ labelEmph :=
      processEmphasisFuel_acc_eq _ above 0 innerOut
    have hlemphMem : ∀ e ∈ labelEmph,
        e ∈ (processEmphasisFuel .correct ((totalDelimChars above + 1) * (above.length + 1)) above 0 innerOut).2 := by
      intro e he; rw [hlemphAcc]; exact List.mem_append_right _ he
    have hinnerMem : ∀ y ∈ out, opener.bracketIdx + 1 ≤ y.span.start →
        y ∈ (processEmphasisFuel .correct ((totalDelimChars above + 1) * (above.length + 1)) above 0 innerOut).2 := by
      intro y hy hge
      rw [hlemphAcc]
      apply List.mem_append_left
      rw [List.mem_reverse]
      simp only [innerOut, List.mem_filter, decide_eq_true_eq]
      exact ⟨hy, hge⟩
    have hlemphIn : ∀ e ∈ labelEmph, SpanValid chars.length e ∧ opener.bracketIdx + 1 ≤ e.span.start ∧ e.span.stop ≤ i :=
      fun e he => hlemphV e (hlemphMem e he)
    have hbelowDel : ∀ d ∈ below, d.start + d.len ≤ destEnd ∧ chars[d.start + d.len]? ≠ some d.ch.toChar := by
      intro d hd
      have hdm := hdel d (List.mem_of_mem_take hd)
      exact ⟨by omega, hdm.2⟩
    have houtNew : ∀ x ∈ labelEmph ++ linkItem :: out, SpanValid chars.length x ∧ x.span.stop ≤ destEnd := by
      intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · have := hlemphIn x hx; exact ⟨this.1, by omega⟩
      · exact ⟨hlinkValid, by simp [linkItem]⟩
      · have := hout x hx; exact ⟨this.1, by omega⟩
    have hpairNew : ∀ x ∈ labelEmph ++ linkItem :: out, ∀ y ∈ labelEmph ++ linkItem :: out, PairValid x y := by
      intro x hx y hy
      simp only [List.mem_append, List.mem_cons] at hx hy
      rcases hx with hx | rfl | hx <;> rcases hy with hy | rfl | hy
      · exact hlemphPair x (hlemphMem x hx) y (hlemphMem y hy)
      · have hxI := hlemphIn x hx
        refine ⟨?_, ?_, ?_, ?_⟩
        · unfold spansWellNested
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          exact Or.inr ⟨by simp [linkItem]; omega, by simp [linkItem]; omega⟩
        · intro _ h1 h2; simp [linkItem] at h1 h2; omega
        · intro _ he; simp [linkItem, isEmphasisKind] at he
        · intro hl he; simp [linkItem, isEmphasisKind] at he
      · have hxI := hlemphIn x hx
        rcases hopValid.2.2.2.2 y hy with hleft | hinner
        · exact pairValid_disjoint (Or.inr (by omega)) ⟨hxI.1.1, hxI.1.2.2.1, hxI.1.2.2.2.2.1⟩ (hout y hy).1.1
        · exact hlemphPair x (hlemphMem x hx) y (hinnerMem y hy hinner)
      · have hyI := hlemphIn y hy
        refine ⟨?_, ?_, ?_, ?_⟩
        · unfold spansWellNested
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          exact Or.inl (Or.inr ⟨by simp [linkItem]; omega, by simp [linkItem]; omega⟩)
        · intro he _ _; simp [linkItem, isEmphasisKind] at he
        · intro ha _; simp [linkItem, isAtomicKind] at ha
        · intro _ _ _ _; left; simp [linkItem]; exact ⟨hyI.2.1, hyI.2.2⟩
      · exact pairValid_refl hlinkValid
      · have hyO := hout y hy
        rcases hopValid.2.2.2.2 y hy with hleft | hinner
        · exact pairValid_disjoint (Or.inr (by simp [linkItem]; omega)) ⟨hlinkValid.1, hlinkValid.2.2.1, hlinkValid.2.2.2.2.1⟩ hyO.1.1
        · refine ⟨?_, ?_, ?_, ?_⟩
          · unfold spansWellNested
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            exact Or.inl (Or.inr ⟨by simp [linkItem]; omega, by simp [linkItem]; omega⟩)
          · intro he _ _; simp [linkItem, isEmphasisKind] at he
          · intro ha _; simp [linkItem, isAtomicKind] at ha
          · intro _ _ _ _; left; simp [linkItem]; exact ⟨hinner, hyO.2⟩
      · have hyI := hlemphIn y hy
        rcases hopValid.2.2.2.2 x hx with hleft | hinner
        · have hxO := hout x hx
          exact pairValid_disjoint (Or.inl (by omega)) ⟨hxO.1.1, hxO.1.2.2.1, hxO.1.2.2.2.2.1⟩ hyI.1.1
        · exact hlemphPair x (hinnerMem x hx hinner) y (hlemphMem y hy)
      · have hxO := hout x hx
        rcases hopValid.2.2.2.2 x hx with hleft | hinner
        · exact pairValid_disjoint (Or.inl (by simp [linkItem]; omega)) ⟨hxO.1.1, hxO.1.2.2.1, hxO.1.2.2.2.2.1⟩ hlinkValid.1
        · refine ⟨?_, ?_, ?_, ?_⟩
          · unfold spansWellNested
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            exact Or.inr ⟨by simp [linkItem]; omega, by simp [linkItem]; omega⟩
          · intro _ h1 h2; simp [linkItem] at h1 h2; omega
          · intro _ he; simp [linkItem, isEmphasisKind] at he
          · intro _ he; simp [linkItem, isEmphasisKind] at he
      · exact hpair x hx y hy
    have hdisjNew : DisjointFromStack (labelEmph ++ linkItem :: out) below := by
      intro y hy d hd
      have hds := hbelowStop d hd
      simp only [List.mem_append, List.mem_cons] at hy
      rcases hy with hy | rfl | hy
      · right; have := hlemphIn y hy; omega
      · right; simp [linkItem]; exact hds
      · exact hdisj y hy d (List.mem_of_mem_take hd)
    have hrestValid : (∀ b ∈ rest, BracketValid destEnd below (labelEmph ++ linkItem :: out) b) ∧
        BracketsMonotone rest := by
      cases rest with
      | nil => exact ⟨by simp, trivial⟩
      | cons b2 rest2 =>
        have hmono2 : BracketsMonotone (b2 :: rest2) := hmono.2.2
        have hleTop : ∀ b ∈ b2 :: rest2, b.delimStackLen ≤ opener.delimStackLen ∧ b.bracketIdx + 1 ≤ linkStart := by
          have hchain : ∀ bs, BracketsMonotone bs →
              ∀ x y, bs = x :: y →
              ∀ b ∈ y, b.delimStackLen ≤ x.delimStackLen ∧ b.bracketIdx + 1 ≤ BracketLinkStart x := by
            intro bs
            induction bs with
            | nil => intro _ _ _ h; cases h
            | cons u us ihu =>
              intro hm x y heq b hb
              injection heq with h1 h2; subst h1; subst h2
              cases us with
              | nil => cases hb
              | cons v vs =>
                simp only [List.mem_cons] at hb
                rcases hb with rfl | hb
                · exact ⟨hm.1, hm.2.1⟩
                · have hrec := ihu hm.2.2 v vs rfl b hb
                  have hvle : BracketLinkStart v ≤ v.bracketIdx := by dsimp only [BracketLinkStart]; split <;> omega
                  have hm1 := hm.1
                  have hm2 := hm.2.1
                  exact ⟨by omega, by omega⟩
          exact hchain (opener :: b2 :: rest2) hmono opener (b2 :: rest2) rfl
        refine ⟨?_, hmono2⟩
        intro b hb
        have hbb := hbr b (List.mem_cons_of_mem _ hb)
        have hbb1 := hbb.1
        have ⟨hdl, hbl⟩ := hleTop b hb
        have hbelowLen : below.length = opener.delimStackLen := List.length_take_of_le hopValid.2.1
        have hdlLe := hopValid.2.1
        refine ⟨by omega, by rw [hbelowLen]; exact hdl, ?_, ?_, ?_⟩
        · intro k hk hkl
          have hk' : k < delims.length := by omega
          simp only [below, List.getElem_take]
          exact hbb.2.2.1 k hk hk'
        · intro k hk hkl
          have hk' : k < delims.length := by omega
          simp only [below, List.getElem_take]
          exact hbb.2.2.2.1 k hk hk'
        · intro y hy
          simp only [List.mem_append, List.mem_cons] at hy
          rcases hy with hy | rfl | hy
          · right; have := (hlemphIn y hy).2.1; omega
          · right; simp [linkItem]; omega
          · exact hbb.2.2.2.2 y hy
    have hrest'Valid : (∀ b ∈ rest', BracketValid destEnd below (labelEmph ++ linkItem :: out) b) ∧
        BracketsMonotone rest' := by
      dsimp only [rest']
      split
      · exact hrestValid
      · exact deactivateLinks_inv destEnd below (labelEmph ++ linkItem :: out) rest hrestValid.1 hrestValid.2
    exact ih hd2 hbelowSt hbelowDel houtNew hpairNew hdisjNew hrest'Valid.1 hrest'Valid.2
  · next hsc _ => simp [EmphasisPolicy.correct] at hsc
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ rawStop r cand closes stop hword item next _ ih =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    have hw2 : stop ≤ chars.length := tagStop_le chars (i + 1) closes (by omega)
    have hgt : i + 1 < stop := by
      simp only [isPriorityWord, Bool.or_eq_true] at hword
      rcases hword with (h | h) | h
      · exact sliceEqWord_gt chars (i + 1) stop 'h' ['i', 'g', 'h'] h
      · exact sliceEqWord_gt chars (i + 1) stop 'm' ['e', 'd'] h
      · exact sliceEqWord_gt chars (i + 1) stop 'l' ['o', 'w'] h
    have hnextEq : next = stop := by simp [next, EmphasisPolicy.correct]
    have hitemValid : SpanValid chars.length item := by
      refine ⟨by simp [item]; omega, by simp [item]; omega, by simp [item],
        by simp [item]; omega, by simp [item], by simp [item], by simp [item]⟩
    have ⟨hd', ho', hp', hdj', hb'⟩ := atomic_step_inv chars i next brackets delims out item
      ⟨by omega, by omega⟩ ⟨rfl, by simp [item, hnextEq]⟩ hitemValid hdel hout hpair hdisj hbr
    exact ih (by omega) hst hd' ho' hp' hdj' hb' hmono
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    have ⟨hd', ho', hb'⟩ := skip_step_inv chars i (i + 1) brackets delims out (by omega) hdel hout hbr
    exact ih (by omega) hst hd' ho' hpair hdisj hb' hmono
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ _ rawStop r cand closes stop hlet item next _ ih =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    have hw2 : stop ≤ chars.length := tagStop_le chars (i + 1) closes (by omega)
    have hgt : i + 1 < stop := sliceHasLetter_gt chars (i + 1) stop hlet
    have hnextEq : next = stop := by simp [next, EmphasisPolicy.correct]
    have hitemValid : SpanValid chars.length item := by
      refine ⟨by simp [item]; omega, by simp [item]; omega, by simp [item],
        by simp [item]; omega, by simp [item], by simp [item], by simp [item]⟩
    have ⟨hd', ho', hp', hdj', hb'⟩ := atomic_step_inv chars i next brackets delims out item
      ⟨by omega, by omega⟩ ⟨rfl, by simp [item, hnextEq]⟩ hitemValid hdel hout hpair hdisj hbr
    exact ih (by omega) hst hd' ho' hp' hdj' hb' hmono
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    have ⟨hd', ho', hb'⟩ := skip_step_inv chars i (i + 1) brackets delims out (by omega) hdel hout hbr
    exact ih (by omega) hst hd' ho' hpair hdisj hb' hmono
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ _ _ nameEnd hname close hcl item next ih =>
    have ⟨hcl1, hcl2⟩ := findTokenCloseFuel_bounds chars _ (nameEnd + 1) close hcl
    have hng : nameEnd > i + 1 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hname; exact hname.1
    have hnextEq : next = close + 1 := by simp [next, EmphasisPolicy.correct]
    have hitemValid : SpanValid chars.length item := by
      refine ⟨by simp [item]; omega, by simp [item]; omega, by simp [item]; omega,
        by simp [item]; omega, by simp [item], by simp [item], by simp [item]⟩
    have ⟨hd', ho', hp', hdj', hb'⟩ := atomic_step_inv chars i next brackets delims out item
      ⟨by omega, by omega⟩ ⟨rfl, by simp [item, hnextEq]⟩ hitemValid hdel hout hpair hdisj hbr
    exact ih (by omega) hst hd' ho' hp' hdj' hb' hmono
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    have ⟨hd', ho', hb'⟩ := skip_step_inv chars i (i + 1) brackets delims out (by omega) hdel hout hbr
    exact ih (by omega) hst hd' ho' hpair hdisj hb' hmono
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    have ⟨hd', ho', hb'⟩ := skip_step_inv chars i (i + 1) brackets delims out (by omega) hdel hout hbr
    exact ih (by omega) hst hd' ho' hpair hdisj hb' hmono
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ _ _ hdelim dch len nb escaped co cc extraOut delims' ih =>
    have ⟨hpos, hle, hne⟩ := runLen_bounds chars i c hc
    have hdchOk : (dch = .star ∨ dch = .underscore) ∧ dch.toChar = c := by
      simp only [EmphasisPolicy.correct, Bool.false_and, Bool.or_false,
        Bool.or_eq_true, beq_iff_eq] at hdelim
      rcases hdelim with rfl | rfl
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr rfl, rfl⟩
    have hextra : extraOut = [] := by
      dsimp only [extraOut, EmphasisPolicy.correct]
      simp
    rw [hextra, List.nil_append]
    let newD : DelimRun := { ch := dch, start := i, len := len, origLen := len, canOpen := co, canClose := cc }
    have hst' : DelimStackValid chars.length delims' := by
      dsimp only [delims']
      split
      · refine ⟨?_, ?_⟩
        · intro d hd
          simp only [List.mem_append, List.mem_singleton] at hd
          rcases hd with hd | rfl
          · exact hst.1 d hd
          · exact ⟨hpos, hle, hdchOk.1⟩
        · intro a b hab ha hb
          simp only [List.length_append, List.length_singleton] at ha hb
          by_cases hb' : b < delims.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hb']
            exact hst.2 a b hab (by omega) hb'
          · have hbeq : b = delims.length := by omega
            have ha' : a < delims.length := by omega
            rw [List.getElem_append_left ha']
            rw [List.getElem_append_right (by omega)]
            simp only [hbeq, Nat.sub_self, List.getElem_cons_zero]
            have hda := hdel delims[a] (List.getElem_mem ha')
            refine ⟨hda.1, fun hchEq => ?_⟩
            by_cases hlt' : delims[a].start + delims[a].len < i
            · exact hlt'
            · exfalso
              have heqIdx : delims[a].start + delims[a].len = i := by omega
              have hcontra : chars[delims[a].start + delims[a].len]? = some delims[a].ch.toChar := by
                rw [heqIdx, hchEq, hdchOk.2, hc]
              exact hda.2 hcontra
      · exact hst
    have hdel' : ∀ d ∈ delims', d.start + d.len ≤ i + len ∧ chars[d.start + d.len]? ≠ some d.ch.toChar := by
      intro d hd
      rcases mem_ite_append_singleton' hd with hd | rfl
      · have := hdel d hd; exact ⟨by omega, this.2⟩
      · exact ⟨Nat.le_refl _, by rw [hdchOk.2]; exact hne⟩
    have hout' : ∀ x ∈ out, SpanValid chars.length x ∧ x.span.stop ≤ i + len :=
      fun x hx => ⟨(hout x hx).1, by have := (hout x hx).2; omega⟩
    have hdisj' : DisjointFromStack out delims' := by
      intro y hy d hd
      rcases mem_ite_append_singleton' hd with hd | rfl
      · exact hdisj y hy d hd
      · left; exact (hout y hy).2
    have hbr' : ∀ b ∈ brackets, BracketValid (i + len) delims' out b := by
      intro b hb
      have hbb := hbr b hb
      have hbb1 := hbb.1
      have hbb2 := hbb.2.1
      have hlenGe : delims.length ≤ delims'.length := by
        dsimp only [delims']; split <;> simp
      refine ⟨by omega, by omega, ?_, ?_, hbb.2.2.2.2⟩
      · intro k hk hkl
        have hk' : k < delims.length := by omega
        have hget : delims'[k] = delims[k] := by
          dsimp only [delims']; split
          · exact List.getElem_append_left hk'
          · rfl
        rw [hget]
        exact hbb.2.2.1 k hk hk'
      · intro k hk hkl
        by_cases hco : (co || cc) = true
        · have hdeq : delims' = delims ++ [newD] := by simp [delims', hco, newD]
          have hkl' : k < (delims ++ [newD]).length := by simpa [hdeq] using hkl
          have hget : delims'[k] = (delims ++ [newD])[k]'hkl' := by simp [hdeq]
          rw [hget]
          by_cases hk' : k < delims.length
          · rw [List.getElem_append_left hk']; exact hbb.2.2.2.1 k hk hk'
          · simp only [List.length_append, List.length_singleton] at hkl'
            have hkeq : k = delims.length := by omega
            rw [List.getElem_append_right (by omega)]
            simp only [hkeq, Nat.sub_self, List.getElem_cons_zero, newD]
            omega
        · have hdeq : delims' = delims := by simp [delims', hco]
          have hk' : k < delims.length := by simpa [hdeq] using hkl
          have hget : delims'[k] = delims[k]'hk' := by simp [hdeq]
          rw [hget]
          exact hbb.2.2.2.1 k hk hk'
    exact ih hle hst' hdel' hout' hpair hdisj' hbr' hmono
  · next fuel i brackets delims out c hc _ _ _ _ _ _ _ _ _ _ _ ih =>
    have hlt : i < chars.length := (List.getElem?_eq_some_iff.mp hc).1
    have ⟨hd', ho', hb'⟩ := skip_step_inv chars i (i + 1) brackets delims out (by omega) hdel hout hbr
    exact ih (by omega) hst hd' ho' hpair hdisj hb' hmono

theorem inline_spans_in_bounds_proof : InlineSpansInBounds .correct := by
  intro tokens chars x hx
  have ⟨hV, _⟩ := scanLoopFuel_inv tokens chars (chars.length + 1) 0 [] [] []
    (Nat.zero_le _) ⟨by simp, by intro a b _ ha; simp at ha⟩
    (by simp) (by simp) (by simp) (by simp [DisjointFromStack]) (by simp) trivial
  have h := hV x hx
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem emphasis_non_empty_and_delimiter_width_proof :
    EmphasisNonEmptyAndDelimiterWidth .correct := by
  intro tokens chars x hx
  have ⟨hV, _⟩ := scanLoopFuel_inv tokens chars (chars.length + 1) 0 [] [] []
    (Nat.zero_le _) ⟨by simp, by intro a b _ ha; simp at ha⟩
    (by simp) (by simp) (by simp) (by simp [DisjointFromStack]) (by simp) trivial
  have h := hV x hx
  exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem inline_spans_well_nested_proof : InlineSpansWellNested .correct := by
  intro tokens chars x y hx hy
  have ⟨_, hP⟩ := scanLoopFuel_inv tokens chars (chars.length + 1) 0 [] [] []
    (Nat.zero_le _) ⟨by simp, by intro a b _ ha; simp at ha⟩
    (by simp) (by simp) (by simp) (by simp [DisjointFromStack]) (by simp) trivial
  have h := hP x hx y hy
  exact ⟨h.1, h.2.1⟩

theorem atomic_precedence_proof : AtomicPrecedence .correct := by
  intro tokens chars a e ha he hat hemp
  have ⟨_, hP⟩ := scanLoopFuel_inv tokens chars (chars.length + 1) 0 [] [] []
    (Nat.zero_le _) ⟨by simp, by intro a b _ ha; simp at ha⟩
    (by simp) (by simp) (by simp) (by simp [DisjointFromStack]) (by simp) trivial
  exact (hP a ha e he).2.2.1 hat hemp

theorem link_label_scoping_proof : LinkLabelScoping .correct := by
  intro tokens chars l e hl he hlk hemp h1 h2
  have ⟨_, hP⟩ := scanLoopFuel_inv tokens chars (chars.length + 1) 0 [] [] []
    (Nat.zero_le _) ⟨by simp, by intro a b _ ha; simp at ha⟩
    (by simp) (by simp) (by simp) (by simp [DisjointFromStack]) (by simp) trivial
  exact (hP l hl e he).2.2.2 hlk hemp h1 h2

private theorem processEmphasis_singleton_empty (stack : List DelimRun) (h : stack.length ≤ 1) :
    (processEmphasisWith .correct stack).2 = [] := by
  unfold processEmphasisWith
  have hgen : ∀ fuel idx, (processEmphasisFuel .correct fuel stack idx []).2 = [] := by
    intro fuel
    induction fuel with
    | zero => intro idx; rfl
    | succ f ih =>
      intro idx
      unfold processEmphasisFuel
      cases hc : stack[idx]? with
      | none => rfl
      | some c =>
        have hlt : idx < stack.length := (List.getElem?_eq_some_iff.mp hc).1
        have hidx0 : idx = 0 := by omega
        subst hidx0
        dsimp only
        split
        · simp only [findOpenerIdx]
          exact ih 1
        · exact ih 1
  exact hgen _ 0

private theorem alnum_not_special (c : Char) (h : isAsciiAlnum c = true) :
    c ≠ '\\' ∧ c ≠ '`' ∧ c ≠ '$' ∧ c ≠ '<' ∧ c ≠ '[' ∧ c ≠ '!' ∧
    c ≠ ']' ∧ c ≠ '#' ∧ c ≠ '@' ∧ c ≠ '*' ∧ c ≠ '_' := by
  unfold isAsciiAlnum isAsciiAlpha isAsciiDigit at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro heq; subst heq; simp at h)

theorem escape_precedence_proof : EscapePrecedence .correct := by
  intro tokens dch w hdch _ halnum x hx
  let chars := ['\\', dch.toChar] ++ w ++ [dch.toChar]
  have hlen : chars.length = w.length + 3 := by simp [chars]
  have h0 : chars[0]? = some '\\' := by simp [chars]
  have h1 : chars[1]? = some dch.toChar := by simp [chars]
  have hesc : escapedLen chars 0 = 2 := by
    unfold escapedLen
    rw [h1]
    rcases hdch with rfl | rfl <;> decide
  have hstep0 : scanInlinesWith .correct tokens chars =
      scanLoopFuel .correct tokens chars (w.length + 3) 2 [] [] [] := by
    unfold scanInlinesWith
    rw [hlen]
    conv => lhs; unfold scanLoopFuel
    rw [h0]
    simp [EmphasisPolicy.correct, hesc]
  have hwalk' : ∀ m k, k + m = w.length →
      scanLoopFuel .correct tokens chars (m + 3) (2 + k) [] [] [] =
      scanLoopFuel .correct tokens chars 3 (2 + w.length) [] [] [] := by
    intro m
    induction m with
    | zero => intro k hk; simp only [Nat.add_zero] at hk; subst hk; rfl
    | succ m ih =>
      intro k hk
      have hklt : k < w.length := by omega
      have hget : chars[2 + k]? = some w[k] := by
        have hlt : 2 + k < (['\\', dch.toChar] ++ w).length := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        change ((['\\', dch.toChar] ++ w) ++ [dch.toChar])[2 + k]? = some w[k]
        rw [List.getElem?_append_left hlt]
        have hge2 : (['\\', dch.toChar] : List Char).length ≤ 2 + k := by simp
        rw [List.getElem?_append_right hge2]
        have hsub : 2 + k - (['\\', dch.toChar] : List Char).length = k := by simp
        rw [hsub]
        exact List.getElem?_eq_getElem hklt
      have hal : isAsciiAlnum w[k] = true := halnum w[k] (List.getElem_mem hklt)
      have hns := alnum_not_special w[k] hal
      conv => lhs; unfold scanLoopFuel
      rw [hget]
      simp only [EmphasisPolicy.correct, Bool.false_and,
        beq_eq_false_iff_ne.mpr hns.1, beq_eq_false_iff_ne.mpr hns.2.1,
        beq_eq_false_iff_ne.mpr hns.2.2.1, beq_eq_false_iff_ne.mpr hns.2.2.2.1,
        beq_eq_false_iff_ne.mpr hns.2.2.2.2.1, beq_eq_false_iff_ne.mpr hns.2.2.2.2.2.1,
        beq_eq_false_iff_ne.mpr hns.2.2.2.2.2.2.1, beq_eq_false_iff_ne.mpr hns.2.2.2.2.2.2.2.1,
        beq_eq_false_iff_ne.mpr hns.2.2.2.2.2.2.2.2.1, beq_eq_false_iff_ne.mpr hns.2.2.2.2.2.2.2.2.2.1,
        beq_eq_false_iff_ne.mpr hns.2.2.2.2.2.2.2.2.2.2,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hidx : 2 + k + 1 = 2 + (k + 1) := by omega
      rw [hidx]
      exact ih (k + 1) (by omega)
  have hnil : scanInlinesWith .correct tokens chars = [] := by
    rw [hstep0, hwalk' w.length 0 (by omega)]
    have hgetLast : chars[2 + w.length]? = some dch.toChar := by
      have hge : (['\\', dch.toChar] ++ w).length ≤ 2 + w.length := by simp; omega
      change ((['\\', dch.toChar] ++ w) ++ [dch.toChar])[2 + w.length]? = some dch.toChar
      rw [List.getElem?_append_right hge]
      have hsub : 2 + w.length - (['\\', dch.toChar] ++ w).length = 0 := by simp; omega
      rw [hsub]
      rfl
    have hrunLast : runLen chars (2 + w.length) dch.toChar = 1 := by
      unfold runLen
      have hsub : chars.length - (2 + w.length) = 1 := by omega
      rw [hsub]
      unfold runLenFuel
      rw [hgetLast]
      simp [runLenFuel]
    have hpast : chars[2 + w.length + 1]? = none := List.getElem?_eq_none (by omega)
    conv => lhs; unfold scanLoopFuel
    rw [hgetLast]
    have hdelim : (dch.toChar == '*' || dch.toChar == '_' || (EmphasisPolicy.correct.allowStrikethrough && dch.toChar == '~')) = true := by
      rcases hdch with rfl | rfl <;> decide
    have hnot :
        (dch.toChar == '\\') = false ∧ (dch.toChar == '`') = false ∧ (dch.toChar == '$') = false ∧
        (dch.toChar == '<') = false ∧ (dch.toChar == '[') = false ∧ (dch.toChar == '!') = false ∧
        (dch.toChar == ']') = false ∧ (dch.toChar == '#') = false ∧ (dch.toChar == '@') = false := by
      rcases hdch with rfl | rfl <;> decide
    simp only [hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2.1, hnot.2.2.2.2.2.1,
      hnot.2.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2.2,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, hdelim, hrunLast]
    have hextra : (!EmphasisPolicy.correct.nonEmptyOnly && decide (1 ≥ 2)) = false := rfl
    simp only [hextra, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    conv => lhs; unfold scanLoopFuel
    rw [hpast]
    dsimp only
    have hfin : ∀ ds, finishScan .correct ds [] = sortInlines ((processEmphasisWith .correct ds).2) := fun _ => rfl
    rw [hfin]
    have hlen1 : ∀ (P : Prop) [Decidable P] (d : DelimRun), (if P then [d] else []).length ≤ 1 := by
      intro P _ d; by_cases hP : P <;> simp [hP]
    rw [processEmphasis_singleton_empty _ (hlen1 _ _)]
    rfl
  rw [hnil] at hx
  cases hx

end AnthologyParse.Inline
