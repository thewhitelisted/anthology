import StrataParse.T2bContainers

namespace StrataParse.Model

private theorem defs_foldl_text : ∀ ts : List (List Char), ts.foldl Defs.feed .text = .text
  | [] => rfl
  | _ :: rs => defs_foldl_text rs

private theorem defLines_eq_of_not_hasText :
    ∀ (st : Defs) (c : Nat) (wt : Option Nat) (k : Nat) (ts : List (List Char)),
    (ts.foldl Defs.feed st).hasText = false →
    defLines st c wt k ts = k + ts.length
  | st, c, wt, k, [], h => by
    unfold defLines
    cases st <;> simp [Defs.hasText] at h ⊢
  | st, c, wt, k, line :: rest, h => by
    simp only [List.foldl_cons] at h
    unfold defLines
    dsimp only
    let noT := st == .dest && ((line[skipSpaces line 0]?).bind titleClose).isNone
    let c' := if noT then k else c
    let wt' := if noT || st == .start || st == .text then none else wt
    change (match st.feed line with
      | .start => defLines .start (k + 1) none (k + 1) rest
      | .dest => defLines .dest c' (some (k + 1)) (k + 1) rest
      | .text => maxOpt c' wt'
      | next => defLines next c' wt' (k + 1) rest) = k + (line :: rest).length
    cases hf : st.feed line with
    | text =>
      rw [hf, defs_foldl_text] at h; simp [Defs.hasText] at h
    | start =>
      rw [hf] at h
      have := defLines_eq_of_not_hasText .start (k + 1) none (k + 1) rest h
      simp only [List.length_cons]; omega
    | dest =>
      rw [hf] at h
      have := defLines_eq_of_not_hasText .dest c' (some (k + 1)) (k + 1) rest h
      simp only [List.length_cons]; omega
    | label a b0 =>
      rw [hf] at h
      have := defLines_eq_of_not_hasText (.label a b0) c' wt' (k + 1) rest h
      simp only [List.length_cons]; omega
    | colon a =>
      rw [hf] at h
      have := defLines_eq_of_not_hasText (.colon a) c' wt' (k + 1) rest h
      simp only [List.length_cons]; omega
    | title a b0 =>
      rw [hf] at h
      have := defLines_eq_of_not_hasText (.title a b0) c' wt' (k + 1) rest h
      simp only [List.length_cons]; omega

theorem hasText_of_definitionLines_lt (ts : List (List Char))
    (h : definitionLines ts < ts.length) : (ts.foldl Defs.feed .start).hasText = true := by
  cases hht : (ts.foldl Defs.feed .start).hasText with
  | true => rfl
  | false =>
    have heq := defLines_eq_of_not_hasText .start 0 none 0 ts hht
    simp only [definitionLines, Nat.zero_add] at h heq
    omega

theorem mathOpen_drop_zero (b : List Char) (at_ : Nat)
    (h : mathOpen b at_ = some .closed) : mathOpen (b.drop at_) 0 = some .closed := by
  unfold mathOpen at h ⊢
  simp only [List.drop_zero, prevNotDollar, beq_self_eq_true, Bool.true_or, Bool.and_true] at h ⊢
  cases h4 : (runOf (b.drop at_) '$' == 4 && restBlank ((b.drop at_).drop 4)) with
  | true => simp only [↓reduceIte]
  | false =>
    simp only [h4, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases h2 : (runOf (b.drop at_) '$' == 2) with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hp : (at_ == 0 || b[at_ - 1]? != some '$') with
      | true => simp only [h2, hp, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h; exact h
      | false => simp only [h2, hp, Bool.and_false, Bool.not_false, ↓reduceIte] at h; simp at h
    | false =>
      simp only [h2, Bool.false_and, Bool.not_false, ↓reduceIte] at h; simp at h

private theorem nameRun_drop (b : List Char) (at_ i : Nat) :
    nameRun (b.drop at_) i + at_ = nameRun b (at_ + i) := by
  fun_induction nameRun (b.drop at_) i with
  | case1 i c hget hcond ih =>
    have hget' : b[at_ + i]? = some c := by simpa [List.getElem?_drop] using hget
    conv => rhs; unfold nameRun
    rw [hget']; simp only [hcond, ↓reduceIte]
    have : at_ + (i + 1) = at_ + i + 1 := by omega
    rw [← this]; exact ih
  | case2 i c hget hcond =>
    have hget' : b[at_ + i]? = some c := by simpa [List.getElem?_drop] using hget
    conv => rhs; unfold nameRun
    rw [hget']; simp only [hcond, Bool.false_eq_true, ↓reduceIte]; omega
  | case3 i hget =>
    have hget' : b[at_ + i]? = none := by simpa [List.getElem?_drop] using hget
    conv => rhs; unfold nameRun
    rw [hget']; dsimp only; omega

private theorem tagName_drop (b : List Char) (at_ i : Nat) :
    tagName (b.drop at_) i + at_ = tagName b (at_ + i) := by
  unfold tagName
  simp only [List.getElem?_drop]
  cases b[at_ + i]? with
  | none => dsimp only; omega
  | some c =>
    dsimp only
    cases ha : asciiAlpha c with
    | true => simp only [↓reduceIte]; exact nameRun_drop b at_ i
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega

theorem htmlStartAt_endsOn_drop_zero (b : List Char) (at_ : Nat) (allow : Bool) (h : Html)
    (hs : htmlStartAt b at_ allow = some h) (he : h.endsOn (b.drop at_) = true) :
    htmlOneLine (b.drop at_) ∧
    htmlStartAt b at_ true = some h := by
  have hne_tag : h ≠ .tag := by intro ht; subst ht; simp [Html.endsOn] at he
  have hne_block : h ≠ .block := by intro hb; subst hb; simp [Html.endsOn] at he
  unfold htmlStartAt at hs
  cases hlt : (b[at_]? != some '<') with
  | true => simp only [hlt, ↓reduceIte] at hs; simp at hs
  | false =>
    have hlt0 : ((b.drop at_)[0]? != some '<') = false := by
      simp only [List.getElem?_drop, Nat.add_zero]; exact hlt
    have hdrop1 : (b.drop at_).drop 1 = b.drop (at_ + 1) := by rw [List.drop_drop]
    simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hs
    have hboth : htmlStartAt (b.drop at_) 0 true = some h ∧ htmlStartAt b at_ true = some h := by
      cases hc1 : startsWith (b.drop (at_ + 1)) "!--".toList with
      | true =>
        simp only [hc1, ↓reduceIte, Option.some.injEq] at hs; subst hs
        exact ⟨by unfold htmlStartAt; simp only [hlt0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hdrop1, hc1],
          by unfold htmlStartAt; simp only [hlt, Bool.false_eq_true, ↓reduceIte, hc1]⟩
      | false =>
        simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hs
        cases hc2 : startsWith (b.drop (at_ + 1)) "?".toList with
        | true =>
          simp only [hc2, ↓reduceIte, Option.some.injEq] at hs; subst hs
          exact ⟨by unfold htmlStartAt; simp only [hlt0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hdrop1, hc1, hc2],
            by unfold htmlStartAt; simp only [hlt, Bool.false_eq_true, ↓reduceIte, hc1, hc2]⟩
        | false =>
          simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hs
          cases hc3 : startsWith (b.drop (at_ + 1)) "![CDATA[".toList with
          | true =>
            simp only [hc3, ↓reduceIte, Option.some.injEq] at hs; subst hs
            exact ⟨by unfold htmlStartAt; simp only [hlt0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hdrop1, hc1, hc2, hc3],
              by unfold htmlStartAt; simp only [hlt, Bool.false_eq_true, ↓reduceIte, hc1, hc2, hc3]⟩
          | false =>
            simp only [hc3, Bool.false_eq_true, ↓reduceIte] at hs
            let closing := (b.drop (at_ + 1)).head? == some '/'
            let nameStart := at_ + 1 + (if closing then 1 else 0)
            let nameEnd := tagName b nameStart
            let name := (b.drop nameStart).take (nameEnd - nameStart)
            let after := b[nameEnd]?
            let ender := match after with | none => true | some c => spaceChar c || c == '>'
            have hrest_branch : ∀ (hnot4 : (b.drop (at_ + 1))[1]? = none ∨
                ∃ c1, (b.drop (at_ + 1))[1]? = some c1 ∧ ((b.drop (at_ + 1)).head? == some '!' && asciiAlpha c1) = false),
                (if !closing && rawTags.any (fun t => eqCi name t.toList) && ender then some .raw
                 else if blockTags.any (fun t => eqCi name t.toList) &&
                   (ender || (after == some '/' && b[nameEnd + 1]? == some '>')) then some .block
                 else if allow && nameStart < nameEnd then
                   match (if closing then closingTagEnd b nameEnd else openTagEnd b nameEnd) with
                   | some e => if restBlankFrom b e then some .tag else none
                   | none => none
                 else none) = some h →
                htmlStartAt (b.drop at_) 0 true = some h ∧ htmlStartAt b at_ true = some h := by
              intro hnot4 hs'
              by_cases hraw : (!closing && rawTags.any (fun t => eqCi name t.toList) && ender) = true
              · have hsraw : some Html.raw = some h := by simpa [hraw] using hs'
                injection hsraw with hh; subst hh
                have hns : at_ + (0 + 1 + if closing = true then 1 else 0) = nameStart := by
                  simp only [nameStart]; split <;> omega
                have hne_eq : tagName (b.drop at_) (0 + 1 + if closing = true then 1 else 0) + at_ = nameEnd := by
                  simp only [nameEnd]; rw [← hns]; exact tagName_drop b at_ _
                have hdrop_ns : (b.drop at_).drop (0 + 1 + if closing = true then 1 else 0) = b.drop nameStart := by
                  rw [List.drop_drop, hns]
                have hsub_eq : tagName (b.drop at_) (0 + 1 + if closing = true then 1 else 0) -
                    (0 + 1 + if closing = true then 1 else 0) = nameEnd - nameStart := by omega
                have hafter : (b.drop at_)[tagName (b.drop at_) (0 + 1 + if closing = true then 1 else 0)]? = after := by
                  simp only [after]; rw [List.getElem?_drop, Nat.add_comm, hne_eq]
                have hns0 : 1 + (if ((b.drop (at_ + 1)).head? == some '/') = true then 1 else 0) =
                    0 + 1 + (if closing = true then 1 else 0) := by simp only [closing]
                exact ⟨by
                  unfold htmlStartAt
                  simp only [hlt0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hdrop1, hc1, hc2, hc3]
                  rcases hnot4 with h1n | ⟨c1, h1s, hc4⟩
                  · simp only [h1n, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                    rw [hns0, hdrop_ns, hsub_eq, hafter]
                    change (if ((!closing && rawTags.any fun t => eqCi name t.toList) && ender) = true then some Html.raw else _) = some Html.raw
                    simp only [hraw, ↓reduceIte]
                  · simp only [h1s, hc4, Bool.false_eq_true, ↓reduceIte]
                    rw [hns0, hdrop_ns, hsub_eq, hafter]
                    change (if ((!closing && rawTags.any fun t => eqCi name t.toList) && ender) = true then some Html.raw else _) = some Html.raw
                    simp only [hraw, ↓reduceIte],
                  by
                  unfold htmlStartAt
                  simp only [hlt, Bool.false_eq_true, ↓reduceIte, hc1, hc2, hc3]
                  rcases hnot4 with h1n | ⟨c1, h1s, hc4⟩
                  · simp only [h1n, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                    change (if ((!closing && rawTags.any fun t => eqCi name t.toList) && ender) = true then some Html.raw else _) = some Html.raw
                    simp only [hraw, ↓reduceIte]
                  · simp only [h1s, hc4, Bool.false_eq_true, ↓reduceIte]
                    change (if ((!closing && rawTags.any fun t => eqCi name t.toList) && ender) = true then some Html.raw else _) = some Html.raw
                    simp only [hraw, ↓reduceIte]⟩
              · have hs2 : (if blockTags.any (fun t => eqCi name t.toList) &&
                    (ender || (after == some '/' && b[nameEnd + 1]? == some '>')) then some .block
                    else if allow && nameStart < nameEnd then
                      match (if closing then closingTagEnd b nameEnd else openTagEnd b nameEnd) with
                      | some e => if restBlankFrom b e then some .tag else none
                      | none => none
                    else none) = some h := by simpa [hraw] using hs'
                by_cases hblk : (blockTags.any (fun t => eqCi name t.toList) &&
                    (ender || (after == some '/' && b[nameEnd + 1]? == some '>'))) = true
                · have : some Html.block = some h := by simpa [hblk] using hs2
                  injection this with hh; exact absurd hh.symm hne_block
                · have hs3 : (if allow && nameStart < nameEnd then
                      match (if closing then closingTagEnd b nameEnd else openTagEnd b nameEnd) with
                      | some e => if restBlankFrom b e then some .tag else none
                      | none => none
                    else none) = some h := by simpa [hblk] using hs2
                  by_cases htg : (allow && decide (nameStart < nameEnd)) = true
                  · have hs4 : (match (if closing then closingTagEnd b nameEnd else openTagEnd b nameEnd) with
                        | some e => if restBlankFrom b e then some .tag else none
                        | none => none) = some h := by simpa [htg] using hs3
                    cases he : (if closing then closingTagEnd b nameEnd else openTagEnd b nameEnd) with
                    | none => rw [he] at hs4; simp at hs4
                    | some e =>
                      rw [he] at hs4; dsimp only at hs4
                      split at hs4
                      · injection hs4 with hh; exact absurd hh.symm hne_tag
                      · simp at hs4
                  · simp [htg] at hs3
            cases h1c : (b.drop (at_ + 1))[1]? with
            | none =>
              simp only [h1c, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hs
              exact hrest_branch (Or.inl h1c) hs
            | some c1 =>
              simp only [h1c] at hs
              cases hc4 : ((b.drop (at_ + 1)).head? == some '!' && asciiAlpha c1) with
              | true =>
                simp only [hc4, ↓reduceIte, Option.some.injEq] at hs; subst hs
                exact ⟨by unfold htmlStartAt; simp only [hlt0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hdrop1, hc1, hc2, hc3, h1c, hc4],
                  by unfold htmlStartAt; simp only [hlt, Bool.false_eq_true, ↓reduceIte, hc1, hc2, hc3, h1c, hc4]⟩
              | false =>
                simp only [hc4, Bool.false_eq_true, ↓reduceIte] at hs
                exact hrest_branch (Or.inr ⟨c1, h1c, hc4⟩) hs
    exact ⟨by unfold htmlOneLine; rw [hboth.1]; exact he, hboth.2⟩

theorem paraTextsAt_singleton (lines : List (List Char)) (k : Nat) (s : List Char)
    (h : ((eventsAt lines k).findSome? (paraSlice (textOf lines k))).getD [] = s) :
    paraTextsAt lines k k = [s] := by
  simp [paraTextsAt, h]

theorem paraTextsAt_snoc (lines : List (List Char)) (k n : Nat) (hkn : k < n) (s : List Char)
    (h : ((eventsAt lines n).findSome? (paraSlice (textOf lines n))).getD [] = s) :
    paraTextsAt lines k n = paraTextsAt lines k (n - 1) ++ [s] := by
  unfold paraTextsAt
  have h1 : n + 1 - k = (n - k) + 1 := by omega
  have h2 : n - 1 + 1 - k = n - k := by omega
  rw [h1, h2, List.range_succ, List.map_append, List.map_singleton]
  have hkadd : k + (n - k) = n := by omega
  rw [hkadd, h]

theorem paraTexts_singleton (lines : List (List Char)) (k : Nat) :
    paraTexts lines k k = [restOf (textOf lines k)] := by
  simp [paraTexts]

theorem paraTexts_snoc (lines : List (List Char)) (k n : Nat) (hkn : k < n) :
    paraTexts lines k n = paraTexts lines k (n - 1) ++ [restOf (textOf lines n)] := by
  unfold paraTexts
  have h1 : n + 1 - k = (n - k) + 1 := by omega
  have h2 : n - 1 + 1 - k = n - k := by omega
  rw [h1, h2, List.range_succ, List.map_append, List.map_singleton]
  have hkadd : k + (n - k) = n := by omega
  rw [hkadd]

def OpenLeafInfo (b : List Char) (c : Cur) (r : State × List Event) : Prop :=
  (∀ p0 q0, r.2 = [.paraLine p0 q0] → p0 < b.length ∧ q0 = b.length ∧
    (c = ⟨0, 0, false⟩ → (b.drop p0).take (q0 - p0) = restOf b)) ∧
  (∀ lv, r.2 = [.setext lv] → indentOf b c ≤ 3 ∧ isSetext (b.drop (nonspace b c).1) = true ∧
    setextLevel (b.drop (nonspace b c).1) = lv ∧ r.1.leaf = .none) ∧
  (∀ closes pushes leafEvs,
    r.2 = closes ++ pushes ++ leafEvs →
    (∀ e ∈ closes, e = .close) →
    (∀ e ∈ pushes, isPush e = true) →
    LeafOpen b leafEvs →
    (∀ p0 q0, leafEvs = [.para p0 q0] →
      q0 = b.length ∧ r.1.leaf.isPara = true ∧
      (r.1.containers = [] → c = ⟨0, 0, false⟩ → (b.drop p0).take (q0 - p0) = restOf b)) ∧
    (∀ p0 q0 lo, leafEvs = [.indented p0 q0 lo] → r.1.leaf = .indented ∧ blankAt b c = false) ∧
    (∀ p0 info, leafEvs = [.fence p0 info] → ∃ ch n ind, r.1.leaf = .fence ch n ind) ∧
    (∀ p0 p2 q lo, leafEvs = [.math p0, .mathLine p2 q lo] → r.1.leaf = .math) ∧
    (∀ p0, leafEvs = [.html p0] → ∃ h, r.1.leaf = .html h) ∧
    (∀ p0 lv s e, leafEvs = [.atx p0 lv s e] →
      isAtx (b.drop p0) = true ∧ runOf (b.drop p0) '#' = lv ∧ r.1.leaf = .none ∧
      (r.1.containers = [] → c = ⟨0, 0, false⟩ → atxLine b lv)) ∧
    (∀ p0, leafEvs = [.rule p0] →
      isThematic (b.drop p0) = true ∧ r.1.leaf = .none ∧
      (r.1.containers = [] → c = ⟨0, 0, false⟩ → thematicLine b)) ∧
    (∀ p0 p2 q lo e, leafEvs = [.math p0, .mathLine p2 q lo, .mathEnd e] →
      mathOpen (b.drop p0) 0 = some .closed ∧ r.1.leaf = .none ∧
      (r.1.containers = [] → c = ⟨0, 0, false⟩ → oneLineMath b)) ∧
    (∀ p0, leafEvs = [.html p0, .htmlEnd] →
      htmlOneLine (b.drop p0) ∧ r.1.leaf = .none ∧
      (r.1.containers = [] → c = ⟨0, 0, false⟩ → oneLineHtml b)))

private theorem split_unique_leaf {c1 c2 p1 p2 l1 l2 : List Event}
    (heq : c1 ++ p1 ++ l1 = c2 ++ p2 ++ l2)
    (hc1 : ∀ e ∈ c1, e = .close) (hc2 : ∀ e ∈ c2, e = .close)
    (hp1 : ∀ e ∈ p1, isPush e = true) (hp2 : ∀ e ∈ p2, isPush e = true)
    (hl1 : ∀ e ∈ l1, e ≠ .close ∧ isPush e = false)
    (hl2 : ∀ e ∈ l2, e ≠ .close ∧ isPush e = false) :
    p1 = p2 ∧ l1 = l2 := by
  have hno_cl_p : ∀ e ∈ p1, e ≠ .close := fun e he h => by have := hp1 e he; rw [h] at this; simp [isPush] at this
  have hno_cl_p2 : ∀ e ∈ p2, e ≠ .close := fun e he h => by have := hp2 e he; rw [h] at this; simp [isPush] at this
  have hstrip_cl : ∀ (a1 a2 b1 b2 : List Event), a1 ++ b1 = a2 ++ b2 →
      (∀ e ∈ a1, e = .close) → (∀ e ∈ a2, e = .close) →
      (∀ e ∈ b1, e ≠ .close) → (∀ e ∈ b2, e ≠ .close) → b1 = b2 := by
    intro a1; induction a1 with
    | nil =>
      intro a2 b1 b2 h _ ha2 hb1 _
      cases a2 with
      | nil => simpa using h
      | cons x xs =>
        have hx := ha2 x List.mem_cons_self
        rw [List.nil_append, List.cons_append, hx] at h
        exact absurd rfl (hb1 .close (by rw [h]; exact List.mem_cons_self))
    | cons x xs ih =>
      intro a2 b1 b2 h ha1 ha2 hb1 hb2
      cases a2 with
      | nil =>
        have hx := ha1 x List.mem_cons_self
        rw [List.nil_append, List.cons_append, hx] at h
        exact absurd rfl (hb2 .close (by rw [← h]; exact List.mem_cons_self))
      | cons y ys =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact ih ys b1 b2 h.2 (fun z hz => ha1 z (List.mem_cons_of_mem _ hz))
          (fun z hz => ha2 z (List.mem_cons_of_mem _ hz)) hb1 hb2
  have hpl_eq : p1 ++ l1 = p2 ++ l2 := by
    rw [List.append_assoc, List.append_assoc] at heq
    exact hstrip_cl c1 c2 (p1 ++ l1) (p2 ++ l2) heq hc1 hc2
      (fun e he => by rcases List.mem_append.mp he with h | h; exact hno_cl_p e h; exact (hl1 e h).1)
      (fun e he => by rcases List.mem_append.mp he with h | h; exact hno_cl_p2 e h; exact (hl2 e h).1)
  have hstrip_p : ∀ (a1 a2 b1 b2 : List Event), a1 ++ b1 = a2 ++ b2 →
      (∀ e ∈ a1, isPush e = true) → (∀ e ∈ a2, isPush e = true) →
      (∀ e ∈ b1, isPush e = false) → (∀ e ∈ b2, isPush e = false) → a1 = a2 ∧ b1 = b2 := by
    intro a1; induction a1 with
    | nil =>
      intro a2 b1 b2 h _ ha2 hb1 _
      cases a2 with
      | nil => exact ⟨rfl, by simpa using h⟩
      | cons x xs =>
        have hx := ha2 x List.mem_cons_self
        have hxb := hb1 x (by rw [List.nil_append] at h; rw [h]; exact List.mem_cons_self)
        rw [hx] at hxb; simp at hxb
    | cons x xs ih =>
      intro a2 b1 b2 h ha1 ha2 hb1 hb2
      cases a2 with
      | nil =>
        have hx := ha1 x List.mem_cons_self
        have hxb := hb2 x (by rw [List.nil_append] at h; rw [← h]; exact List.mem_cons_self)
        rw [hx] at hxb; simp at hxb
      | cons y ys =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨h1, h2⟩ := ih ys b1 b2 h.2 (fun z hz => ha1 z (List.mem_cons_of_mem _ hz))
          (fun z hz => ha2 z (List.mem_cons_of_mem _ hz)) hb1 hb2
        exact ⟨by rw [h.1, h1], h2⟩
  exact hstrip_p p1 p2 l1 l2 hpl_eq hp1 hp2 (fun e he => (hl1 e he).2) (fun e he => (hl2 e he).2)

private theorem leafOpen_no_cl_push {b : List Char} {l : List Event} (h : LeafOpen b l) :
    ∀ e ∈ l, e ≠ .close ∧ isPush e = false := by
  intro e he; cases h <;> simp at he <;> (try rcases he with rfl | rfl | rfl) <;>
    exact ⟨(by intro h0; cases h0), rfl⟩

private theorem openBlocks_op_containers_ne_nil (b : List Char) (lc : Bool) (l : Line) (c : Cur)
    (ml pt : Bool) (hlok : LOK l)
    (hu : l.unmatched = false) (hqi : LastQI l.state.containers) (hne : l.state.containers ≠ []) :
    (openBlocks b lc l c ml pt true).1.containers ≠ [] := by
  have hks := openBlocks_kept_go b lc l c ml pt true hlok (fun _ => ⟨hu, hqi⟩)
  have h2 := hks.2.2.1 rfl
  intro h0
  rw [h0] at h2
  have hpos := List.length_pos_iff.mpr hne
  simp at h2; omega

private theorem makeRoom_leaf_none (l : Line) (item : Option ListKind) (hlok : LOK l) :
    (l.makeRoom item).state.leaf = .none := by
  unfold Line.makeRoom Line.closeUnmatched
  cases hu : l.unmatched with
  | true => simp only [↓reduceIte]
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hlok.2 hu

private theorem openBlocks_leaf_info (b : List Char) (lc : Bool) (l : Line) (c : Cur)
    (ml pt op : Bool) (hpt : PT b c) (hlok : LOK l)
    (_hop_ok : op = true → l.unmatched = false ∧ LastQI l.state.containers ∧ pt = false) :
    OpenLeafInfo b c (openBlocks b lc l c ml pt op) := by
  have hleaf_branch : ∀ (st' : State) (cls leafEvs : List Event),
      (∀ e ∈ cls, e = .close) → (∀ e ∈ leafEvs, e ≠ .close ∧ isPush e = false) →
      (∀ p0 q0, leafEvs ≠ [.paraLine p0 q0]) →
      (∀ lv, leafEvs ≠ [.setext lv]) →
      ((∀ p0 q0, leafEvs = [.para p0 q0] →
        q0 = b.length ∧ st'.leaf.isPara = true ∧
        (st'.containers = [] → c = ⟨0, 0, false⟩ → (b.drop p0).take (q0 - p0) = restOf b)) ∧
      (∀ p0 q0 lo, leafEvs = [.indented p0 q0 lo] → st'.leaf = .indented ∧ blankAt b c = false) ∧
      (∀ p0 info, leafEvs = [.fence p0 info] → ∃ ch n ind, st'.leaf = .fence ch n ind) ∧
      (∀ p0 p2 q lo, leafEvs = [.math p0, .mathLine p2 q lo] → st'.leaf = .math) ∧
      (∀ p0, leafEvs = [.html p0] → ∃ h, st'.leaf = .html h) ∧
      (∀ p0 lv s e, leafEvs = [.atx p0 lv s e] →
        isAtx (b.drop p0) = true ∧ runOf (b.drop p0) '#' = lv ∧ st'.leaf = .none ∧
        (st'.containers = [] → c = ⟨0, 0, false⟩ → atxLine b lv)) ∧
      (∀ p0, leafEvs = [.rule p0] →
        isThematic (b.drop p0) = true ∧ st'.leaf = .none ∧
        (st'.containers = [] → c = ⟨0, 0, false⟩ → thematicLine b)) ∧
      (∀ p0 p2 q lo e, leafEvs = [.math p0, .mathLine p2 q lo, .mathEnd e] →
        mathOpen (b.drop p0) 0 = some .closed ∧ st'.leaf = .none ∧
        (st'.containers = [] → c = ⟨0, 0, false⟩ → oneLineMath b)) ∧
      (∀ p0, leafEvs = [.html p0, .htmlEnd] →
        htmlOneLine (b.drop p0) ∧ st'.leaf = .none ∧
        (st'.containers = [] → c = ⟨0, 0, false⟩ → oneLineHtml b))) →
      OpenLeafInfo b c (st', cls ++ leafEvs) := by
    intro st' cls leafEvs hcls hlo hne_pl hne_se hprops
    refine ⟨?_, ?_, ?_⟩
    · intro p0 q0 heq
      exfalso
      cases cls with
      | cons x xs => rw [hcls x List.mem_cons_self] at heq; simp at heq
      | nil => simp at heq; exact hne_pl p0 q0 heq
    · intro lv heq
      exfalso
      cases cls with
      | cons x xs => rw [hcls x List.mem_cons_self] at heq; simp at heq
      | nil => simp at heq; exact hne_se lv heq
    · intro closes pushes leafEvs' heq hcl hp hlo'
      have hheq : cls ++ [] ++ leafEvs = closes ++ pushes ++ leafEvs' := by simpa using heq
      obtain ⟨_, hl_eq⟩ := split_unique_leaf hheq hcls hcl (fun _ h => by simp at h) hp hlo (leafOpen_no_cl_push hlo')
      subst hl_eq
      refine ⟨hprops.1, hprops.2.1,
        hprops.2.2.1, hprops.2.2.2.1, hprops.2.2.2.2.1, hprops.2.2.2.2.2.1, hprops.2.2.2.2.2.2.1,
        hprops.2.2.2.2.2.2.2.1, hprops.2.2.2.2.2.2.2.2⟩
  have hrec_branch : ∀ (cls ps : List Event) (c' : Cur) (r : State × List Event),
      (∀ e ∈ cls, e = .close) → (∀ e ∈ ps, isPush e = true) → ps ≠ [] →
      r.1.containers ≠ [] → blankAt b c = false →
      (∃ c2 p2 l2, r.2 = c2 ++ p2 ++ l2 ∧ (∀ e ∈ c2, e = .close) ∧ (∀ e ∈ p2, isPush e = true) ∧ LeafOpen b l2 ∧ c2 = []) →
      OpenLeafInfo b c' r →
      OpenLeafInfo b c (r.1, cls ++ ps ++ r.2) := by
    intro cls ps c' r hcls hps hps_ne hr_ne hnb_c ⟨c2, p2, l2, hr2, hc2, hp2, hl2, hc2_nil⟩ hih
    subst hc2_nil
    simp only [List.nil_append] at hr2
    refine ⟨?_, ?_, ?_⟩
    · intro p0 q0 heq
      exfalso
      cases cls with
      | cons x _ => rw [hcls x List.mem_cons_self] at heq; simp at heq
      | nil =>
        cases ps with
        | nil => exact absurd rfl hps_ne
        | cons x _ => have := hps x List.mem_cons_self; simp at heq; rw [heq.1] at this; simp [isPush] at this
    · intro lv heq
      exfalso
      cases cls with
      | cons x _ => rw [hcls x List.mem_cons_self] at heq; simp at heq
      | nil =>
        cases ps with
        | nil => exact absurd rfl hps_ne
        | cons x _ => have := hps x List.mem_cons_self; simp at heq; rw [heq.1] at this; simp [isPush] at this
    · intro closes pushes leafEvs heq hcl hp hlo
      have hheq : cls ++ (ps ++ p2) ++ l2 = closes ++ pushes ++ leafEvs := by
        rw [hr2] at heq; simpa [List.append_assoc] using heq
      have hpsp2 : ∀ e ∈ ps ++ p2, isPush e = true := fun e he => by
        rcases List.mem_append.mp he with h | h; exact hps e h; exact hp2 e h
      obtain ⟨hp_eq, hl_eq⟩ := split_unique_leaf hheq hcls hcl hpsp2 hp (leafOpen_no_cl_push hl2) (leafOpen_no_cl_push hlo)
      have hih3 := hih.2.2 [] p2 l2 (by simpa using hr2) (fun _ h => by simp at h) hp2 hl2
      subst hl_eq
      refine ⟨fun p0 q0 hl => let ⟨a, b0, _⟩ := hih3.1 p0 q0 hl; ⟨a, b0, fun h0 => absurd h0 hr_ne⟩,
        fun p0 q0 lo hl => ⟨(hih3.2.1 p0 q0 lo hl).1, hnb_c⟩,
        hih3.2.2.1, hih3.2.2.2.1, hih3.2.2.2.2.1,
        fun p0 lv s e hl => let ⟨a, b0, c0, _⟩ := hih3.2.2.2.2.2.1 p0 lv s e hl; ⟨a, b0, c0, fun h0 => absurd h0 hr_ne⟩,
        fun p0 hl => let ⟨a, b0, _⟩ := hih3.2.2.2.2.2.2.1 p0 hl; ⟨a, b0, fun h0 => absurd h0 hr_ne⟩,
        fun p0 p2 q lo e hl => let ⟨a, b0, _⟩ := hih3.2.2.2.2.2.2.2.1 p0 p2 q lo e hl; ⟨a, b0, fun h0 => absurd h0 hr_ne⟩,
        fun p0 hl => let ⟨a, b0, _⟩ := hih3.2.2.2.2.2.2.2.2 p0 hl; ⟨a, b0, fun h0 => absurd h0 hr_ne⟩⟩
  have hrest_take : ∀ p0, (b.drop p0).take (b.length - p0) = b.drop p0 := by
    intro p0; rw [List.take_of_length_le]; simp
  have hpl_branch : ∀ (st' : State), (nonspace b c).1 < b.length →
      OpenLeafInfo b c (st', [.paraLine (nonspace b c).1 b.length]) := by
    intro st' hlt
    refine ⟨fun p0 q0 heq => ?_, fun lv heq => by simp at heq, fun closes pushes leafEvs heq hcl hp hlo => ?_⟩
    · injection heq with h10 _; injection h10 with hp0 hq0; subst hp0; subst hq0
      exact ⟨hlt, rfl, fun hc0 => by subst hc0; rw [hrest_take]; rfl⟩
    · exfalso
      cases closes with
      | cons x _ => rw [hcl x List.mem_cons_self] at heq; simp at heq
      | nil =>
        cases pushes with
        | cons x _ => have := hp x List.mem_cons_self; simp at heq; rw [← heq.1] at this; simp [isPush] at this
        | nil => simp at heq; cases hlo <;> simp at heq
  have hfin : OpenLeafInfo b c
      (if (!op && lc && !(nonspace b c).1 == b.length) = true then
        ((l.setLeaf (l.state.leaf.feed (b.drop (nonspace b c).1))).state, [.paraLine (nonspace b c).1 b.length])
      else if (pt && !(nonspace b c).1 == b.length) = true then
        ((l.setLeaf (l.state.leaf.feed (b.drop (nonspace b c).1))).state, [.paraLine (nonspace b c).1 b.length])
      else if ((nonspace b c).1 == b.length) = true then
        (l.closeUnmatched.state, l.closeEvents)
      else
        (((l.closeUnmatched.makeRoom none).setLeaf (Leaf.para (Defs.start.feed (b.drop (nonspace b c).1)))).state,
          l.closeEvents ++ l.closeUnmatched.roomEvents none ++ [.para (nonspace b c).1 b.length])) := by
    split
    · rename_i hcond
      have hle := nonspace_le b c hpt.2
      have hne : (nonspace b c).1 ≠ b.length := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hcond; exact hcond.2
      exact hpl_branch _ (by omega)
    · split
      · rename_i hcond
        have hle := nonspace_le b c hpt.2
        have hne : (nonspace b c).1 ≠ b.length := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hcond; exact hcond.2
        exact hpl_branch _ (by omega)
      · split
        · have h0 := hleaf_branch l.closeUnmatched.state l.closeEvents [] (closeEvents_close l)
            (fun _ h => by simp at h) (by intros; simp) (by intros; simp)
            ⟨by intros _ _ h; simp at h, by intros _ _ _ h; simp at h, by intros _ _ h; simp at h,
             by intros _ _ _ _ h; simp at h, by intros _ h; simp at h, by intros _ _ _ _ h; simp at h,
             by intros _ h; simp at h, by intros _ _ _ _ _ h; simp at h, by intros _ h; simp at h⟩
          simpa using h0
        · have hcl2 : ∀ e ∈ l.closeEvents ++ l.closeUnmatched.roomEvents none, e = .close := fun e he => by
            rcases List.mem_append.mp he with h | h
            · exact closeEvents_close l e h
            · exact roomEvents_close l.closeUnmatched none e h
          exact hleaf_branch _ _ _ hcl2 (by simp [isPush]) (by intros; simp) (by intros; simp)
            ⟨fun p0 q0 h => by
              injection h with h10 _; injection h10 with hp0 hq0; subst hp0; subst hq0
              exact ⟨rfl, rfl, fun _ hc0 => by subst hc0; rw [hrest_take]; rfl⟩,
             by intros _ _ _ h; simp at h, by intros _ _ h; simp at h, by intros _ _ _ _ h; simp at h,
             by intros _ h; simp at h, by intros _ _ _ _ h; simp at h, by intros _ h; simp at h,
             by intros _ _ _ _ _ h; simp at h, by intros _ h; simp at h⟩
  unfold openBlocks
  dsimp only
  split
  · split
    · rename_i hcond
      have hnb : blankAt b c = false := by
        unfold blankAt; revert hcond; cases ((nonspace b c).1 == b.length) <;> simp
      exact hleaf_branch _ _ _ (roomEvents_close l none) (by simp [isPush]) (by intros; simp) (by intros; simp)
        ⟨by intros _ _ h; simp at h, fun _ _ _ _ => ⟨rfl, hnb⟩, by intros _ _ h; simp at h,
         by intros _ _ _ _ h; simp at h, by intros _ h; simp at h, by intros _ _ _ _ h; simp at h,
         by intros _ h; simp at h, by intros _ _ _ _ _ h; simp at h, by intros _ h; simp at h⟩
    · exact hfin
  · rename_i h4
    have hi3 : indentOf b c ≤ 3 := by omega
    split
    · rename_i hq
      have ⟨hpt_q, hlt_q⟩ := pt_quoteCursor b c hq
      have hpos_q : c.pos < b.length := Nat.lt_of_le_of_lt (nonspace_ge b c) (lt_length_of_drop_head hq)
      have hlok_q : LOK ((l.makeRoom none).push .quote) :=
        lok_push _ .quote (lok_makeRoom l none hlok) (makeRoom_unmatched l none)
      have hqi_q : LastQI ((l.makeRoom none).push .quote).state.containers := by simp [Line.push, LastQI]
      have hne_q : ((l.makeRoom none).push .quote).state.containers ≠ [] := by simp [Line.push]
      have hsp := openBlocks_split b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true
        hpt_q hlok_q (fun _ => ⟨makeRoom_unmatched l none, hqi_q, rfl⟩)
      have hsp2 : ∃ c2 p2 l2, (openBlocks b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true).2 =
          c2 ++ p2 ++ l2 ∧ (∀ e ∈ c2, e = .close) ∧ (∀ e ∈ p2, isPush e = true) ∧ LeafOpen b l2 ∧ c2 = [] := by
        rcases hsp with ⟨hf, _⟩ | ⟨c2, p2, l2, he2, hc2, hop2, _, _, hp2, _, hl2, _, _⟩
        · simp at hf
        · exact ⟨c2, p2, l2, he2, hc2, fun e he => (hp2 e he).1, hl2, hop2 rfl⟩
      have hih := openBlocks_leaf_info b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true
        hpt_q hlok_q (fun _ => ⟨makeRoom_unmatched l none, hqi_q, rfl⟩)
      have hr_ne := openBlocks_op_containers_ne_nil b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false
        hlok_q (makeRoom_unmatched l none) hqi_q hne_q
      have hnb_q : blankAt b c = false := by
        unfold blankAt; have := lt_length_of_drop_head hq; simp only [beq_eq_false_iff_ne]; omega
      exact hrec_branch (l.roomEvents none) [.quote (nonspace b c).1] (quoteCursor b c) _
        (roomEvents_close l none) (by simp [isPush]) (List.cons_ne_nil _ _) hr_ne hnb_q hsp2 hih
    · split
      · rename_i lv s0 e0 hatx
        have hisatx : isAtx (b.drop (nonspace b c).1) = true ∧ runOf (b.drop (nonspace b c).1) '#' = lv := by
          unfold atx at hatx; dsimp only at hatx
          cases hch : b[(nonspace b c).1 + runOf (b.drop (nonspace b c).1) '#']? with
          | none =>
            simp only [hch, Bool.or_false] at hatx
            cases h16 : (decide (1 ≤ runOf (b.drop (nonspace b c).1) '#') &&
                decide (runOf (b.drop (nonspace b c).1) '#' ≤ 6)) with
            | false => simp [h16] at hatx
            | true =>
              simp only [h16, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hatx
              exact ⟨by unfold isAtx; simp [h16, List.getElem?_drop, hch], hatx.1⟩
          | some ch =>
            simp only [hch] at hatx
            cases h16 : (decide (1 ≤ runOf (b.drop (nonspace b c).1) '#') &&
                decide (runOf (b.drop (nonspace b c).1) '#' ≤ 6)) with
            | false => simp [h16] at hatx
            | true =>
              cases his : isSpace ch with
              | false => simp [h16, his] at hatx
              | true =>
                simp only [h16, his, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hatx
                exact ⟨by unfold isAtx; simp [h16, List.getElem?_drop, hch, his], hatx.1⟩
        exact hleaf_branch _ _ _ (roomEvents_close l none) (by simp [isPush]) (by intros; simp) (by intros; simp)
          ⟨by intros _ _ h; simp at h, by intros _ _ _ h; simp at h, by intros _ _ h; simp at h,
           by intros _ _ _ _ h; simp at h, by intros _ h; simp at h,
           fun p0 lv0 s1 e1 h => by
             injection h with h1 _; injection h1 with hp0 hlv0 _ _; subst hp0; subst hlv0
             exact ⟨hisatx.1, hisatx.2, makeRoom_leaf_none l none hlok,
               fun _ hc0 => by subst hc0; exact ⟨hi3, hisatx.1, hisatx.2⟩⟩,
           by intros _ h; simp at h, by intros _ _ _ _ _ h; simp at h, by intros _ h; simp at h⟩
      · split
        · rename_i ch nn info hfen
          exact hleaf_branch _ _ _ (roomEvents_close l none) (by simp [isPush]) (by intros; simp) (by intros; simp)
            ⟨by intros _ _ h; simp at h, by intros _ _ _ h; simp at h,
             fun _ _ _ => ⟨ch, nn, indentOf b c, rfl⟩,
             by intros _ _ _ _ h; simp at h, by intros _ h; simp at h, by intros _ _ _ _ h; simp at h,
             by intros _ h; simp at h, by intros _ _ _ _ _ h; simp at h, by intros _ h; simp at h⟩
        · split
          · rename_i hmo
            exact hleaf_branch _ _ _ (roomEvents_close l none) (by simp [isPush]) (by intros; simp) (by intros; simp)
              ⟨by intros _ _ h; simp at h, by intros _ _ _ h; simp at h, by intros _ _ h; simp at h,
               by intros _ _ _ _ h; simp at h, by intros _ h; simp at h, by intros _ _ _ _ h; simp at h,
               by intros _ h; simp at h,
               fun p0 _ _ _ _ h => by
                 injection h with h1 _; injection h1 with hp0; subst hp0
                 exact ⟨mathOpen_drop_zero b _ hmo, makeRoom_leaf_none l none hlok,
                   fun _ hc0 => by subst hc0; exact ⟨hi3, hmo⟩⟩,
               by intros _ h; simp at h⟩
          · exact hleaf_branch _ _ _ (roomEvents_close l none) (by simp [isPush]) (by intros; simp) (by intros; simp)
              ⟨by intros _ _ h; simp at h, by intros _ _ _ h; simp at h, by intros _ _ h; simp at h,
               fun _ _ _ _ _ => rfl, by intros _ h; simp at h, by intros _ _ _ _ h; simp at h,
               by intros _ h; simp at h, by intros _ _ _ _ _ h; simp at h, by intros _ h; simp at h⟩
          · split
            · rename_i hh hht
              split
              · rename_i hend
                have ⟨h1l, htr⟩ := htmlStartAt_endsOn_drop_zero b (nonspace b c).1 (!ml) hh hht hend
                exact hleaf_branch _ _ _ (roomEvents_close l none) (by simp [isPush]) (by intros; simp) (by intros; simp)
                  ⟨by intros _ _ h; simp at h, by intros _ _ _ h; simp at h, by intros _ _ h; simp at h,
                   by intros _ _ _ _ h; simp at h, by intros _ h; simp at h, by intros _ _ _ _ h; simp at h,
                   by intros _ h; simp at h, by intros _ _ _ _ _ h; simp at h,
                   fun p0 h => by
                     injection h with h1 _; injection h1 with hp0; subst hp0
                     exact ⟨h1l, makeRoom_leaf_none l none hlok,
                       fun _ hc0 => by subst hc0; exact ⟨hi3, by unfold lineAt restOf; rw [htr]; exact hend⟩⟩⟩
              · exact hleaf_branch _ _ _ (roomEvents_close l none) (by simp [isPush]) (by intros; simp) (by intros; simp)
                  ⟨by intros _ _ h; simp at h, by intros _ _ _ h; simp at h, by intros _ _ h; simp at h,
                   by intros _ _ _ _ h; simp at h, fun _ _ => ⟨hh, rfl⟩, by intros _ _ _ _ h; simp at h,
                   by intros _ h; simp at h, by intros _ _ _ _ _ h; simp at h, by intros _ h; simp at h⟩
            · split
              · rename_i hse
                simp only [Bool.and_eq_true] at hse
                refine ⟨fun _ _ h => by simp at h, fun lv h => ?_, fun closes pushes leafEvs heq hcl hp hlo => ?_⟩
                · injection h with h1 _; injection h1 with hlv; subst hlv
                  exact ⟨hi3, hse.1.2, rfl, rfl⟩
                · exfalso
                  cases closes with
                  | cons x _ => rw [hcl x List.mem_cons_self] at heq; simp at heq
                  | nil =>
                    cases pushes with
                    | cons x _ => have := hp x List.mem_cons_self; simp at heq; rw [← heq.1] at this; simp [isPush] at this
                    | nil => simp at heq; cases hlo <;> simp at heq
              · split
                · rename_i hth
                  exact hleaf_branch _ _ _ (roomEvents_close l none) (by simp [isPush]) (by intros; simp) (by intros; simp)
                    ⟨by intros _ _ h; simp at h, by intros _ _ _ h; simp at h, by intros _ _ h; simp at h,
                     by intros _ _ _ _ h; simp at h, by intros _ h; simp at h, by intros _ _ _ _ h; simp at h,
                     fun p0 h => by
                       injection h with h1 _; injection h1 with hp0; subst hp0
                       exact ⟨hth, makeRoom_leaf_none l none hlok,
                         fun _ hc0 => by subst hc0; exact ⟨hi3, hth⟩⟩,
                     by intros _ _ _ _ _ h; simp at h, by intros _ h; simp at h⟩
                · cases hlm : listMarker b c pt with
                  | some m =>
                    obtain ⟨_, hmc_pt, _⟩ := listMarker_facts b c pt m hlm hpt
                    have hlt_m := (listMarker_cursor_gt b c pt m hlm).1
                    let l' := l.makeRoom (some m.kind)
                    let fresh := l'.state.containers.getLast? != some (.list m.kind)
                    let l'' := if fresh then l'.push (.list m.kind) else l'
                    have hlm_ok := lok_makeRoom l (some m.kind) hlok
                    have hlm_u : l'.unmatched = false := makeRoom_unmatched l (some m.kind)
                    have hlm2 : LOK l'' ∧ l''.unmatched = false := by
                      dsimp only [l'']; split
                      · exact ⟨lok_push l' (.list m.kind) hlm_ok hlm_u, hlm_u⟩
                      · exact ⟨hlm_ok, hlm_u⟩
                    have hlp := lok_push l'' (.item m.width true) hlm2.1 hlm2.2
                    have hqi_i : LastQI (l''.push (.item m.width true)).state.containers := by simp [Line.push, LastQI]
                    have hne_i : (l''.push (.item m.width true)).state.containers ≠ [] := by simp [Line.push]
                    have hsp := openBlocks_split b lc (l''.push (.item m.width true)) m.cur false false true
                      hmc_pt hlp (fun _ => ⟨hlm2.2, hqi_i, rfl⟩)
                    have hsp2 : ∃ c2 p2 l2, (openBlocks b lc (l''.push (.item m.width true)) m.cur false false true).2 =
                        c2 ++ p2 ++ l2 ∧ (∀ e ∈ c2, e = .close) ∧ (∀ e ∈ p2, isPush e = true) ∧ LeafOpen b l2 ∧ c2 = [] := by
                      rcases hsp with ⟨hf, _⟩ | ⟨c2, p2, l2, he2, hc2, hop2, _, _, hp2, _, hl2, _, _⟩
                      · simp at hf
                      · exact ⟨c2, p2, l2, he2, hc2, fun e he => (hp2 e he).1, hl2, hop2 rfl⟩
                    have hih := openBlocks_leaf_info b lc (l''.push (.item m.width true)) m.cur false false true
                      hmc_pt hlp (fun _ => ⟨hlm2.2, hqi_i, rfl⟩)
                    have hr_ne := openBlocks_op_containers_ne_nil b lc (l''.push (.item m.width true)) m.cur false false
                      hlp hlm2.2 hqi_i hne_i
                    let listEv := if fresh then [Event.list c.pos (match m.kind with | .ordered _ => true | .bullet _ => false)] else []
                    have hps_ok : ∀ e ∈ listEv ++ [Event.item c.pos (nonspace b c).1 ((nonspace b c).1 + m.len)], isPush e = true := by
                      intro e he; rcases List.mem_append.mp he with h | h
                      · dsimp only [listEv] at h; split at h <;> simp at h; subst h; rfl
                      · simp at h; subst h; rfl
                    have hps_ne : listEv ++ [Event.item c.pos (nonspace b c).1 ((nonspace b c).1 + m.len)] ≠ [] := by simp
                    have hnb_lm : blankAt b c = false := by
                      have hlen := listMarker_len b c pt m hlm
                      have hpos_m : 1 ≤ m.len := by
                        unfold listMarker at hlm; dsimp only at hlm
                        split at hlm
                        · simp at hlm
                        · split at hlm
                          · simp at hlm
                          · split at hlm
                            · injection hlm with hm; subst hm; dsimp only; omega
                            · simp at hlm
                      unfold blankAt; simp only [beq_eq_false_iff_ne]; omega
                    have hrec := hrec_branch (l.roomEvents (some m.kind)) (listEv ++ [Event.item c.pos (nonspace b c).1 ((nonspace b c).1 + m.len)])
                      m.cur _ (roomEvents_close l (some m.kind)) hps_ok hps_ne hr_ne hnb_lm hsp2 hih
                    simp only [List.append_assoc] at hrec ⊢
                    exact hrec
                  | none =>
                    exact hfin
termination_by b.length - c.pos
decreasing_by
  · have := quote_cursor_gt b c
    have := nonspace_ge b c
    have := lt_length_of_drop_head (by assumption)
    simp only [quoteCursor]
    omega
  · have := listMarker_cursor_gt b c pt m hlm; omega

private theorem nsGo_eq_all_space : ∀ (s : List Char) (p col : Nat),
    ((nsGo s p col).1 == p + s.length) = s.all isSpace
  | [], p, col => by simp [nsGo]
  | c :: rest, p, col => by
    by_cases h1 : c = ' '
    · subst h1
      simp only [nsGo, List.length_cons, List.all_cons, isSpace, beq_self_eq_true, Bool.true_or, Bool.true_and]
      have := nsGo_eq_all_space rest (p + 1) (col + 1)
      simpa [Nat.add_assoc, Nat.add_comm 1] using this
    · by_cases h2 : c = '\t'
      · subst h2
        simp only [nsGo, List.length_cons, List.all_cons, isSpace, beq_self_eq_true, Bool.or_true, Bool.true_and]
        have := nsGo_eq_all_space rest (p + 1) (col + 4 - col % 4)
        simpa [Nat.add_assoc, Nat.add_comm 1] using this
      · have hns : isSpace c = false := by simp [isSpace, h1, h2]
        have hgo : nsGo (c :: rest) p col = (p, col) := by
          unfold nsGo; split <;> simp_all
        rw [hgo]
        simp only [List.length_cons, List.all_cons, hns, Bool.false_and, beq_eq_false_iff_ne]
        omega

theorem blankAt_eq_drop_all_space (b : List Char) (c : Cur) (hle : c.pos ≤ b.length) :
    blankAt b c = (b.drop c.pos).all isSpace := by
  unfold blankAt nonspace
  have h := nsGo_eq_all_space (b.drop c.pos) c.pos c.col
  have hlen : c.pos + (b.drop c.pos).length = b.length := by simp; omega
  rwa [hlen] at h

theorem blankAt_mono_pos (b : List Char) {c1 c2 : Cur} (hle : c1.pos ≤ c2.pos) (h2 : c2.pos ≤ b.length)
    (h : blankAt b c1 = true) : blankAt b c2 = true := by
  rw [blankAt_eq_drop_all_space b c1 (by omega)] at h
  rw [blankAt_eq_drop_all_space b c2 h2]
  rw [List.all_eq_true] at h ⊢
  intro x hx
  have hdrop : b.drop c2.pos = (b.drop c1.pos).drop (c2.pos - c1.pos) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hdrop] at hx
  exact h x (List.mem_of_mem_drop hx)

theorem blankAt_prefix_false (b : List Char) (cs : List Container) (p : Nat)
    (hnb : blankAt b (matchContainers b cs ⟨0, 0, false⟩ 0).1 = false)
    (hr2 : (matchContainers b (cs.take p) ⟨0, 0, false⟩ 0).2 = p) :
    blankAt b (matchContainers b (cs.take p) ⟨0, 0, false⟩ 0).1 = false := by
  have hle_len : p ≤ cs.length := by
    have := matchContainers_le b (cs.take p) ⟨0, 0, false⟩ 0
    simp only [Nat.zero_add, List.length_take] at this; omega
  have htake_eq : ∀ (cs1 cs2 : List Container) (c : Cur) (m : Nat),
      (matchContainers b cs1 c m).2 = m + cs1.length →
      matchContainers b (cs1 ++ cs2) c m =
        matchContainers b cs2 (matchContainers b cs1 c m).1 (m + cs1.length) := by
    intro cs1 cs2 c m h
    fun_induction matchContainers b cs1 c m with
    | case1 c m => simp
    | case2 rest c m at_ hq c1 c2 ih =>
      simp only [List.cons_append, List.length_cons] at h ⊢
      have hq' : (decide (indentOf b c ≤ 3) && b[(nonspace b c).1]? == some '>') = true := hq
      have hstep : matchContainers b (.quote :: (rest ++ cs2)) c m =
          matchContainers b (rest ++ cs2) c2 (m + 1) := by
        conv => lhs; unfold matchContainers
        simp only [hq', ↓reduceIte]; rfl
      rw [hstep]
      have hadd : m + 1 + rest.length = m + (rest.length + 1) := by omega
      have ih' := ih (by omega)
      rw [hadd] at ih'; exact ih'
    | case3 rest c m at_ hq => simp at h
    | case4 k rest c m ih =>
      simp only [List.cons_append, List.length_cons] at h ⊢
      have hadd : m + 1 + rest.length = m + (rest.length + 1) := by omega
      have ih' := ih (by omega)
      rw [hadd] at ih'; exact ih'
    | case5 w e rest c m h1 => simp at h
    | case6 w e rest c m h1 h2 ih =>
      simp only [List.cons_append, List.length_cons] at h ⊢
      have hstep : matchContainers b (.item w e :: (rest ++ cs2)) c m =
          matchContainers b (rest ++ cs2) (advCols b w c) (m + 1) := by
        conv => lhs; unfold matchContainers
        simp [h1, h2]
      rw [hstep]
      have hadd : m + 1 + rest.length = m + (rest.length + 1) := by omega
      have ih' := ih (by omega)
      rw [hadd] at ih'; exact ih'
    | case7 w e rest c m h1 h2 h3 ih =>
      simp only [List.cons_append, List.length_cons] at h ⊢
      have hstep : matchContainers b (.item w e :: (rest ++ cs2)) c m =
          matchContainers b (rest ++ cs2) (toNonspace b c) (m + 1) := by
        conv => lhs; unfold matchContainers
        simp [h1, h2, h3]
      rw [hstep]
      have hadd : m + 1 + rest.length = m + (rest.length + 1) := by omega
      have ih' := ih (by omega)
      rw [hadd] at ih'; exact ih'
    | case8 w e rest c m h1 h2 h3 => simp at h
  have htake_len : (cs.take p).length = p := by simp [hle_len]
  have happ : matchContainers b cs ⟨0, 0, false⟩ 0 =
      matchContainers b (cs.drop p) (matchContainers b (cs.take p) ⟨0, 0, false⟩ 0).1 p := by
    conv => lhs; rw [← List.take_append_drop p cs]
    have := htake_eq (cs.take p) (cs.drop p) ⟨0, 0, false⟩ 0 (by omega)
    simpa [htake_len] using this
  cases hbl : blankAt b (matchContainers b (cs.take p) ⟨0, 0, false⟩ 0).1 with
  | false => rfl
  | true =>
    exfalso
    have hpos := matchContainers_cur_mono b (cs.drop p) (matchContainers b (cs.take p) ⟨0, 0, false⟩ 0).1 p
    have hpt := pt_matchContainers b cs ⟨0, 0, false⟩ 0 ⟨fun h => by simp at h, Nat.zero_le _⟩
    rw [happ] at hnb hpt
    have := blankAt_mono_pos b hpos hpt.2 hbl
    rw [this] at hnb; simp at hnb

private theorem nsGo_ge_p : ∀ (s : List Char) (p col : Nat), p ≤ (nsGo s p col).1
  | [], p, _ => Nat.le_refl _
  | c :: rest, p, col => by
    by_cases h1 : c = ' '
    · subst h1; exact Nat.le_trans (Nat.le_succ _) (nsGo_ge_p rest (p + 1) (col + 1))
    · by_cases h2 : c = '\t'
      · subst h2; exact Nat.le_trans (Nat.le_succ _) (nsGo_ge_p rest (p + 1) (col + 4 - col % 4))
      · have : nsGo (c :: rest) p col = (p, col) := by unfold nsGo; split <;> simp_all
        rw [this]; exact Nat.le_refl _

private theorem nsGo_nonspace_eq : ∀ (s : List Char) (p col : Nat),
    (nsGo s p col).1 < p + s.length →
    match s[(nsGo s p col).1 - p]? with
    | some ch => isSpace ch = false
    | none => False
  | [], p, col, h => by simp [nsGo] at h
  | c :: rest, p, col, h => by
    by_cases h1 : c = ' '
    · subst h1
      simp only [nsGo, List.length_cons] at h ⊢
      have hlt : (nsGo rest (p + 1) (col + 1)).1 < (p + 1) + rest.length := by omega
      have hge := nsGo_ge_p rest (p + 1) (col + 1)
      have ih := nsGo_nonspace_eq rest (p + 1) (col + 1) hlt
      have hsub : (nsGo rest (p + 1) (col + 1)).1 - p = ((nsGo rest (p + 1) (col + 1)).1 - (p + 1)) + 1 := by omega
      rw [hsub]; exact ih
    · by_cases h2 : c = '\t'
      · subst h2
        simp only [nsGo, List.length_cons] at h ⊢
        have hlt : (nsGo rest (p + 1) (col + 4 - col % 4)).1 < (p + 1) + rest.length := by omega
        have hge := nsGo_ge_p rest (p + 1) (col + 4 - col % 4)
        have ih := nsGo_nonspace_eq rest (p + 1) (col + 4 - col % 4) hlt
        have hsub : (nsGo rest (p + 1) (col + 4 - col % 4)).1 - p =
            ((nsGo rest (p + 1) (col + 4 - col % 4)).1 - (p + 1)) + 1 := by omega
        rw [hsub]; exact ih
      · have hgo : nsGo (c :: rest) p col = (p, col) := by unfold nsGo; split <;> simp_all
        rw [hgo]; simp [isSpace, h1, h2]

private theorem advCols_le_nonspace (b : List Char) : ∀ (n : Nat) (c : Cur),
    PT b c → n ≤ indentOf b c → (advCols b n c).start ≤ (nonspace b c).1
  | 0, ⟨pos, col, part⟩, hpt, _ => by
    simp only [advCols, Cur.start]
    have hge := nonspace_ge b ⟨pos, col, part⟩
    cases part with
    | false => simpa using hge
    | true =>
      simp only [↓reduceIte]
      have ht := hpt.1 rfl
      have hdrop : b.drop pos = '\t' :: b.drop (pos + 1) := by
        rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp ht).1]
        congr 1
        exact (List.getElem?_eq_some_iff.mp ht).2
      unfold nonspace; dsimp only; rw [hdrop]; simp only [nsGo]
      exact nsGo_ge_p (b.drop (pos + 1)) (pos + 1) (col + 4 - col % 4)
  | n + 1, c, hpt, hind => by
    unfold advCols
    cases hget : b[c.pos]? with
    | none =>
      have hlen : b.length ≤ c.pos := List.getElem?_eq_none_iff.mp hget
      have hdrop : b.drop c.pos = [] := List.drop_eq_nil_of_le hlen
      unfold indentOf nonspace at hind; rw [hdrop] at hind; simp [nsGo] at hind
    | some ch =>
      have hlt : c.pos < b.length := (List.getElem?_eq_some_iff.mp hget).1
      have hdrop : b.drop c.pos = ch :: b.drop (c.pos + 1) := by
        rw [List.drop_eq_getElem_cons hlt]; congr 1; exact (List.getElem?_eq_some_iff.mp hget).2
      by_cases h1 : ch = '\t'
      · subst h1
        have hns : nonspace b c = nonspace b ⟨c.pos + 1, c.col + 4 - c.col % 4, false⟩ := by
          unfold nonspace; rw [hdrop]; rfl
        by_cases hmod : ((c.col + 1) % 4 == 0) = true
        · simp only [hmod, ↓reduceIte]
          have hmod0 : (c.col + 1) % 4 = 0 := by simpa using hmod
          have hcol : c.col + 4 - c.col % 4 = c.col + 1 := by omega
          have hpt' : PT b ⟨c.pos + 1, c.col + 1, false⟩ := ⟨fun h => by simp at h, by dsimp only; omega⟩
          have hind' : n ≤ indentOf b ⟨c.pos + 1, c.col + 1, false⟩ := by
            have hns2 : (nonspace b ⟨c.pos + 1, c.col + 1, false⟩).2 = (nonspace b c).2 := by rw [← hcol, ← hns]
            unfold indentOf at hind ⊢; rw [hns2]; dsimp only; omega
          have ih := advCols_le_nonspace b n ⟨c.pos + 1, c.col + 1, false⟩ hpt' hind'
          rwa [hns, hcol]
        · have hmodf : ((c.col + 1) % 4 == 0) = false := by cases h : ((c.col + 1) % 4 == 0) <;> simp_all
          simp only [hmodf, Bool.false_eq_true, ↓reduceIte]
          have hmod0 : (c.col + 1) % 4 ≠ 0 := by simp [beq_eq_false_iff_ne] at hmodf; exact hmodf
          have hcol : (c.col + 1) + 4 - (c.col + 1) % 4 = c.col + 4 - c.col % 4 := by omega
          have hpt' : PT b ⟨c.pos, c.col + 1, true⟩ := ⟨fun _ => hget, by dsimp only; omega⟩
          have hns' : nonspace b ⟨c.pos, c.col + 1, true⟩ = nonspace b c := by
            unfold nonspace; rw [hdrop]; dsimp only; simp only [nsGo, hcol]
          have hind' : n ≤ indentOf b ⟨c.pos, c.col + 1, true⟩ := by
            have hns2 : (nonspace b ⟨c.pos, c.col + 1, true⟩).2 = (nonspace b c).2 := by rw [hns']
            unfold indentOf at hind ⊢; rw [hns2]; dsimp only; omega
          have ih := advCols_le_nonspace b n ⟨c.pos, c.col + 1, true⟩ hpt' hind'
          rwa [hns'] at ih
      · by_cases h2 : ch = ' '
        · subst h2
          have hns : nonspace b c = nonspace b ⟨c.pos + 1, c.col + 1, false⟩ := by
            unfold nonspace; rw [hdrop]; rfl
          have hpt' : PT b ⟨c.pos + 1, c.col + 1, false⟩ := ⟨fun h => by simp at h, by dsimp only; omega⟩
          have hind' : n ≤ indentOf b ⟨c.pos + 1, c.col + 1, false⟩ := by
            have hns2 : (nonspace b ⟨c.pos + 1, c.col + 1, false⟩).2 = (nonspace b c).2 := by rw [← hns]
            unfold indentOf at hind ⊢; rw [hns2]; dsimp only; omega
          have ih := advCols_le_nonspace b n ⟨c.pos + 1, c.col + 1, false⟩ hpt' hind'
          rwa [hns]
        · exfalso
          unfold indentOf nonspace at hind
          rw [hdrop] at hind
          have hgo : nsGo (ch :: b.drop (c.pos + 1)) c.pos c.col = (c.pos, c.col) := by
            unfold nsGo; split <;> simp_all
          rw [hgo] at hind; simp at hind

theorem indented_all_space_eq_blankAt (b : List Char) (c : Cur) (hpt : PT b c) (h4 : 4 ≤ indentOf b c) :
    ((b.drop (advCols b 4 c).start).take (b.length - (advCols b 4 c).start)).all isSpace = blankAt b c := by
  have htake : (b.drop (advCols b 4 c).start).take (b.length - (advCols b 4 c).start) =
      b.drop (advCols b 4 c).start := by
    rw [List.take_of_length_le]; simp
  rw [htake]
  cases hbl : blankAt b c with
  | true =>
    have hge : c.pos ≤ (advCols b 4 c).start := by
      have := advCols_ge b 4 c; unfold Cur.start; split <;> omega
    rw [blankAt_eq_drop_all_space b c hpt.2] at hbl
    rw [List.all_eq_true] at hbl ⊢
    intro x hx
    have hdrop : b.drop (advCols b 4 c).start = (b.drop c.pos).drop ((advCols b 4 c).start - c.pos) := by
      rw [List.drop_drop]; congr 1; omega
    rw [hdrop] at hx
    exact hbl x (List.mem_of_mem_drop hx)
  | false =>
    have hlt : (nonspace b c).1 < b.length := by
      have hle := nonspace_le b c hpt.2
      unfold blankAt at hbl; simp only [beq_eq_false_iff_ne] at hbl; omega
    have hst_le := advCols_le_nonspace b 4 c hpt h4
    have hns_ns := nsGo_nonspace_eq (b.drop c.pos) c.pos c.col (by simp [nonspace] at hlt ⊢; omega)
    have hge_c := nonspace_ge b c
    have hget_ns : (b.drop c.pos)[(nonspace b c).1 - c.pos]? = b[(nonspace b c).1]? := by
      rw [List.getElem?_drop]; congr 1; omega
    simp only [nonspace] at hget_ns hlt hst_le hge_c
    rw [hget_ns] at hns_ns
    have hsome : b[(nsGo (b.drop c.pos) c.pos c.col).1]? = some (b[(nsGo (b.drop c.pos) c.pos c.col).1]'hlt) :=
      List.getElem?_eq_getElem hlt
    rw [hsome] at hns_ns
    have hmem : b[(nsGo (b.drop c.pos) c.pos c.col).1]'hlt ∈ b.drop (advCols b 4 c).start := by
      have hidx : (nsGo (b.drop c.pos) c.pos c.col).1 - (advCols b 4 c).start <
          (b.drop (advCols b 4 c).start).length := by simp; omega
      have heq : (b.drop (advCols b 4 c).start)[(nsGo (b.drop c.pos) c.pos c.col).1 - (advCols b 4 c).start]'hidx =
          b[(nsGo (b.drop c.pos) c.pos c.col).1]'hlt := by
        rw [List.getElem_drop]; congr 1; omega
      rw [← heq]; exact List.getElem_mem hidx
    cases hall : (b.drop (advCols b 4 c).start).all isSpace with
    | false => rfl
    | true =>
      have := List.all_eq_true.mp hall _ hmem
      rw [hns_ns] at this; simp at this

theorem paraSlice_findSome_append_none (b : List Char) (xs ys : List Event)
    (h : ∀ e ∈ xs, paraSlice b e = none) :
    (xs ++ ys).findSome? (paraSlice b) = ys.findSome? (paraSlice b) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.findSome?_cons, h x List.mem_cons_self]
    exact ih (fun e he => h e (List.mem_cons_of_mem _ he))

theorem paraSlice_close_none (b : List Char) (es : List Event) (h : ∀ e ∈ es, e = .close) :
    ∀ e ∈ es, paraSlice b e = none := fun e he => by rw [h e he]; rfl

theorem paraSlice_isPush_none (b : List Char) (es : List Event) (h : ∀ e ∈ es, isPush e = true) :
    ∀ e ∈ es, paraSlice b e = none := fun e he => by
  have hp := h e he; cases e <;> simp [isPush, paraSlice] at hp ⊢

theorem isSetext_head (s : List Char) (h : isSetext s = true) :
    s.head? = some '=' ∨ s.head? = some '-' := by
  unfold isSetext at h
  cases s with
  | nil => simp at h
  | cons c rest =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h.1 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem isSetext_nonblank (b : List Char) (c : Cur) (h : isSetext (b.drop (nonspace b c).1) = true) :
    blankAt b c = false := by
  have hhd := isSetext_head _ h
  have hne : b.drop (nonspace b c).1 ≠ [] := by
    intro heq; rw [heq] at hhd; rcases hhd with h0 | h0 <;> simp at h0
  unfold blankAt
  have hlt : (nonspace b c).1 < b.length := by
    rcases Nat.lt_or_ge (nonspace b c).1 b.length with h1 | h1
    · exact h1
    · exact absurd (List.drop_eq_nil_of_le h1) hne
  simp only [beq_eq_false_iff_ne]; omega

private theorem openBlocks_setext_fires (b : List Char) (l : Line) (c : Cur) (lc : Bool)
    (hi3 : indentOf b c ≤ 3) (hse : isSetext (b.drop (nonspace b c).1) = true)
    (hht : l.state.leaf.hasText = true) :
    (openBlocks b lc l c true true false).2 = [.setext (setextLevel (b.drop (nonspace b c).1))] := by
  have hhd := isSetext_head _ hse
  have hne_gt : (b.drop (nonspace b c).1).head? ≠ some '>' := by
    rcases hhd with h | h <;> rw [h] <;> decide
  have hne_hash : (b.drop (nonspace b c).1).head? ≠ some '#' := by
    rcases hhd with h | h <;> rw [h] <;> decide
  have hne_bt : (b.drop (nonspace b c).1).head? ≠ some '`' := by
    rcases hhd with h | h <;> rw [h] <;> decide
  have hne_ti : (b.drop (nonspace b c).1).head? ≠ some '~' := by
    rcases hhd with h | h <;> rw [h] <;> decide
  have hne_dl : (b.drop (nonspace b c).1).head? ≠ some '$' := by
    rcases hhd with h | h <;> rw [h] <;> decide
  have hne_lt : (b.drop (nonspace b c).1).head? ≠ some '<' := by
    rcases hhd with h | h <;> rw [h] <;> decide
  have hget_at : b[(nonspace b c).1]? = (b.drop (nonspace b c).1).head? := by
    rw [List.head?_drop]
  have hnot4 : ¬ (4 ≤ indentOf b c) := by omega
  have hatx_none : atx b (nonspace b c).1 = none := by
    unfold atx
    have hrun : runOf (b.drop (nonspace b c).1) '#' = 0 := by
      cases hs : b.drop (nonspace b c).1 with
      | nil => rfl
      | cons ch rs =>
        have hch : (ch == '#') = false := beq_false_of_ne (fun he => by subst he; rw [hs] at hne_hash; exact hne_hash rfl)
        simp [runOf, List.takeWhile, hch]
    simp [hrun]
  have hfence_none : openFence b (nonspace b c).1 = none := by
    unfold openFence
    cases hs : b.drop (nonspace b c).1 with
    | nil =>
      have : b[(nonspace b c).1]? = none := by rw [hget_at, hs]; rfl
      simp [this]
    | cons ch rs =>
      have hch : ch = '=' ∨ ch = '-' := by
        rw [hs] at hhd
        rcases hhd with h | h
        · injection h with h; exact Or.inl h
        · injection h with h; exact Or.inr h
      have hget : b[(nonspace b c).1]? = some ch := by rw [hget_at, hs]; rfl
      rw [hget]
      rcases hch with rfl | rfl <;> rfl
  have hmath_none : mathOpen b (nonspace b c).1 = none := by
    unfold mathOpen
    have hrun : runOf (b.drop (nonspace b c).1) '$' = 0 := by
      cases hs : b.drop (nonspace b c).1 with
      | nil => rfl
      | cons ch rs =>
        have hch : (ch == '$') = false := beq_false_of_ne (fun he => by subst he; rw [hs] at hne_dl; exact hne_dl rfl)
        simp [runOf, List.takeWhile, hch]
    simp [hrun]
  have hhtml_none : htmlStartAt b (nonspace b c).1 false = none := by
    have hne : (b[(nonspace b c).1]? != some '<') = true := by
      rw [hget_at]; rcases hhd with h | h <;> rw [h] <;> rfl
    unfold htmlStartAt; simp only [hne, ↓reduceIte]
  unfold openBlocks; dsimp only
  simp only [hnot4, ↓reduceIte, hne_gt, ↓reduceDIte, hatx_none, hfence_none, hmath_none, Bool.not_true,
    hhtml_none, Bool.true_and, hse, hht]

private theorem openBlocks_blank_leaf_none (b : List Char) (l : Line) (c : Cur)
    (hbl : blankAt b c = true) (hlf : l.state.leaf = .none) :
    (openBlocks b false l c false false false).1.leaf = .none := by
  have hbl_eq : ((nonspace b c).1 == b.length) = true := hbl
  have hge : b.length ≤ (nonspace b c).1 := by simp only [beq_iff_eq] at hbl_eq; omega
  have hdrop_nil : b.drop (nonspace b c).1 = [] := List.drop_eq_nil_of_le hge
  have hget_none : b[(nonspace b c).1]? = none := List.getElem?_eq_none hge
  have hatx_n : atx b (nonspace b c).1 = none := by unfold atx; simp [hdrop_nil, runOf]
  have hof_n : openFence b (nonspace b c).1 = none := by unfold openFence; simp [hget_none]
  have hmo_n : mathOpen b (nonspace b c).1 = none := by unfold mathOpen; simp [hdrop_nil, runOf]
  have hht_n : htmlStartAt b (nonspace b c).1 true = none := by unfold htmlStartAt; simp [hget_none]
  have hth_f : isThematic (b.drop (nonspace b c).1) = false := by rw [hdrop_nil]; rfl
  have hlm_n : listMarker b c false = none := by unfold listMarker; simp [hdrop_nil, markerKind]
  have hcu_lf : l.closeUnmatched.state.leaf = .none := by
    unfold Line.closeUnmatched; split <;> simp [hlf]
  unfold openBlocks; dsimp only
  by_cases h4 : 4 ≤ indentOf b c
  · simp [h4, hbl_eq, hcu_lf]
  · simp only [h4, ↓reduceIte, hdrop_nil, List.head?_nil, reduceCtorEq, ↓reduceDIte, hatx_n, hof_n,
      hmo_n, Bool.not_false, hht_n, Bool.false_and, Bool.false_eq_true, isThematic]
    split
    · rename_i hm; rw [hlm_n] at hm; simp at hm
    · simp [hbl_eq, hcu_lf]

private theorem openBlocks_indented_not_reopened (b : List Char) (l : Line) (c : Cur)
    (hi3 : indentOf b c ≤ 3) (hnb : blankAt b c = false) (hlok : LOK l)
    (closes pushes leafEvs : List Event)
    (heq : (openBlocks b false l c false false false).2 = closes ++ pushes ++ leafEvs)
    (hcl : ∀ e ∈ closes, e = .close) (hp : ∀ e ∈ pushes, isPush e = true)
    (hlo : LeafOpen b leafEvs) (hp_nil : pushes = []) :
    (openBlocks b false l c false false false).1.leaf ≠ .indented := by
  subst hp_nil
  have hnot4 : ¬ (4 ≤ indentOf b c) := by omega
  have hbl_f : ((nonspace b c).1 == b.length) = false := hnb
  have hmr_n : (l.makeRoom none).state.leaf = .none := makeRoom_leaf_none l none hlok
  unfold openBlocks at heq ⊢; dsimp only at heq ⊢
  simp only [hnot4, ↓reduceIte] at heq ⊢
  by_cases hq : (b.drop (nonspace b c).1).head? = some '>'
  · exfalso
    simp only [hq, ↓reduceDIte] at heq
    have hcnt1 := congrArg (List.countP isPush) heq
    simp only [List.countP_append, countP_isPush_closes _ (roomEvents_close l none),
      countP_isPush_closes _ hcl, leafOpen_countP_isPush hlo, List.countP_nil, List.countP_cons,
      isPush, ↓reduceIte] at hcnt1
    omega
  · simp only [hq, ↓reduceDIte] at heq ⊢
    cases hatx : atx b (nonspace b c).1 with
    | some v => rcases v with ⟨lv, s0, e0⟩; simp [hmr_n]
    | none =>
      simp only [hatx] at heq ⊢
      cases hof : openFence b (nonspace b c).1 with
      | some v => rcases v with ⟨ch, n0, info⟩; simp [Line.setLeaf]
      | none =>
        simp only [hof] at heq ⊢
        cases hmo : mathOpen b (nonspace b c).1 with
        | some mk => cases mk <;> simp [Line.setLeaf, hmr_n]
        | none =>
          simp only [hmo, Bool.not_false] at heq ⊢
          cases hht : htmlStartAt b (nonspace b c).1 true with
          | some h =>
            cases hhe : h.endsOn (b.drop (nonspace b c).1)
            · simp [hhe, Line.setLeaf]
            · simp [hhe, hmr_n]
          | none =>
            simp only [hht, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at heq ⊢
            cases hth : isThematic (b.drop (nonspace b c).1) with
            | true => simp [hmr_n]
            | false =>
              simp only [hth, Bool.false_eq_true, ↓reduceIte] at heq ⊢
              split
              · rename_i m hlm
                exfalso
                split at heq
                · have hcnt := congrArg (List.countP isPush) heq
                  simp only [List.countP_append, countP_isPush_closes _ (roomEvents_close l _),
                    countP_isPush_closes _ hcl, leafOpen_countP_isPush hlo, List.countP_nil,
                    List.countP_cons, isPush, ↓reduceIte] at hcnt
                  omega
                · rename_i hlm2; rw [hlm] at hlm2; simp at hlm2
              · simp [hbl_f, Line.setLeaf]

private theorem openBlocks_para_not_reopened (b : List Char) (l : Line) (c : Cur)
    (hnb : blankAt b c = false) (hlok : LOK l)
    (closes pushes leafEvs : List Event)
    (heq : (openBlocks b false l c true true false).2 = closes ++ pushes ++ leafEvs)
    (hcl : ∀ e ∈ closes, e = .close) (hp : ∀ e ∈ pushes, isPush e = true)
    (hlo : LeafOpen b leafEvs) (hp_nil : pushes = []) :
    (openBlocks b false l c true true false).1.leaf.isPara = false := by
  subst hp_nil
  have hbl_f : ((nonspace b c).1 == b.length) = false := hnb
  have hmr_n : (l.makeRoom none).state.leaf = .none := makeRoom_leaf_none l none hlok
  have hfin_ne : ¬ ([Event.paraLine (nonspace b c).1 b.length] = closes ++ [] ++ leafEvs) := by
    intro h
    cases closes with
    | cons x _ => rw [hcl x List.mem_cons_self] at h; simp at h
    | nil => simp at h; cases hlo <;> simp at h
  unfold openBlocks at heq ⊢; dsimp only at heq ⊢
  by_cases h4 : 4 ≤ indentOf b c
  · simp only [h4, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      hbl_f, Bool.not_false, Bool.true_and] at heq ⊢
    exact absurd heq hfin_ne
  · simp only [h4, ↓reduceIte] at heq ⊢
    by_cases hq : (b.drop (nonspace b c).1).head? = some '>'
    · exfalso
      simp only [hq, ↓reduceDIte] at heq
      have hcnt := congrArg (List.countP isPush) heq
      simp only [List.countP_append, countP_isPush_closes _ (roomEvents_close l none),
        countP_isPush_closes _ hcl, leafOpen_countP_isPush hlo, List.countP_nil,
        List.countP_cons, isPush, ↓reduceIte] at hcnt
      omega
    · simp only [hq, ↓reduceDIte] at heq ⊢
      cases hatx : atx b (nonspace b c).1 with
      | some v => rcases v with ⟨lv, s0, e0⟩; simp [hmr_n, Leaf.isPara]
      | none =>
        simp only [hatx] at heq ⊢
        cases hof : openFence b (nonspace b c).1 with
        | some v => rcases v with ⟨ch, n0, info⟩; simp [Line.setLeaf, Leaf.isPara]
        | none =>
          simp only [hof] at heq ⊢
          cases hmo : mathOpen b (nonspace b c).1 with
          | some mk => cases mk <;> simp [Line.setLeaf, hmr_n, Leaf.isPara]
          | none =>
            simp only [hmo, Bool.not_true] at heq ⊢
            cases hht : htmlStartAt b (nonspace b c).1 false with
            | some h =>
              cases hhe : h.endsOn (b.drop (nonspace b c).1)
              · simp [hhe, Line.setLeaf, Leaf.isPara]
              · simp [hhe, hmr_n, Leaf.isPara]
            | none =>
              simp only [hht] at heq
              cases hse : (true && isSetext (b.drop (nonspace b c).1) && l.state.leaf.hasText) with
              | true =>
                exfalso
                simp only [hse, ↓reduceIte] at heq
                cases closes with
                | cons x _ => rw [hcl x List.mem_cons_self] at heq; simp at heq
                | nil => simp at heq; cases hlo <;> simp at heq
              | false =>
                simp only [hse, Bool.false_eq_true, ↓reduceIte] at heq ⊢
                cases hth : isThematic (b.drop (nonspace b c).1) with
                | true => simp [hmr_n, Leaf.isPara]
                | false =>
                  simp only [hth, Bool.false_eq_true, ↓reduceIte] at heq ⊢
                  split at heq
                  · exfalso
                    have hcnt := congrArg (List.countP isPush) heq
                    simp only [List.countP_append, countP_isPush_closes _ (roomEvents_close l _),
                      countP_isPush_closes _ hcl, leafOpen_countP_isPush hlo, List.countP_nil,
                      List.countP_cons, isPush, ↓reduceIte] at hcnt
                    omega
                  · simp only [Bool.not_false, Bool.true_and, Bool.and_false, Bool.false_and,
                      Bool.false_eq_true, ↓reduceIte, hbl_f] at heq
                    exact absurd heq hfin_ne

private theorem openBlocks_kept_le_matched_of_split (b : List Char) (lc : Bool) (l : Line) (c : Cur) (ml pt : Bool)
    (hlok : LOK l) (hu : l.unmatched = true)
    (closes pushes leafEvs : List Event)
    (heq : (openBlocks b lc l c ml pt false).2 = closes ++ pushes ++ leafEvs)
    (hcl : ∀ e ∈ closes, e = .close) (hp : ∀ e ∈ pushes, isPush e = true)
    (hlo : LeafOpen b leafEvs) :
    (openBlocks b lc l c ml pt false).1.containers.length -
      (openBlocks b lc l c ml pt false).2.countP isPush ≤ l.matched := by
  have hnot_pl : ∀ p0 q0, ¬ ([Event.paraLine p0 q0] = closes ++ pushes ++ leafEvs) := by
    intro p0 q0 h
    cases closes with
    | cons x _ => rw [hcl x List.mem_cons_self] at h; simp at h
    | nil =>
      cases pushes with
      | cons x _ => have := hp x List.mem_cons_self; simp at h; rw [← h.1] at this; simp [isPush] at this
      | nil => simp at h; cases hlo <;> simp at h
  have hnot_se : ∀ lv, ¬ ([Event.setext lv] = closes ++ pushes ++ leafEvs) := by
    intro lv h
    cases closes with
    | cons x _ => rw [hcl x List.mem_cons_self] at h; simp at h
    | nil =>
      cases pushes with
      | cons x _ => have := hp x List.mem_cons_self; simp at h; rw [← h.1] at this; simp [isPush] at this
      | nil => simp at h; cases hlo <;> simp at h
  have hmr := makeRoom_len_le_matched l none hlok hu
  have hfin :
      let r : State × List Event :=
        if (!false && lc && !((nonspace b c).1 == b.length)) = true then
          ((l.setLeaf (l.state.leaf.feed (b.drop (nonspace b c).1))).state, [.paraLine (nonspace b c).1 b.length])
        else if (pt && !((nonspace b c).1 == b.length)) = true then
          ((l.setLeaf (l.state.leaf.feed (b.drop (nonspace b c).1))).state, [.paraLine (nonspace b c).1 b.length])
        else if ((nonspace b c).1 == b.length) = true then
          (l.closeUnmatched.state, l.closeEvents)
        else
          (((l.closeUnmatched.makeRoom none).setLeaf (.para (Defs.start.feed (b.drop (nonspace b c).1)))).state,
            l.closeEvents ++ l.closeUnmatched.roomEvents none ++ [.para (nonspace b c).1 b.length])
      r.2 = closes ++ pushes ++ leafEvs → r.1.containers.length - r.2.countP isPush ≤ l.matched := by
    dsimp only; intro hr
    cases h1 : (!false && lc && !((nonspace b c).1 == b.length)) with
    | true => simp only [h1, ↓reduceIte] at hr; exact absurd hr (hnot_pl _ _)
    | false =>
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at hr ⊢
      cases h2 : (pt && !((nonspace b c).1 == b.length)) with
      | true => simp only [h2, ↓reduceIte] at hr; exact absurd hr (hnot_pl _ _)
      | false =>
        simp only [h2, Bool.false_eq_true, ↓reduceIte] at hr ⊢
        cases hbl : ((nonspace b c).1 == b.length) with
        | true =>
          simp only [↓reduceIte]
          have hce : l.closeEvents.countP isPush = 0 := countP_isPush_closes _ (closeEvents_close l)
          simp only [hce, Nat.sub_zero, Line.closeUnmatched, hu, ↓reduceIte, List.length_take]
          exact Nat.min_le_left _ _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hcp : (l.closeEvents ++ l.closeUnmatched.roomEvents none ++ [Event.para (nonspace b c).1 b.length]).countP isPush = 0 := by
            simp [countP_isPush_closes _ (closeEvents_close l),
              countP_isPush_closes _ (roomEvents_close _ _), isPush]
          simp only [hcp, Nat.sub_zero, Line.setLeaf]
          have h1' : (l.closeUnmatched.makeRoom none).state.containers.length ≤ l.closeUnmatched.state.containers.length := by
            unfold Line.makeRoom; dsimp only; rw [length_setLastEmptyFalse]
            have hcu_u : l.closeUnmatched.unmatched = false := by simp [Line.closeUnmatched, hu]
            have hcu_id : l.closeUnmatched.closeUnmatched = l.closeUnmatched := closeUnmatched_self _ hcu_u
            rw [hcu_id]
            generalize l.closeUnmatched.state.containers = cs
            cases cs.getLast? with
            | none => exact Nat.le_refl _
            | some x => cases x <;> (try split <;> simp) <;> exact Nat.le_refl _
          have h2' : l.closeUnmatched.state.containers.length ≤ l.matched := by
            simp only [Line.closeUnmatched, hu, ↓reduceIte, List.length_take]
            exact Nat.min_le_left _ _
          exact Nat.le_trans h1' h2'
  unfold openBlocks at heq ⊢; dsimp only at heq ⊢
  by_cases h4 : 4 ≤ indentOf b c
  · simp only [h4, ↓reduceIte] at heq ⊢
    by_cases hind : (!ml && !((nonspace b c).1 == b.length)) = true
    · simp only [hind, ↓reduceIte] at heq ⊢
      have hcp : (l.roomEvents none ++ [Event.indented (advCols b 4 c).start b.length (advCols b 4 c).leftover]).countP isPush = 0 := by
        simp [countP_isPush_closes _ (roomEvents_close l none), isPush]
      rw [hcp, Nat.sub_zero]; exact hmr
    · simp only [hind] at heq ⊢; exact hfin heq
  · simp only [h4, ↓reduceIte] at heq ⊢
    by_cases hq : (b.drop (nonspace b c).1).head? = some '>'
    · simp only [hq, ↓reduceDIte] at heq ⊢
      have hrec := openBlocks_kept_go b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true
        (lok_push _ .quote (lok_makeRoom l none hlok) (makeRoom_unmatched l none))
        (fun _ => ⟨makeRoom_unmatched l none, by simp [Line.push, LastQI]⟩)
      have hrc1 := hrec.1
      have hrc2 := hrec.2.2.1 rfl
      have hlen_p : ((l.makeRoom none).push .quote).state.containers.length =
          (l.makeRoom none).state.containers.length + 1 := by simp [Line.push]
      rw [hlen_p] at hrc2
      have hcpq : (l.roomEvents none ++ [Event.quote (nonspace b c).1] ++
          (openBlocks b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true).2).countP isPush =
          (openBlocks b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true).2.countP isPush + 1 := by
        simp [countP_isPush_closes _ (roomEvents_close l none), List.countP_cons, isPush]
      rw [hcpq]; omega
    · simp only [hq, ↓reduceDIte] at heq ⊢
      cases hatx : atx b (nonspace b c).1 with
      | some v =>
        rcases v with ⟨lv, s0, e0⟩
        simp only [hatx] at heq ⊢
        have hcp : (l.roomEvents none ++ [Event.atx (nonspace b c).1 lv s0 e0]).countP isPush = 0 := by
          simp [countP_isPush_closes _ (roomEvents_close l none), isPush]
        rw [hcp, Nat.sub_zero]; exact hmr
      | none =>
        simp only [hatx] at heq ⊢
        cases hof : openFence b (nonspace b c).1 with
        | some v =>
          rcases v with ⟨ch, n0, info⟩
          simp only [hof] at heq ⊢
          have hcp : (l.roomEvents none ++ [Event.fence (nonspace b c).1 info]).countP isPush = 0 := by
            simp [countP_isPush_closes _ (roomEvents_close l none), isPush]
          rw [hcp, Nat.sub_zero]; exact hmr
        | none =>
          simp only [hof] at heq ⊢
          cases hmo : mathOpen b (nonspace b c).1 with
          | some mk =>
            cases mk with
            | closed =>
              simp only [hmo] at heq ⊢
              have hcp : (l.roomEvents none ++ [Event.math (nonspace b c).1,
                  Event.mathLine ((nonspace b c).1 + 2) (mathCloseAt b (nonspace b c).1) 0,
                  Event.mathEnd (mathCloseAt b (nonspace b c).1)]).countP isPush = 0 := by
                simp [countP_isPush_closes _ (roomEvents_close l none), isPush]
              simpa [hcp, Line.setLeaf] using hmr
            | openBlock =>
              simp only [hmo] at heq ⊢
              have hcp : (l.roomEvents none ++ [Event.math (nonspace b c).1,
                  Event.mathLine ((nonspace b c).1 + 2) b.length 0]).countP isPush = 0 := by
                simp [countP_isPush_closes _ (roomEvents_close l none), isPush]
              simpa [hcp, Line.setLeaf] using hmr
          | none =>
            simp only [hmo] at heq ⊢
            cases hht : htmlStartAt b (nonspace b c).1 (!ml) with
            | some h =>
              simp only [hht] at heq ⊢
              cases hhe : h.endsOn (b.drop (nonspace b c).1) with
              | true =>
                simp only [↓reduceIte]
                have hcp : (l.roomEvents none ++ [Event.html (nonspace b c).1, Event.htmlEnd]).countP isPush = 0 := by
                  simp [countP_isPush_closes _ (roomEvents_close l none), isPush]
                simpa [hcp] using hmr
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hcp : (l.roomEvents none ++ [Event.html (nonspace b c).1]).countP isPush = 0 := by
                  simp [countP_isPush_closes _ (roomEvents_close l none), isPush]
                simpa [hcp, Line.setLeaf] using hmr
            | none =>
              simp only [hht] at heq ⊢
              cases hse : (pt && isSetext (b.drop (nonspace b c).1) && l.state.leaf.hasText) with
              | true => simp only [hse, ↓reduceIte] at heq; exact absurd heq (hnot_se _)
              | false =>
                simp only [hse, Bool.false_eq_true, ↓reduceIte] at heq ⊢
                cases hth : isThematic (b.drop (nonspace b c).1) with
                | true =>
                  simp only [hth, ↓reduceIte] at heq ⊢
                  have hcp : (l.roomEvents none ++ [Event.rule (nonspace b c).1]).countP isPush = 0 := by
                    simp [countP_isPush_closes _ (roomEvents_close l none), isPush]
                  rw [hcp, Nat.sub_zero]; exact hmr
                | false =>
                  simp only [hth, Bool.false_eq_true, ↓reduceIte] at heq ⊢
                  split
                  · rename_i m hlm
                    let l' := l.makeRoom (some m.kind)
                    let fresh := l'.state.containers.getLast? != some (.list m.kind)
                    let l'' := if fresh then l'.push (.list m.kind) else l'
                    have hlm_le := makeRoom_len_le_matched l (some m.kind) hlok hu
                    have hlm_ok := lok_makeRoom l (some m.kind) hlok
                    have hlm_u : l'.unmatched = false := makeRoom_unmatched l (some m.kind)
                    have hlm2 : LOK l'' ∧ l''.unmatched = false := by
                      dsimp only [l'']; split
                      · exact ⟨lok_push l' (.list m.kind) hlm_ok hlm_u, hlm_u⟩
                      · exact ⟨hlm_ok, hlm_u⟩
                    have hrec := openBlocks_kept_go b lc (l''.push (.item m.width true)) m.cur false false true
                      (lok_push l'' (.item m.width true) hlm2.1 hlm2.2)
                      (fun _ => ⟨hlm2.2, by simp [Line.push, LastQI]⟩)
                    have hrc1 := hrec.1
                    have hrc2 := hrec.2.2.1 rfl
                    dsimp only [l'', l', fresh] at hrc1 hrc2 ⊢
                    cases hfr : ((l.makeRoom (some m.kind)).state.containers.getLast? != some (.list m.kind)) with
                    | true =>
                      simp only [hfr, ↓reduceIte, Line.push, List.length_append, List.length_singleton] at hrc1 hrc2 ⊢
                      simp only [List.countP_append, countP_isPush_closes _ (roomEvents_close l _),
                        List.countP_cons, List.countP_nil, isPush, ↓reduceIte]
                      omega
                    | false =>
                      simp only [hfr, Bool.false_eq_true, ↓reduceIte, Line.push, List.length_append, List.length_singleton] at hrc1 hrc2 ⊢
                      simp only [List.countP_append, countP_isPush_closes _ (roomEvents_close l _),
                        List.countP_cons, List.countP_nil, isPush, ↓reduceIte]
                      omega
                  · rename_i hlm
                    split at heq
                    · rename_i m hlm2; rw [hlm] at hlm2; simp at hlm2
                    · exact hfin heq

theorem advance_leaf_close_info (st : State) (b : List Char)
    (closes pushes leafEvs : List Event)
    (heq : (advance st b).2 = closes ++ pushes ++ leafEvs)
    (hcl : ∀ e ∈ closes, e = .close) (hp : ∀ e ∈ pushes, isPush e = true)
    (hlo : LeafOpen b leafEvs) (hcl_ne : closes ≠ []) :
    let st' := (advance st b).1
    let p := st.containers.length
    let k := st'.containers.length - (advance st b).2.countP isPush
    let (c, matched) := matchContainers b st.containers ⟨0, 0, false⟩ 0
    (st.leaf ≠ .none → k < p ∨ topAt st' p ≠ leafTop st.leaf) ∧
    (∀ d, st.leaf = .para d → d.hasText = true →
      ¬ (matched = p ∧ indentOf b c ≤ 3 ∧ isSetext (b.drop (nonspace b c).1) = true)) ∧
    (∀ ch n ind, st.leaf = .fence ch n ind → k < p) ∧
    (st.leaf = .math → k < p) ∧
    (∀ h, st.leaf = .html h → k < p ∨ (matched = p ∧ blankAt b c = true ∧ st'.leaf = .none)) := by
  dsimp only
  have hmc_le := matchContainers_le b st.containers ⟨0, 0, false⟩ 0
  simp only [Nat.zero_add] at hmc_le
  generalize hmc : matchContainers b st.containers ⟨0, 0, false⟩ 0 = mc at hmc_le ⊢
  obtain ⟨c, matched⟩ := mc
  have hmc_le' : matched ≤ st.containers.length := hmc_le
  have hcnt_ev : (advance st b).2.countP isPush = pushes.length := by
    rw [heq, countP_isPush_append, countP_isPush_append, countP_isPush_closes _ hcl,
      leafOpen_countP_isPush hlo, pushes_countP_isPush pushes hp]; omega
  by_cases hmeq : matched = st.containers.length
  · have hall : (matched == st.containers.length) = true := by simp [hmeq]
    have htop_push : pushes ≠ [] →
        (advance st b).1.containers.length - (advance st b).2.countP isPush < st.containers.length ∨
        ∀ lf : Leaf, lf ≠ .none → topAt (advance st b).1 st.containers.length ≠ leafTop lf := by
      intro hp_ne
      by_cases hlt : (advance st b).1.containers.length - (advance st b).2.countP isPush < st.containers.length
      · exact Or.inl hlt
      · right
        intro lf hlf
        have hpos : 0 < pushes.length := List.length_pos_iff.mpr hp_ne
        have hkept_le : pushes.length ≤ (advance st b).1.containers.length := by
          have := (advance_kept_cKey st b).1
          unfold step events at this; rw [hcnt_ev] at this; exact this
        rw [hcnt_ev] at hlt
        have hgt : st.containers.length < (advance st b).1.containers.length := by omega
        unfold topAt
        cases hd : (advance st b).1.containers.drop st.containers.length with
        | nil =>
          have : ((advance st b).1.containers.drop st.containers.length).length = 0 := by rw [hd]; rfl
          simp at this; omega
        | cons ct _ => cases ct <;> cases lf <;> simp [leafTop] at hlf ⊢
    cases hlf : st.leaf with
    | none =>
      refine ⟨fun h => absurd rfl h, fun _ h => by simp at h, fun _ _ _ h => by simp at h,
        fun h => by simp at h, fun _ h => by simp at h⟩
    | fence ch n ind =>
      exfalso
      unfold advance at heq; rw [hmc] at heq; dsimp only at heq
      simp only [hall, ↓reduceIte, leafStep, leafEvents, hlf] at heq
      by_cases hf : (indentOf b c ≤ 3 && n ≤ closingFence (b.drop (nonspace b c).1) ch) = true
      · simp only [hf] at heq
        cases closes with
        | nil => exact absurd rfl hcl_ne
        | cons x _ => rw [hcl x List.mem_cons_self] at heq; simp at heq
      · simp only [hf] at heq
        cases closes with
        | nil => exact absurd rfl hcl_ne
        | cons x _ => rw [hcl x List.mem_cons_self] at heq; simp at heq
    | math =>
      exfalso
      unfold advance at heq; rw [hmc] at heq; dsimp only at heq
      simp only [hall, ↓reduceIte, leafStep, leafEvents, hlf] at heq
      by_cases hm : closeScan (!prevNotDollar b c.start) (b.drop c.start) = true
      · simp only [hm] at heq
        cases closes with
        | nil => exact absurd rfl hcl_ne
        | cons x _ => rw [hcl x List.mem_cons_self] at heq; simp at heq
      · simp only [hm] at heq
        cases closes with
        | nil => exact absurd rfl hcl_ne
        | cons x _ => rw [hcl x List.mem_cons_self] at heq; simp at heq
    | html h =>
      unfold advance at heq; rw [hmc] at heq; dsimp only at heq
      simp only [hall, ↓reduceIte, leafStep, leafEvents, hlf] at heq
      cases hab : (h.endsAtBlank && blankAt b c) with
      | false =>
        simp only [hab, Bool.false_eq_true, ↓reduceIte] at heq
        exfalso
        by_cases heo : h.endsOn (b.drop c.pos) = true
        · simp only [heo] at heq
          cases closes with
          | nil => exact absurd rfl hcl_ne
          | cons x _ => rw [hcl x List.mem_cons_self] at heq; simp at heq
        · simp only [heo] at heq
          cases closes with
          | nil => exact absurd rfl hcl_ne
          | cons x _ => rw [hcl x List.mem_cons_self] at heq; simp at heq
      | true =>
        simp only [Bool.and_eq_true] at hab
        have hbl : blankAt b c = true := hab.2
        have hadv_eq : (advance st b).1 = (openBlocks b false ⟨⟨st.containers, .none⟩, matched, true⟩ c false false false).1 := by
          unfold advance; rw [hmc]; dsimp only
          simp [hall, leafStep, hlf, hab.1, hab.2, Leaf.isPara]
        have hst'_leaf : (advance st b).1.leaf = .none := by
          rw [hadv_eq]
          exact openBlocks_blank_leaf_none b ⟨⟨st.containers, .none⟩, matched, true⟩ c hbl rfl
        refine ⟨fun _ => ?_, fun _ h0 => by simp at h0, fun _ _ _ h0 => by simp at h0,
          fun h0 => by simp at h0, fun _ _ => Or.inr ⟨hmeq, hbl, hst'_leaf⟩⟩
        right; unfold topAt
        cases (advance st b).1.containers.drop st.containers.length with
        | nil => split <;> simp [hst'_leaf, leafTop]
        | cons ct _ => cases ct <;> simp [leafTop]
    | indented =>
      have hadv_eq : (advance st b).1 = (openBlocks b false ⟨⟨st.containers, .none⟩, matched, true⟩ c false false false).1 ∧
          (advance st b).2 = Event.close :: (openBlocks b false ⟨⟨st.containers, .none⟩, matched, true⟩ c false false false).2 ∧
          indentOf b c ≤ 3 ∧ blankAt b c = false := by
        unfold advance at heq ⊢; rw [hmc] at heq ⊢; dsimp only at heq ⊢
        simp only [hall, ↓reduceIte, leafStep, leafEvents, hlf] at heq ⊢
        cases hcond : (decide (4 ≤ indentOf b c) || blankAt b c) with
        | true =>
          exfalso
          simp only [hcond, ↓reduceIte] at heq
          by_cases h4 : 4 ≤ indentOf b c
          · simp only [h4, ↓reduceIte] at heq
            cases closes with
            | nil => exact absurd rfl hcl_ne
            | cons x _ => rw [hcl x List.mem_cons_self] at heq; simp at heq
          · simp only [h4, ↓reduceIte] at heq
            have hbl_t : blankAt b c = true := by simp [h4] at hcond; exact hcond
            simp only [hbl_t, ↓reduceIte] at heq
            cases closes with
            | nil => exact absurd rfl hcl_ne
            | cons x _ => rw [hcl x List.mem_cons_self] at heq; simp at heq
        | false =>
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hcond
          have h4f : ¬ (4 ≤ indentOf b c) := hcond.1
          have hblf : blankAt b c = false := hcond.2
          simp [h4f, hblf, Leaf.isPara]
          omega
      refine ⟨fun _ => ?_, fun _ h0 => by simp at h0, fun _ _ _ h0 => by simp at h0,
        fun h0 => by simp at h0, fun _ h0 => by simp at h0⟩
      by_cases hp_nil : pushes = []
      · cases closes with
        | nil => exact absurd rfl hcl_ne
        | cons x xs =>
          have hxe := hcl x List.mem_cons_self; subst hxe
          have hob_eq : (openBlocks b false ⟨⟨st.containers, .none⟩, matched, true⟩ c false false false).2 =
              xs ++ pushes ++ leafEvs := by
            have := hadv_eq.2.1; rw [heq] at this; exact (List.cons.inj this).2.symm
          have hne_ind := openBlocks_indented_not_reopened b ⟨⟨st.containers, .none⟩, matched, true⟩ c
            hadv_eq.2.2.1 hadv_eq.2.2.2 ⟨fun _ => hmc_le', fun h => by simp at h⟩ xs pushes leafEvs hob_eq
            (fun e he => hcl e (List.mem_cons_of_mem _ he)) hp hlo hp_nil
          rw [← hadv_eq.1] at hne_ind
          right; unfold topAt
          cases hd : (advance st b).1.containers.drop st.containers.length with
          | nil =>
            dsimp only; split
            · cases hlf' : (advance st b).1.leaf with
              | indented => exact absurd hlf' hne_ind
              | _ => simp [leafTop]
            · simp [leafTop]
          | cons ct _ => cases ct <;> simp [leafTop]
      · rcases htop_push hp_nil with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (h2 .indented (by simp))
    | para d =>
      refine ⟨fun _ => ?_, fun d0 hd0 hht ⟨_, hi3, hse⟩ => ?_, fun _ _ _ h0 => by simp at h0,
        fun h0 => by simp at h0, fun _ h0 => by simp at h0⟩
      · by_cases hbl : blankAt b c = true
        · have hadv_eq : (advance st b).1 = (openBlocks b false ⟨⟨st.containers, .none⟩, matched, true⟩ c false false false).1 := by
            unfold advance; rw [hmc]; dsimp only
            simp [hall, leafStep, hlf, hbl, Leaf.isPara]
          have hst'_leaf : (advance st b).1.leaf = .none := by
            rw [hadv_eq]
            exact openBlocks_blank_leaf_none b ⟨⟨st.containers, .none⟩, matched, true⟩ c hbl rfl
          right; unfold topAt
          cases (advance st b).1.containers.drop st.containers.length with
          | nil => split <;> simp [hst'_leaf, leafTop]
          | cons ct _ => cases ct <;> simp [leafTop]
        · have hblf : blankAt b c = false := by cases h : blankAt b c <;> simp_all
          by_cases hp_nil : pushes = []
          · have hadv_eq : (advance st b).1 = (openBlocks b false ⟨st, matched, true⟩ c true true false).1 ∧
                (advance st b).2 = (openBlocks b false ⟨st, matched, true⟩ c true true false).2 := by
              unfold advance; rw [hmc]; dsimp only
              simp [hall, leafStep, leafEvents, hlf, hblf, Leaf.isPara]
            have hnp := openBlocks_para_not_reopened b ⟨st, matched, true⟩ c hblf
              ⟨fun _ => hmc_le', fun h => by simp at h⟩
              closes pushes leafEvs (by rw [← hadv_eq.2, heq]) hcl hp hlo hp_nil
            rw [← hadv_eq.1] at hnp
            right; unfold topAt
            cases hd : (advance st b).1.containers.drop st.containers.length with
            | nil =>
              dsimp only; split
              · cases hlf' : (advance st b).1.leaf with
                | para _ => rw [hlf'] at hnp; simp [Leaf.isPara] at hnp
                | _ => simp [leafTop]
              · simp [leafTop]
            | cons ct _ => cases ct <;> simp [leafTop]
          · rcases htop_push hp_nil with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (h2 (.para d) (by simp))
      · injection hd0 with hd_eq; subst hd_eq
        have hnb := isSetext_nonblank b c hse
        have hadv_se : (advance st b).2 = [.setext (setextLevel (b.drop (nonspace b c).1))] := by
          unfold advance; rw [hmc]; dsimp only
          simp only [hall, ↓reduceIte, leafStep, leafEvents, hlf, hnb, Bool.false_eq_true,
            Bool.not_true, Leaf.isPara, Bool.and_true, List.nil_append]
          exact openBlocks_setext_fires b ⟨st, matched, true⟩ c false hi3 hse (by simp [Leaf.hasText, hlf, hht])
        rw [hadv_se] at heq
        cases closes with
        | nil => exact absurd rfl hcl_ne
        | cons x _ => rw [hcl x List.mem_cons_self] at heq; simp at heq
  · have hlt : matched < st.containers.length := by omega
    have hall_f : (matched == st.containers.length) = false := by simp only [beq_eq_false_iff_ne]; omega
    have hk_lt : (advance st b).1.containers.length - (advance st b).2.countP isPush < st.containers.length := by
      unfold advance at heq ⊢; rw [hmc] at heq ⊢; dsimp only at heq ⊢
      simp only [hall_f, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, Bool.false_and,
        List.nil_append] at heq ⊢
      have hle_m := openBlocks_kept_le_matched_of_split b st.leaf.isPara ⟨st, matched, true⟩ c st.leaf.isPara false
        ⟨fun _ => hmc_le', fun h => by simp at h⟩ rfl closes pushes leafEvs heq hcl hp hlo
      dsimp only at hle_m; omega
    exact ⟨fun _ => Or.inl hk_lt, fun _ _ _ ⟨hm, _, _⟩ => absurd hm hmeq,
      fun _ _ _ _ => hk_lt, fun _ => hk_lt, fun _ _ => Or.inl hk_lt⟩

/-! ### Section 3: Leaf Invariant and Final Proofs -/

def LeafTreeOK (lines : List (List Char)) (p : Nat) (t : Tree) : Prop :=
  isContainer t.tag = false → (0 < p → LeafRule lines t p) ∧ (p = 0 → KindAt lines t)

def LeavesAtFrom (lines : List (List Char)) (p : Nat) (ts : List Tree) : Prop :=
  ∀ q ∈ forestDepths p ts, LeafTreeOK lines q.2 q.1

theorem leavesAtFrom_nil (lines : List (List Char)) (p : Nat) :
    LeavesAtFrom lines p [] := fun q hq => by simp [forestDepths] at hq

theorem leavesAtFrom_append (lines : List (List Char)) (p : Nat) (xs ys : List Tree) :
    LeavesAtFrom lines p (xs ++ ys) ↔ LeavesAtFrom lines p xs ∧ LeavesAtFrom lines p ys := by
  unfold LeavesAtFrom
  rw [forestDepths_append]
  constructor
  · intro h
    exact ⟨fun q hq => h q (List.mem_append_left _ hq), fun q hq => h q (List.mem_append_right _ hq)⟩
  · intro ⟨h1, h2⟩ q hq
    rcases List.mem_append.mp hq with hq1 | hq2
    · exact h1 q hq1
    · exact h2 q hq2

theorem leavesAtFrom_singleton (lines : List (List Char)) (p : Nat) (t : Tree) :
    LeavesAtFrom lines p [t] ↔ LeafTreeOK lines p t ∧ LeavesAtFrom lines (p + 1) t.children := by
  cases t with
  | mk tg s e cs ls =>
    unfold LeavesAtFrom
    simp only [forestDepths, Tree.depths, List.append_nil, List.mem_cons]
    constructor
    · intro h
      exact ⟨h _ (Or.inl rfl), fun q hq => h q (Or.inr hq)⟩
    · intro ⟨h1, h2⟩ q hq
      rcases hq with rfl | hq
      · exact h1
      · exact h2 q hq

def RunAtPrefix (lines : List (List Char)) (p : Nat) (x : Top) (k J : Nat) : Prop :=
  k ≤ J ∧ J < lines.length ∧
  (∀ j < J + 1, k ≤ j → topAt (stateAfter lines j) p = x) ∧
  (∀ j < J + 1, k < j → p ≤ kept lines j) ∧
  (k = 0 ∨ kept lines k < p ∨ topAt (stateAfter lines (k - 1)) p ≠ x)

theorem runAtPrefix_to_runAt {lines : List (List Char)} {p : Nat} {x : Top} {k J : Nat}
    (hp : RunAtPrefix lines p x k J)
    (hend : J + 1 = lines.length ∨ kept lines (J + 1) < p ∨ topAt (stateAfter lines (J + 1)) p ≠ x) :
    RunAt lines p x k J :=
  ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, hend⟩

theorem runAtPrefix_extend {lines : List (List Char)} {p : Nat} {x : Top} {k n : Nat}
    (hp : RunAtPrefix lines p x k (n - 1)) (hn : n < lines.length) (hpos : 0 < n)
    (htop : topAt (stateAfter lines n) p = x) (hkept : p ≤ kept lines n) :
    RunAtPrefix lines p x k n := by
  have hk_le := hp.1
  refine ⟨by omega, hn, fun j hj hkj => ?_, fun j hj hkj => ?_, hp.2.2.2.2⟩
  · by_cases heq : j = n
    · subst heq; exact htop
    · exact hp.2.2.1 j (by omega) hkj
  · by_cases heq : j = n
    · subst heq; exact hkept
    · exact hp.2.2.2.1 j (by omega) hkj

theorem runAtPrefix_start {lines : List (List Char)} {p : Nat} {x : Top} {n : Nat}
    (hn : n < lines.length) (htop : topAt (stateAfter lines n) p = x)
    (hprev : n = 0 ∨ kept lines n < p ∨ topAt (stateAfter lines (n - 1)) p ≠ x) :
    RunAtPrefix lines p x n n :=
  ⟨Nat.le_refl _, hn, fun j hj hnj => by
    have hj_eq : j = n := by omega
    rw [hj_eq]; exact htop,
   fun j hj hnj => by omega, hprev⟩

def OpenLeaf (lines : List (List Char)) (n : Nat) (p : Nat) (nd : Node) : Prop :=
  nd.children = [] ∧
  match nd.kind with
  | .para pls =>
    ∃ k₀ < n, RunAtPrefix lines p .para k₀ (n - 1) ∧
      nd.lstart = lineStart lines k₀ ∧
      pls.length = n - k₀ ∧
      (∀ i (hi : i < pls.length),
        let pl := pls[i]'hi
        pl.lstart = lineStart lines (k₀ + i) ∧
        lineStart lines (k₀ + i) ≤ pl.start ∧ pl.start < lineEnd lines (k₀ + i) ∧
        pl.stop = lineEnd lines (k₀ + i)) ∧
      pls.map (·.text) = paraTextsAt lines k₀ (n - 1) ∧
      (p = 0 → pls.map (·.text) = paraTexts lines k₀ (n - 1))
  | .fence _ =>
    ∃ k < n, RunAtPrefix lines p .fence k (n - 1) ∧
      nd.lstart = lineStart lines k ∧
      lineStart lines k ≤ nd.start ∧ nd.start < lineEnd lines k ∧
      nd.stop = lineEnd lines (n - 1)
  | .math closed _ =>
    closed = false ∧
    ∃ k < n, RunAtPrefix lines p .math k (n - 1) ∧
      nd.lstart = lineStart lines k ∧
      lineStart lines k ≤ nd.start ∧ nd.start < lineEnd lines k ∧
      nd.stop = lineEnd lines (n - 1)
  | .html =>
    ∃ k < n, RunAtPrefix lines p .html k (n - 1) ∧
      nd.lstart = lineStart lines k ∧
      lineStart lines k ≤ nd.start ∧ nd.start < lineEnd lines k ∧
      nd.stop = lineEnd lines (n - 1)
  | .indented last _ _ =>
    ∃ k < n, ∃ k' < n, k ≤ k' ∧ RunAtPrefix lines p .indented k (n - 1) ∧
      nd.lstart = lineStart lines k ∧
      lineStart lines k ≤ nd.start ∧ nd.start < lineEnd lines k ∧
      last = lineEnd lines k' ∧
      contentAt lines p k' = true ∧
      (∀ j < n, k' < j → contentAt lines p j = false)
  | .quote | .list _ | .item _ => False

def StackContsLeavesOK (lines : List (List Char)) : List Node → Prop
  | [] => True
  | nd :: ns =>
    isContainerKind nd.kind = true ∧
    LeavesAtFrom lines (ns.length + 1) nd.children ∧
    StackContsLeavesOK lines ns

def LeafInv (lines : List (List Char)) (n : Nat) (bl : Bld) : Prop :=
  LeavesAtFrom lines 0 bl.out ∧
  match bl.stack with
  | [] => True
  | nd :: ns =>
    StackContsLeavesOK lines ns ∧
    if isContainerKind nd.kind then LeavesAtFrom lines (ns.length + 1) nd.children
    else OpenLeaf lines n ns.length nd

private theorem stackContsLeavesOK_endLine (lines : List (List Char)) (le : Nat) :
    ∀ ns : List Node, StackContsLeavesOK lines ns →
      StackContsLeavesOK lines (ns.map fun n => { n with stop := le })
  | [], _ => trivial
  | nd :: ns, ⟨hc, hch, hrest⟩ => by
    simp only [List.map_cons, StackContsLeavesOK, List.length_map]
    exact ⟨hc, hch, stackContsLeavesOK_endLine lines le ns hrest⟩

private theorem stackContsLeavesOK_bumpItem (lines : List (List Char)) (s : Nat) :
    ∀ ns : List Node, StackContsLeavesOK lines ns →
      StackContsLeavesOK lines (match ns with | [] => [] | n :: rest => bumpItem s n :: rest)
  | [], _ => trivial
  | nd :: ns, ⟨hc, hch, hrest⟩ => by
    simp only [StackContsLeavesOK]
    have hk : isContainerKind (bumpItem s nd).kind = true ∧ (bumpItem s nd).children = nd.children := by
      unfold bumpItem; cases h : nd.kind <;> simp_all [isContainerKind]
    exact ⟨hk.1, by rw [hk.2]; exact hch, hrest⟩

private theorem attach_cont_leafInv (lines : List (List Char)) (bl : Bld) (t : Tree) (lstart : Nat)
    (hout : LeavesAtFrom lines 0 bl.out) (hst : StackContsLeavesOK lines bl.stack)
    (ht_ch : LeavesAtFrom lines (bl.stack.length + 1) t.children)
    (ht_ok : (bl.stack = [] → LeafTreeOK lines 0 (t.snap lstart)) ∧
             (0 < bl.stack.length → LeafTreeOK lines bl.stack.length t)) :
    LeavesAtFrom lines 0 (bl.attach t lstart).out ∧
    StackContsLeavesOK lines (bl.attach t lstart).stack := by
  rcases bl with ⟨st, out⟩
  cases st with
  | nil =>
    simp only [Bld.attach]
    have hsnap_ch : (t.snap lstart).children = t.children := by cases t; rfl
    refine ⟨(leavesAtFrom_append _ _ _ _).mpr ⟨hout, (leavesAtFrom_singleton _ _ _).mpr ⟨ht_ok.1 rfl, ?_⟩⟩, trivial⟩
    rw [hsnap_ch]; simpa using ht_ch
  | cons nd ns =>
    simp only [Bld.attach]
    obtain ⟨hc, hch, hrest⟩ := hst
    refine ⟨hout, hc, (leavesAtFrom_append _ _ _ _).mpr ⟨hch, (leavesAtFrom_singleton _ _ _).mpr ⟨?_, ?_⟩⟩, hrest⟩
    · exact ht_ok.2 (by simp)
    · simpa using ht_ch

private theorem closeTop_cont_leafInv (lines : List (List Char)) (bl : Bld) (nd : Node) (ns : List Node)
    (heq : bl.stack = nd :: ns) (hout : LeavesAtFrom lines 0 bl.out)
    (hst : StackContsLeavesOK lines ns) (hc : isContainerKind nd.kind = true)
    (hch : LeavesAtFrom lines (ns.length + 1) nd.children) :
    LeavesAtFrom lines 0 bl.closeTop.out ∧ StackContsLeavesOK lines bl.closeTop.stack := by
  unfold Bld.closeTop; rw [heq]; dsimp only
  cases hk : nd.kind with
  | quote =>
    exact attach_cont_leafInv lines ⟨ns, bl.out⟩ _ nd.lstart hout hst hch
      ⟨fun _ h => by simp [Tree.snap, Tree.tag, isContainer] at h, fun _ h => by simp [Tree.tag, isContainer] at h⟩
  | list o =>
    exact attach_cont_leafInv lines ⟨ns, bl.out⟩ _ nd.lstart hout hst hch
      ⟨fun _ h => by simp [Tree.snap, Tree.tag, isContainer] at h, fun _ h => by simp [Tree.tag, isContainer] at h⟩
  | item last =>
    exact attach_cont_leafInv lines ⟨ns, bl.out⟩ _ nd.lstart hout hst hch
      ⟨fun _ h => by simp [Tree.snap, Tree.tag, isContainer] at h, fun _ h => by simp [Tree.tag, isContainer] at h⟩
  | _ => simp [isContainerKind, hk] at hc

private theorem paragraph_leafInv (lines : List (List Char)) (n : Nat) (rest : Bld)
    (nd : Node) (pls : List PLine) (k₀ : Nat) (le : Nat) (setext : Option Nat)
    (hout : LeavesAtFrom lines 0 rest.out) (hst : StackContsLeavesOK lines rest.stack)
    (hk₀ : k₀ < n) (hrun : RunAt lines rest.stack.length .para k₀ (n - 1))
    (hlstart : nd.lstart = lineStart lines k₀)
    (hplen : pls.length = n - k₀)
    (hpls : ∀ i (hi : i < pls.length),
      let pl := pls[i]'hi
      pl.lstart = lineStart lines (k₀ + i) ∧
      lineStart lines (k₀ + i) ≤ pl.start ∧ pl.start < lineEnd lines (k₀ + i) ∧
      pl.stop = lineEnd lines (k₀ + i))
    (hpt : pls.map (·.text) = paraTextsAt lines k₀ (n - 1))
    (hpt0 : rest.stack.length = 0 → pls.map (·.text) = paraTexts lines k₀ (n - 1))
    (hse_ok : match setext with
      | none => definitionLines (pls.map (·.text)) < pls.length →
          ¬ (n < lines.length ∧ underlineAt lines rest.stack.length n)
      | some lv => n < lines.length ∧ le = lineEnd lines n ∧
          underlineAt lines rest.stack.length n ∧ setextLevel (restAt lines rest.stack.length n) = lv) :
    LeavesAtFrom lines 0 (rest.paragraph le nd pls setext).out ∧
    StackContsLeavesOK lines (rest.paragraph le nd pls setext).stack := by
  unfold Bld.paragraph
  let d := definitionLines (pls.map (·.text))
  have hd_le : d ≤ pls.length := by
    have := definitionLines_le (pls.map (·.text)); simpa using this
  have hdefs_at : defsAt lines k₀ (n - 1) = d := by unfold defsAt; rw [← hpt]
  have hdefs_cnt : rest.stack.length = 0 → defsCount lines k₀ (n - 1) = d := fun h0 => by
    unfold defsCount; rw [← hpt0 h0]
  have hn_le : n ≤ lines.length := by have := hrun.2.1; omega
  have hstep1 : LeavesAtFrom lines 0 (rest.defsBlock nd pls d).out ∧
      StackContsLeavesOK lines (rest.defsBlock nd pls d).stack ∧
      (rest.defsBlock nd pls d).stack.length = rest.stack.length := by
    unfold Bld.defsBlock
    cases hst_eq : rest.stack with
    | nil =>
      cases hget : pls[d - 1]? with
      | none => exact ⟨hout, hst, by simp [hst_eq]⟩
      | some last =>
        by_cases hd0 : 0 < d
        · simp only [hd0, ↓reduceIte]
          have hdm1 : d - 1 < pls.length := by omega
          have hlast_eq : last = pls[d - 1]'hdm1 := by
            rw [List.getElem?_eq_getElem hdm1] at hget; exact (Option.some.inj hget).symm
          have hlast_p := hpls (d - 1) hdm1
          rw [← hlast_eq] at hlast_p
          have hdc := hdefs_cnt (by simp [hst_eq])
          have hrun0 : Run lines .para k₀ (n - 1) := (runAt_zero_iff lines .para k₀ (n - 1)).mp (by simpa [hst_eq] using hrun)
          have hka : KindAt lines ((Tree.mk .defs nd.start last.stop []).snap nd.lstart) := by
            refine ⟨k₀, by omega, k₀ + (d - 1), by omega, by omega, hlstart, hlast_p.2.2.2, ?_⟩
            exact ⟨n - 1, hrun.2.1, hrun0, by omega, by omega, by omega⟩
          have ha := attach_cont_leafInv lines rest (.mk .defs nd.start last.stop []) nd.lstart
            hout hst (leavesAtFrom_nil _ _)
            ⟨fun _ _ => ⟨fun h => by simp at h, fun _ => hka⟩, fun h => by simp [hst_eq] at h⟩
          exact ⟨ha.1, ha.2, by rw [Bld.attach_length, hst_eq]⟩
        · simp only [hd0, ↓reduceIte]; exact ⟨hout, hst, by simp [hst_eq]⟩
    | cons top tl =>
      cases hget : pls[d - 1]? with
      | none => exact ⟨hout, hst, by simp [hst_eq]⟩
      | some last =>
        by_cases hd0 : 0 < d
        · simp only [hd0, ↓reduceIte, Bld.mapTop, hst_eq]
          exact ⟨hout, stackContsLeavesOK_bumpItem lines last.stop (top :: tl) (by rwa [hst_eq] at hst), by simp⟩
        · simp only [hd0, ↓reduceIte]; exact ⟨hout, hst, by simp [hst_eq]⟩
  obtain ⟨hout1, hst1, hlen1⟩ := hstep1
  dsimp only
  unfold Bld.paraBlock
  cases hdrop : pls.drop d with
  | nil => exact ⟨hout1, hst1⟩
  | cons first tl =>
    dsimp only
    have hd_lt : d < pls.length := by
      rcases Nat.lt_or_ge d pls.length with h | h
      · exact h
      · rw [List.drop_eq_nil_of_le h] at hdrop; simp at hdrop
    have hfirst_eq : first = pls[d]'hd_lt := by
      have h0 : (pls.drop d)[0]? = some first := by rw [hdrop]; rfl
      rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hd_lt] at h0
      exact (Option.some.inj h0).symm
    have hfirst_p := hpls d hd_lt
    rw [← hfirst_eq] at hfirst_p
    have hlast_eq : (first :: tl).getLast (by simp) = pls[pls.length - 1]'(by omega) := by
      have hne : pls.drop d ≠ [] := by rw [hdrop]; simp
      have h1 : (first :: tl).getLast (by simp) = (pls.drop d).getLast hne := by simp [hdrop]
      rw [h1, List.getLast_eq_getElem, List.getElem_drop]
      congr 1; simp; omega
    have hlast_p := hpls (pls.length - 1) (by omega)
    rw [← hlast_eq] at hlast_p
    have hk_add_last : k₀ + (pls.length - 1) = n - 1 := by omega
    have hlast_stop : ((first :: tl).getLast (by simp)).stop = lineEnd lines (n - 1) := by
      rw [hlast_p.2.2.2, hk_add_last]
    cases setext with
    | none =>
      dsimp only
      have hnu := hse_ok hd_lt
      refine attach_cont_leafInv lines (rest.defsBlock nd pls d)
        (.mk .para first.start ((first :: tl).getLast (by simp)).stop []) first.lstart
        hout1 hst1 (leavesAtFrom_nil _ _) ⟨?_, ?_⟩
      · intro hnil _
        have hlen0 : rest.stack.length = 0 := by rw [← hlen1, hnil]; rfl
        have hdc := hdefs_cnt hlen0
        have hrun0 : Run lines .para k₀ (n - 1) := (runAt_zero_iff lines .para k₀ (n - 1)).mp (by rwa [hlen0] at hrun)
        have hnu0 : ¬ (n < lines.length ∧ underline (textOf lines n)) := by
          intro ⟨hn1, hu1⟩; exact hnu ⟨hn1, by rw [hlen0]; exact (underlineAt_zero lines n).mpr hu1⟩
        refine ⟨fun h => by simp at h, fun _ => ?_⟩
        refine ⟨k₀ + d, by omega, n - 1, by omega, by omega, hfirst_p.1, hlast_stop, ?_⟩
        refine ⟨k₀, by omega, hrun0, by omega, by omega, ?_⟩
        have : n - 1 + 1 = n := by omega
        rwa [this]
      · intro hpos _
        refine ⟨fun _ => ?_, fun h0 => by omega⟩
        rw [hlen1]
        refine ⟨k₀ + d, by omega, n - 1, by omega, by omega, hfirst_p.2.1, hfirst_p.2.2.1, hlast_stop, ?_⟩
        refine ⟨k₀, by omega, hrun, by omega, by omega, ?_⟩
        have : n - 1 + 1 = n := by omega
        rwa [this]
    | some lv =>
      dsimp only
      obtain ⟨hn_lt, hle_eq, hund, hslv⟩ := hse_ok
      refine attach_cont_leafInv lines (rest.defsBlock nd pls d)
        (.mk (.heading lv) first.start le []) first.lstart
        hout1 hst1 (leavesAtFrom_nil _ _) ⟨?_, ?_⟩
      · intro hnil _
        have hlen0 : rest.stack.length = 0 := by rw [← hlen1, hnil]; rfl
        have hdc := hdefs_cnt hlen0
        have hrun0 : Run lines .para k₀ (n - 1) := (runAt_zero_iff lines .para k₀ (n - 1)).mp (by rwa [hlen0] at hrun)
        have hund0 : underline (textOf lines n) := (underlineAt_zero lines n).mp (by rwa [hlen0] at hund)
        have hslv0 : setextLevel (restOf (textOf lines n)) = lv := by
          rw [← restAt_zero]; rwa [hlen0] at hslv
        refine ⟨fun h => by simp at h, fun _ => ?_⟩
        refine ⟨k₀ + d, by omega, n, hn_lt, by omega, hfirst_p.1, hle_eq, ?_⟩
        right
        exact ⟨k₀, hk₀, hrun0, by omega, by omega, hund0, hslv0⟩
      · intro hpos _
        refine ⟨fun _ => ?_, fun h0 => by omega⟩
        rw [hlen1]
        refine ⟨k₀ + d, by omega, n, hn_lt, by omega, hfirst_p.2.1, hfirst_p.2.2.1, hle_eq, ?_⟩
        right
        exact ⟨k₀, hk₀, hrun, by omega, by omega, hund, hslv⟩

private theorem closeTop_leaf_leafInv (lines : List (List Char)) (n : Nat) (bl : Bld) (nd : Node) (ns : List Node)
    (heq : bl.stack = nd :: ns) (hout : LeavesAtFrom lines 0 bl.out)
    (hst : StackContsLeavesOK lines ns) (hol : OpenLeaf lines n ns.length nd)
    (hend : n = lines.length ∨ kept lines n < ns.length ∨
      topAt (stateAfter lines n) ns.length ≠ leafTop (stateBefore lines n).leaf)
    (hpara_nu : ∀ d, (stateBefore lines n).leaf = .para d → d.hasText = true →
      ¬ (n < lines.length ∧ underlineAt lines ns.length n))
    (hfence_end : ∀ ch l ind, (stateBefore lines n).leaf = .fence ch l ind →
      n = lines.length ∨ kept lines n < ns.length)
    (hmath_end : (stateBefore lines n).leaf = .math →
      n = lines.length ∨ kept lines n < ns.length)
    (hhtml_end : ∀ h, (stateBefore lines n).leaf = .html h →
      n = lines.length ∨ kept lines n < ns.length ∨ contentAt lines ns.length n = false)
    (hcorr_leaf : match nd.kind with
      | .para pls => (stateBefore lines n).leaf = .para ((pls.map (·.text)).foldl Defs.feed .start)
      | .fence _ => ∃ ch l ind, (stateBefore lines n).leaf = .fence ch l ind
      | .math _ _ => (stateBefore lines n).leaf = .math
      | .html => ∃ h, (stateBefore lines n).leaf = .html h
      | .indented _ _ _ => (stateBefore lines n).leaf = .indented
      | _ => True) :
    LeavesAtFrom lines 0 bl.closeTop.out ∧ StackContsLeavesOK lines bl.closeTop.stack := by
  unfold Bld.closeTop; rw [heq]; dsimp only
  obtain ⟨hch_nil, hol_k⟩ := hol
  cases hk : nd.kind with
  | quote | list _ | item _ => rw [hk] at hol_k; exact False.elim hol_k
  | para pls =>
    rw [hk] at hol_k hcorr_leaf
    obtain ⟨k₀, hk₀, hrap, hlstart, hplen, hpls, hpt, hpt0⟩ := hol_k
    have hrun : RunAt lines ns.length .para k₀ (n - 1) := by
      apply runAtPrefix_to_runAt hrap
      have hn1 : n - 1 + 1 = n := by omega
      rw [hn1]; rwa [hcorr_leaf] at hend
    exact paragraph_leafInv lines n ⟨ns, bl.out⟩ nd pls k₀ 0 none hout hst hk₀ hrun hlstart hplen hpls hpt hpt0
      (fun hlt => hpara_nu _ hcorr_leaf (hasText_of_definitionLines_lt (pls.map (·.text)) (by simpa using hlt)))
  | fence ls =>
    rw [hk] at hol_k hcorr_leaf
    obtain ⟨ch, l0, ind, hlf_eq⟩ := hcorr_leaf
    obtain ⟨k, hk_lt, hrap, hlstart, hst_ge, hst_lt, hstop⟩ := hol_k
    have hfe := hfence_end ch l0 ind hlf_eq
    have hn1 : n - 1 + 1 = n := by omega
    have hrun : RunAt lines ns.length .fence k (n - 1) := by
      apply runAtPrefix_to_runAt hrap
      rw [hn1]; rcases hfe with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    have hendAt : endAt lines ns.length (n - 1) = n - 1 := by
      unfold endAt; rw [hn1]
      rcases hfe with h | h
      · simp [h]
      · have : ¬ (ns.length ≤ kept lines n) := by omega
        simp [this]
    have hJ_lt := hrun.2.1
    refine attach_cont_leafInv lines ⟨ns, bl.out⟩ _ nd.lstart hout hst (leavesAtFrom_nil _ _) ⟨?_, ?_⟩
    · intro hnil _
      refine ⟨fun h => by simp at h, fun _ => ?_⟩
      have hlen0 : ns.length = 0 := by simpa using congrArg List.length hnil
      have hfe0 : n = lines.length := by rcases hfe with h | h; exact h; omega
      have hrun0 : Run lines .fence k (n - 1) := (runAt_zero_iff lines .fence k (n - 1)).mp (by rwa [hlen0] at hrun)
      refine ⟨k, by omega, n - 1, by omega, by omega, hlstart, hstop, ?_⟩
      exact ⟨n - 1, hJ_lt, hrun0, by omega⟩
    · intro hpos _
      refine ⟨fun _ => ?_, fun h0 => by omega⟩
      exact ⟨k, by omega, n - 1, by omega, by omega, hst_ge, hst_lt, hstop, n - 1, hJ_lt, hrun, hendAt.symm⟩
  | math closed ls =>
    rw [hk] at hol_k hcorr_leaf
    obtain ⟨hcl_f, k, hk_lt, hrap, hlstart, hst_ge, hst_lt, hstop⟩ := hol_k
    subst hcl_f
    have hme := hmath_end hcorr_leaf
    have hn1 : n - 1 + 1 = n := by omega
    have hrun : RunAt lines ns.length .math k (n - 1) := by
      apply runAtPrefix_to_runAt hrap
      rw [hn1]; rcases hme with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    have hJ_lt := hrun.2.1
    have hcond_f : ¬ (n < lines.length ∧ ns.length ≤ kept lines n) := by
      rcases hme with h | h <;> omega
    have hendAt : endAt lines ns.length (n - 1) = n - 1 := by
      unfold endAt; rw [hn1]; simp [hcond_f]
    refine attach_cont_leafInv lines ⟨ns, bl.out⟩ _ nd.lstart hout hst (leavesAtFrom_nil _ _) ⟨?_, ?_⟩
    · intro hnil _
      refine ⟨fun h => by simp at h, fun _ => ?_⟩
      have hlen0 : ns.length = 0 := by simpa using congrArg List.length hnil
      have hme0 : n = lines.length := by rcases hme with h | h; exact h; omega
      have hrun0 : Run lines .math k (n - 1) := (runAt_zero_iff lines .math k (n - 1)).mp (by rwa [hlen0] at hrun)
      refine ⟨k, by omega, n - 1, by omega, by omega, hlstart, hstop, Or.inr ?_⟩
      exact ⟨n - 1, hJ_lt, hrun0, by omega, by rw [hn1]; simp [hme0]⟩
    · intro hpos _
      refine ⟨fun _ => ?_, fun h0 => by omega⟩
      refine ⟨k, by omega, n - 1, by omega, by omega, hst_ge, hst_lt, hstop, Or.inr ?_⟩
      exact ⟨n - 1, hJ_lt, hrun, hendAt.symm, by rw [hn1]; simp [hcond_f]⟩
  | html =>
    rw [hk] at hol_k hcorr_leaf
    obtain ⟨h, hlf_eq⟩ := hcorr_leaf
    obtain ⟨k, hk_lt, hrap, hlstart, hst_ge, hst_lt, hstop⟩ := hol_k
    have hhe := hhtml_end h hlf_eq
    have hn1 : n - 1 + 1 = n := by omega
    have hrun : RunAt lines ns.length .html k (n - 1) := by
      apply runAtPrefix_to_runAt hrap
      rw [hn1]; rwa [hlf_eq] at hend
    have hJ_lt := hrun.2.1
    have hcond_f : ¬ (n < lines.length ∧ ns.length ≤ kept lines n ∧ contentAt lines ns.length n = true) := by
      rcases hhe with h1 | h1 | h1
      · omega
      · omega
      · intro ⟨_, _, hc⟩; rw [h1] at hc; simp at hc
    refine attach_cont_leafInv lines ⟨ns, bl.out⟩ _ nd.lstart hout hst (leavesAtFrom_nil _ _) ⟨?_, ?_⟩
    · intro hnil _
      refine ⟨fun h => by simp at h, fun _ => ?_⟩
      have hlen0 : ns.length = 0 := by simpa using congrArg List.length hnil
      have hrun0 : Run lines .html k (n - 1) := (runAt_zero_iff lines .html k (n - 1)).mp (by rwa [hlen0] at hrun)
      have hcond0 : ¬ (n < lines.length ∧ isBlank (textOf lines n) = false) := by
        rcases hhe with h1 | h1 | h1
        · omega
        · omega
        · intro ⟨_, hnb⟩
          rw [hlen0, contentAt_zero] at h1
          unfold contentLine at h1; simp [hnb] at h1
      refine ⟨k, by omega, n - 1, by omega, by omega, hlstart, hstop, Or.inr ?_⟩
      exact ⟨n - 1, hJ_lt, hrun0, by rw [hn1]; simp [hcond0]⟩
    · intro hpos _
      refine ⟨fun _ => ?_, fun h0 => by omega⟩
      refine ⟨k, by omega, n - 1, by omega, by omega, hst_ge, hst_lt, hstop, Or.inr ?_⟩
      exact ⟨n - 1, hJ_lt, hrun, by rw [hn1]; simp [hcond_f]⟩
  | indented last ls bls =>
    rw [hk] at hol_k hcorr_leaf
    obtain ⟨k, hk_lt, k', hk'_lt, hkk', hrap, hlstart, hst_ge, hst_lt, hlast, hck', hblank_after⟩ := hol_k
    have hn1 : n - 1 + 1 = n := by omega
    have hrun : RunAt lines ns.length .indented k (n - 1) := by
      apply runAtPrefix_to_runAt hrap
      rw [hn1]; rwa [hcorr_leaf] at hend
    have hJ_lt := hrun.2.1
    refine attach_cont_leafInv lines ⟨ns, bl.out⟩ _ nd.lstart hout hst (leavesAtFrom_nil _ _) ⟨?_, ?_⟩
    · intro hnil _
      refine ⟨fun h => by simp at h, fun _ => ?_⟩
      have hlen0 : ns.length = 0 := by simpa using congrArg List.length hnil
      have hrun0 : Run lines .indented k (n - 1) := (runAt_zero_iff lines .indented k (n - 1)).mp (by rwa [hlen0] at hrun)
      have hkb_f : ∀ j, k ≤ j → j < n → keepsBlank (stateAfter lines j).leaf = false := by
        intro j hkj hjn
        have ht := hrun0.2.2.1 j (by omega) hkj
        unfold topOf at ht
        cases hcs : (stateAfter lines j).containers with
        | cons ct _ => rw [hcs] at ht; cases ct <;> simp at ht
        | nil =>
          rw [hcs] at ht
          cases hlf : (stateAfter lines j).leaf <;> simp [hlf] at ht
          rfl
      have hnb_k' : isBlank (textOf lines k') = false := by
        rw [hlen0, contentAt_zero] at hck'
        unfold contentLine at hck'
        rw [hkb_f k' hkk' hk'_lt] at hck'
        simpa using hck'
      have hbl_after : ∀ j < n - 1 + 1, k' < j → isBlank (textOf lines j) = true := by
        intro j hj hkj
        have hcf := hblank_after j (by omega) hkj
        rw [hlen0, contentAt_zero] at hcf
        unfold contentLine at hcf
        rw [hkb_f j (by omega) (by omega)] at hcf
        simpa using hcf
      refine ⟨k, by omega, k', by omega, hkk', hlstart, hlast, ?_⟩
      exact ⟨n - 1, hJ_lt, hrun0, by omega, hnb_k', hbl_after⟩
    · intro hpos _
      refine ⟨fun _ => ?_, fun h0 => by omega⟩
      refine ⟨k, by omega, k', by omega, hkk', hst_ge, hst_lt, hlast, ?_⟩
      exact ⟨n - 1, hJ_lt, hrun, by omega, hck', fun j hj hkj => hblank_after j (by omega) hkj⟩

private theorem closeAll_conts_leafInv (lines : List (List Char)) :
    ∀ (bl : Bld), LeavesAtFrom lines 0 bl.out → StackContsLeavesOK lines bl.stack →
      LeavesAtFrom lines 0 bl.closeAll.out := by
  intro bl hout hst
  fun_induction Bld.closeAll bl with
  | case1 bl hnil => exact hout
  | case2 bl hne ih =>
    cases hst_eq : bl.stack with
    | nil => exact absurd hst_eq hne
    | cons nd ns =>
      rw [hst_eq] at hst
      obtain ⟨hc, hch, hrest⟩ := hst
      have hct := closeTop_cont_leafInv lines bl nd ns hst_eq hout hrest hc hch
      exact ih hct.1 hct.2

private theorem corr_leaf_match {st : State} {bl : Bld} (hcorr : stackAbs bl = absOf st)
    (nd : Node) (ns : List Node) (hst_eq : bl.stack = nd :: ns) (hcf : isContainerKind nd.kind = false) :
    ns.length = st.containers.length ∧
    match nd.kind with
    | .para pls => st.leaf = .para ((pls.map (·.text)).foldl Defs.feed .start)
    | .fence _ => ∃ ch l ind, st.leaf = .fence ch l ind
    | .math _ _ => st.leaf = .math
    | .html => ∃ h, st.leaf = .html h
    | .indented _ _ _ => st.leaf = .indented
    | _ => True := by
  rw [stackAbs, hst_eq, List.map_cons, absOf] at hcorr
  cases hlf : st.leaf with
  | none =>
    rw [hlf] at hcorr; simp only [leafAbs, List.nil_append, ← List.map_reverse] at hcorr
    exfalso
    cases hrev : st.containers.reverse with
    | nil => rw [hrev] at hcorr; simp at hcorr
    | cons ct rest =>
      rw [hrev, List.map_cons] at hcorr
      have hhd := (List.cons.inj hcorr).1
      cases hk : nd.kind <;> cases ct <;> simp [isContainerKind, nodeAbs, cAbs, hk] at hcf hhd
  | _ =>
    rw [hlf] at hcorr; simp only [leafAbs, List.singleton_append] at hcorr
    have hhd := (List.cons.inj hcorr).1
    have htl := (List.cons.inj hcorr).2
    have hlen : ns.length = st.containers.length := by
      have := congrArg List.length htl; simp at this; exact this
    refine ⟨hlen, ?_⟩
    cases hk : nd.kind <;> simp [isContainerKind, nodeAbs, paraDefs, hk] at hcf hhd ⊢
    all_goals first | rfl | exact hhd.symm | exact ⟨_, _, _, rfl⟩ | exact ⟨_, rfl⟩

theorem closeAll_leafInv_eof (lines : List (List Char)) (bl : Bld)
    (hinv : LeafInv lines lines.length bl) (hcorr : stackAbs bl = absOf (stateBefore lines lines.length)) :
    LeavesAtFrom lines 0 bl.closeAll.out := by
  obtain ⟨hout, hst⟩ := hinv
  cases hst_eq : bl.stack with
  | nil => unfold Bld.closeAll; simp [hst_eq, hout]
  | cons nd ns =>
    rw [hst_eq] at hst
    obtain ⟨hrest, htop⟩ := hst
    by_cases hc : isContainerKind nd.kind = true
    · simp only [hc, ↓reduceIte] at htop
      exact closeAll_conts_leafInv lines bl hout (by rw [hst_eq]; exact ⟨hc, htop, hrest⟩)
    · have hcf : isContainerKind nd.kind = false := by cases h : isContainerKind nd.kind <;> simp_all
      simp only [hcf, Bool.false_eq_true, ↓reduceIte] at htop
      have hcm := (corr_leaf_match hcorr nd ns hst_eq hcf).2
      have hct := closeTop_leaf_leafInv lines lines.length bl nd ns hst_eq hout hrest htop
        (Or.inl rfl) (fun _ _ _ ⟨hlt, _⟩ => by omega) (fun _ _ _ _ => Or.inl rfl)
        (fun _ => Or.inl rfl) (fun _ _ => Or.inl rfl) hcm
      unfold Bld.closeAll
      simp only [hst_eq, reduceCtorEq, ↓reduceDIte]
      exact closeAll_conts_leafInv lines bl.closeTop hct.1 hct.2

private theorem apply_closes_conts (lines : List (List Char)) (ctx : Ctx) :
    ∀ (es : List Event) (bl : Bld), (∀ e ∈ es, e = .close) →
      LeavesAtFrom lines 0 bl.out → StackContsLeavesOK lines bl.stack →
      LeavesAtFrom lines 0 (bl.applyAll ctx es).out ∧
      StackContsLeavesOK lines (bl.applyAll ctx es).stack
  | [], bl, _, hout, hst => ⟨hout, hst⟩
  | e :: es, bl, hcl, hout, hst => by
    have he := hcl e List.mem_cons_self; subst he
    simp only [Bld.applyAll, List.foldl_cons, Bld.apply]
    cases hst_eq : bl.stack with
    | nil =>
      have hct : bl.closeTop = bl := by unfold Bld.closeTop; rw [hst_eq]
      rw [hct]
      exact apply_closes_conts lines ctx es bl (fun x hx => hcl x (List.mem_cons_of_mem _ hx)) hout hst
    | cons nd ns =>
      rw [hst_eq] at hst
      obtain ⟨hc, hch, hrest⟩ := hst
      have hct := closeTop_cont_leafInv lines bl nd ns hst_eq hout hrest hc hch
      exact apply_closes_conts lines ctx es bl.closeTop (fun x hx => hcl x (List.mem_cons_of_mem _ hx)) hct.1 hct.2

private theorem apply_pushes_conts (lines : List (List Char)) (ctx : Ctx) :
    ∀ (es : List Event) (bl : Bld), (∀ e ∈ es, isPush e = true) →
      LeavesAtFrom lines 0 bl.out → StackContsLeavesOK lines bl.stack →
      LeavesAtFrom lines 0 (bl.applyAll ctx es).out ∧
      StackContsLeavesOK lines (bl.applyAll ctx es).stack
  | [], bl, _, hout, hst => ⟨hout, hst⟩
  | e :: es, bl, hp, hout, hst => by
    have he := hp e List.mem_cons_self
    simp only [Bld.applyAll, List.foldl_cons]
    have hstep : LeavesAtFrom lines 0 (Bld.apply ctx bl e).out ∧
        StackContsLeavesOK lines (Bld.apply ctx bl e).stack := by
      cases e <;> simp [isPush] at he
      · exact ⟨hout, rfl, leavesAtFrom_nil _ _, hst⟩
      · exact ⟨hout, rfl, leavesAtFrom_nil _ _, hst⟩
      · exact ⟨hout, rfl, leavesAtFrom_nil _ _, hst⟩
    exact apply_pushes_conts lines ctx es (Bld.apply ctx bl e)
      (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hstep.1 hstep.2

private theorem stack_conts_of_leaf_none {st : State} {bl : Bld}
    (hcorr : stackAbs bl = absOf st) (hlf : st.leaf = .none)
    (hinv : LeafInv lines n bl) :
    LeavesAtFrom lines 0 bl.out ∧ StackContsLeavesOK lines bl.stack := by
  obtain ⟨hout, hst⟩ := hinv
  cases hst_eq : bl.stack with
  | nil => exact ⟨hout, trivial⟩
  | cons nd ns =>
    rw [hst_eq] at hst
    obtain ⟨hrest, htop⟩ := hst
    have hc : isContainerKind nd.kind = true := by
      cases hck : isContainerKind nd.kind with
      | true => rfl
      | false =>
        exfalso
        have hcm := (corr_leaf_match hcorr nd ns hst_eq hck).2
        cases hk : nd.kind <;> rw [hk] at hck hcm <;> simp [isContainerKind, hlf] at hck hcm
    simp only [hc, ↓reduceIte] at htop
    exact ⟨hout, hc, htop, hrest⟩

private theorem leafInv_of_conts_endLine (lines : List (List Char)) (n le : Nat) (bl : Bld)
    (hout : LeavesAtFrom lines 0 bl.out) (hst : StackContsLeavesOK lines bl.stack) :
    LeafInv lines n (bl.endLine le) := by
  refine ⟨hout, ?_⟩
  cases hst_eq : bl.stack with
  | nil => simp [Bld.endLine, hst_eq]
  | cons nd ns =>
    rw [hst_eq] at hst
    obtain ⟨hc, hch, hrest⟩ := hst
    simp only [Bld.endLine, hst_eq, List.map_cons, List.length_map, hc, ↓reduceIte]
    exact ⟨stackContsLeavesOK_endLine lines le ns hrest, hch⟩

private theorem topAt_eq_leafTop_of_len (st : State) (p : Nat) (hlen : st.containers.length = p) :
    topAt st p = leafTop st.leaf := by
  unfold topAt
  rw [List.drop_eq_nil_of_le (by omega)]
  simp [hlen]

private theorem stateAfter_eq_before_succ (lines : List (List Char)) (n : Nat) (hn : n < lines.length) :
    stateAfter lines n = stateBefore lines (n + 1) := by
  simp only [stateAfter, stateBefore, take_succ_of_lt lines n hn, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem stateBefore_eq_after_pred (lines : List (List Char)) (n : Nat) (hpos : 0 < n) (hn : n ≤ lines.length) :
    stateBefore lines n = stateAfter lines (n - 1) := by
  have h1 : n = (n - 1) + 1 := by omega
  conv => lhs; rw [h1]
  exact (stateAfter_eq_before_succ lines (n - 1) (by omega)).symm

private theorem lineText_length_le (s : List Char) : (lineText s).length ≤ s.length := by
  fun_induction lineText s with
  | case1 => simp
  | case2 => simp
  | case3 => simp
  | case4 => simp
  | case5 c r _ _ _ ih => simp; omega

private theorem lineStart_add_lt_lineEnd (lines : List (List Char)) (n p0 : Nat)
    (hn : n < lines.length) (hp0 : p0 < (textOf lines n).length) :
    lineStart lines n + p0 < lineEnd lines n := by
  have hle := lineEnd_eq lines n hn
  have hgd : lines.getD n [] = lines[n]?.getD [] := by simp [List.getD_eq_getElem?_getD]
  rw [hgd] at hle
  have htx : (textOf lines n).length ≤ (lines[n]?.getD []).length := lineText_length_le _
  omega

private theorem matchContainers_cur_eq_of_zero (b : List Char) (cs : List Container) (c : Cur) (m : Nat)
    (h : (matchContainers b cs c m).2 = m) : (matchContainers b cs c m).1 = c := by
  fun_induction matchContainers b cs c m with
  | case1 => rfl
  | case2 rest c m at_ hq c1 c2 ih => have := matchContainers_ge b rest c2 (m + 1); omega
  | case3 => rfl
  | case4 k rest c m ih => have := matchContainers_ge b rest c (m + 1); omega
  | case5 => rfl
  | case6 w e rest c m h1 h2 ih => have := matchContainers_ge b rest (advCols b w c) (m + 1); omega
  | case7 w e rest c m h1 h2 h3 ih => have := matchContainers_ge b rest (toNonspace b c) (m + 1); omega
  | case8 => rfl

private theorem makeRoom_containers_nil_implies (l : Line) (item : Option ListKind) (hlok : LOK l) (hu : l.unmatched = true)
    (hnil : (l.makeRoom item).state.containers = []) :
    l.matched = 0 ∨ (l.matched = 1 ∧ ∃ k, l.state.containers.head? = some (.list k)) := by
  have hlen : (l.makeRoom item).state.containers.length = 0 := by rw [hnil]; rfl
  unfold Line.makeRoom Line.closeUnmatched at hlen
  dsimp only at hlen
  rw [length_setLastEmptyFalse] at hlen
  simp only [hu, ↓reduceIte] at hlen
  have hml : l.matched ≤ l.state.containers.length := hlok.1 hu
  cases hgl : (l.state.containers.take l.matched).getLast? with
  | none =>
    rw [hgl] at hlen; dsimp only at hlen; simp only [List.length_take] at hlen; left; omega
  | some x =>
    rw [hgl] at hlen
    cases x with
    | list k =>
      by_cases hne : (some k != item) = true
      · simp only [hne, ↓reduceIte, List.length_dropLast, List.length_take] at hlen
        by_cases hm0 : l.matched = 0
        · exact Or.inl hm0
        · right
          have hm1 : l.matched = 1 := by omega
          refine ⟨hm1, k, ?_⟩
          cases hcs : l.state.containers with
          | nil => rw [hcs] at hml; simp at hml; omega
          | cons c0 rest =>
            rw [hcs, hm1] at hgl; simp at hgl; subst hgl; rfl
      · simp only [hne, Bool.false_eq_true, ↓reduceIte, List.length_take] at hlen; left; omega
    | _ => simp only [List.length_take] at hlen; left; omega

private theorem openBlocks_containers_nil_implies (b : List Char) (lc : Bool) (l : Line) (c : Cur) (ml pt : Bool)
    (hlok : LOK l) (hu : l.unmatched = true)
    (hnil : (openBlocks b lc l c ml pt false).1.containers = []) :
    l.matched = 0 ∨ (l.matched = 1 ∧ ∃ k, l.state.containers.head? = some (.list k)) := by
  have hfin :
      (if (!false && lc && !((nonspace b c).1 == b.length)) = true then
        ((l.setLeaf (l.state.leaf.feed (b.drop (nonspace b c).1))).state, [.paraLine (nonspace b c).1 b.length])
      else if (pt && !((nonspace b c).1 == b.length)) = true then
        ((l.setLeaf (l.state.leaf.feed (b.drop (nonspace b c).1))).state, [.paraLine (nonspace b c).1 b.length])
      else if ((nonspace b c).1 == b.length) = true then (l.closeUnmatched.state, l.closeEvents)
      else (((l.closeUnmatched.makeRoom none).setLeaf (.para (Defs.start.feed (b.drop (nonspace b c).1)))).state,
        l.closeEvents ++ l.closeUnmatched.roomEvents none ++ [.para (nonspace b c).1 b.length])).1.containers = [] →
      l.matched = 0 ∨ (l.matched = 1 ∧ ∃ k, l.state.containers.head? = some (.list k)) := by
    intro hr
    have hml : l.matched ≤ l.state.containers.length := hlok.1 hu
    split at hr
    · simp only [Line.setLeaf] at hr; rw [hr] at hml; simp at hml; exact Or.inl (by omega)
    · split at hr
      · simp only [Line.setLeaf] at hr; rw [hr] at hml; simp at hml; exact Or.inl (by omega)
      · split at hr
        · simp only [Line.closeUnmatched, hu, ↓reduceIte] at hr
          have := congrArg List.length hr; simp only [List.length_take, List.length_nil] at this
          exact Or.inl (by omega)
        · simp only [Line.setLeaf] at hr
          have hmr_eq : (l.closeUnmatched.makeRoom none).state.containers = (l.makeRoom none).state.containers := by
            unfold Line.makeRoom Line.closeUnmatched; dsimp only; simp [hu]
          rw [hmr_eq] at hr
          exact makeRoom_containers_nil_implies l none hlok hu hr
  unfold openBlocks at hnil; dsimp only at hnil
  by_cases h4 : 4 ≤ indentOf b c
  · simp only [h4, ↓reduceIte] at hnil
    cases hind : (!ml && !((nonspace b c).1 == b.length)) with
    | true =>
      simp only [hind, ↓reduceIte, Line.setLeaf] at hnil
      exact makeRoom_containers_nil_implies l none hlok hu hnil
    | false =>
      simp only [hind, Bool.false_eq_true, ↓reduceIte] at hnil; exact hfin hnil
  · simp only [h4, ↓reduceIte] at hnil
    by_cases hq : (b.drop (nonspace b c).1).head? = some '>'
    · exfalso
      simp only [hq, ↓reduceDIte] at hnil
      have hne := openBlocks_op_containers_ne_nil b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false
        (lok_push _ .quote (lok_makeRoom l none hlok) (makeRoom_unmatched l none))
        (makeRoom_unmatched l none) (by simp [Line.push, LastQI]) (by simp [Line.push])
      exact hne hnil
    · simp only [hq, ↓reduceDIte] at hnil
      cases hatx : atx b (nonspace b c).1 with
      | some v => rcases v with ⟨lv, s0, e0⟩; simp only [hatx] at hnil; exact makeRoom_containers_nil_implies l none hlok hu hnil
      | none =>
        simp only [hatx] at hnil
        cases hof : openFence b (nonspace b c).1 with
        | some v => rcases v with ⟨ch, n0, info⟩; simp only [hof, Line.setLeaf] at hnil; exact makeRoom_containers_nil_implies l none hlok hu hnil
        | none =>
          simp only [hof] at hnil
          cases hmo : mathOpen b (nonspace b c).1 with
          | some mk => cases mk <;> simp only [hmo, Line.setLeaf] at hnil <;> exact makeRoom_containers_nil_implies l none hlok hu hnil
          | none =>
            simp only [hmo] at hnil
            cases hht : htmlStartAt b (nonspace b c).1 (!ml) with
            | some h =>
              simp only [hht] at hnil
              split at hnil <;> simp only [Line.setLeaf] at hnil <;> exact makeRoom_containers_nil_implies l none hlok hu hnil
            | none =>
              simp only [hht] at hnil
              cases hse : (pt && isSetext (b.drop (nonspace b c).1) && l.state.leaf.hasText) with
              | true =>
                simp only [hse, ↓reduceIte, Line.setLeaf] at hnil
                have hml := hlok.1 hu; rw [hnil] at hml; simp at hml; exact Or.inl (by omega)
              | false =>
                simp only [hse, Bool.false_eq_true, ↓reduceIte] at hnil
                cases hth : isThematic (b.drop (nonspace b c).1) with
                | true =>
                  simp only [hth, ↓reduceIte] at hnil; exact makeRoom_containers_nil_implies l none hlok hu hnil
                | false =>
                  simp only [hth, Bool.false_eq_true, ↓reduceIte] at hnil
                  split at hnil
                  · exfalso
                    rename_i m _
                    let l' := l.makeRoom (some m.kind)
                    let fresh := l'.state.containers.getLast? != some (.list m.kind)
                    let l'' := if fresh then l'.push (.list m.kind) else l'
                    have hlm_ok := lok_makeRoom l (some m.kind) hlok
                    have hlm_u : l'.unmatched = false := makeRoom_unmatched l (some m.kind)
                    have hlm2 : LOK l'' ∧ l''.unmatched = false := by
                      dsimp only [l'']; split
                      · exact ⟨lok_push l' (.list m.kind) hlm_ok hlm_u, hlm_u⟩
                      · exact ⟨hlm_ok, hlm_u⟩
                    have hne := openBlocks_op_containers_ne_nil b lc (l''.push (.item m.width true)) m.cur false false
                      (lok_push l'' (.item m.width true) hlm2.1 hlm2.2) hlm2.2 (by simp [Line.push, LastQI]) (by simp [Line.push])
                    exact hne hnil
                  · exact hfin hnil

theorem cursor_zero_of_containers_nil (st : State) (b : List Char)
    (hcs : (advance st b).1.containers = []) :
    (matchContainers b st.containers ⟨0, 0, false⟩ 0).1 = ⟨0, 0, false⟩ := by
  have hmc_le := matchContainers_le b st.containers ⟨0, 0, false⟩ 0
  simp only [Nat.zero_add] at hmc_le
  unfold advance at hcs; dsimp only at hcs
  generalize hmc : matchContainers b st.containers ⟨0, 0, false⟩ 0 = mc at hmc_le hcs ⊢
  obtain ⟨c, matched⟩ := mc
  dsimp only at hmc_le hcs ⊢
  cases hc_step : (if (matched == st.containers.length) = true then leafStep b st c else Sum.inr st) with
  | inl o =>
    rw [hc_step] at hcs
    cases o with
    | none =>
      dsimp only at hcs
      rw [hcs] at hmc; simp [matchContainers] at hmc; exact hmc.1.symm
    | some st' =>
      dsimp only at hcs
      have hst'_cs : st'.containers = st.containers := by
        split at hc_step
        · unfold leafStep at hc_step
          cases hlf : st.leaf <;> simp only [hlf] at hc_step
          all_goals try split at hc_step
          all_goals try split at hc_step
          all_goals simp at hc_step
          all_goals (try rw [← hc_step])
        · simp at hc_step
      rw [hst'_cs] at hcs
      rw [hcs] at hmc; simp [matchContainers] at hmc; exact hmc.1.symm
  | inr st1 =>
    rw [hc_step] at hcs; dsimp only at hcs
    have hst1_cs : st1.containers = st.containers := by
      split at hc_step
      · unfold leafStep at hc_step
        cases hlf : st.leaf <;> simp only [hlf] at hc_step
        all_goals try split at hc_step
        all_goals try split at hc_step
        all_goals simp at hc_step
        all_goals (try rw [← hc_step])
      · simp at hc_step; rw [← hc_step]
    have hres := openBlocks_containers_nil_implies b _ ⟨st1, matched, true⟩ c _ _
      ⟨fun _ => by rw [hst1_cs]; exact hmc_le, fun h => by simp at h⟩ rfl hcs
    rcases hres with hm0 | ⟨hm1, k, hhd⟩
    · have := matchContainers_cur_eq_of_zero b st.containers ⟨0, 0, false⟩ 0 (by rw [hmc]; exact hm0)
      rwa [hmc] at this
    · rw [hst1_cs] at hhd
      cases hst_cs : st.containers with
      | nil => rw [hst_cs] at hhd; simp at hhd
      | cons ct rest =>
        rw [hst_cs] at hhd hmc; simp at hhd; subst hhd
        have hmc' : matchContainers b rest ⟨0, 0, false⟩ 1 = (c, matched) := hmc
        have := matchContainers_cur_eq_of_zero b rest ⟨0, 0, false⟩ 1 (by rw [hmc']; exact hm1)
        rwa [hmc'] at this

private theorem apply_leafOpen_leafInv (lines : List (List Char)) (n : Nat) (hn : n < lines.length)
    (bl : Bld) (closes pushes leafEvs : List Event)
    (hout : LeavesAtFrom lines 0 bl.out) (hst : StackContsLeavesOK lines bl.stack)
    (hlen : bl.stack.length = (stateAfter lines n).containers.length)
    (heq : eventsAt lines n = closes ++ pushes ++ leafEvs)
    (hcl : ∀ e ∈ closes, e = .close) (hp : ∀ e ∈ pushes, isPush e = true)
    (hlo : LeafOpen (textOf lines n) leafEvs)
    (hinfo : OpenLeafInfo (textOf lines n) (matchContainers (textOf lines n) (stateBefore lines n).containers ⟨0, 0, false⟩ 0).1
      (stateAfter lines n, eventsAt lines n))
    (hprev_leaf : ∀ x : Leaf, x ≠ .none → (stateAfter lines n).leaf = x →
      n = 0 ∨ kept lines n < (stateAfter lines n).containers.length ∨
      topAt (stateAfter lines (n - 1)) (stateAfter lines n).containers.length ≠ leafTop x) :
    LeafInv lines (n + 1) ((bl.applyAll ⟨lineStart lines n, lineEnd lines n, textOf lines n⟩ leafEvs).endLine (lineEnd lines n)) := by
  let ctx : Ctx := ⟨lineStart lines n, lineEnd lines n, textOf lines n⟩
  have hinfo3 := hinfo.2.2 closes pushes leafEvs heq hcl hp hlo
  let p := (stateAfter lines n).containers.length
  have hlen_p : bl.stack.length = p := hlen
  have hcur0 : (stateAfter lines n).containers = [] →
      (matchContainers (textOf lines n) (stateBefore lines n).containers ⟨0, 0, false⟩ 0).1 = ⟨0, 0, false⟩ :=
    fun hcs0 => cursor_zero_of_containers_nil (stateBefore lines n) (textOf lines n)
      (by
        unfold stateAfter at hcs0
        rw [take_succ_of_lt lines n hn, List.foldl_append, List.foldl_cons, List.foldl_nil] at hcs0
        exact hcs0)
  cases hlo with
  | nil =>
    exact leafInv_of_conts_endLine lines (n + 1) (lineEnd lines n) bl hout hst
  | atx p0 lv s e hp0 =>
    obtain ⟨hisatx, hrun, _, hatx0⟩ := hinfo3.2.2.2.2.2.1 p0 lv s e rfl
    have hlt := lineStart_add_lt_lineEnd lines n p0 hn hp0
    have ha := attach_cont_leafInv lines bl (.mk (.heading lv) (ctx.ls + p0) ctx.le []) ctx.ls
      hout hst (leavesAtFrom_nil _ _) ⟨?_, ?_⟩
    · exact leafInv_of_conts_endLine lines (n + 1) (lineEnd lines n) _ ha.1 ha.2
    · intro hnil _
      have hlen0 : p = 0 := by rw [← hlen_p, hnil]; rfl
      have hcs0 : (stateAfter lines n).containers = [] := List.eq_nil_of_length_eq_zero hlen0
      exact ⟨fun h => by simp at h, fun _ => ⟨n, hn, n, hn, Nat.le_refl _, rfl, rfl, Or.inl ⟨rfl, hatx0 hcs0 (hcur0 hcs0)⟩⟩⟩
    · intro hpos _
      refine ⟨fun _ => ⟨n, hn, n, hn, Nat.le_refl _, Nat.le_add_right _ _, hlt, rfl, Or.inl ⟨rfl, ?_, ?_⟩⟩,
        fun h0 => by omega⟩
      · simpa [ctx, Tree.start, Nat.add_sub_cancel_left] using hisatx
      · simpa [ctx, Tree.start, Nat.add_sub_cancel_left] using hrun
  | rule p0 hp0 =>
    obtain ⟨hth, _, hth0⟩ := hinfo3.2.2.2.2.2.2.1 p0 rfl
    have hlt := lineStart_add_lt_lineEnd lines n p0 hn hp0
    have ha := attach_cont_leafInv lines bl (.mk .rule (ctx.ls + p0) ctx.le []) ctx.ls
      hout hst (leavesAtFrom_nil _ _) ⟨?_, ?_⟩
    · exact leafInv_of_conts_endLine lines (n + 1) (lineEnd lines n) _ ha.1 ha.2
    · intro hnil _
      have hlen0 : p = 0 := by rw [← hlen_p, hnil]; rfl
      have hcs0 : (stateAfter lines n).containers = [] := List.eq_nil_of_length_eq_zero hlen0
      exact ⟨fun h => by simp at h, fun _ => ⟨n, hn, n, hn, Nat.le_refl _, rfl, rfl, rfl, hth0 hcs0 (hcur0 hcs0)⟩⟩
    · intro hpos _
      refine ⟨fun _ => ⟨n, hn, n, hn, Nat.le_refl _, Nat.le_add_right _ _, hlt, rfl, rfl, ?_⟩,
        fun h0 => by omega⟩
      simpa [ctx, Tree.start, Nat.add_sub_cancel_left] using hth
  | mathClosed p0 p2 q lo e hp0 =>
    obtain ⟨hmc, _, hmc0⟩ := hinfo3.2.2.2.2.2.2.2.1 p0 p2 q lo e rfl
    have hlt := lineStart_add_lt_lineEnd lines n p0 hn hp0
    have hstep_eq : bl.applyAll ctx [.math p0, .mathLine p2 q lo, .mathEnd e] =
        bl.attach (.mk (.math true) (ctx.ls + p0) ctx.le [] [⟨ctx.ls + p2, ctx.ls + max p2 q, lo⟩]) ctx.ls := by
      simp [Bld.applyAll, Bld.apply, Bld.push, Bld.mapTop, mathLine, closeMath, Bld.closeLine, Bld.closeTop]
    rw [hstep_eq]
    have ha := attach_cont_leafInv lines bl
      (.mk (.math true) (ctx.ls + p0) ctx.le [] [⟨ctx.ls + p2, ctx.ls + max p2 q, lo⟩]) ctx.ls
      hout hst (leavesAtFrom_nil _ _) ⟨?_, ?_⟩
    · exact leafInv_of_conts_endLine lines (n + 1) (lineEnd lines n) _ ha.1 ha.2
    · intro hnil _
      have hlen0 : p = 0 := by rw [← hlen_p, hnil]; rfl
      have hcs0 : (stateAfter lines n).containers = [] := List.eq_nil_of_length_eq_zero hlen0
      exact ⟨fun h => by simp at h, fun _ => ⟨n, hn, n, hn, Nat.le_refl _, rfl, rfl, Or.inl ⟨rfl, hmc0 hcs0 (hcur0 hcs0), rfl⟩⟩⟩
    · intro hpos _
      refine ⟨fun _ => ⟨n, hn, n, hn, Nat.le_refl _, Nat.le_add_right _ _, hlt, rfl, Or.inl ⟨rfl, ?_, rfl⟩⟩,
        fun h0 => by omega⟩
      simpa [ctx, Tree.start, Nat.add_sub_cancel_left] using hmc
  | htmlClosed p0 hp0 =>
    obtain ⟨hh1, _, hh10⟩ := hinfo3.2.2.2.2.2.2.2.2 p0 rfl
    have hlt := lineStart_add_lt_lineEnd lines n p0 hn hp0
    have hstep_eq : bl.applyAll ctx [.html p0, .htmlEnd] =
        bl.attach (.mk .html (ctx.ls + p0) ctx.le []) ctx.ls := by
      simp [Bld.applyAll, Bld.apply, Bld.push, Bld.closeLine, Bld.mapTop, Bld.closeTop]
    rw [hstep_eq]
    have ha := attach_cont_leafInv lines bl (.mk .html (ctx.ls + p0) ctx.le []) ctx.ls
      hout hst (leavesAtFrom_nil _ _) ⟨?_, ?_⟩
    · exact leafInv_of_conts_endLine lines (n + 1) (lineEnd lines n) _ ha.1 ha.2
    · intro hnil _
      have hlen0 : p = 0 := by rw [← hlen_p, hnil]; rfl
      have hcs0 : (stateAfter lines n).containers = [] := List.eq_nil_of_length_eq_zero hlen0
      exact ⟨fun h => by simp at h, fun _ => ⟨n, hn, n, hn, Nat.le_refl _, rfl, rfl, Or.inl ⟨rfl, hh10 hcs0 (hcur0 hcs0)⟩⟩⟩
    · intro hpos _
      refine ⟨fun _ => ⟨n, hn, n, hn, Nat.le_refl _, Nat.le_add_right _ _, hlt, rfl, Or.inl ⟨rfl, ?_⟩⟩,
        fun h0 => by omega⟩
      simpa [ctx, Tree.start, Nat.add_sub_cancel_left] using hh1
  | para p0 q0 hp0 =>
    obtain ⟨hq0, hisp, hrest0⟩ := hinfo3.1 p0 q0 rfl
    have hlt := lineStart_add_lt_lineEnd lines n p0 hn hp0
    cases hlf_eq : (stateAfter lines n).leaf with
    | para d =>
      have htop : topAt (stateAfter lines n) p = .para := by
        rw [topAt_eq_leafTop_of_len _ p rfl, hlf_eq]; rfl
      have hrap := runAtPrefix_start hn htop (hprev_leaf (.para d) (by simp) hlf_eq)
      have hfind : ((eventsAt lines n).findSome? (paraSlice (textOf lines n))).getD [] =
          ((textOf lines n).drop p0).take (q0 - p0) := by
        rw [heq, List.append_assoc, paraSlice_findSome_append_none _ _ _ (paraSlice_close_none _ _ hcl),
          paraSlice_findSome_append_none _ _ _ (paraSlice_isPush_none _ _ hp)]
        simp [paraSlice]
      have hpt_at := (paraTextsAt_singleton lines n _ hfind).symm
      simp only [Bld.applyAll, List.foldl_cons, List.foldl_nil, Bld.apply, Bld.push, Bld.endLine,
        List.map_cons, LeafInv, isContainerKind, Bool.false_eq_true, ↓reduceIte, List.length_map, hlen_p]
      refine ⟨hout, stackContsLeavesOK_endLine lines (lineEnd lines n) bl.stack hst, rfl,
        n, by omega, by simpa using hrap, rfl, by simp, ?_, ?_, ?_⟩
      · intro i hi
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simp [hlt]
      · simpa [ctx] using hpt_at
      · intro hp0_zero
        have hcs0 : (stateAfter lines n).containers = [] := List.eq_nil_of_length_eq_zero hp0_zero
        simpa [ctx, paraTexts_singleton] using hrest0 hcs0 (hcur0 hcs0)
    | _ => rw [hlf_eq] at hisp; simp [Leaf.isPara] at hisp
  | fence p0 info hp0 =>
    obtain ⟨ch, fl, ind, hlf_eq⟩ := hinfo3.2.2.1 p0 info rfl
    have hlt := lineStart_add_lt_lineEnd lines n p0 hn hp0
    have htop : topAt (stateAfter lines n) p = .fence := by
      rw [topAt_eq_leafTop_of_len _ p rfl, hlf_eq]; rfl
    have hrap := runAtPrefix_start hn htop (hprev_leaf (.fence ch fl ind) (by simp) hlf_eq)
    simp only [Bld.applyAll, List.foldl_cons, List.foldl_nil, Bld.apply, Bld.push, Bld.endLine,
      List.map_cons, LeafInv, isContainerKind, Bool.false_eq_true, ↓reduceIte, List.length_map, hlen_p]
    exact ⟨hout, stackContsLeavesOK_endLine lines (lineEnd lines n) bl.stack hst, rfl,
      n, by omega, by simpa using hrap, rfl, Nat.le_add_right _ _, hlt, rfl⟩
  | mathOpen p0 p2 q lo hp0 =>
    have hlf_eq := hinfo3.2.2.2.1 p0 p2 q lo rfl
    have hlt := lineStart_add_lt_lineEnd lines n p0 hn hp0
    have htop : topAt (stateAfter lines n) p = .math := by
      rw [topAt_eq_leafTop_of_len _ p rfl, hlf_eq]; rfl
    have hrap := runAtPrefix_start hn htop (hprev_leaf .math (by simp) hlf_eq)
    simp only [Bld.applyAll, List.foldl_cons, List.foldl_nil, Bld.apply, Bld.push, Bld.mapTop, mathLine,
      Bld.endLine, List.map_cons, LeafInv, isContainerKind, Bool.false_eq_true, ↓reduceIte, List.length_map, hlen_p]
    exact ⟨hout, stackContsLeavesOK_endLine lines (lineEnd lines n) bl.stack hst, rfl,
      rfl, n, by omega, by simpa using hrap, rfl, Nat.le_add_right _ _, hlt, rfl⟩
  | htmlOpen p0 hp0 =>
    obtain ⟨h, hlf_eq⟩ := hinfo3.2.2.2.2.1 p0 rfl
    have hlt := lineStart_add_lt_lineEnd lines n p0 hn hp0
    have htop : topAt (stateAfter lines n) p = .html := by
      rw [topAt_eq_leafTop_of_len _ p rfl, hlf_eq]; rfl
    have hrap := runAtPrefix_start hn htop (hprev_leaf (.html h) (by simp) hlf_eq)
    simp only [Bld.applyAll, List.foldl_cons, List.foldl_nil, Bld.apply, Bld.push, Bld.endLine,
      List.map_cons, LeafInv, isContainerKind, Bool.false_eq_true, ↓reduceIte, List.length_map, hlen_p]
    exact ⟨hout, stackContsLeavesOK_endLine lines (lineEnd lines n) bl.stack hst, rfl,
      n, by omega, by simpa using hrap, rfl, Nat.le_add_right _ _, hlt, rfl⟩
  | indented p0 q0 lo hp0 =>
    obtain ⟨hlf_eq, hnb_c⟩ := hinfo3.2.1 p0 q0 lo rfl
    have hlt := lineStart_add_lt_lineEnd lines n p0 hn hp0
    have htop : topAt (stateAfter lines n) p = .indented := by
      rw [topAt_eq_leafTop_of_len _ p rfl, hlf_eq]; rfl
    have hrap := runAtPrefix_start hn htop (hprev_leaf .indented (by simp) hlf_eq)
    have hct_n : contentAt lines p n = true := by
      unfold contentAt; dsimp only
      cases hr2 : ((matchContainers (textOf lines n) ((stateBefore lines n).containers.take p) ⟨0, 0, false⟩ 0).2 == p) with
      | false => simp
      | true =>
        have hr2_eq : (matchContainers (textOf lines n) ((stateBefore lines n).containers.take p) ⟨0, 0, false⟩ 0).2 = p := by
          simpa [beq_iff_eq] using hr2
        have hbl_f := blankAt_prefix_false (textOf lines n) (stateBefore lines n).containers p hnb_c hr2_eq
        simp [hbl_f]
    simp only [Bld.applyAll, List.foldl_cons, List.foldl_nil, Bld.apply, Bld.push, Bld.endLine,
      List.map_cons, LeafInv, isContainerKind, Bool.false_eq_true, ↓reduceIte, List.length_map, hlen_p]
    exact ⟨hout, stackContsLeavesOK_endLine lines (lineEnd lines n) bl.stack hst, rfl,
      n, by omega, n, by omega, Nat.le_refl _, by simpa using hrap, rfl, Nat.le_add_right _ _, hlt,
      rfl, hct_n, fun j hj hnj => by omega⟩

private theorem advance_openLeafInfo (st : State) (b : List Char) :
    OpenLeafInfo b (matchContainers b st.containers ⟨0, 0, false⟩ 0).1 (advance st b) := by
  have hmc_le := matchContainers_le b st.containers ⟨0, 0, false⟩ 0
  have hmc_pt := pt_matchContainers b st.containers ⟨0, 0, false⟩ 0 ⟨by simp, Nat.zero_le _⟩
  simp only [Nat.zero_add] at hmc_le
  unfold advance; dsimp only
  generalize hmc : matchContainers b st.containers ⟨0, 0, false⟩ 0 = mc at hmc_le hmc_pt ⊢
  obtain ⟨c, matched⟩ := mc
  dsimp only at hmc_le hmc_pt ⊢
  cases hc_step : (if (matched == st.containers.length) = true then leafStep b st c else Sum.inr st) with
  | inl o =>
    have hall : (matched == st.containers.length) = true := by
      cases h : (matched == st.containers.length) with
      | true => rfl
      | false => rw [h] at hc_step; simp at hc_step
    have hst_res : (match (Sum.inl o : Option State ⊕ State) with
      | .inl (some st') => (st', if (matched == st.containers.length) = true then leafEvents b st c else [])
      | .inl none => (st, if (matched == st.containers.length) = true then leafEvents b st c else [])
      | .inr _ => (st, [])).2 = leafEvents b st c := by
      cases o <;> simp [hall]
    have hle_ne : ∀ (p0 q0 : Nat), leafEvents b st c ≠ [.paraLine p0 q0] := by
      intro p0 q0 h; unfold leafEvents at h
      cases hlf : st.leaf <;> simp only [hlf] at h
      all_goals try split at h
      all_goals try split at h
      all_goals simp at h
    have hle_nse : ∀ (lv : Nat), leafEvents b st c ≠ [.setext lv] := by
      intro lv h; unfold leafEvents at h
      cases hlf : st.leaf <;> simp only [hlf] at h
      all_goals try split at h
      all_goals try split at h
      all_goals simp at h
    have hle_nlo : ∀ closes pushes leafEvs,
        leafEvents b st c = closes ++ pushes ++ leafEvs →
        (∀ e ∈ closes, e = .close) → (∀ e ∈ pushes, isPush e = true) → LeafOpen b leafEvs →
        leafEvs = [] := by
      intro closes pushes leafEvs heq hcl hp hlo
      have hbad : ∀ e ∈ leafEvs, e ≠ .close ∧ isPush e = false := leafOpen_no_cl_push hlo
      cases hlo with
      | nil => rfl
      | _ =>
        exfalso
        have hmem : ∀ x, x ∈ _ → x ∈ leafEvents b st c := fun x hx => by
          rw [heq]; exact List.mem_append_right _ hx
        unfold leafEvents at hmem
        cases hlf : st.leaf <;> simp only [hlf] at hmem
        all_goals try split at hmem
        all_goals try split at hmem
        all_goals first
          | (have := hmem _ List.mem_cons_self; simp at this)
          | (simp only [hall, ↓reduceIte, leafStep, hlf] at hc_step; simp at hc_step)
    cases o with
    | none =>
      simp only [hall, ↓reduceIte]
      refine ⟨fun p0 q0 h => absurd h (hle_ne p0 q0), fun lv h => absurd h (hle_nse lv),
        fun closes pushes leafEvs heq hcl hp hlo => ?_⟩
      have hnil := hle_nlo closes pushes leafEvs heq hcl hp hlo
      subst hnil
      exact ⟨by intros _ _ h; simp at h, by intros _ _ _ h; simp at h, by intros _ _ h; simp at h,
        by intros _ _ _ _ h; simp at h, by intros _ h; simp at h, by intros _ _ _ _ h; simp at h,
        by intros _ h; simp at h, by intros _ _ _ _ _ h; simp at h, by intros _ h; simp at h⟩
    | some st' =>
      simp only [hall, ↓reduceIte]
      refine ⟨fun p0 q0 h => absurd h (hle_ne p0 q0), fun lv h => absurd h (hle_nse lv),
        fun closes pushes leafEvs heq hcl hp hlo => ?_⟩
      have hnil := hle_nlo closes pushes leafEvs heq hcl hp hlo
      subst hnil
      exact ⟨by intros _ _ h; simp at h, by intros _ _ _ h; simp at h, by intros _ _ h; simp at h,
        by intros _ _ _ _ h; simp at h, by intros _ h; simp at h, by intros _ _ _ _ h; simp at h,
        by intros _ h; simp at h, by intros _ _ _ _ _ h; simp at h, by intros _ h; simp at h⟩
  | inr st1 =>
    dsimp only
    have hst1_cs : st1.containers = st.containers := by
      split at hc_step
      · unfold leafStep at hc_step
        cases hlf : st.leaf <;> simp only [hlf] at hc_step
        all_goals try split at hc_step
        all_goals try split at hc_step
        all_goals simp at hc_step
        all_goals (try rw [← hc_step])
      · simp at hc_step; rw [← hc_step]
    have hpre_cl : ∀ e ∈ (if (matched == st.containers.length) = true then leafEvents b st c else []), e = .close := by
      intro e he
      split at he
      · rename_i hall
        rw [hall] at hc_step; simp only [↓reduceIte] at hc_step
        unfold leafStep at hc_step; unfold leafEvents at he
        cases hlf : st.leaf with
        | none => rw [hlf] at he; simp at he
        | fence _ _ _ => rw [hlf] at hc_step; dsimp only at hc_step; split at hc_step <;> simp at hc_step
        | math => rw [hlf] at hc_step; dsimp only at hc_step; split at hc_step <;> simp at hc_step
        | html h =>
          rw [hlf] at hc_step he
          by_cases h1 : (h.endsAtBlank && blankAt b c) = true
          · simp only [h1, ↓reduceIte, List.mem_singleton] at he; exact he
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hc_step; split at hc_step <;> simp at hc_step
        | indented =>
          rw [hlf] at hc_step he
          by_cases h1 : (4 ≤ indentOf b c || blankAt b c) = true
          · simp only [h1, ↓reduceIte] at hc_step; simp at hc_step
          · have h4f : ¬ 4 ≤ indentOf b c := by intro h4; rw [show (4 ≤ indentOf b c || blankAt b c) = true by simp [h4]] at h1; exact h1 rfl
            have hblf : blankAt b c = false := by cases hb : blankAt b c; rfl; simp [hb] at h1
            simp only [h4f, hblf, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at he; exact he
        | para d =>
          rw [hlf] at hc_step he
          by_cases h1 : blankAt b c = true
          · simp only [h1, ↓reduceIte, List.mem_singleton] at he; exact he
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at he; simp at he
      · simp at he
    have hob := openBlocks_leaf_info b (!matched == st.containers.length && st1.leaf.isPara)
      ⟨st1, matched, true⟩ c st1.leaf.isPara (matched == st.containers.length && st1.leaf.isPara) false hmc_pt
      ⟨fun _ => by rw [hst1_cs]; exact hmc_le, fun h => by simp at h⟩ (fun h => by simp at h)
    generalize hpre : (if (matched == st.containers.length) = true then leafEvents b st c else []) = pre at hpre_cl ⊢
    cases pre with
    | nil => simpa using hob
    | cons x xs =>
      have hxe := hpre_cl x List.mem_cons_self; subst hxe
      refine ⟨fun p0 q0 h => by simp at h, fun lv h => by simp at h,
        fun closes pushes leafEvs heq hcl hp hlo => ?_⟩
      cases closes with
      | nil =>
        have hno : ∀ e ∈ pushes ++ leafEvs, e ≠ .close := fun e he => by
          rcases List.mem_append.mp he with h | h
          · intro h0; have := hp e h; rw [h0] at this; simp [isPush] at this
          · exact (leafOpen_no_cl_push hlo e h).1
        simp only [List.nil_append, List.cons_append] at heq
        exact absurd rfl (hno .close (by rw [← heq]; exact List.mem_cons_self))
      | cons y ys =>
        have hye := hcl y List.mem_cons_self; subst hye
        have heq' : (openBlocks b (!matched == st.containers.length && st1.leaf.isPara)
            ⟨st1, matched, true⟩ c st1.leaf.isPara (matched == st.containers.length && st1.leaf.isPara) false).2 =
            (ys.drop xs.length) ++ pushes ++ leafEvs := by
          have h1 : xs ++ (openBlocks b (!matched == st.containers.length && st1.leaf.isPara)
              ⟨st1, matched, true⟩ c st1.leaf.isPara (matched == st.containers.length && st1.leaf.isPara) false).2 =
              ys ++ (pushes ++ leafEvs) := by
            simp only [List.cons_append, List.cons.injEq, List.append_assoc] at heq; exact heq.2
          have hxs_le : xs.length ≤ ys.length := by
            by_cases hle : xs.length ≤ ys.length
            · exact hle
            · exfalso
              have hlt : ys.length < xs.length := by omega
              have hmem : (xs ++ (openBlocks b (!matched == st.containers.length && st1.leaf.isPara)
                  ⟨st1, matched, true⟩ c st1.leaf.isPara (matched == st.containers.length && st1.leaf.isPara) false).2)[ys.length]? = some .close := by
                rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
                exact congrArg some (hpre_cl _ (List.mem_cons_of_mem _ (List.getElem_mem hlt)))
              rw [h1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hmem
              cases hpl : pushes ++ leafEvs with
              | nil => rw [hpl] at hmem; simp at hmem
              | cons z zs =>
                rw [hpl] at hmem; simp at hmem
                have hz : z ∈ pushes ++ leafEvs := by rw [hpl]; exact List.mem_cons_self
                rcases List.mem_append.mp hz with hz1 | hz2
                · have := hp z hz1; rw [hmem] at this; simp [isPush] at this
                · exact (leafOpen_no_cl_push hlo z hz2).1 hmem
          have hdrop := congrArg (List.drop xs.length) h1
          rw [List.drop_left, List.drop_append_of_le_length hxs_le] at hdrop
          simpa [List.append_assoc] using hdrop
        exact hob.2.2 (ys.drop xs.length) pushes leafEvs heq'
          (fun e he => hcl e (List.mem_cons_of_mem _ (List.mem_of_mem_drop he))) hp hlo

private theorem openBlocks_not_leafOnly_ev (b : List Char) (lc : Bool) (l : Line) (c : Cur)
    (ml pt : Bool) (hpt : PT b c) (hlok : LOK l)
    (e : Event) (hne_cl : e ≠ .close) (hne_ps : isPush e = false)
    (hne_pl : ∀ p q, e ≠ .paraLine p q) (hne_se : ∀ lv, e ≠ .setext lv)
    (hne_lo : ∀ lo, LeafOpen b lo → lo.head? ≠ some e) :
    ∀ pre, (∀ x ∈ pre, x = .close) → ∀ rest, pre ++ (openBlocks b lc l c ml pt false).2 ≠ e :: rest := by
  intro pre hpre rest heq
  cases pre with
  | cons x xs =>
    have := hpre x List.mem_cons_self; subst this
    simp only [List.cons_append, List.cons.injEq] at heq
    exact hne_cl heq.1.symm
  | nil =>
    simp only [List.nil_append] at heq
    have hsp := openBlocks_split b lc l c ml pt false hpt hlok (fun h => by simp at h)
    rcases hsp with ⟨_, _, _, (⟨_, p, q, h⟩ | ⟨_, _, lv, h⟩)⟩ | ⟨cl, ps, lo, h, hcl, _, _, _, hps, _, hlo, _, _⟩
    · rw [heq] at h; exact hne_pl p q (List.cons.inj h).1
    · rw [heq] at h; exact hne_se lv (List.cons.inj h).1
    · rw [heq] at h
      cases cl with
      | cons x _ => rw [hcl x List.mem_cons_self] at h; exact hne_cl (List.cons.inj h).1
      | nil =>
        cases ps with
        | cons x _ =>
          have hx := (hps x List.mem_cons_self).1
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          rw [← h.1] at hx; rw [hne_ps] at hx; simp at hx
        | nil =>
          simp only [List.nil_append] at h
          exact hne_lo lo hlo (by rw [← h]; rfl)

private theorem leafCont_compat (st : State) (b : List Char) :
    let mc := matchContainers b st.containers ⟨0, 0, false⟩ 0
    let c := mc.1
    ((advance st b).2 = [] → st.leaf = .none ∨ ∃ h, st.leaf = .html h) ∧
    ((advance st b).2 = [.blank] → st.leaf = .indented ∧ blankAt b c = true ∧ mc.2 = st.containers.length) ∧
    (∀ p0 q0 lo sh, (advance st b).2 = [.code p0 q0 lo sh] →
      (∃ ch fl ind, st.leaf = .fence ch fl ind) ∨
      (st.leaf = .indented ∧ 4 ≤ indentOf b c ∧ p0 = (advCols b 4 c).start ∧ q0 = b.length ∧ mc.2 = st.containers.length)) ∧
    (∀ p0 q0, (advance st b).2 = [.paraLine p0 q0] → ∃ d, st.leaf = .para d) ∧
    (∀ lv, (advance st b).2 = [.setext lv] → ∃ d, st.leaf = .para d) ∧
    ((advance st b).2 = [.fenceEnd] → ∃ ch fl ind, st.leaf = .fence ch fl ind) ∧
    ((advance st b).2 = [.htmlEnd] → ∃ h, st.leaf = .html h ∧ blankAt b c = false) ∧
    (∀ p0 q0 lo, (advance st b).2 = [.mathLine p0 q0 lo] → st.leaf = .math) ∧
    (∀ p0 q0 lo e, (advance st b).2 = [.mathLine p0 q0 lo, .mathEnd e] → st.leaf = .math) := by
  dsimp only
  have hmc_le := matchContainers_le b st.containers ⟨0, 0, false⟩ 0
  have hmc_pt := pt_matchContainers b st.containers ⟨0, 0, false⟩ 0 ⟨by simp, Nat.zero_le _⟩
  simp only [Nat.zero_add] at hmc_le
  unfold advance; dsimp only
  generalize hmc : matchContainers b st.containers ⟨0, 0, false⟩ 0 = mc at hmc_le hmc_pt ⊢
  obtain ⟨c, matched⟩ := mc
  dsimp only at hmc_le hmc_pt ⊢
  have hnot_lo : ∀ e : Event,
      (e = .blank ∨ (∃ p q lo sh, e = .code p q lo sh) ∨ e = .fenceEnd ∨ e = .htmlEnd ∨ (∃ p q lo, e = .mathLine p q lo)) →
      ∀ (lc ml pt : Bool) (st1 : State), st1.containers = st.containers →
      ∀ pre, (∀ x ∈ pre, x = .close) → ∀ rest,
      pre ++ (openBlocks b lc ⟨st1, matched, true⟩ c ml pt false).2 ≠ e :: rest := by
    intro e he lc ml pt st1 hcs pre hpre rest
    apply openBlocks_not_leafOnly_ev b lc ⟨st1, matched, true⟩ c ml pt hmc_pt
      ⟨fun _ => by rw [hcs]; exact hmc_le, fun h => by simp at h⟩
    · rcases he with rfl | ⟨_, _, _, _, rfl⟩ | rfl | rfl | ⟨_, _, _, rfl⟩ <;> intro h <;> cases h
    · rcases he with rfl | ⟨_, _, _, _, rfl⟩ | rfl | rfl | ⟨_, _, _, rfl⟩ <;> rfl
    · intro p q; rcases he with rfl | ⟨_, _, _, _, rfl⟩ | rfl | rfl | ⟨_, _, _, rfl⟩ <;> intro h <;> cases h
    · intro lv; rcases he with rfl | ⟨_, _, _, _, rfl⟩ | rfl | rfl | ⟨_, _, _, rfl⟩ <;> intro h <;> cases h
    · intro lo hlo hhd
      cases hlo <;> simp at hhd <;> (rcases he with rfl | ⟨_, _, _, _, rfl⟩ | rfl | rfl | ⟨_, _, _, rfl⟩ <;> cases hhd)
    · exact hpre
  cases hc_step : (if (matched == st.containers.length) = true then leafStep b st c else Sum.inr st) with
  | inl o =>
    have hall : (matched == st.containers.length) = true := by
      cases h : (matched == st.containers.length) with
      | true => rfl
      | false => rw [h] at hc_step; simp at hc_step
    have hmeq : matched = st.containers.length := beq_iff_eq.mp hall
    have hev_inl : (match o with
      | some st' => (st', if (matched == st.containers.length) = true then leafEvents b st c else [])
      | none => (st, if (matched == st.containers.length) = true then leafEvents b st c else [])).2 =
        leafEvents b st c := by cases o <;> simp [hall]
    have hgoal_inl : ∀ (P : List Event → Prop), P (leafEvents b st c) →
        P (match (Sum.inl o : Option State ⊕ State) with
          | .inl (some st') => (st', if (matched == st.containers.length) = true then leafEvents b st c else [])
          | .inl none => (st, if (matched == st.containers.length) = true then leafEvents b st c else [])
          | .inr st_1 =>
            ((openBlocks b (!matched == st.containers.length && st_1.leaf.isPara) { state := st_1, matched := matched, unmatched := true } c
                st_1.leaf.isPara (matched == st.containers.length && st_1.leaf.isPara) false).fst,
              (if (matched == st.containers.length) = true then leafEvents b st c else []) ++
                (openBlocks b (!matched == st.containers.length && st_1.leaf.isPara) { state := st_1, matched := matched, unmatched := true } c
                  st_1.leaf.isPara (matched == st.containers.length && st_1.leaf.isPara) false).snd)).2 := by
      intro P hP; cases o <;> simpa [hall] using hP
    apply hgoal_inl (fun evs =>
      (evs = [] → st.leaf = .none ∨ ∃ h, st.leaf = .html h) ∧
      (evs = [.blank] → st.leaf = .indented ∧ blankAt b c = true ∧ matched = st.containers.length) ∧
      (∀ p0 q0 lo sh, evs = [.code p0 q0 lo sh] →
        (∃ ch fl ind, st.leaf = .fence ch fl ind) ∨
        (st.leaf = .indented ∧ 4 ≤ indentOf b c ∧ p0 = (advCols b 4 c).start ∧ q0 = b.length ∧ matched = st.containers.length)) ∧
      (∀ p0 q0, evs = [.paraLine p0 q0] → ∃ d, st.leaf = .para d) ∧
      (∀ lv, evs = [.setext lv] → ∃ d, st.leaf = .para d) ∧
      (evs = [.fenceEnd] → ∃ ch fl ind, st.leaf = .fence ch fl ind) ∧
      (evs = [.htmlEnd] → ∃ h, st.leaf = .html h ∧ blankAt b c = false) ∧
      (∀ p0 q0 lo, evs = [.mathLine p0 q0 lo] → st.leaf = .math) ∧
      (∀ p0 q0 lo e, evs = [.mathLine p0 q0 lo, .mathEnd e] → st.leaf = .math))
    simp only [hall, ↓reduceIte] at hc_step
    cases hlf : st.leaf with
    | none => unfold leafStep at hc_step; rw [hlf] at hc_step; simp at hc_step
    | para d => unfold leafStep at hc_step; rw [hlf] at hc_step; dsimp only at hc_step; split at hc_step <;> simp at hc_step
    | fence ch fl ind =>
      simp only [leafEvents, hlf]
      split
      · exact ⟨by intro h; simp at h, by intro h; simp at h, by intros _ _ _ _ h; simp at h,
          by intros _ _ h; simp at h, by intros _ h; simp at h, fun _ => ⟨ch, fl, ind, rfl⟩,
          by intro h; simp at h, by intros _ _ _ h; simp at h, by intros _ _ _ _ h; simp at h⟩
      · exact ⟨by intro h; simp at h, by intro h; simp at h, fun _ _ _ _ _ => Or.inl ⟨ch, fl, ind, rfl⟩,
          by intros _ _ h; simp at h, by intros _ h; simp at h, by intro h; simp at h,
          by intro h; simp at h, by intros _ _ _ h; simp at h, by intros _ _ _ _ h; simp at h⟩
    | math =>
      simp only [leafEvents, hlf]
      split
      · exact ⟨by intro h; simp at h, by intro h; simp at h, by intros _ _ _ _ h; simp at h,
          by intros _ _ h; simp at h, by intros _ h; simp at h, by intro h; simp at h,
          by intro h; simp at h, by intros _ _ _ h; simp at h, fun _ _ _ _ _ => trivial⟩
      · exact ⟨by intro h; simp at h, by intro h; simp at h, by intros _ _ _ _ h; simp at h,
          by intros _ _ h; simp at h, by intros _ h; simp at h, by intro h; simp at h,
          by intro h; simp at h, fun _ _ _ _ => trivial, by intros _ _ _ _ h; simp at h⟩
    | html h =>
      simp only [leafStep, leafEvents, hlf] at hc_step ⊢
      split at hc_step
      · simp at hc_step
      · rename_i h1; simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases hon : h.endsOn (b.drop c.pos) = true
        · simp only [hon, ↓reduceIte]
          have hnb : blankAt b c = false := by
            have := html_endsOn_nonblank h (b.drop c.pos) hon
            rw [blankAt_eq_drop_all_space b c hmc_pt.2]
            cases ha : (b.drop c.pos).all isSpace <;> simp_all
          exact ⟨by intro h0; simp at h0, by intro h0; simp at h0, by intros _ _ _ _ h0; simp at h0,
            by intros _ _ h0; simp at h0, by intros _ h0; simp at h0, by intro h0; simp at h0,
            fun _ => ⟨h, rfl, hnb⟩, by intros _ _ _ h0; simp at h0, by intros _ _ _ _ h0; simp at h0⟩
        · simp only [hon, Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun _ => Or.inr ⟨h, rfl⟩, by intro h0; simp at h0, by intros _ _ _ _ h0; simp at h0,
            by intros _ _ h0; simp at h0, by intros _ h0; simp at h0, by intro h0; simp at h0,
            by intro h0; simp at h0, by intros _ _ _ h0; simp at h0, by intros _ _ _ _ h0; simp at h0⟩
    | indented =>
      simp only [leafStep, leafEvents, hlf] at hc_step ⊢
      by_cases h4 : 4 ≤ indentOf b c
      · simp only [h4, ↓reduceIte]
        exact ⟨by intro h0; simp at h0, by intro h0; simp at h0,
          fun p0 q0 lo sh hev => by
            injection hev with h1 _; injection h1 with hp0 hq0 _ _
            exact Or.inr ⟨trivial, trivial, hp0.symm, hq0.symm, hmeq⟩,
          by intros _ _ h0; simp at h0, by intros _ h0; simp at h0, by intro h0; simp at h0,
          by intro h0; simp at h0, by intros _ _ _ h0; simp at h0, by intros _ _ _ _ h0; simp at h0⟩
      · by_cases hbl : blankAt b c = true
        · simp only [h4, hbl, ↓reduceIte]
          exact ⟨by intro h0; simp at h0, fun _ => ⟨trivial, trivial, hmeq⟩, by intros _ _ _ _ h0; simp at h0,
            by intros _ _ h0; simp at h0, by intros _ h0; simp at h0, by intro h0; simp at h0,
            by intro h0; simp at h0, by intros _ _ _ h0; simp at h0, by intros _ _ _ _ h0; simp at h0⟩
        · simp only [h4, hbl] at hc_step
          simp at hc_step
  | inr st1 =>
    dsimp only
    have hst1 : st1.containers = st.containers ∧ (st1.leaf.isPara = true → ∃ d, st.leaf = .para d) ∧
        (∀ e ∈ (if (matched == st.containers.length) = true then leafEvents b st c else []), e = .close) ∧
        (st.leaf ≠ .none → (if (matched == st.containers.length) = true then leafEvents b st c else []) ≠ [] ∨ st1.leaf ≠ .none) := by
      split at hc_step
      · rename_i hall; simp only [hall, ↓reduceIte]
        unfold leafStep at hc_step; unfold leafEvents
        cases hlf : st.leaf with
        | none =>
          rw [hlf] at hc_step; simp at hc_step; rw [← hc_step]
          exact ⟨rfl, fun h => by simp [hlf, Leaf.isPara] at h, fun _ h => by simp at h, fun h => absurd rfl h⟩
        | fence _ _ _ => rw [hlf] at hc_step; dsimp only at hc_step; split at hc_step <;> simp at hc_step
        | math => rw [hlf] at hc_step; dsimp only at hc_step; split at hc_step <;> simp at hc_step
        | html h =>
          rw [hlf] at hc_step
          by_cases h1 : (h.endsAtBlank && blankAt b c) = true
          · simp only [h1, ↓reduceIte, Sum.inr.injEq] at hc_step; rw [← hc_step]
            exact ⟨rfl, fun h0 => by simp [Leaf.isPara] at h0,
              fun e he => by simp only [h1, ↓reduceIte, List.mem_singleton] at he; exact he,
              fun _ => Or.inl (by simp [h1])⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hc_step; split at hc_step <;> simp at hc_step
        | indented =>
          rw [hlf] at hc_step
          by_cases h1 : (4 ≤ indentOf b c || blankAt b c) = true
          · simp only [h1, ↓reduceIte] at hc_step; simp at hc_step
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq] at hc_step; rw [← hc_step]
            have h4f : ¬ 4 ≤ indentOf b c := by intro h4; rw [show (4 ≤ indentOf b c || blankAt b c) = true by simp [h4]] at h1; exact h1 rfl
            have hblf : blankAt b c = false := by cases hb : blankAt b c; rfl; simp [hb] at h1
            exact ⟨rfl, fun h0 => by simp [Leaf.isPara] at h0,
              fun e he => by simp only [h4f, hblf, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at he; exact he,
              fun _ => Or.inl (by simp [h4f, hblf])⟩
        | para d =>
          rw [hlf] at hc_step
          by_cases h1 : blankAt b c = true
          · simp only [h1, ↓reduceIte, Sum.inr.injEq] at hc_step; rw [← hc_step]
            exact ⟨rfl, fun h0 => by simp [Leaf.isPara] at h0,
              fun e he => by simp only [h1, ↓reduceIte, List.mem_singleton] at he; exact he,
              fun _ => Or.inl (by simp [h1])⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq] at hc_step; rw [← hc_step]
            exact ⟨rfl, fun _ => ⟨d, rfl⟩,
              fun e he => by simp only [h1, Bool.false_eq_true, ↓reduceIte] at he; simp at he,
              fun _ => Or.inr (by simp [hlf])⟩
      · rename_i hall; simp only [hall, Bool.false_eq_true, ↓reduceIte]
        simp at hc_step; rw [← hc_step]
        exact ⟨rfl, fun h => by cases hlf : st.leaf <;> simp [hlf, Leaf.isPara] at h ⊢,
          fun _ h => by simp at h, fun h => Or.inr h⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hnil
      cases hlf : st.leaf with
      | none => exact Or.inl rfl
      | _ =>
        exfalso
        have hne : st.leaf ≠ .none := by rw [hlf]; intro h; cases h
        rcases hst1.2.2.2 hne with hpre_ne | hlf1_ne
        · cases hpre : (if (matched == st.containers.length) = true then leafEvents b st c else []) with
          | nil => exact hpre_ne hpre
          | cons _ _ => rw [hpre] at hnil; simp at hnil
        · have hob_nil : (openBlocks b (!matched == st.containers.length && st1.leaf.isPara)
              ⟨st1, matched, true⟩ c st1.leaf.isPara (matched == st.containers.length && st1.leaf.isPara) false).2 = [] := by
            have := congrArg List.length hnil; simp at this; exact this.2
          have hsp := openBlocks_split b (!matched == st.containers.length && st1.leaf.isPara)
            ⟨st1, matched, true⟩ c st1.leaf.isPara (matched == st.containers.length && st1.leaf.isPara) false hmc_pt
            ⟨fun _ => by rw [hst1.1]; exact hmc_le, fun h => by simp at h⟩ (fun h => by simp at h)
          rcases hsp with ⟨_, _, _, (⟨_, _, _, h⟩ | ⟨_, _, _, h⟩)⟩ | ⟨cl, _, _, h, _, _, hlf_cl, _, _, _, _, _, _⟩
          · rw [hob_nil] at h; simp at h
          · rw [hob_nil] at h; simp at h
          · have hcl_ne := hlf_cl rfl hlf1_ne
            rw [hob_nil] at h
            cases cl with
            | nil => exact hcl_ne rfl
            | cons _ _ => simp at h
    · intro h; exact absurd h (hnot_lo .blank (Or.inl rfl) _ _ _ st1 hst1.1 _ hst1.2.2.1 [])
    · intro p0 q0 lo sh h; exact absurd h (hnot_lo (.code p0 q0 lo sh) (Or.inr (Or.inl ⟨p0, q0, lo, sh, rfl⟩)) _ _ _ st1 hst1.1 _ hst1.2.2.1 [])
    · intro p0 q0 h
      have hsp := openBlocks_split b (!matched == st.containers.length && st1.leaf.isPara)
        ⟨st1, matched, true⟩ c st1.leaf.isPara (matched == st.containers.length && st1.leaf.isPara) false hmc_pt
        ⟨fun _ => by rw [hst1.1]; exact hmc_le, fun h => by simp at h⟩ (fun h => by simp at h)
      cases hpre : (if (matched == st.containers.length) = true then leafEvents b st c else []) with
      | cons x _ =>
        have hx := hst1.2.2.1 x (by rw [hpre]; exact List.mem_cons_self)
        rw [hpre, hx] at h; simp at h
      | nil =>
        rw [hpre, List.nil_append] at h
        rcases hsp with ⟨_, _, _, (⟨hcond, _, _, _⟩ | ⟨_, _, _, h0⟩)⟩ | ⟨cl, ps, lo, h0, hcl, _, _, _, hps, _, hlo, _, _⟩
        · rcases hcond with h1 | h1 <;> simp only [Bool.and_eq_true] at h1 <;> exact hst1.2.1 h1.2
        · rw [h] at h0; simp at h0
        · rw [h] at h0
          cases cl with
          | cons x _ => rw [hcl x List.mem_cons_self] at h0; simp at h0
          | nil =>
            cases ps with
            | cons x _ => have := (hps x List.mem_cons_self).1; simp at h0; rw [← h0.1] at this; simp [isPush] at this
            | nil => simp at h0; cases hlo <;> simp at h0
    · intro lv h
      have hsp := openBlocks_split b (!matched == st.containers.length && st1.leaf.isPara)
        ⟨st1, matched, true⟩ c st1.leaf.isPara (matched == st.containers.length && st1.leaf.isPara) false hmc_pt
        ⟨fun _ => by rw [hst1.1]; exact hmc_le, fun h => by simp at h⟩ (fun h => by simp at h)
      cases hpre : (if (matched == st.containers.length) = true then leafEvents b st c else []) with
      | cons x _ =>
        have hx := hst1.2.2.1 x (by rw [hpre]; exact List.mem_cons_self)
        rw [hpre, hx] at h; simp at h
      | nil =>
        rw [hpre, List.nil_append] at h
        rcases hsp with ⟨_, _, _, (⟨_, _, _, h0⟩ | ⟨_, hp1, _, _⟩)⟩ | ⟨cl, ps, lo, h0, hcl, _, _, _, hps, _, hlo, _, _⟩
        · rw [h] at h0; simp at h0
        · exact hst1.2.1 hp1
        · rw [h] at h0
          cases cl with
          | cons x _ => rw [hcl x List.mem_cons_self] at h0; simp at h0
          | nil =>
            cases ps with
            | cons x _ => have := (hps x List.mem_cons_self).1; simp at h0; rw [← h0.1] at this; simp [isPush] at this
            | nil => simp at h0; cases hlo <;> simp at h0
    · intro h; exact absurd h (hnot_lo .fenceEnd (Or.inr (Or.inr (Or.inl rfl))) _ _ _ st1 hst1.1 _ hst1.2.2.1 [])
    · intro h; exact absurd h (hnot_lo .htmlEnd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) _ _ _ st1 hst1.1 _ hst1.2.2.1 [])
    · intro p0 q0 lo h; exact absurd h (hnot_lo (.mathLine p0 q0 lo) (Or.inr (Or.inr (Or.inr (Or.inr ⟨p0, q0, lo, rfl⟩)))) _ _ _ st1 hst1.1 _ hst1.2.2.1 [])
    · intro p0 q0 lo e h; exact absurd h (hnot_lo (.mathLine p0 q0 lo) (Or.inr (Or.inr (Or.inr (Or.inr ⟨p0, q0, lo, rfl⟩)))) _ _ _ st1 hst1.1 _ hst1.2.2.1 [.mathEnd e])

private theorem apply_closes_length (ctx : Ctx) : ∀ (es : List Event) (bl : Bld),
    (∀ e ∈ es, e = .close) → (bl.applyAll ctx es).stack.length = bl.stack.length - es.length
  | [], bl, _ => by simp [Bld.applyAll]
  | e :: es, bl, hcl => by
    have he := hcl e List.mem_cons_self; subst he
    have ih := apply_closes_length ctx es (bl.apply ctx .close) (fun x hx => hcl x (List.mem_cons_of_mem _ hx))
    have h1 : (bl.apply ctx .close).stack.length = bl.stack.length - 1 := by
      cases hst : bl.stack with
      | nil => simp [Bld.apply, Bld.closeTop, hst]
      | cons nd ns =>
        cases hk : nd.kind with
        | para pls =>
          simp only [Bld.apply, Bld.closeTop, hst, hk, List.length_cons, Nat.add_sub_cancel]
          unfold Bld.paragraph Bld.paraBlock Bld.defsBlock
          dsimp only
          have hlen_d : ∀ (r : Bld) (d : Nat),
              (match r.stack, pls[d - 1]? with
                | [], some last => if 0 < d then r.attach (.mk .defs nd.start last.stop []) nd.lstart else r
                | _ :: _, some last => if 0 < d then r.mapTop (bumpItem last.stop) else r
                | _, none => r).stack.length = r.stack.length := by
            intro r d
            cases hst2 : r.stack <;> cases pls[d - 1]? <;> dsimp only
            · simp [hst2]
            · split <;> simp [Bld.attach_length, hst2]
            · simp [hst2]
            · split <;> simp [Bld.mapTop, hst2]
          cases pls.drop (definitionLines (pls.map PLine.text)) with
          | nil => exact hlen_d ⟨ns, bl.out⟩ _
          | cons _ _ => simp only [Bld.attach_length]; exact hlen_d ⟨ns, bl.out⟩ _
        | _ => simp [Bld.apply, Bld.closeTop, hst, hk, Bld.attach_length]
    simp only [Bld.applyAll, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih, h1]; omega

private theorem apply_pushes_length (ctx : Ctx) : ∀ (es : List Event) (bl : Bld),
    (∀ e ∈ es, isPush e = true) → (bl.applyAll ctx es).stack.length = bl.stack.length + es.length
  | [], bl, _ => by simp [Bld.applyAll]
  | e :: es, bl, hp => by
    have he := hp e List.mem_cons_self
    have ih := apply_pushes_length ctx es (bl.apply ctx e) (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    have h1 : (bl.apply ctx e).stack.length = bl.stack.length + 1 := by
      cases e <;> simp [isPush, Bld.apply, Bld.push] at he ⊢
    simp only [Bld.applyAll, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih, h1]; omega

private theorem leafInv_step (lines : List (List Char)) (n : Nat) (hn : n < lines.length) (bl : Bld)
    (hcorr : stackAbs bl = absOf (stateBefore lines n))
    (hinv : LeafInv lines n bl) :
    LeafInv lines (n + 1)
      ((bl.applyAll ⟨lineStart lines n, lineEnd lines n, textOf lines n⟩
        (advance (stateBefore lines n) (textOf lines n)).2).endLine (lineEnd lines n)) := by
  let st := stateBefore lines n
  let b := textOf lines n
  let ctx : Ctx := ⟨lineStart lines n, lineEnd lines n, b⟩
  let st' := (advance st b).1
  let evs := (advance st b).2
  let bl3 := bl.applyAll ctx evs
  let bl4 := bl3.endLine ctx.le
  have hst'_eq : st' = stateAfter lines n := by
    unfold stateAfter; rw [take_succ_of_lt lines n hn, List.foldl_append]; rfl
  have hevs_eq : evs = eventsAt lines n := rfl
  have hcorr3 : stackAbs bl3 = absOf st' := by
    rw [applyAll_abs, hcorr]; exact (advance_corr st b).symm
  have hlen_bl : bl.stack.length = st.containers.length + (if st.leaf == .none then 0 else 1) :=
    stackAbs_length_eq hcorr
  have hlen_bl3 : bl3.stack.length = st'.containers.length + (if st'.leaf == .none then 0 else 1) :=
    stackAbs_length_eq hcorr3
  have hK_eq : kept lines n = st'.containers.length - evs.countP isPush := by
    unfold kept; rw [← hst'_eq]; rfl
  have hinfo : OpenLeafInfo b (matchContainers b st.containers ⟨0, 0, false⟩ 0).1 (stateAfter lines n, eventsAt lines n) := by
    rw [← hst'_eq, ← hevs_eq]; exact advance_openLeafInfo st b
  have hadv := advance_split st b (stateBefore_fenceWF lines n)
  unfold AdvanceSpec at hadv
  dsimp only at hadv
  rcases hadv with ⟨hlc, hcont_eq, _⟩ |
    ⟨closes, pushes, leafEvs, hevs, hcl, hlf_cl, hcl_le, hp, _, hlo, _⟩
  · -- Case 1: LeafCont
    have hK_full : kept lines n = st'.containers.length := by
      rw [hK_eq, leafCont_countP_isPush hlc, Nat.sub_zero]
    have hK_st : kept lines n = st.containers.length := by rw [hK_full]; exact congrArg List.length hcont_eq
    have hcompat := leafCont_compat st b
    change LeafInv lines (n + 1) bl4
    generalize hev_eq : (advance st b).2 = evs_val at hlc
    cases hlc with
    | nil =>
      have hbl3 : bl3 = bl := by simp [bl3, evs, hev_eq, Bld.applyAll]
      rcases hcompat.1 hev_eq with hlf | ⟨h, hlf⟩
      · have ⟨hout, hst⟩ := stack_conts_of_leaf_none hcorr hlf hinv
        rw [show bl4 = bl.endLine ctx.le by simp [bl4, hbl3]]
        exact leafInv_of_conts_endLine lines (n + 1) ctx.le bl hout hst
      · cases hst_eq : bl.stack with
        | nil => rw [hst_eq, hlf] at hlen_bl; simp at hlen_bl
        | cons nd ns =>
          have hck_f : isContainerKind nd.kind = false := stackAbs_leaf_top hcorr (by change st.leaf ≠ .none; simp [hlf]) nd ns hst_eq
          have hcm := corr_leaf_match hcorr nd ns hst_eq hck_f
          have hcm3 := corr_leaf_match hcorr3 nd ns (by rw [hbl3]; exact hst_eq) hck_f
          have hns_len : ns.length = st.containers.length := by rw [hst_eq, hlf] at hlen_bl; simp at hlen_bl; omega
          obtain ⟨hout, hst_inv⟩ := hinv
          rw [hst_eq] at hst_inv
          obtain ⟨hrest, htop⟩ := hst_inv
          simp only [hck_f, Bool.false_eq_true, ↓reduceIte] at htop
          unfold OpenLeaf at htop
          cases hk : nd.kind with
          | html =>
            rw [hk] at hcm3 htop
            obtain ⟨_, hlf'⟩ := hcm3.2
            obtain ⟨hch, k, hk_lt, hrap, hlstart, hst_ge, hst_lt, _⟩ := htop
            have htop' : topAt (stateAfter lines n) ns.length = .html := by
              rw [← hst'_eq, topAt_eq_leafTop_of_len st' ns.length (by rw [hcont_eq, hns_len]), hlf']; rfl
            have hrap' := runAtPrefix_extend hrap hn (by omega) htop' (by omega)
            simp only [bl4, hbl3, Bld.endLine, hst_eq, List.map_cons, LeafInv, hk, isContainerKind,
              Bool.false_eq_true, ↓reduceIte, List.length_map, OpenLeaf]
            exact ⟨hout, stackContsLeavesOK_endLine lines ctx.le ns hrest, hch,
              k, by omega, by simpa using hrap', hlstart, hst_ge, hst_lt, rfl⟩
          | _ => rw [hk] at hck_f hcm; simp only [isContainerKind] at hck_f; simp only [st] at hlf; rw [hlf] at hcm; simp at hck_f hcm
    | blank =>
      obtain ⟨hlf, hbl_c, hmeq⟩ := hcompat.2.1 hev_eq
      cases hst_eq : bl.stack with
      | nil => rw [hst_eq, hlf] at hlen_bl; simp at hlen_bl
      | cons nd ns =>
        have hck_f : isContainerKind nd.kind = false := stackAbs_leaf_top hcorr (by change st.leaf ≠ .none; simp [hlf]) nd ns hst_eq
        have hcm := corr_leaf_match hcorr nd ns hst_eq hck_f
        have hns_len : ns.length = st.containers.length := by rw [hst_eq, hlf] at hlen_bl; simp at hlen_bl; omega
        obtain ⟨hout, hst_inv⟩ := hinv
        rw [hst_eq] at hst_inv
        obtain ⟨hrest, htop⟩ := hst_inv
        simp only [hck_f, Bool.false_eq_true, ↓reduceIte] at htop
        unfold OpenLeaf at htop
        have hbl3_eq : bl3 = ⟨blankCodeLine ⟨ctx.ls + ctx.b.length, ctx.ls + ctx.b.length, 0⟩ nd :: ns, bl.out⟩ := by
          simp [bl3, evs, hev_eq, Bld.applyAll, Bld.apply, Bld.mapTop, hst_eq]
        cases hk : nd.kind with
        | indented last ls bls =>
          have hck3 : isContainerKind (blankCodeLine ⟨ctx.ls + ctx.b.length, ctx.ls + ctx.b.length, 0⟩ nd).kind = false := by
            simp [blankCodeLine, hk, isContainerKind]
          have hcm3 := corr_leaf_match hcorr3 _ ns (by rw [hbl3_eq]) hck3
          rw [hk] at htop
          have hlf' : st'.leaf = .indented := by simpa [blankCodeLine, hk] using hcm3.2
          have hct_f : contentAt lines ns.length n = false := by
            unfold contentAt; dsimp only
            have htake : (stateBefore lines n).containers.take ns.length = st.containers := by
              rw [hns_len]; exact List.take_length
            rw [htake, hns_len, ← hst'_eq, hlf']; simp [b, hmeq, hbl_c, keepsBlank]
          obtain ⟨hch, k, hk_lt, k', hk'_lt, hkk', hrap, hlstart, hst_ge, hst_lt, hlast, hck', hba⟩ := htop
          have htop' : topAt (stateAfter lines n) ns.length = .indented := by
            rw [← hst'_eq, topAt_eq_leafTop_of_len st' ns.length (by rw [hcont_eq, hns_len]), hlf']; rfl
          have hrap' := runAtPrefix_extend hrap hn (by omega) htop' (by omega)
          simp only [bl4, hbl3_eq, Bld.endLine, List.map_cons, LeafInv, blankCodeLine, hk, isContainerKind,
            Bool.false_eq_true, ↓reduceIte, List.length_map, OpenLeaf]
          refine ⟨hout, stackContsLeavesOK_endLine lines ctx.le ns hrest, hch,
            k, by omega, k', by omega, hkk', by simpa using hrap', hlstart, hst_ge, hst_lt, hlast, hck', ?_⟩
          intro j hj hkj
          by_cases hjn : j = n
          · subst hjn; exact hct_f
          · exact hba j (by omega) hkj
        | _ => rw [hk] at hck_f hcm; simp only [isContainerKind] at hck_f; simp only [st] at hlf; rw [hlf] at hcm; simp at hck_f hcm
    | code p0 q0 lo sh =>
      let ls_sp : LineSpan := ⟨ctx.ls + p0, ctx.ls + max p0 q0, lo⟩
      let is_bl : Bool := ((ctx.b.drop p0).take (q0 - p0)).all isSpace
      rcases hcompat.2.2.1 p0 q0 lo sh hev_eq with ⟨ch, fl, ind, hlf⟩ | ⟨hlf, h4, hp0_eq, hq0_eq, hmeq⟩
      · cases hst_eq : bl.stack with
        | nil => rw [hst_eq, hlf] at hlen_bl; simp at hlen_bl
        | cons nd ns =>
          have hck_f : isContainerKind nd.kind = false := stackAbs_leaf_top hcorr (by change st.leaf ≠ .none; simp [hlf]) nd ns hst_eq
          have hcm := corr_leaf_match hcorr nd ns hst_eq hck_f
          have hns_len : ns.length = st.containers.length := by rw [hst_eq, hlf] at hlen_bl; simp at hlen_bl; omega
          obtain ⟨hout, hst_inv⟩ := hinv
          rw [hst_eq] at hst_inv
          obtain ⟨hrest, htop⟩ := hst_inv
          simp only [hck_f, Bool.false_eq_true, ↓reduceIte] at htop
          unfold OpenLeaf at htop
          have hbl3_eq : bl3 = ⟨codeLine ctx.le is_bl ls_sp nd :: ns, bl.out⟩ := by
            simp [bl3, evs, hev_eq, Bld.applyAll, Bld.apply, Bld.mapTop, hst_eq, ls_sp, is_bl]
          cases hk : nd.kind with
          | fence info =>
            have hck3 : isContainerKind (codeLine ctx.le is_bl ls_sp nd).kind = false := by
              simp [codeLine, hk, isContainerKind]
            have hcm3 := corr_leaf_match hcorr3 _ ns (by rw [hbl3_eq]) hck3
            rw [hk] at htop
            have hlf' : ∃ ch' fl' ind', st'.leaf = .fence ch' fl' ind' := by simpa [codeLine, hk] using hcm3.2
            obtain ⟨ch', fl', ind', hlf'_eq⟩ := hlf'
            obtain ⟨hch, k, hk_lt, hrap, hlstart, hst_ge, hst_lt, _⟩ := htop
            have htop' : topAt (stateAfter lines n) ns.length = .fence := by
              rw [← hst'_eq, topAt_eq_leafTop_of_len st' ns.length (by rw [hcont_eq, hns_len]), hlf'_eq]; rfl
            have hrap' := runAtPrefix_extend hrap hn (by omega) htop' (by omega)
            simp only [bl4, hbl3_eq, Bld.endLine, List.map_cons, LeafInv, codeLine, hk, isContainerKind,
              Bool.false_eq_true, ↓reduceIte, List.length_map, OpenLeaf]
            exact ⟨hout, stackContsLeavesOK_endLine lines ctx.le ns hrest, hch,
              k, by omega, by simpa using hrap', hlstart, hst_ge, hst_lt, rfl⟩
          | _ => rw [hk] at hck_f hcm; simp only [isContainerKind] at hck_f; simp only [st] at hlf; rw [hlf] at hcm; simp at hck_f hcm
      · cases hst_eq : bl.stack with
        | nil => rw [hst_eq, hlf] at hlen_bl; simp at hlen_bl
        | cons nd ns =>
          have hck_f : isContainerKind nd.kind = false := stackAbs_leaf_top hcorr (by change st.leaf ≠ .none; simp [hlf]) nd ns hst_eq
          have hcm := corr_leaf_match hcorr nd ns hst_eq hck_f
          have hns_len : ns.length = st.containers.length := by rw [hst_eq, hlf] at hlen_bl; simp at hlen_bl; omega
          obtain ⟨hout, hst_inv⟩ := hinv
          rw [hst_eq] at hst_inv
          obtain ⟨hrest, htop⟩ := hst_inv
          simp only [hck_f, Bool.false_eq_true, ↓reduceIte] at htop
          unfold OpenLeaf at htop
          have hbl3_eq : bl3 = ⟨codeLine ctx.le is_bl ls_sp nd :: ns, bl.out⟩ := by
            simp [bl3, evs, hev_eq, Bld.applyAll, Bld.apply, Bld.mapTop, hst_eq, ls_sp, is_bl]
          cases hk : nd.kind with
          | indented last ls bls =>
            have hck3 : isContainerKind (codeLine ctx.le is_bl ls_sp nd).kind = false := by
              simp only [codeLine, hk]; split <;> rfl
            have hcm3 := corr_leaf_match hcorr3 _ ns (by rw [hbl3_eq]) hck3
            rw [hk] at htop
            have hlf' : st'.leaf = .indented := by
              have h3 := hcm3.2
              simp only [codeLine, hk] at h3
              cases his : is_bl <;> simp only [his, ↓reduceIte, Bool.false_eq_true] at h3 <;> exact h3
            have hall_eq : is_bl = blankAt b (matchContainers b st.containers ⟨0, 0, false⟩ 0).1 := by
              simp only [is_bl, ctx, hp0_eq, hq0_eq]
              exact indented_all_space_eq_blankAt b _
                (pt_matchContainers b st.containers ⟨0, 0, false⟩ 0 ⟨by simp, Nat.zero_le _⟩) h4
            obtain ⟨hch, k, hk_lt, k', hk'_lt, hkk', hrap, hlstart, hst_ge, hst_lt, hlast, hck', hba⟩ := htop
            have htop' : topAt (stateAfter lines n) ns.length = .indented := by
              rw [← hst'_eq, topAt_eq_leafTop_of_len st' ns.length (by rw [hcont_eq, hns_len]), hlf']; rfl
            have hrap' := runAtPrefix_extend hrap hn (by omega) htop' (by omega)
            have htake : (stateBefore lines n).containers.take ns.length = st.containers := by
              rw [hns_len]; exact List.take_length
            cases hbl : blankAt b (matchContainers b st.containers ⟨0, 0, false⟩ 0).1 with
            | true =>
              have hall_t : is_bl = true := by rw [hall_eq, hbl]
              have hct_f : contentAt lines ns.length n = false := by
                unfold contentAt; dsimp only; rw [htake, hns_len, ← hst'_eq, hlf']; simp [b, hmeq, hbl, keepsBlank]
              simp only [bl4, hbl3_eq, Bld.endLine, List.map_cons, LeafInv, codeLine, hk, hall_t, ↓reduceIte,
                isContainerKind, Bool.false_eq_true, List.length_map, OpenLeaf]
              refine ⟨hout, stackContsLeavesOK_endLine lines ctx.le ns hrest, hch,
                k, by omega, k', by omega, hkk', by simpa using hrap', hlstart, hst_ge, hst_lt, hlast, hck', ?_⟩
              intro j hj hkj
              by_cases hjn : j = n
              · subst hjn; exact hct_f
              · exact hba j (by omega) hkj
            | false =>
              have hall_f : is_bl = false := by rw [hall_eq, hbl]
              have hct_t : contentAt lines ns.length n = true := by
                unfold contentAt; dsimp only; rw [htake]; simp [b, hbl]
              simp only [bl4, hbl3_eq, Bld.endLine, List.map_cons, LeafInv, codeLine, hk, hall_f,
                Bool.false_eq_true, ↓reduceIte, isContainerKind, List.length_map, OpenLeaf]
              exact ⟨hout, stackContsLeavesOK_endLine lines ctx.le ns hrest, hch,
                k, by omega, n, by omega, by omega, by simpa using hrap', hlstart, hst_ge, hst_lt,
                rfl, hct_t, fun j hj hnj => by omega⟩
          | _ => rw [hk] at hck_f hcm; simp only [isContainerKind] at hck_f; simp only [st] at hlf; rw [hlf] at hcm; simp at hck_f hcm
    | paraLine p0 q0 =>
      obtain ⟨d, hlf⟩ := hcompat.2.2.2.1 p0 q0 hev_eq
      obtain ⟨hp0_lt, hq0_eq, hrest0⟩ := hinfo.1 p0 q0 (by simpa [eventsAt] using hev_eq)
      have hlt := lineStart_add_lt_lineEnd lines n p0 hn hp0_lt
      cases hst_eq : bl.stack with
      | nil => rw [hst_eq, hlf] at hlen_bl; simp at hlen_bl
      | cons nd ns =>
        have hck_f : isContainerKind nd.kind = false := stackAbs_leaf_top hcorr (by change st.leaf ≠ .none; simp [hlf]) nd ns hst_eq
        have hcm := corr_leaf_match hcorr nd ns hst_eq hck_f
        have hns_len : ns.length = st.containers.length := by rw [hst_eq, hlf] at hlen_bl; simp at hlen_bl; omega
        obtain ⟨hout, hst_inv⟩ := hinv
        rw [hst_eq] at hst_inv
        obtain ⟨hrest, htop⟩ := hst_inv
        simp only [hck_f, Bool.false_eq_true, ↓reduceIte] at htop
        unfold OpenLeaf at htop
        let pl_new : PLine := ⟨ctx.ls, ctx.ls + p0, ctx.le, (b.drop p0).take (q0 - p0)⟩
        have hbl3_eq : bl3 = ⟨addLine pl_new nd :: ns, bl.out⟩ := by
          simp [bl3, evs, hev_eq, Bld.applyAll, Bld.apply, Bld.mapTop, hst_eq, pl_new, ctx]
        cases hk : nd.kind with
        | para pls =>
          have hck3 : isContainerKind (addLine pl_new nd).kind = false := by
            simp [addLine, hk, isContainerKind]
          have hcm3 := corr_leaf_match hcorr3 _ ns (by rw [hbl3_eq]) hck3
          rw [hk] at htop
          have hlf' : st'.leaf = .para (((pls ++ [pl_new]).map (·.text)).foldl Defs.feed .start) := by
            simpa [addLine, hk] using hcm3.2
          obtain ⟨hch, k₀, hk₀_lt, hrap, hlstart, hplen, hpls, hpta, hpt0⟩ := htop
          have htop' : topAt (stateAfter lines n) ns.length = .para := by
            rw [← hst'_eq, topAt_eq_leafTop_of_len st' ns.length (by rw [hcont_eq, hns_len]), hlf']; rfl
          have hrap' := runAtPrefix_extend hrap hn (by omega) htop' (by omega)
          have hfind : ((eventsAt lines n).findSome? (paraSlice b)).getD [] = (b.drop p0).take (q0 - p0) := by
            change ((advance st b).2.findSome? (paraSlice b)).getD [] = _; rw [hev_eq]; simp [paraSlice]
          simp only [bl4, hbl3_eq, Bld.endLine, List.map_cons, LeafInv, addLine, hk, isContainerKind,
            Bool.false_eq_true, ↓reduceIte, List.length_map, OpenLeaf]
          refine ⟨hout, stackContsLeavesOK_endLine lines ctx.le ns hrest, hch,
            k₀, by omega, by simpa using hrap', hlstart, by simp; omega, ?_, ?_, ?_⟩
          · intro i hi
            simp only [List.length_append, List.length_singleton] at hi
            by_cases hlt_i : i < pls.length
            · simp only [List.getElem_append_left hlt_i]; exact hpls i hlt_i
            · have hi_eq : i = pls.length := by omega
              subst hi_eq
              simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self]
              have hkn : k₀ + pls.length = n := by omega
              simp [pl_new, ctx, hkn, hlt]
          · rw [List.map_append, List.map_singleton, hpta]
            exact (paraTextsAt_snoc lines k₀ n (by omega) _ hfind).symm
          · intro hns0
            have hcs0 : st.containers = [] := List.eq_nil_of_length_eq_zero (by omega)
            have hc0 : (matchContainers b st.containers ⟨0, 0, false⟩ 0).1 = ⟨0, 0, false⟩ := by rw [hcs0]; rfl
            rw [List.map_append, List.map_singleton, hpt0 hns0]
            simpa [pl_new, hrest0 hc0] using (paraTexts_snoc lines k₀ n (by omega)).symm
        | _ => rw [hk] at hck_f hcm; simp only [isContainerKind] at hck_f; simp only [st] at hlf; rw [hlf] at hcm; simp at hck_f hcm
    | setext lv =>
      obtain ⟨d, hlf⟩ := hcompat.2.2.2.2.1 lv hev_eq
      obtain ⟨hi3, hisse, hlv_eq, hlf'_none⟩ := hinfo.2.1 lv (by simpa [eventsAt] using hev_eq)
      cases hst_eq : bl.stack with
      | nil => rw [hst_eq, hlf] at hlen_bl; simp at hlen_bl
      | cons nd ns =>
        have hck_f : isContainerKind nd.kind = false := stackAbs_leaf_top hcorr (by change st.leaf ≠ .none; simp [hlf]) nd ns hst_eq
        have hcm := corr_leaf_match hcorr nd ns hst_eq hck_f
        have hns_len : ns.length = st.containers.length := by rw [hst_eq, hlf] at hlen_bl; simp at hlen_bl; omega
        obtain ⟨hout, hst_inv⟩ := hinv
        rw [hst_eq] at hst_inv
        obtain ⟨hrest, htop⟩ := hst_inv
        simp only [hck_f, Bool.false_eq_true, ↓reduceIte] at htop
        unfold OpenLeaf at htop
        cases hk : nd.kind with
        | para pls =>
          rw [hk] at htop
          obtain ⟨_, k₀, hk₀_lt, hrap, hlstart, hplen, hpls, hpta, hpt0⟩ := htop
          have hbl3_eq : bl3 = (⟨ns, bl.out⟩ : Bld).paragraph ctx.le nd pls (some lv) := by
            simp [bl3, evs, hev_eq, Bld.applyAll, Bld.apply, Bld.setext, hst_eq, hk]
          have hn1 : n - 1 + 1 = n := by omega
          have htop_ne : topAt (stateAfter lines n) ns.length ≠ .para := by
            rw [← hst'_eq, topAt_eq_leafTop_of_len st' ns.length (by rw [hcont_eq, hns_len]), hst'_eq, hlf'_none]
            simp [leafTop]
          have hrun : RunAt lines ns.length .para k₀ (n - 1) := by
            apply runAtPrefix_to_runAt hrap; rw [hn1]; exact Or.inr (Or.inr htop_ne)
          have htake : (stateBefore lines n).containers.take ns.length = st.containers := by
            rw [hns_len]; exact List.take_length
          have hmc_eq : matchContainers (textOf lines n) ((stateBefore lines n).containers.take ns.length) ⟨0, 0, false⟩ 0 =
              matchContainers b st.containers ⟨0, 0, false⟩ 0 := by rw [htake]
          have hmc_matched : (matchContainers b st.containers ⟨0, 0, false⟩ 0).2 = ns.length := by
            -- setext only fires when matched == st.containers.length (pt = true)
            have hmc_le := matchContainers_le b st.containers ⟨0, 0, false⟩ 0
            simp only [Nat.zero_add] at hmc_le
            by_cases hm : (matchContainers b st.containers ⟨0, 0, false⟩ 0).2 = st.containers.length
            · omega
            · exfalso
              have hall_f : ((matchContainers b st.containers ⟨0, 0, false⟩ 0).2 == st.containers.length) = false := by
                simp only [beq_eq_false_iff_ne]; exact hm
              have hsp := openBlocks_split b (!((matchContainers b st.containers ⟨0, 0, false⟩ 0).2 == st.containers.length) && st.leaf.isPara)
                ⟨st, (matchContainers b st.containers ⟨0, 0, false⟩ 0).2, true⟩
                (matchContainers b st.containers ⟨0, 0, false⟩ 0).1 st.leaf.isPara false false
                (pt_matchContainers b st.containers ⟨0, 0, false⟩ 0 ⟨by simp, Nat.zero_le _⟩)
                ⟨fun _ => hmc_le, fun h => by simp at h⟩ (fun h => by simp at h)
              have hev2 : (openBlocks b (!((matchContainers b st.containers ⟨0, 0, false⟩ 0).2 == st.containers.length) && st.leaf.isPara)
                  ⟨st, (matchContainers b st.containers ⟨0, 0, false⟩ 0).2, true⟩
                  (matchContainers b st.containers ⟨0, 0, false⟩ 0).1 st.leaf.isPara false false).2 = [.setext lv] := by
                unfold advance at hev_eq; dsimp only at hev_eq
                simp only [hall_f, Bool.false_eq_true, ↓reduceIte, Bool.false_and, List.nil_append] at hev_eq
                simpa [hall_f] using hev_eq
              rcases hsp with ⟨_, _, _, (⟨_, _, _, h⟩ | ⟨hpt_t, _, _, _⟩)⟩ | ⟨cl, ps, lo, h, hcl, _, _, _, hps, _, hlo, _, _⟩
              · rw [hev2] at h; simp at h
              · simp at hpt_t
              · rw [hev2] at h
                cases cl with
                | cons x _ => rw [hcl x List.mem_cons_self] at h; simp at h
                | nil =>
                  cases ps with
                  | cons x _ => have := (hps x List.mem_cons_self).1; simp at h; rw [← h.1] at this; simp [isPush] at this
                  | nil => simp at h; cases hlo <;> simp at h
          have hund : underlineAt lines ns.length n := by
            unfold underlineAt curAt restAt
            change (matchContainers (textOf lines n) ((stateBefore lines n).containers.take ns.length) ⟨0, 0, false⟩ 0).2 = ns.length ∧
              indentOf (textOf lines n) (matchContainers (textOf lines n) ((stateBefore lines n).containers.take ns.length) ⟨0, 0, false⟩ 0).1 ≤ 3 ∧
              isSetext ((textOf lines n).drop (nonspace (textOf lines n)
                (matchContainers (textOf lines n) ((stateBefore lines n).containers.take ns.length) ⟨0, 0, false⟩ 0).1).1) = true
            rw [hmc_eq]
            exact ⟨hmc_matched, hi3, hisse⟩
          have hslv : setextLevel (restAt lines ns.length n) = lv := by
            unfold restAt curAt
            change setextLevel ((textOf lines n).drop (nonspace (textOf lines n)
              (matchContainers (textOf lines n) ((stateBefore lines n).containers.take ns.length) ⟨0, 0, false⟩ 0).1).1) = lv
            rw [hmc_eq]; exact hlv_eq
          have hp_res := paragraph_leafInv lines n ⟨ns, bl.out⟩ nd pls k₀ ctx.le (some lv)
            hout hrest hk₀_lt hrun hlstart hplen hpls hpta hpt0 ⟨hn, rfl, hund, hslv⟩
          rw [show bl4 = ((⟨ns, bl.out⟩ : Bld).paragraph ctx.le nd pls (some lv)).endLine ctx.le by simp [bl4, hbl3_eq]]
          exact leafInv_of_conts_endLine lines (n + 1) ctx.le _ hp_res.1 hp_res.2
        | _ => rw [hk] at hck_f hcm; simp only [isContainerKind] at hck_f; simp only [st] at hlf; rw [hlf] at hcm; simp at hck_f hcm
    | fenceEnd =>
      obtain ⟨ch, fl, ind, hlf⟩ := hcompat.2.2.2.2.2.1 hev_eq
      cases hst_eq : bl.stack with
      | nil => rw [hst_eq, hlf] at hlen_bl; simp at hlen_bl
      | cons nd ns =>
        have hck_f : isContainerKind nd.kind = false := stackAbs_leaf_top hcorr (by change st.leaf ≠ .none; simp [hlf]) nd ns hst_eq
        have hcm := corr_leaf_match hcorr nd ns hst_eq hck_f
        have hns_len : ns.length = st.containers.length := by rw [hst_eq, hlf] at hlen_bl; simp at hlen_bl; omega
        obtain ⟨hout, hst_inv⟩ := hinv
        rw [hst_eq] at hst_inv
        obtain ⟨hrest, htop⟩ := hst_inv
        simp only [hck_f, Bool.false_eq_true, ↓reduceIte] at htop
        unfold OpenLeaf at htop
        cases hk : nd.kind with
        | fence fls =>
          rw [hk] at htop
          have hbl3_eq : bl3 = (⟨ns, bl.out⟩ : Bld).attach (.mk .fence nd.start ctx.le [] fls) nd.lstart := by
            simp [bl3, evs, hev_eq, Bld.applyAll, Bld.apply, Bld.closeLine, Bld.mapTop, Bld.closeTop, hst_eq, hk]
          have hns_len3 : ns.length = st'.containers.length + (if st'.leaf == .none then 0 else 1) := by
            rw [hbl3_eq, Bld.attach_length] at hlen_bl3; exact hlen_bl3
          have hlf'_none : st'.leaf = .none := by
            rw [hcont_eq, ← hns_len] at hns_len3
            cases h0 : st'.leaf <;> simp [h0] at hns_len3 ⊢
          obtain ⟨_, k, hk_lt, hrap, hlstart, hst_ge, hst_lt, _⟩ := htop
          have hn1 : n - 1 + 1 = n := by omega
          have htop_ne : topAt (stateAfter lines n) ns.length ≠ .fence := by
            rw [← hst'_eq, topAt_eq_leafTop_of_len st' ns.length (by rw [hcont_eq, hns_len]), hlf'_none]; simp [leafTop]
          have hrun : RunAt lines ns.length .fence k (n - 1) := by
            apply runAtPrefix_to_runAt hrap; rw [hn1]; exact Or.inr (Or.inr htop_ne)
          have hendAt : endAt lines ns.length (n - 1) = n := by
            unfold endAt; rw [hn1]; simp [hn, show ns.length ≤ kept lines n by omega]
          have ha := attach_cont_leafInv lines ⟨ns, bl.out⟩ (.mk .fence nd.start ctx.le [] fls) nd.lstart
            hout hrest (leavesAtFrom_nil _ _) ⟨?_, ?_⟩
          · change LeafInv lines (n + 1) bl4
            rw [show bl4 = ((⟨ns, bl.out⟩ : Bld).attach (.mk .fence nd.start ctx.le [] fls) nd.lstart).endLine ctx.le by simp [bl4, hbl3_eq]]
            exact leafInv_of_conts_endLine lines (n + 1) ctx.le _ ha.1 ha.2
          · intro hnil _
            refine ⟨fun h => by simp at h, fun _ => ?_⟩
            have hlen0 : ns.length = 0 := by simpa using congrArg List.length hnil
            have hrun0 : Run lines .fence k (n - 1) := (runAt_zero_iff lines .fence k (n - 1)).mp (by rwa [hlen0] at hrun)
            exact ⟨k, by omega, n, hn, by omega, hlstart, rfl, n - 1, by omega, hrun0, by omega⟩
          · intro hpos _
            refine ⟨fun _ => ?_, fun h0 => by omega⟩
            exact ⟨k, by omega, n, hn, by omega, hst_ge, hst_lt, rfl, n - 1, by omega, hrun, hendAt.symm⟩
        | _ => rw [hk] at hck_f hcm; simp only [isContainerKind] at hck_f; simp only [st] at hlf; rw [hlf] at hcm; simp at hck_f hcm
    | htmlEnd =>
      obtain ⟨h, hlf, hnb_c⟩ := hcompat.2.2.2.2.2.2.1 hev_eq
      cases hst_eq : bl.stack with
      | nil => rw [hst_eq, hlf] at hlen_bl; simp at hlen_bl
      | cons nd ns =>
        have hck_f : isContainerKind nd.kind = false := stackAbs_leaf_top hcorr (by change st.leaf ≠ .none; simp [hlf]) nd ns hst_eq
        have hcm := corr_leaf_match hcorr nd ns hst_eq hck_f
        have hns_len : ns.length = st.containers.length := by rw [hst_eq, hlf] at hlen_bl; simp at hlen_bl; omega
        obtain ⟨hout, hst_inv⟩ := hinv
        rw [hst_eq] at hst_inv
        obtain ⟨hrest, htop⟩ := hst_inv
        simp only [hck_f, Bool.false_eq_true, ↓reduceIte] at htop
        unfold OpenLeaf at htop
        cases hk : nd.kind with
        | html =>
          rw [hk] at htop
          have hbl3_eq : bl3 = (⟨ns, bl.out⟩ : Bld).attach (.mk .html nd.start ctx.le []) nd.lstart := by
            simp [bl3, evs, hev_eq, Bld.applyAll, Bld.apply, Bld.closeLine, Bld.mapTop, Bld.closeTop, hst_eq, hk]
          have hns_len3 : ns.length = st'.containers.length + (if st'.leaf == .none then 0 else 1) := by
            rw [hbl3_eq, Bld.attach_length] at hlen_bl3; exact hlen_bl3
          have hlf'_none : st'.leaf = .none := by
            rw [hcont_eq, ← hns_len] at hns_len3
            cases h0 : st'.leaf <;> simp [h0] at hns_len3 ⊢
          have hct_t : contentAt lines ns.length n = true := by
            unfold contentAt; dsimp only
            have htake : (stateBefore lines n).containers.take ns.length = st.containers := by
              rw [hns_len]; exact List.take_length
            rw [htake]; simp [b, hnb_c]
          obtain ⟨_, k, hk_lt, hrap, hlstart, hst_ge, hst_lt, _⟩ := htop
          have hn1 : n - 1 + 1 = n := by omega
          have htop_ne : topAt (stateAfter lines n) ns.length ≠ .html := by
            rw [← hst'_eq, topAt_eq_leafTop_of_len st' ns.length (by rw [hcont_eq, hns_len]), hlf'_none]; simp [leafTop]
          have hrun : RunAt lines ns.length .html k (n - 1) := by
            apply runAtPrefix_to_runAt hrap; rw [hn1]; exact Or.inr (Or.inr htop_ne)
          have ha := attach_cont_leafInv lines ⟨ns, bl.out⟩ (.mk .html nd.start ctx.le []) nd.lstart
            hout hrest (leavesAtFrom_nil _ _) ⟨?_, ?_⟩
          · change LeafInv lines (n + 1) bl4
            rw [show bl4 = ((⟨ns, bl.out⟩ : Bld).attach (.mk .html nd.start ctx.le []) nd.lstart).endLine ctx.le by simp [bl4, hbl3_eq]]
            exact leafInv_of_conts_endLine lines (n + 1) ctx.le _ ha.1 ha.2
          · intro hnil _
            refine ⟨fun h => by simp at h, fun _ => ?_⟩
            have hlen0 : ns.length = 0 := by simpa using congrArg List.length hnil
            have hrun0 : Run lines .html k (n - 1) := (runAt_zero_iff lines .html k (n - 1)).mp (by rwa [hlen0] at hrun)
            have hnb0 : isBlank (textOf lines n) = false := by
              have hcs0 : st.containers = [] := List.eq_nil_of_length_eq_zero (by omega)
              rw [hcs0] at hnb_c
              have hnb_c' : blankAt b ⟨0, 0, false⟩ = false := hnb_c
              rw [blankAt_eq_drop_all_space b ⟨0, 0, false⟩ (Nat.zero_le _)] at hnb_c'
              simpa [isBlank, b] using hnb_c'
            exact ⟨k, by omega, n, hn, by omega, hlstart, rfl,
              Or.inr ⟨n - 1, by omega, hrun0, by rw [hn1]; simp [hn, hnb0]⟩⟩
          · intro hpos _
            refine ⟨fun _ => ?_, fun h0 => by omega⟩
            exact ⟨k, by omega, n, hn, by omega, hst_ge, hst_lt, rfl,
              Or.inr ⟨n - 1, by omega, hrun, by rw [hn1]; simp [hn, show ns.length ≤ kept lines n by omega, hct_t]⟩⟩
        | _ => rw [hk] at hck_f hcm; simp only [isContainerKind] at hck_f; simp only [st] at hlf; rw [hlf] at hcm; simp at hck_f hcm
    | mathLine p0 q0 lo =>
      have hlf : st.leaf = .math := hcompat.2.2.2.2.2.2.2.1 p0 q0 lo hev_eq
      cases hst_eq : bl.stack with
      | nil => rw [hst_eq, hlf] at hlen_bl; simp at hlen_bl
      | cons nd ns =>
        have hck_f : isContainerKind nd.kind = false := stackAbs_leaf_top hcorr (by change st.leaf ≠ .none; simp [hlf]) nd ns hst_eq
        have hcm := corr_leaf_match hcorr nd ns hst_eq hck_f
        have hns_len : ns.length = st.containers.length := by rw [hst_eq, hlf] at hlen_bl; simp at hlen_bl; omega
        obtain ⟨hout, hst_inv⟩ := hinv
        rw [hst_eq] at hst_inv
        obtain ⟨hrest, htop⟩ := hst_inv
        simp only [hck_f, Bool.false_eq_true, ↓reduceIte] at htop
        unfold OpenLeaf at htop
        let ls_m : LineSpan := ⟨ctx.ls + p0, ctx.ls + max p0 q0, lo⟩
        have hbl3_eq : bl3 = ⟨mathLine ls_m nd :: ns, bl.out⟩ := by
          simp [bl3, evs, hev_eq, Bld.applyAll, Bld.apply, Bld.mapTop, hst_eq, ls_m]
        cases hk : nd.kind with
        | math closed ls =>
          have hck3 : isContainerKind (mathLine ls_m nd).kind = false := by
            simp [mathLine, hk, isContainerKind]
          have hcm3 := corr_leaf_match hcorr3 _ ns (by rw [hbl3_eq]) hck3
          rw [hk] at htop
          have hlf' : st'.leaf = .math := by simpa [mathLine, hk] using hcm3.2
          obtain ⟨hch, hcl_f, k, hk_lt, hrap, hlstart, hst_ge, hst_lt, _⟩ := htop
          have htop' : topAt (stateAfter lines n) ns.length = .math := by
            rw [← hst'_eq, topAt_eq_leafTop_of_len st' ns.length (by rw [hcont_eq, hns_len]), hlf']; rfl
          have hrap' := runAtPrefix_extend hrap hn (by omega) htop' (by omega)
          simp only [bl4, hbl3_eq, Bld.endLine, List.map_cons, LeafInv, mathLine, hk, isContainerKind,
            Bool.false_eq_true, ↓reduceIte, List.length_map, OpenLeaf]
          exact ⟨hout, stackContsLeavesOK_endLine lines ctx.le ns hrest, hch,
            hcl_f, k, by omega, by simpa using hrap', hlstart, hst_ge, hst_lt, rfl⟩
        | _ => rw [hk] at hck_f hcm; simp only [isContainerKind] at hck_f; simp only [st] at hlf; rw [hlf] at hcm; simp at hck_f hcm
    | mathEnd p0 q0 lo e =>
      have hlf : st.leaf = .math := hcompat.2.2.2.2.2.2.2.2 p0 q0 lo e hev_eq
      cases hst_eq : bl.stack with
      | nil => rw [hst_eq, hlf] at hlen_bl; simp at hlen_bl
      | cons nd ns =>
        have hck_f : isContainerKind nd.kind = false := stackAbs_leaf_top hcorr (by change st.leaf ≠ .none; simp [hlf]) nd ns hst_eq
        have hcm := corr_leaf_match hcorr nd ns hst_eq hck_f
        have hns_len : ns.length = st.containers.length := by rw [hst_eq, hlf] at hlen_bl; simp at hlen_bl; omega
        obtain ⟨hout, hst_inv⟩ := hinv
        rw [hst_eq] at hst_inv
        obtain ⟨hrest, htop⟩ := hst_inv
        simp only [hck_f, Bool.false_eq_true, ↓reduceIte] at htop
        unfold OpenLeaf at htop
        cases hk : nd.kind with
        | math closed ls =>
          rw [hk] at htop
          let ls_m : LineSpan := ⟨ctx.ls + p0, ctx.ls + max p0 q0, lo⟩
          have hbl3_eq : bl3 = (⟨ns, bl.out⟩ : Bld).attach (.mk (.math true) nd.start ctx.le [] (ls ++ [ls_m])) nd.lstart := by
            simp [bl3, evs, hev_eq, Bld.applyAll, Bld.apply, Bld.closeLine, Bld.mapTop, Bld.closeTop, hst_eq, hk, mathLine, closeMath, ls_m]
          have hns_len3 : ns.length = st'.containers.length + (if st'.leaf == .none then 0 else 1) := by
            rw [hbl3_eq, Bld.attach_length] at hlen_bl3; exact hlen_bl3
          have hlf'_none : st'.leaf = .none := by
            rw [hcont_eq, ← hns_len] at hns_len3
            cases h0 : st'.leaf <;> simp [h0] at hns_len3 ⊢
          obtain ⟨_, _, k, hk_lt, hrap, hlstart, hst_ge, hst_lt, _⟩ := htop
          have hn1 : n - 1 + 1 = n := by omega
          have htop_ne : topAt (stateAfter lines n) ns.length ≠ .math := by
            rw [← hst'_eq, topAt_eq_leafTop_of_len st' ns.length (by rw [hcont_eq, hns_len]), hlf'_none]; simp [leafTop]
          have hrun : RunAt lines ns.length .math k (n - 1) := by
            apply runAtPrefix_to_runAt hrap; rw [hn1]; exact Or.inr (Or.inr htop_ne)
          have hendAt : endAt lines ns.length (n - 1) = n := by
            unfold endAt; rw [hn1]; simp [hn, show ns.length ≤ kept lines n by omega]
          have ha := attach_cont_leafInv lines ⟨ns, bl.out⟩ (.mk (.math true) nd.start ctx.le [] (ls ++ [ls_m])) nd.lstart
            hout hrest (leavesAtFrom_nil _ _) ⟨?_, ?_⟩
          · change LeafInv lines (n + 1) bl4
            rw [show bl4 = ((⟨ns, bl.out⟩ : Bld).attach (.mk (.math true) nd.start ctx.le [] (ls ++ [ls_m])) nd.lstart).endLine ctx.le by simp [bl4, hbl3_eq]]
            exact leafInv_of_conts_endLine lines (n + 1) ctx.le _ ha.1 ha.2
          · intro hnil _
            refine ⟨fun h => by simp at h, fun _ => ?_⟩
            have hlen0 : ns.length = 0 := by simpa using congrArg List.length hnil
            have hrun0 : Run lines .math k (n - 1) := (runAt_zero_iff lines .math k (n - 1)).mp (by rwa [hlen0] at hrun)
            exact ⟨k, by omega, n, hn, by omega, hlstart, rfl,
              Or.inr ⟨n - 1, by omega, hrun0, by omega, by rw [hn1]; simp [hn]⟩⟩
          · intro hpos _
            refine ⟨fun _ => ?_, fun h0 => by omega⟩
            exact ⟨k, by omega, n, hn, by omega, hst_ge, hst_lt, rfl,
              Or.inr ⟨n - 1, by omega, hrun, hendAt.symm, by rw [hn1]; simp [hn, show ns.length ≤ kept lines n by omega]⟩⟩
        | _ => rw [hk] at hck_f hcm; simp only [isContainerKind] at hck_f; simp only [st] at hlf; rw [hlf] at hcm; simp at hck_f hcm
  · -- Case 2: closes ++ pushes ++ leafEvs
    have hcountP : evs.countP isPush = pushes.length := by
      change (advance st b).2.countP isPush = pushes.length
      rw [hevs, countP_isPush_append, countP_isPush_append,
        countP_isPush_closes closes hcl, pushes_countP_isPush pushes (fun e he => (hp e he).1),
        leafOpen_countP_isPush hlo]
      omega
    let bl1 := bl.applyAll ctx closes
    let bl2 := bl1.applyAll ctx pushes
    have hbl3_eq : bl3 = bl2.applyAll ctx leafEvs := by
      change bl.applyAll ctx (advance st b).2 = ((bl.applyAll ctx closes).applyAll ctx pushes).applyAll ctx leafEvs
      rw [hevs]; simp only [Bld.applyAll, List.foldl_append]
    -- Step 2a: apply closes → (LeavesAtFrom, StackContsLeavesOK)
    have hbl1_ok : LeavesAtFrom lines 0 bl1.out ∧ StackContsLeavesOK lines bl1.stack ∧
        bl1.stack.length = bl.stack.length - closes.length := by
      cases hlf : st.leaf with
      | none =>
        have ⟨hout0, hst0⟩ := stack_conts_of_leaf_none hcorr hlf hinv
        have ⟨hout1, hst1⟩ := apply_closes_conts lines ctx closes bl hcl hout0 hst0
        exact ⟨hout1, hst1, apply_closes_length ctx closes bl hcl⟩
      | _ =>
        have hlf_ne : st.leaf ≠ .none := by rw [hlf]; intro h; cases h
        have hcl_ne : closes ≠ [] := hlf_cl hlf_ne
        cases hcls : closes with
        | nil => exact absurd hcls hcl_ne
        | cons c0 cs =>
          have hc0 : c0 = .close := hcl c0 (by rw [hcls]; exact List.mem_cons_self)
          subst hc0
          cases hst_eq : bl.stack with
          | nil => rw [hst_eq, hlf] at hlen_bl; simp at hlen_bl
          | cons nd ns =>
            have hck_f : isContainerKind nd.kind = false := stackAbs_leaf_top hcorr hlf_ne nd ns hst_eq
            have hcm := corr_leaf_match hcorr nd ns hst_eq hck_f
            have hns_len : ns.length = st.containers.length := by rw [hst_eq, hlf] at hlen_bl; simp at hlen_bl; omega
            obtain ⟨hout0, hst_inv⟩ := hinv
            rw [hst_eq] at hst_inv
            obtain ⟨hrest0, hol0⟩ := hst_inv
            simp only [hck_f, Bool.false_eq_true, ↓reduceIte] at hol0
            have halc := advance_leaf_close_info st b closes pushes leafEvs hevs hcl
              (fun e he => (hp e he).1) hlo hcl_ne
            have ⟨hout_c, hst_c⟩ := closeTop_leaf_leafInv lines n bl nd ns hst_eq hout0 hrest0 hol0
              (by
                rcases halc.1 hlf_ne with h1 | h2
                · exact Or.inr (Or.inl (by rw [hns_len, hK_eq]; exact h1))
                · exact Or.inr (Or.inr (by rw [hns_len, ← hst'_eq]; exact h2)))
              (fun d hd hht ⟨_, hund⟩ => by
                unfold underlineAt restAt curAt at hund
                have htake : (stateBefore lines n).containers.take ns.length = st.containers := by
                  rw [hns_len]; exact List.take_length
                rw [htake, hns_len] at hund
                exact halc.2.1 d hd hht hund)
              (fun ch fl ind hfe => Or.inr (by rw [hns_len, hK_eq]; exact halc.2.2.1 ch fl ind hfe))
              (fun hme => Or.inr (by rw [hns_len, hK_eq]; exact halc.2.2.2.1 hme))
              (fun h hhe => by
                rcases halc.2.2.2.2 h hhe with hk_lt | ⟨hm, hbl_c, hlf'_n⟩
                · exact Or.inr (Or.inl (by rw [hns_len, hK_eq]; exact hk_lt))
                · refine Or.inr (Or.inr ?_)
                  unfold contentAt; dsimp only
                  have htake : (stateBefore lines n).containers.take ns.length = st.containers := by
                    rw [hns_len]; exact List.take_length
                  rw [htake, hns_len, ← hst'_eq, hlf'_n]; simp [b, hm, hbl_c, keepsBlank])
              hcm.2
            have hbl1_step : bl1 = bl.closeTop.applyAll ctx cs := by
              simp [bl1, hcls, Bld.applyAll, Bld.apply]
            have ⟨hout1, hst1⟩ := apply_closes_conts lines ctx cs bl.closeTop
              (fun e he => hcl e (by rw [hcls]; exact List.mem_cons_of_mem _ he)) hout_c hst_c
            rw [hbl1_step]
            refine ⟨hout1, hst1, ?_⟩
            have hlen_all := apply_closes_length ctx closes bl hcl
            rw [hcls, hst_eq] at hlen_all
            simpa [Bld.applyAll, Bld.apply, Nat.succ_sub_succ] using hlen_all
    -- Step 2b: apply pushes → (LeavesAtFrom, StackContsLeavesOK)
    have hbl2_ok := apply_pushes_conts lines ctx pushes bl1 (fun e he => (hp e he).1) hbl1_ok.1 hbl1_ok.2.1
    have hbl2_len_p : bl2.stack.length = bl1.stack.length + pushes.length :=
      apply_pushes_length ctx pushes bl1 (fun e he => (hp e he).1)
    have hbl2_len_st' : bl2.stack.length = (stateAfter lines n).containers.length := by
      rw [← hst'_eq]
      have hlo_len : bl3.stack.length = bl2.stack.length + (if st'.leaf == .none then 0 else 1) := by
        rw [hbl3_eq]
        have hinfo3 := hinfo.2.2 closes pushes leafEvs hevs hcl (fun e he => (hp e he).1) hlo
        cases hlo with
        | nil =>
          have hlf'_none : st'.leaf = .none := by
            -- leafEvs = [], bl3 = bl2 (all containers), so st'.leaf = .none
            cases hst2 : bl2.stack with
            | nil =>
              have hlen3 := hlen_bl3; rw [hbl3_eq] at hlen3; simp [Bld.applyAll, hst2] at hlen3
              cases h0 : st'.leaf <;> simp [h0] at hlen3 ⊢
            | cons nd2 ns2 =>
              have hck2 : isContainerKind nd2.kind = true := by rw [hst2] at hbl2_ok; exact hbl2_ok.2.1
              cases h0 : st'.leaf with
              | none => rfl
              | _ =>
                have := stackAbs_leaf_top hcorr3 (by rw [h0]; simp) nd2 ns2 (by rw [hbl3_eq]; simpa [Bld.applyAll] using hst2)
                rw [hck2] at this; simp at this
          simp [Bld.applyAll, hlf'_none]
        | atx p0 lv s e _ =>
          have h0 := (hinfo3.2.2.2.2.2.1 p0 lv s e rfl).2.2.1
          rw [← hst'_eq] at h0; rw [h0]; simp [Bld.applyAll, Bld.apply, Bld.attach_length]
        | rule p0 _ =>
          have h0 := (hinfo3.2.2.2.2.2.2.1 p0 rfl).2.1
          rw [← hst'_eq] at h0; rw [h0]; simp [Bld.applyAll, Bld.apply, Bld.attach_length]
        | mathClosed p0 p2 q lo e _ =>
          have h0 := (hinfo3.2.2.2.2.2.2.2.1 p0 p2 q lo e rfl).2.1
          rw [← hst'_eq] at h0; rw [h0]
          simp [Bld.applyAll, Bld.apply, Bld.push, Bld.mapTop, Bld.closeLine, Bld.closeTop, Bld.attach_length, mathLine, closeMath]
        | htmlClosed p0 _ =>
          have h0 := (hinfo3.2.2.2.2.2.2.2.2 p0 rfl).2.1
          rw [← hst'_eq] at h0; rw [h0]
          simp [Bld.applyAll, Bld.apply, Bld.push, Bld.mapTop, Bld.closeLine, Bld.closeTop, Bld.attach_length]
        | para p0 q0 _ =>
          have h0 := (hinfo3.1 p0 q0 rfl).2.1
          rw [← hst'_eq] at h0
          have hne : st'.leaf ≠ .none := by intro h; rw [h] at h0; simp [Leaf.isPara] at h0
          simp [Bld.applyAll, Bld.apply, Bld.push, hne]
        | indented p0 q0 lo _ =>
          have h0 := (hinfo3.2.1 p0 q0 lo rfl).1
          rw [← hst'_eq] at h0; rw [h0]; simp [Bld.applyAll, Bld.apply, Bld.push]
        | fence p0 info _ =>
          obtain ⟨ch, fl, ind, h0⟩ := hinfo3.2.2.1 p0 info rfl
          rw [← hst'_eq] at h0; rw [h0]; simp [Bld.applyAll, Bld.apply, Bld.push]
        | mathOpen p0 p2 q lo _ =>
          have h0 := hinfo3.2.2.2.1 p0 p2 q lo rfl
          rw [← hst'_eq] at h0; rw [h0]; simp [Bld.applyAll, Bld.apply, Bld.push, Bld.mapTop]
        | htmlOpen p0 _ =>
          obtain ⟨h, h0⟩ := hinfo3.2.2.2.2.1 p0 rfl
          rw [← hst'_eq] at h0; rw [h0]; simp [Bld.applyAll, Bld.apply, Bld.push]
      omega
    -- Step 2c: hprev_leaf for apply_leafOpen_leafInv
    have hprev_leaf : ∀ x : Leaf, x ≠ .none → (stateAfter lines n).leaf = x →
        n = 0 ∨ kept lines n < (stateAfter lines n).containers.length ∨
        topAt (stateAfter lines (n - 1)) (stateAfter lines n).containers.length ≠ leafTop x := by
      intro x hx hlf'_x
      by_cases hn0 : n = 0
      · exact Or.inl hn0
      · right
        by_cases hps_ne : 0 < pushes.length
        · left; rw [hK_eq, hcountP, ← hst'_eq]; rw [← hst'_eq] at hbl2_len_st'; omega
        · have hps0 : pushes.length = 0 := by omega
          have hst_prev : stateAfter lines (n - 1) = st := (stateBefore_eq_after_pred lines n (by omega) (by omega)).symm
          rw [hst_prev]
          have hbl2_le_st : (stateAfter lines n).containers.length ≤ st.containers.length := by
            rw [← hbl2_len_st', hbl2_len_p, hps0, Nat.add_zero, hbl1_ok.2.2]
            cases hlf : st.leaf with
            | none => rw [hlf] at hlen_bl; simp at hlen_bl; omega
            | _ =>
              have hcl_pos : 0 < closes.length := List.length_pos_iff.mpr (hlf_cl (by rw [hlf]; intro h; cases h))
              rw [hlf] at hlen_bl; simp at hlen_bl; omega
          by_cases hlt_len : (stateAfter lines n).containers.length < st.containers.length
          · right
            unfold topAt
            have hdrop_ne : st.containers.drop (stateAfter lines n).containers.length ≠ [] := by
              intro h0; have := congrArg List.length h0; simp at this; omega
            cases hd : st.containers.drop (stateAfter lines n).containers.length with
            | nil => exact absurd hd hdrop_ne
            | cons ct _ => cases ct <;> cases x <;> simp [leafTop] at hx ⊢
          · have heq_len : (stateAfter lines n).containers.length = st.containers.length := by omega
            cases hlf : st.leaf with
            | none =>
              right
              rw [heq_len, topAt_eq_leafTop_of_len st st.containers.length rfl, hlf]
              cases x <;> simp [leafTop] at hx ⊢
            | _ =>
              have hlf_ne : st.leaf ≠ .none := by rw [hlf]; intro h; cases h
              have hcl_ne : closes ≠ [] := hlf_cl hlf_ne
              have halc := advance_leaf_close_info st b closes pushes leafEvs hevs hcl
                (fun e he => (hp e he).1) hlo hcl_ne
              rcases halc.1 hlf_ne with hlt_k | htop_ne
              · left; rw [hK_eq, heq_len]; exact hlt_k
              · right
                rw [heq_len, topAt_eq_leafTop_of_len st st.containers.length rfl]
                have htop'_x : topAt (advance st b).1 st.containers.length = leafTop x := by
                  change topAt st' st.containers.length = leafTop x
                  rw [hst'_eq, topAt_eq_leafTop_of_len (stateAfter lines n) st.containers.length heq_len, hlf'_x]
                rw [htop'_x] at htop_ne
                exact htop_ne.symm
    change LeafInv lines (n + 1) bl4
    rw [show bl4 = (bl2.applyAll ctx leafEvs).endLine ctx.le by simp [bl4, hbl3_eq]]
    exact apply_leafOpen_leafInv lines n hn bl2 closes pushes leafEvs
      hbl2_ok.1 hbl2_ok.2 hbl2_len_st' hevs hcl (fun e he => (hp e he).1) hlo hinfo hprev_leaf

private theorem buildFrom_leafInv (lines : List (List Char)) :
    ∀ n ≤ lines.length,
      LeafInv lines n (buildFrom State.init ⟨[], []⟩ 0 (lines.take n))
  | 0, _ => ⟨leavesAtFrom_nil _ _, trivial⟩
  | n + 1, hn => by
    rw [take_succ_of_lt lines n (by omega), buildFrom_append, buildFrom_line]
    have hcorr : stackAbs (buildFrom State.init ⟨[], []⟩ 0 (lines.take n)) = absOf (stateBefore lines n) :=
      prefix_corr lines n
    have hih := buildFrom_leafInv lines n (by omega)
    have hle : (List.take n (List.map List.length lines)).sum + (lines[n]?.getD []).length = lineEnd lines n := by
      simpa [lineStart] using (lineEnd_eq lines n (by omega)).symm
    have hstep := leafInv_step lines n (by omega) _ hcorr hih
    simpa [lineStart, stateBefore, stepAll, textOf, hle] using hstep

theorem t2b_leavesAtFrom_build (lines : List (List Char)) : LeavesAtFrom lines 0 (build lines) := by
  have hinv := buildFrom_leafInv lines lines.length (Nat.le_refl _)
  rw [List.take_length] at hinv
  have hcorr : stackAbs (buildFrom State.init ⟨[], []⟩ 0 lines) = absOf (stateBefore lines lines.length) := by
    simpa [List.take_length] using prefix_corr lines lines.length
  exact closeAll_leafInv_eof lines _ hinv hcorr

theorem t2b_leaf_rules_proof : LeafRules build := fun lines q hmem hp hc =>
  ((t2b_leavesAtFrom_build lines q hmem) hc).1 hp

private theorem mem_forestDepths_of_mem {t : Tree} {p : Nat} : ∀ {ts : List Tree},
    t ∈ ts → (t, p) ∈ forestDepths p ts
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [forestDepths, List.mem_append]
    rcases List.mem_cons.mp h with rfl | hxs
    · left; cases t; simp [Tree.depths]
    · right; exact mem_forestDepths_of_mem hxs

theorem t2b_kind_rules_proof : KindRules build := fun lines t hmem => by
  cases hc : isContainer t.tag with
  | true => exact t2b_top_container_kind_proof lines t hmem hc
  | false =>
    have hmem0 : (t, 0) ∈ forestDepths 0 (build lines) := mem_forestDepths_of_mem hmem
    exact ((t2b_leavesAtFrom_build lines (t, 0) hmem0) hc).2 rfl

end StrataParse.Model
