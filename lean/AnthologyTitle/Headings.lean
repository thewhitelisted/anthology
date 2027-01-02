import AnthologyTitle.Atx

namespace AnthologyTitle

open AnthologyLinks (Bytes Name Volume)
open AnthologyParse.Model (toLines lineText isSpace indentOf nonspace atx nsGo)

theorem asChars_append (a b : Bytes) : asChars (a ++ b) = asChars a ++ asChars b := by
  simp [asChars]

theorem asChars_length (a : Bytes) : (asChars a).length = a.length := by simp [asChars]

theorem asChars_slice (t : Bytes) (a b : Nat) :
    asChars (slice t a b) = ((asChars t).take b).drop a := by
  simp [asChars, slice, List.map_take, List.map_drop]

theorem charOf_inj {a b : UInt8} (h : Char.ofNat a.toNat = Char.ofNat b.toNat) : a = b := by
  have key : ∀ n : Fin 256, (Char.ofNat n.val).toNat = n.val := by decide +kernel
  have h1 := key ⟨a.toNat, a.toNat_lt⟩
  have h2 := key ⟨b.toNat, b.toNat_lt⟩
  simp only at h1 h2
  rw [h, h2] at h1
  exact UInt8.toNat_inj.1 h1.symm

theorem mem_asChars {b : UInt8} {t : Bytes} (h : b ∈ t) : Char.ofNat b.toNat ∈ asChars t :=
  List.mem_map.2 ⟨b, h, rfl⟩

theorem space_byte {b : UInt8} (h : isSpace (Char.ofNat b.toNat) = true) : b = 32 ∨ b = 9 := by
  simp only [isSpace, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact .inl (charOf_inj (b := 32) h)
  · exact .inr (charOf_inj (b := 9) h)

theorem allSpace_all {w : List Char} : w.all isSpace = true ↔ AllSpace w := by
  simp [AllSpace, List.all_eq_true]

theorem nonspace_lead (lead r : List Char) (c : Char) (h : AllSpace lead) (hc : isSpace c = false) :
    (nonspace (lead ++ c :: r) ⟨0, 0, false⟩).1 = lead.length := by
  have := (nsGo_run lead r c 0 0 h hc).1
  simpa [nonspace] using this

theorem indentOf_lead (lead r r' : List Char) (c : Char) (h : AllSpace lead)
    (hc : isSpace c = false) :
    indentOf (lead ++ c :: r') ⟨0, 0, false⟩ = indentOf (lead ++ c :: r) ⟨0, 0, false⟩ := by
  have := (nsGo_run lead r c 0 0 h hc).2 r'
  simp [indentOf, nonspace, this]

structure HeadingLine (w lead gap name tail : List Char) : Prop where
  shape : w = lead ++ '#' :: gap ++ name ++ tail
  lead_space : AllSpace lead
  indent : indentOf w ⟨0, 0, false⟩ < 4
  gap_space : AllSpace gap
  gap_ne : gap ≠ []
  name_ne : name ≠ []
  name_start : ∀ c, name.head? = some c → isSpace c = false
  name_end : EndsPlain isSpace name
  closing : Closing tail

theorem headingOfLine_shape {at_ : Nat} {l : List Char} {h : Heading}
    (hh : headingOfLine .correct at_ l = some h) (hb : (lineText l).all isSpace = false) :
    ∃ lead gap name tail, HeadingLine (lineText l) lead gap name tail ∧
      h = ⟨at_, at_ + (lead.length + 1 + gap.length),
        at_ + (lead.length + 1 + gap.length + name.length), at_ + (lineText l).length⟩ := by
  unfold headingOfLine at hh
  simp only at hh
  generalize lineText l = w at *
  obtain ⟨lead, x, rfl, hlead, hx⟩ := split_start w
  cases x with
  | nil =>
    exfalso
    have : (lead ++ []).all isSpace = true := by rw [List.append_nil]; exact allSpace_all.2 hlead
    rw [this] at hb
    cases hb
  | cons c r =>
    have hc := hx c rfl
    rw [nonspace_lead lead r c hlead hc] at hh
    split at hh
    · cases hh
    · rename_i hi
      split at hh
      · rename_i level start stop ha
        simp only [Policy.correct, Bool.not_true, Bool.or_false, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq, Option.ite_none_right_eq_some, Option.some.injEq] at hh
        obtain ⟨⟨rfl, hlt⟩, rfl⟩ := hh
        obtain ⟨gap, name, tail, hw, hg, hg0, hn0, hns, hnl, ht, rfl, rfl⟩ :=
          atx_shape ha hlt (by simp)
        rw [List.take_left] at hw
        exact ⟨lead, gap, name, tail,
          ⟨hw, hlead, by omega, hg, hg0, hn0, hns, hnl, ht⟩, rfl⟩
      · cases hh

theorem headingOfLine_of_shape {at_ : Nat} {l lead gap name tail : List Char}
    (h : HeadingLine (lineText l) lead gap name tail) (hh : EndsPlain (· == '#') name) :
    headingOfLine .correct at_ l = some ⟨at_, at_ + (lead.length + 1 + gap.length),
      at_ + (lead.length + 1 + gap.length + name.length), at_ + (lineText l).length⟩ := by
  unfold headingOfLine
  simp only
  generalize lineText l = w at *
  obtain ⟨rfl, hlead, hi, hg, hg0, hn0, hns, hnl, ht⟩ := h
  have e1 : lead ++ '#' :: gap ++ name ++ tail = lead ++ '#' :: (gap ++ name ++ tail) := by simp
  have e2 : (nonspace (lead ++ '#' :: gap ++ name ++ tail) ⟨0, 0, false⟩).1 = lead.length := by
    rw [e1]; exact nonspace_lead _ _ _ hlead (by decide)
  have hr : ∀ c, (name ++ tail).head? = some c → isSpace c = false := by
    intro c hc
    apply hns c
    cases name with
    | nil => exact absurd rfl hn0
    | cons x n => simpa using hc
  have e3 := atx_level_one lead gap (name ++ tail) hg hg0 hr
  rw [← List.append_assoc, atxEnd_closing _ name tail hn0 hnl hh ht] at e3
  have hpos := List.length_pos_iff.2 hn0
  rw [e2, e3]
  simp only [Nat.not_le.2 hi, ↓reduceIte, beq_self_eq_true, Bool.true_or, Bool.true_and]
  rw [ite_eq_left (by simp; omega)]
  simp
  omega

def total (ls : List (List Char)) : Nat := (ls.map List.length).sum

theorem total_flatten (ls : List (List Char)) : total ls = ls.flatten.length := by
  simp [total, List.length_flatten]

theorem headingFrom_some {at_ : Nat} {ls : List (List Char)} {h : Heading} :
    headingFrom .correct at_ ls = some h ↔
      ∃ pre l post, ls = pre ++ l :: post ∧ (∀ a ∈ pre, (lineText a).all isSpace = true) ∧
        (lineText l).all isSpace = false ∧
        headingOfLine .correct (at_ + total pre) l = some h := by
  induction ls generalizing at_ with
  | nil => simp [headingFrom]
  | cons l ls ih =>
    rw [headingFrom]
    by_cases hb : (lineText l).all isSpace = true
    · rw [ite_eq_left hb, ih]
      constructor
      · rintro ⟨pre, k, post, rfl, h1, h2, h3⟩
        refine ⟨l :: pre, k, post, rfl, ?_, h2, ?_⟩
        · intro a ha
          rcases List.mem_cons.1 ha with rfl | ha
          · exact hb
          · exact h1 a ha
        · rw [← h3]; congr 1; simp [total]; omega
      · rintro ⟨pre, k, post, he, h1, h2, h3⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at he
          rw [he.1, h2] at hb
          cases hb
        | cons a pre =>
          simp only [List.cons_append, List.cons.injEq] at he
          refine ⟨pre, k, post, he.2, fun a ha => h1 a (by simp [ha]), h2, ?_⟩
          rw [← h3, he.1]; congr 1; simp [total]; omega
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      refine Iff.trans (b := headingOfLine .correct at_ l = some h)
        (by cases headingOfLine .correct at_ l <;> simp [Policy.correct]) ?_
      constructor
      · intro hh
        exact ⟨[], l, ls, rfl, by simp, by simpa using hb, by simpa [total] using hh⟩
      · rintro ⟨pre, k, post, he, h1, h2, h3⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at he
          rw [he.1]; simpa [total] using h3
        | cons a pre =>
          simp only [List.cons_append, List.cons.injEq] at he
          exact absurd (by rw [he.1]; exact h1 a (by simp)) hb

theorem findFence_edit (x post : List (List Char)) {l l' : List Char} (h : isFence l' = isFence l) :
    (x ++ l' :: post).findIdx? isFence = (x ++ l :: post).findIdx? isFence := by
  induction x with
  | nil => simp [List.findIdx?_cons, h]
  | cons a x ih => simp [List.findIdx?_cons, ih]

theorem frontmatterLines_edit (x post : List (List Char)) {l l' : List Char}
    (h : isFence l' = isFence l) :
    frontmatterLines (x ++ l' :: post) = frontmatterLines (x ++ l :: post) := by
  cases x with
  | nil => simp [frontmatterLines, h]
  | cons a x => simp only [List.cons_append, frontmatterLines, findFence_edit x post h]

theorem heading_not_fence {l lead gap name tail : List Char}
    (h : HeadingLine (lineText l) lead gap name tail) : isFence l = false := by
  have hs := h.shape
  cases hl : lead with
  | nil => simp [isFence, hs, hl]
  | cons c r =>
    have hc : isSpace c = true := h.lead_space c (by simp [hl])
    have : c ≠ '-' := by rintro rfl; exact absurd hc (by decide)
    simp [isFence, hs, hl, this]

structure Found (text : Bytes) (h : Heading) (x : List (List Char)) (l : List Char)
    (post : List (List Char)) (lead gap name tail : List Char) : Prop where
  lines : toLines (asChars text) = x ++ l :: post
  fences : frontmatterLines (x ++ l :: post) ≤ x.length
  blank : ∀ a ∈ x.drop (frontmatterLines (x ++ l :: post)), (lineText a).all isSpace = true
  line : HeadingLine (lineText l) lead gap name tail
  at_ : h = ⟨total x, total x + (lead.length + 1 + gap.length),
    total x + (lead.length + 1 + gap.length + name.length), total x + (lineText l).length⟩

theorem firstHeading_found {text : Bytes} {h : Heading}
    (hh : firstHeadingWith .correct text = some h) :
    ∃ x l post lead gap name tail, Found text h x l post lead gap name tail := by
  unfold firstHeadingWith at hh
  simp only [Policy.correct, ↓reduceIte] at hh
  generalize hls : toLines (asChars text) = ls at hh
  obtain ⟨pre, l, post, hd, h1, h2, h3⟩ := headingFrom_some.1 hh
  obtain ⟨lead, gap, name, tail, hl, he⟩ := headingOfLine_shape h3 h2
  have hsplit : ls = (ls.take (frontmatterLines ls) ++ pre) ++ l :: post := by
    rw [List.append_assoc, ← hd, List.take_append_drop]
  have hk : frontmatterLines ls ≤ ls.length := by
    rcases Nat.lt_or_ge ls.length (frontmatterLines ls) with hlt | hge
    · rw [List.drop_eq_nil_of_le (by omega)] at hd
      simp at hd
    · exact hge
  have hlen : (ls.take (frontmatterLines ls)).length = frontmatterLines ls := by simp [hk]
  refine ⟨ls.take (frontmatterLines ls) ++ pre, l, post, lead, gap, name, tail, hls.trans hsplit,
    ?_, ?_, hl, ?_⟩
  · rw [← hsplit]; simp [hk]
  · rw [← hsplit]
    intro a ha
    rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega)] at ha
    exact h1 a (by simpa using ha)
  · rw [he]
    have : total (ls.take (frontmatterLines ls) ++ pre) = frontmatterLength ls + total pre := by
      simp [total, frontmatterLength]
    rw [this]

theorem firstHeading_of {text : Bytes} {x post : List (List Char)} {l lead gap name tail : List Char}
    (hls : toLines (asChars text) = x ++ l :: post)
    (hk : frontmatterLines (x ++ l :: post) ≤ x.length)
    (hb : ∀ a ∈ x.drop (frontmatterLines (x ++ l :: post)), (lineText a).all isSpace = true)
    (hl : HeadingLine (lineText l) lead gap name tail) (hh : EndsPlain (· == '#') name) :
    firstHeadingWith .correct text = some ⟨total x, total x + (lead.length + 1 + gap.length),
      total x + (lead.length + 1 + gap.length + name.length), total x + (lineText l).length⟩ := by
  unfold firstHeadingWith
  simp only [Policy.correct, ↓reduceIte]
  rw [hls]
  generalize hn : frontmatterLines (x ++ l :: post) = k at *
  apply headingFrom_some.2
  refine ⟨x.drop k, l, post, by rw [List.drop_append_of_le_length hk], hb, ?_, ?_⟩
  · cases ha : (lineText l).all isSpace with
    | false => rfl
    | true =>
      have := allSpace_all.1 ha '#' (by rw [hl.shape]; simp)
      exact absurd this (by decide)
  · have : frontmatterLength (x ++ l :: post) + total (x.drop k) = total x := by
      unfold frontmatterLength
      rw [hn, List.take_append_of_le_length hk]
      simp only [total, ← List.sum_append, ← List.map_append, List.take_append_drop]
    rw [this]
    exact headingOfLine_of_shape hl hh

theorem lineText_all_blank {a : List Char} (h : (lineText a).all isSpace = true) :
    ∀ c ∈ a, isSpace c = true ∨ c = '\n' ∨ c = '\r' := by
  induction a with
  | nil => simp
  | cons c r ih =>
    by_cases h1 : c :: r = ['\n']
    · simp_all
    · by_cases h2 : c :: r = ['\r']
      · simp_all
      · by_cases h3 : c :: r = ['\r', '\n']
        · simp_all
        · have e : lineText (c :: r) = c :: lineText r := by
            conv => lhs; unfold lineText
            split
            · contradiction
            · contradiction
            · contradiction
            · contradiction
            · rename_i heq
              cases heq
              rfl
          rw [e, List.all_cons, Bool.and_eq_true] at h
          intro d hd
          rcases List.mem_cons.1 hd with rfl | hd
          · exact .inl h.1
          · exact ih h.2 d hd

end AnthologyTitle
