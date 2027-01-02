import AnthologyTitle.Headings

namespace AnthologyTitle

open AnthologyLinks (Bytes Name Path Volume Scan Note Edit Result Change Move renames rewriteVault
  undoNote undoPath)
open AnthologyParse.Model (toLines lineText isSpace indentOf)

theorem titleHeading_iff {v : Volume} {text : Bytes} {name : Name} {h : Heading} :
    titleHeadingWith .correct v text name = some h ↔
      firstHeadingWith .correct text = some h ∧ v.key [h.name text] = v.key [name] := by
  simp [titleHeadingWith, sameNameWith, Policy.correct, Option.filter_eq_some_iff]

theorem chars_cut {t : Bytes} {x y z : List Char} {a b : Nat} (h : asChars t = x ++ y ++ z)
    (ha : a = x.length) (hb : b = x.length + y.length) : asChars (slice t a b) = y := by
  subst ha hb
  rw [asChars_slice, h, show x.length + y.length = (x ++ y).length by simp, List.take_left,
    List.drop_left]

theorem text_of_found {text : Bytes} {h : Heading} {x l post lead gap name tail}
    (f : Found text h x l post lead gap name tail) :
    ∃ e, l = lineText l ++ e ∧
      asChars text = x.flatten ++ (lead ++ '#' :: gap ++ name ++ tail ++ e) ++ post.flatten := by
  obtain ⟨w, e, hl, hn, he, _⟩ := toLines_edit f.lines
  have hw : lineText l = w := by rw [hl, lineText_line hn he]
  refine ⟨e, by rw [hw]; exact hl, ?_⟩
  rw [← f.line.shape, hw, ← hl, ← flatten_toLines (asChars text), f.lines]
  simp

theorem marker_of_space {t : Bytes} (h : AllSpace (asChars t)) :
    t.all isMarkerByte = true ∧ t.count 35 = 0 := by
  have hb : ∀ b ∈ t, b = 32 ∨ b = 9 := fun b hb => space_byte (h _ (mem_asChars hb))
  constructor
  · rw [List.all_eq_true]
    intro b hm
    rcases hb b hm with rfl | rfl <;> rfl
  · rw [List.count_eq_zero]
    intro hm
    rcases hb 35 hm with h | h <;> cases h

theorem asChars_split {t : Bytes} {a b : List Char} (h : asChars t = a ++ b) :
    ∃ x y, t = x ++ y ∧ asChars x = a ∧ asChars y = b := by
  obtain ⟨x, y, rfl, h1, h2⟩ := List.map_eq_append_iff.1 h
  exact ⟨x, y, rfl, h1, h2⟩

theorem marker_of_hash {t : Bytes} (h : AllHash (asChars t)) : t.all isMarkerByte = true := by
  rw [List.all_eq_true]
  intro b hb
  have := h _ (mem_asChars hb)
  rw [charOf_inj (b := 35) this]
  rfl

theorem hidden_line_is_only_the_title : HiddenLineIsOnlyTheTitle .correct := by
  intro v text name h hh
  obtain ⟨hf, hkey⟩ := titleHeading_iff.1 hh
  obtain ⟨x, l, post, lead, gap, nm, tail, f⟩ := firstHeading_found hf
  obtain ⟨e, hle, ht⟩ := text_of_found f
  have hlen := congrArg List.length ht
  rw [asChars_length] at hlen
  have hsh := congrArg List.length f.line.shape
  have hpos := List.length_pos_iff.2 f.line.name_ne
  have htot := total_flatten x
  have hsum : x.flatten.length = (x.map List.length).sum := List.length_flatten
  simp only [List.length_append, List.length_cons] at hlen hsh
  have c1 : asChars (slice text h.line h.start) = lead ++ '#' :: gap := by
    apply chars_cut (x := x.flatten) (z := nm ++ tail ++ e ++ post.flatten) (by rw [ht]; simp)
    · rw [f.at_]; exact htot
    · rw [f.at_]; simp; omega
  have c2 : asChars (slice text h.stop h.lineStop) = tail := by
    apply chars_cut (x := x.flatten ++ (lead ++ '#' :: gap ++ nm)) (z := e ++ post.flatten)
      (by rw [ht]; simp)
    · rw [f.at_]; simp; omega
    · rw [f.at_]; simp; omega
  obtain ⟨b1, b2, hb, hb1, hb2⟩ := asChars_split c1
  have hb3 : asChars b2 = ['#'] ++ gap := hb2
  obtain ⟨b3, b4, rfl, hb3, hb4⟩ := asChars_split hb3
  have b3e : b3 = [35] := by
    cases b3 with
    | nil => simp [asChars] at hb3
    | cons c r =>
      simp only [asChars, List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at hb3
      rw [hb3.2, charOf_inj (b := 35) hb3.1]
  have m1 := marker_of_space (t := b1) (by rw [hb1]; exact f.line.lead_space)
  have m2 := marker_of_space (t := b4) (by rw [hb4]; exact f.line.gap_space)
  refine ⟨?_, ?_, ?_, ?_, hkey, ?_, ?_, ?_⟩
  · rw [f.at_]; simp
  · rw [f.at_]; simp; omega
  · rw [f.at_]; simp; omega
  · rw [f.at_]; simp; omega
  · rw [hb, b3e]; simp only [List.all_append, m1.1, m2.1]; rfl
  · rw [hb, b3e]; simp only [List.count_append, m1.2, m2.2]; rfl
  · obtain ⟨a, m, z, htail, ha, hm, hz, _⟩ := f.line.closing.parts
    rw [htail] at c2
    obtain ⟨p, q, hp, hp1, hp2⟩ := asChars_split c2
    obtain ⟨p1, p2, rfl, hp3, hp4⟩ := asChars_split hp1
    rw [hp]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨(marker_of_space (by rw [hp3]; exact ha)).1, marker_of_hash (by rw [hp4]; exact hm)⟩,
      (marker_of_space (by rw [hp2]; exact hz)).1⟩

theorem only_blank_lines_above_the_title : OnlyBlankLinesAboveTheTitle .correct := by
  intro v text name h hh
  obtain ⟨x, l, post, lead, gap, nm, tail, f⟩ := firstHeading_found (titleHeading_iff.1 hh).1
  obtain ⟨e, hle, ht⟩ := text_of_found f
  generalize hk : frontmatterLines (x ++ l :: post) = k at *
  have hkx : k ≤ x.length := by rw [← hk]; exact f.fences
  have hfm : frontmatterLength (toLines (asChars text)) = total (x.take k) := by
    rw [f.lines, frontmatterLength, hk, List.take_append_of_le_length hkx]; rfl
  have hx : x.flatten = (x.take k).flatten ++ (x.drop k).flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  have hline : h.line = (x.take k).flatten.length + (x.drop k).flatten.length := by
    rw [f.at_]
    simp only [total_flatten]
    rw [← List.length_append, ← hx]
  rw [hfm, total_flatten]
  refine ⟨by omega, ?_⟩
  have c : asChars (slice text (x.take k).flatten.length h.line) = (x.drop k).flatten :=
    chars_cut (z := (lead ++ '#' :: gap ++ nm ++ tail ++ e) ++ post.flatten)
      (by rw [ht, hx]; simp) rfl hline
  rw [List.all_eq_true]
  intro b hb
  have hm := mem_asChars hb
  rw [c] at hm
  obtain ⟨a, ha, hba⟩ := List.mem_flatten.1 hm
  rcases lineText_all_blank (f.blank a (by rw [hk]; exact ha)) _ hba with h1 | h1 | h1
  · rcases space_byte h1 with rfl | rfl <;> rfl
  · rw [charOf_inj (b := 10) h1]; rfl
  · rw [charOf_inj (b := 13) h1]; rfl

theorem plain_chars {stem : Name} (h : PlainName stem) :
    NoBreak (asChars stem) ∧ asChars stem ≠ [] ∧
    (∀ c, (asChars stem).head? = some c → isSpace c = false) ∧
    EndsPlain isSpace (asChars stem) ∧ EndsPlain (· == '#') (asChars stem) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have sp : ∀ b ∈ stem, b ≠ 32 → isSpace (Char.ofNat b.toNat) = false := by
    intro b hb hne
    cases hs : isSpace (Char.ofNat b.toNat) with
    | false => rfl
    | true =>
      rcases space_byte hs with rfl | rfl
      · exact absurd rfl hne
      · exact absurd (h4 _ hb) (by decide)
  refine ⟨?_, by simpa [asChars] using h0, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
    constructor
    · intro e; rw [charOf_inj (b := 10) e] at hb; exact absurd (h4 _ hb) (by decide)
    · intro e; rw [charOf_inj (b := 13) e] at hb; exact absurd (h4 _ hb) (by decide)
  · intro c hc
    simp only [asChars, List.head?_map, Option.map_eq_some_iff] at hc
    obtain ⟨b, hb, rfl⟩ := hc
    exact sp b (List.mem_of_head? hb) (by rintro rfl; exact h1 hb)
  · intro c hc
    simp only [asChars, List.getLast?_map, Option.map_eq_some_iff] at hc
    obtain ⟨b, hb, rfl⟩ := hc
    exact sp b (List.mem_of_getLast? hb) (by rintro rfl; exact h2 hb)
  · intro c hc
    simp only [asChars, List.getLast?_map, Option.map_eq_some_iff] at hc
    obtain ⟨b, hb, rfl⟩ := hc
    simp only [beq_eq_false_iff_ne]
    intro e
    rw [charOf_inj (b := 35) e] at hb
    simp [endsWithHash, hb] at h3

theorem slice_replaced (t stem : Bytes) (a b : Nat) (ha : a ≤ t.length) :
    slice (t.take a ++ stem ++ t.drop b) a (a + stem.length) = stem := by
  have h1 : (t.take a).length = a := by simp [ha]
  have h2 : a + stem.length = (t.take a ++ stem).length := by simp [h1]
  unfold slice
  rw [h2, List.take_left]
  exact List.drop_left' h1

theorem edited_heading {text : Bytes} {h : Heading} {stem : Name}
    (hf : firstHeadingWith .correct text = some h) (hp : PlainName stem) :
    ∃ k, firstHeadingWith .correct (text.take h.start ++ stem ++ text.drop h.stop) = some k ∧
      k.name (text.take h.start ++ stem ++ text.drop h.stop) = stem := by
  obtain ⟨x, l, post, lead, gap, nm, tail, f⟩ := firstHeading_found hf
  obtain ⟨e, hle, ht⟩ := text_of_found f
  obtain ⟨p1, p2, p3, p4, p5⟩ := plain_chars hp
  obtain ⟨w, e', hl, hn, he, hall⟩ := toLines_edit f.lines
  have hw : lineText l = w := by rw [hl, lineText_line hn he]
  have hee : e' = e := List.append_cancel_left (hl.symm.trans (by rw [← hw]; exact hle))
  subst hee
  have hws := f.line.shape
  rw [hw] at hws
  let w' := lead ++ '#' :: gap ++ asChars stem ++ tail
  have hn' : NoBreak w' := by
    intro c hc
    simp only [w', List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact hn c (by rw [hws]; simp only [List.mem_append]; exact .inl (.inl hc))
    · exact p1 c hc
    · exact hn c (by rw [hws]; simp only [List.mem_append]; exact .inr hc)
  have hhead : w'.head? = w.head? := by
    rw [hws]; simp only [w']
    cases lead <;> simp
  have hlines := hall w' hn' (by rw [hws]; simp) (by simp [w']) hhead
  have hline' : lineText (w' ++ e') = w' := lineText_line hn' he
  have htot := total_flatten x
  have hsum : x.flatten.length = (x.map List.length).sum := List.length_flatten
  have hst : h.start = (x.flatten ++ (lead ++ '#' :: gap)).length := by rw [f.at_]; simp; omega
  have hsp : h.stop = (x.flatten ++ (lead ++ '#' :: gap) ++ nm).length := by
    rw [f.at_]; simp; omega
  have t1 : asChars (text.take h.start) = x.flatten ++ (lead ++ '#' :: gap) := by
    rw [asChars, List.map_take, ← asChars, ht, hst]
    rw [show x.flatten ++ (lead ++ '#' :: gap ++ nm ++ tail ++ e') ++ post.flatten =
      (x.flatten ++ (lead ++ '#' :: gap)) ++ (nm ++ tail ++ e' ++ post.flatten) by simp,
      List.take_left]
  have t2 : asChars (text.drop h.stop) = tail ++ e' ++ post.flatten := by
    rw [asChars, List.map_drop, ← asChars, ht, hsp]
    rw [show x.flatten ++ (lead ++ '#' :: gap ++ nm ++ tail ++ e') ++ post.flatten =
      (x.flatten ++ (lead ++ '#' :: gap) ++ nm) ++ (tail ++ e' ++ post.flatten) by simp,
      List.drop_left]
  have hafter : asChars (text.take h.start ++ stem ++ text.drop h.stop) =
      x.flatten ++ (w' ++ e') ++ post.flatten := by
    rw [asChars_append, asChars_append, t1, t2]; simp [w']
  have hl' : HeadingLine (lineText (w' ++ e')) lead gap (asChars stem) tail := by
    rw [hline']
    refine ⟨rfl, f.line.lead_space, ?_, f.line.gap_space, f.line.gap_ne, p2, p3, p4, f.line.closing⟩
    have hi := f.line.indent
    rw [f.line.shape] at hi
    rw [show lead ++ '#' :: gap ++ nm ++ tail = lead ++ '#' :: (gap ++ nm ++ tail) by simp] at hi
    rw [show w' = lead ++ '#' :: (gap ++ asChars stem ++ tail) by simp [w'],
      indentOf_lead lead (gap ++ nm ++ tail) _ '#' f.line.lead_space (by decide)]
    exact hi
  have hfence : isFence (w' ++ e') = isFence l := by
    rw [heading_not_fence hl', heading_not_fence f.line]
  have hk := frontmatterLines_edit x post hfence
  have res := firstHeading_of (x := x) (post := post) (l := w' ++ e') (hafter ▸ hlines)
    (by rw [hk]; exact f.fences) (by rw [hk]; exact f.blank) hl' p5
  refine ⟨_, res, ?_⟩
  have hle : h.start ≤ text.length := by
    have := congrArg List.length ht
    rw [asChars_length] at this
    rw [this, hst]; simp
  have := slice_replaced text stem h.start h.stop hle
  rw [f.at_] at this ⊢
  simpa [Heading.name, asChars_length, Nat.add_assoc] using this

theorem plain_names_always_fit : PlainNamesAlwaysFit .correct := by
  intro v text name stem h hh hp
  obtain ⟨k, hk, hkn⟩ := edited_heading (titleHeading_iff.1 hh).1 hp
  have : titleHeadingWith .correct v (text.take h.start ++ stem ++ text.drop h.stop) stem = some k :=
    titleHeading_iff.2 ⟨hk, congrArg (fun n => v.key [n]) hkn⟩
  simp only [editHeadingWith, replaceHeading, Policy.correct, ↓reduceIte] at this ⊢
  rw [this, Option.map_some, hkn]
  simp

theorem title_edit_keeps_other_bytes : TitleEditKeepsOtherBytes .correct := by
  intro v text after name stem h _ he
  simp only [editHeadingWith, replaceHeading, Policy.correct, ↓reduceIte, Bool.not_true,
    Bool.false_and, Bool.false_eq_true] at he
  split at he
  · cases he
  · exact (Option.some.inj he).symm

theorem title_edit_matches_again : TitleEditMatchesAgain .correct := by
  intro v text after name stem h _ he
  have hk := title_edit_keeps_other_bytes v text after name stem h ‹_› he
  simp only [editHeadingWith, replaceHeading, Policy.correct, ↓reduceIte, Bool.not_true,
    Bool.false_and, Bool.false_eq_true, Bool.true_and] at he
  split at he
  · cases he
  · rename_i hc
    rw [← hk] at hc
    simp only [bne_iff_ne, ne_eq, Decidable.not_not, Option.map_eq_some_iff] at hc
    exact hc

theorem line_ne_nil {s : List Char} {a : List Char} (h : a ∈ toLines s) : a ≠ [] := by
  induction hl : s.length using Nat.strongRecOn generalizing s with
  | _ n ih =>
    by_cases hs : s = []
    · subst hs; simp [toLines_nil] at h
    · have hlt := AnthologyParse.Model.breakLine_shorter s hs
      rw [toLines_step hs] at h
      rcases List.mem_cons.1 h with rfl | h
      · intro h0
        have e := congrArg List.length (AnthologyParse.Model.breakLine_append s)
        rw [h0] at e
        simp at e
        omega
      · exact ih _ (by omega) h rfl

theorem take_all_of_sum {ls : List (List Char)} {k : Nat} (hne : ∀ a ∈ ls, a ≠ [])
    (h : ((ls.take k).map List.length).sum = (ls.map List.length).sum) : ls.length ≤ k := by
  induction ls generalizing k with
  | nil => simp
  | cons a ls ih =>
    have ha := List.length_pos_iff.2 (hne a (by simp))
    cases k with
    | zero => simp at h; omega
    | succ k =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at h
      have := ih (k := k) (fun b hb => hne b (by simp [hb])) (by omega)
      simp; omega

theorem frontmatterLines_prefix {ls rest : List (List Char)}
    (h : ls.length ≤ frontmatterLines ls) (h0 : ls ≠ []) :
    frontmatterLines (ls ++ rest) = ls.length := by
  cases ls with
  | nil => exact absurd rfl h0
  | cons a ls =>
    simp only [frontmatterLines, List.cons_append] at h ⊢
    split at h
    · rename_i hf
      rw [ite_eq_left hf]
      cases hi : ls.findIdx? isFence with
      | none => rw [hi] at h; simp at h
      | some i =>
        rw [hi] at h
        have := (List.findIdx?_eq_some_iff_findIdx_eq.1 hi).1
        simp only [List.length_cons] at h ⊢
        rw [List.findIdx?_append, hi]
        simp; omega
    · simp at h

theorem own_headings_are_found : OwnHeadingsAreFound .correct := by
  intro v front stem name body hfront hp hkey
  obtain ⟨p1, p2, p3, p4, p5⟩ := plain_chars hp
  let w := '#' :: ' ' :: asChars stem
  have hw : NoBreak w := by
    intro c hc
    simp only [w, List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · decide
    · decide
    · exact p1 c hc
  have hrest : toLines (w ++ ['\n'] ++ asChars body) = (w ++ ['\n']) :: toLines (asChars body) :=
    toLines_line hw .lf (by simp) (by simp) (by simp)
  have htext : asChars (front ++ [35, 32] ++ stem ++ [10] ++ body) =
      asChars front ++ (w ++ ['\n'] ++ asChars body) := by
    simp only [asChars_append, w]
    simp [asChars]
  have hlt : lineText (w ++ ['\n']) = w := lineText_line hw .lf
  have hl : HeadingLine (lineText (w ++ ['\n'])) [] [' '] (asChars stem) [] := by
    rw [hlt]
    refine ⟨by simp [w], by simp [AllSpace], ?_, by simp [AllSpace, isSpace], by simp, p2, p3, p4,
      ⟨[], [], [], rfl, by simp [AllSpace], by simp [AllHash], by simp [AllSpace], by simp⟩⟩
    have := indentOf_lead [] [] (' ' :: asChars stem) '#' (by simp [AllSpace]) (by decide)
    simp only [List.nil_append] at this
    simp only [w]
    rw [this]
    decide
  have hnf := heading_not_fence hl
  have hx : ∃ x, toLines (asChars (front ++ [35, 32] ++ stem ++ [10] ++ body)) =
      x ++ (w ++ ['\n']) :: toLines (asChars body) ∧ total x = front.length ∧
      frontmatterLines (x ++ (w ++ ['\n']) :: toLines (asChars body)) = x.length := by
    rcases hfront with rfl | ⟨hlast, hlen⟩
    · exact ⟨[], by rw [htext]; simpa [asChars] using hrest, rfl, by simp [frontmatterLines, hnf]⟩
    · refine ⟨toLines (asChars front), ?_, ?_, ?_⟩
      · rw [htext, toLines_append _ (by simp [asChars, List.getLast?_map, hlast]), hrest]
      · rw [total_flatten, flatten_toLines, asChars_length]
      · have hne : ∀ a ∈ toLines (asChars front), a ≠ [] := by
          intro a ha
          exact line_ne_nil ha
        have hk := take_all_of_sum hne (k := frontmatterLines (toLines (asChars front)))
          (by rw [← frontmatterLength, hlen, ← asChars_length front, ← flatten_toLines (asChars front),
            List.length_flatten, flatten_toLines])
        exact frontmatterLines_prefix hk (by
          intro h0
          have := flatten_toLines (asChars front)
          rw [h0] at this
          have := congrArg List.length this
          simp [asChars_length] at this
          rw [List.length_eq_zero_iff.1 this.symm] at hlast
          simp at hlast)
  obtain ⟨x, h1, h2, h3⟩ := hx
  have res := firstHeading_of h1 (by omega) (by rw [h3]; simp) hl p5
  rw [Option.isSome_iff_exists]
  refine ⟨_, titleHeading_iff.2 ⟨res, ?_⟩⟩
  rw [← hkey]
  congr 2
  have := slice_replaced (front ++ [35, 32] ++ ([10] ++ body)) stem (front.length + 2)
    (front.length + 2) (by simp)
  have e1 : (front ++ [35, 32] ++ ([10] ++ body)).take (front.length + 2) = front ++ [35, 32] :=
    List.take_left' (by simp)
  have e2 : (front ++ [35, 32] ++ ([10] ++ body)).drop (front.length + 2) = [10] ++ body :=
    List.drop_left' (by simp)
  rw [e1, e2] at this
  simpa [Heading.name, h2, asChars_length, Nat.add_assoc] using this

end AnthologyTitle
