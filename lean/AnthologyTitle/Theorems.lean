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

theorem beforeHashes_split (stem : Name) :
    ∃ hashes, stem = beforeHashes stem ++ hashes ∧ (∀ b ∈ hashes, b = 35) ∧
      (beforeHashes stem).getLast? ≠ some 35 := by
  refine ⟨(stem.reverse.takeWhile (· == 35)).reverse, ?_, ?_, ?_⟩
  · rw [beforeHashes, ← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  · intro b hb
    have := List.all_eq_true.1 (List.all_takeWhile (p := (· == 35)) (l := stem.reverse)) b
      (List.mem_reverse.1 hb)
    simpa using this
  · rw [beforeHashes, List.getLast?_reverse]
    intro h
    have := List.head?_dropWhile_not (· == (35 : UInt8)) stem.reverse
    rw [h] at this
    simp at this

theorem ends_of_last {t : Bytes} {test : Char → Bool}
    (h : ∀ b, t.getLast? = some b → test (Char.ofNat b.toNat) = false) :
    EndsPlain test (asChars t) := by
  intro c hc
  simp only [asChars, List.getLast?_map, Option.map_eq_some_iff] at hc
  obtain ⟨b, hb, rfl⟩ := hc
  exact h b hb

theorem not_space {b : UInt8} (h1 : b ≠ 32) (h2 : b ≠ 9) :
    isSpace (Char.ofNat b.toNat) = false := by
  cases hs : isSpace (Char.ofNat b.toNat) with
  | false => rfl
  | true => exact (space_byte hs).elim (fun h => absurd h h1) (fun h => absurd h h2)

theorem not_closed {stem : Name} (h0 : stem ≠ []) (h1 : stem.getLast? ≠ some 32)
    (h2 : stem.getLast? ≠ some 9) (h3 : closesHeading stem = false) :
    NotClosed (asChars stem) := by
  obtain ⟨hashes, hs, hh, hl⟩ := beforeHashes_split stem
  have hplain : EndsPlain (· == '#') (asChars (beforeHashes stem)) := by
    apply ends_of_last
    intro b hb
    simp only [beq_eq_false_iff_ne]
    intro e
    rw [charOf_inj (b := 35) e] at hb
    exact hl hb
  have hall : AllHash (asChars hashes) := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
    rw [hh b hb]; rfl
  have key : beforeHashes stem ≠ [] ∧ (beforeHashes stem).getLast? ≠ some 32 ∧
      (beforeHashes stem).getLast? ≠ some 9 := by
    by_cases hn : hashes = []
    · rw [hn, List.append_nil] at hs
      rw [← hs]; exact ⟨h0, h1, h2⟩
    · have he : endsWithHash stem = true := by
        obtain ⟨y, c, hy⟩ := (List.eq_nil_or_concat hashes).resolve_left hn
        have hc := hh c (by simp [hy])
        unfold endsWithHash
        rw [hs, hy]; simp [hc]
      simp only [closesHeading, he, Bool.true_and, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
        List.isEmpty_eq_false_iff] at h3
      exact ⟨h3.1.1, h3.1.2, h3.2⟩
  refine ⟨asChars (beforeHashes stem), asChars hashes, ?_, hall, by simpa [asChars] using key.1, ?_,
    hplain⟩
  · rw [← asChars_append, ← hs]
  · apply ends_of_last
    intro b hb
    exact not_space (by rintro rfl; exact key.2.1 hb) (by rintro rfl; exact key.2.2 hb)

theorem plain_chars {stem : Name} (h : PlainName stem) :
    NoBreak (asChars stem) ∧ asChars stem ≠ [] ∧
    (∀ c, (asChars stem).head? = some c → isSpace c = false) ∧
    EndsPlain isSpace (asChars stem) ∧ NotClosed (asChars stem) := by
  obtain ⟨h0, h1, h1', h2, h2', h3, h4⟩ := h
  refine ⟨?_, by simpa [asChars] using h0, ?_, ?_, not_closed h0 h2 h2' h3⟩
  · intro c hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
    constructor
    · intro e; exact (h4 _ hb).1 (charOf_inj (b := 10) e)
    · intro e; exact (h4 _ hb).2 (charOf_inj (b := 13) e)
  · intro c hc
    simp only [asChars, List.head?_map, Option.map_eq_some_iff] at hc
    obtain ⟨b, hb, rfl⟩ := hc
    exact not_space (by rintro rfl; exact h1 hb) (by rintro rfl; exact h1' hb)
  · apply ends_of_last
    intro b hb
    exact not_space (by rintro rfl; exact h2 hb) (by rintro rfl; exact h2' hb)

theorem closing_noBreak {name tail : List Char} (h : Closing name tail) : NoBreak tail := by
  obtain ⟨a, m, z, rfl, ha, hm, hz, _⟩ := h.parts
  have sp : ∀ {l}, AllSpace l → NoBreak l := fun hl c hc =>
    ⟨by rintro rfl; exact absurd (hl _ hc) (by decide),
      by rintro rfl; exact absurd (hl _ hc) (by decide)⟩
  intro c hc
  simp only [List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · exact sp ha c hc
  · rw [hm c hc]; exact ⟨by decide, by decide⟩
  · exact sp hz c hc

theorem slice_replaced (t stem : Bytes) (a b : Nat) (ha : a ≤ t.length) :
    slice (t.take a ++ stem ++ t.drop b) a (a + stem.length) = stem := by
  have h1 : (t.take a).length = a := by simp [ha]
  have h2 : a + stem.length = (t.take a ++ stem).length := by simp [h1]
  unfold slice
  rw [h2, List.take_left]
  exact List.drop_left' h1

theorem edited_line {text : Bytes} {h : Heading} {stem rest : Bytes}
    (hf : firstHeadingWith .correct text = some h) (p1 : NoBreak (asChars stem))
    (p2 : asChars stem ≠ []) (p3 : ∀ c, (asChars stem).head? = some c → isSpace c = false)
    (p4 : EndsPlain isSpace (asChars stem)) (hc : Closing (asChars stem) (asChars rest)) :
    ∃ k, firstHeadingWith .correct
        (text.take h.start ++ (stem ++ rest) ++ text.drop h.lineStop) = some k ∧
      k.start = h.start ∧ k.stop = h.start + stem.length ∧
      k.lineStop = h.start + stem.length + rest.length ∧
      k.name (text.take h.start ++ (stem ++ rest) ++ text.drop h.lineStop) = stem := by
  obtain ⟨x, l, post, lead, gap, nm, tail, f⟩ := firstHeading_found hf
  obtain ⟨e, hle, ht⟩ := text_of_found f
  obtain ⟨w, e', hl, hn, he, hall⟩ := toLines_edit f.lines
  have hw : lineText l = w := by rw [hl, lineText_line hn he]
  have hee : e' = e := List.append_cancel_left (hl.symm.trans (by rw [← hw]; exact hle))
  subst hee
  have hws := f.line.shape
  rw [hw] at hws
  let w' := lead ++ '#' :: gap ++ asChars stem ++ asChars rest
  have hn' : NoBreak w' := by
    intro c hc'
    simp only [w', List.mem_append] at hc'
    rcases hc' with (hc' | hc') | hc'
    · exact hn c (by rw [hws]; simp only [List.mem_append]; exact .inl (.inl hc'))
    · exact p1 c hc'
    · exact closing_noBreak hc c hc'
  have hhead : w'.head? = w.head? := by
    rw [hws]; simp only [w']
    cases lead <;> simp
  have hlines := hall w' hn' (by rw [hws]; simp) (by simp [w']) hhead
  have hline' : lineText (w' ++ e') = w' := lineText_line hn' he
  have htot := total_flatten x
  have hsum : x.flatten.length = (x.map List.length).sum := List.length_flatten
  have hst : h.start = (x.flatten ++ (lead ++ '#' :: gap)).length := by rw [f.at_]; simp; omega
  have hsp : h.lineStop = (x.flatten ++ (lead ++ '#' :: gap ++ nm ++ tail)).length := by
    rw [f.at_, List.length_append, ← f.line.shape]
    simp only [htot]
  have t1 : asChars (text.take h.start) = x.flatten ++ (lead ++ '#' :: gap) := by
    rw [asChars, List.map_take, ← asChars, ht, hst]
    rw [show x.flatten ++ (lead ++ '#' :: gap ++ nm ++ tail ++ e') ++ post.flatten =
      (x.flatten ++ (lead ++ '#' :: gap)) ++ (nm ++ tail ++ e' ++ post.flatten) by simp,
      List.take_left]
  have t2 : asChars (text.drop h.lineStop) = e' ++ post.flatten := by
    rw [asChars, List.map_drop, ← asChars, ht, hsp]
    rw [show x.flatten ++ (lead ++ '#' :: gap ++ nm ++ tail ++ e') ++ post.flatten =
      (x.flatten ++ (lead ++ '#' :: gap ++ nm ++ tail)) ++ (e' ++ post.flatten) by simp,
      List.drop_left]
  have hafter : asChars (text.take h.start ++ (stem ++ rest) ++ text.drop h.lineStop) =
      x.flatten ++ (w' ++ e') ++ post.flatten := by
    rw [asChars_append, asChars_append, asChars_append, t1, t2]; simp [w']
  have hl' : HeadingLine (lineText (w' ++ e')) lead gap (asChars stem) (asChars rest) := by
    rw [hline']
    refine ⟨rfl, f.line.lead_space, ?_, f.line.gap_space, f.line.gap_ne, p2, p3, p4, hc⟩
    have hi := f.line.indent
    rw [f.line.shape] at hi
    rw [show lead ++ '#' :: gap ++ nm ++ tail = lead ++ '#' :: (gap ++ nm ++ tail) by simp] at hi
    rw [show w' = lead ++ '#' :: (gap ++ asChars stem ++ asChars rest) by simp [w'],
      indentOf_lead lead (gap ++ nm ++ tail) _ '#' f.line.lead_space (by decide)]
    exact hi
  have hfence : isFence (w' ++ e') = isFence l := by
    rw [heading_not_fence hl', heading_not_fence f.line]
  have hk := frontmatterLines_edit x post hfence
  have res := firstHeading_of (x := x) (post := post) (l := w' ++ e') (hafter ▸ hlines)
    (by rw [hk]; exact f.fences) (by rw [hk]; exact f.blank) hl'
  have hle : h.start ≤ text.length := by
    have := congrArg List.length ht
    rw [asChars_length] at this
    rw [this, hst]; simp
  have hs : h.start = total x + (lead.length + 1 + gap.length) := by rw [f.at_]
  refine ⟨_, res, hs.symm, by simp only [hs, asChars_length]; omega, ?_, ?_⟩
  · simp only [hline', hs, w', List.length_append, List.length_cons, asChars_length]; omega
  · have hh : (text.take h.start).length = h.start := by simp [hle]
    have e2 : slice (text.take h.start ++ (stem ++ rest) ++ text.drop h.lineStop) h.start
        (h.start + stem.length) = stem := by
      unfold slice
      rw [show text.take h.start ++ (stem ++ rest) ++ text.drop h.lineStop =
        (text.take h.start ++ stem) ++ (rest ++ text.drop h.lineStop) by simp,
        List.take_left' (by simp [hle]), List.drop_left' hh]
    rw [hs] at e2
    simpa only [Heading.name, hs, asChars_length, Nat.add_assoc] using e2

theorem closing_of_slice {text : Bytes} {h : Heading}
    (hf : firstHeadingWith .correct text = some h) :
    NoBreak (asChars (h.name text)) ∧ asChars (h.name text) ≠ [] ∧
    (∀ c, (asChars (h.name text)).head? = some c → isSpace c = false) ∧
    EndsPlain isSpace (asChars (h.name text)) ∧
    Closing (asChars (h.name text)) (asChars (slice text h.stop h.lineStop)) ∧
    text.drop h.stop = slice text h.stop h.lineStop ++ text.drop h.lineStop := by
  obtain ⟨x, l, post, lead, gap, nm, tail, f⟩ := firstHeading_found hf
  obtain ⟨e, hle, ht⟩ := text_of_found f
  obtain ⟨w, e', hl, hn, he, _⟩ := toLines_edit f.lines
  have hw : lineText l = w := by rw [hl, lineText_line hn he]
  have hws := f.line.shape
  rw [hw] at hws
  have htot := total_flatten x
  have hsum : x.flatten.length = (x.map List.length).sum := List.length_flatten
  have hlen : (lineText l).length = lead.length + 1 + gap.length + nm.length + tail.length := by
    rw [f.line.shape]; simp; omega
  have c1 : asChars (h.name text) = nm := by
    apply chars_cut (x := x.flatten ++ (lead ++ '#' :: gap)) (z := tail ++ e ++ post.flatten)
      (by rw [ht]; simp)
    · rw [f.at_]; simp; omega
    · rw [f.at_]; simp; omega
  have c2 : asChars (slice text h.stop h.lineStop) = tail := by
    apply chars_cut (x := x.flatten ++ (lead ++ '#' :: gap ++ nm)) (z := e ++ post.flatten)
      (by rw [ht]; simp)
    · rw [f.at_]; simp; omega
    · rw [f.at_]; simp; omega
  rw [c1, c2]
  refine ⟨?_, f.line.name_ne, f.line.name_start, f.line.name_end, f.line.closing, ?_⟩
  · intro c hc
    exact hn c (by rw [hws]; simp [hc])
  · have hsl : h.stop ≤ h.lineStop := by rw [f.at_]; simp only; omega
    have := List.take_append_drop (h.lineStop - h.stop) (text.drop h.stop)
    rw [List.drop_drop, show h.stop + (h.lineStop - h.stop) = h.lineStop by omega] at this
    rw [slice, List.drop_take]
    exact this.symm

theorem edited_heading {text : Bytes} {h : Heading} {stem : Name}
    (hf : firstHeadingWith .correct text = some h) (hp : PlainName stem) :
    ∃ k, firstHeadingWith .correct (text.take h.start ++ stem ++ text.drop h.stop) = some k ∧
      k.name (text.take h.start ++ stem ++ text.drop h.stop) = stem := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := plain_chars hp
  obtain ⟨_, _, _, _, ⟨a, m, z, ht, ha, hm, hz, hma, _⟩, hdrop⟩ := closing_of_slice hf
  obtain ⟨k, hk, _, _, _, hn⟩ := edited_line (rest := slice text h.stop h.lineStop) hf p1 p2 p3 p4
    ⟨a, m, z, ht, ha, hm, hz, hma, fun _ => p5⟩
  have e : text.take h.start ++ stem ++ text.drop h.stop =
      text.take h.start ++ (stem ++ slice text h.stop h.lineStop) ++ text.drop h.lineStop := by
    rw [hdrop]; simp
  exact ⟨k, by rw [e]; exact hk, by rw [e]; exact hn⟩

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
      ⟨[], [], [], rfl, by simp [AllSpace], by simp [AllHash], by simp [AllSpace], by simp, fun _ => p5⟩⟩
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
  have res := firstHeading_of h1 (by omega) (by rw [h3]; simp) hl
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
