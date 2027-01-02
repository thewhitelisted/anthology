import AnthologyWriteback.CompositionProofs

namespace AnthologyWriteback

open Anthology AnthologyAgenda
open AnthologyParse (Span)

theorem utf8Encode_eq_flatMap (m : List Char) :
    m.utf8Encode = (m.flatMap String.utf8EncodeChar).toByteArray := by
  induction m with
  | nil => simp [List.utf8Encode_nil]
  | cons c cs ih =>
    rw [List.utf8Encode_cons, List.utf8Encode_singleton, ih, ← List.toByteArray_append,
      List.flatMap_cons]

theorem isUtf8_iff_flatMap (l : Bytes) :
    isUtf8 l = true ↔ ∃ m : List Char, l = m.flatMap String.utf8EncodeChar := by
  unfold isUtf8
  rw [ByteArray.validateUTF8_eq_true_iff]
  constructor
  · rintro ⟨m, hm⟩
    rw [utf8Encode_eq_flatMap, List.toByteArray_inj] at hm
    exact ⟨m, hm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, (utf8Encode_eq_flatMap m).symm⟩

theorem isUtf8_append {a b : Bytes} (ha : isUtf8 a = true) (hb : isUtf8 b = true) :
    isUtf8 (a ++ b) = true := by
  rw [isUtf8_iff_flatMap] at ha hb ⊢
  obtain ⟨ma, rfl⟩ := ha
  obtain ⟨mb, rfl⟩ := hb
  exact ⟨ma ++ mb, by rw [List.flatMap_append]⟩

theorem isUtf8_ascii {l : Bytes} (h : ∀ b ∈ l, b.toNat < 128) : isUtf8 l = true := by
  rw [isUtf8_iff_flatMap]
  refine ⟨l.map (fun b => Char.ofNat b.toNat), ?_⟩
  induction l with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.toNat < 128 := h b List.mem_cons_self
    have hc : (Char.ofNat b.toNat).utf8Size = 1 := by
      have hvalid : Nat.isValidChar b.toNat := Or.inl (by omega)
      have hle : (Char.ofNat b.toNat).val ≤ 0x7f := by
        simp [Char.ofNat, hvalid]
        change b.toNat ≤ 127
        omega
      simp [Char.utf8Size, hle]
    have hval : (Char.ofNat b.toNat).val.toUInt8 = b := by
      have hvalid : Nat.isValidChar b.toNat := Or.inl (by omega)
      have hval' : (Char.ofNat b.toNat).val = UInt32.ofNat b.toNat := by
        simp [Char.ofNat, hvalid, Char.ofNatAux]
      rw [hval']
      cases b with
      | ofBitVec bv =>
        apply UInt8.eq_of_toBitVec_eq
        apply BitVec.eq_of_toNat_eq
        have hlt := BitVec.isLt bv
        show ((UInt32.ofNat bv.toNat).toNat % 256) = bv.toNat
        have h32 : (UInt32.ofNat bv.toNat).toNat = bv.toNat % 2 ^ 32 := UInt32.toNat_ofNat
        rw [h32, Nat.mod_eq_of_lt (by omega : bv.toNat < 2 ^ 32), Nat.mod_eq_of_lt (by omega : bv.toNat < 256)]
    rw [List.map_cons, List.flatMap_cons, String.utf8EncodeChar_eq_singleton hc, hval,
      List.singleton_append, ← ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem utf8EncodeChar_ascii_or_high (c : Char) :
    (c.val.toNat < 128 ∧ String.utf8EncodeChar c = [c.val.toUInt8]) ∨
    (∀ b ∈ String.utf8EncodeChar c, 128 ≤ b.toNat) := by
  unfold String.utf8EncodeChar
  dsimp only
  by_cases h1 : c.val.toNat ≤ 127
  · left
    refine ⟨by omega, ?_⟩
    rw [ite_eq_left h1]
    simp [UInt32.toUInt8]
  · right
    rw [ite_eq_right h1]
    by_cases h2 : c.val.toNat ≤ 2047
    · rw [ite_eq_left h2]
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> grind
    · rw [ite_eq_right h2]
      by_cases h3 : c.val.toNat ≤ 65535
      · rw [ite_eq_left h3]
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl <;> grind
      · rw [ite_eq_right h3]
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> grind

theorem utf8_split_boundary_aux (m : List Char) : ∀ k,
    k ≤ (m.flatMap String.utf8EncodeChar).length →
    (k = 0 ∨ k = (m.flatMap String.utf8EncodeChar).length ∨
      (∃ b, (m.flatMap String.utf8EncodeChar)[k]? = some b ∧ b.toNat < 128) ∨
      (0 < k ∧ ∃ b, (m.flatMap String.utf8EncodeChar)[k - 1]? = some b ∧ b.toNat < 128)) →
    ∃ m1 m2, m = m1 ++ m2 ∧
      (m.flatMap String.utf8EncodeChar).take k = m1.flatMap String.utf8EncodeChar ∧
      (m.flatMap String.utf8EncodeChar).drop k = m2.flatMap String.utf8EncodeChar := by
  induction m with
  | nil =>
    intro k hk _
    simp at hk
    subst hk
    exact ⟨[], [], rfl, rfl, rfl⟩
  | cons c cs ih =>
    intro k hk hbd
    rw [List.flatMap_cons] at hk hbd ⊢
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨[], c :: cs, rfl, rfl, rfl⟩
    · have hlen_c : (String.utf8EncodeChar c).length ≤ k := by
        by_cases hlt : k < (String.utf8EncodeChar c).length
        · rcases utf8EncodeChar_ascii_or_high c with ⟨_, h1⟩ | hhigh
          · rw [h1] at hlt; simp at hlt; omega
          · rcases hbd with rfl | hlen_eq | ⟨b, hb, hblt⟩ | ⟨_, b, hb, hblt⟩
            · exact absurd rfl hk0
            · rw [List.length_append] at hlen_eq; omega
            · rw [List.getElem?_append_left hlt] at hb
              have hmem := List.mem_of_getElem? hb
              have := hhigh b hmem
              omega
            · have hlt' : k - 1 < (String.utf8EncodeChar c).length := by omega
              rw [List.getElem?_append_left hlt'] at hb
              have hmem := List.mem_of_getElem? hb
              have := hhigh b hmem
              omega
        · omega
      have hk' : k - (String.utf8EncodeChar c).length ≤ (cs.flatMap String.utf8EncodeChar).length := by
        rw [List.length_append] at hk; omega
      have hbd' : k - (String.utf8EncodeChar c).length = 0 ∨
          k - (String.utf8EncodeChar c).length = (cs.flatMap String.utf8EncodeChar).length ∨
          (∃ b, (cs.flatMap String.utf8EncodeChar)[k - (String.utf8EncodeChar c).length]? = some b ∧ b.toNat < 128) ∨
          (0 < k - (String.utf8EncodeChar c).length ∧
            ∃ b, (cs.flatMap String.utf8EncodeChar)[k - (String.utf8EncodeChar c).length - 1]? = some b ∧ b.toNat < 128) := by
        by_cases heq : k = (String.utf8EncodeChar c).length
        · exact Or.inl (by omega)
        · rcases hbd with rfl | hlen_eq | ⟨b, hb, hblt⟩ | ⟨_, b, hb, hblt⟩
          · exact absurd rfl hk0
          · rw [List.length_append] at hlen_eq; exact Or.inr (Or.inl (by omega))
          · rw [List.getElem?_append_right hlen_c] at hb
            exact Or.inr (Or.inr (Or.inl ⟨b, hb, hblt⟩))
          · have hge : (String.utf8EncodeChar c).length ≤ k - 1 := by omega
            rw [List.getElem?_append_right hge] at hb
            have hsub : k - 1 - (String.utf8EncodeChar c).length = k - (String.utf8EncodeChar c).length - 1 := by omega
            rw [hsub] at hb
            exact Or.inr (Or.inr (Or.inr ⟨by omega, b, hb, hblt⟩))
      obtain ⟨m1, m2, rfl, htake, hdrop⟩ := ih (k - (String.utf8EncodeChar c).length) hk' hbd'
      refine ⟨c :: m1, m2, rfl, ?_, ?_⟩
      · rw [List.take_append, List.take_of_length_le hlen_c, List.flatMap_cons, htake]
      · rw [List.drop_append, List.drop_of_length_le hlen_c, List.nil_append, hdrop]

def IsUtf8Boundary (l : Bytes) (k : Nat) : Prop :=
  k ≤ l.length ∧ (k = 0 ∨ k = l.length ∨
    (∃ b, l[k]? = some b ∧ b.toNat < 128) ∨
    (0 < k ∧ ∃ b, l[k - 1]? = some b ∧ b.toNat < 128))

theorem isUtf8_split_boundary {l : Bytes} {k : Nat} (hu : isUtf8 l = true) (hb : IsUtf8Boundary l k) :
    isUtf8 (l.take k) = true ∧ isUtf8 (l.drop k) = true := by
  rw [isUtf8_iff_flatMap] at hu
  obtain ⟨m, rfl⟩ := hu
  obtain ⟨m1, m2, _, ht, hd⟩ := utf8_split_boundary_aux m k hb.1 hb.2
  exact ⟨(isUtf8_iff_flatMap _).2 ⟨m1, ht⟩, (isUtf8_iff_flatMap _).2 ⟨m2, hd⟩⟩

theorem isUtf8_bodyOf {file : Bytes} (hu : isUtf8 file = true) : isUtf8 (bodyOf file) = true := by
  by_cases hbom : bomOf file = []
  · simp [bodyOf, hbom, hu]
  · have hpre : bom.isPrefixOf file = true := by
      unfold bomOf at hbom
      split at hbom
      · assumption
      · exact absurd rfl hbom
    have hsplit : file = bom ++ bodyOf file := (bom_append_body file).symm.trans (by
      unfold bomOf; rw [ite_eq_left hpre])
    rw [hsplit] at hu
    rw [isUtf8_iff_flatMap] at hu ⊢
    obtain ⟨m, hm⟩ := hu
    cases m with
    | nil => simp [bom] at hm
    | cons c cs =>
      rw [List.flatMap_cons] at hm
      have hc : String.utf8EncodeChar c = bom := by
        unfold String.utf8EncodeChar at hm ⊢
        dsimp only at hm ⊢
        by_cases h1 : c.val.toNat ≤ 127
        · rw [ite_eq_left h1] at hm
          simp [bom] at hm
          have := congrArg UInt8.toNat hm.1
          simp [UInt8.toNat_ofNat] at this
          have hcv : c.toNat = c.val.toNat := rfl
          omega
        · rw [ite_eq_right h1] at hm ⊢
          by_cases h2 : c.val.toNat ≤ 2047
          · rw [ite_eq_left h2] at hm
            simp [bom] at hm
            have := congrArg UInt8.toNat hm.1
            simp [UInt8.toNat_ofNat] at this
            omega
          · rw [ite_eq_right h2] at hm ⊢
            by_cases h3 : c.val.toNat ≤ 65535
            · rw [ite_eq_left h3] at hm ⊢
              simp [bom] at hm
              simp [bom, hm.1, hm.2.1, hm.2.2.1]
            · rw [ite_eq_right h3] at hm
              simp [bom] at hm
              have := congrArg UInt8.toNat hm.1
              simp [UInt8.toNat_ofNat] at this
              omega
      rw [hc] at hm
      exact ⟨cs, List.append_cancel_left hm⟩

theorem isUtf8_spliceFrom (text : Bytes) (edits : List Splice) :
    ∀ from_, isUtf8 (text.drop from_) = true →
      (∀ e ∈ edits, from_ ≤ e.span.start ∧ e.span.start ≤ e.span.stop ∧ e.span.stop ≤ text.length ∧
        (∀ b ∈ e.put, b.toNat < 128) ∧ IsUtf8Boundary text e.span.start ∧ IsUtf8Boundary text e.span.stop) →
      edits.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
      isUtf8 (spliceFrom text from_ edits) = true := by
  induction edits with
  | nil =>
    intro from_ hu _ _
    exact hu
  | cons e rest ih =>
    intro from_ hu hall hpw
    rw [List.pairwise_cons] at hpw
    obtain ⟨hfrom, hle, hstop, hascii, hbd1, hbd2⟩ := hall e List.mem_cons_self
    have hbd1' : IsUtf8Boundary (text.drop from_) (e.span.start - from_) := by
      refine ⟨by simp; omega, ?_⟩
      by_cases h0 : e.span.start = from_
      · exact Or.inl (by omega)
      · rcases hbd1.2 with h1 | h1 | ⟨b, hb, hlt⟩ | ⟨_, b, hb, hlt⟩
        · omega
        · exact Or.inr (Or.inl (by simp; omega))
        · refine Or.inr (Or.inr (Or.inl ⟨b, ?_, hlt⟩))
          rw [List.getElem?_drop, show from_ + (e.span.start - from_) = e.span.start by omega]
          exact hb
        · refine Or.inr (Or.inr (Or.inr ⟨by omega, b, ?_, hlt⟩))
          rw [List.getElem?_drop, show from_ + (e.span.start - from_ - 1) = e.span.start - 1 by omega]
          exact hb
    have hslice_u : isUtf8 (slice text ⟨from_, e.span.start⟩) = true :=
      (isUtf8_split_boundary hu hbd1').1
    have hdrop1 : isUtf8 (text.drop e.span.start) = true := by
      have := (isUtf8_split_boundary hu hbd1').2
      rw [List.drop_drop, show from_ + (e.span.start - from_) = e.span.start by omega] at this
      exact this
    have hbd2' : IsUtf8Boundary (text.drop e.span.start) (e.span.stop - e.span.start) := by
      refine ⟨by simp; omega, ?_⟩
      by_cases h0 : e.span.stop = e.span.start
      · exact Or.inl (by omega)
      · rcases hbd2.2 with h1 | h1 | ⟨b, hb, hlt⟩ | ⟨_, b, hb, hlt⟩
        · omega
        · exact Or.inr (Or.inl (by simp; omega))
        · refine Or.inr (Or.inr (Or.inl ⟨b, ?_, hlt⟩))
          rw [List.getElem?_drop, show e.span.start + (e.span.stop - e.span.start) = e.span.stop by omega]
          exact hb
        · refine Or.inr (Or.inr (Or.inr ⟨by omega, b, ?_, hlt⟩))
          rw [List.getElem?_drop, show e.span.start + (e.span.stop - e.span.start - 1) = e.span.stop - 1 by omega]
          exact hb
    have hdrop2 : isUtf8 (text.drop e.span.stop) = true := by
      have := (isUtf8_split_boundary hdrop1 hbd2').2
      rw [List.drop_drop, show e.span.start + (e.span.stop - e.span.start) = e.span.stop by omega] at this
      exact this
    have hrest := ih e.span.stop hdrop2 (fun x hx => by
      have hx1 := hall x (List.mem_cons_of_mem _ hx)
      exact ⟨hpw.1 x hx, hx1.2⟩) hpw.2
    rw [spliceFrom]
    exact isUtf8_append (isUtf8_append hslice_u (isUtf8_ascii hascii)) hrest

theorem spliceFrom_length (text : Bytes) (edits : List Splice) :
    ∀ from_, from_ ≤ text.length →
      (∀ e ∈ edits, from_ ≤ e.span.start ∧ e.span.start ≤ e.span.stop ∧ e.span.stop ≤ text.length) →
      edits.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
      (spliceFrom text from_ edits).length +
        (edits.map (fun e => e.span.stop - e.span.start)).sum =
      text.length - from_ + (edits.map (·.put.length)).sum ∧
      from_ + (edits.map (fun e => e.span.stop - e.span.start)).sum ≤ text.length := by
  induction edits with
  | nil => intro from_ hf _ _; simp [spliceFrom]; omega
  | cons e rest ih =>
    intro from_ hf hall hpw
    rw [List.pairwise_cons] at hpw
    obtain ⟨h1, h2, h3⟩ := hall e List.mem_cons_self
    obtain ⟨hlen, hle⟩ := ih e.span.stop h3 (fun x hx => by
      have hx1 := hall x (List.mem_cons_of_mem _ hx)
      exact ⟨hpw.1 x hx, hx1.2⟩) hpw.2
    have hsl : (slice text ⟨from_, e.span.start⟩).length = e.span.start - from_ :=
      slice_length text (by omega)
    simp only [spliceFrom, List.length_append, hsl, List.map_cons, List.sum_cons]
    omega

theorem spliceFrom_take_before (text : Bytes) (edits : List Splice) :
    ∀ from_ k, from_ ≤ k → k ≤ text.length →
      (∀ e ∈ edits, k ≤ e.span.start ∧ e.span.start ≤ e.span.stop ∧ e.span.stop ≤ text.length) →
      (spliceFrom text from_ edits).take (k - from_) = slice text ⟨from_, k⟩ := by
  cases edits with
  | nil =>
    intro from_ k _ _ _
    simp [spliceFrom, slice]
  | cons e rest =>
    intro from_ k hfk hkt hall
    obtain ⟨hke, hle, hstop⟩ := hall e List.mem_cons_self
    have hsl : (slice text ⟨from_, e.span.start⟩).length = e.span.start - from_ :=
      slice_length text (by omega)
    rw [spliceFrom, List.take_append_of_le_length (by simp [hsl]; omega)]
    rw [List.take_append_of_le_length (by omega)]
    simp only [slice, List.take_take, Nat.min_eq_left (by omega : k - from_ ≤ e.span.start - from_)]

theorem slice_spliceFrom_shift (text : Bytes) (edits : List Splice) :
    ∀ from_ (s : Span),
      from_ ≤ s.start → s.start ≤ s.stop → s.stop ≤ text.length →
      (∀ e ∈ edits, from_ ≤ e.span.start ∧ e.span.start ≤ e.span.stop ∧ e.span.stop ≤ text.length) →
      edits.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
      (∀ e ∈ edits, e.span.stop ≤ s.start ∨ (s.start < e.span.start ∧ s.stop ≤ e.span.start)) →
      let earlier := edits.filter (fun e => decide (e.span.stop ≤ s.start))
      let added := (earlier.map (·.put.length)).sum
      let removed := (earlier.map (fun e => e.span.stop - e.span.start)).sum
      slice (spliceFrom text from_ edits)
        ⟨s.start - from_ + added - removed, s.stop - from_ + added - removed⟩ = slice text s := by
  induction edits with
  | nil =>
    intro from_ s hfs hle hst _ _ _
    simp only [spliceFrom, List.filter_nil, List.map_nil, List.sum_nil, Nat.add_zero, Nat.sub_zero,
      slice, List.drop_drop, show from_ + (s.start - from_) = s.start by omega,
      show s.stop - from_ - (s.start - from_) = s.stop - s.start by omega]
  | cons e rest ih =>
    intro from_ s hfs hle hst hall hpw hdisj
    rw [List.pairwise_cons] at hpw
    obtain ⟨hf1, hle1, hst1⟩ := hall e List.mem_cons_self
    rcases hdisj e List.mem_cons_self with hbef | ⟨haft1, haft2⟩
    · have hdec : decide (e.span.stop ≤ s.start) = true := decide_eq_true hbef
      have hih := ih e.span.stop s hbef hle hst
        (fun x hx => ⟨hpw.1 x hx, (hall x (List.mem_cons_of_mem _ hx)).2⟩) hpw.2
        (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))
      have hsl : (slice text ⟨from_, e.span.start⟩).length = e.span.start - from_ :=
        slice_length text (by omega)
      have hfilt_le : ((rest.filter (fun x => decide (x.span.stop ≤ s.start))).map
          (fun x => x.span.stop - x.span.start)).sum ≤ s.start - e.span.stop := by
        have hsub : ∀ (l : List Splice) (lo : Nat),
            (∀ x ∈ l, lo ≤ x.span.start ∧ x.span.start ≤ x.span.stop ∧ x.span.stop ≤ s.start) →
            l.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
            (l.map (fun x => x.span.stop - x.span.start)).sum ≤ s.start - lo := by
          intro l
          induction l with
          | nil => intro _ _ _; simp
          | cons a as ihl =>
            intro lo ha hp
            rw [List.pairwise_cons] at hp
            have ha0 := ha a List.mem_cons_self
            have hrest := ihl a.span.stop (fun x hx => ⟨hp.1 x hx, (ha x (List.mem_cons_of_mem _ hx)).2⟩) hp.2
            simp only [List.map_cons, List.sum_cons]
            omega
        exact hsub (rest.filter (fun x => decide (x.span.stop ≤ s.start))) e.span.stop
          (fun x hx => by
            obtain ⟨hxm, hxd⟩ := List.mem_filter.1 hx
            have h1 := hall x (List.mem_cons_of_mem _ hxm)
            exact ⟨hpw.1 x hxm, h1.2.1, of_decide_eq_true hxd⟩)
          (hpw.2.filter _)
      dsimp only at hih ⊢
      simp only [List.filter_cons, hdec, ite_true, List.map_cons, List.sum_cons, spliceFrom] at hih ⊢
      have hlen_pre : ((text.drop from_).take (e.span.start - from_) ++ e.put).length =
          (e.span.start - from_) + e.put.length := by
        rw [List.length_append]; exact congrArg (· + e.put.length) hsl
      conv => lhs; unfold slice
      dsimp only
      rw [List.drop_append, List.drop_of_length_le (by rw [hlen_pre]; omega), List.nil_append]
      have heq1 : s.start - from_ + (e.put.length +
          ((rest.filter (fun x => decide (x.span.stop ≤ s.start))).map (·.put.length)).sum) -
          (e.span.stop - e.span.start +
            ((rest.filter (fun x => decide (x.span.stop ≤ s.start))).map (fun x => x.span.stop - x.span.start)).sum) -
          ((text.drop from_).take (e.span.start - from_) ++ e.put).length =
        s.start - e.span.stop +
          ((rest.filter (fun x => decide (x.span.stop ≤ s.start))).map (·.put.length)).sum -
          ((rest.filter (fun x => decide (x.span.stop ≤ s.start))).map (fun x => x.span.stop - x.span.start)).sum := by
        rw [hlen_pre]; omega
      have heq2 : s.stop - from_ + (e.put.length +
          ((rest.filter (fun x => decide (x.span.stop ≤ s.start))).map (·.put.length)).sum) -
          (e.span.stop - e.span.start +
            ((rest.filter (fun x => decide (x.span.stop ≤ s.start))).map (fun x => x.span.stop - x.span.start)).sum) -
          (s.start - from_ + (e.put.length +
            ((rest.filter (fun x => decide (x.span.stop ≤ s.start))).map (·.put.length)).sum) -
            (e.span.stop - e.span.start +
              ((rest.filter (fun x => decide (x.span.stop ≤ s.start))).map (fun x => x.span.stop - x.span.start)).sum)) =
        s.stop - e.span.stop +
          ((rest.filter (fun x => decide (x.span.stop ≤ s.start))).map (·.put.length)).sum -
          ((rest.filter (fun x => decide (x.span.stop ≤ s.start))).map (fun x => x.span.stop - x.span.start)).sum -
          (s.start - e.span.stop +
            ((rest.filter (fun x => decide (x.span.stop ≤ s.start))).map (·.put.length)).sum -
            ((rest.filter (fun x => decide (x.span.stop ≤ s.start))).map (fun x => x.span.stop - x.span.start)).sum) := by
        omega
      rw [heq1, heq2]
      exact hih
    · have hfilt_nil : (e :: rest).filter (fun x => decide (x.span.stop ≤ s.start)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hxm
        · simp; omega
        · have hx1 := hpw.1 x hxm
          have hx2 := hall x (List.mem_cons_of_mem _ hxm)
          simp; omega
      have htake := spliceFrom_take_before text (e :: rest) from_ s.stop (by omega) hst (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hxm
        · exact ⟨haft2, hle1, hst1⟩
        · have hx1 := hpw.1 x hxm
          have hx2 := hall x (List.mem_cons_of_mem _ hxm)
          exact ⟨by omega, hx2.2.1, hx2.2.2⟩)
      dsimp only
      rw [hfilt_nil]
      simp only [List.map_nil, List.sum_nil, Nat.add_zero, Nat.sub_zero, slice]
      have h1 : ((spliceFrom text from_ (e :: rest)).drop (s.start - from_)).take (s.stop - from_ - (s.start - from_)) =
          ((spliceFrom text from_ (e :: rest)).take (s.stop - from_)).drop (s.start - from_) := by
        rw [List.drop_take]
      rw [h1, htake]
      simp only [slice, List.drop_take, List.drop_drop]
      have hsub1 : from_ + (s.start - from_) = s.start := by omega
      have hsub2 : s.stop - from_ - (s.start - from_) = s.stop - s.start := by omega
      rw [hsub1, hsub2]

theorem slice_splice_shiftSpan {text : Bytes} {edits : List Splice} {s : Span}
    (hok : InOrderWithin text edits) (hclear : clearOf text edits s = true) :
    slice (splice text edits) (shiftSpan edits s) = slice text s := by
  simp only [clearOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hclear
  have h := slice_spliceFrom_shift text edits 0 s (Nat.zero_le _) hclear.1.1 hclear.1.2
    (fun e he => ⟨Nat.zero_le _, hok.1 e he⟩) hok.2 hclear.2
  simpa [splice, shiftSpan] using h

theorem slice_splice_put {text : Bytes} {edits : List Splice} {ed : Splice}
    (hok : InOrderWithin text edits) (hmem : ed ∈ edits)
    (hbefore : ∀ x ∈ edits, x.span.stop ≤ ed.span.start →
      (edits.filter (fun e => decide (e.span.stop ≤ ed.span.start))).contains x = true)
    (hstrict : ed.span.start < ed.span.stop) :
    let earlier := edits.filter (fun e => decide (e.span.stop ≤ ed.span.start))
    let at_ := ed.span.start + (earlier.map (·.put.length)).sum -
      (earlier.map (fun e => e.span.stop - e.span.start)).sum
    slice (splice text edits) ⟨at_, at_ + ed.put.length⟩ = ed.put := by
  have haux : ∀ (l : List Splice) (from_ : Nat),
      ed ∈ l →
      (∀ e ∈ l, from_ ≤ e.span.start ∧ e.span.start ≤ e.span.stop ∧ e.span.stop ≤ text.length) →
      l.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
      let earlier := l.filter (fun e => decide (e.span.stop ≤ ed.span.start))
      let at_ := ed.span.start - from_ + (earlier.map (·.put.length)).sum -
        (earlier.map (fun e => e.span.stop - e.span.start)).sum
      slice (spliceFrom text from_ l) ⟨at_, at_ + ed.put.length⟩ = ed.put := by
    intro l
    induction l with
    | nil => intro _ hm; cases hm
    | cons e rest ih =>
      intro from_ hm hall hpw
      rw [List.pairwise_cons] at hpw
      obtain ⟨hf1, hle1, hst1⟩ := hall e List.mem_cons_self
      rcases List.mem_cons.1 hm with rfl | hrest
      · have hfilt_nil : (ed :: rest).filter (fun x => decide (x.span.stop ≤ ed.span.start)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hxm
          · simp; omega
          · have hx1 := hpw.1 x hxm
            have hx2 := hall x (List.mem_cons_of_mem _ hxm)
            simp; omega
        dsimp only
        rw [hfilt_nil]
        have hsl : (slice text ⟨from_, ed.span.start⟩).length = ed.span.start - from_ :=
          slice_length text (by omega)
        have hsl' : ((text.drop from_).take (ed.span.start - from_)).length = ed.span.start - from_ := hsl
        simp only [List.map_nil, List.sum_nil, Nat.add_zero, Nat.sub_zero, spliceFrom, slice]
        rw [List.append_assoc, List.drop_append, List.drop_of_length_le (by rw [hsl']; exact Nat.le_refl _), List.nil_append,
          hsl', Nat.sub_self, List.drop_zero,
          show ed.span.start - from_ + ed.put.length - (ed.span.start - from_) = ed.put.length by omega,
          List.take_left' rfl]
      · have hbef : e.span.stop ≤ ed.span.start := hpw.1 ed hrest
        have hdec : decide (e.span.stop ≤ ed.span.start) = true := decide_eq_true hbef
        have hih := ih e.span.stop hrest
          (fun x hx => ⟨hpw.1 x hx, (hall x (List.mem_cons_of_mem _ hx)).2⟩) hpw.2
        have hsl : (slice text ⟨from_, e.span.start⟩).length = e.span.start - from_ :=
          slice_length text (by omega)
        have hfilt_le : ((rest.filter (fun x => decide (x.span.stop ≤ ed.span.start))).map
            (fun x => x.span.stop - x.span.start)).sum ≤ ed.span.start - e.span.stop := by
          have hsub : ∀ (ls : List Splice) (lo : Nat),
              (∀ x ∈ ls, lo ≤ x.span.start ∧ x.span.start ≤ x.span.stop ∧ x.span.stop ≤ ed.span.start) →
              ls.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
              (ls.map (fun x => x.span.stop - x.span.start)).sum ≤ ed.span.start - lo := by
            intro ls
            induction ls with
            | nil => intro _ _ _; simp
            | cons a as ihl =>
              intro lo ha hp
              rw [List.pairwise_cons] at hp
              have ha0 := ha a List.mem_cons_self
              have hr := ihl a.span.stop (fun x hx => ⟨hp.1 x hx, (ha x (List.mem_cons_of_mem _ hx)).2⟩) hp.2
              simp only [List.map_cons, List.sum_cons]
              omega
          exact hsub (rest.filter (fun x => decide (x.span.stop ≤ ed.span.start))) e.span.stop
            (fun x hx => by
              obtain ⟨hxm, hxd⟩ := List.mem_filter.1 hx
              have h1 := hall x (List.mem_cons_of_mem _ hxm)
              exact ⟨hpw.1 x hxm, h1.2.1, of_decide_eq_true hxd⟩)
            (hpw.2.filter _)
        dsimp only at hih ⊢
        simp only [List.filter_cons, hdec, ite_true, List.map_cons, List.sum_cons, spliceFrom] at hih ⊢
        have hlen_pre : ((text.drop from_).take (e.span.start - from_) ++ e.put).length =
            (e.span.start - from_) + e.put.length := by
          rw [List.length_append]; exact congrArg (· + e.put.length) hsl
        conv => lhs; unfold slice
        dsimp only
        rw [List.drop_append, List.drop_of_length_le (by rw [hlen_pre]; omega), List.nil_append]
        have heq1 : ed.span.start - from_ + (e.put.length +
            ((rest.filter (fun x => decide (x.span.stop ≤ ed.span.start))).map (·.put.length)).sum) -
            (e.span.stop - e.span.start +
              ((rest.filter (fun x => decide (x.span.stop ≤ ed.span.start))).map (fun x => x.span.stop - x.span.start)).sum) -
            ((text.drop from_).take (e.span.start - from_) ++ e.put).length =
          ed.span.start - e.span.stop +
            ((rest.filter (fun x => decide (x.span.stop ≤ ed.span.start))).map (·.put.length)).sum -
            ((rest.filter (fun x => decide (x.span.stop ≤ ed.span.start))).map (fun x => x.span.stop - x.span.start)).sum := by
          rw [hlen_pre]; omega
        rw [heq1, Nat.add_sub_cancel_left]
        simpa [slice, Nat.add_sub_cancel_left] using hih
  have := haux edits 0 hmem (fun e he => ⟨Nat.zero_le _, hok.1 e he⟩) hok.2
  simpa [splice] using this

theorem bomOf_eq_of_take_eq {a b : Bytes} {k : Nat} (hk : a.take (k + 1) = b.take (k + 1))
    (h91 : a[k]? = some 91) : bomOf a = bomOf b := by
  have hb91 : b[k]? = some 91 := by
    have h1 : (a.take (k + 1))[k]? = (b.take (k + 1))[k]? := congrArg (·[k]?) hk
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at h1
    rw [← h1, h91]
  by_cases h3 : k < 3
  · have hna : bom.isPrefixOf a = false := by
      cases a with
      | nil => decide
      | cons x0 r0 =>
        cases r0 with
        | nil => simp [bom, List.isPrefixOf]
        | cons x1 r1 =>
          cases r1 with
          | nil => simp [bom, List.isPrefixOf]
          | cons x2 r2 =>
            simp only [bom, List.isPrefixOf, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
            have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
            rcases this with rfl | rfl | rfl <;> simp at h91 <;> simp [h91]
    have hnb : bom.isPrefixOf b = false := by
      cases b with
      | nil => decide
      | cons x0 r0 =>
        cases r0 with
        | nil => simp [bom, List.isPrefixOf]
        | cons x1 r1 =>
          cases r1 with
          | nil => simp [bom, List.isPrefixOf]
          | cons x2 r2 =>
            simp only [bom, List.isPrefixOf, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
            have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
            rcases this with rfl | rfl | rfl <;> simp at hb91 <;> simp [hb91]
    simp [bomOf, hna, hnb]
  · have ht3 : a.take 3 = b.take 3 := by
      have := congrArg (List.take 3) hk
      simpa [List.take_take, Nat.min_eq_left (by omega : 3 ≤ k + 1)] using this
    have hpre : bom.isPrefixOf a = bom.isPrefixOf b := by
      have h1 : ∀ l : Bytes, bom.isPrefixOf l = (l.take 3 == bom) := by
        intro l
        cases l with
        | nil => decide
        | cons x0 r0 =>
          cases r0 with
          | nil => simp [bom, List.isPrefixOf]
          | cons x1 r1 =>
            cases r1 with
            | nil => simp [bom, List.isPrefixOf]
            | cons x2 r2 => simp [bom, List.isPrefixOf]; grind
      rw [h1 a, h1 b, ht3]
    simp [bomOf, hpre]

theorem applyAction_keeps_text {today : Date} {t new : Task} {a : Action}
    (h : applyAction true true today t a = .updated new) : new.text = t.text := by
  cases a with
  | done =>
    simp only [applyAction] at h
    cases hr : t.rule with
    | none => rw [hr] at h; cases h; rfl
    | some r => rw [hr] at h; dsimp only at h; split at h <;> cases h; rfl
  | defer d => cases h; rfl
  | deferDay => simp only [applyAction] at h; split at h <;> cases h; rfl
  | cancel => cases h; rfl
  | setRepeat _ _ => cases h; rfl
  | setDue _ => cases h; rfl
  | removeInvalid => simp only [applyAction] at h; split at h <;> cases h; rfl
  | removeRepeat => simp only [applyAction] at h; split at h <;> cases h; rfl

theorem formatDate_len (d : Date) : (formatDate d).length = 10 := rfl

theorem formatDate_ascii (d : Date) : ∀ b ∈ formatDate d, b.toNat < 128 := by
  have hd : ∀ n : Int, (digit n).toNat < 128 := by
    intro n
    unfold digit
    have h1 : (n % 10).toNat < 10 := by omega
    have h2 : 48 + (n % 10).toNat < 128 := by omega
    simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + (n % 10).toNat < 256)]
    omega
  intro b hb
  simp only [formatDate, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact hd _ | decide

theorem schedText_ascii (d : Date) : ∀ b ∈ schedText d, b.toNat < 128 := by
  intro b hb
  simp only [schedText, schedName, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with (((((rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)) | rfl) | hb) | rfl)
  all_goals first | exact formatDate_ascii d b hb | decide

theorem inRange_of_not_overflows {d : Date} (hval : d.Valid) (hy0 : 0 ≤ d.y)
    (hno : overflows (some d) = false) : InRange d := by
  refine ⟨hval, hy0, ?_⟩
  simp only [overflows, before, maxDate] at hno
  by_cases hgt : 9999 < d.y
  · simp [hgt] at hno
  · omega

theorem addDays_valid_inRange {d : Date} {n : Int} (hd : InRange d) (hn : 0 ≤ n)
    (hno : overflows (some (addDays d n)) = false) : InRange (addDays d n) := by
  have hrt := Anthology.round_trip_of_in_range d hd
  have hval := Anthology.ofDays_valid (toDays d + n)
  have hle_min : toDays minDate ≤ toDays d + n := by omega
  have hle_max : toDays d + n ≤ toDays maxDate := by
    have hnb : before maxDate (addDays d n) = false := by simpa [overflows] using hno
    rcases Anthology.before_trichotomy (addDays d n) maxDate with hlt | heq | hgt
    · have := Anthology.toDays_strict_mono (addDays d n) maxDate hval (by decide) hlt
      rw [addDays, Anthology.toDays_ofDays] at this; omega
    · have := congrArg toDays heq
      rw [addDays, Anthology.toDays_ofDays] at this; omega
    · rw [hgt] at hnb; cases hnb
  exact Anthology.ofDays_in_range (toDays d + n) ⟨hle_min, hle_max⟩

theorem nextDay_inRange {d : Date} (hd : InRange d) (hno : overflows (some (nextDay d)) = false) :
    InRange (nextDay d) := by
  have h1 : toDays (nextDay d) = toDays d + 1 := Anthology.toDays_nextDay d hd.1
  have hval := Anthology.nextDay_valid d hd.1
  have heq : nextDay d = addDays d 1 := by
    rw [← Anthology.ofDays_toDays (nextDay d) hval, h1]; rfl
  rw [heq] at hno ⊢
  exact addDays_valid_inRange hd (by omega) hno

theorem daysInMonth_periodic (m k : Int) :
    daysInMonth (m + 4800 * k) = daysInMonth m := by
  unfold daysInMonth isLeap
  have hmod12 : (m + 4800 * k) % 12 = m % 12 := by omega
  have hdiv : (m + 4800 * k) / 12 = m / 12 + 400 * k := by omega
  rw [hmod12, hdiv]
  have h4 : (m / 12 + 400 * k) % 4 = (m / 12) % 4 := by omega
  have h100 : (m / 12 + 400 * k) % 100 = (m / 12) % 100 := by omega
  have h400 : (m / 12 + 400 * k) % 400 = (m / 12) % 400 := by omega
  simp [h4, h100, h400]

theorem daysInMonth_ge_28 (m : Int) : 28 ≤ daysInMonth m := by
  unfold daysInMonth
  dsimp only
  split
  · split <;> omega
  · split <;> omega

theorem capScan_bounds (start step : Int) : ∀ (fuel : Nat) (cap j : Int),
    1 ≤ cap →
    1 ≤ capScan start step cap j fuel ∧
    (∀ k : Int, j ≤ k → k < j + fuel → capScan start step cap j fuel ≤ daysInMonth (start + k * step)) := by
  intro fuel
  induction fuel with
  | zero => intro cap j h1; exact ⟨h1, fun _ hk1 hk2 => by omega⟩
  | succ f ih =>
    intro cap j h1
    unfold capScan
    by_cases hgt : cap > 28
    · rw [ite_eq_left hgt]
      have hge28 := daysInMonth_ge_28 (start + j * step)
      have hmin1 : 1 ≤ min cap (daysInMonth (start + j * step)) := by omega
      obtain ⟨hlow, hup⟩ := ih (min cap (daysInMonth (start + j * step))) (j + 1) hmin1
      have hmono : ∀ (f' : Nat) (c' j' : Int), capScan start step c' j' f' ≤ c' := by
        intro f'
        induction f' with
        | zero => intro c' j'; exact Int.le_refl _
        | succ n ihn =>
          intro c' j'
          unfold capScan
          split
          · exact Int.le_trans (ihn _ _) (Int.min_le_left _ _)
          · exact Int.le_refl _
      refine ⟨hlow, fun k hk1 hk2 => ?_⟩
      by_cases hkj : k = j
      · subst hkj
        exact Int.le_trans (hmono f _ _) (Int.min_le_right _ _)
      · exact hup k (by omega) (by omega)
    · rw [ite_eq_right hgt]
      exact ⟨h1, fun k _ _ => by have := daysInMonth_ge_28 (start + k * step); omega⟩

theorem jump_inRange {d : Date} {iv : Interval} {steps : Int}
    (hd : InRange d) (hc : 0 < iv.count) (hsteps : 1 ≤ steps)
    (hno : overflows (some (jump d iv steps)) = false) : InRange (jump d iv steps) := by
  have hmonth_case : ∀ (step : Int), 0 < step →
      let target := monthIndex d + steps * step
      let res : Date := ⟨target / 12, target % 12 + 1, min d.d (clampCap d step steps)⟩
      overflows (some res) = false → InRange res := by
    intro step hstep_pos target res hno_r
    have hstep_nn : 0 ≤ steps * step := Int.mul_nonneg (by omega) (by omega)
    have hmi_nn : 0 ≤ monthIndex d := by
      unfold monthIndex; obtain ⟨⟨hm1, _, _, _⟩, hy0, _⟩ := hd; omega
    have htarget_nn : 0 ≤ target := by dsimp only [target]; omega
    have hcap := capScan_bounds (monthIndex d) step
      (min steps clampPeriodMonths).toNat d.d 1 hd.1.2.2.1
    have hle_dim : min d.d (clampCap d step steps) ≤ daysInMonth target := by
      by_cases hsm : steps ≤ clampPeriodMonths
      · have h1 := hcap.2 steps (by omega) (by unfold clampPeriodMonths at *; omega)
        exact Int.le_trans (Int.min_le_right _ _) h1
      · let k : Int := (steps - 1) % clampPeriodMonths + 1
        have hk_lo : 1 ≤ k := by dsimp only [k]; unfold clampPeriodMonths at *; omega
        have hk_hi : k < 1 + (min steps clampPeriodMonths).toNat := by
          dsimp only [k]; unfold clampPeriodMonths at *; omega
        have h1 := hcap.2 k hk_lo hk_hi
        have hq : steps = k + 4800 * ((steps - 1) / 4800) := by
          dsimp only [k]; unfold clampPeriodMonths; omega
        have hper : daysInMonth target = daysInMonth (monthIndex d + k * step) := by
          dsimp only [target]
          rw [hq, Int.add_mul, ← Int.add_assoc, Int.mul_assoc]
          exact daysInMonth_periodic _ _
        rw [hper]
        exact Int.le_trans (Int.min_le_right _ _) h1
    have hval : res.Valid := by
      dsimp only [res, Date.Valid, monthIndex]
      have hdiv : target / 12 * 12 + (target % 12 + 1) - 1 = target := by omega
      rw [hdiv]
      refine ⟨by omega, by omega, by have := hcap.1; have := hd.1.2.2.1; unfold clampCap; omega, hle_dim⟩
    have hy0 : 0 ≤ res.y := by dsimp only [res]; omega
    exact inRange_of_not_overflows hval hy0 hno_r
  cases hu : iv.unit with
  | day =>
    have hstep : 0 ≤ steps * (iv.count * daysPerUnit .day) :=
      Int.mul_nonneg (by omega) (by simp [daysPerUnit]; omega)
    simpa [jump, hu] using addDays_valid_inRange hd hstep (by simpa [jump, hu] using hno)
  | week =>
    have hstep : 0 ≤ steps * (iv.count * daysPerUnit .week) :=
      Int.mul_nonneg (by omega) (by simp [daysPerUnit]; omega)
    simpa [jump, hu] using addDays_valid_inRange hd hstep (by simpa [jump, hu] using hno)
  | month =>
    have hstep_pos : 0 < iv.count * monthsPerUnit .month := by simp [monthsPerUnit]; omega
    simpa [jump, hu] using hmonth_case _ hstep_pos (by simpa [jump, hu] using hno)
  | year =>
    have hstep_pos : 0 < iv.count * monthsPerUnit .year := by simp [monthsPerUnit]; omega
    simpa [jump, hu] using hmonth_case _ hstep_pos (by simpa [jump, hu] using hno)

theorem advance_inRange {t : Task} {r : Rule} {today : Date}
    (htoday : InRange today)
    (hsched : ∀ d, t.sched = some d → InRange d)
    (hdue : ∀ d, t.due = some d → InRange d)
    (hrule_pos : match r with | .every iv | .after iv => 0 < iv.count)
    (hno_s : overflows (advance ⟨t.sched, t.due⟩ r today).sched = false)
    (hno_d : overflows (advance ⟨t.sched, t.due⟩ r today).due = false) :
    (∀ d, (advance ⟨t.sched, t.due⟩ r today).sched = some d → InRange d) ∧
    (∀ d, (advance ⟨t.sched, t.due⟩ r today).due = some d → InRange d) := by
  have hnp_no : overflows (some (newPlacement ⟨t.sched, t.due⟩ r today)) = false := by
    unfold advance place at hno_s hno_d
    cases hs : t.sched <;> cases hd : t.due <;> simp [hs, hd] at hno_s hno_d <;> assumption
  have hnp_in : InRange (newPlacement ⟨t.sched, t.due⟩ r today) := by
    cases r with
    | after iv =>
      exact jump_inRange htoday hrule_pos (Int.le_refl 1) hnp_no
    | every iv =>
      unfold newPlacement at hnp_no ⊢
      cases hp : (TaskDates.mk t.sched t.due).placement with
      | none =>
        rw [hp] at hnp_no
        dsimp only at hnp_no ⊢
        exact jump_inRange htoday hrule_pos (Int.le_refl 1) hnp_no
      | some p =>
        rw [hp] at hnp_no
        dsimp only at hnp_no ⊢
        have hp_in : InRange p := by
          unfold TaskDates.placement at hp
          cases hs : t.sched with
          | some s0 => rw [hs] at hp; cases hp; exact hsched p hs
          | none => rw [hs] at hp; exact hdue p hp
        exact jump_inRange hp_in hrule_pos (Anthology.steps_at_least_one p iv today hrule_pos) hnp_no
  unfold advance place at hno_s hno_d ⊢
  cases hs : t.sched <;> cases hd : t.due <;> simp only [hs, hd] at hno_s hno_d hnp_in ⊢
  · exact ⟨fun d h => by cases h; exact hnp_in, fun d h => by cases h⟩
  · exact ⟨(fun d h => by cases h), (fun d h => by cases h; exact hnp_in)⟩
  · exact ⟨fun d h => by cases h; exact hnp_in, fun d h => by cases h⟩
  · exact ⟨fun d h => by cases h; exact hnp_in,
      fun d h => by cases h; exact addDays_valid_inRange hnp_in (by omega) hno_d⟩

theorem tokenOk_boundaries {text : Bytes} {t : Token} (hok : tokenOk text t = true) :
    t.span.start < t.name.start ∧ t.name.start ≤ t.name.stop ∧
    t.name.stop < t.arg.start ∧ t.arg.start ≤ t.arg.stop ∧ t.arg.stop < t.span.stop ∧
    t.span.stop ≤ text.length ∧
    text[t.span.start]? = some 64 ∧
    text[t.arg.start - 1]? = some 40 ∧
    text[t.arg.stop]? = some 41 ∧
    text[t.span.stop - 1]? = some 41 := by
  simp only [tokenOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, _⟩, _⟩ := hok
  have hlt_text : t.arg.stop < text.length := by
    by_cases h : t.arg.stop < text.length
    · exact h
    · rw [List.getElem?_eq_none (by omega)] at h8; cases h8
  have h_lp : text[t.arg.start - 1]? = some 40 := by
    rw [show t.arg.start - 1 = t.name.stop by omega]; exact h7
  have h_rp2 : text[t.span.stop - 1]? = some 41 := by
    rw [show t.span.stop - 1 = t.arg.stop by omega]; exact h8
  exact ⟨by omega, by omega, by omega, h5, by omega, by omega, h6, h_lp, h8, h_rp2⟩

theorem lineOk_checkbox_bytes {text : Bytes} {r : TaskSyntax} (hok : lineOk text r = true) :
    r.checkbox.start + 3 = r.checkbox.stop ∧ r.checkbox.stop ≤ text.length ∧
    text[r.checkbox.start]? = some 91 ∧
    text[r.checkbox.start + 1]? = some 32 ∧
    text[r.checkbox.start + 2]? = some 93 := by
  obtain ⟨⟨before, after, htxt, hbox⟩, _⟩ := (checks_an_open_task_line text r).1 hok
  have hst : r.checkbox.start = before.length := by rw [hbox]
  have hsp : r.checkbox.stop = before.length + 3 := by rw [hbox]
  refine ⟨by omega, by rw [htxt]; simp; omega, ?_, ?_, ?_⟩
  · rw [htxt, hst, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
    simp
  · rw [htxt, hst, List.append_assoc, List.getElem?_append_right (by omega)]
    simp
  · rw [htxt, hst, List.append_assoc, List.getElem?_append_right (by omega)]
    simp

theorem places_boundary {text : Bytes} {r : TaskSyntax} {at_ : Nat} (hlok : lineOk text r = true)
    (hat : at_ ∈ places text r) : IsUtf8Boundary text at_ ∧ r.checkbox.stop ≤ at_ := by
  have hcb := lineOk_checkbox_bytes hlok
  have hbox_in := box_inside hlok
  rcases List.mem_append.1 hat with h1 | h2
  · obtain ⟨hr, hbt⟩ := List.mem_filter.1 h1
    have hrange : r.checkbox.stop ≤ at_ ∧ at_ ≤ r.lineStop text := by
      rw [List.range_eq_range', List.drop_range'] at hr
      have := List.mem_range'_1.1 hr
      omega
    simp only [beforeTrailingBlanks, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbt
    refine ⟨⟨by omega, ?_⟩, hrange.1⟩
    by_cases heq : at_ = r.lineStop text
    · by_cases hend : at_ = text.length
      · exact Or.inr (Or.inl hend)
      · have heol : ∃ c, text[at_]? = some c ∧ isEol c = true := by
          have hlt : at_ < text.length := by omega
          refine ⟨text[at_], List.getElem?_eq_getElem hlt, ?_⟩
          have hls := (line_is_the_whole_line text r.checkbox.start).1 (by omega)
          have hnext := hls.1.2.2.2.1
          have hstart_le : lineStart text r.checkbox.start + (lineAt text r.checkbox.start).length =
              r.lineStop text := by
            have hlen := slice_length text (a := lineStart text r.checkbox.start) (b := r.lineStop text) hbox_in.2
            show lineStart text r.checkbox.start + (slice text ⟨lineStart text r.checkbox.start, r.lineStop text⟩).length = r.lineStop text
            have hle_s : lineStart text r.checkbox.start ≤ r.checkbox.start := by
              simp [lineStart]; omega
            rw [hlen]; omega
          rw [hstart_le, ← heq, List.drop_eq_getElem_cons hlt] at hnext
          rw [List.head?_cons] at hnext
          simpa using hnext
        obtain ⟨c, hc, hce⟩ := heol
        have hlt : c.toNat < 128 := by simp [isEol] at hce; rcases hce with rfl | rfl <;> decide
        exact Or.inr (Or.inr (Or.inl ⟨c, hc, hlt⟩))
    · have hlt : at_ < r.lineStop text := by omega
      have hbl := List.all_eq_true.1 hbt.1 text[at_] (by
        have hget := slice_reads_the_bytes_of_the_span text ⟨at_, r.lineStop text⟩ 0
        simp only [Nat.add_zero] at hget
        rw [ite_eq_left (by omega)] at hget
        rw [List.getElem?_eq_getElem (by omega : at_ < text.length)] at hget
        exact List.mem_of_getElem? hget)
      have hclt : text[at_].toNat < 128 := by simp [isBlank] at hbl; rcases hbl with h | h <;> simp [h]
      exact Or.inr (Or.inr (Or.inl ⟨text[at_], List.getElem?_eq_getElem (by omega), hclt⟩))
  · rw [List.mem_singleton] at h2
    subst h2
    exact ⟨⟨by omega, Or.inr (Or.inr (Or.inr ⟨by omega, 93, by
      rw [show r.checkbox.stop - 1 = r.checkbox.start + 2 by omega]; exact hcb.2.2.2.2, by decide⟩))⟩,
      Nat.le_refl _⟩

theorem set_tokens_boundaries {path : Nat} {text : Bytes} {r : TaskSyntax} {new : Task} {a : Action}
    {edits : List Splice} (hlok : lineOk text r = true) (hset : setsTokens a = true)
    (he : edits ∈ permitted text r (taskOf path text r) new a) :
    ∀ ed ∈ edits, r.checkbox.start + 1 ≤ ed.span.start ∧ (∀ b ∈ ed.put, b.toNat < 128) ∧
      IsUtf8Boundary text ed.span.start ∧ IsUtf8Boundary text ed.span.stop := by
  intro ed hed
  obtain ⟨m, _, puts⟩ := set_edits_put (set_cases hlok hset he) ed hed
  have hcb := lineOk_checkbox_bytes hlok
  have bounds := puts_bounds hlok puts
  refine ⟨by omega, fun b hb => ?_, ?_⟩
  · have line := List.all_eq_true.1 (puts_line puts) b hb
    simp only [lineByte, Bool.and_eq_true, decide_eq_true_eq] at line
    exact line.2
  · rcases puts with ⟨_, p, hp, rfl⟩ | ⟨t, rest, list, h⟩
    · have hat : p ∈ places text r := by rw [places_are hlok]; simpa using hp
      have hbd := places_boundary hlok hat
      exact ⟨hbd.1, hbd.1⟩
    · obtain ⟨on, _⟩ := valid_on_line (show t ∈ validTokens text r m by rw [list]; simp)
      have htb := tokenOk_boundaries (line_token hlok on).1
      rcases h with ⟨_, rfl⟩ | ⟨d, _, rfl⟩
      · exact ⟨⟨by dsimp only; omega, Or.inr (Or.inr (Or.inl ⟨64, htb.2.2.2.2.2.2.1, by decide⟩))⟩,
          ⟨htb.2.2.2.2.2.1, Or.inr (Or.inr (Or.inr ⟨by dsimp only; omega, 41,
            htb.2.2.2.2.2.2.2.2.2, by decide⟩))⟩⟩
      · exact ⟨⟨by dsimp only; omega, Or.inr (Or.inr (Or.inr ⟨by dsimp only; omega, 40,
            htb.2.2.2.2.2.2.2.1, by decide⟩))⟩,
          ⟨by dsimp only; omega, Or.inr (Or.inr (Or.inl ⟨41, htb.2.2.2.2.2.2.2.2.1, by decide⟩))⟩⟩

theorem permitted_boundaries {path : Nat} {text : Bytes} {r : TaskSyntax} {old new : Task} {a : Action}
    {edits : List Splice}
    (htok : taskOk text r = true)
    (hold : old = taskOf path text r)
    (he : edits ∈ permitted text r old new a) :
    ∀ ed ∈ edits,
      r.checkbox.start + 1 ≤ ed.span.start ∧
      (∀ b ∈ ed.put, b.toNat < 128) ∧
      IsUtf8Boundary text ed.span.start ∧
      IsUtf8Boundary text ed.span.stop := by
  simp only [taskOk, Bool.and_eq_true] at htok
  obtain ⟨⟨⟨hlok, htoks⟩, _⟩, _⟩ := htok
  have hcb := lineOk_checkbox_bytes hlok
  have hbox_in := box_inside hlok
  have hmem_tok : ∀ t ∈ r.lineTokens text, tokenOk text t = true := fun t ht =>
    List.all_eq_true.1 htoks t (List.mem_filter.1 ht).1
  have hholds_tok : ∀ t ∈ r.lineTokens text, r.checkbox.stop ≤ t.span.start ∧ t.span.stop ≤ r.lineStop text := by
    intro t ht
    have h := (List.mem_filter.1 ht).2
    simp only [TaskSyntax.holds, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  have hsched_ed : ∀ d ed, ed ∈ schedEdits text r old d →
      r.checkbox.start + 1 ≤ ed.span.start ∧ (∀ b ∈ ed.put, b.toNat < 128) ∧
      IsUtf8Boundary text ed.span.start ∧ IsUtf8Boundary text ed.span.stop := by
    intro d ed hed
    unfold schedEdits at hed
    split at hed
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hed
      have hmt : t ∈ r.lineTokens text := (List.mem_filter.1 (List.mem_of_mem_take ht)).1
      have htb := tokenOk_boundaries (hmem_tok t hmt)
      have hh := hholds_tok t hmt
      dsimp only
      refine ⟨by omega, formatDate_ascii d,
        ⟨by omega, Or.inr (Or.inr (Or.inr ⟨by omega, 40, htb.2.2.2.2.2.2.2.1, by decide⟩))⟩,
        ⟨by omega, Or.inr (Or.inr (Or.inl ⟨41, htb.2.2.2.2.2.2.2.2.1, by decide⟩))⟩⟩
    · obtain ⟨at_, hat, rfl⟩ := List.mem_map.1 hed
      have hbd := places_boundary hlok hat
      dsimp only
      exact ⟨by omega, schedText_ascii d, hbd.1, hbd.1⟩
  have hdue_ed : ∀ d ed, ed ∈ dueEdits text r d →
      r.checkbox.start + 1 ≤ ed.span.start ∧ (∀ b ∈ ed.put, b.toNat < 128) ∧
      IsUtf8Boundary text ed.span.start ∧ IsUtf8Boundary text ed.span.stop := by
    intro d ed hed
    unfold dueEdits at hed
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hed
    have hmt : t ∈ r.lineTokens text := (List.mem_filter.1 (List.mem_of_mem_take ht)).1
    have htb := tokenOk_boundaries (hmem_tok t hmt)
    have hh := hholds_tok t hmt
    dsimp only
    refine ⟨by omega, formatDate_ascii d,
      ⟨by omega, Or.inr (Or.inr (Or.inr ⟨by omega, 40, htb.2.2.2.2.2.2.2.1, by decide⟩))⟩,
      ⟨by omega, Or.inr (Or.inr (Or.inl ⟨41, htb.2.2.2.2.2.2.2.2.1, by decide⟩))⟩⟩
  have hcut_ed : ∀ t, t ∈ r.lineTokens text →
      r.checkbox.start + 1 ≤ (cutEdit text t).span.start ∧
      (∀ b ∈ (cutEdit text t).put, b.toNat < 128) ∧
      IsUtf8Boundary text (cutEdit text t).span.start ∧
      IsUtf8Boundary text (cutEdit text t).span.stop := by
    intro t hmt
    have htb := tokenOk_boundaries (hmem_tok t hmt)
    have hh := hholds_tok t hmt
    have hbd_stop : IsUtf8Boundary text t.span.stop :=
      ⟨htb.2.2.2.2.2.1, Or.inr (Or.inr (Or.inr ⟨by omega, 41, htb.2.2.2.2.2.2.2.2.2, by decide⟩))⟩
    have hbd_start : IsUtf8Boundary text t.span.start :=
      ⟨by omega, Or.inr (Or.inr (Or.inl ⟨64, htb.2.2.2.2.2.2.1, by decide⟩))⟩
    unfold cutEdit
    cases hp : text[t.span.start - 1]? with
    | none => dsimp only; exact ⟨by omega, (fun _ h => nomatch h), hbd_start, hbd_stop⟩
    | some prev =>
      cases hn : text[t.span.stop]? with
      | none =>
        dsimp only
        by_cases hbl : isBlank prev = true
        · rw [ite_eq_left hbl]; dsimp only
          have hplt : prev.toNat < 128 := by simp [isBlank] at hbl; rcases hbl with rfl | rfl <;> decide
          exact ⟨by omega, (fun _ h => nomatch h),
            ⟨by omega, Or.inr (Or.inr (Or.inl ⟨prev, hp, hplt⟩))⟩, hbd_stop⟩
        · rw [ite_eq_right hbl]; dsimp only
          exact ⟨by omega, (fun _ h => nomatch h), hbd_start, hbd_stop⟩
      | some next =>
        dsimp only
        by_cases hcond : (isBlank prev && (isBlank next || isEol next)) = true
        · rw [ite_eq_left hcond]; dsimp only
          have hbl : isBlank prev = true := by simp only [Bool.and_eq_true] at hcond; exact hcond.1
          have hplt : prev.toNat < 128 := by simp [isBlank] at hbl; rcases hbl with rfl | rfl <;> decide
          exact ⟨by omega, (fun _ h => nomatch h),
            ⟨by omega, Or.inr (Or.inr (Or.inl ⟨prev, hp, hplt⟩))⟩, hbd_stop⟩
        · rw [ite_eq_right hcond]; dsimp only
          exact ⟨by omega, (fun _ h => nomatch h), hbd_start, hbd_stop⟩
  have hmark_ed : ∀ b : UInt8, b.toNat < 128 →
      r.checkbox.start + 1 ≤ (markAs r b).span.start ∧
      (∀ c ∈ (markAs r b).put, c.toNat < 128) ∧
      IsUtf8Boundary text (markAs r b).span.start ∧
      IsUtf8Boundary text (markAs r b).span.stop := by
    intro b hblt
    unfold markAs
    dsimp only
    refine ⟨Nat.le_refl _, fun c hc => by rw [List.mem_singleton] at hc; subst hc; exact hblt,
      ⟨by omega, Or.inr (Or.inr (Or.inl ⟨32, hcb.2.2.2.1, by decide⟩))⟩,
      ⟨by omega, Or.inr (Or.inr (Or.inl ⟨93, hcb.2.2.2.2, by decide⟩))⟩⟩
  cases a with
  | setRepeat _ _ => subst hold; exact set_tokens_boundaries hlok rfl he
  | setDue _ => subst hold; exact set_tokens_boundaries hlok rfl he
  | cancel =>
    simp only [permitted, List.mem_singleton] at he
    subst he
    intro ed hed; rw [List.mem_singleton] at hed; rw [hed]
    exact hmark_ed 45 (by decide)
  | defer _ =>
    simp only [permitted, List.mem_map, List.mem_flatMap] at he
    obtain ⟨ed0, ⟨d, _, hed0⟩, rfl⟩ := he
    intro ed hed; rw [List.mem_singleton] at hed; rw [hed]
    exact hsched_ed d ed0 hed0
  | deferDay =>
    simp only [permitted, List.mem_map, List.mem_flatMap] at he
    obtain ⟨ed0, ⟨d, _, hed0⟩, rfl⟩ := he
    intro ed hed; rw [List.mem_singleton] at hed; rw [hed]
    exact hsched_ed d ed0 hed0
  | removeInvalid =>
    simp only [permitted, List.mem_map] at he
    obtain ⟨t, ht, rfl⟩ := he
    intro ed hed; rw [List.mem_singleton] at hed; rw [hed]
    exact hcut_ed t (List.mem_filter.1 (List.mem_of_mem_take ht)).1
  | removeRepeat =>
    simp only [permitted, List.mem_singleton] at he
    subst he
    intro ed hed
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hed
    exact hcut_ed t (List.mem_filter.1 ht).1
  | done =>
    simp only [permitted] at he
    split at he
    · rw [List.mem_singleton] at he; subst he
      intro ed hed; rw [List.mem_singleton] at hed; rw [hed]
      exact hmark_ed 120 (by decide)
    · cases hs : new.sched <;> cases hd : new.due <;> rw [hs, hd] at he
      · cases he
      · obtain ⟨ed0, hed0, rfl⟩ := List.mem_map.1 he
        intro ed hed; rw [List.mem_singleton] at hed; rw [hed]
        exact hdue_ed _ ed0 hed0
      · obtain ⟨ed0, hed0, rfl⟩ := List.mem_map.1 he
        intro ed hed; rw [List.mem_singleton] at hed; rw [hed]
        exact hsched_ed _ ed0 hed0
      · obtain ⟨x, hx, hy1⟩ := List.mem_flatMap.1 he
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hy1
        intro ed hed
        split at hed
        · rcases List.mem_cons.1 hed with rfl | h2
          · exact hsched_ed _ ed hx
          · rw [List.mem_singleton] at h2; rw [h2]; exact hdue_ed _ y hy
        · rcases List.mem_cons.1 hed with rfl | h2
          · exact hdue_ed _ ed hy
          · rw [List.mem_singleton] at h2; rw [h2]; exact hsched_ed _ x hx

theorem splice_take_before_all {text : Bytes} {edits : List Splice} {k : Nat}
    (hk : k ≤ text.length)
    (hall : ∀ e ∈ edits, k ≤ e.span.start ∧ e.span.start ≤ e.span.stop ∧ e.span.stop ≤ text.length) :
    (splice text edits).take k = text.take k := by
  have h := spliceFrom_take_before text edits 0 k (Nat.zero_le _) hk hall
  simpa [splice, slice] using h

theorem splice_drop_after_all {text : Bytes} {edits : List Splice} {k : Nat}
    (hk : k ≤ text.length)
    (hok : InOrderWithin text edits)
    (hall : ∀ e ∈ edits, e.span.stop ≤ k) :
    let added := (edits.map (·.put.length)).sum
    let removed := (edits.map (fun e => e.span.stop - e.span.start)).sum
    (splice text edits).drop (k + added - removed) = text.drop k := by
  have haux : ∀ (l : List Splice) (from_ : Nat),
      from_ ≤ k →
      (∀ e ∈ l, from_ ≤ e.span.start ∧ e.span.start ≤ e.span.stop ∧ e.span.stop ≤ k) →
      l.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
      (spliceFrom text from_ l).drop
        (k - from_ + (l.map (·.put.length)).sum - (l.map (fun e => e.span.stop - e.span.start)).sum) =
      text.drop k := by
    intro l
    induction l with
    | nil =>
      intro from_ hfk _ _
      simp [spliceFrom, List.drop_drop, show from_ + (k - from_) = k by omega]
    | cons e rest ih =>
      intro from_ hfk hall' hpw
      rw [List.pairwise_cons] at hpw
      obtain ⟨hf1, hle1, hst1⟩ := hall' e List.mem_cons_self
      have hih := ih e.span.stop hst1
        (fun x hx => ⟨hpw.1 x hx, (hall' x (List.mem_cons_of_mem _ hx)).2⟩) hpw.2
      have hsl : (slice text ⟨from_, e.span.start⟩).length = e.span.start - from_ :=
        slice_length text (by omega)
      have hsub : ∀ (ls : List Splice) (lo : Nat),
          (∀ x ∈ ls, lo ≤ x.span.start ∧ x.span.start ≤ x.span.stop ∧ x.span.stop ≤ k) →
          ls.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
          (ls.map (fun x => x.span.stop - x.span.start)).sum ≤ k - lo := by
        intro ls
        induction ls with
        | nil => intro _ _ _; simp
        | cons a as ihl =>
          intro lo ha hp
          rw [List.pairwise_cons] at hp
          have ha0 := ha a List.mem_cons_self
          have hr := ihl a.span.stop (fun x hx => ⟨hp.1 x hx, (ha x (List.mem_cons_of_mem _ hx)).2⟩) hp.2
          simp only [List.map_cons, List.sum_cons]; omega
      have hrem_le := hsub rest e.span.stop
        (fun x hx => ⟨hpw.1 x hx, (hall' x (List.mem_cons_of_mem _ hx)).2⟩) hpw.2
      have hlen_pre : (slice text ⟨from_, e.span.start⟩ ++ e.put).length =
          (e.span.start - from_) + e.put.length := by
        rw [List.length_append, hsl]
      simp only [spliceFrom, List.map_cons, List.sum_cons]
      rw [List.drop_append, List.drop_of_length_le (by rw [hlen_pre]; omega), List.nil_append]
      have heq : k - from_ + (e.put.length + (rest.map (·.put.length)).sum) -
          (e.span.stop - e.span.start + (rest.map (fun x => x.span.stop - x.span.start)).sum) -
          (slice text ⟨from_, e.span.start⟩ ++ e.put).length =
        k - e.span.stop + (rest.map (·.put.length)).sum -
          (rest.map (fun x => x.span.stop - x.span.start)).sum := by
        rw [hlen_pre]; omega
      rw [heq]
      exact hih
  simpa [splice] using haux edits 0 (Nat.zero_le _)
    (fun e he => ⟨Nat.zero_le _, (hok.1 e he).1, hall e he⟩) hok.2

theorem splice_length_eq {text : Bytes} {edits : List Splice} (hok : InOrderWithin text edits) :
    (splice text edits).length + (edits.map (fun e => e.span.stop - e.span.start)).sum =
      text.length + (edits.map (·.put.length)).sum ∧
    (edits.map (fun e => e.span.stop - e.span.start)).sum ≤ text.length := by
  simpa [splice] using spliceFrom_length text edits 0 (Nat.zero_le _)
    (fun e he => ⟨Nat.zero_le _, hok.1 e he⟩) hok.2

theorem words_append_blank_left (b : UInt8) (hb : isBlank b = true) (l : Bytes) :
    words (b :: l) = words l := by
  have h1 : pieces (b :: l) = [] :: pieces l := by simp [pieces, hb]
  show (pieces (b :: l)).filter (fun w => !w.isEmpty) = (pieces l).filter (fun w => !w.isEmpty)
  simp [h1]

theorem words_append_blank_right (b : UInt8) (hb : isBlank b = true) (l : Bytes) :
    words (l ++ [b]) = words l := by
  have hstep2 : ∀ xs : Bytes,
      (pieces (xs ++ [b])).headD [] = (pieces xs).headD [] ∧
      ((pieces (xs ++ [b])).drop 1).filter (fun w => !w.isEmpty) =
        ((pieces xs).drop 1).filter (fun w => !w.isEmpty) := by
    intro xs
    induction xs with
    | nil => simp [pieces, hb]
    | cons u us ihu =>
      cases hu : isBlank u with
      | true =>
        simp only [List.cons_append, pieces, List.foldr_cons, hu, ite_true,
          List.headD_cons, List.drop_succ_cons, List.drop_zero]
        refine ⟨trivial, ?_⟩
        show words (us ++ [b]) = words us
        rw [words_split, words_split, ihu.1, ihu.2]
      | false =>
        simp only [List.cons_append, pieces, List.foldr_cons, hu, Bool.false_eq_true, ite_false,
          List.headD_cons, List.drop_succ_cons, List.drop_zero]
        exact ⟨congrArg (u :: ·) ihu.1, ihu.2⟩
  rw [words_split, words_split, (hstep2 l).1, (hstep2 l).2]

theorem words_dup_blank (l1 l2 : Bytes) (b1 b2 : UInt8)
    (h1 : isBlank b1 = true) (h2 : isBlank b2 = true) :
    words (l1 ++ b1 :: b2 :: l2) = words (l1 ++ b2 :: l2) := by
  have hpair : ∀ xs : Bytes,
      (pieces (xs ++ b1 :: b2 :: l2)).headD [] = (pieces (xs ++ b2 :: l2)).headD [] ∧
      ((pieces (xs ++ b1 :: b2 :: l2)).drop 1).filter (fun w => !w.isEmpty) =
        ((pieces (xs ++ b2 :: l2)).drop 1).filter (fun w => !w.isEmpty) := by
    intro xs
    induction xs with
    | nil =>
      simp only [List.nil_append]
      have hp1 : pieces (b1 :: b2 :: l2) = [] :: [] :: pieces l2 := by simp [pieces, h1, h2]
      have hp2 : pieces (b2 :: l2) = [] :: pieces l2 := by simp [pieces, h2]
      simp [hp1, hp2]
    | cons u us ihu =>
      cases hu : isBlank u with
      | true =>
        simp only [List.cons_append, pieces, List.foldr_cons, hu, ite_true,
          List.headD_cons, List.drop_succ_cons, List.drop_zero]
        refine ⟨trivial, ?_⟩
        show words (us ++ b1 :: b2 :: l2) = words (us ++ b2 :: l2)
        rw [words_split, words_split, ihu.1, ihu.2]
      | false =>
        simp only [List.cons_append, pieces, List.foldr_cons, hu, Bool.false_eq_true, ite_false,
          List.headD_cons, List.drop_succ_cons, List.drop_zero]
        exact ⟨congrArg (u :: ·) ihu.1, ihu.2⟩
  rw [words_split, words_split, (hpair l1).1, (hpair l1).2]

theorem words_insert_blank_end (l1 l2 : Bytes) (b : UInt8) (hb : isBlank b = true)
    (hall : ∀ c ∈ l2, isBlank c = true) :
    words (l1 ++ b :: l2) = words (l1 ++ l2) := by
  cases l2 with
  | nil => simpa using words_append_blank_right b hb l1
  | cons c cs => exact words_dup_blank l1 cs b c hb (hall c List.mem_cons_self)

theorem list_filterMap_congr {α β : Type} {l : List α} {f g : α → Option β}
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filterMap_cons, h a List.mem_cons_self]
    cases g a <;> simp [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem list_any_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.any_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem words_filter_blanks (l : List (UInt8 × Bool))
    (h : ∀ i, (hi : i < l.length) → l[i].2 = false →
      isBlank l[i].1 = true ∧
      ((∀ j, (hj : j < l.length) → i < j → l[j].2 = false) ∨
       ∃ j, ∃ (hj : j < l.length), i < j ∧ l[j].2 = true ∧ isBlank l[j].1 = true ∧
         ∀ k, (hk : k < l.length) → i < k → k < j → l[k].2 = false)) :
    words ((l.filter (·.2)).map (·.1)) = words (l.map (·.1)) := by
  have haux : ∀ (n : Nat) (l : List (UInt8 × Bool)),
      (l.filter (fun x => !x.2)).length = n →
      (∀ i, (hi : i < l.length) → l[i].2 = false →
        isBlank l[i].1 = true ∧
        ((∀ j, (hj : j < l.length) → i < j → l[j].2 = false) ∨
         ∃ j, ∃ (hj : j < l.length), i < j ∧ l[j].2 = true ∧ isBlank l[j].1 = true ∧
           ∀ k, (hk : k < l.length) → i < k → k < j → l[k].2 = false)) →
      words ((l.filter (·.2)).map (·.1)) = words (l.map (·.1)) := by
    intro n
    induction n with
    | zero =>
      intro l h0 _
      have hall : l.filter (·.2) = l := by
        rw [List.filter_eq_self]
        intro x hx
        have hn := List.filter_eq_nil_iff.1 (List.eq_nil_of_length_eq_zero h0) x hx
        cases hb : x.2 <;> simp [hb] at hn ⊢
      rw [hall]
    | succ n ih =>
      intro l hlen hcond
      have hne : (l.filter (fun x => !x.2)) ≠ [] := by
        intro hemp; rw [hemp] at hlen; simp at hlen
      have hex_last : ∃ pre b post, l = pre ++ (b, false) :: post ∧
          ∀ x ∈ post, x.2 = true := by
        have hrev : ∀ (xs : List (UInt8 × Bool)), (xs.filter (fun x => !x.2)) ≠ [] →
            ∃ pre b post, xs = pre ++ (b, false) :: post ∧ ∀ x ∈ post, x.2 = true := by
          intro xs
          induction xs with
          | nil => intro h; exact absurd rfl h
          | cons a as iha =>
            intro hne'
            by_cases has : (as.filter (fun x => !x.2)) ≠ []
            · obtain ⟨pre, b, post, rfl, hp⟩ := iha has
              exact ⟨a :: pre, b, post, rfl, hp⟩
            · have hnil : as.filter (fun x => !x.2) = [] := Decidable.not_not.1 has
              have hall_as : ∀ x ∈ as, x.2 = true := fun x hx => by
                have := List.filter_eq_nil_iff.1 hnil x hx
                cases hb : x.2 <;> simp [hb] at this ⊢
              cases ha : a.2 with
              | true =>
                simp only [List.filter_cons, ha, Bool.not_true, Bool.false_eq_true, ite_false] at hne'
                exact absurd hnil hne'
              | false =>
                exact ⟨[], a.1, as, by cases a; simp at ha; subst ha; rfl, hall_as⟩
        exact hrev l hne
      obtain ⟨pre, b, post, rfl, hpost⟩ := hex_last
      have hi_lt : pre.length < (pre ++ (b, false) :: post).length := by simp
      have hget_i : (pre ++ (b, false) :: post)[pre.length] = (b, false) := by simp
      have hc := hcond pre.length hi_lt (by simp [hget_i])
      rw [hget_i] at hc
      have hbl_b : isBlank b = true := hc.1
      have hrem_eq : words ((pre ++ post).map (·.1)) = words ((pre ++ (b, false) :: post).map (·.1)) := by
        simp only [List.map_append, List.map_cons]
        rcases hc.2 with hnone | ⟨j, hj, hlt, hj_t, hj_bl, hmid⟩
        · have hpost_nil : post = [] := by
            cases post with
            | nil => rfl
            | cons p ps =>
              have h1 := hnone (pre.length + 1) (by simp) (by omega)
              have h2 := hpost p List.mem_cons_self
              simp at h1; rw [h2] at h1; cases h1
          subst hpost_nil
          simpa using (words_append_blank_right b hbl_b (pre.map (·.1))).symm
        · cases post with
          | nil => simp at hj; omega
          | cons p ps =>
            have hj_eq : j = pre.length + 1 := by
              by_cases hgt : pre.length + 1 < j
              · have h1 := hmid (pre.length + 1) (by simp) (by omega) hgt
                have h2 := hpost p List.mem_cons_self
                simp at h1; rw [h2] at h1; cases h1
              · omega
            subst hj_eq
            have hp_bl : isBlank p.1 = true := by simpa using hj_bl
            exact (words_dup_blank (pre.map (·.1)) (ps.map (·.1)) b p.1 hbl_b hp_bl).symm
      have hfilt_eq : (pre ++ (b, false) :: post).filter (·.2) = (pre ++ post).filter (·.2) := by
        simp [List.filter_append]
      have hlen' : ((pre ++ post).filter (fun x => !x.2)).length = n := by
        simp only [List.filter_append, List.filter_cons, Bool.not_false, ite_true,
          List.length_append, List.length_cons] at hlen ⊢
        omega
      have hcond' : ∀ i, (hi : i < (pre ++ post).length) → (pre ++ post)[i].2 = false →
          isBlank (pre ++ post)[i].1 = true ∧
          ((∀ j, (hj : j < (pre ++ post).length) → i < j → (pre ++ post)[j].2 = false) ∨
           ∃ j, ∃ (hj : j < (pre ++ post).length), i < j ∧ (pre ++ post)[j].2 = true ∧
             isBlank (pre ++ post)[j].1 = true ∧
             ∀ k, (hk : k < (pre ++ post).length) → i < k → k < j → (pre ++ post)[k].2 = false) := by
        intro i hi hif
        have hilt : i < pre.length := by
          by_cases hge : pre.length ≤ i
          · rw [List.getElem_append_right hge] at hif
            have hidx : i - pre.length < post.length := by simp at hi; omega
            have := hpost post[i - pre.length] (List.getElem_mem hidx)
            rw [this] at hif; cases hif
          · omega
        have hi_old : i < (pre ++ (b, false) :: post).length := by simp at hi ⊢; omega
        have hget_same : (pre ++ (b, false) :: post)[i] = (pre ++ post)[i] := by
          rw [List.getElem_append_left hilt, List.getElem_append_left hilt]
        have hci := hcond i hi_old (by rw [hget_same]; exact hif)
        rw [hget_same] at hci
        refine ⟨hci.1, ?_⟩
        rcases hci.2 with hnone | ⟨j, hj, hlt, hjt, hjbl, hmid⟩
        · left
          intro j hj hlt
          by_cases hjlt : j < pre.length
          · have h1 := hnone j (by simp; omega) hlt
            rw [List.getElem_append_left hjlt] at h1 ⊢; exact h1
          · have h1 := hnone (j + 1) (by simp at hj ⊢; omega) (by omega)
            rw [List.getElem_append_right (by omega : pre.length ≤ j + 1)] at h1
            rw [List.getElem_append_right (by omega : pre.length ≤ j)]
            simpa [show j + 1 - pre.length = (j - pre.length) + 1 by omega] using h1
        · right
          by_cases hjlt : j < pre.length
          · refine ⟨j, by simp; omega, hlt, ?_, ?_, fun k hk h1 h2 => ?_⟩
            · rw [List.getElem_append_left hjlt] at hjt ⊢; exact hjt
            · rw [List.getElem_append_left hjlt] at hjbl ⊢; exact hjbl
            · have hm := hmid k (by simp; omega) h1 h2
              rw [List.getElem_append_left (by omega)] at hm ⊢; exact hm
          · have hjgt : pre.length < j := by
              by_cases heq : j = pre.length
              · subst heq; simp at hjt
              · omega
            refine ⟨j - 1, by simp at hj ⊢; omega, by omega, ?_, ?_, fun k hk h1 h2 => ?_⟩
            · rw [List.getElem_append_right (by omega : pre.length ≤ j)] at hjt
              rw [List.getElem_append_right (by omega : pre.length ≤ j - 1)]
              simpa [show j - pre.length = (j - 1 - pre.length) + 1 by omega] using hjt
            · rw [List.getElem_append_right (by omega : pre.length ≤ j)] at hjbl
              rw [List.getElem_append_right (by omega : pre.length ≤ j - 1)]
              simpa [show j - pre.length = (j - 1 - pre.length) + 1 by omega] using hjbl
            · by_cases hklt : k < pre.length
              · have hm := hmid k (by simp; omega) h1 (by omega)
                rw [List.getElem_append_left hklt] at hm ⊢; exact hm
              · have hm := hmid (k + 1) (by simp at hk ⊢; omega) (by omega) (by omega)
                rw [List.getElem_append_right (by omega : pre.length ≤ k + 1)] at hm
                rw [List.getElem_append_right (by omega : pre.length ≤ k)]
                simpa [show k + 1 - pre.length = (k - pre.length) + 1 by omega] using hm
      rw [hfilt_eq, ih (pre ++ post) hlen' hcond', hrem_eq]
  exact haux _ l rfl h

theorem lineStart_of_take_eq {a b : Bytes} {pos k : Nat} (hpos : pos ≤ k) (hk : a.take k = b.take k) :
    lineStart a pos = lineStart b pos := by
  have htake : a.take pos = b.take pos := by
    have := congrArg (List.take pos) hk
    simpa [List.take_take, Nat.min_eq_left hpos] using this
  simp [lineStart, htake]

theorem lineStop_of_take_eq {a b : Bytes} {pos k : Nat}
    (hpos_le : pos ≤ a.length) (hstop : lineStop a pos < k) (hk : a.take k = b.take k) :
    lineStop a pos = lineStop b pos := by
  have hpos : pos ≤ lineStop a pos := by
    unfold lineStop; rw [List.length_take_of_le hpos_le]; omega
  have htake : a.take pos = b.take pos := by
    have := congrArg (List.take pos) hk
    simpa [List.take_take, Nat.min_eq_left (by omega : pos ≤ k)] using this
  have hlen_a : (a.take pos).length = pos := List.length_take_of_le hpos_le
  have hlen_b : (b.take pos).length = pos := by rw [← htake, hlen_a]
  have hdrop_take : (a.drop pos).take (k - pos) = (b.drop pos).take (k - pos) := by
    rw [← List.drop_take, ← List.drop_take, hk]
  have htw : (a.drop pos).takeWhile (fun c => !isEol c) = (b.drop pos).takeWhile (fun c => !isEol c) := by
    have htw_lt : ((a.drop pos).takeWhile (fun c => !isEol c)).length < k - pos := by
      unfold lineStop at hstop; rw [hlen_a] at hstop; omega
    have haux : ∀ (l1 l2 : Bytes) (m : Nat), l1.take m = l2.take m →
        (l1.takeWhile (fun c => !isEol c)).length < m →
        l1.takeWhile (fun c => !isEol c) = l2.takeWhile (fun c => !isEol c) := by
      intro l1
      induction l1 with
      | nil =>
        intro l2 m heq hlt
        cases l2 with
        | nil => rfl
        | cons y ys => cases m with | zero => omega | succ m' => simp at heq
      | cons x xs ih =>
        intro l2 m heq hlt
        cases l2 with
        | nil => cases m with | zero => omega | succ m' => simp at heq
        | cons y ys =>
          cases m with
          | zero => omega
          | succ m' =>
            simp only [List.take_succ_cons, List.cons.injEq] at heq
            rcases heq with ⟨rfl, hrest⟩
            cases hx : !isEol x with
            | false => simp [hx]
            | true =>
              simp only [List.takeWhile_cons, hx, ite_true, List.length_cons] at hlt ⊢
              exact congrArg (x :: ·) (ih ys m' hrest (by omega))
    exact haux (a.drop pos) (b.drop pos) (k - pos) hdrop_take htw_lt
  unfold lineStop
  rw [hlen_a, hlen_b, htw]

theorem shiftSpan_eq_self {edits : List Splice} {s : Span}
    (h : ∀ e ∈ edits, s.start < e.span.start ∧ e.span.start ≤ e.span.stop) :
    shiftSpan edits s = s := by
  have hnil : edits.filter (fun e => decide (e.span.stop ≤ s.start)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    have := h e he
    simp; omega
  simp [shiftSpan, hnil]

theorem shiftSpan_eq_add {edits : List Splice} {s : Span}
    (h : ∀ e ∈ edits, e.span.stop ≤ s.start) :
    let add := (edits.map (·.put.length)).sum
    let rem := (edits.map (fun e => e.span.stop - e.span.start)).sum
    shiftSpan edits s = ⟨s.start + add - rem, s.stop + add - rem⟩ := by
  have hall : edits.filter (fun e => decide (e.span.stop ≤ s.start)) = edits := by
    rw [List.filter_eq_self]
    intro e he
    exact decide_eq_true (h e he)
  simp [shiftSpan, hall]

theorem shiftTask_toFacts {parse : Parser} {path : Nat} {file : Bytes} {s : Stored}
    {e : Entry} {r : TaskSyntax} {edits : List Splice}
    (he : e ∈ entriesOf parse path (bodyOf file))
    (hstored : IsStoredTask file (entriesOf parse path (bodyOf file)) s e)
    (hr : r ∈ (parse (bodyOf file)).tasks)
    (hne : r ≠ e.source)
    (hclear : (taskSpans r).all (clearOf (bodyOf file) edits) = true)
    (hin : insideLine (bodyOf file) e.offset edits = true)
    (hok : InOrderWithin (bodyOf file) edits) :
    let text := bodyOf file
    let next := splice text edits
    (entryOf path next (shiftTask edits r)).toFacts =
      carried e.offset text.length next.length (entryOf path text r).toFacts := by
  dsimp only
  let text := bodyOf file
  let next := splice text edits
  change e ∈ entriesOf parse path text at he
  change IsStoredTask file (entriesOf parse path text) s e at hstored
  change r ∈ (parse text).tasks at hr
  change (taskSpans r).all (clearOf text edits) = true at hclear
  change insideLine text e.offset edits = true at hin
  change InOrderWithin text edits at hok
  change (entryOf path next (shiftTask edits r)).toFacts =
    carried e.offset text.length next.length (entryOf path text r).toFacts
  have hclear_cb : clearOf text edits r.checkbox = true :=
    List.all_eq_true.1 hclear r.checkbox (by simp [taskSpans])
  have hclear_tok : ∀ t ∈ r.tokens, (tokenSpans t).all (clearOf text edits) = true := by
    intro t ht
    rw [List.all_eq_true]
    intro sp hsp
    apply List.all_eq_true.1 hclear sp
    simp only [taskSpans, List.mem_append, List.mem_cons, List.mem_flatMap]
    exact Or.inl (Or.inr ⟨t, ht, hsp⟩)
  have hclear_prio : ∀ p ∈ r.priorities, clearOf text edits p.1 = true := by
    intro p hp
    apply List.all_eq_true.1 hclear p.1
    simp only [taskSpans, List.mem_append, List.mem_map]
    exact Or.inr ⟨p, hp, rfl⟩
  have hne_off : r.lineStart text ≠ e.offset := by
    intro heq
    have hmem_r : entryOf path text r ∈ entriesOf parse path text :=
      List.mem_map.2 ⟨r, hr, rfl⟩
    have hcand_r : Candidate file s (entryOf path text r) := by
      have hcand_e := hstored.2.1
      refine ⟨?_, fun hf => ?_⟩
      · show lineAt text r.checkbox.start = s.line
        have h1 : lineAt text r.checkbox.start = lineAt text (r.lineStart text) := by
          have := (line_is_the_whole_line text r.checkbox.start).1 (by
            simp only [clearOf, Bool.and_eq_true, decide_eq_true_eq] at hclear_cb; omega)
          exact (isLineAt_is_lineAt this.1).2.symm
        rw [h1, heq]
        have h2 : lineAt text e.offset = e.line := by
          obtain ⟨r0, _, hr0⟩ := List.mem_map.1 he
          rw [← hr0]
          have := isLineAt_everywhere text r0.checkbox.start
          exact (isLineAt_is_lineAt this).2
        rw [h2]
        exact hcand_e.1
      · show r.lineStart text = s.offset
        rw [heq]; exact hcand_e.2 hf
    have heq_e : entryOf path text r = e :=
      only_one hstored.2.2.1 hmem_r (decide_eq_true hcand_r) he (decide_eq_true hstored.2.1)
    have hr_eq : r = e.source := congrArg Entry.source heq_e
    exact hne hr_eq
  simp only [insideLine, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq] at hin
  obtain ⟨⟨hne_ed, hall_ed⟩, hpw_ed⟩ := hin
  have he_lt_len : e.offset < text.length := by
    cases edits with
    | nil => exact absurd rfl hne_ed
    | cons ed _ =>
      have h1 := (hall_ed ed List.mem_cons_self).1.1.1
      have h2 := (hok.1 ed List.mem_cons_self).1
      have h3 := (hok.1 ed List.mem_cons_self).2
      omega
  have he_stop_le : lineStop text e.offset ≤ text.length := by
    unfold lineStop
    have htw := takeWhile_length_le (fun c => !isEol c) (text.drop e.offset)
    simp only [List.length_drop, List.length_take_of_le (by omega : e.offset ≤ text.length)] at htw ⊢
    omega
  have hlen_next := splice_length_eq hok
  have hmeaning_shift : ∀ t ∈ r.tokens, meaning next (shiftToken edits t) = meaning text t := by
    intro t ht
    have hct := hclear_tok t ht
    have h1 : clearOf text edits t.name = true :=
      List.all_eq_true.1 hct t.name (by simp [tokenSpans])
    have h2 : clearOf text edits t.arg = true :=
      List.all_eq_true.1 hct t.arg (by simp [tokenSpans])
    simp only [meaning, shiftToken, next, slice_splice_shiftSpan hok h1, slice_splice_shiftSpan hok h2]
  have hcb_bounds : r.checkbox.start ≤ r.checkbox.stop ∧ r.checkbox.stop ≤ text.length := by
    simp only [clearOf, Bool.and_eq_true, decide_eq_true_eq] at hclear_cb
    exact hclear_cb.1
  have hls_r := (line_is_the_whole_line text r.checkbox.start).1 (by omega)
  have hls_e := isLineAt_everywhere text e.offset
  have hstart_le_cb : lineStart text r.checkbox.start ≤ r.checkbox.start := hls_r.2.1
  have hcb_le_stop : r.checkbox.start ≤ lineStop text r.checkbox.start := by
    unfold lineStop
    rw [List.length_take_of_le (by omega)]; omega
  have hstop_le_len : lineStop text r.checkbox.start ≤ text.length := by
    unfold lineStop
    have htw := takeWhile_length_le (fun c => !isEol c) (text.drop r.checkbox.start)
    simp only [List.length_drop, List.length_take_of_le (by omega : r.checkbox.start ≤ text.length)] at htw ⊢
    omega
  have hline_disj : lineStop text r.checkbox.start < e.offset ∨
      lineStop text e.offset < lineStart text r.checkbox.start := by
    change lineStart text r.checkbox.start ≠ e.offset at hne_off
    by_cases hlt : lineStart text r.checkbox.start < e.offset
    · left
      by_cases hge : e.offset ≤ lineStop text r.checkbox.start
      · have he_start : lineStart text e.offset = e.offset := by
          obtain ⟨r0, _, hr0⟩ := List.mem_map.1 he
          rw [← hr0]
          exact (isLineAt_is_lineAt (isLineAt_everywhere text r0.checkbox.start)).1
        have hno_eol : ∀ i, lineStart text r.checkbox.start ≤ i → i < lineStop text r.checkbox.start →
            ∃ c, text[i]? = some c ∧ isEol c = false := by
          intro i hi1 hi2
          have hmem : text[i]'(by omega) ∈ lineAt text r.checkbox.start := by
            have hget := slice_reads_the_bytes_of_the_span text
              ⟨lineStart text r.checkbox.start, lineStop text r.checkbox.start⟩
              (i - lineStart text r.checkbox.start)
            simp only at hget
            rw [ite_eq_left (by omega), show lineStart text r.checkbox.start + (i - lineStart text r.checkbox.start) = i by omega,
              List.getElem?_eq_getElem (by omega : i < text.length)] at hget
            exact List.mem_of_getElem? hget
          have hclean := List.all_eq_true.1 hls_r.1.2.2.1 _ hmem
          exact ⟨text[i]'(by omega), List.getElem?_eq_getElem (by omega), by simpa using hclean⟩
        have he_prev : (text.take e.offset).getLast?.any isEol = true := by
          have := (isLineAt_everywhere text e.offset).2.2.2.2
          rw [he_start] at this
          rcases this with h0 | hlast
          · omega
          · exact hlast
        have hlt_e : e.offset - 1 < lineStop text r.checkbox.start := by omega
        obtain ⟨c, hc, hne_eol⟩ := hno_eol (e.offset - 1) (by omega) hlt_e
        have hgl : (text.take e.offset).getLast? = some c := by
          rw [List.getLast?_eq_getElem?, List.length_take_of_le (by omega),
            List.getElem?_take_of_lt (by omega)]
          exact hc
        rw [hgl] at he_prev
        simp [hne_eol] at he_prev
      · omega
    · right
      have hgt : e.offset < lineStart text r.checkbox.start := by omega
      by_cases hle : lineStart text r.checkbox.start ≤ lineStop text e.offset
      · have he_line := (line_is_the_whole_line text e.offset).1 (by omega)
        have he_start : lineStart text e.offset = e.offset := by
          obtain ⟨r0, _, hr0⟩ := List.mem_map.1 he
          rw [← hr0]
          exact (isLineAt_is_lineAt (isLineAt_everywhere text r0.checkbox.start)).1
        have hno_eol : ∀ i, e.offset ≤ i → i < lineStop text e.offset →
            ∃ c, text[i]? = some c ∧ isEol c = false := by
          intro i hi1 hi2
          have hmem : text[i]'(by omega) ∈ lineAt text e.offset := by
            have hget := slice_reads_the_bytes_of_the_span text ⟨e.offset, lineStop text e.offset⟩ (i - e.offset)
            simp only at hget
            rw [ite_eq_left (by omega), show e.offset + (i - e.offset) = i by omega,
              List.getElem?_eq_getElem (by omega : i < text.length)] at hget
            have : lineAt text e.offset = slice text ⟨e.offset, lineStop text e.offset⟩ := by
              unfold lineAt; rw [he_start]
            rw [this]
            exact List.mem_of_getElem? hget
          have hclean := List.all_eq_true.1 he_line.1.2.2.1 _ hmem
          exact ⟨text[i]'(by omega), List.getElem?_eq_getElem (by omega), by simpa using hclean⟩
        have hr_prev : (text.take (lineStart text r.checkbox.start)).getLast?.any isEol = true := by
          rcases hls_r.1.2.2.2.2 with h0 | hlast
          · omega
          · exact hlast
        obtain ⟨c, hc, hne_eol⟩ := hno_eol (lineStart text r.checkbox.start - 1) (by omega) (by omega)
        have hgl : (text.take (lineStart text r.checkbox.start)).getLast? = some c := by
          rw [List.getLast?_eq_getElem?, List.length_take_of_le (by omega),
            List.getElem?_take_of_lt (by omega)]
          exact hc
        rw [hgl] at hr_prev
        simp [hne_eol] at hr_prev
      · omega
  rcases hline_disj with hbef | haft
  · have htake_eq : next.take (lineStop text r.checkbox.start + 1) = text.take (lineStop text r.checkbox.start + 1) :=
      splice_take_before_all (by omega)
        (fun ed hed => by
          have h1 := (hall_ed ed hed).1.1.1; have h2 := hok.1 ed hed; exact ⟨by omega, h2.1, h2.2⟩)
    have hcb_shift : shiftSpan edits r.checkbox = r.checkbox :=
      shiftSpan_eq_self (fun ed hed => by have h1 := (hall_ed ed hed).1.1.1; have h2 := hok.1 ed hed; exact ⟨by omega, h2.1⟩)
    have hls_eq : (shiftTask edits r).lineStart next = r.lineStart text := by
      simp only [TaskSyntax.lineStart, shiftTask, hcb_shift]
      exact lineStart_of_take_eq (by omega) htake_eq
    have hst_eq : (shiftTask edits r).lineStop next = r.lineStop text := by
      simp only [TaskSyntax.lineStop, shiftTask, hcb_shift]
      exact (lineStop_of_take_eq (by omega) (by omega) htake_eq.symm).symm
    have h1_ls : lineStart next r.checkbox.start = lineStart text r.checkbox.start := by
      simpa [TaskSyntax.lineStart, shiftTask, hcb_shift] using hls_eq
    have h2_st : lineStop next r.checkbox.start = lineStop text r.checkbox.start := by
      simpa [TaskSyntax.lineStop, shiftTask, hcb_shift] using hst_eq
    have hline_eq : (shiftTask edits r).line next = r.line text := by
      simp only [TaskSyntax.line, lineAt, shiftTask, hcb_shift, h1_ls, h2_st]
      have htake_s : next.take (lineStop text r.checkbox.start) = text.take (lineStop text r.checkbox.start) := by
        have := congrArg (List.take (lineStop text r.checkbox.start)) htake_eq
        simpa [List.take_take, Nat.min_eq_left (by omega : lineStop text r.checkbox.start ≤ lineStop text r.checkbox.start + 1)] using this
      simp only [slice, ← List.drop_take]
      rw [htake_s]
    have hholds_eq : ∀ sp, clearOf text edits sp = true →
        (shiftTask edits r).holds next (shiftSpan edits sp) = r.holds text sp := by
      intro sp hsp
      simp only [clearOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hsp
      simp only [TaskSyntax.holds, TaskSyntax.lineStop, shiftTask, hcb_shift, h2_st]
      by_cases hsp_bef : sp.stop ≤ e.offset
      · have hsh : shiftSpan edits sp = sp :=
          shiftSpan_eq_self (fun ed hed => by have h1 := (hall_ed ed hed).1.1.1; have h2 := hok.1 ed hed; exact ⟨by omega, h2.1⟩)
        rw [hsh]
        rfl
      · have hgt_stop : lineStop text r.checkbox.start < sp.stop := by omega
        have hgt_shift : lineStop text r.checkbox.start < (shiftSpan edits sp).stop := by
          have hsub : ∀ (ls : List Splice),
              (∀ x ∈ ls, e.offset < x.span.start ∧ x.span.start ≤ x.span.stop ∧ x.span.stop ≤ sp.start) →
              ls.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
              (ls.map (fun x => x.span.stop - x.span.start)).sum ≤ sp.start - e.offset := by
            intro ls
            induction ls with
            | nil => intro _ _; simp
            | cons a as ihl =>
              intro ha hp
              rw [List.pairwise_cons] at hp
              have ha0 := ha a List.mem_cons_self
              have hlo : ∀ (xs : List Splice) (lo : Nat),
                  (∀ x ∈ xs, lo ≤ x.span.start ∧ x.span.start ≤ x.span.stop ∧ x.span.stop ≤ sp.start) →
                  xs.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
                  (xs.map (fun x => x.span.stop - x.span.start)).sum ≤ sp.start - lo := by
                intro xs
                induction xs with
                | nil => intro _ _ _; simp
                | cons u us ihu =>
                  intro lo hu hpu
                  rw [List.pairwise_cons] at hpu
                  have hu0 := hu u List.mem_cons_self
                  have hr' := ihu u.span.stop (fun x hx => ⟨hpu.1 x hx, (hu x (List.mem_cons_of_mem _ hx)).2⟩) hpu.2
                  simp only [List.map_cons, List.sum_cons]; omega
              have hr' := hlo as a.span.stop (fun x hx => ⟨hp.1 x hx, (ha x (List.mem_cons_of_mem _ hx)).2⟩) hp.2
              simp only [List.map_cons, List.sum_cons]; omega
          have hrem := hsub (edits.filter (fun x => decide (x.span.stop ≤ sp.start)))
            (fun x hx => by
              obtain ⟨hxm, hxd⟩ := List.mem_filter.1 hx
              have h1 := hall_ed x hxm
              have h2 := hok.1 x hxm
              exact ⟨h1.1.1.1, h2.1, of_decide_eq_true hxd⟩)
            (hok.2.filter _)
          unfold shiftSpan; dsimp only; omega
        simp [show ¬ sp.stop ≤ lineStop text r.checkbox.start by omega,
          show ¬ (shiftSpan edits sp).stop ≤ lineStop text r.checkbox.start by omega]
    have hltoks : (shiftTask edits r).lineTokens next = (r.lineTokens text).map (shiftToken edits) := by
      simp only [TaskSyntax.lineTokens, shiftTask, List.filter_map]
      congr 1
      refine List.filter_congr (fun t ht => ?_)
      have hct := List.all_eq_true.1 (hclear_tok t ht) t.span (by simp [tokenSpans])
      exact hholds_eq t.span hct
    have hlprios : (shiftTask edits r).linePriorities next =
        (r.linePriorities text).map (fun p => (shiftSpan edits p.1, p.2)) := by
      simp only [TaskSyntax.linePriorities, shiftTask, List.filter_map]
      congr 1
      refine List.filter_congr (fun p hp => hholds_eq p.1 (hclear_prio p hp))
    have htitle_eq : title next (shiftTask edits r) = title text r := by
      rw [title_shows_the_visible_words next (shiftTask edits r), title_shows_the_visible_words text r]
      rw [hltoks, hlprios]
      simp only [shiftTask, hcb_shift, h2_st]
      have hfilt : (List.range' r.checkbox.stop (lineStop text r.checkbox.start - r.checkbox.stop)).filter
          (fun pos => !((r.lineTokens text).map (shiftToken edits)).any
            (fun t => (meaning next t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
            !((r.linePriorities text).map (fun p => (shiftSpan edits p.1, p.2))).any
              (fun p => decide (p.1.start ≤ pos ∧ pos < p.1.stop))) =
        (List.range' r.checkbox.stop (lineStop text r.checkbox.start - r.checkbox.stop)).filter
          (fun pos => !(r.lineTokens text).any
            (fun t => (meaning text t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
            !(r.linePriorities text).any
              (fun p => decide (p.1.start ≤ pos ∧ pos < p.1.stop))) := by
        refine List.filter_congr (fun pos hpos => ?_)
        rw [List.any_map, List.any_map]
        congr 1
        · congr 1
          refine list_any_congr (fun t ht => ?_)
          have ht_mem := (List.mem_filter.1 ht).1
          have ht_holds := (List.mem_filter.1 ht).2
          simp only [TaskSyntax.holds, TaskSyntax.lineStop, Bool.and_eq_true, decide_eq_true_eq] at ht_holds
          have hct_sp : clearOf text edits t.span = true :=
            List.all_eq_true.1 (hclear_tok t ht_mem) t.span (by simp [tokenSpans])
          have ht_le : t.span.start ≤ t.span.stop := by
            simp only [clearOf, Bool.and_eq_true, decide_eq_true_eq] at hct_sp; exact hct_sp.1.1
          have hsh : shiftSpan edits t.span = t.span :=
            shiftSpan_eq_self (fun ed hed => by
              have h1 := (hall_ed ed hed).1.1.1
              have h2 := (hok.1 ed hed).1
              have h3 : t.span.stop ≤ lineStop text r.checkbox.start := of_decide_eq_true ht_holds.2
              exact ⟨by omega, h2⟩)
          simp only [Function.comp_apply]
          rw [hmeaning_shift t ht_mem]
          simp only [shiftToken, hsh]
        · congr 1
          refine list_any_congr (fun p hp => ?_)
          have hp_mem := (List.mem_filter.1 hp).1
          have hp_holds := (List.mem_filter.1 hp).2
          simp only [TaskSyntax.holds, TaskSyntax.lineStop, Bool.and_eq_true, decide_eq_true_eq] at hp_holds
          have hcp : clearOf text edits p.1 = true := hclear_prio p hp_mem
          have hp_le : p.1.start ≤ p.1.stop := by
            simp only [clearOf, Bool.and_eq_true, decide_eq_true_eq] at hcp; exact hcp.1.1
          have hsh : shiftSpan edits p.1 = p.1 :=
            shiftSpan_eq_self (fun ed hed => by
              have h1 := (hall_ed ed hed).1.1.1
              have h2 := (hok.1 ed hed).1
              have h3 : p.1.stop ≤ lineStop text r.checkbox.start := of_decide_eq_true hp_holds.2
              exact ⟨by omega, h2⟩)
          simp only [Function.comp_apply, hsh]
      rw [hfilt]
      congr 2
      refine list_filterMap_congr (fun pos hpos => ?_)
      have hrng := List.mem_range'_1.1 (List.mem_filter.1 hpos).1
      have h1 : next[pos]? = (next.take (lineStop text r.checkbox.start + 1))[pos]? :=
        (List.getElem?_take_of_lt (by omega)).symm
      have h2 : text[pos]? = (text.take (lineStop text r.checkbox.start + 1))[pos]? :=
        (List.getElem?_take_of_lt (by omega)).symm
      rw [h1, h2, htake_eq]
    have hlt_e : (entryOf path text r).offset < e.offset := by
      show lineStart text r.checkbox.start < e.offset; omega
    have hsched_eq : schedTokens next (shiftTask edits r) =
        (schedTokens text r).map (fun p => (shiftToken edits p.1, p.2)) := by
      simp only [schedTokens, hltoks, List.filterMap_map]
      rw [List.map_filterMap]
      refine list_filterMap_congr (fun t ht => ?_)
      simp only [Function.comp_apply, hmeaning_shift t (List.mem_filter.1 ht).1]
      rcases meaning text t with _ | (_ | _ | _ | _) <;> rfl
    have hdue_eq : dueTokens next (shiftTask edits r) =
        (dueTokens text r).map (fun p => (shiftToken edits p.1, p.2)) := by
      simp only [dueTokens, hltoks, List.filterMap_map]
      rw [List.map_filterMap]
      refine list_filterMap_congr (fun t ht => ?_)
      simp only [Function.comp_apply, hmeaning_shift t (List.mem_filter.1 ht).1]
      rcases meaning text t with _ | (_ | _ | _ | _) <;> rfl
    have hrep_eq : repeatTokens next (shiftTask edits r) =
        (repeatTokens text r).map (fun p => (shiftToken edits p.1, p.2)) := by
      simp only [repeatTokens, hltoks, List.filterMap_map]
      rw [List.map_filterMap]
      refine list_filterMap_congr (fun t ht => ?_)
      simp only [Function.comp_apply, hmeaning_shift t (List.mem_filter.1 ht).1]
      rcases meaning text t with _ | (_ | _ | _ | _) <;> rfl
    have hinv_eq : invalidTokens next (shiftTask edits r) =
        (invalidTokens text r).map (shiftToken edits) := by
      simp only [invalidTokens, hltoks, List.filter_map]
      congr 1
      refine List.filter_congr (fun t ht => ?_)
      simp only [Function.comp_apply, hmeaning_shift t (List.mem_filter.1 ht).1]
    have hlt_e' : (entryOf path text r).toFacts.offset < e.offset := hlt_e
    unfold carried
    rw [ite_eq_left hlt_e']
    simp only [entryOf, taskOf, hls_eq, hline_eq,
      htitle_eq, hlprios, hsched_eq, hdue_eq, hrep_eq, hinv_eq,
      List.head?_map, Option.map_map, List.length_map]
    rfl
  · let add := (edits.map (·.put.length)).sum
    let rem := (edits.map (fun ed => ed.span.stop - ed.span.start)).sum
    have hall_le_stop : ∀ ed ∈ edits, ed.span.stop ≤ lineStop text e.offset :=
      fun ed hed => (hall_ed ed hed).1.2
    have hrem_le_stop : rem ≤ lineStop text e.offset := by
      have hsub : ∀ (ls : List Splice) (lo : Nat),
          (∀ x ∈ ls, lo ≤ x.span.start ∧ x.span.start ≤ x.span.stop ∧ x.span.stop ≤ lineStop text e.offset) →
          ls.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
          (ls.map (fun x => x.span.stop - x.span.start)).sum ≤ lineStop text e.offset - lo := by
        intro ls
        induction ls with
        | nil => intro _ _ _; simp
        | cons a as ihl =>
          intro lo ha hp
          rw [List.pairwise_cons] at hp
          have ha0 := ha a List.mem_cons_self
          have hr' := ihl a.span.stop (fun x hx => ⟨hp.1 x hx, (ha x (List.mem_cons_of_mem _ hx)).2⟩) hp.2
          simp only [List.map_cons, List.sum_cons]; omega
      simpa [rem] using hsub edits 0 (fun x hx => ⟨Nat.zero_le _, (hok.1 x hx).1, hall_le_stop x hx⟩) hok.2
    have hdrop_prev : next.drop (lineStart text r.checkbox.start - 1 + add - rem) =
        text.drop (lineStart text r.checkbox.start - 1) :=
      splice_drop_after_all (by omega) hok (fun ed hed => by have := hall_le_stop ed hed; omega)
    have hdrop_start : next.drop (lineStart text r.checkbox.start + add - rem) =
        text.drop (lineStart text r.checkbox.start) :=
      splice_drop_after_all (by omega) hok (fun ed hed => by have := hall_le_stop ed hed; omega)
    have hcb_shift : shiftSpan edits r.checkbox =
        ⟨r.checkbox.start + add - rem, r.checkbox.stop + add - rem⟩ :=
      shiftSpan_eq_add (fun ed hed => by have := hall_le_stop ed hed; omega)
    have hlen_next1 : next.length + rem = text.length + add := hlen_next.1
    have hpos_le_next : r.checkbox.start + add - rem ≤ next.length := by omega
    have hls_eq : (shiftTask edits r).lineStart next = r.lineStart text + add - rem := by
      have hline_n : IsLineAt next (lineStart text r.checkbox.start + add - rem) (lineAt text r.checkbox.start) := by
        have hline_r := hls_r.1
        refine ⟨by omega, ?_, hline_r.2.2.1, ?_, ?_⟩
        · have h1 := hline_r.2.1
          have hdrop_r : text.drop (lineStart text r.checkbox.start) =
              lineAt text r.checkbox.start ++
              text.drop (lineStart text r.checkbox.start + (lineAt text r.checkbox.start).length) := by
            conv => lhs; arg 2; rw [h1]
            rw [List.append_assoc, List.drop_left' (List.length_take_of_le (by omega))]
          have hdrop_n_end : next.drop (lineStart text r.checkbox.start + add - rem + (lineAt text r.checkbox.start).length) =
              text.drop (lineStart text r.checkbox.start + (lineAt text r.checkbox.start).length) := by
            rw [← List.drop_drop, hdrop_start, List.drop_drop]
          conv => lhs; rw [← List.take_append_drop (lineStart text r.checkbox.start + add - rem) next,
            hdrop_start, hdrop_r, ← hdrop_n_end, ← List.append_assoc]
        · rw [← List.drop_drop, hdrop_start, List.drop_drop]
          exact hline_r.2.2.2.1
        · right
          have hprev_r : (text.take (lineStart text r.checkbox.start)).getLast?.any isEol = true := by
            rcases hline_r.2.2.2.2 with h0 | hlast
            · omega
            · exact hlast
          have hget_r : text[lineStart text r.checkbox.start - 1]? = (text.take (lineStart text r.checkbox.start)).getLast? := by
            rw [List.getLast?_eq_getElem?, List.length_take_of_le (by omega),
              List.getElem?_take_of_lt (by omega)]
          have hget_n : next[lineStart text r.checkbox.start - 1 + add - rem]? = text[lineStart text r.checkbox.start - 1]? := by
            have := congrArg List.head? hdrop_prev
            rwa [List.head?_drop, List.head?_drop] at this
          have hgl_n : (next.take (lineStart text r.checkbox.start + add - rem)).getLast? =
              next[lineStart text r.checkbox.start - 1 + add - rem]? := by
            rw [List.getLast?_eq_getElem?, List.length_take_of_le (by omega),
              List.getElem?_take_of_lt (by omega),
              show lineStart text r.checkbox.start + add - rem - 1 = lineStart text r.checkbox.start - 1 + add - rem by omega]
          rw [hgl_n, hget_n, hget_r]
          exact hprev_r
      have hcb_in : lineStart text r.checkbox.start + add - rem ≤ r.checkbox.start + add - rem ∧
          r.checkbox.start + add - rem ≤ lineStart text r.checkbox.start + add - rem + (lineAt text r.checkbox.start).length := by
        have hlen_l : (lineAt text r.checkbox.start).length =
            lineStop text r.checkbox.start - lineStart text r.checkbox.start :=
          slice_length text hstop_le_len
        omega
      have hls_same : lineStart next (r.checkbox.start + add - rem) = lineStart text r.checkbox.start + add - rem := by
        have h1 := (line_is_the_whole_line next (r.checkbox.start + add - rem)).1 hpos_le_next
        have h2 : lineStart next (r.checkbox.start + add - rem) = lineStart text r.checkbox.start + add - rem := by
          by_cases hlt : lineStart next (r.checkbox.start + add - rem) < lineStart text r.checkbox.start + add - rem
          · have hgl_n : (next.take (lineStart text r.checkbox.start + add - rem)).getLast?.any isEol = true := by
              rcases hline_n.2.2.2.2 with h0 | hlast
              · omega
              · exact hlast
            have hmem : next[lineStart text r.checkbox.start + add - rem - 1]'(by omega) ∈
                lineAt next (r.checkbox.start + add - rem) := by
              have hget := slice_reads_the_bytes_of_the_span next
                ⟨lineStart next (r.checkbox.start + add - rem), lineStop next (r.checkbox.start + add - rem)⟩
                (lineStart text r.checkbox.start + add - rem - 1 - lineStart next (r.checkbox.start + add - rem))
              simp only at hget
              have hle_st : r.checkbox.start + add - rem ≤ lineStop next (r.checkbox.start + add - rem) := by
                unfold lineStop; rw [List.length_take_of_le hpos_le_next]; omega
              rw [ite_eq_left (by omega),
                show lineStart next (r.checkbox.start + add - rem) +
                  (lineStart text r.checkbox.start + add - rem - 1 - lineStart next (r.checkbox.start + add - rem)) =
                  lineStart text r.checkbox.start + add - rem - 1 by omega,
                List.getElem?_eq_getElem (by omega : lineStart text r.checkbox.start + add - rem - 1 < next.length)] at hget
              exact List.mem_of_getElem? hget
            have hclean := List.all_eq_true.1 h1.1.2.2.1 _ hmem
            rw [List.getLast?_eq_getElem?, List.length_take_of_le (by omega),
              List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega)] at hgl_n
            simp at hclean hgl_n; rw [hclean] at hgl_n; cases hgl_n
          · by_cases hgt : lineStart text r.checkbox.start + add - rem < lineStart next (r.checkbox.start + add - rem)
            · have hgl_1 : (next.take (lineStart next (r.checkbox.start + add - rem))).getLast?.any isEol = true := by
                rcases h1.1.2.2.2.2 with h0 | hlast
                · omega
                · exact hlast
              have hmem : next[lineStart next (r.checkbox.start + add - rem) - 1]'(by omega) ∈ lineAt text r.checkbox.start := by
                have hget := slice_reads_the_bytes_of_the_span next
                  ⟨lineStart text r.checkbox.start + add - rem,
                    lineStart text r.checkbox.start + add - rem + (lineAt text r.checkbox.start).length⟩
                  (lineStart next (r.checkbox.start + add - rem) - 1 - (lineStart text r.checkbox.start + add - rem))
                simp only at hget
                have hcb_le := h1.2.1
                have hline_slice : slice next ⟨lineStart text r.checkbox.start + add - rem,
                    lineStart text r.checkbox.start + add - rem + (lineAt text r.checkbox.start).length⟩ =
                    lineAt text r.checkbox.start := by
                  simp only [slice, Nat.add_sub_cancel_left]
                  conv => lhs; rw [hline_n.2.1]
                  rw [List.append_assoc, List.drop_left' (by simp; omega), List.take_left' rfl]
                rw [ite_eq_left (by omega),
                  show lineStart text r.checkbox.start + add - rem +
                    (lineStart next (r.checkbox.start + add - rem) - 1 - (lineStart text r.checkbox.start + add - rem)) =
                    lineStart next (r.checkbox.start + add - rem) - 1 by omega,
                  List.getElem?_eq_getElem (by omega : lineStart next (r.checkbox.start + add - rem) - 1 < next.length)] at hget
                rw [hline_slice] at hget
                exact List.mem_of_getElem? hget
              have hclean := List.all_eq_true.1 hline_n.2.2.1 _ hmem
              rw [List.getLast?_eq_getElem?, List.length_take_of_le (by omega),
                List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega)] at hgl_1
              simp at hclean hgl_1; rw [hclean] at hgl_1; cases hgl_1
            · omega
        exact h2
      simpa [TaskSyntax.lineStart, shiftTask, hcb_shift] using hls_same
    have hst_eq : (shiftTask edits r).lineStop next = r.lineStop text + add - rem := by
      have hdrop_cb : next.drop (r.checkbox.start + add - rem) = text.drop r.checkbox.start := by
        rw [show r.checkbox.start + add - rem =
            (lineStart text r.checkbox.start + add - rem) + (r.checkbox.start - lineStart text r.checkbox.start) by omega,
          ← List.drop_drop, hdrop_start, List.drop_drop,
          show lineStart text r.checkbox.start + (r.checkbox.start - lineStart text r.checkbox.start) =
            r.checkbox.start by omega]
      simp only [TaskSyntax.lineStop, lineStop, shiftTask, hcb_shift,
        List.length_take_of_le hpos_le_next, List.length_take_of_le (by omega : r.checkbox.start ≤ text.length), hdrop_cb]
      omega
    have h1_ls : lineStart next (r.checkbox.start + add - rem) = lineStart text r.checkbox.start + add - rem := by
      simpa [TaskSyntax.lineStart, shiftTask, hcb_shift] using hls_eq
    have h2_st : lineStop next (r.checkbox.start + add - rem) = lineStop text r.checkbox.start + add - rem := by
      simpa [TaskSyntax.lineStop, shiftTask, hcb_shift] using hst_eq
    have hline_eq : (shiftTask edits r).line next = r.line text := by
      simp only [TaskSyntax.line, lineAt, shiftTask, hcb_shift, h1_ls, h2_st]
      simp only [slice, hdrop_start, show lineStop text r.checkbox.start + add - rem - (lineStart text r.checkbox.start + add - rem) =
        lineStop text r.checkbox.start - lineStart text r.checkbox.start by omega]
    have hholds_eq : ∀ sp, clearOf text edits sp = true →
        (shiftTask edits r).holds next (shiftSpan edits sp) = r.holds text sp := by
      intro sp hsp
      simp only [clearOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hsp
      simp only [TaskSyntax.holds, TaskSyntax.lineStop, shiftTask, hcb_shift, h2_st]
      by_cases hsp_aft : lineStart text r.checkbox.start ≤ sp.start
      · have hsh : shiftSpan edits sp = ⟨sp.start + add - rem, sp.stop + add - rem⟩ :=
          shiftSpan_eq_add (fun ed hed => by have := hall_le_stop ed hed; omega)
        rw [hsh]
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        have hmono : ∀ x y : Nat, rem ≤ x → rem ≤ y → (x + add - rem ≤ y + add - rem ↔ x ≤ y) :=
          fun x y hx hy => by omega
        have hsp1 := hsp.1.1
        have hcb1 := hcb_bounds.1
        rw [hmono r.checkbox.stop sp.start (by omega) (by omega),
          hmono sp.stop (lineStop text r.checkbox.start) (by omega) (by omega)]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, decide_eq_true h2⟩, fun ⟨h1, h2⟩ => ⟨h1, of_decide_eq_true h2⟩⟩
      · have hlt_st : sp.start < r.checkbox.stop := by omega
        have hlt_sh : (shiftSpan edits sp).start < r.checkbox.stop + add - rem := by
          have hadd_le : ((edits.filter (fun x => decide (x.span.stop ≤ sp.start))).map (·.put.length)).sum ≤ add := by
            have hsub : ∀ (ls : List Splice) (p : Splice → Bool),
                ((ls.filter p).map (·.put.length)).sum ≤ (ls.map (·.put.length)).sum := by
              intro ls p
              induction ls with
              | nil => simp
              | cons a as ihs => cases hpa : p a <;> simp [hpa] <;> omega
            exact hsub edits _
          have hrem_split : rem =
              ((edits.filter (fun x => decide (x.span.stop ≤ sp.start))).map (fun x => x.span.stop - x.span.start)).sum +
              ((edits.filter (fun x => !decide (x.span.stop ≤ sp.start))).map (fun x => x.span.stop - x.span.start)).sum := by
            have hsp_sum : ∀ (ls : List Splice) (p : Splice → Bool),
                (ls.map (fun x => x.span.stop - x.span.start)).sum =
                ((ls.filter p).map (fun x => x.span.stop - x.span.start)).sum +
                ((ls.filter (fun x => !p x)).map (fun x => x.span.stop - x.span.start)).sum := by
              intro ls p
              induction ls with
              | nil => simp
              | cons a as ihs => cases hpa : p a <;> simp [hpa] <;> omega
            exact hsp_sum edits _
          have hrem_after : ((edits.filter (fun x => !decide (x.span.stop ≤ sp.start))).map
              (fun x => x.span.stop - x.span.start)).sum ≤ lineStop text e.offset - sp.start := by
            have hsub : ∀ (ls : List Splice) (lo : Nat),
                (∀ x ∈ ls, lo ≤ x.span.start ∧ x.span.start ≤ x.span.stop ∧ x.span.stop ≤ lineStop text e.offset) →
                ls.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
                (ls.map (fun x => x.span.stop - x.span.start)).sum ≤ lineStop text e.offset - lo := by
              intro ls
              induction ls with
              | nil => intro _ _ _; simp
              | cons a as ihl =>
                intro lo ha hp
                rw [List.pairwise_cons] at hp
                have ha0 := ha a List.mem_cons_self
                have hr' := ihl a.span.stop (fun x hx => ⟨hp.1 x hx, (ha x (List.mem_cons_of_mem _ hx)).2⟩) hp.2
                simp only [List.map_cons, List.sum_cons]; omega
            exact hsub (edits.filter (fun x => !decide (x.span.stop ≤ sp.start))) sp.start
              (fun x hx => by
                obtain ⟨hxm, hxd⟩ := List.mem_filter.1 hx
                have hnot : ¬ x.span.stop ≤ sp.start := by simpa using hxd
                rcases hsp.2 x hxm with hle | ⟨hlt, _⟩
                · exact absurd hle hnot
                · exact ⟨by omega, (hok.1 x hxm).1, hall_le_stop x hxm⟩)
              (hok.2.filter _)
          unfold shiftSpan; dsimp only; omega
        simp [show ¬ r.checkbox.stop ≤ sp.start by omega,
          show ¬ r.checkbox.stop + add - rem ≤ (shiftSpan edits sp).start by omega]
    have hltoks : (shiftTask edits r).lineTokens next = (r.lineTokens text).map (shiftToken edits) := by
      simp only [TaskSyntax.lineTokens, shiftTask, List.filter_map]
      congr 1
      refine List.filter_congr (fun t ht => ?_)
      exact hholds_eq t.span (List.all_eq_true.1 (hclear_tok t ht) t.span (by simp [tokenSpans]))
    have hlprios : (shiftTask edits r).linePriorities next =
        (r.linePriorities text).map (fun p => (shiftSpan edits p.1, p.2)) := by
      simp only [TaskSyntax.linePriorities, shiftTask, List.filter_map]
      congr 1
      refine List.filter_congr (fun p hp => hholds_eq p.1 (hclear_prio p hp))
    have htitle_eq : title next (shiftTask edits r) = title text r := by
      rw [title_shows_the_visible_words next (shiftTask edits r), title_shows_the_visible_words text r]
      rw [hltoks, hlprios]
      simp only [shiftTask, hcb_shift, h2_st]
      have hlen_rng : lineStop text r.checkbox.start + add - rem - (r.checkbox.stop + add - rem) =
          lineStop text r.checkbox.start - r.checkbox.stop := by omega
      rw [hlen_rng]
      have hrng_map : List.range' (r.checkbox.stop + add - rem) (lineStop text r.checkbox.start - r.checkbox.stop) =
          (List.range' r.checkbox.stop (lineStop text r.checkbox.start - r.checkbox.stop)).map (fun pos => pos + add - rem) := by
        have hgen : ∀ (n a : Nat), lineStart text r.checkbox.start ≤ a →
            List.range' (a + add - rem) n = (List.range' a n).map (fun pos => pos + add - rem) := by
          intro n
          induction n with
          | zero => intro _ _; rfl
          | succ n ihn =>
            intro a ha
            rw [List.range'_succ, List.range'_succ, List.map_cons,
              show a + add - rem + 1 = (a + 1) + add - rem by omega, ihn (a + 1) (by omega)]
        exact hgen (lineStop text r.checkbox.start - r.checkbox.stop) r.checkbox.stop (by omega)
      rw [hrng_map, List.filter_map, List.filterMap_map]
      congr 2
      have hfilt : (List.range' r.checkbox.stop (lineStop text r.checkbox.start - r.checkbox.stop)).filter
          ((fun pos => !((r.lineTokens text).map (shiftToken edits)).any
            (fun t => (meaning next t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
            !((r.linePriorities text).map (fun p => (shiftSpan edits p.1, p.2))).any
              (fun p => decide (p.1.start ≤ pos ∧ pos < p.1.stop))) ∘ (fun pos => pos + add - rem)) =
        (List.range' r.checkbox.stop (lineStop text r.checkbox.start - r.checkbox.stop)).filter
          (fun pos => !(r.lineTokens text).any
            (fun t => (meaning text t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
            !(r.linePriorities text).any
              (fun p => decide (p.1.start ≤ pos ∧ pos < p.1.stop))) := by
        refine List.filter_congr (fun pos hpos => ?_)
        have hrng := List.mem_range'_1.1 hpos
        simp only [Function.comp_apply, List.any_map]
        congr 1
        · congr 1
          refine list_any_congr (fun t ht => ?_)
          have ht_mem := (List.mem_filter.1 ht).1
          have ht_holds := (List.mem_filter.1 ht).2
          simp only [TaskSyntax.holds, TaskSyntax.lineStop, Bool.and_eq_true, decide_eq_true_eq] at ht_holds
          have hsh : shiftSpan edits t.span = ⟨t.span.start + add - rem, t.span.stop + add - rem⟩ :=
            shiftSpan_eq_add (fun ed hed => by have := hall_le_stop ed hed; omega)
          simp only [Function.comp_apply]
          rw [hmeaning_shift t ht_mem]
          simp only [shiftToken, hsh]
          congr 1; simp only [decide_eq_decide]; omega
        · congr 1
          refine list_any_congr (fun p hp => ?_)
          have hp_holds := (List.mem_filter.1 hp).2
          simp only [TaskSyntax.holds, TaskSyntax.lineStop, Bool.and_eq_true, decide_eq_true_eq] at hp_holds
          have hsh : shiftSpan edits p.1 = ⟨p.1.start + add - rem, p.1.stop + add - rem⟩ :=
            shiftSpan_eq_add (fun ed hed => by have := hall_le_stop ed hed; omega)
          simp only [Function.comp_apply, hsh, decide_eq_decide]; omega
      rw [hfilt]
      refine list_filterMap_congr (fun pos hpos => ?_)
      have hrng := List.mem_range'_1.1 (List.mem_filter.1 hpos).1
      simp only [Function.comp_apply]
      have hget : next[pos + add - rem]? = text[pos]? := by
        have h1 : next[pos + add - rem]? = (next.drop (lineStart text r.checkbox.start + add - rem))[pos - lineStart text r.checkbox.start]? := by
          rw [List.getElem?_drop]; congr 1; omega
        have h2 : text[pos]? = (text.drop (lineStart text r.checkbox.start))[pos - lineStart text r.checkbox.start]? := by
          rw [List.getElem?_drop]; congr 1; omega
        rw [h1, h2, hdrop_start]
      exact hget
    have hge_e : ¬ (entryOf path text r).toFacts.offset < e.offset := by
      have he_le_stop : e.offset ≤ lineStop text e.offset := by
        unfold lineStop; rw [List.length_take_of_le (by omega)]; omega
      show ¬ lineStart text r.checkbox.start < e.offset; omega
    have hoff_eq : r.lineStart text + add - rem = r.lineStart text + next.length - text.length := by
      change lineStart text r.checkbox.start + add - rem =
        lineStart text r.checkbox.start + next.length - text.length
      dsimp only [add, rem] at hlen_next1 hrem_le_stop ⊢
      omega
    have hsched_eq : schedTokens next (shiftTask edits r) =
        (schedTokens text r).map (fun p => (shiftToken edits p.1, p.2)) := by
      simp only [schedTokens, hltoks, List.filterMap_map]
      rw [List.map_filterMap]
      refine list_filterMap_congr (fun t ht => ?_)
      simp only [Function.comp_apply, hmeaning_shift t (List.mem_filter.1 ht).1]
      rcases meaning text t with _ | (_ | _ | _ | _) <;> rfl
    have hdue_eq : dueTokens next (shiftTask edits r) =
        (dueTokens text r).map (fun p => (shiftToken edits p.1, p.2)) := by
      simp only [dueTokens, hltoks, List.filterMap_map]
      rw [List.map_filterMap]
      refine list_filterMap_congr (fun t ht => ?_)
      simp only [Function.comp_apply, hmeaning_shift t (List.mem_filter.1 ht).1]
      rcases meaning text t with _ | (_ | _ | _ | _) <;> rfl
    have hrep_eq : repeatTokens next (shiftTask edits r) =
        (repeatTokens text r).map (fun p => (shiftToken edits p.1, p.2)) := by
      simp only [repeatTokens, hltoks, List.filterMap_map]
      rw [List.map_filterMap]
      refine list_filterMap_congr (fun t ht => ?_)
      simp only [Function.comp_apply, hmeaning_shift t (List.mem_filter.1 ht).1]
      rcases meaning text t with _ | (_ | _ | _ | _) <;> rfl
    have hinv_eq : invalidTokens next (shiftTask edits r) =
        (invalidTokens text r).map (shiftToken edits) := by
      simp only [invalidTokens, hltoks, List.filter_map]
      congr 1
      refine List.filter_congr (fun t ht => ?_)
      simp only [Function.comp_apply, hmeaning_shift t (List.mem_filter.1 ht).1]
    unfold carried
    rw [ite_eq_right hge_e]
    simp only [entryOf, taskOf, hls_eq, hoff_eq, hline_eq,
      htitle_eq, hlprios, hsched_eq, hdue_eq, hrep_eq, hinv_eq,
      List.head?_map, Option.map_map, List.length_map]
    rfl

end AnthologyWriteback
