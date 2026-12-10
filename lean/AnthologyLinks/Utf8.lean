import AnthologyLinks.Bytes

namespace AnthologyLinks

theorem isUtf8_iff {text : Bytes} :
    isUtf8 text = true ↔ ∃ chars : List Char, text = chars.flatMap String.utf8EncodeChar := by
  unfold isUtf8
  rw [ByteArray.validateUTF8_eq_true_iff]
  constructor
  · rintro ⟨chars, h⟩
    refine ⟨chars, ?_⟩
    have := congrArg (fun x => x.data.toList) h
    simpa [List.utf8Encode] using this
  · rintro ⟨chars, rfl⟩
    exact ⟨chars, by simp [List.utf8Encode]⟩

theorem isUtf8_char (c : Char) : isUtf8 (String.utf8EncodeChar c) = true :=
  isUtf8_iff.2 ⟨[c], by simp⟩

theorem isUtf8_append {p q : Bytes} (hp : isUtf8 p = true) (hq : isUtf8 q = true) :
    isUtf8 (p ++ q) = true := by
  obtain ⟨x, rfl⟩ := isUtf8_iff.1 hp
  obtain ⟨y, rfl⟩ := isUtf8_iff.1 hq
  exact isUtf8_iff.2 ⟨x ++ y, by simp⟩

theorem isUtf8_ascii {b : UInt8} (h : b < 128) : isUtf8 [b] = true :=
  forall_byte (P := fun b => b < 128 → isUtf8 [b] = true) (by decide +kernel) b h

theorem char_cons (c : Char) : ∃ b t, String.utf8EncodeChar c = b :: t := by
  have h := String.length_utf8EncodeChar c
  have := c.utf8Size_pos
  cases hc : String.utf8EncodeChar c with
  | nil => rw [hc, List.length_nil] at h; omega
  | cons b t => exact ⟨b, t, rfl⟩

theorem starts_char {b : UInt8} {t : Bytes} (h : isUtf8 (b :: t) = true) : b.IsUTF8FirstByte := by
  obtain ⟨chars, h⟩ := isUtf8_iff.1 h
  cases chars with
  | nil => simp at h
  | cons c chars =>
    obtain ⟨x, u, hc⟩ := char_cons c
    have first := (UInt8.isUTF8FirstByte_getElem_utf8EncodeChar (c := c) (i := 0)
      (hi := by rw [hc]; simp)).2 rfl
    simp only [hc, List.getElem_cons_zero] at first
    rw [List.flatMap_cons, hc, List.cons_append, List.cons.injEq] at h
    exact h.1 ▸ first

theorem first_of_char {c : Char} {p t : Bytes} {b : UInt8} (first : b.IsUTF8FirstByte)
    (h : String.utf8EncodeChar c = p ++ b :: t) : p = [] := by
  refine List.length_eq_zero_iff.1 ((UInt8.isUTF8FirstByte_getElem_utf8EncodeChar (c := c)
    (hi := by rw [h]; simp)).1 ?_)
  simpa [h] using first

theorem isUtf8_split {p t : Bytes} {b : UInt8} (first : b.IsUTF8FirstByte)
    (h : isUtf8 (p ++ b :: t) = true) : isUtf8 p = true ∧ isUtf8 (b :: t) = true := by
  obtain ⟨chars, e⟩ := isUtf8_iff.1 h
  clear h
  induction chars generalizing p with
  | nil => simp at e
  | cons c chars ih =>
    rw [List.flatMap_cons] at e
    rcases List.append_eq_append_iff.1 e with ⟨u, hu, rest⟩ | ⟨u, rfl, rest⟩
    · cases u with
      | nil =>
        rw [List.append_nil] at hu
        rw [List.nil_append] at rest
        exact ⟨hu ▸ isUtf8_char c, rest ▸ isUtf8_iff.2 ⟨chars, rfl⟩⟩
      | cons x u =>
        rw [List.cons_append, List.cons.injEq] at rest
        obtain rfl := first_of_char first (rest.1 ▸ hu)
        rw [List.nil_append] at e
        exact ⟨rfl, e ▸ isUtf8_iff.2 ⟨c :: chars, by simp⟩⟩
    · have := ih rest.symm
      exact ⟨isUtf8_append (isUtf8_char c) this.1, this.2⟩

theorem isUtf8_after_char {c : Char} {t : Bytes} (h : isUtf8 (String.utf8EncodeChar c ++ t) = true) :
    isUtf8 t = true := by
  unfold isUtf8 at h ⊢
  rw [ByteArray.validateUTF8_eq_true_iff] at h ⊢
  rw [List.toByteArray_append, ← List.utf8Encode_singleton] at h
  exact ByteArray.isValidUTF8_utf8Encode_singleton_append_iff.1 h

theorem isUtf8_after {p t : Bytes} (hp : isUtf8 p = true) (h : isUtf8 (p ++ t) = true) :
    isUtf8 t = true := by
  obtain ⟨chars, rfl⟩ := isUtf8_iff.1 hp
  clear hp
  induction chars with
  | nil => exact h
  | cons c chars ih =>
    rw [List.flatMap_cons, List.append_assoc] at h
    exact ih (isUtf8_after_char h)

theorem charLength_char (c : Char) (t : Bytes) :
    charLength (String.utf8EncodeChar c ++ t) = (String.utf8EncodeChar c).length := by
  rw [charLength, List.toByteArray_append, ByteArray.utf8DecodeChar?_utf8EncodeChar_append,
    String.length_utf8EncodeChar]
  rfl

theorem charLength_other {t : Bytes} (h : ∀ c rest, t ≠ String.utf8EncodeChar c ++ rest) :
    charLength t = 0 := by
  unfold charLength
  cases hc : t.toByteArray.utf8DecodeChar? 0 with
  | none => rfl
  | some c =>
    obtain ⟨l, hl⟩ := ByteArray.exists_of_utf8DecodeChar?_eq_some hc
    refine absurd ?_ (h c l.data.toList)
    have := congrArg (fun x => x.data.toList) hl
    simpa using this

theorem ascii_char {b : UInt8} (h : b < 128) : ∃ c, String.utf8EncodeChar c = [b] := by
  obtain ⟨chars, h⟩ := isUtf8_iff.1 (isUtf8_ascii h)
  cases chars with
  | nil => simp at h
  | cons c chars =>
    obtain ⟨x, u, hc⟩ := char_cons c
    rw [List.flatMap_cons, hc, List.cons_append, List.cons.injEq] at h
    have := List.append_eq_nil_iff.1 h.2.symm
    exact ⟨c, by rw [hc, this.1, h.1]⟩

theorem needsEncoding_ascii {b : UInt8} (h : needsEncoding b = true) : b < 128 :=
  forall_byte (P := fun b => needsEncoding b = true → b < 128) (by decide +kernel) b h

theorem encodeName_byte {b : UInt8} {n : Name}
    (h : needsEncoding b = true ∨ ∀ c rest, b :: n ≠ String.utf8EncodeChar c ++ rest) :
    encodeName (b :: n) = percent :: hexDigit (b / 16) :: hexDigit (b % 16) :: encodeName n := by
  have small : charLength (b :: n) ≤ 1 := by
    rcases h with h | h
    · obtain ⟨c, hc⟩ := ascii_char (needsEncoding_ascii h)
      have := charLength_char c n
      rw [hc] at this
      exact Nat.le_of_eq this
    · rw [charLength_other h]
      exact Nat.zero_le 1
  have must : (charLength (b :: n) == 0 || needsEncoding b) = true := by
    rcases h with h | h
    · simp [h]
    · simp [charLength_other h]
  have done : charLength (b :: n) - 1 = 0 := by omega
  simp [encodeName, encodeFrom, must, done]

theorem encodeFrom_inside {w : Bytes} (h : ∀ b ∈ w, needsEncoding b = false) (n : Name) :
    encodeFrom w.length (w ++ n) = w ++ encodeFrom 0 n := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp [encodeFrom, h b List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem encodeName_char {c : Char} (h : ∀ b ∈ String.utf8EncodeChar c, needsEncoding b = false)
    (n : Name) :
    encodeName (String.utf8EncodeChar c ++ n) = String.utf8EncodeChar c ++ encodeName n := by
  rw [encodeName, encodeName, ← encodeFrom_inside h]
  have length := charLength_char c n
  obtain ⟨b, t, hc⟩ := char_cons c
  rw [hc] at length ⊢
  rw [List.cons_append] at length ⊢
  simp [encodeFrom, length]

theorem name_induction {P : Name → Prop} (nil : P [])
    (char : ∀ c n, (∀ b ∈ String.utf8EncodeChar c, needsEncoding b = false) → P n →
      P (String.utf8EncodeChar c ++ n))
    (byte : ∀ b n, (needsEncoding b = true ∨ ∀ c rest, b :: n ≠ String.utf8EncodeChar c ++ rest) →
      P n → P (b :: n)) (n : Name) : P n := by
  obtain ⟨k, hk⟩ : ∃ k, n.length ≤ k := ⟨_, Nat.le_refl _⟩
  induction k generalizing n with
  | zero => exact List.length_eq_zero_iff.1 (Nat.le_zero.1 hk) ▸ nil
  | succ k ih =>
    cases n with
    | nil => exact nil
    | cons b n =>
      rw [List.length_cons] at hk
      by_cases h : needsEncoding b = true ∨ ∀ c rest, b :: n ≠ String.utf8EncodeChar c ++ rest
      · exact byte b n h (ih n (by omega))
      · simp only [not_or, Classical.not_forall, Classical.not_not] at h
        obtain ⟨plain, c, rest, hc⟩ := h
        obtain ⟨x, t, hx⟩ := char_cons c
        have size : rest.length ≤ k := by
          have := congrArg List.length hc
          simp only [hx, List.length_cons, List.length_append, List.cons_append] at this
          omega
        rw [hc]
        refine char c rest (fun y hy => ?_) (ih rest size)
        refine Classical.byContradiction fun must => plain ?_
        have must : needsEncoding y = true := by simpa using must
        obtain ⟨p, q, hp⟩ := List.append_of_mem hy
        obtain rfl := first_of_char (starts_char (isUtf8_ascii (needsEncoding_ascii must))) hp
        rw [hp, List.nil_append, List.cons_append, List.cons.injEq] at hc
        exact hc.1 ▸ must

theorem isUtf8_encodeName (n : Name) : isUtf8 (encodeName n) = true := by
  induction n using name_induction with
  | nil => rfl
  | char c n h ih =>
    rw [encodeName_char h]
    exact isUtf8_append (isUtf8_char c) ih
  | byte b n h ih =>
    rw [encodeName_byte h]
    exact isUtf8_append (p := [percent, hexDigit (b / 16), hexDigit (b % 16)])
      (forall_byte (P := fun b => isUtf8 [percent, hexDigit (b / 16), hexDigit (b % 16)] = true)
        (by decide +kernel) b) ih

end AnthologyLinks
