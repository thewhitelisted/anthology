import AnthologyLinks.Write
import AnthologyLinks.Fragment
import AnthologyLinks.Utf8

namespace AnthologyLinks

theorem same_answer {x y : Bool} {P : Prop} (hx : x = true ↔ P) (hy : y = true ↔ P) : x = y :=
  Bool.eq_iff_iff.2 (hx.trans hy.symm)

theorem same_option {α : Type} {x y : Option α} {P : α → Prop} (hx : ∀ a, x = some a ↔ P a)
    (hy : ∀ a, y = some a ↔ P a) : x = y :=
  Option.ext (fun a => (hx a).trans (hy a).symm)

def charOf (b : UInt8) : Char := Char.ofNat b.toNat

theorem charOf_toNat (b : UInt8) : (charOf b).toNat = b.toNat :=
  forall_byte (P := fun b => (charOf b).toNat = b.toNat) (by decide +kernel) b

theorem charOf_inj {x y : UInt8} (h : charOf x = charOf y) : x = y :=
  UInt8.toNat_inj.1 (by rw [← charOf_toNat, ← charOf_toNat, h])

def IsTheCharacter (c : Char) (b : UInt8) : Prop := charOf b = c

theorem IsTheCharacter.only {c : Char} {x y : UInt8} (hx : IsTheCharacter c x)
    (hy : IsTheCharacter c y) : x = y := charOf_inj (hx.trans hy.symm)

theorem newline_is_a_line_feed : IsTheCharacter '\n' newline := rfl
theorem hash_is_a_hash : IsTheCharacter '#' hash := rfl
theorem dollar_is_a_dollar_sign : IsTheCharacter '$' dollar := rfl
theorem percent_is_a_percent_sign : IsTheCharacter '%' percent := rfl
theorem dot_is_a_dot : IsTheCharacter '.' dot := rfl
theorem slash_is_a_slash : IsTheCharacter '/' slash := rfl
theorem colon_is_a_colon : IsTheCharacter ':' colon := rfl
theorem lt_opens_angle_brackets : IsTheCharacter '<' lt := rfl
theorem gt_closes_angle_brackets : IsTheCharacter '>' gt := rfl
theorem backslash_is_a_backslash : IsTheCharacter '\\' backslash := rfl
theorem backtick_is_a_backtick : IsTheCharacter '`' backtick := rfl

def IsAsciiPunctuation (f : UInt8 → Bool) : Prop :=
  ∀ b, f b = "!\"#$%&'()*+,-./:;<=>?@[\\]^_`{|}~".toList.contains (charOf b)

theorem isPunct_is_ascii_punctuation : IsAsciiPunctuation isPunct :=
  forall_byte (by decide +kernel)

theorem IsAsciiPunctuation.only {f : UInt8 → Bool} (h : IsAsciiPunctuation f) : f = isPunct :=
  funext (fun b => (h b).trans (isPunct_is_ascii_punctuation b).symm)

def IsAnAsciiLetter (f : UInt8 → Bool) : Prop := ∀ b, f b = (charOf b).isAlpha

theorem isAlpha_is_an_ascii_letter : IsAnAsciiLetter isAlpha := forall_byte (by decide +kernel)

theorem IsAnAsciiLetter.only {f : UInt8 → Bool} (h : IsAnAsciiLetter f) : f = isAlpha :=
  funext (fun b => (h b).trans (isAlpha_is_an_ascii_letter b).symm)

def IsADigit (f : UInt8 → Bool) : Prop := ∀ b, f b = (charOf b).isDigit

theorem isDigit_is_a_digit : IsADigit isDigit := forall_byte (by decide +kernel)

theorem IsADigit.only {f : UInt8 → Bool} (h : IsADigit f) : f = isDigit :=
  funext (fun b => (h b).trans (isDigit_is_a_digit b).symm)

def MayStandInAScheme (f : UInt8 → Bool) : Prop :=
  ∀ b, f b = ((charOf b).isAlphanum || "+-.".toList.contains (charOf b))

theorem isSchemeByte_may_stand_in_a_scheme : MayStandInAScheme isSchemeByte :=
  forall_byte (by decide +kernel)

theorem MayStandInAScheme.only {f : UInt8 → Bool} (h : MayStandInAScheme f) : f = isSchemeByte :=
  funext (fun b => (h b).trans (isSchemeByte_may_stand_in_a_scheme b).symm)

def LowersAsciiCapitals (f : UInt8 → UInt8) : Prop := ∀ b, charOf (f b) = (charOf b).toLower

theorem lowerAscii_lowers_ascii_capitals : LowersAsciiCapitals lowerAscii :=
  forall_byte (by decide +kernel)

theorem LowersAsciiCapitals.only {f : UInt8 → UInt8} (h : LowersAsciiCapitals f) : f = lowerAscii :=
  funext (fun b => charOf_inj ((h b).trans (lowerAscii_lowers_ascii_capitals b).symm))

def MustBeEncoded (f : UInt8 → Bool) : Prop :=
  ∀ b, f b = (decide (b.toNat < 32) || b.toNat == 127 || "#$%:<>\\`".toList.contains (charOf b))

theorem needsEncoding_must_be_encoded : MustBeEncoded needsEncoding := forall_byte (by decide +kernel)

theorem MustBeEncoded.only {f : UInt8 → Bool} (h : MustBeEncoded f) : f = needsEncoding :=
  funext (fun b => (h b).trans (needsEncoding_must_be_encoded b).symm)

def WritesCapitalHexDigits (f : UInt8 → UInt8) : Prop :=
  ∀ b : UInt8, b.toNat < 16 → "0123456789ABCDEF".toList[b.toNat]? = some (charOf (f b))

theorem hexDigit_writes_capital_hex_digits : WritesCapitalHexDigits hexDigit :=
  forall_byte (by decide +kernel)

theorem WritesCapitalHexDigits.only {f : UInt8 → UInt8} (h : WritesCapitalHexDigits f) {b : UInt8}
    (small : b.toNat < 16) : f b = hexDigit b :=
  charOf_inj (Option.some.inj ((h b small).symm.trans (hexDigit_writes_capital_hex_digits b small)))

def ReadsHexDigits (f : UInt8 → Option UInt8) : Prop :=
  ∀ b, (f b).map UInt8.toNat = ("0123456789ABCDEF".toList.idxOf? (charOf b)).or
    ("0123456789abcdef".toList.idxOf? (charOf b))

theorem hexValue_reads_hex_digits : ReadsHexDigits hexValue := forall_byte (by decide +kernel)

theorem ReadsHexDigits.only {f : UInt8 → Option UInt8} (h : ReadsHexDigits f) : f = hexValue := by
  funext b
  have same := (h b).trans (hexValue_reads_hex_digits b).symm
  exact Option.map_injective (fun _ _ => UInt8.toNat_inj.1) same

def HasAScheme (f : Bytes → Bool) : Prop :=
  ∀ p, f p = true ↔ ∃ a scheme rest, isAlpha a = true ∧ scheme.all isSchemeByte = true ∧
    p = a :: scheme ++ colon :: rest

theorem hasScheme_has_a_scheme : HasAScheme hasScheme := fun _ => hasScheme_iff

theorem HasAScheme.only {f : Bytes → Bool} (h : HasAScheme f) : f = hasScheme :=
  funext (fun p => same_answer (h p) hasScheme_iff)

def StartsWithWwwInAnyCase (f : Bytes → Bool) : Prop :=
  ∀ p, f p = true ↔ ∃ x y z rest, (∀ w ∈ [x, y, z], (charOf w).toLower = 'w') ∧
    p = x :: y :: z :: dot :: rest

theorem lower_w (w : UInt8) : (charOf w).toLower = 'w' ↔ w = 87 ∨ w = 119 :=
  forall_byte (P := fun w => (charOf w).toLower = 'w' ↔ w = 87 ∨ w = 119) (by decide +kernel) w

theorem startsWithWww_in_any_case : StartsWithWwwInAnyCase startsWithWww := by
  intro p
  simp only [lower_w]
  exact startsWithWww_iff

theorem StartsWithWwwInAnyCase.only {f : Bytes → Bool} (h : StartsWithWwwInAnyCase f) :
    f = startsWithWww :=
  funext (fun p => same_answer (h p) (startsWithWww_in_any_case p))

def DropsBackslashesBeforePunctuation (f : Bytes → Bytes) : Prop :=
  f [] = [] ∧ (∀ c t, isPunct c = true → f (backslash :: c :: t) = c :: f t) ∧
    ∀ b t, b ≠ backslash ∨ t.head?.any isPunct = false → f (b :: t) = b :: f t

theorem unescape_drops_backslashes : DropsBackslashesBeforePunctuation unescape := by
  refine ⟨rfl, fun c t h => unescape_pair h t, fun b t h => ?_⟩
  by_cases hb : b = backslash
  · subst hb
    exact unescape_lone (h.resolve_left (fun h => h rfl))
  · exact unescape_cons hb t

theorem DropsBackslashesBeforePunctuation.only {f : Bytes → Bytes}
    (h : DropsBackslashesBeforePunctuation f) : f = unescape := by
  funext t
  obtain ⟨nil, pair, other⟩ := h
  obtain ⟨nil', pair', other'⟩ := unescape_drops_backslashes
  refine escape_induction (P := fun t => f t = unescape t) (nil.trans nil'.symm)
    (fun b t hb ih => ?_) (fun c t hc ih => ?_) (fun t ht ih => ?_) t
  · rw [other b t (.inl hb), other' b t (.inl hb), ih]
  · rw [pair c t hc, pair' c t hc, ih]
  · rw [other _ t (.inr ht), other' _ t (.inr ht), ih]

def CutsAtTheFirstHash (f : Bytes → Bytes × Bytes) : Prop :=
  f [] = ([], []) ∧ (∀ t, f (hash :: t) = ([], hash :: t)) ∧
    (∀ t, f (backslash :: hash :: t) = ([], backslash :: hash :: t)) ∧
    (∀ c t, isPunct c = true → c ≠ hash →
      f (backslash :: c :: t) = (backslash :: c :: (f t).1, (f t).2)) ∧
    ∀ b t, b ≠ hash → (b ≠ backslash ∨ t.head?.any isPunct = false) → f (b :: t) = (b :: (f t).1, (f t).2)

theorem splitFragment_cuts_at_the_first_hash : CutsAtTheFirstHash splitFragment := by
  refine ⟨rfl, split_hash, split_escaped_hash, fun c t h h' => split_pair h h' t, fun b t h h' => ?_⟩
  by_cases hb : b = backslash
  · subst hb
    exact split_lone (h'.resolve_left (fun h => h rfl))
  · exact split_cons h hb t

theorem CutsAtTheFirstHash.only {f : Bytes → Bytes × Bytes} (h : CutsAtTheFirstHash f) :
    f = splitFragment := by
  funext t
  obtain ⟨nil, at_hash, escaped, pair, other⟩ := h
  obtain ⟨nil', at_hash', escaped', pair', other'⟩ := splitFragment_cuts_at_the_first_hash
  refine escape_induction (P := fun t => f t = splitFragment t) (nil.trans nil'.symm)
    (fun b t hb ih => ?_) (fun c t hc ih => ?_) (fun t ht ih => ?_) t
  · by_cases hh : b = hash
    · rw [hh, at_hash, at_hash']
    · rw [other b t hh (.inl hb), other' b t hh (.inl hb), ih]
  · by_cases hh : c = hash
    · rw [hh, escaped, escaped']
    · rw [pair c t hc hh, pair' c t hc hh, ih]
  · rw [other _ t (by decide) (.inr ht), other' _ t (by decide) (.inr ht), ih]

def CutsAtEverySlash (f : Bytes → List Bytes) : Prop :=
  (∀ s, slash ∉ s → f s = [s]) ∧ ∀ p q, f (p ++ slash :: q) = f p ++ f q

theorem segments_cuts_at_every_slash : CutsAtEverySlash segments :=
  ⟨fun _ h => segments_plain h, segments_append⟩

theorem cut_at_slash (p : Bytes) : slash ∉ p ∨ ∃ s q, slash ∉ s ∧ p = s ++ slash :: q := by
  induction p with
  | nil => exact .inl (by simp)
  | cons b p ih =>
    by_cases hb : b = slash
    · exact .inr ⟨[], p, by simp, by rw [hb]; rfl⟩
    · rcases ih with h | ⟨s, q, h, rfl⟩
      · exact .inl (by simpa [Ne.symm hb] using h)
      · exact .inr ⟨b :: s, q, by simpa [Ne.symm hb] using h, rfl⟩

theorem CutsAtEverySlash.only {f : Bytes → List Bytes} (h : CutsAtEverySlash f) : f = segments := by
  funext p
  obtain ⟨n, hn⟩ : ∃ n, p.length ≤ n := ⟨_, Nat.le_refl _⟩
  induction n generalizing p with
  | zero =>
    obtain rfl : p = [] := List.length_eq_zero_iff.1 (by omega)
    rw [h.1 [] (by simp), segments_plain (by simp)]
  | succ n ih =>
    rcases cut_at_slash p with hp | ⟨s, q, hs, rfl⟩
    · rw [h.1 p hp, segments_plain hp]
    · simp only [List.length_append, List.length_cons] at hn
      rw [h.2, segments_append, ih q (by omega), h.1 s hs, segments_plain hs]

def PutsSlashesBetween (f : List Bytes → Bytes) : Prop :=
  f [] = [] ∧ (∀ s, f [s] = s) ∧ ∀ s t rest, f (s :: t :: rest) = s ++ [slash] ++ f (t :: rest)

theorem joinSegments_puts_slashes_between : PutsSlashesBetween joinSegments :=
  ⟨rfl, fun _ => rfl, fun s t rest => by simp [joinSegments]⟩

theorem PutsSlashesBetween.only {f : List Bytes → Bytes} (h : PutsSlashesBetween f) :
    f = joinSegments := by
  funext ss
  induction ss with
  | nil => exact h.1
  | cons s ss ih =>
    cases ss with
    | nil => exact h.2.1 s
    | cons t rest => rw [h.2.2, joinSegments_puts_slashes_between.2.2, ih]

def DecodesHexPairsOnce (f : Bytes → Bytes) : Prop :=
  f [] = [] ∧
    (∀ h l x y t, hexValue h = some x → hexValue l = some y →
      f (percent :: h :: l :: t) = (x * 16 + y) :: f t) ∧
    ∀ b t, b ≠ percent ∨ startsWithHexPair t = false → f (b :: t) = b :: f t

theorem percentDecode_decodes_hex_pairs_once : DecodesHexPairsOnce percentDecode := by
  refine ⟨rfl, fun h l x y t hx hy => percentDecode_hex hx hy t, fun b t h => ?_⟩
  by_cases hb : b = percent
  · subst hb
    exact percentDecode_lone (h.resolve_left (fun h => h rfl))
  · exact percentDecode_cons hb t

theorem DecodesHexPairsOnce.only {f : Bytes → Bytes} (h : DecodesHexPairsOnce f) :
    f = percentDecode := by
  funext t
  obtain ⟨nil, pair, other⟩ := h
  obtain ⟨nil', pair', other'⟩ := percentDecode_decodes_hex_pairs_once
  refine percent_induction (P := fun t => f t = percentDecode t) (nil.trans nil'.symm)
    (fun b t hb ih => ?_) (fun h l x y t hx hy ih => ?_) (fun t ht ih => ?_) t
  · rw [other b t (.inl hb), other' b t (.inl hb), ih]
  · rw [pair h l x y t hx hy, pair' h l x y t hx hy, ih]
  · rw [other _ t (.inr ht), other' _ t (.inr ht), ih]

def IsEncodedText (valid : Bytes → Bool) : Prop :=
  ∀ text : Bytes, valid text = true ↔ ∃ chars : List Char, text = chars.flatMap String.utf8EncodeChar

theorem isUtf8_is_encoded_text : IsEncodedText isUtf8 := fun _ => isUtf8_iff

theorem IsEncodedText.only {f : Bytes → Bool} (h : IsEncodedText f) : f = isUtf8 :=
  funext (fun text => same_answer (h text) isUtf8_iff)

def EncodesWhatMustBeEncoded (f : Name → Bytes) : Prop :=
  f [] = [] ∧
    (∀ (c : Char) (n : Name), (∀ b ∈ String.utf8EncodeChar c, needsEncoding b = false) →
      f (String.utf8EncodeChar c ++ n) = String.utf8EncodeChar c ++ f n) ∧
    ∀ (b : UInt8) (n : Name),
      (needsEncoding b = true ∨ ∀ c rest, b :: n ≠ String.utf8EncodeChar c ++ rest) →
      f (b :: n) = percent :: hexDigit (b / 16) :: hexDigit (b % 16) :: f n

theorem encodeName_encodes_what_must_be : EncodesWhatMustBeEncoded encodeName :=
  ⟨rfl, fun _ n h => encodeName_char h n, fun _ _ h => encodeName_byte h⟩

theorem EncodesWhatMustBeEncoded.only {f : Name → Bytes} (h : EncodesWhatMustBeEncoded f) :
    f = encodeName := by
  funext n
  induction n using name_induction with
  | nil => exact h.1
  | char c n plain ih => rw [h.2.1 c n plain, encodeName_char plain, ih]
  | byte b n must ih => rw [h.2.2 b n must, encodeName_byte must, ih]

def ClosesAngleBracketsInTheFragment (f : Bytes → Bytes) : Prop :=
  f [] = [] ∧ f [backslash] = [backslash, backslash] ∧
    (∀ c t, isPunct c = true → f (backslash :: c :: t) = backslash :: c :: f t) ∧
    (∀ b t, b = lt ∨ b = gt → f (b :: t) = backslash :: b :: f t) ∧
    ∀ b t, b ≠ lt → b ≠ gt → (b ≠ backslash ∨ t ≠ [] ∧ t.head?.any isPunct = false) →
      f (b :: t) = b :: f t

theorem closeFragment_closes_angle_brackets : ClosesAngleBracketsInTheFragment closeFragment := by
  refine ⟨rfl, by decide, fun c t h => close_pair h t, fun b t h => close_angle h t,
    fun b t h1 h2 h3 => ?_⟩
  by_cases hb : b = backslash
  · subst hb
    have := h3.resolve_left (fun h => h rfl)
    exact close_lone this.2 this.1
  · exact close_cons hb h1 h2 t

theorem ClosesAngleBracketsInTheFragment.only {f : Bytes → Bytes}
    (h : ClosesAngleBracketsInTheFragment f) : f = closeFragment := by
  funext t
  obtain ⟨nil, last, pair, angle, other⟩ := h
  obtain ⟨nil', last', pair', angle', other'⟩ := closeFragment_closes_angle_brackets
  refine escape_induction (P := fun t => f t = closeFragment t) (nil.trans nil'.symm)
    (fun b t hb ih => ?_) (fun c t hc ih => ?_) (fun t ht ih => ?_) t
  · by_cases ha : b = lt ∨ b = gt
    · rw [angle b t ha, angle' b t ha, ih]
    · have ha := not_or.1 ha
      rw [other b t ha.1 ha.2 (.inl hb), other' b t ha.1 ha.2 (.inl hb), ih]
  · rw [pair c t hc, pair' c t hc, ih]
  · by_cases hn : t = []
    · rw [hn, last, last']
    · rw [other _ t (by decide) (by decide) (.inr ⟨hn, ht⟩),
        other' _ t (by decide) (by decide) (.inr ⟨hn, ht⟩), ih]

def FindsTheClosingBracket (f : Bytes → Option Nat) : Prop :=
  f [] = none ∧ (∀ t, f (gt :: t) = some 0) ∧ (∀ b t, b = lt ∨ b = newline → f (b :: t) = none) ∧
    (∀ c t, isPunct c = true → f (backslash :: c :: t) = (f t).map (· + 2)) ∧
    ∀ b t, b ≠ gt → b ≠ lt → b ≠ newline → (b ≠ backslash ∨ t.head?.any isPunct = false) →
      f (b :: t) = (f t).map (· + 1)

theorem angleEnd_finds_the_closing_bracket : FindsTheClosingBracket angleEnd := by
  refine ⟨rfl, angleEnd_gt, fun b t h => angleEnd_stop h t, fun c t h => angleEnd_pair h t,
    fun b t h1 h2 h3 h4 => ?_⟩
  by_cases hb : b = backslash
  · subst hb
    exact angleEnd_lone (h4.resolve_left (fun h => h rfl))
  · exact angleEnd_cons hb h1 h2 h3 t

theorem FindsTheClosingBracket.only {f : Bytes → Option Nat} (h : FindsTheClosingBracket f) :
    f = angleEnd := by
  funext t
  obtain ⟨nil, close, stop, pair, other⟩ := h
  obtain ⟨nil', close', stop', pair', other'⟩ := angleEnd_finds_the_closing_bracket
  refine escape_induction (P := fun t => f t = angleEnd t) (nil.trans nil'.symm)
    (fun b t hb ih => ?_) (fun c t hc ih => ?_) (fun t ht ih => ?_) t
  · by_cases h1 : b = gt
    · rw [h1, close, close']
    · by_cases h2 : b = lt ∨ b = newline
      · rw [stop b t h2, stop' b t h2]
      · have h2 := not_or.1 h2
        rw [other b t h1 h2.1 h2.2 (.inl hb), other' b t h1 h2.1 h2.2 (.inl hb), ih]
  · rw [pair c t hc, pair' c t hc, ih]
  · rw [other _ t (by decide) (by decide) (by decide) (.inr ht),
      other' _ t (by decide) (by decide) (by decide) (.inr ht), ih]

def StaysInsideAngleBrackets (f : Bytes → Bool) : Prop :=
  ∀ raw, f raw = true ↔ ∀ rest, angleEnd (raw ++ gt :: rest) = some raw.length

theorem angleSafe_stays_inside : StaysInsideAngleBrackets angleSafe := by
  intro raw
  rw [angleSafe_iff]
  refine ⟨fun h rest => ?_, fun h => h []⟩
  simpa using angleEnd_extend h rest

theorem StaysInsideAngleBrackets.only {f : Bytes → Bool} (h : StaysInsideAngleBrackets f) :
    f = angleSafe :=
  funext (fun raw => same_answer (h raw) (angleSafe_stays_inside raw))

def NamesAFile (f : Bytes → Bool) : Prop :=
  ∀ p, f p = true ↔ p ≠ [] ∧ (∀ rest, p ≠ slash :: rest) ∧ hasScheme p = false ∧ startsWithWww p = false

theorem namesFile_names_a_file : NamesAFile namesFile := by
  intro p
  cases p <;> simp [namesFile, and_assoc]

theorem NamesAFile.only {f : Bytes → Bool} (h : NamesAFile f) : f = namesFile :=
  funext (fun p => same_answer (h p) (namesFile_names_a_file p))

def GuardsWebAddresses (f : Bytes → Bytes) : Prop :=
  ∀ p, (startsWithWww p = true → f p = dot :: slash :: p) ∧ (startsWithWww p = false → f p = p)

theorem asPath_guards_web_addresses : GuardsWebAddresses asPath :=
  fun _ => ⟨fun h => by simp [asPath, h], fun h => by simp [asPath, h]⟩

theorem GuardsWebAddresses.only {f : Bytes → Bytes} (h : GuardsWebAddresses f) : f = asPath := by
  funext p
  cases www : startsWithWww p with
  | true => rw [(h p).1 www, (asPath_guards_web_addresses p).1 www]
  | false => rw [(h p).2 www, (asPath_guards_web_addresses p).2 www]

end AnthologyLinks
