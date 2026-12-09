import AnthologyLinks.Spec

namespace AnthologyLinks

theorem forall_byte {P : UInt8 → Prop} (h : ∀ n : Fin 256, P (UInt8.ofFin n)) (b : UInt8) : P b :=
  h b.toFin

theorem unescape_cons {b : UInt8} (h : b ≠ backslash) (t : Bytes) :
    unescape (b :: t) = b :: unescape t := by
  cases t <;> simp [unescape, h]

theorem unescape_pair {c : UInt8} (h : isPunct c = true) (t : Bytes) :
    unescape (backslash :: c :: t) = c :: unescape t := by
  simp [unescape, h]

theorem unescape_lone {t : Bytes} (h : t.head?.any isPunct = false) :
    unescape (backslash :: t) = backslash :: unescape t := by
  cases t with
  | nil => rfl
  | cons c t =>
    have : isPunct c = false := by simpa using h
    simp [unescape, this]

theorem unescape_append {w : Bytes} (h : backslash ∉ w) (t : Bytes) :
    unescape (w ++ t) = w ++ unescape t := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append, unescape_cons (Ne.symm h.1), ih h.2, List.cons_append]

theorem split_cons {b : UInt8} (h : b ≠ hash) (h' : b ≠ backslash) (t : Bytes) :
    splitFragment (b :: t) = (b :: (splitFragment t).1, (splitFragment t).2) := by
  cases t <;> simp [splitFragment, h, h']

theorem split_pair {c : UInt8} (h : isPunct c = true) (h' : c ≠ hash) (t : Bytes) :
    splitFragment (backslash :: c :: t) =
      (backslash :: c :: (splitFragment t).1, (splitFragment t).2) := by
  have : (backslash == hash) = false := by decide
  simp [splitFragment, h, h', this]

theorem split_lone {t : Bytes} (h : t.head?.any isPunct = false) :
    splitFragment (backslash :: t) =
      (backslash :: (splitFragment t).1, (splitFragment t).2) := by
  have hb : (backslash == hash) = false := by decide
  cases t with
  | nil => rfl
  | cons c t =>
    have hc : isPunct c = false := by simpa using h
    have : c ≠ hash := fun e => by
      rw [e] at hc
      exact absurd hc (by decide)
    simp [splitFragment, hb, hc, this]

theorem escape_induction {P : Bytes → Prop} (nil : P [])
    (plain : ∀ b t, b ≠ backslash → P t → P (b :: t))
    (pair : ∀ c t, isPunct c = true → P t → P (backslash :: c :: t))
    (lone : ∀ t : Bytes, t.head?.any isPunct = false → P t → P (backslash :: t)) :
    ∀ t, P t
  | [] => nil
  | [b] => if h : b = backslash then h ▸ lone [] rfl nil else plain b [] h nil
  | b :: c :: t =>
    if h : b = backslash then
      if h' : isPunct c = true then
        h ▸ pair c t h' (escape_induction nil plain pair lone t)
      else h ▸ lone (c :: t) (by simpa using h') (escape_induction nil plain pair lone (c :: t))
    else plain b (c :: t) h (escape_induction nil plain pair lone (c :: t))

theorem split_hash (t : Bytes) : splitFragment (hash :: t) = ([], hash :: t) := by
  cases t <;> simp [splitFragment]

theorem split_escaped_hash (t : Bytes) :
    splitFragment (backslash :: hash :: t) = ([], backslash :: hash :: t) := by
  simp [splitFragment]

theorem split_head (t : Bytes) (h : t.head?.any isPunct = false) :
    (splitFragment t).1.head?.any isPunct = false := by
  cases t with
  | nil => rfl
  | cons c t =>
    have hc : isPunct c = false := by simpa using h
    have h1 : c ≠ hash := fun e => by
      rw [e] at hc
      exact absurd hc (by decide)
    have h2 : c ≠ backslash := fun e => by
      rw [e] at hc
      exact absurd hc (by decide)
    simp [split_cons h1 h2, hc]

def pathPart (u : Bytes) : Bytes := u.takeWhile (· != hash)

theorem pathPart_cons {b : UInt8} (h : b ≠ hash) (u : Bytes) :
    pathPart (b :: u) = b :: pathPart u := by
  simp [pathPart, h]

theorem pathPart_hash (u : Bytes) : pathPart (hash :: u) = [] := by
  simp [pathPart]

theorem pathPart_append {w : Bytes} (h : hash ∉ w) (u : Bytes) :
    pathPart (w ++ u) = w ++ pathPart u := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append, pathPart_cons (Ne.symm h.1), ih h.2, List.cons_append]

theorem pathPart_no_hash (u : Bytes) : hash ∉ pathPart u := by
  induction u with
  | nil => simp [pathPart]
  | cons b u ih =>
    by_cases h : b = hash
    · rw [h, pathPart_hash]
      simp
    · rw [pathPart_cons h]
      simp [ih, Ne.symm h]

theorem pathPart_split (u : Bytes) :
    ∃ frag, u = pathPart u ++ frag ∧ startsFragment frag := by
  induction u with
  | nil => exact ⟨[], rfl, Or.inl rfl⟩
  | cons b u ih =>
    by_cases h : b = hash
    · exact ⟨b :: u, by rw [h, pathPart_hash, List.nil_append], Or.inr (by simp [h])⟩
    · obtain ⟨frag, h1, h2⟩ := ih
      exact ⟨frag, by rw [pathPart_cons h, List.cons_append, ← h1], h2⟩

theorem pathPart_of_fragment {frag : Bytes} (h : startsFragment frag) : pathPart frag = [] := by
  rcases h with rfl | h
  · rfl
  · cases frag with
    | nil => rfl
    | cons b t =>
      have : b = hash := by simpa using h
      rw [this, pathPart_hash]

theorem unescape_split (raw : Bytes) :
    unescape (splitFragment raw).1 = pathPart (unescape raw) := by
  have hb : backslash ≠ hash := by decide
  induction raw using escape_induction with
  | nil => rfl
  | plain b t hne ih =>
    by_cases h : b = hash
    · subst h
      rw [split_hash, unescape_cons hne, pathPart_hash]
      rfl
    · rw [split_cons h hne, unescape_cons hne, unescape_cons hne, ih, pathPart_cons h]
  | pair c t hc ih =>
    by_cases h : c = hash
    · subst h
      rw [split_escaped_hash, unescape_pair hc, pathPart_hash]
      rfl
    · rw [split_pair hc h, unescape_pair hc, unescape_pair hc, ih, pathPart_cons h]
  | lone t ht ih =>
    rw [split_lone ht, unescape_lone ht, unescape_lone (split_head t ht), ih, pathPart_cons hb]

theorem split_append (raw : Bytes) : (splitFragment raw).1 ++ (splitFragment raw).2 = raw := by
  induction raw using escape_induction with
  | nil => rfl
  | plain b t hne ih =>
    by_cases h : b = hash
    · subst h
      rw [split_hash, List.nil_append]
    · rw [split_cons h hne, List.cons_append, ih]
  | pair c t hc ih =>
    by_cases h : c = hash
    · subst h
      rw [split_escaped_hash, List.nil_append]
    · rw [split_pair hc h, List.cons_append, List.cons_append, ih]
  | lone t ht ih => rw [split_lone ht, List.cons_append, ih]

theorem fragmentOk_iff {frag : Bytes} :
    fragmentOk frag = true ↔
      frag = [] ∨ (∃ t, frag = hash :: t) ∨ ∃ t, frag = backslash :: hash :: t := by
  rw [fragmentOk, Bool.or_eq_true, Bool.or_eq_true, List.isEmpty_iff, List.isPrefixOf_iff_prefix,
    List.isPrefixOf_iff_prefix]
  constructor
  · rintro ((rfl | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨t, rfl⟩)
    · exact Or.inr (Or.inr ⟨t, rfl⟩)
  · rintro (rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨t, rfl⟩)
    · exact Or.inr ⟨t, rfl⟩

theorem fragmentOk_split (raw : Bytes) : fragmentOk (splitFragment raw).2 = true := by
  induction raw using escape_induction with
  | nil => rfl
  | plain b t hne ih =>
    by_cases h : b = hash
    · subst h
      rw [split_hash]
      exact fragmentOk_iff.2 (Or.inr (Or.inl ⟨t, rfl⟩))
    · rw [split_cons h hne]
      exact ih
  | pair c t hc ih =>
    by_cases h : c = hash
    · subst h
      rw [split_escaped_hash]
      exact fragmentOk_iff.2 (Or.inr (Or.inr ⟨t, rfl⟩))
    · rw [split_pair hc h]
      exact ih
  | lone t ht ih =>
    rw [split_lone ht]
    exact ih

theorem split_fragment {frag : Bytes} (h : fragmentOk frag = true) :
    splitFragment frag = ([], frag) := by
  rcases fragmentOk_iff.1 h with rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rfl
  · exact split_hash t
  · exact split_escaped_hash t

theorem split_plain {w frag : Bytes} (h1 : hash ∉ w) (h2 : backslash ∉ w)
    (h : fragmentOk frag = true) : splitFragment (w ++ frag) = (w, frag) := by
  induction w with
  | nil => exact split_fragment h
  | cons b w ih =>
    simp only [List.mem_cons, not_or] at h1 h2
    rw [List.cons_append, split_cons (Ne.symm h1.1) (Ne.symm h2.1), ih h1.2 h2.2]

theorem pathPart_unescape_fragment {frag : Bytes} (h : fragmentOk frag = true) :
    pathPart (unescape frag) = [] := by
  rw [← unescape_split, split_fragment h]
  rfl

theorem segments_ne_nil (p : Bytes) : segments p ≠ [] := by
  cases p with
  | nil => simp [segments]
  | cons b p =>
    simp only [segments]
    split
    · simp
    · split <;> simp

theorem segments_slash (p : Bytes) : segments (slash :: p) = [] :: segments p := by
  simp [segments]

theorem segments_cons {b : UInt8} {p s : Bytes} {ss : List Bytes} (h : b ≠ slash)
    (hs : segments p = s :: ss) : segments (b :: p) = (b :: s) :: ss := by
  simp [segments, h, hs]

theorem segments_plain {s : Bytes} (h : slash ∉ s) : segments s = [s] := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    simp only [List.mem_cons, not_or] at h
    exact segments_cons (Ne.symm h.1) (ih h.2)

theorem segments_append (p q : Bytes) :
    segments (p ++ slash :: q) = segments p ++ segments q := by
  induction p with
  | nil => exact segments_slash q
  | cons b p ih =>
    by_cases h : b = slash
    · rw [h, List.cons_append, segments_slash, segments_slash, ih, List.cons_append]
    · obtain ⟨s, ss, hs⟩ := List.exists_cons_of_ne_nil (segments_ne_nil p)
      rw [hs] at ih
      rw [List.cons_append, segments_cons h ih, segments_cons h hs]
      rfl

theorem segments_join {ss : List Bytes} (h : ss ≠ []) (hs : ∀ s ∈ ss, slash ∉ s) :
    segments (joinSegments ss) = ss := by
  induction ss with
  | nil => exact absurd rfl h
  | cons s ss ih =>
    cases ss with
    | nil => exact segments_plain (hs s List.mem_cons_self)
    | cons s' ss =>
      rw [joinSegments, segments_append, segments_plain (hs s List.mem_cons_self),
        ih (by simp) (fun x hx => hs x (List.mem_cons_of_mem _ hx))]
      · rfl
      · simp

theorem mem_segments {p s : Bytes} (h : s ∈ segments p) :
    slash ∉ s ∧ ∃ q r, p = q ++ s ++ r := by
  induction p generalizing s with
  | nil =>
    simp only [segments, List.mem_singleton] at h
    subst h
    exact ⟨by simp, [], [], rfl⟩
  | cons b p ih =>
    by_cases hb : b = slash
    · rw [hb, segments_slash] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨by simp, [], b :: p, rfl⟩
      · obtain ⟨h1, q, r, rfl⟩ := ih h
        exact ⟨h1, b :: q, r, rfl⟩
    · obtain ⟨t, ts, ht⟩ := List.exists_cons_of_ne_nil (segments_ne_nil p)
      rw [segments_cons hb ht] at h
      rcases List.mem_cons.1 h with rfl | h
      · have hr : ∃ r, p = t ++ r := by
          clear ih h
          induction p generalizing t ts with
          | nil =>
            simp only [segments, List.cons.injEq] at ht
            exact ⟨[], by simp [← ht.1]⟩
          | cons c p ih =>
            by_cases hc : c = slash
            · rw [hc, segments_slash, List.cons.injEq] at ht
              exact ⟨c :: p, by simp [← ht.1]⟩
            · obtain ⟨u, us, hu⟩ := List.exists_cons_of_ne_nil (segments_ne_nil p)
              rw [segments_cons hc hu, List.cons.injEq] at ht
              obtain ⟨r, hr⟩ := ih u us hu
              exact ⟨r, by rw [← ht.1, List.cons_append, ← hr]⟩
        have hs := (ih (ht ▸ List.mem_cons_self)).1
        obtain ⟨r, hr⟩ := hr
        refine ⟨by simp [hs, Ne.symm hb], [], r, by rw [hr]; rfl⟩
      · obtain ⟨h1, q, r, rfl⟩ := ih (ht ▸ List.mem_cons_of_mem _ h)
        exact ⟨h1, b :: q, r, rfl⟩

theorem last_segment (p : Bytes) :
    ∃ q s, p = q ++ s ∧ (segments p).getLast? = some s ∧ (q = [] ∨ q.getLast? = some slash) := by
  induction p with
  | nil => exact ⟨[], [], rfl, rfl, Or.inl rfl⟩
  | cons b p ih =>
    obtain ⟨q, s, h1, h2, h3⟩ := ih
    by_cases hb : b = slash
    · refine ⟨b :: q, s, by rw [h1, List.cons_append], ?_, Or.inr ?_⟩
      · rw [hb, segments_slash, List.getLast?_cons, h2]
        rfl
      · rcases h3 with rfl | h3
        · simp [hb]
        · rw [List.getLast?_cons, h3]
          rfl
    · obtain ⟨t, ts, ht⟩ := List.exists_cons_of_ne_nil (segments_ne_nil p)
      rw [segments_cons hb ht]
      rw [ht] at h2
      rcases h3 with rfl | h3
      · cases ts with
        | nil =>
          refine ⟨[], b :: p, rfl, ?_, Or.inl rfl⟩
          simp only [List.getLast?_singleton, Option.some.injEq] at h2 ⊢
          rw [h1, h2, List.nil_append]
        | cons t' ts =>
          exfalso
          have hp : segments p = [p] := by
            have : s ∈ segments p := ht ▸ List.mem_of_getLast? h2
            rw [h1, List.nil_append] at this ⊢
            exact segments_plain (mem_segments this).1
          rw [hp] at ht
          simp at ht
      · cases ts with
        | nil =>
          exfalso
          have hq : slash ∈ p := h1 ▸ List.mem_append_left _ (List.mem_of_getLast? h3)
          obtain ⟨a, c, hac⟩ := List.append_of_mem hq
          have := congrArg List.length (hac ▸ ht)
          rw [segments_append, List.length_append] at this
          have h4 := List.length_pos_iff.2 (segments_ne_nil a)
          have h5 := List.length_pos_iff.2 (segments_ne_nil c)
          simp only [List.length_cons, List.length_nil] at this
          omega
        | cons t' ts =>
          refine ⟨b :: q, s, by rw [h1, List.cons_append], ?_, Or.inr ?_⟩
          · rw [← h2, List.getLast?_cons_cons, List.getLast?_cons_cons]
          · rw [List.getLast?_cons, h3]
            rfl

theorem percentDecode_cons {b : UInt8} (h : b ≠ percent) (t : Bytes) :
    percentDecode (b :: t) = b :: percentDecode t := by
  rcases t with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> simp [percentDecode, h]

theorem percentDecode_hex {h l x y : UInt8} (hx : hexValue h = some x) (hy : hexValue l = some y)
    (t : Bytes) : percentDecode (percent :: h :: l :: t) = (x * 16 + y) :: percentDecode t := by
  simp [percentDecode, hx, hy]

theorem percentDecode_lone {t : Bytes} (h : startsWithHexPair t = false) :
    percentDecode (percent :: t) = percent :: percentDecode t := by
  rcases t with _ | ⟨x, _ | ⟨y, t⟩⟩
  · rfl
  · rfl
  · simp only [startsWithHexPair] at h
    simp only [percentDecode, beq_self_eq_true, ite_true]
    split
    · simp_all
    · rfl

theorem percent_induction {P : Bytes → Prop} (nil : P [])
    (plain : ∀ b t, b ≠ percent → P t → P (b :: t))
    (hex : ∀ h l x y t, hexValue h = some x → hexValue l = some y → P t →
      P (percent :: h :: l :: t))
    (lone : ∀ t : Bytes, startsWithHexPair t = false → P t → P (percent :: t)) : ∀ t, P t
  | [] => nil
  | [b] => if h : b = percent then h ▸ lone [] rfl nil else plain b [] h nil
  | [b, c] =>
    have hc : P [c] := if h : c = percent then h ▸ lone [] rfl nil else plain c [] h nil
    if h : b = percent then h ▸ lone [c] rfl hc else plain b [c] h hc
  | b :: h :: l :: t =>
    if hb : b = percent then
      match hx : hexValue h, hy : hexValue l with
      | some x, some y => hb ▸ hex h l x y t hx hy (percent_induction nil plain hex lone t)
      | none, _ =>
        hb ▸ lone (h :: l :: t) (by simp [startsWithHexPair, hx])
          (percent_induction nil plain hex lone (h :: l :: t))
      | some x, none =>
        hb ▸ lone (h :: l :: t) (by simp [startsWithHexPair, hy])
          (percent_induction nil plain hex lone (h :: l :: t))
    else plain b (h :: l :: t) hb (percent_induction nil plain hex lone (h :: l :: t))

theorem percentDecode_eq_nil {s : Bytes} (h : percentDecode s = []) : s = [] := by
  induction s using percent_induction with
  | nil => rfl
  | plain b t hb _ => simp [percentDecode_cons hb] at h
  | hex a l x y t hx hy _ => simp [percentDecode_hex hx hy] at h
  | lone t ht _ => simp [percentDecode_lone ht] at h

theorem mem_percentDecode {b : UInt8} (hb : hexValue b = none) (hp : b ≠ percent) {s : Bytes}
    (h : b ∈ s) : b ∈ percentDecode s := by
  induction s using percent_induction with
  | nil => exact h
  | plain c t hc ih =>
    rw [percentDecode_cons hc]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
  | hex a l x y t hx hy ih =>
    rw [percentDecode_hex hx hy]
    simp only [List.mem_cons] at h
    rcases h with rfl | rfl | rfl | h
    · exact absurd rfl hp
    · simp [hx] at hb
    · simp [hy] at hb
    · exact List.mem_cons_of_mem _ (ih h)
  | lone t ht ih =>
    rw [percentDecode_lone ht]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem hexValue_lt {h x : UInt8} (hx : hexValue h = some x) : x.toNat < 16 := by
  have := forall_byte (P := fun h => (hexValue h).all (fun x => decide (x.toNat < 16)) = true)
    (by decide +kernel) h
  simpa [hx] using this

theorem hex_byte {x y : UInt8} (hx : x.toNat < 16) (hy : y.toNat < 16) :
    (x * 16 + y).toNat = x.toNat * 16 + y.toNat := by
  rw [UInt8.toNat_add, UInt8.toNat_mul]
  change (x.toNat * 16 % 256 + y.toNat) % 256 = _
  omega

theorem hexValue_upper (b : UInt8) :
    hexValue (hexDigit (b / 16)) = some (b / 16) ∧ hexValue (hexDigit (b % 16)) = some (b % 16) :=
  forall_byte (P := fun b => hexValue (hexDigit (b / 16)) = some (b / 16) ∧
    hexValue (hexDigit (b % 16)) = some (b % 16)) (by decide +kernel) b

theorem hexValue_lower (b : UInt8) :
    hexValue (lowerHexDigit (b / 16)) = some (b / 16) ∧
      hexValue (lowerHexDigit (b % 16)) = some (b % 16) :=
  forall_byte (P := fun b => hexValue (lowerHexDigit (b / 16)) = some (b / 16) ∧
    hexValue (lowerHexDigit (b % 16)) = some (b % 16)) (by decide +kernel) b

theorem split_byte (b : UInt8) : b / 16 * 16 + b % 16 = b :=
  forall_byte (P := fun b => b / 16 * 16 + b % 16 = b) (by decide +kernel) b

theorem percentDecode_encodeFrom (k : Nat) (n : Name) : percentDecode (encodeFrom k n) = n := by
  induction n generalizing k with
  | nil => rfl
  | cons b n ih =>
    simp only [encodeFrom]
    generalize (if k == 0 then charLength (b :: n) else k) = length
    split
    · simp only [List.cons_append, List.nil_append]
      rw [percentDecode_hex (hexValue_upper b).1 (hexValue_upper b).2, ih, split_byte]
    · rename_i h
      have hb : b ≠ percent := fun e => h (by rw [e]; simp [needsEncoding])
      rw [List.singleton_append, percentDecode_cons hb, ih]

theorem percentDecode_encodeName (n : Name) : percentDecode (encodeName n) = n :=
  percentDecode_encodeFrom 0 n

theorem percentDecode_slash {f : UInt8} (hf : f = 70 ∨ f = 102) (p r : Bytes) :
    slash ∈ percentDecode (p ++ percent :: 50 :: f :: r) := by
  have hv : hexValue f = some 15 := by rcases hf with rfl | rfl <;> decide
  have here : slash ∈ percentDecode (percent :: 50 :: f :: r) := by
    rw [percentDecode_hex (x := 2) (by decide) hv]
    exact List.mem_cons_self
  induction p using percent_induction with
  | nil => exact here
  | plain b t hb ih =>
    rw [List.cons_append, percentDecode_cons hb]
    exact List.mem_cons_of_mem _ ih
  | hex a l x y t hx hy ih =>
    rw [List.cons_append, List.cons_append, List.cons_append, percentDecode_hex hx hy]
    exact List.mem_cons_of_mem _ ih
  | lone t ht ih =>
    have : startsWithHexPair (t ++ percent :: 50 :: f :: r) = false := by
      have hp : hexValue percent = none := by decide
      rcases t with _ | ⟨x, _ | ⟨y, t⟩⟩
      · simp [startsWithHexPair, hp]
      · simp [startsWithHexPair, hp]
      · exact ht
    rw [List.cons_append, percentDecode_lone this]
    exact List.mem_cons_of_mem _ ih

theorem slash_of_percentDecode {s : Bytes} (h : slash ∈ percentDecode s) :
    slash ∈ s ∨ ∃ p f r, (f = 70 ∨ f = 102) ∧ s = p ++ percent :: 50 :: f :: r := by
  induction s using percent_induction with
  | nil => exact Or.inl h
  | plain b t hb ih =>
    rw [percentDecode_cons hb] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl List.mem_cons_self
    · rcases ih h with h | ⟨p, f, r, hf, rfl⟩
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr ⟨b :: p, f, r, hf, rfl⟩
  | hex a l x y t hx hy ih =>
    rw [percentDecode_hex hx hy] at h
    rcases List.mem_cons.1 h with h | h
    · have hxl := hexValue_lt hx
      have hyl := hexValue_lt hy
      have hn : x.toNat * 16 + y.toNat = 47 := by
        rw [← hex_byte hxl hyl, ← h]
        rfl
      have hx2 : x = 2 := UInt8.toNat_inj.1 (by
        change x.toNat = 2
        omega)
      have hy15 : y = 15 := UInt8.toNat_inj.1 (by
        change y.toNat = 15
        omega)
      subst hx2 hy15
      have ha : a = 50 := forall_byte (P := fun a => hexValue a = some 2 → a = 50)
        (by decide +kernel) a hx
      have hl : l = 70 ∨ l = 102 := forall_byte (P := fun l => hexValue l = some 15 → l = 70 ∨ l = 102)
        (by decide +kernel) l hy
      exact Or.inr ⟨[], l, t, hl, by rw [ha]; rfl⟩
    · rcases ih h with h | ⟨p, f, r, hf, rfl⟩
      · exact Or.inl (by simp [h])
      · exact Or.inr ⟨percent :: a :: l :: p, f, r, hf, rfl⟩
  | lone t ht ih =>
    rw [percentDecode_lone ht] at h
    rcases List.mem_cons.1 h with h | h
    · exact absurd h (by decide)
    · rcases ih h with h | ⟨p, f, r, hf, rfl⟩
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr ⟨percent :: p, f, r, hf, rfl⟩

end AnthologyLinks
