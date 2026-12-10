import AnthologyLinks.Bytes
import AnthologyLinks.Pick

namespace AnthologyLinks

def locatePath (src : Path) (p : Bytes) : Option Location :=
  if namesFile p then walk (here src.dropLast) ((segments p).map percentDecode) else none

theorem locate_eq (src : Path) (raw : Bytes) :
    locate src raw = locatePath src (pathPart (unescape raw)) := by
  simp only [locate, locatePath, unescape_split]

theorem escapes_transparent : EscapesAreTransparent locate := by
  intro src raw raw' h
  rw [locate_eq, locate_eq, h]

theorem namesFile_of_head {b : UInt8} (h1 : b ≠ slash) (h2 : isAlpha b = false) (p : Bytes) :
    namesFile (b :: p) = true := by
  have hw : lowerAscii b ≠ 119 :=
    forall_byte (P := fun b => isAlpha b = false → lowerAscii b ≠ 119) (by decide +kernel) b h2
  simp [namesFile, hasScheme, startsWithWww, h1, h2, hw]

theorem namesFile_dot (p : Bytes) : namesFile (dot :: p) = true :=
  namesFile_of_head (by decide) (by decide) p

theorem walk_skip (f : Location) (r : List Bytes) : walk f ([] :: r) = walk f r := by
  simp [walk]

theorem walk_dot (f : Location) (r : List Bytes) : walk f ([dot] :: r) = walk f r := by
  simp [walk]

theorem walk_up (f : Location) (r : List Bytes) : walk f ([dot, dot] :: r) = walk f.parent r := by
  simp [walk]

theorem nameOk_iff {n : Name} :
    nameOk n = true ↔ n ≠ [] ∧ n ≠ [dot] ∧ n ≠ [dot, dot] ∧ slash ∉ n := by
  simp [nameOk, and_assoc]

theorem walk_name {s : Name} (h : nameOk s = true) (f : Location) (r : List Bytes) :
    walk f (s :: r) = if r.isEmpty then some ⟨f.above, f.path ++ [s]⟩
      else walk ⟨f.above, f.path ++ [s]⟩ r := by
  have ⟨h1, h2, h3, h4⟩ := nameOk_iff.1 h
  simp [walk, h1, h2, h3, h4]

theorem walk_names {p : Path} (hp : pathOk p = true) (a : Nat) (q : Path) :
    walk ⟨a, q⟩ p = some ⟨a, q ++ p⟩ := by
  induction p generalizing q with
  | nil => simp [pathOk] at hp
  | cons s p ih =>
    simp only [pathOk, List.all_cons, Bool.and_eq_true] at hp
    rw [walk_name hp.2.1]
    cases p with
    | nil => simp
    | cons t p =>
      rw [ih (by simp only [pathOk, hp.2.2]; rfl)]
      simp

theorem parent_concat (a : Nat) (p : Path) (x : Name) :
    Location.parent ⟨a, p ++ [x]⟩ = ⟨a, p⟩ := by
  simp [Location.parent]

theorem walk_climb_within (a : Nat) (p q : Path) (r : List Bytes) :
    walk ⟨a, p ++ q⟩ (List.replicate q.length [dot, dot] ++ r) = walk ⟨a, p⟩ r := by
  generalize hn : q.length = n
  induction n generalizing q with
  | zero => simp [List.length_eq_zero_iff.1 hn]
  | succ n ih =>
    rcases List.eq_nil_or_concat q with rfl | ⟨q', x, hq⟩
    · simp at hn
    · rw [List.concat_eq_append] at hq
      subst hq
      rw [List.replicate_succ, List.cons_append, walk_up, ← List.append_assoc, parent_concat]
      exact ih q' (by simpa using hn)

theorem walk_climb_outside (a n : Nat) (r : List Bytes) :
    walk ⟨a, []⟩ (List.replicate n [dot, dot] ++ r) = walk ⟨a + n, []⟩ r := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, walk_up]
    simp only [Location.parent, List.isEmpty_nil, ite_true]
    rw [ih, Nat.add_assoc, Nat.add_comm 1 n]

theorem walk_climb (a : Nat) (p : Path) (n : Nat) (r : List Bytes) :
    walk ⟨a, p⟩ (List.replicate (p.length + n) [dot, dot] ++ r) = walk ⟨a + n, []⟩ r := by
  rw [← List.replicate_append_replicate, List.append_assoc]
  have := walk_climb_within a [] p (List.replicate n [dot, dot] ++ r)
  rw [List.nil_append] at this
  rw [this, walk_climb_outside]

theorem walk_shift (a n : Nat) (p : Path) (segs : List Bytes) :
    walk ⟨a + n, p⟩ segs = (walk ⟨a, p⟩ segs).map (fun m => ⟨m.above + n, m.path⟩) := by
  induction segs generalizing a p with
  | nil => rfl
  | cons s r ih =>
    have hp : Location.parent ⟨a + n, p⟩ =
        ⟨(Location.parent ⟨a, p⟩).above + n, (Location.parent ⟨a, p⟩).path⟩ := by
      unfold Location.parent
      cases p <;> simp [Nat.add_right_comm]
    simp only [walk]
    split
    · exact ih a p
    · split
      · rw [hp, ih]
      · split
        · rfl
        · split
          · rfl
          · exact ih a _

theorem walk_above_le {f l : Location} {segs : List Bytes} (h : walk f segs = some l) :
    f.above ≤ l.above := by
  have := walk_shift 0 f.above f.path segs
  rw [Nat.zero_add] at this
  rw [this, Option.map_eq_some_iff] at h
  obtain ⟨m, _, rfl⟩ := h
  exact Nat.le_add_left _ _

def special (s : Bytes) : Prop := s = [] ∨ s = [dot] ∨ s = [dot, dot]

theorem walk_eq_none {f : Location} {segs : List Bytes} :
    walk f segs = none ↔ (∀ s, segs.getLast? = some s → special s) ∨ ∃ s ∈ segs, slash ∈ s := by
  induction segs generalizing f with
  | nil => simp [walk]
  | cons s r ih =>
    by_cases hs : special s
    · have hw : ∃ f', walk f (s :: r) = walk f' r := by
        rcases hs with rfl | rfl | rfl
        · exact ⟨f, walk_skip f r⟩
        · exact ⟨f, walk_dot f r⟩
        · exact ⟨f.parent, walk_up f r⟩
      have hn : slash ∉ s := by
        rcases hs with rfl | rfl | rfl <;> decide
      obtain ⟨f', hw⟩ := hw
      rw [hw, ih]
      cases r with
      | nil => simp [hs]
      | cons t r => simp [hn]
    · by_cases hc : slash ∈ s
      · have : walk f (s :: r) = none := by
          simp only [special, not_or] at hs
          simp [walk, hs, hc]
        simp [this, hc]
      · have hok : nameOk s = true := by
          simp only [special, not_or] at hs
          exact nameOk_iff.2 ⟨hs.1, hs.2.1, hs.2.2, hc⟩
        rw [walk_name hok]
        cases r with
        | nil => simp [hs, hc]
        | cons t r =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
          rw [ih]
          simp [hc]

theorem walk_ok {f l : Location} {segs : List Bytes} (hf : f.path.all nameOk = true)
    (h : walk f segs = some l) : pathOk l.path = true := by
  induction segs generalizing f with
  | nil => simp [walk] at h
  | cons s r ih =>
    by_cases h1 : s = []
    · exact ih hf (by rwa [h1, walk_skip] at h)
    by_cases h2 : s = [dot]
    · exact ih hf (by rwa [h2, walk_dot] at h)
    by_cases h3 : s = [dot, dot]
    · refine ih ?_ (by rwa [h3, walk_up] at h)
      unfold Location.parent
      split
      · rfl
      · simp only [List.all_eq_true] at hf ⊢
        exact fun x hx => hf x (List.dropLast_subset _ hx)
    by_cases h4 : slash ∈ s
    · have := walk_eq_none (f := f) |>.2 (Or.inr ⟨s, List.mem_cons_self (l := r), h4⟩)
      rw [h] at this
      cases this
    have hs := nameOk_iff.2 ⟨h1, h2, h3, h4⟩
    have hf' : (f.path ++ [s]).all nameOk = true := by simp_all
    rw [walk_name hs] at h
    split at h
    · cases h
      simpa [pathOk] using hf'
    · exact ih hf' h

theorem locate_ok {src : Path} {raw : Bytes} {l : Location} (hs : pathOk src = true)
    (h : locate src raw = some l) : locationOk l = true := by
  rw [locate_eq, locatePath] at h
  split at h
  · refine walk_ok ?_ h
    simp only [pathOk, Bool.and_eq_true, List.all_eq_true] at hs
    simp only [here, List.all_eq_true]
    exact fun x hx => hs.2 x (List.dropLast_subset _ hx)
  · cases h

def literalByte : UInt8 × Form → Bytes
  | (b, .plain) => [b]
  | (b, .escaped) => [b]
  | (b, .upperHex) => [percent, hexDigit (b / 16), hexDigit (b % 16)]
  | (b, .lowerHex) => [percent, lowerHexDigit (b / 16), lowerHexDigit (b % 16)]

def Spelling.literal (s : Spelling) : Bytes := s.flatMap literalByte

theorem literal_cons (x : UInt8 × Form) (s : Spelling) :
    Spelling.literal (x :: s) = literalByte x ++ Spelling.literal s := rfl

theorem bytes_cons (x : UInt8 × Form) (s : Spelling) :
    Spelling.bytes (x :: s) = spellByte x ++ Spelling.bytes s := rfl

theorem hexDigits_plain (b : UInt8) :
    hash ∉ [percent, hexDigit (b / 16), hexDigit (b % 16)] ∧
      hash ∉ [percent, lowerHexDigit (b / 16), lowerHexDigit (b % 16)] ∧
      backslash ∉ [percent, hexDigit (b / 16), hexDigit (b % 16)] ∧
      backslash ∉ [percent, lowerHexDigit (b / 16), lowerHexDigit (b % 16)] :=
  forall_byte (P := fun b => hash ∉ [percent, hexDigit (b / 16), hexDigit (b % 16)] ∧
      hash ∉ [percent, lowerHexDigit (b / 16), lowerHexDigit (b % 16)] ∧
      backslash ∉ [percent, hexDigit (b / 16), hexDigit (b % 16)] ∧
      backslash ∉ [percent, lowerHexDigit (b / 16), lowerHexDigit (b % 16)]) (by decide +kernel) b

theorem unescape_spelling {s : Spelling} {after : Bytes} (h : s.readsAsName after = true) :
    unescape (s.bytes ++ after) = s.literal ++ unescape after := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    obtain ⟨b, f⟩ := x
    simp only [Spelling.readsAsName, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have ih := ih h2
    rw [bytes_cons, literal_cons, List.append_assoc, List.append_assoc]
    cases f with
    | plain =>
      simp only [formOk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true'] at h1
      simp only [spellByte, literalByte, List.singleton_append]
      by_cases hb : b = backslash
      · rw [hb, unescape_lone (h1.2.resolve_left (fun h => h hb)), ih]
      · rw [unescape_cons hb, ih]
    | escaped =>
      simp only [formOk, Bool.and_eq_true] at h1
      simp only [spellByte, literalByte, List.cons_append, List.nil_append]
      rw [unescape_pair h1.1.1, ih]
    | upperHex =>
      simp only [spellByte, literalByte]
      rw [unescape_append (hexDigits_plain b).2.2.1, ih]
    | lowerHex =>
      simp only [spellByte, literalByte]
      rw [unescape_append (hexDigits_plain b).2.2.2, ih]

theorem literal_no_hash {s : Spelling} {after : Bytes} (h : s.readsAsName after = true) :
    hash ∉ s.literal := by
  induction s with
  | nil => simp [Spelling.literal]
  | cons x s ih =>
    obtain ⟨b, f⟩ := x
    simp only [Spelling.readsAsName, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [literal_cons, List.mem_append, not_or]
    refine ⟨?_, ih h2⟩
    cases f with
    | plain =>
      simp only [formOk, Bool.and_eq_true, bne_iff_ne] at h1
      simpa [literalByte] using Ne.symm h1.1.1
    | escaped =>
      simp only [formOk, Bool.and_eq_true, bne_iff_ne] at h1
      simpa [literalByte] using Ne.symm h1.1.2
    | upperHex => exact (hexDigits_plain b).1
    | lowerHex => exact (hexDigits_plain b).2.1

theorem startsWithHexPair_append {a b : Bytes} (h : startsWithHexPair (a ++ b) = false) :
    startsWithHexPair a = false := by
  rcases a with _ | ⟨x, _ | ⟨y, a⟩⟩
  · rfl
  · rfl
  · exact h

theorem percentDecode_spelling {s : Spelling} {after : Bytes} (h : s.readsAsName after = true) :
    percentDecode s.literal = s.name := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    obtain ⟨b, f⟩ := x
    simp only [Spelling.readsAsName, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have ih := ih h2
    have next : (b ≠ percent ∨ startsWithHexPair (unescape (Spelling.bytes s ++ after)) = false) →
        percentDecode (b :: Spelling.literal s) = b :: percentDecode (Spelling.literal s) :=
      fun h => by
      by_cases hb : b = percent
      · rw [unescape_spelling h2] at h
        rw [hb, percentDecode_lone (startsWithHexPair_append (h.resolve_left (fun h => h hb)))]
      · exact percentDecode_cons hb _
    rw [literal_cons]
    change _ = b :: Spelling.name s
    rw [← ih]
    cases f with
    | plain =>
      simp only [formOk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true'] at h1
      exact next h1.1.2
    | escaped =>
      simp only [formOk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true'] at h1
      exact next h1.2
    | upperHex =>
      simp only [literalByte, List.cons_append, List.nil_append]
      rw [percentDecode_hex (hexValue_upper b).1 (hexValue_upper b).2, split_byte]
    | lowerHex =>
      simp only [literalByte, List.cons_append, List.nil_append]
      rw [percentDecode_hex (hexValue_lower b).1 (hexValue_lower b).2, split_byte]

theorem literal_no_slash {s : Spelling} {after : Bytes} (h : s.readsAsName after = true)
    (hs : slash ∉ s.name) : slash ∉ s.literal := fun hm => hs (by
  rw [← percentDecode_spelling h]
  exact mem_percentDecode (by decide) (by decide) hm)

theorem dropLast_note (folder : Path) (note : Name) : (folder ++ [note]).dropLast = folder := by
  simp

theorem locatePath_dot_slash (folder : Path) (note : Name) (p : Bytes) :
    locatePath (folder ++ [note]) (dot :: slash :: p) =
      walk (here folder) ((segments p).map percentDecode) := by
  have : segments (dot :: slash :: p) = [dot] :: segments p := by
    rw [segments_cons (by decide) (segments_slash p)]
  rw [locatePath, ite_eq_left (namesFile_dot _), this, dropLast_note, List.map_cons]
  exact walk_dot _ _

theorem unescape_dot_slash (raw : Bytes) :
    pathPart (unescape (dot :: slash :: raw)) = dot :: slash :: pathPart (unescape raw) := by
  rw [unescape_cons (by decide), unescape_cons (by decide), pathPart_cons (by decide),
    pathPart_cons (by decide)]

theorem locate_dot_slash (folder : Path) (note : Name) (raw : Bytes) :
    locate (folder ++ [note]) (dot :: slash :: raw) =
      walk (here folder) ((segments (pathPart (unescape raw))).map percentDecode) := by
  rw [locate_eq, unescape_dot_slash, locatePath_dot_slash]

theorem relativeTarget_eq (raw : Bytes) :
    relativeTarget raw = namesFile (pathPart (unescape raw)) := by
  rw [relativeTarget, unescape_split]

theorem spelling_names_file : AnySpellingNamesTheFile locate := by
  intro folder note s frag hfrag hs
  simp only [Spelling.names, Bool.and_eq_true] at hs
  have hu : pathPart (unescape (s.bytes ++ frag)) = s.literal := by
    rw [unescape_spelling hs.1, pathPart_append (literal_no_hash hs.1),
      pathPart_unescape_fragment hfrag, List.append_nil]
  have hw : walk (here folder) ((segments s.literal).map percentDecode) =
      some (here (folder ++ [s.name])) := by
    rw [segments_plain (literal_no_slash hs.1 (nameOk_iff.1 hs.2).2.2.2), List.map_singleton,
      percentDecode_spelling hs.1, walk_name hs.2]
    rfl
  refine ⟨?_, fun hr => ?_⟩
  · rw [List.cons_append, List.cons_append, locate_dot_slash, hu, hw]
  · rw [relativeTarget_eq, hu] at hr
    rw [locate_eq, hu, locatePath, ite_eq_left hr, dropLast_note, hw]

theorem locate_relative {folder : Path} {note : Name} {raw : Bytes}
    (h : relativeTarget raw = true) : locate (folder ++ [note]) raw =
      walk (here folder) ((segments (pathPart (unescape raw))).map percentDecode) := by
  rw [relativeTarget_eq] at h
  rw [locate_eq, locatePath, ite_eq_left h, dropLast_note]

theorem spelled_folder {s : Spelling} {raw : Bytes} (hs : s.readsAsName (slash :: raw) = true)
    (hn : slash ∉ s.name) :
    (segments (pathPart (unescape (s.bytes ++ slash :: raw)))).map percentDecode =
      s.name :: (segments (pathPart (unescape raw))).map percentDecode := by
  rw [unescape_spelling hs, pathPart_append (literal_no_hash hs), unescape_cons (by decide),
    pathPart_cons (by decide), segments_append, segments_plain (literal_no_slash hs hn),
    List.singleton_append, List.map_cons, percentDecode_spelling hs]

theorem spelled_dots_relative {s : Spelling} {raw : Bytes}
    (hs : s.readsAsName (slash :: raw) = true) (hn : ∃ t, s.name = dot :: t) :
    relativeTarget (s.bytes ++ slash :: raw) = true := by
  rw [relativeTarget_eq, unescape_spelling hs, pathPart_append (literal_no_hash hs)]
  obtain ⟨t, hn⟩ := hn
  cases s with
  | nil => simp [Spelling.name] at hn
  | cons x s =>
    obtain ⟨b, f⟩ := x
    have hb : b = dot := by
      simp only [Spelling.name, List.map_cons, List.cons.injEq] at hn
      exact hn.1
    subst hb
    rw [literal_cons]
    cases f
    · exact namesFile_dot _
    · exact namesFile_dot _
    · exact namesFile_of_head (by decide) (by decide) _
    · exact namesFile_of_head (by decide) (by decide) _

theorem dots_slash (raw : Bytes) :
    (segments (pathPart (unescape (dot :: dot :: slash :: raw)))).map percentDecode =
      [dot, dot] :: (segments (pathPart (unescape raw))).map percentDecode := by
  rw [unescape_cons (by decide), unescape_cons (by decide), unescape_cons (by decide),
    pathPart_cons (by decide), pathPart_cons (by decide), pathPart_cons (by decide),
    segments_cons (by decide) (segments_cons (by decide) (segments_slash _)), List.map_cons]
  rfl

theorem dots_relative (raw : Bytes) : relativeTarget (dot :: dot :: slash :: raw) = true := by
  rw [relativeTarget_eq, unescape_cons (by decide), pathPart_cons (by decide)]
  exact namesFile_dot _

theorem walked_folders : FoldersAreWalked locate := by
  intro folder x note s raw
  refine ⟨fun h => ?_, ?_, fun h hn => ?_, fun h hn => ?_, ?_, fun h hr => ?_⟩
  · rw [locate_dot_slash, locate_relative h]
  · rw [locate_dot_slash, locate_dot_slash, unescape_cons (by decide), pathPart_cons (by decide),
      segments_slash, List.map_cons]
    exact walk_skip _ _
  · rw [locate_relative (spelled_dots_relative h ⟨[], hn⟩),
      spelled_folder h (hn ▸ by decide), hn, walk_dot, locate_dot_slash]
  · rw [locate_relative (spelled_dots_relative h ⟨[dot], hn⟩),
      spelled_folder h (hn ▸ by decide), hn, locate_relative (dots_relative raw), dots_slash]
  · have : folder ++ [x, note] = (folder ++ [x]) ++ [note] := by simp
    rw [this, locate_relative (dots_relative raw), dots_slash, walk_up, locate_dot_slash]
    exact congrArg (fun f => walk f _) (parent_concat 0 folder x)
  · simp only [Spelling.names, Bool.and_eq_true] at h
    have : folder ++ [s.name, note] = (folder ++ [s.name]) ++ [note] := by simp
    rw [locate_relative hr, spelled_folder h.1 (nameOk_iff.1 h.2).2.2.2, walk_name h.2, ite_eq_right, this,
      locate_dot_slash]
    · rfl
    · simp [segments_ne_nil]

theorem climb_plain (n : Nat) : hash ∉ climb n ∧ backslash ∉ climb n := by
  induction n with
  | zero => simp [climb]
  | succ n ih =>
    simp only [climb, List.mem_cons, not_or]
    exact ⟨⟨by decide, by decide, by decide, ih.1⟩, by decide, by decide, by decide, ih.2⟩

theorem segments_climb (n : Nat) (p : Bytes) :
    segments (climb n ++ p) = List.replicate n [dot, dot] ++ segments p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [climb, List.cons_append, List.replicate_succ]
    rw [segments_cons (by decide) (segments_cons (by decide) (segments_slash _)), ih]

theorem locate_climb {n : Nat} (h : 0 < n) (src : Path) (raw : Bytes) :
    locate src (climb n ++ raw) = walk (here src.dropLast)
      (List.replicate n [dot, dot] ++ (segments (pathPart (unescape raw))).map percentDecode) := by
  have hn : namesFile (climb n ++ pathPart (unescape raw)) = true := by
    cases n with
    | zero => omega
    | succ n => exact namesFile_dot _
  rw [locate_eq, unescape_append (climb_plain n).2, pathPart_append (climb_plain n).1, locatePath,
    ite_eq_left hn, segments_climb, List.map_append, List.map_replicate]
  rfl

theorem outside_targets : OutsideTargetsAreNamed locate := by
  intro folder note n raw h
  have hw := walk_shift 0 n [] ((segments (pathPart (unescape raw))).map percentDecode)
  rw [locate_climb h, dropLast_note]
  simp only [here]
  rw [walk_climb, hw]
  have := locate_dot_slash [] note raw
  rw [List.nil_append] at this
  rw [this]
  rfl

theorem never_escapes_vault : NeverLeavesVault resolve := by
  intro v files src n rest hs hn
  have hl : src.dropLast.length < n := by
    have := List.length_pos_iff.2 hs
    rw [List.length_dropLast]
    omega
  obtain ⟨k, rfl⟩ : ∃ k, n = src.dropLast.length + (k + 1) :=
    ⟨n - src.dropLast.length - 1, by omega⟩
  unfold resolve
  rw [locate_climb (by omega)]
  simp only [here]
  rw [walk_climb]
  refine Option.bind_eq_none_iff.2 fun l hl => ?_
  have : 0 < l.above := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.succ_pos k) (Nat.le_add_left _ 0))
    (walk_above_le hl)
  simp [Nat.ne_of_gt this]

end AnthologyLinks
