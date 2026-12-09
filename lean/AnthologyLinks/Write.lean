import AnthologyLinks.Resolve

namespace AnthologyLinks

def plainByte (b : UInt8) : Prop :=
  b ≠ hash ∧ b ≠ backslash ∧ b ≠ lt ∧ b ≠ gt ∧ b ≠ newline ∧ b ≠ colon

theorem encoded_byte (b : UInt8) : ∀ x ∈ [percent, hexDigit (b / 16), hexDigit (b % 16)],
    plainByte x ∧ x ≠ slash :=
  forall_byte (P := fun b => ∀ x ∈ [percent, hexDigit (b / 16), hexDigit (b % 16)],
    plainByte x ∧ x ≠ slash) (by unfold plainByte; decide +kernel) b

theorem literal_byte {b : UInt8} (h : needsEncoding b = false) : plainByte b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd h (by decide)

theorem encodeFrom_plain {k : Nat} {n : Name} {x : UInt8} (h : x ∈ encodeFrom k n) :
    plainByte x ∧ (x = slash → slash ∈ n) := by
  induction n generalizing k with
  | nil => simp [encodeFrom] at h
  | cons b n ih =>
    simp only [encodeFrom] at h
    generalize (if k == 0 then charLength (b :: n) else k) = length at h
    rcases List.mem_append.1 h with h | h
    · split at h
      · exact ⟨(encoded_byte b x h).1, fun hs => absurd hs (encoded_byte b x h).2⟩
      · rename_i plain
        obtain rfl := List.mem_singleton.1 h
        exact ⟨literal_byte (by simp_all), fun hs => hs ▸ List.mem_cons_self⟩
    · exact ⟨(ih h).1, fun hs => List.mem_cons_of_mem _ ((ih h).2 hs)⟩

theorem encodeName_plain {n : Name} {x : UInt8} (h : x ∈ encodeName n) :
    plainByte x ∧ (x = slash → slash ∈ n) := encodeFrom_plain h

theorem encodeName_ne_nil {n : Name} (h : n ≠ []) : encodeName n ≠ [] := fun he => h (by
  rw [← percentDecode_encodeName n, he]
  rfl)

theorem mem_joinSegments {ss : List Bytes} {x : UInt8} (h : x ∈ joinSegments ss) :
    x = slash ∨ ∃ s ∈ ss, x ∈ s := by
  induction ss with
  | nil => simp [joinSegments] at h
  | cons s ss ih =>
    cases ss with
    | nil => exact Or.inr ⟨s, List.mem_cons_self, h⟩
    | cons t ss =>
      rw [joinSegments] at h
      · rcases List.mem_append.1 h with h | h
        · exact Or.inr ⟨s, List.mem_cons_self, h⟩
        · rcases List.mem_cons.1 h with h | h
          · exact Or.inl h
          · rcases ih h with h | ⟨u, hu, h⟩
            · exact Or.inl h
            · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, h⟩
      · simp

theorem relative_diverged {up down : Path} (h : up.head? ≠ down.head? ∨ down.length ≤ 1) :
    relative up down = List.replicate up.length [dot, dot] ++ down.map encodeName := by
  rcases up with _ | ⟨d, ds⟩
  · cases down <;> simp [relative]
  · rcases down with _ | ⟨n, _ | ⟨m, ns⟩⟩
    · simp [relative]
    · simp [relative]
    · have : d ≠ n := by simpa using h
      simp [relative, this]

theorem relative_shared {down : Path} (h : down ≠ []) (shared up : Path) :
    relative (shared ++ up) (shared ++ down) = relative up down := by
  induction shared with
  | nil => rfl
  | cons x shared ih =>
    obtain ⟨m, ns, hm⟩ := List.exists_cons_of_ne_nil (l := shared ++ down) (by simp [h])
    rw [hm] at ih
    rw [List.cons_append, List.cons_append, hm, relative, ite_eq_left (beq_self_eq_true x), ih]

theorem shared_prefix (ds p : Path) : ∃ shared up down, ds = shared ++ up ∧ p = shared ++ down ∧
    (p ≠ [] → down ≠ []) ∧ (up.head? ≠ down.head? ∨ down.length ≤ 1) := by
  induction ds generalizing p with
  | nil =>
    refine ⟨[], [], p, rfl, rfl, fun h => h, ?_⟩
    cases p <;> simp
  | cons d ds ih =>
    rcases p with _ | ⟨n, _ | ⟨m, ns⟩⟩
    · exact ⟨[], d :: ds, [], rfl, rfl, fun h => h, Or.inr (by simp)⟩
    · exact ⟨[], d :: ds, [n], rfl, rfl, fun h => h, Or.inr (by simp)⟩
    · by_cases hd : d = n
      · obtain ⟨shared, up, down, h1, h2, h3, h4⟩ := ih (m :: ns)
        exact ⟨d :: shared, up, down, by rw [h1]; rfl, by rw [h2, hd]; rfl, fun _ => h3 (by simp), h4⟩
      · exact ⟨[], d :: ds, n :: m :: ns, rfl, rfl, fun h => h, Or.inl (by simpa using hd)⟩

theorem writeTarget_form (src : Path) (l : Location) : ∃ shared k down, l.path = shared ++ down ∧
    (l.path ≠ [] → down ≠ []) ∧
    writeTarget src l = asPath (joinSegments (List.replicate k [dot, dot] ++ down.map encodeName)) ∧
    ∀ r, walk (here src.dropLast) (List.replicate k [dot, dot] ++ r) = walk ⟨l.above, shared⟩ r := by
  by_cases h : l.above = 0
  · obtain ⟨shared, up, down, h1, h2, h3, h4⟩ := shared_prefix src.dropLast l.path
    refine ⟨shared, up.length, down, h2, h3, ?_, fun r => ?_⟩
    · simp only [writeTarget, h, beq_self_eq_true, ite_true]
      by_cases hd : down = []
      · have : l.path = [] := Classical.byContradiction fun hl => h3 hl hd
        rw [this] at h2 ⊢
        have hs : shared = [] := (List.append_eq_nil_iff.1 h2.symm).1
        rw [h1, hs, hd, List.nil_append, relative_diverged (Or.inr (by simp))]
      · rw [h1, h2, relative_shared hd, relative_diverged h4]
    · rw [h1, h]
      exact walk_climb_within 0 shared up r
  · refine ⟨[], src.dropLast.length + l.above, l.path, rfl, fun h => h, ?_, fun r => ?_⟩
    · simp [writeTarget, h]
    · have := walk_climb 0 src.dropLast l.above r
      rw [Nat.zero_add] at this
      exact this

theorem writeTarget_plain (src : Path) (l : Location) : ∀ x ∈ writeTarget src l, plainByte x := by
  obtain ⟨shared, k, down, _, _, hw, _⟩ := writeTarget_form src l
  have hslash : plainByte slash := by unfold plainByte; decide
  have hdot : plainByte dot := by unfold plainByte; decide
  have hj : ∀ x ∈ joinSegments (List.replicate k [dot, dot] ++ down.map encodeName),
      plainByte x := by
    intro x hx
    rcases mem_joinSegments hx with rfl | ⟨s, hs, hx⟩
    · exact hslash
    · rcases List.mem_append.1 hs with hs | hs
      · rw [(List.mem_replicate.1 hs).2] at hx
        have : x = dot := by simpa using hx
        exact this ▸ hdot
      · obtain ⟨n, _, rfl⟩ := List.mem_map.1 hs
        exact (encodeName_plain hx).1
  rw [hw]
  unfold asPath
  split
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact hdot
    · exact hslash
    · exact hj x hx
  · exact hj

theorem writeTarget_no_hash (src : Path) (l : Location) : hash ∉ writeTarget src l :=
  fun h => (writeTarget_plain src l _ h).1 rfl

theorem writeTarget_no_backslash (src : Path) (l : Location) : backslash ∉ writeTarget src l :=
  fun h => (writeTarget_plain src l _ h).2.1 rfl

theorem split_written (src : Path) (l : Location) {frag : Bytes} (h : fragmentOk frag = true) :
    splitFragment (writeTarget src l ++ frag) = (writeTarget src l, frag) :=
  split_plain (writeTarget_no_hash src l) (writeTarget_no_backslash src l) h

theorem written_names_location : WrittenTargetNamesLocation writeTarget := by
  intro src l frag hl hf
  rw [locate_eq, unescape_append (writeTarget_no_backslash src l),
    pathPart_append (writeTarget_no_hash src l), pathPart_unescape_fragment hf, List.append_nil]
  have hplain := writeTarget_plain src l
  obtain ⟨shared, k, down, hp, hd, hw, hwalk⟩ := writeTarget_form src l
  simp only [locationOk, pathOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at hl
  have hdown := hd hl.1
  have hok : ∀ n ∈ down, nameOk n = true := fun n hn =>
    hl.2 n (hp ▸ List.mem_append_right _ hn)
  rw [hw] at hplain ⊢
  have hseg : segments (joinSegments (List.replicate k [dot, dot] ++ down.map encodeName)) =
      List.replicate k [dot, dot] ++ down.map encodeName := by
    refine segments_join (by simp [hdown]) fun s hs => ?_
    rcases List.mem_append.1 hs with hs | hs
    · rw [(List.mem_replicate.1 hs).2]
      decide
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hs
      exact fun h => (nameOk_iff.1 (hok n hn)).2.2.2 ((encodeName_plain h).2 rfl)
  have hnil : [] ∉ List.replicate k [dot, dot] ++ down.map encodeName := by
    intro h
    rcases List.mem_append.1 h with h | h
    · exact absurd (List.mem_replicate.1 h).2 (by simp)
    · obtain ⟨n, hn, h⟩ := List.mem_map.1 h
      exact encodeName_ne_nil (nameOk_iff.1 (hok n hn)).1 h
  have hdec : (List.replicate k [dot, dot] ++ down.map encodeName).map percentDecode =
      List.replicate k [dot, dot] ++ down := by
    have hid : percentDecode ∘ encodeName = id := funext percentDecode_encodeName
    rw [List.map_append, List.map_replicate, List.map_map, hid, List.map_id]
    rfl
  have hfinal : walk (here src.dropLast) (List.replicate k [dot, dot] ++ down) = some l := by
    rw [hwalk, walk_names (by simpa [pathOk, hdown] using hok), ← hp]
  generalize joinSegments (List.replicate k [dot, dot] ++ down.map encodeName) = j at hseg hplain ⊢
  unfold asPath at hplain ⊢
  split
  · have : segments (dot :: slash :: j) = [dot] :: segments j :=
      segments_cons (by decide) (segments_slash j)
    rw [locatePath, ite_eq_left (namesFile_dot _), this, hseg, List.map_cons, hdec]
    exact (walk_dot _ _).trans hfinal
  · rename_i hweb
    rw [ite_eq_right hweb] at hplain
    have hn : namesFile j = true := by
      refine Classical.byContradiction fun hn => ?_
      rcases namesFile_eq_false (by simpa using hn) with rfl | ⟨t, rfl⟩ | h | h
      · exact hnil (hseg ▸ by simp [segments])
      · exact hnil (hseg ▸ by simp [segments_slash])
      · obtain ⟨a, scheme, rest, _, _, rfl⟩ := hasScheme_iff.1 h
        exact (hplain colon (by simp)).2.2.2.2.2 rfl
      · exact hweb h
    rw [locatePath, ite_eq_left hn, hseg, hdec, hfinal]

theorem written_resolves : WrittenTargetResolves writeTarget := by
  intro v files src dst frag hd hm hf
  rw [resolve_here (written_names_location src (here dst) frag hd hf), pick_self hm]

theorem angleEnd_cons {b : UInt8} (h1 : b ≠ backslash) (h2 : b ≠ gt) (h3 : b ≠ lt)
    (h4 : b ≠ newline) (t : Bytes) : angleEnd (b :: t) = (angleEnd t).map (· + 1) := by
  cases t <;> simp [angleEnd, h1, h2, h3, h4]

theorem angleEnd_gt (t : Bytes) : angleEnd (gt :: t) = some 0 := by
  have : (gt == backslash) = false := by decide
  cases t <;> simp [angleEnd, this]

theorem angleEnd_stop {b : UInt8} (h : b = lt ∨ b = newline) (t : Bytes) :
    angleEnd (b :: t) = none := by
  have h1 : (b == backslash) = false := by rcases h with rfl | rfl <;> decide
  have h2 : (b == gt) = false := by rcases h with rfl | rfl <;> decide
  have h3 : (b == lt || b == newline) = true := by rcases h with rfl | rfl <;> decide
  cases t with
  | nil => simp [angleEnd, h2]
  | cons c t => simp only [angleEnd, h1, h2, h3, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]

theorem angleEnd_pair {c : UInt8} (h : isPunct c = true) (t : Bytes) :
    angleEnd (backslash :: c :: t) = (angleEnd t).map (· + 2) := by
  simp [angleEnd, h]

theorem angleEnd_lone {t : Bytes} (h : t.head?.any isPunct = false) :
    angleEnd (backslash :: t) = (angleEnd t).map (· + 1) := by
  have h1 : (backslash == gt) = false := by decide
  have h2 : (backslash == lt) = false := by decide
  have h3 : (backslash == newline) = false := by decide
  cases t with
  | nil => simp [angleEnd, h1]
  | cons c t =>
    have : isPunct c = false := by simpa using h
    simp [angleEnd, h1, h2, h3, this]

theorem angleEnd_append {w : Bytes} (h : ∀ x ∈ w, plainByte x) (t : Bytes) :
    angleEnd (w ++ t) = (angleEnd t).map (· + w.length) := by
  induction w with
  | nil => simp
  | cons b w ih =>
    have hb := h b List.mem_cons_self
    rw [List.cons_append, angleEnd_cons hb.2.1 hb.2.2.2.1 hb.2.2.1 hb.2.2.2.2.1,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), Option.map_map]
    congr 1

theorem angleEnd_extend {t : Bytes} {k : Nat} (h : angleEnd t = some k) (r : Bytes) :
    angleEnd (t ++ r) = some k := by
  induction t using escape_induction generalizing k with
  | nil => simp [angleEnd] at h
  | plain b t hb ih =>
    rw [List.cons_append]
    by_cases h1 : b = gt
    · rw [h1, angleEnd_gt] at h ⊢
      exact h
    · by_cases h2 : b = lt ∨ b = newline
      · rw [angleEnd_stop h2] at h
        cases h
      · rw [not_or] at h2
        rw [angleEnd_cons hb h1 h2.1 h2.2, Option.map_eq_some_iff] at h ⊢
        obtain ⟨j, hj, rfl⟩ := h
        exact ⟨j, ih hj, rfl⟩
  | pair c t hc ih =>
    rw [angleEnd_pair hc, Option.map_eq_some_iff] at h
    rw [List.cons_append, List.cons_append, angleEnd_pair hc, Option.map_eq_some_iff]
    obtain ⟨j, hj, rfl⟩ := h
    exact ⟨j, ih hj, rfl⟩
  | lone t ht ih =>
    rw [angleEnd_lone ht, Option.map_eq_some_iff] at h
    obtain ⟨j, hj, rfl⟩ := h
    cases t with
    | nil => simp [angleEnd] at hj
    | cons c t =>
      rw [List.cons_append, angleEnd_lone (t := c :: t ++ r) ht, Option.map_eq_some_iff]
      exact ⟨j, ih hj, rfl⟩

theorem angleSafe_iff {raw : Bytes} :
    angleSafe raw = true ↔ angleEnd (raw ++ [gt]) = some raw.length := by
  simp [angleSafe]

theorem written_reads_back : WrittenTargetReadsBack writeTarget := by
  intro src l frag rest hf
  have := angleEnd_extend (angleSafe_iff.1 hf) rest
  rw [List.append_assoc, List.singleton_append] at this
  rw [List.append_assoc, angleEnd_append (writeTarget_plain src l), this]
  simp [Nat.add_comm]

theorem joinSegments_climb {ss : List Bytes} (h : ss ≠ []) (k : Nat) :
    joinSegments (List.replicate k [dot, dot] ++ ss) = climb k ++ joinSegments ss := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, joinSegments, ih]
    · rfl
    · simp [h]

theorem written_is_shortest : WrittenTargetIsShortest writeTarget := by
  refine ⟨fun shared up down note hd h => ?_, fun folder p note n hp => ?_⟩
  · simp only [writeTarget, here, beq_self_eq_true, ite_true, dropLast_note]
    rw [relative_shared hd, relative_diverged (h.imp id (fun h => Nat.le_of_eq h)),
      joinSegments_climb (by simpa using hd)]
  · simp only [writeTarget, dropLast_note]
    have : (n + 1 == 0) = false := by simp
    rw [this, ite_eq_right (by simp), joinSegments_climb (by simpa using hp), ← Nat.add_assoc, asPath, ite_eq_right]
    intro h
    obtain ⟨x, y, z, rest, hx, he⟩ := startsWithWww_iff.1 h
    simp only [climb, List.cons_append, List.cons.injEq] at he
    exact absurd (hx x (by simp)) (he.1 ▸ by decide)

end AnthologyLinks
