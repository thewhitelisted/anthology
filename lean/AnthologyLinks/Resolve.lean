import AnthologyLinks.Locate

namespace AnthologyLinks

theorem encoded_segment {f : UInt8} (hf : f = 70 ∨ f = 102) (p r : Bytes) :
    ∃ s ∈ segments (p ++ percent :: 50 :: f :: r), ∃ a b, s = a ++ percent :: 50 :: f :: b := by
  have hf' : f ≠ slash := by rcases hf with rfl | rfl <;> decide
  induction p with
  | nil =>
    obtain ⟨t, ts, ht⟩ := List.exists_cons_of_ne_nil (segments_ne_nil r)
    refine ⟨percent :: 50 :: f :: t, ?_, [], t, rfl⟩
    rw [List.nil_append, segments_cons (by decide) (segments_cons (by decide) (segments_cons hf' ht))]
    exact List.mem_cons_self
  | cons c p ih =>
    obtain ⟨s, hs, a, b, hab⟩ := ih
    by_cases hc : c = slash
    · rw [hc, List.cons_append, segments_slash]
      exact ⟨s, List.mem_cons_of_mem _ hs, a, b, hab⟩
    · obtain ⟨t, ts, ht⟩ :=
        List.exists_cons_of_ne_nil (segments_ne_nil (p ++ percent :: 50 :: f :: r))
      rw [List.cons_append, segments_cons hc ht]
      rw [ht] at hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact ⟨c :: s, List.mem_cons_self, c :: a, b, by rw [hab]; rfl⟩
      · exact ⟨s, List.mem_cons_of_mem _ hs, a, b, hab⟩

theorem hasScheme_iff {p : Bytes} : hasScheme p = true ↔ ∃ a scheme rest, isAlpha a = true ∧
    scheme.all isSchemeByte = true ∧ p = a :: scheme ++ colon :: rest := by
  cases p with
  | nil => simp [hasScheme]
  | cons a t =>
    simp only [hasScheme, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨ha, ht⟩
      obtain ⟨rest, hr⟩ : ∃ rest, t.dropWhile isSchemeByte = colon :: rest := by
        cases hd : t.dropWhile isSchemeByte with
        | nil => simp [hd] at ht
        | cons c r =>
          rw [hd, List.head?_cons, Option.some.injEq] at ht
          exact ⟨r, by rw [ht]⟩
      refine ⟨a, t.takeWhile isSchemeByte, rest, ha, List.all_takeWhile, ?_⟩
      rw [← hr, List.cons_append, List.takeWhile_append_dropWhile]
    · rintro ⟨a', scheme, rest, ha, hs, he⟩
      rw [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨ha, ?_⟩
      rw [List.dropWhile_append_of_pos (by simpa using hs), List.dropWhile_cons_of_neg (by decide)]
      rfl

theorem startsWithWww_iff {p : Bytes} : startsWithWww p = true ↔ ∃ x y z rest,
    (∀ w ∈ [x, y, z], w = 87 ∨ w = 119) ∧ p = x :: y :: z :: dot :: rest := by
  have hw : ∀ b, lowerAscii b = 119 ↔ b = 87 ∨ b = 119 :=
    forall_byte (by decide +kernel)
  have hd : ∀ b, lowerAscii b = dot ↔ b = dot := forall_byte (by decide +kernel)
  rcases p with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨d, t⟩⟩⟩⟩ <;>
    simp only [startsWithWww, List.take_nil, List.take_succ_cons, List.take_zero, List.map_cons,
      List.map_nil, beq_iff_eq, List.cons.injEq, reduceCtorEq, and_false, false_iff, hw, hd, and_true,
      not_exists]
  · simp
  · simp
  · simp
  · simp
  · constructor
    · rintro ⟨h1, h2, h3, rfl⟩
      exact ⟨x, y, z, t, by simp [h1, h2, h3], rfl, rfl, rfl, rfl, rfl⟩
    · rintro ⟨x', y', z', t', h, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨h x (by simp), h y (by simp), h z (by simp), rfl⟩

theorem namesFile_eq_false {p : Bytes} (h : namesFile p = false) :
    p = [] ∨ (∃ t, p = slash :: t) ∨ hasScheme p = true ∨ startsWithWww p = true := by
  cases p with
  | nil => exact Or.inl rfl
  | cons b t =>
    by_cases hb : b = slash
    · exact Or.inr (Or.inl ⟨t, by rw [hb]⟩)
    · simp only [namesFile, List.isEmpty_cons, Bool.not_false, List.head?_cons, Bool.true_and,
        Bool.and_eq_false_iff, bne_eq_false_iff_eq, Option.some.injEq, hb, false_or,
        Bool.not_eq_false'] at h
      exact Or.inr (Or.inr h)

theorem notAFile_of_namesFile {u : Bytes} (h : namesFile (pathPart u) = false) : NotAFile u := by
  obtain ⟨frag, hu, hf⟩ := pathPart_split u
  rcases namesFile_eq_false h with h | ⟨t, h⟩ | h | h
  · rw [hu, h, List.nil_append]
    rcases hf with rfl | hf
    · exact .empty
    · cases frag with
      | nil => exact .empty
      | cons b t =>
        have : b = hash := by simpa using hf
        rw [this]
        exact .fragment t
  · rw [hu, h]
    exact .absolute _
  · obtain ⟨a, scheme, rest, ha, hs, he⟩ := hasScheme_iff.1 h
    rw [hu, he, List.append_assoc, List.cons_append]
    exact .url a scheme (rest ++ frag) ha hs
  · obtain ⟨x, y, z, rest, hw, he⟩ := startsWithWww_iff.1 h
    rw [hu, he]
    exact .web x y z (rest ++ frag) hw

theorem notAFile_of_walk {u : Bytes} (f : Location)
    (h : walk f ((segments (pathPart u)).map percentDecode) = none) : NotAFile u := by
  obtain ⟨frag, hu, hf⟩ := pathPart_split u
  have hh := pathPart_no_hash u
  rcases walk_eq_none.1 h with h | ⟨s', hs', hm⟩
  · obtain ⟨q, s, hp, hl, hq⟩ := last_segment (pathPart u)
    have hq' : q.contains hash = false := by
      rw [hp, List.mem_append, not_or] at hh
      simpa using hh.1
    rw [hp] at hu
    have hs := h (percentDecode s) (by rw [List.getLast?_map, hl]; rfl)
    rcases hs with hs | hs
    · have hs := percentDecode_eq_nil hs
      rw [hs, List.append_nil] at hp hu
      rcases hq with rfl | hq
      · refine notAFile_of_namesFile ?_
        rw [hp]
        rfl
      · obtain ⟨q', rfl⟩ : ∃ q', q = q' ++ [slash] := List.getLast?_eq_some_iff.1 hq
        rw [hu, List.append_assoc, List.singleton_append]
        refine .folder q' frag ?_ hf
        simp only [List.contains_eq_mem, List.mem_append, decide_eq_false_iff_not, not_or] at hq' ⊢
        exact hq'.1
    · rw [hu]
      exact .dots q s frag hq' hq hs hf
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hs'
    obtain ⟨hn, q, r, hp⟩ := mem_segments hs
    obtain ⟨a, f', b, hf', rfl⟩ := (slash_of_percentDecode hm).resolve_left hn
    have : u = (q ++ a) ++ percent :: 50 :: f' :: (b ++ r ++ frag) := by
      rw [hu, hp]
      simp
    rw [this]
    refine .encodedSlash (q ++ a) _ f' ?_ hf'
    rw [hp] at hh
    simp only [List.mem_append, not_or] at hh
    simpa using ⟨hh.1.1, hh.1.2.1⟩

theorem walk_none_of_last {f : Location} {p s : Bytes} (h : (segments p).getLast? = some s)
    (hs : special (percentDecode s)) : walk f ((segments p).map percentDecode) = none := by
  refine walk_eq_none.2 (Or.inl fun s' hs' => ?_)
  rw [List.getLast?_map, h, Option.map_some, Option.some.injEq] at hs'
  exact hs' ▸ hs

theorem locatePath_of_walk {src : Path} {p : Bytes}
    (h : walk (here src.dropLast) ((segments p).map percentDecode) = none) :
    locatePath src p = none := by
  rw [locatePath, h]
  split <;> rfl

theorem locatePath_of_names {src : Path} {p : Bytes} (h : namesFile p = false) :
    locatePath src p = none := by
  simp [locatePath, h]

theorem locatePath_notAFile {u : Bytes} (h : NotAFile u) (src : Path) :
    locatePath src (pathPart u) = none := by
  cases h with
  | empty => rfl
  | fragment rest =>
    rw [pathPart_hash]
    rfl
  | absolute rest =>
    refine locatePath_of_names ?_
    rw [pathPart_cons (by decide)]
    simp [namesFile]
  | url a scheme rest ha hs =>
    have hsb : ∀ b, isSchemeByte b = true → hash ≠ b := forall_byte (by decide +kernel)
    have hn : hash ∉ a :: scheme := by
      simp only [List.mem_cons, not_or]
      refine ⟨hsb a (by simp [isSchemeByte, ha]), fun hm => ?_⟩
      exact hsb hash (List.all_eq_true.1 hs _ hm) rfl
    refine locatePath_of_names ?_
    rw [pathPart_append hn, pathPart_cons (by decide)]
    have := hasScheme_iff.2 ⟨a, scheme, pathPart rest, ha, hs, rfl⟩
    simp only [namesFile, this, Bool.not_true, Bool.and_false, Bool.false_and]
  | web x y z rest hw =>
    have hb : ∀ b, b = 87 ∨ b = 119 → b ≠ hash := forall_byte (by decide +kernel)
    refine locatePath_of_names ?_
    rw [pathPart_cons (hb x (hw x (by simp))), pathPart_cons (hb y (hw y (by simp))),
      pathPart_cons (hb z (hw z (by simp))), pathPart_cons (by decide)]
    have := startsWithWww_iff.2 ⟨x, y, z, pathPart rest, hw, rfl⟩
    simp only [namesFile, this, Bool.not_true, Bool.and_false]
  | folder p frag hp hf =>
    refine locatePath_of_walk (walk_none_of_last (s := []) ?_ (Or.inl rfl))
    rw [pathPart_append (by simpa using hp), pathPart_cons (by decide), pathPart_of_fragment hf,
      segments_append]
    simp [segments]
  | dots p name frag hp hq hn hf =>
    have hh : hash ∉ name := fun hm => by
      have := mem_percentDecode (by decide) (by decide) hm
      rcases hn with hn | hn <;> rw [hn] at this <;> revert this <;> decide
    have hs : slash ∉ name := fun hm => by
      have := mem_percentDecode (by decide) (by decide) hm
      rcases hn with hn | hn <;> rw [hn] at this <;> revert this <;> decide
    refine locatePath_of_walk (walk_none_of_last (s := name) ?_ (Or.inr hn))
    rw [List.append_assoc, pathPart_append (by simpa using hp), pathPart_append hh,
      pathPart_of_fragment hf, List.append_nil]
    rcases hq with rfl | hq
    · rw [List.nil_append, segments_plain hs]
      rfl
    · obtain ⟨q', rfl⟩ : ∃ q', p = q' ++ [slash] := List.getLast?_eq_some_iff.1 hq
      rw [List.append_assoc, List.singleton_append, segments_append, segments_plain hs]
      simp
  | encodedSlash p rest f hp hf =>
    refine locatePath_of_walk (walk_eq_none.2 (Or.inr ?_))
    have hf' : f ≠ hash := by rcases hf with rfl | rfl <;> decide
    rw [pathPart_append (by simpa using hp), pathPart_cons (by decide), pathPart_cons (by decide),
      pathPart_cons hf']
    obtain ⟨s, hs, a, b, rfl⟩ := encoded_segment hf p (pathPart rest)
    exact ⟨_, List.mem_map_of_mem hs, percentDecode_slash hf a b⟩

theorem other_targets_are_paths : EveryOtherTargetIsAPath locate := by
  intro src raw
  rw [locate_eq]
  refine ⟨fun h => ?_, fun h => locatePath_notAFile h src⟩
  unfold locatePath at h
  split at h
  · exact notAFile_of_walk _ h
  · rename_i hn
    exact notAFile_of_namesFile (by simpa using hn)

theorem locate_none_congr {src : Path} {raw : Bytes} (h : locate src raw = none) (src' : Path) :
    locate src' raw = none :=
  (other_targets_are_paths src' raw).2 ((other_targets_are_paths src raw).1 h)

theorem resolve_eq_some {v : Volume} {files : List Path} {src dst : Path} {raw : Bytes} :
    resolve v files src raw = some dst ↔
      ∃ w, locate src raw = some (here w) ∧ pick v files w = some dst := by
  simp only [resolve, Option.bind_eq_some_iff, beq_iff_eq, Option.ite_none_right_eq_some]
  constructor
  · rintro ⟨l, h1, h2, h3⟩
    exact ⟨l.path, by rw [h1, eq_here h2]; rfl, h3⟩
  · rintro ⟨w, h1, h2⟩
    exact ⟨here w, h1, rfl, h2⟩

theorem resolve_of_locate_none {v : Volume} {files : List Path} {src : Path} {raw : Bytes}
    (h : locate src raw = none) : resolve v files src raw = none := by
  simp [resolve, h]

theorem resolve_here {v : Volume} {files : List Path} {src w : Path} {raw : Bytes}
    (h : locate src raw = some (here w)) : resolve v files src raw = pick v files w := by
  simp [resolve, h, here]

theorem resolve_above {v : Volume} {files : List Path} {src : Path} {raw : Bytes} {l : Location}
    (h : locate src raw = some l) (hl : l.above ≠ 0) : resolve v files src raw = none := by
  simp [resolve, h, hl]

theorem non_files_unresolved : NonFilesNeverResolve resolve :=
  fun _ _ src raw h => resolve_of_locate_none ((other_targets_are_paths src raw).2 h)

theorem resolves_best : ResolvesToBestMatch resolve := by
  intro v files src raw dst
  rw [resolve_eq_some]
  simp only [pick_eq_some]

theorem resolve_ignores_order : DiscoveryOrderIrrelevant resolve := by
  intro v files files' src raw h
  unfold resolve
  simp only [pick_congr h]

theorem narrower_agrees : NarrowerSetAgrees resolve := by
  intro v visible indexed src raw dst hsub h hd
  obtain ⟨w, hw, hp⟩ := resolve_eq_some.1 h
  have ⟨_, h2, h3, h4⟩ := best_iff.1 (pick_eq_some.1 hp)
  refine resolve_eq_some.2 ⟨w, hw, pick_eq_some.2 (best_iff.2 ⟨hd, h2, fun hm => h3 (hsub w hm),
    fun hm q hq => ?_⟩)⟩
  by_cases hv : w ∈ visible
  · exact absurd (h3 hv ▸ hd) hm
  · exact h4 hv q (hsub q hq)

end AnthologyLinks
