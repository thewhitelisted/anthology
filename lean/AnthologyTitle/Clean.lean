import AnthologyTitle.Spec

namespace AnthologyTitle

open AnthologyLinks (Bytes Name)

theorem dropControls_allowed (t : Bytes) : ∀ b ∈ dropControls t, 32 ≤ b ∧ b ≠ 127 := by
  have keep : ∀ b : UInt8, ¬ (b < 32 || b == 127) = true → 32 ≤ b ∧ b ≠ 127 := by
    intro b h
    simpa using h
  fun_induction dropControls t with
  | case1 => simp
  | case2 => simp
  | case3 b h => simpa using keep b h
  | case4 _ _ _ _ ih => exact ih
  | case5 _ _ _ _ _ ih => exact ih
  | case6 b c rest _ h ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact keep _ h
    · exact ih x hx

theorem dropControls_subset (t : Bytes) : ∀ b ∈ dropControls t, b ∈ t := by
  fun_induction dropControls t <;> simp_all
  all_goals grind

theorem trimEnds_prefix (t : Bytes) : trimEnds t <+: t := by
  unfold trimEnds
  have := List.reverse_prefix.2 (List.dropWhile_suffix isEdge (l := t.reverse))
  rwa [List.reverse_reverse] at this

theorem trimEnds_last (t : Bytes) : ∀ b, (trimEnds t).getLast? = some b → isEdge b = false := by
  intro b h
  rw [trimEnds, List.getLast?_reverse] at h
  have := List.head?_dropWhile_not isEdge t.reverse
  rw [h] at this
  simpa using this

theorem trimEnds_plain {t : Bytes} (h : ∀ b, t.getLast? = some b → isEdge b = false) :
    trimEnds t = t := by
  unfold trimEnds
  have : t.reverse.dropWhile isEdge = t.reverse := by
    cases hr : t.reverse with
    | nil => rfl
    | cons a r =>
      have ha : t.getLast? = some a := by rw [← List.head?_reverse, hr]; rfl
      simp [h a ha]
  rw [this, List.reverse_reverse]

theorem withoutMd_prefix (t : Bytes) : withoutMd t <+: t := by
  unfold withoutMd
  split
  · exact (trimEnds_prefix _).trans (List.take_prefix _ _)
  · exact List.prefix_refl _

theorem head_of_prefix {a b : Bytes} (h : a <+: b) {x : UInt8} (hx : a.head? = some x) :
    b.head? = some x := by
  obtain ⟨r, rfl⟩ := h
  rw [List.head?_append, hx]; rfl

def allowedStem (typed : Bytes) : Bytes :=
  ((dropControls typed).filter (fun b => !isForbidden .correct b)).dropWhile isEdge

theorem cleanTitle_prefix {cut : Bytes → Bytes} (hc : Cuts cut) (typed : Bytes) :
    cleanTitleWith .correct cut typed =
        trimEnds (cut (withoutMd (trimEnds (allowedStem typed)))) ∧
      cleanTitleWith .correct cut typed <+: allowedStem typed := by
  have e : cleanTitleWith .correct cut typed =
      trimEnds (cut (withoutMd (trimEnds (allowedStem typed)))) := by
    simp [cleanTitleWith, allowedStem, show Policy.correct.leavesBlankEmpty = true from rfl]
  refine ⟨e, ?_⟩
  rw [e]
  exact (trimEnds_prefix _).trans ((hc _).1.trans ((withoutMd_prefix _).trans (trimEnds_prefix _)))

theorem allowedStem_bytes (typed : Bytes) : ∀ b ∈ allowedStem typed,
    b ∈ typed ∧ b ≠ 47 ∧ b ≠ 92 ∧ b ≠ 58 ∧ b ≠ 127 ∧ 32 ≤ b := by
  intro b hb
  obtain ⟨h1, h2⟩ := List.mem_filter.1 ((List.dropWhile_suffix isEdge).subset hb)
  have h3 := dropControls_allowed typed b h1
  simp only [isForbidden, Policy.correct, Bool.and_true, Bool.not_true, Bool.and_false,
    Bool.or_false, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h2
  exact ⟨dropControls_subset typed b h1, h2.1.1, h2.2, h2.1.2, h3.2, h3.1⟩

theorem clean_names_are_file_names : CleanNamesAreFileNames .correct := by
  intro cut typed hc stem
  obtain ⟨e, hp⟩ := cleanTitle_prefix hc typed
  refine ⟨fun b hb => (allowedStem_bytes typed b (hp.subset hb)).2, ?_, ?_, ?_⟩
  · intro b hb
    have h := head_of_prefix hp hb
    have := List.head?_dropWhile_not isEdge
      ((dropControls typed).filter (fun b => !isForbidden .correct b))
    rw [allowedStem] at h
    rw [h] at this
    simpa using this
  · intro b hb
    rw [show stem = _ from e] at hb
    exact trimEnds_last _ b hb
  · have h1 : stem.length ≤ longestStem := by
      rw [show stem = _ from e]
      exact Nat.le_trans (trimEnds_prefix _).length_le (hc _).2
    simp only [fileName, List.length_append, show dotMd.length = 3 from rfl]
    unfold longestStem at h1
    omega

theorem blank_titles_stay_empty : BlankTitlesStayEmpty .correct := by
  intro cut typed hc hb
  have hn : allowedStem typed = [] := by
    cases h : allowedStem typed with
    | nil => rfl
    | cons b r =>
      have hm := allowedStem_bytes typed b (by rw [h]; simp)
      have he := List.head?_dropWhile_not isEdge
        ((dropControls typed).filter (fun b => !isForbidden .correct b))
      rw [show List.dropWhile isEdge ((dropControls typed).filter _) = b :: r from h] at he
      simp only [List.head?_cons] at he
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hm
      rcases hb b h0 with h | h | h | h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact absurd h h3
      · exact absurd h h4
      · exact absurd h (UInt8.not_lt.2 h5)
      · rw [h] at he; simp at he
  have := (cleanTitle_prefix hc typed).2
  rw [hn] at this
  exact List.prefix_nil.1 this

theorem good_names_stay : GoodNamesStay .correct := by
  intro cut typed h1 h2 h3 h4 h5 h6
  have hf : typed.filter (fun b => !isForbidden .correct b) = typed := by
    rw [List.filter_eq_self]
    intro b hb
    obtain ⟨a1, a2, a3⟩ := h3 b hb
    simp [isForbidden, Policy.correct, a1, a2, a3]
  have hd : typed.dropWhile isEdge = typed := by
    cases typed with
    | nil => rfl
    | cons b r => simp [h4 b rfl]
  simp only [cleanTitleWith, h2, hf, hd, trimEnds_plain h5, h6, h1,
    show Policy.correct.leavesBlankEmpty = true from rfl, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]

theorem files_keep_their_bom : FilesKeepTheirBom .correct := by
  intro raw text
  constructor
  · unfold fileBytesWith afterBom
    by_cases h : raw.take 3 = bom
    · simp only [h, beq_self_eq_true, Policy.correct, Bool.and_self, ↓reduceIte]
      rw [← h, List.take_append_drop]
    · simp [h]
  · simp [fileBytesWith, bom, Policy.correct]

end AnthologyTitle
