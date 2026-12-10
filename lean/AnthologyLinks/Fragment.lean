import AnthologyLinks.Write

namespace AnthologyLinks

theorem angleSafe_cons {b : UInt8} (h1 : b ≠ backslash) {t : Bytes} :
    angleSafe (b :: t) = true ↔ b ≠ gt ∧ b ≠ lt ∧ b ≠ newline ∧ angleSafe t = true := by
  rw [angleSafe_iff, angleSafe_iff, List.cons_append]
  by_cases h2 : b = gt
  · rw [h2, angleEnd_gt]
    simp
  · by_cases h3 : b = lt ∨ b = newline
    · rw [angleEnd_stop h3]
      rcases h3 with rfl | rfl <;> simp
    · rw [not_or] at h3
      rw [angleEnd_cons h1 h2 h3.1 h3.2]
      simp [h2, h3]

theorem angleSafe_pair {c : UInt8} (h : isPunct c = true) (t : Bytes) :
    angleSafe (backslash :: c :: t) = angleSafe t := by
  rw [Bool.eq_iff_iff, angleSafe_iff, angleSafe_iff, List.cons_append, List.cons_append,
    angleEnd_pair h]
  simp

theorem angleSafe_lone {t : Bytes} (h : t.head?.any isPunct = false) :
    angleSafe (backslash :: t) = true ↔ t ≠ [] ∧ angleSafe t = true := by
  cases t with
  | nil => simp [show angleSafe [backslash] = false by decide]
  | cons c t =>
    rw [angleSafe_iff, angleSafe_iff, List.cons_append, angleEnd_lone (t := c :: t ++ [gt]) h]
    simp

theorem angleSafe_no_newline {raw : Bytes} (h : angleSafe raw = true) : newline ∉ raw := by
  induction raw using escape_induction with
  | nil => simp
  | plain b t hb ih =>
    have := (angleSafe_cons hb).1 h
    simp only [List.mem_cons, not_or]
    exact ⟨Ne.symm this.2.2.1, ih this.2.2.2⟩
  | pair c t hc ih =>
    rw [angleSafe_pair hc] at h
    simp only [List.mem_cons, not_or]
    refine ⟨by decide, fun e => ?_, ih h⟩
    rw [← e] at hc
    exact absurd hc (by decide)
  | lone t ht ih =>
    simp only [List.mem_cons, not_or]
    exact ⟨by decide, ih ((angleSafe_lone ht).1 h).2⟩

theorem angleSafe_split {raw : Bytes} (h : angleSafe raw = true) :
    angleSafe (splitFragment raw).2 = true := by
  induction raw using escape_induction with
  | nil => rfl
  | plain b t hb ih =>
    by_cases hh : b = hash
    · subst hh
      rw [split_hash]
      exact h
    · rw [split_cons hh hb]
      exact ih ((angleSafe_cons hb).1 h).2.2.2
  | pair c t hc ih =>
    by_cases hh : c = hash
    · subst hh
      rw [split_escaped_hash]
      exact h
    · rw [split_pair hc hh]
      exact ih (angleSafe_pair hc t ▸ h)
  | lone t ht ih =>
    rw [split_lone ht]
    exact ih ((angleSafe_lone ht).1 h).2

theorem close_cons {b : UInt8} (h1 : b ≠ backslash) (h2 : b ≠ lt) (h3 : b ≠ gt) (t : Bytes) :
    closeFragment (b :: t) = b :: closeFragment t := by
  cases t <;> simp [closeFragment, h1, h2, h3]

theorem close_angle {b : UInt8} (h : b = lt ∨ b = gt) (t : Bytes) :
    closeFragment (b :: t) = backslash :: b :: closeFragment t := by
  have h1 : (b == backslash) = false := by rcases h with rfl | rfl <;> decide
  have h2 : (b == lt || b == gt) = true := by rcases h with rfl | rfl <;> decide
  cases t with
  | nil => simp [closeFragment, h1, h]
  | cons c t =>
    simp only [closeFragment, h1, h2, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]

theorem close_pair {c : UInt8} (h : isPunct c = true) (t : Bytes) :
    closeFragment (backslash :: c :: t) = backslash :: c :: closeFragment t := by
  simp [closeFragment, h]

theorem close_lone {t : Bytes} (h : t.head?.any isPunct = false) (hn : t ≠ []) :
    closeFragment (backslash :: t) = backslash :: closeFragment t := by
  have h2 : (backslash == lt) = false := by decide
  have h3 : (backslash == gt) = false := by decide
  cases t with
  | nil => exact absurd rfl hn
  | cons c t =>
    have : isPunct c = false := by simpa using h
    simp [closeFragment, h2, h3, this]

theorem close_head {t : Bytes} (h : t.head?.any isPunct = false) :
    (closeFragment t).head?.any isPunct = false := by
  cases t with
  | nil => rfl
  | cons c t =>
    have hc : isPunct c = false := by simpa using h
    have ne : ∀ x, isPunct x = true → c ≠ x := fun x hx e => by
      rw [e, hx] at hc
      cases hc
    rw [close_cons (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))]
    exact h

theorem close_ne_nil {t : Bytes} (h : t ≠ []) : closeFragment t ≠ [] := by
  rcases t with _ | ⟨b, _ | ⟨c, t⟩⟩
  · exact absurd rfl h
  · simp only [closeFragment]
    split <;> simp
  · simp only [closeFragment]
    split
    · simp
    · split <;> simp

theorem close_safe {frag : Bytes} (h : newline ∉ frag) : angleSafe (closeFragment frag) = true := by
  induction frag using escape_induction with
  | nil => rfl
  | plain b t hb ih =>
    simp only [List.mem_cons, not_or] at h
    by_cases ha : b = lt ∨ b = gt
    · rw [close_angle ha, angleSafe_pair (by rcases ha with rfl | rfl <;> decide)]
      exact ih h.2
    · rw [not_or] at ha
      rw [close_cons hb ha.1 ha.2, angleSafe_cons hb]
      exact ⟨ha.2, ha.1, Ne.symm h.1, ih h.2⟩
  | pair c t hc ih =>
    simp only [List.mem_cons, not_or] at h
    rw [close_pair hc, angleSafe_pair hc]
    exact ih h.2.2
  | lone t ht ih =>
    simp only [List.mem_cons, not_or] at h
    by_cases hn : t = []
    · subst hn
      decide
    · rw [close_lone ht hn, angleSafe_lone (close_head ht)]
      exact ⟨close_ne_nil hn, ih h.2⟩

theorem close_of_safe {frag : Bytes} (h : angleSafe frag = true) : closeFragment frag = frag := by
  induction frag using escape_induction with
  | nil => rfl
  | plain b t hb ih =>
    have ⟨h1, h2, _, h4⟩ := (angleSafe_cons hb).1 h
    rw [close_cons hb h2 h1, ih h4]
  | pair c t hc ih => rw [close_pair hc, ih (angleSafe_pair hc t ▸ h)]
  | lone t ht ih =>
    have ⟨h1, h2⟩ := (angleSafe_lone ht).1 h
    rw [close_lone ht h1, ih h2]

theorem unescape_close (frag : Bytes) : unescape (closeFragment frag) = unescape frag := by
  induction frag using escape_induction with
  | nil => rfl
  | plain b t hb ih =>
    by_cases ha : b = lt ∨ b = gt
    · rw [close_angle ha, unescape_pair (by rcases ha with rfl | rfl <;> decide), ih,
        unescape_cons hb]
    · rw [not_or] at ha
      rw [close_cons hb ha.1 ha.2, unescape_cons hb, unescape_cons hb, ih]
  | pair c t hc ih => rw [close_pair hc, unescape_pair hc, unescape_pair hc, ih]
  | lone t ht ih =>
    by_cases hn : t = []
    · subst hn
      decide
    · rw [close_lone ht hn, unescape_lone (close_head ht), unescape_lone ht, ih]

theorem close_fragmentOk {frag : Bytes} (h : fragmentOk frag = true) :
    fragmentOk (closeFragment frag) = true := by
  rcases fragmentOk_iff.1 h with rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rfl
  · rw [close_cons (by decide) (by decide) (by decide)]
    exact fragmentOk_iff.2 (Or.inr (Or.inl ⟨_, rfl⟩))
  · rw [close_pair (by decide)]
    exact fragmentOk_iff.2 (Or.inr (Or.inr ⟨_, rfl⟩))

theorem destOk_no_newline {d : Dest} (h : destOk d = true) : newline ∉ d.raw := by
  unfold destOk at h
  split at h
  · exact angleSafe_no_newline h
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    simpa using h.1

theorem destOk_fragment {d : Dest} (h : destOk d = true) : newline ∉ (splitFragment d.raw).2 := by
  intro hm
  refine destOk_no_newline h ?_
  rw [← split_append d.raw]
  exact List.mem_append_right _ hm

theorem destOk_close {d : Dest} (h : destOk d = true) (ha : d.angle = true) :
    closeFragment (splitFragment d.raw).2 = (splitFragment d.raw).2 := by
  simp only [destOk, ha, ite_true] at h
  exact close_of_safe (angleSafe_split h)

theorem split_of_written (src : Path) (l : Location) (d : Dest) :
    splitFragment (written src l d).raw =
      (writeTarget src l, closeFragment (splitFragment d.raw).2) :=
  split_written src l (close_fragmentOk (fragmentOk_split d.raw))

theorem destOk_written {d : Dest} (h : destOk d = true) (src : Path) (l : Location) :
    destOk (written src l d) = true := by
  simp only [destOk, written, ite_true]
  exact angleSafe_iff.2 (written_reads_back src l _ [] (close_safe (destOk_fragment h)))

theorem canonical_written (src : Path) (l : Location) (d : Dest) :
    canonical src l (written src l d) = true := by
  simp only [canonical, split_of_written, Bool.and_eq_true, beq_iff_eq]
  exact ⟨rfl, rfl⟩

theorem canonical_iff {src : Path} {l : Location} {d : Dest} :
    canonical src l d = true ↔ d = ⟨true, writeTarget src l ++ (splitFragment d.raw).2⟩ := by
  cases d
  simp [canonical]

theorem locate_written {src : Path} {l : Location} {d : Dest} (h : locationOk l = true) :
    locate src (written src l d).raw = some l :=
  written_names_location src l _ h (close_fragmentOk (fragmentOk_split d.raw))

theorem resolve_written {v : Volume} {files : List Path} {src dst : Path} {d : Dest}
    (h : pathOk dst = true) (hm : dst ∈ files) :
    resolve v files src (written src (here dst) d).raw = some dst :=
  written_resolves v files src dst _ h hm (close_fragmentOk (fragmentOk_split d.raw))

end AnthologyLinks
