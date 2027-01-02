import AnthologyTitle.Spec

namespace AnthologyTitle

open AnthologyParse.Model (toLines breakLine breakLine_append lineText isSpace)

def NoBreak (w : List Char) : Prop := ∀ c ∈ w, c ≠ '\n' ∧ c ≠ '\r'

inductive Eol : List Char → Prop where
  | none : Eol []
  | lf : Eol ['\n']
  | cr : Eol ['\r']
  | crlf : Eol ['\r', '\n']

theorem toLines_nil : toLines [] = [] := by rw [toLines]; simp

theorem toLines_step {s : List Char} (h : s ≠ []) :
    toLines s = (breakLine s).1 :: toLines (breakLine s).2 := by
  rw [toLines]; simp [h]

theorem flatten_toLines (s : List Char) : (toLines s).flatten = s := by
  induction h : s.length using Nat.strongRecOn generalizing s with
  | _ n ih =>
    by_cases e : s = []
    · subst e; simp [toLines_nil]
    · rw [toLines_step e, List.flatten_cons,
        ih _ (by rw [← h]; exact AnthologyParse.Model.breakLine_shorter s e) _ rfl, breakLine_append]

theorem breakLine_plain {c : Char} (r : List Char) (h1 : c ≠ '\n') (h2 : c ≠ '\r') :
    breakLine (c :: r) = (c :: (breakLine r).1, (breakLine r).2) := by
  rw [breakLine.eq_def]
  split <;> simp_all

theorem breakLine_word (w r : List Char) (h : NoBreak w) :
    breakLine (w ++ r) = (w ++ (breakLine r).1, (breakLine r).2) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have hc := h c (by simp)
    rw [List.cons_append, breakLine_plain _ hc.1 hc.2, ih (fun d hd => h d (by simp [hd]))]
    rfl

theorem breakLine_cr {c : Char} (r : List Char) (h : c ≠ '\n') :
    breakLine ('\r' :: c :: r) = (['\r'], c :: r) := by
  simp [breakLine, h]

theorem breakLine_shape (s : List Char) :
    ∃ w e, (breakLine s).1 = w ++ e ∧ NoBreak w ∧ Eol e ∧
      (e = [] → (breakLine s).2 = []) ∧ (e = ['\r'] → (breakLine s).2.head? ≠ some '\n') := by
  induction s with
  | nil => exact ⟨[], [], rfl, by simp [NoBreak], .none, by simp [breakLine], by simp⟩
  | cons c r ih =>
    by_cases h1 : c = '\n'
    · subst h1
      exact ⟨[], ['\n'], rfl, by simp [NoBreak], .lf, by simp, by simp⟩
    · by_cases h2 : c = '\r'
      · subst h2
        cases r with
        | nil => exact ⟨[], ['\r'], rfl, by simp [NoBreak], .cr, by simp, by simp [breakLine]⟩
        | cons d r =>
          by_cases h3 : d = '\n'
          · subst h3
            exact ⟨[], ['\r', '\n'], rfl, by simp [NoBreak], .crlf, by simp, by simp⟩
          · rw [breakLine_cr r h3]
            exact ⟨[], ['\r'], rfl, by simp [NoBreak], .cr, by simp, by simp [h3]⟩
      · obtain ⟨w, e, hw, hn, he, h3, h4⟩ := ih
        rw [breakLine_plain r h1 h2]
        refine ⟨c :: w, e, by simp [hw], ?_, he, h3, h4⟩
        intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact ⟨h1, h2⟩
        · exact hn d hd

theorem breakLine_join {w e r : List Char} (hw : NoBreak w) (he : Eol e) (h1 : e = [] → r = [])
    (h2 : e = ['\r'] → r.head? ≠ some '\n') : breakLine (w ++ e ++ r) = (w ++ e, r) := by
  rw [List.append_assoc, breakLine_word _ _ hw]
  have : breakLine (e ++ r) = (e, r) := by
    cases he with
    | none => simp [h1 rfl, breakLine]
    | lf => rfl
    | crlf => rfl
    | cr =>
      cases r with
      | nil => rfl
      | cons d r => exact breakLine_cr r (by simpa using h2 rfl)
  rw [this]

theorem lineText_line {w e : List Char} (hw : NoBreak w) (he : Eol e) : lineText (w ++ e) = w := by
  induction w with
  | nil => cases he <;> rfl
  | cons c w ih =>
    have hc := hw c (by simp)
    have := ih (fun d hd => hw d (by simp [hd]))
    rw [List.cons_append]
    unfold lineText
    split <;> simp_all

theorem toLines_line {w e r : List Char} (hw : NoBreak w) (he : Eol e) (h0 : w ++ e ≠ [])
    (h1 : e = [] → r = []) (h2 : e = ['\r'] → r.head? ≠ some '\n') :
    toLines (w ++ e ++ r) = (w ++ e) :: toLines r := by
  rw [toLines_step (by simp_all), breakLine_join hw he h1 h2]

theorem toLines_edit {pre post : List (List Char)} {l : List Char} {s : List Char}
    (h : toLines s = pre ++ l :: post) :
    ∃ w e, l = w ++ e ∧ NoBreak w ∧ Eol e ∧
      ∀ w', NoBreak w' → w ≠ [] → w' ≠ [] → w'.head? = w.head? →
        toLines (pre.flatten ++ (w' ++ e) ++ post.flatten) = pre ++ (w' ++ e) :: post := by
  induction pre generalizing s with
  | nil =>
    by_cases hs : s = []
    · subst hs; simp [toLines_nil] at h
    · rw [toLines_step hs] at h
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨w, e, hw, hn, he, h1, h2⟩ := breakLine_shape s
      refine ⟨w, e, by rw [← h.1, hw], hn, he, ?_⟩
      intro w' hn' _ h0 _
      have hp : post.flatten = (breakLine s).2 := by rw [← h.2, flatten_toLines]
      rw [hp]
      simp only [List.flatten_nil, List.nil_append]
      rw [toLines_line hn' he (by simp [h0]) h1 h2, h.2]
  | cons a pre ih =>
    by_cases hs : s = []
    · subst hs; simp [toLines_nil] at h
    · rw [toLines_step hs] at h
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨w, e, hl, hn, he, hall⟩ := ih h.2
      refine ⟨w, e, hl, hn, he, ?_⟩
      intro w' hn' hw0 h0 hh
      obtain ⟨u, f, hu, hun, hf, h1, h2⟩ := breakLine_shape s
      have hr : (breakLine s).2 = pre.flatten ++ (w ++ e) ++ post.flatten := by
        rw [← flatten_toLines (breakLine s).2, h.2, hl]; simp
      have hhead : (pre.flatten ++ (w' ++ e) ++ post.flatten).head? = (breakLine s).2.head? := by
        rw [hr]
        cases hp : pre.flatten with
        | nil =>
          cases w with
          | nil => simp at hw0
          | cons x w =>
            cases w' with
            | nil => simp at h0
            | cons y w' => simpa using hh
        | cons x t => simp
      have hne : u ++ f ≠ [] := by
        intro hc
        have := AnthologyParse.Model.breakLine_shorter s hs
        have e1 := congrArg List.length (breakLine_append s)
        rw [hu, hc] at e1
        simp at e1
        omega
      have := toLines_line (r := pre.flatten ++ (w' ++ e) ++ post.flatten) hun hf hne
        (by
          intro hf0
          have := h1 hf0
          rw [hr] at this
          simp [hw0] at this)
        (by intro hf0; rw [hhead]; exact h2 hf0)
      rw [hall w' hn' hw0 h0 hh, ← hu, h.1] at this
      simpa using this

theorem toLines_append {s : List Char} (t : List Char) (h : s.getLast? = some '\n') :
    toLines (s ++ t) = toLines s ++ toLines t := by
  induction hl : s.length using Nat.strongRecOn generalizing s with
  | _ n ih =>
    have hs : s ≠ [] := by rintro rfl; simp at h
    obtain ⟨w, e, hw, hn, he, h1, h2⟩ := breakLine_shape s
    have hsplit : s = (w ++ e) ++ (breakLine s).2 := by rw [← hw, breakLine_append]
    have hne : w ++ e ≠ [] := by
      intro hc
      have := AnthologyParse.Model.breakLine_shorter s hs
      have e1 := congrArg List.length hsplit
      rw [hc] at e1
      simp at e1
      omega
    rw [toLines_step hs, hw]
    by_cases hr : (breakLine s).2 = []
    · rw [hr] at hsplit ⊢
      simp only [List.append_nil] at hsplit
      have hlast : e ≠ [] ∧ e ≠ ['\r'] := by
        constructor
        · rintro rfl
          rw [hsplit, List.append_nil] at h
          exact (hn _ (List.mem_of_getLast? h)).1 rfl
        · rintro rfl
          rw [hsplit] at h
          simp at h
      rw [hsplit, toLines_line hn he hne (fun c => absurd c hlast.1) (fun c => absurd c hlast.2),
        toLines_nil]
      rfl
    · have hlast : (breakLine s).2.getLast? = some '\n' := by
        rw [hsplit, List.getLast?_append] at h
        cases hb : (breakLine s).2.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.1 hb) hr
        | some c => simpa [hb] using h
      have := ih _ (by rw [← hl]; exact AnthologyParse.Model.breakLine_shorter s hs) hlast rfl
      have step : s ++ t = (w ++ e) ++ ((breakLine s).2 ++ t) := by
        rw [← List.append_assoc, ← hsplit]
      rw [step, toLines_line hn he hne (fun c => absurd (h1 c) hr)
        (by
          intro c
          have := h2 c
          cases hb : (breakLine s).2 with
          | nil => exact absurd hb hr
          | cons d r => rw [hb] at this; simpa using this), this]
      rfl

end AnthologyTitle
