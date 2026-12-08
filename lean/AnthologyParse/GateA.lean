import AnthologyParse.Blocks
import AnthologyParse.Splice

namespace AnthologyParse.Model

def Stable (A B : List Char) : Prop :=
  A = [] ∨ B = [] ∨ A.getLast? = some '\n' ∨ (A.getLast? = some '\r' ∧ B.head? ≠ some '\n')

instance (A B : List Char) : Decidable (Stable A B) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

def Ends (A B : List Char) : Prop :=
  A.getLast? = some '\n' ∨ (A.getLast? = some '\r' ∧ B.head? ≠ some '\n')

theorem breakLine_cons_plain (c : Char) (r : List Char) (h1 : c ≠ '\n') (h2 : c ≠ '\r') :
    breakLine (c :: r) = (c :: (breakLine r).1, (breakLine r).2) := by
  rw [breakLine.eq_def]
  split <;> simp_all

theorem toLines_nil : toLines [] = [] := by rw [toLines]; simp

theorem breakLine_split (A B : List Char) (h : Ends A B) :
    breakLine (A ++ B) = ((breakLine A).1, (breakLine A).2 ++ B) ∧
      ((breakLine A).2 = [] ∨ Ends (breakLine A).2 B) := by
  induction A with
  | nil => simp [Ends] at h
  | cons c r ih =>
    by_cases h1 : c = '\n'
    · subst h1
      refine ⟨by simp [breakLine], ?_⟩
      cases r with
      | nil => left; rfl
      | cons x xs => right; simpa [Ends, breakLine, List.getLast?_cons] using h
    by_cases h2 : c = '\r'
    · subst h2
      cases r with
      | nil =>
        have hb : B.head? ≠ some '\n' := by simp [Ends] at h; exact h
        cases B with
        | nil => simp [breakLine]
        | cons y ys =>
          have hy : y ≠ '\n' := by intro e; subst e; simp at hb
          exact ⟨by simp [breakLine, hy], Or.inl (by simp [breakLine])⟩
      | cons x xs =>
        by_cases hx : x = '\n'
        · subst hx
          refine ⟨by simp [breakLine], ?_⟩
          cases xs with
          | nil => left; rfl
          | cons y ys => right; simpa [Ends, breakLine, List.getLast?_cons] using h
        · refine ⟨by simp [breakLine, hx], Or.inr ?_⟩
          simpa [Ends, breakLine, hx, List.getLast?_cons] using h
    have hr : r ≠ [] := by
      rintro rfl
      unfold Ends at h
      simp_all
    have hr' : Ends r B := by
      unfold Ends at h ⊢
      rwa [List.getLast?_cons_of_ne_nil hr] at h
    obtain ⟨ih1, ih2⟩ := ih hr'
    rw [List.cons_append, breakLine_cons_plain c (r ++ B) h1 h2, ih1, breakLine_cons_plain c r h1 h2]
    exact ⟨rfl, ih2⟩

theorem toLines_cons_eq (s : List Char) (h : s ≠ []) : toLines s = (breakLine s).1 :: toLines (breakLine s).2 := by
  rw [toLines]; simp [h]

theorem toLines_append_ends : ∀ (n : Nat) (A B : List Char), A.length ≤ n → Ends A B →
    toLines (A ++ B) = toLines A ++ toLines B
  | 0, A, B, hn, h => by
    cases A with
    | nil => simp [Ends] at h
    | cons _ _ => simp at hn
  | n + 1, A, B, hn, h => by
    have hA : A ≠ [] := by rintro rfl; simp [Ends] at h
    obtain ⟨h1, h2⟩ := breakLine_split A B h
    rw [toLines_cons_eq _ (by simp [hA]), toLines_cons_eq A hA, h1]
    simp only [List.cons_append, List.cons.injEq, true_and]
    have hlen := breakLine_shorter A hA
    rcases h2 with h2 | h2
    · rw [h2, List.nil_append, toLines_nil, List.nil_append]
    · exact toLines_append_ends n _ B (by omega) h2

theorem toLines_append (A B : List Char) (h : Stable A B) : toLines (A ++ B) = toLines A ++ toLines B := by
  rcases h with rfl | rfl | h
  · simp [toLines_nil]
  · simp [toLines_nil]
  · exact toLines_append_ends A.length A B (Nat.le_refl _) h

theorem Stable.head {A B B' : List Char} (h : Stable A B) (hb : B'.head? = B.head? ∨ B' = []) : Stable A B' := by
  rcases hb with hb | hb
  · rcases h with h | h | h | ⟨h1, h2⟩
    · exact Or.inl h
    · subst h; simp at hb; exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, by rw [hb]; exact h2⟩))
  · exact Or.inr (Or.inl hb)

structure ByteEdit where
  start : Nat
  oldEnd : Nat
  ins : List Char

def ByteEdit.apply (e : ByteEdit) (o : List Char) : List Char := o.take e.start ++ e.ins ++ o.drop e.oldEnd

def ByteEdit.newEnd (e : ByteEdit) : Nat := e.start + e.ins.length

def ByteEdit.toNew (e : ByteEdit) (t : Nat) : Nat := t - e.oldEnd + e.newEnd

def stableAt (s : List Char) (p : Nat) : Bool := decide (Stable (s.take p) (s.drop p))

def keepCut (o n : List Char) : Nat → Nat
  | 0 => 0
  | k + 1 => if stableAt o (k + 1) && stableAt n (k + 1) then k + 1 else keepCut o n k

def tailCut (o n : List Char) (e : ByteEdit) (t : Nat) : Nat :=
  if h : o.length ≤ t then o.length
  else if stableAt o t && stableAt n (e.toNew t) then t else tailCut o n e (t + 1)
termination_by o.length - t

def lineEdit (o : List Char) (e : ByteEdit) (k t : Nat) : LineEdit (List Char) :=
  { keep := toLines (o.take k)
    oldMid := toLines ((o.take t).drop k)
    newMid := toLines (((e.apply o).take (e.toNew t)).drop k)
    tail := toLines (o.drop t) }

def edit (o : List Char) (e : ByteEdit) : LineEdit (List Char) :=
  lineEdit o e (keepCut o (e.apply o) e.start) (tailCut o (e.apply o) e e.oldEnd)

def ByteEdit.Valid (e : ByteEdit) (o : List Char) : Prop := e.start ≤ e.oldEnd ∧ e.oldEnd ≤ o.length

structure Cuts (o : List Char) (e : ByteEdit) (k t : Nat) : Prop where
  ks : k ≤ e.start
  te : e.oldEnd ≤ t
  tl : t ≤ o.length
  keepOld : Stable (o.take k) (o.drop k)
  keepNew : Stable ((e.apply o).take k) ((e.apply o).drop k)
  tailOld : Stable (o.take t) (o.drop t)
  tailNew : Stable ((e.apply o).take (e.toNew t)) ((e.apply o).drop (e.toNew t))

theorem split3 (s : List Char) (k t : Nat) (hkt : k ≤ t) (hk : Stable (s.take k) (s.drop k))
    (ht : Stable (s.take t) (s.drop t)) :
    toLines s = toLines (s.take k) ++ toLines ((s.take t).drop k) ++ toLines (s.drop t) := by
  have hk' : Stable (s.take k) ((s.take t).drop k) := by
    apply hk.head
    by_cases h : k < t
    · left; rw [List.head?_drop, List.head?_drop, List.getElem?_take]; simp [h]
    · right; apply List.drop_eq_nil_of_le; simp; omega
  have e1 : (s.take t).take k = s.take k := by rw [List.take_take]; congr 1; omega
  conv => lhs; rw [← List.take_append_drop t s]
  rw [toLines_append _ _ ht]
  conv => lhs; rw [← List.take_append_drop k (s.take t)]
  rw [toLines_append _ _ (by rw [e1]; exact hk'), e1]

theorem apply_take (o : List Char) (e : ByteEdit) (k : Nat) (hk : k ≤ e.start) (hv : e.Valid o) :
    (e.apply o).take k = o.take k := by
  have := hv.1; have := hv.2
  unfold ByteEdit.apply
  rw [List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_take]
  congr 1; omega

theorem apply_drop (o : List Char) (e : ByteEdit) (t : Nat) (ht : e.oldEnd ≤ t) (hv : e.Valid o) :
    (e.apply o).drop (e.toNew t) = o.drop t := by
  have := hv.1; have := hv.2
  unfold ByteEdit.apply ByteEdit.toNew ByteEdit.newEnd
  have hl : (o.take e.start ++ e.ins).length = e.start + e.ins.length := by simp; omega
  rw [show t - e.oldEnd + (e.start + e.ins.length) = (o.take e.start ++ e.ins).length + (t - e.oldEnd) by
    rw [hl]; omega, drop_length_add, List.drop_drop]
  congr 1; omega

theorem lineEdit_exact (o : List Char) (e : ByteEdit) (k t : Nat) (hv : e.Valid o) (hc : Cuts o e k t) :
    (lineEdit o e k t).old = toLines o ∧ (lineEdit o e k t).new = toLines (e.apply o) := by
  have := hc.ks; have := hc.te; have := hv.1
  constructor
  · simp only [LineEdit.old, lineEdit]
    rw [split3 o k t (by omega) hc.keepOld hc.tailOld]
  · simp only [LineEdit.new, lineEdit]
    have hkt : k ≤ e.toNew t := by unfold ByteEdit.toNew ByteEdit.newEnd; omega
    rw [split3 (e.apply o) k (e.toNew t) hkt hc.keepNew hc.tailNew, apply_take o e k hc.ks hv,
      apply_drop o e t hc.te hv]

theorem stableAt_zero (s : List Char) : stableAt s 0 = true := by simp [stableAt, Stable]

theorem keepCut_spec (o n : List Char) : ∀ k, keepCut o n k ≤ k ∧ stableAt o (keepCut o n k) = true ∧
    stableAt n (keepCut o n k) = true
  | 0 => ⟨Nat.le_refl _, stableAt_zero o, stableAt_zero n⟩
  | k + 1 => by
    unfold keepCut
    split
    · rename_i h; simp only [Bool.and_eq_true] at h; exact ⟨Nat.le_refl _, h.1, h.2⟩
    · have := keepCut_spec o n k; exact ⟨by omega, this.2⟩

theorem tailCut_spec (o n : List Char) (e : ByteEdit) (t : Nat) (ht : t ≤ o.length) :
    t ≤ tailCut o n e t ∧ tailCut o n e t ≤ o.length ∧
      (tailCut o n e t = o.length ∨ (stableAt o (tailCut o n e t) = true ∧
        stableAt n (e.toNew (tailCut o n e t)) = true)) := by
  fun_induction tailCut o n e t with
  | case1 t h => exact ⟨ht, Nat.le_refl _, Or.inl rfl⟩
  | case2 t h hs =>
    simp only [Bool.and_eq_true] at hs
    exact ⟨Nat.le_refl _, ht, Or.inr hs⟩
  | case3 t h hs ih =>
    obtain ⟨a, b, c⟩ := ih (by omega)
    exact ⟨by omega, b, c⟩

theorem edit_cuts (o : List Char) (e : ByteEdit) (hv : e.Valid o) :
    Cuts o e (keepCut o (e.apply o) e.start) (tailCut o (e.apply o) e e.oldEnd) := by
  obtain ⟨k1, k2, k3⟩ := keepCut_spec o (e.apply o) e.start
  obtain ⟨t1, t2, t3⟩ := tailCut_spec o (e.apply o) e e.oldEnd hv.2
  refine ⟨k1, t1, t2, by simpa [stableAt] using k2, by simpa [stableAt] using k3, ?_, ?_⟩
  · rcases t3 with h | h
    · rw [h, List.drop_length]; exact Or.inr (Or.inl rfl)
    · simpa [stableAt] using h.1
  · rcases t3 with h | h
    · rw [apply_drop o e _ t1 hv, h, List.drop_length]; exact Or.inr (Or.inl rfl)
    · simpa [stableAt] using h.2

theorem edit_exact (o : List Char) (e : ByteEdit) (hv : e.Valid o) :
    (edit o e).old = toLines o ∧ (edit o e).new = toLines (e.apply o) :=
  lineEdit_exact o e _ _ hv (edit_cuts o e hv)

theorem gateA_reparse_eq_parse {σ β : Type} [DecidableEq σ] (step : σ → List Char → σ × List β) (init : σ)
    (o : List Char) (e : ByteEdit) (hv : e.Valid o) (mayStop : Nat → σ → Bool) (r : Nat)
    (hr : r ≤ (edit o e).keep.length) :
    (edit o e).old = toLines o ∧
      reparseTrace step init (edit o e) mayStop r = AnthologyParse.trace step init (toLines (e.apply o)) := by
  obtain ⟨h1, h2⟩ := edit_exact o e hv
  exact ⟨h1, by rw [reparse_eq_parse step init _ mayStop r hr, h2]⟩

theorem gateA_splice_eq_parse {σ : Type} [DecidableEq σ] (step : σ → List Char → σ × List Rel) (init : σ)
    (o : List Char) (e : ByteEdit) (hv : e.Valid o) (mayStop : Nat → σ → Bool) (r : Nat)
    (hr : r ≤ (edit o e).keep.length) :
    spliceBytes List.length step init (edit o e) mayStop r =
      place (offsets List.length 0 (toLines (e.apply o))) (AnthologyParse.trace step init (toLines (e.apply o))) := by
  rw [splice_eq_parse List.length step init _ mayStop r hr, (edit_exact o e hv).2]

def modelLine (st : State) (l : List Char) : State × List Event := advance st (lineText l)

theorem model_gateA (o : List Char) (e : ByteEdit) (hv : e.Valid o) (mayStop : Nat → State → Bool) (r : Nat)
    (hr : r ≤ (edit o e).keep.length) :
    reparseTrace modelLine State.init (edit o e) mayStop r =
      AnthologyParse.trace modelLine State.init (toLines (e.apply o)) :=
  (gateA_reparse_eq_parse modelLine State.init o e hv mayStop r hr).2

end AnthologyParse.Model
