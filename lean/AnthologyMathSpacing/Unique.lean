import AnthologyMathSpacing.Theorems

namespace AnthologyMathSpacing

theorem determines_row_iff (p : Policy) :
    DeterminesRow (row p) ↔
      RowClassesResolved p ∧ GapsFollowBook p ∧ AtomsPlaced p ∧ WidthIsSum p ∧
        ∀ m s items a, (row p m s items).placed.head? = some a → a.gap = 0 :=
  ⟨fun h => ⟨h.classes, h.gaps, h.atoms, h.width, h.first⟩,
    fun ⟨classes, gaps, atoms, width, first⟩ => ⟨classes, gaps, first, atoms, width⟩⟩

theorem row_determines_row : DeterminesRow (row .correct) :=
  (determines_row_iff .correct).2
    ⟨row_classes_resolved, gaps_follow_book, atoms_placed, width_is_sum, no_outer_space.1⟩

theorem texDemote_length (cs : List Cls) : (texDemote cs).length = cs.length := by
  rw [← demotion_follows_tex]
  exact demoteFrom_length none cs

theorem split_at_atom (items : List Item) :
    ∀ k, k < (classes items).length →
      ∃ pre c w post, items = pre ++ .atom c w :: post ∧ (classes pre).length = k := by
  induction items with
  | nil => intro k h; simp [classes] at h
  | cons i rest ih =>
    have skip : ∀ k, k < (classes rest).length → classes [i] = [] →
        ∃ pre c w post, i :: rest = pre ++ .atom c w :: post ∧ (classes pre).length = k := by
      intro k h hi
      obtain ⟨pre, c, w, post, rfl, hk⟩ := ih k h
      refine ⟨i :: pre, c, w, post, rfl, ?_⟩
      have : classes (i :: pre) = classes [i] ++ classes pre := by
        rw [classes, classes, classes, ← List.filterMap_append]; rfl
      rw [this, hi, List.nil_append, hk]
    intro k h
    cases i with
    | atom c w =>
      cases k with
      | zero => exact ⟨[], c, w, rest, rfl, rfl⟩
      | succ k =>
        obtain ⟨pre, d, v, post, rfl, hk⟩ := ih k (by simpa [classes] using h)
        exact ⟨.atom c w :: pre, d, v, post, rfl, by simpa [classes] using hk⟩
    | mu n => exact skip k h rfl
    | kern n => exact skip k h rfl
    | style n => exact skip k h rfl

theorem gapWidths_eq (m : Metrics) (as bs : List Placed)
    (h : as.map (fun a => (a.gap, a.style)) = bs.map fun a => (a.gap, a.style)) :
    gapWidths m as = gapWidths m bs := by
  have split : ∀ cs : List Placed, gapWidths m cs =
      ((cs.map fun a => (a.gap, a.style)).map fun (gap, style) =>
        (gap : Int) * m.mu style.size).sum := by
    intro cs
    rw [List.map_map]
    rfl
  rw [split, split, h]

section

variable {f g : RowFunction} (hf : DeterminesRow f) (hg : DeterminesRow g)
  (m : Metrics) (s : Style) (items : List Item)

include hf

theorem placed_length : (f m s items).placed.length = (classes items).length := by
  have := congrArg List.length (hf.classes m s items)
  rwa [List.length_map, texDemote_length] at this

include hg

theorem same_class {k : Nat} {a b : Placed} (ha : (f m s items).placed[k]? = some a)
    (hb : (g m s items).placed[k]? = some b) : a.cls = b.cls := by
  have h := congrArg (·[k]?) ((hf.classes m s items).trans (hg.classes m s items).symm)
  simpa [ha, hb] using h

theorem same_style_and_width {k : Nat} {a b : Placed} (ha : (f m s items).placed[k]? = some a)
    (hb : (g m s items).placed[k]? = some b) : a.style = b.style ∧ a.width = b.width := by
  have hk := (List.getElem?_eq_some_iff.1 ha).1
  rw [placed_length hf] at hk
  obtain ⟨pre, c, w, post, rfl, rfl⟩ := split_at_atom items k hk
  obtain ⟨a', ha', hs, hw, _⟩ := hf.atoms m s pre c w post
  obtain ⟨b', hb', ht, hv, _⟩ := hg.atoms m s pre c w post
  cases ha.symm.trans ha'
  cases hb.symm.trans hb'
  exact ⟨hs.trans ht.symm, hw.trans hv.symm⟩

theorem same_gap {k : Nat} {a b : Placed} (ha : (f m s items).placed[k]? = some a)
    (hb : (g m s items).placed[k]? = some b) : a.gap = b.gap := by
  cases k with
  | zero =>
    rw [← List.head?_eq_getElem?] at ha hb
    rw [hf.first _ _ _ _ ha, hg.first _ _ _ _ hb]
  | succ k =>
    have hi := Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.1 ha).1
    have hj := Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.1 hb).1
    have hl := List.getElem?_eq_getElem hi
    have hr := List.getElem?_eq_getElem hj
    rw [hf.gaps _ _ _ _ _ _ hl ha, hg.gaps _ _ _ _ _ _ hr hb, same_class hf hg _ _ _ hl hr,
      same_class hf hg _ _ _ ha hb, (same_style_and_width hf hg _ _ _ ha hb).1]

theorem same_map {α : Type} (v : Placed → α)
    (h : ∀ (k : Nat) (a b : Placed), (f m s items).placed[k]? = some a → (g m s items).placed[k]? = some b →
      v a = v b) : (f m s items).placed.map v = (g m s items).placed.map v := by
  have hl := (placed_length hf m s items).trans (placed_length hg m s items).symm
  apply List.ext_getElem (by simpa using hl)
  intro k hi hj
  rw [List.length_map] at hi hj
  simpa using h k _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)

theorem same_gaps_and_styles :
    (f m s items).placed.map (fun a => (a.gap, a.style)) =
      (g m s items).placed.map fun a => (a.gap, a.style) :=
  same_map hf hg m s items _ fun _ _ _ ha hb =>
    Prod.ext (same_gap hf hg _ _ _ ha hb) (same_style_and_width hf hg _ _ _ ha hb).1

theorem same_x {k : Nat} {a b : Placed} (ha : (f m s items).placed[k]? = some a)
    (hb : (g m s items).placed[k]? = some b) : a.x = b.x := by
  have hk := (List.getElem?_eq_some_iff.1 ha).1
  rw [placed_length hf] at hk
  obtain ⟨pre, c, w, post, rfl, rfl⟩ := split_at_atom items k hk
  obtain ⟨a', ha', _, _, hx⟩ := hf.atoms m s pre c w post
  obtain ⟨b', hb', _, _, hy⟩ := hg.atoms m s pre c w post
  cases ha.symm.trans ha'
  cases hb.symm.trans hb'
  rw [hx, hy]
  congr 1
  apply gapWidths_eq
  rw [List.map_take, List.map_take, same_gaps_and_styles hf hg]

theorem same_row : f m s items = g m s items := by
  have hp : (f m s items).placed = (g m s items).placed := by
    have := same_map hf hg m s items id fun k a b ha hb => by
      have hsw := same_style_and_width hf hg _ _ _ ha hb
      cases a
      cases b
      simp only [id, Placed.mk.injEq]
      exact ⟨same_class hf hg _ _ _ ha hb, hsw.1, same_gap hf hg _ _ _ ha hb,
        same_x hf hg _ _ _ ha hb, hsw.2⟩
    simpa using this
  have hw : (f m s items).width = (g m s items).width := by
    rw [hf.width, hg.width, hp]
  generalize f m s items = r at hp hw
  generalize g m s items = t at hp hw
  cases r
  cases t
  simp_all

end

theorem row_unique (f : RowFunction) (h : DeterminesRow f) : f = row .correct := by
  funext m s items
  exact same_row h row_determines_row m s items

end AnthologyMathSpacing
