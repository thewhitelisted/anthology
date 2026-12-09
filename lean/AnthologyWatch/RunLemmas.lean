import AnthologyWatch.RunModel
import AnthologyWatch.Lemmas

namespace AnthologyWatch

theorem find_map_meta {t : Table} {g : Meta → Meta} {x : Path} :
    find (t.map (fun e => (e.1, g e.2))) x = (find t x).map g := by
  induction t with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons]
    rw [find_cons, find_cons, ih]
    split <;> simp

theorem stampAll_as_map (t : Table) (inos : List Nat) (c : Nat → Nat) :
    stampAll t inos c =
      t.map (fun e => (e.1, if e.2.ino ∈ inos then { e.2 with cstamp := c e.2.ino } else e.2)) := by
  unfold stampAll
  congr 1
  funext e
  by_cases h : e.2.ino ∈ inos <;> simp [h]

theorem find_stampAll {t : Table} {inos : List Nat} {c : Nat → Nat} {x : Path} :
    find (stampAll t inos c) x =
      (find t x).map (fun n => if n.ino ∈ inos then { n with cstamp := c n.ino } else n) := by
  rw [stampAll_as_map]
  exact find_map_meta (g := fun n => if n.ino ∈ inos then { n with cstamp := c n.ino } else n)

theorem find_filter_ne {t : Table} {p x : Path} (h : x ≠ p) :
    find (t.filter (fun e => e.1 != p)) x = find t x := by
  rw [find_filter_key (g := fun q => q != p)]
  simp [h]

def movedPart (d : Table) (src dst : Path) (m' : Meta) : Table :=
  (d.filter (fun e => below src e.1)).map (fun e =>
    if e.1 = src then (dst, m') else (moveUnder src dst e.1, e.2))

theorem below_self (p : Path) : below p p = true := by
  simp [below]

theorem below_append (p s : Path) : below p (p ++ s) = true := by
  simp [below, List.isPrefixOf_iff_prefix]

theorem below_iff (p x : Path) : below p x = true ↔ ∃ s, x = p ++ s := by
  rw [below, List.isPrefixOf_iff_prefix]
  exact ⟨fun ⟨s, hs⟩ => ⟨s, hs.symm⟩, fun ⟨s, hs⟩ => ⟨s, hs.symm⟩⟩

theorem moveUnder_append (src dst r : Path) : moveUnder src dst (src ++ r) = dst ++ r := by
  simp [moveUnder]

theorem movedPart_src {e : Path × Meta} {es : Table} {src dst : Path} {m' : Meta} (x : Path)
    (hb : below src e.1 = true) (hs : e.1 = src) :
    find (movedPart (e :: es) src dst m') x = if dst = x then some m' else find (movedPart es src dst m') x := by
  unfold movedPart
  rw [List.filter_cons_of_pos (p := fun e : Path × Meta => below src e.1) hb, List.map_cons, find_cons]
  simp [hs]

theorem movedPart_moved {e : Path × Meta} {es : Table} {src dst : Path} {m' : Meta} (x : Path)
    (hb : below src e.1 = true) (hs : e.1 ≠ src) :
    find (movedPart (e :: es) src dst m') x =
      if moveUnder src dst e.1 = x then some e.2 else find (movedPart es src dst m') x := by
  unfold movedPart
  rw [List.filter_cons_of_pos (p := fun e : Path × Meta => below src e.1) hb, List.map_cons, find_cons]
  simp [hs]

theorem movedPart_skip {e : Path × Meta} {es : Table} {src dst : Path} {m' : Meta} (x : Path)
    (hb : below src e.1 = false) :
    find (movedPart (e :: es) src dst m') x = find (movedPart es src dst m') x := by
  unfold movedPart
  rw [List.filter_cons_of_neg (p := fun e : Path × Meta => below src e.1) (by simp [hb])]

theorem find_movedPart_outside {d : Table} {src dst : Path} {m' : Meta} {x : Path}
    (hx : below dst x = false) : find (movedPart d src dst m') x = none := by
  induction d with
  | nil => rfl
  | cons e es ih =>
    cases hb : below src e.1
    · rw [movedPart_skip x hb, ih]
    · by_cases hs : e.1 = src
      · rw [movedPart_src x hb hs, ite_eq_right (fun h => by subst h; simp [below_self] at hx), ih]
      · obtain ⟨r, hr⟩ := (below_iff src e.1).1 hb
        rw [movedPart_moved x hb hs, hr, moveUnder_append,
          ite_eq_right (fun h => by subst h; simp [below_append] at hx), ih]

theorem find_movedPart_dst {d : Table} {src dst : Path} {m' : Meta} (h : (find d src).isSome = true) :
    find (movedPart d src dst m') dst = some m' := by
  induction d with
  | nil => simp [find_nil] at h
  | cons e es ih =>
    by_cases hs : e.1 = src
    · rw [movedPart_src dst (by rw [hs]; exact below_self src) hs]
      simp
    · have h' : (find es src).isSome = true := by
        rw [find_cons, ite_eq_right hs] at h
        exact h
      cases hb : below src e.1
      · rw [movedPart_skip dst hb, ih h']
      · obtain ⟨r, hr⟩ := (below_iff src e.1).1 hb
        have hr0 : r ≠ [] := fun h0 => hs (by rw [hr, h0, List.append_nil])
        rw [movedPart_moved dst hb hs, hr, moveUnder_append,
          ite_eq_right (fun h2 => hr0 (by simpa using h2)), ih h']

theorem find_movedPart_below {d : Table} {src dst : Path} {m' : Meta} {s : Path} (hs0 : s ≠ []) :
    find (movedPart d src dst m') (dst ++ s) = find d (src ++ s) := by
  induction d with
  | nil => rfl
  | cons e es ih =>
    rw [find_cons]
    cases hb : below src e.1
    · have h2 : e.1 ≠ src ++ s := fun h => by rw [h, below_append] at hb; cases hb
      rw [movedPart_skip _ hb, ite_eq_right h2, ih]
    · by_cases hs : e.1 = src
      · have h1 : dst ≠ dst ++ s := fun h => hs0 (by simpa using h.symm)
        have h2 : e.1 ≠ src ++ s := fun h => hs0 (by rw [hs] at h; simpa using h.symm)
        rw [movedPart_src _ hb hs, ite_eq_right h1, ite_eq_right h2, ih]
      · obtain ⟨r, hr⟩ := (below_iff src e.1).1 hb
        rw [movedPart_moved _ hb hs, hr, moveUnder_append]
        by_cases hrs : r = s
        · subst hrs
          simp
        · have h1 : ¬ dst ++ r = dst ++ s := fun h => hrs (by simpa using h)
          have h2 : ¬ src ++ r = src ++ s := fun h => hrs (by simpa using h)
          rw [ite_eq_right h1, ite_eq_right h2, ih]

end AnthologyWatch
