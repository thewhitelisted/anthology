import AnthologyWatch.RunModel
import AnthologyWatch.Lemmas

namespace AnthologyWatch

@[simp] theorem restamp_ino (m : Meta) (k : Nat) : (restamp m k).ino = m.ino := rfl

@[simp] theorem restamp_kind (m : Meta) (k : Nat) : (restamp m k).kind = m.kind := rfl

@[simp] theorem restamp_stamp (m : Meta) (k : Nat) : (restamp m k).stamp = m.stamp := rfl

@[simp] theorem flipped_ino (m : Meta) (k : Nat) : (flipped m k).ino = m.ino := rfl

@[simp] theorem flipped_kind (m : Meta) (k : Nat) : (flipped m k).kind = m.kind := rfl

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
      t.map (fun e => (e.1, if e.2.ino ∈ inos then restamp e.2 (c e.2.ino) else e.2)) := by
  unfold stampAll
  congr 1
  funext e
  by_cases h : e.2.ino ∈ inos <;> simp [h]

theorem find_stampAll {t : Table} {inos : List Nat} {c : Nat → Nat} {x : Path} :
    find (stampAll t inos c) x =
      (find t x).map (fun n => if n.ino ∈ inos then restamp n (c n.ino) else n) := by
  rw [stampAll_as_map]
  exact find_map_meta (g := fun n => if n.ino ∈ inos then restamp n (c n.ino) else n)

theorem find_filter_ne {t : Table} {p x : Path} (h : x ≠ p) :
    find (t.filter (fun e => e.1 != p)) x = find t x := by
  rw [find_filter_key (g := fun q => q != p)]
  simp [h]

theorem below_self (p : Path) : below p p = true := by
  simp [below]

theorem below_append (p s : Path) : below p (p ++ s) = true := by
  simp [below, List.isPrefixOf_iff_prefix]

theorem below_iff (p x : Path) : below p x = true ↔ ∃ s, x = p ++ s := by
  rw [below, List.isPrefixOf_iff_prefix]
  exact ⟨fun ⟨s, hs⟩ => ⟨s, hs.symm⟩, fun ⟨s, hs⟩ => ⟨s, hs.symm⟩⟩

theorem moveUnder_append (src dst r : Path) : moveUnder src dst (src ++ r) = dst ++ r := by
  simp [moveUnder]

theorem find_map_key {t : Table} {σ : Path → Path} {x y : Path} (h : ∀ e ∈ t, σ e.1 = x ↔ e.1 = y) :
    find (t.map (fun e => (σ e.1, e.2))) x = find t y := by
  induction t with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, find_cons, find_cons]
    have he := h e List.mem_cons_self
    have ih' := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    by_cases hx : σ e.1 = x
    · rw [ite_eq_left hx, ite_eq_left (he.1 hx)]
    · rw [ite_eq_right hx, ite_eq_right (fun hy => hx (he.2 hy)), ih']

theorem find_map_key_none {t : Table} {σ : Path → Path} {x : Path} (h : ∀ e ∈ t, σ e.1 ≠ x) :
    find (t.map (fun e => (σ e.1, e.2))) x = none := by
  induction t with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, find_cons, ite_eq_right (h e List.mem_cons_self),
      ih (fun g hg => h g (List.mem_cons_of_mem _ hg))]

end AnthologyWatch
