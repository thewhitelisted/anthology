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

end AnthologyWatch
