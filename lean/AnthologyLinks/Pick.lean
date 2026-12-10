import AnthologyLinks.Spec

namespace AnthologyLinks

theorem nameLe_total (a b : Name) : nameLe a b = true ∨ nameLe b a = true := by
  induction a generalizing b with
  | nil => simp [nameLe]
  | cons x xs ih =>
    cases b with
    | nil => simp [nameLe]
    | cons y ys =>
      simp only [nameLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      have := ih ys
      grind

theorem nameLe_antisymm {a b : Name} (h : nameLe a b = true) (h' : nameLe b a = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [nameLe]
  | cons x xs ih =>
    cases b with
    | nil => simp [nameLe] at h
    | cons y ys =>
      simp only [nameLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h h'
      grind

theorem nameLe_trans {a b c : Name} (h : nameLe a b = true) (h' : nameLe b c = true) :
    nameLe a c = true := by
  induction a generalizing b c with
  | nil => simp [nameLe]
  | cons x xs ih =>
    cases b with
    | nil => simp [nameLe] at h
    | cons y ys =>
      cases c with
      | nil => simp [nameLe] at h'
      | cons z zs =>
        simp only [nameLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          at h h' ⊢
        grind

theorem pathLe_total (p q : Path) : pathLe p q = true ∨ pathLe q p = true := by
  induction p generalizing q with
  | nil => simp [pathLe]
  | cons x xs ih =>
    cases q with
    | nil => simp [pathLe]
    | cons y ys =>
      have := ih ys
      have := nameLe_total x y
      simp only [pathLe, beq_iff_eq]
      grind

theorem pathLe_antisymm {p q : Path} (h : pathLe p q = true) (h' : pathLe q p = true) : p = q := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [pathLe]
  | cons x xs ih =>
    cases q with
    | nil => simp [pathLe] at h
    | cons y ys =>
      simp only [pathLe, beq_iff_eq] at h h'
      have := @nameLe_antisymm x y
      grind

theorem pathLe_trans {p q r : Path} (h : pathLe p q = true) (h' : pathLe q r = true) :
    pathLe p r = true := by
  induction p generalizing q r with
  | nil => simp [pathLe]
  | cons x xs ih =>
    cases q with
    | nil => simp [pathLe] at h
    | cons y ys =>
      cases r with
      | nil => simp [pathLe] at h'
      | cons z zs =>
        simp only [pathLe, beq_iff_eq] at h h' ⊢
        have := @nameLe_trans x y z
        have := @nameLe_antisymm x y
        grind

theorem least_eq_none {l : List Path} : least l = none ↔ l = [] := by
  cases l with
  | nil => simp [least]
  | cons p ps =>
    simp only [least]
    split
    · simp
    · split <;> simp

theorem least_le {l : List Path} {p : Path} (h : least l = some p) :
    p ∈ l ∧ ∀ q ∈ l, pathLe p q = true := by
  induction l generalizing p with
  | nil => simp [least] at h
  | cons x xs ih =>
    simp only [least] at h
    have hx := pathLe_total x x
    split at h
    · rename_i hn
      have := least_eq_none.1 hn
      grind
    · rename_i r hr
      have ⟨h1, h2⟩ := ih hr
      split at h
      · injection h with h
        subst h
        exact ⟨List.mem_cons_self, fun q hq => (List.mem_cons.1 hq).elim (by grind)
          (fun hq => pathLe_trans ‹_› (h2 q hq))⟩
      · injection h with h
        subst h
        have := pathLe_total x r
        grind

theorem least_eq_some {l : List Path} {p : Path} :
    least l = some p ↔ p ∈ l ∧ ∀ q ∈ l, pathLe p q = true := by
  refine ⟨least_le, fun ⟨hp, hle⟩ => ?_⟩
  cases h : least l with
  | none => simp [least_eq_none.1 h] at hp
  | some q =>
    have ⟨hq, hq'⟩ := least_le h
    rw [pathLe_antisymm (hq' p hp) (hle q hq)]

theorem best_iff {v : Volume} {files : List Path} {w dst : Path} :
    Best v files w dst ↔ dst ∈ files ∧ v.key dst = v.key w ∧ (w ∈ files → dst = w) ∧
      (w ∉ files → ∀ q ∈ files, v.key q = v.key w → pathLe dst q = true) := by
  unfold Best Volume.key
  cases v.caseSensitive <;> simp

theorem pick_eq_some {v : Volume} {files : List Path} {w dst : Path} :
    pick v files w = some dst ↔ Best v files w dst := by
  rw [best_iff]
  unfold pick
  by_cases hw : w ∈ files
  · simp only [List.contains_iff_mem, hw, ite_true, Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨hw, rfl, fun _ => rfl, fun h => absurd trivial h⟩
    · rintro ⟨_, _, h, _⟩
      exact (h trivial).symm
  · simp only [List.contains_iff_mem, hw, ite_false, least_eq_some, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, fun h => h.elim, fun _ q hq hk => h3 q ⟨hq, hk⟩⟩
    · rintro ⟨h1, h2, _, h4⟩
      exact ⟨⟨h1, h2⟩, fun q hq => h4 (fun h => h) q hq.1 hq.2⟩

theorem pick_mem {v : Volume} {files : List Path} {w dst : Path} (h : pick v files w = some dst) :
    dst ∈ files := (best_iff.1 (pick_eq_some.1 h)).1

theorem pick_key {v : Volume} {files : List Path} {w dst : Path} (h : pick v files w = some dst) :
    v.key dst = v.key w := (best_iff.1 (pick_eq_some.1 h)).2.1

theorem pick_self {v : Volume} {files : List Path} {w : Path} (h : w ∈ files) :
    pick v files w = some w := by
  simp [pick, h]

theorem pick_eq_none {v : Volume} {files : List Path} {w : Path} :
    pick v files w = none ↔ ∀ q ∈ files, v.key q ≠ v.key w := by
  unfold pick
  by_cases hw : w ∈ files
  · simp only [List.contains_iff_mem, hw, ite_true, reduceCtorEq, false_iff]
    exact fun h => h w hw rfl
  · simp [hw, least_eq_none]

theorem pick_congr {v : Volume} {files files' : List Path} {w : Path}
    (h : ∀ p, p ∈ files ↔ p ∈ files') : pick v files w = pick v files' w := by
  apply Option.ext
  intro dst
  rw [pick_eq_some, pick_eq_some, best_iff, best_iff]
  simp only [h]

theorem eq_here {l : Location} (h : l.above = 0) : l = here l.path := by
  cases l
  simp_all [here]

theorem key_append (v : Volume) (p q : Path) : v.key (p ++ q) = v.key p ++ v.key q := by
  simp [Volume.key]

theorem key_length (v : Volume) (p : Path) : (v.key p).length = p.length := by
  simp [Volume.key]

theorem key_take (v : Volume) (p : Path) (n : Nat) : v.key (p.take n) = (v.key p).take n := by
  simp [Volume.key, List.map_take]

theorem length_eq_of_key {v : Volume} {p q : Path} (h : v.key p = v.key q) : p.length = q.length := by
  rw [← key_length v p, h, key_length]

theorem under_of_key_take {v : Volume} {g p : Path} {n : Nat} (h : v.key g = v.key (p.take n)) :
    under v g p = true := by
  unfold under
  rw [List.isPrefixOf_iff_prefix, h, key_take]
  exact List.take_prefix n _

theorem under_congr {v : Volume} {g p q : Path} (h : v.key p = v.key q) :
    under v g p = under v g q := by
  simp [under, h]

theorem under_append {v : Volume} {g t p : Path} (h : under v (g ++ t) p = true) :
    under v g p = true := by
  unfold under at *
  rw [List.isPrefixOf_iff_prefix] at *
  rw [key_append] at h
  exact (List.prefix_append _ _).trans h

theorem under_self_append (v : Volume) (g t : Path) : under v g (g ++ t) = true := by
  unfold under
  rw [List.isPrefixOf_iff_prefix, key_append]
  exact List.prefix_append _ _

end AnthologyLinks
