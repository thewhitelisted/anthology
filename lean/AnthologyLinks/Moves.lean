import AnthologyLinks.Pick

namespace AnthologyLinks

theorem inj_of_nodup_map {α β : Type} {f : α → β} {l : List α} (hn : (l.map f).Nodup) {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (h : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · rfl
    · exact absurd h.symm (hn.1 y hy')
    · exact absurd h (hn.1 x hx')
    · exact ih hn.2 hx' hy'

theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α} (hn : l.Nodup)
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.nodup_cons, List.map_cons, List.mem_map, not_exists, not_and] at hn ⊢
    refine ⟨fun x hx h => ?_, ih hn.2 (fun x hx y hy =>
      hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    have := hf x (List.mem_cons_of_mem _ hx) a List.mem_cons_self h
    exact hn.1 (this ▸ hx)

theorem find_of_nodup {α β : Type} [BEq β] [LawfulBEq β] {f : α → β} {l : List α}
    (hn : (l.map f).Nodup) {m : α} (hm : m ∈ l) {b : β} (hb : f m = b) :
    l.find? (fun x => f x == b) = some m := by
  cases h : l.find? (fun x => f x == b) with
  | none =>
    have := List.find?_eq_none.1 h m hm
    simp [hb] at this
  | some x =>
    have h1 := List.mem_of_find?_eq_some h
    have h2 := List.find?_some h
    rw [inj_of_nodup_map hn h1 hm (by simpa [hb] using h2)]

theorem find_perm {α β : Type} [BEq β] [LawfulBEq β] {f : α → β} {l l' : List α}
    (hn : (l.map f).Nodup) (hp : l'.Perm l) (b : β) :
    l'.find? (fun x => f x == b) = l.find? (fun x => f x == b) := by
  cases h : l.find? (fun x => f x == b) with
  | none =>
    rw [List.find?_eq_none] at h ⊢
    exact fun x hx => h x (hp.mem_iff.1 hx)
  | some x =>
    exact find_of_nodup ((hp.map f).nodup_iff.2 hn) (hp.mem_iff.2 (List.mem_of_find?_eq_some h))
      (by simpa using List.find?_some h)

theorem moveAll_cases (moves : List Move) (p : Path) :
    (∃ m ∈ moves, m.old = p ∧ moveAll moves p = m.new) ∨
      ((∀ m ∈ moves, m.old ≠ p) ∧ moveAll moves p = p) := by
  unfold moveAll
  split
  · rename_i m h
    exact Or.inl ⟨m, List.mem_of_find?_eq_some h, by simpa using List.find?_some h, rfl⟩
  · rename_i h
    exact Or.inr ⟨by simpa using h, rfl⟩

theorem moveAll_of_mem {moves : List Move} (hn : (moves.map (·.old)).Nodup) {m : Move}
    (hm : m ∈ moves) : moveAll moves m.old = m.new := by
  simp [moveAll, find_of_nodup (f := Move.old) hn hm rfl]

theorem moveAll_of_not_mem {moves : List Move} {p : Path} (h : ∀ m ∈ moves, m.old ≠ p) :
    moveAll moves p = p := by
  rcases moveAll_cases moves p with ⟨m, hm, ho, _⟩ | ⟨_, h'⟩
  · exact absurd ho (h m hm)
  · exact h'

theorem applies_moves_as_a_set : MovesApplyAsASet moveAll :=
  fun _ hn => ⟨fun _ hx => moveAll_of_mem hn hx, fun _ hp => moveAll_of_not_mem hp⟩

theorem follow_eq_some {c : Change} {p q : Path} :
    c.follow p = some q ↔ c.move p = q ∧ q ∈ c.after ∧
      ((∀ m ∈ c.moves, m.old ≠ p) → ∀ m ∈ c.moves, m.new ≠ p) := by
  unfold Change.follow Change.move moveAll
  cases h : c.moves.find? (fun m => m.old == p) with
  | none =>
    have h' : ∀ m ∈ c.moves, m.old ≠ p := by simpa using h
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true,
      List.contains_iff_mem, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      exact ⟨rfl, h1, fun _ => h2⟩
    · rintro ⟨rfl, h1, h2⟩
      exact ⟨⟨h1, h2 h'⟩, rfl⟩
  | some m =>
    have h1 := List.mem_of_find?_eq_some h
    have h2 : m.old = p := by simpa using List.find?_some h
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, List.contains_iff_mem]
    constructor
    · rintro ⟨h3, rfl⟩
      exact ⟨rfl, h3, fun h4 => absurd h2 (h4 m h1)⟩
    · rintro ⟨rfl, h3, _⟩
      exact ⟨h3, rfl⟩

theorem follow_move {c : Change} {p q : Path} (h : c.follow p = some q) : c.move p = q :=
  (follow_eq_some.1 h).1

theorem follow_mem {c : Change} {p q : Path} (h : c.follow p = some q) : q ∈ c.after :=
  (follow_eq_some.1 h).2.1

theorem follow_ne_none {c : Change} {p : Path} (h : c.follow p ≠ none) :
    c.follow p = some (c.move p) := by
  cases hf : c.follow p with
  | none => exact absurd hf h
  | some q => rw [follow_move hf]

theorem follows_file : FollowsTheFile Change.follow := by
  intro c hn
  refine ⟨fun x hx => ?_, fun p hp => ?_⟩
  · have hm : c.move x.old = x.new := moveAll_of_mem hn hx
    split
    · rename_i ha
      exact follow_eq_some.2 ⟨hm, ha, fun h => absurd rfl (h x hx)⟩
    · rename_i ha
      refine Option.eq_none_iff_forall_ne_some.2 fun q hq => ha ?_
      rw [← hm, follow_move hq]
      exact follow_mem hq
  · have hm : c.move p = p := moveAll_of_not_mem hp
    split
    · rename_i ha
      exact follow_eq_some.2 ⟨hm, ha.1, fun _ => ha.2⟩
    · rename_i ha
      refine Option.eq_none_iff_forall_ne_some.2 fun q hq => ha ?_
      have hq' := follow_eq_some.1 hq
      rw [hm] at hq'
      exact ⟨hq'.1 ▸ hq'.2.1, hq'.2.2 hp⟩

theorem mem_ancestors {p q : Path} :
    q ∈ ancestors p ↔ ∃ k, 0 < k ∧ k < p.length ∧ q = p.take k := by
  simp only [ancestors, List.mem_filterMap, List.mem_range, beq_iff_eq,
    Option.ite_none_left_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨k, h1, h2, rfl⟩
    exact ⟨k, by omega, h1, rfl⟩
  · rintro ⟨k, h1, h2, rfl⟩
    exact ⟨k, h2, by omega, rfl⟩

theorem renamedFolder_eq_some {v : Volume} {c : Change} {u new : Path}
    (h : renamedFolder v c u = some new) :
    ∃ g ∈ c.folders, pick v c.knownFolders u = some g.old ∧ new = g.new := by
  simp only [renamedFolder, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨g, hg, m, hm, rfl⟩ := h
  refine ⟨m, List.mem_of_find?_eq_some hm, ?_, rfl⟩
  have : m.old = g := by simpa using List.find?_some hm
  rw [this, hg]

theorem renamedFolder_eq_none {v : Volume} {c : Change} {u : Path}
    (h : renamedFolder v c u = none) :
    ∀ g ∈ c.folders, pick v c.knownFolders u ≠ some g.old := by
  intro g hg hp
  simp only [renamedFolder, hp, Option.bind_some, Option.map_eq_none_iff, List.find?_eq_none,
    beq_iff_eq] at h
  exact h g hg rfl

theorem carryFrom_cases (v : Volume) (c : Change) (w : Path) (n : Nat) :
    (carryFrom v c w n = w ∧ ∀ j, 0 < j → j ≤ n → ∀ g ∈ c.folders,
      pick v c.knownFolders (w.take j) ≠ some g.old) ∨
    ∃ g ∈ c.folders, ∃ k, 0 < k ∧ k ≤ n ∧ pick v c.knownFolders (w.take k) = some g.old ∧
      (∀ j, k < j → j ≤ n → ∀ h ∈ c.folders, pick v c.knownFolders (w.take j) ≠ some h.old) ∧
      carryFrom v c w n = g.new ++ w.drop k := by
  induction n with
  | zero => exact Or.inl ⟨rfl, fun j h1 h2 => by omega⟩
  | succ n ih =>
    unfold carryFrom
    cases h : renamedFolder v c (w.take (n + 1)) with
    | some new =>
      obtain ⟨g, hg, hp, rfl⟩ := renamedFolder_eq_some h
      exact Or.inr ⟨g, hg, n + 1, by omega, by omega, hp, fun j h1 h2 => by omega, rfl⟩
    | none =>
      have hn := renamedFolder_eq_none h
      rcases ih with ⟨h1, h2⟩ | ⟨g, hg, k, h1, h2, h3, h4, h5⟩
      · refine Or.inl ⟨h1, fun j hj hj' => ?_⟩
        by_cases hjn : j = n + 1
        · exact hjn ▸ hn
        · exact h2 j hj (by omega)
      · refine Or.inr ⟨g, hg, k, h1, by omega, h3, fun j hj hj' => ?_, h5⟩
        by_cases hjn : j = n + 1
        · exact hjn ▸ hn
        · exact h4 j hj (by omega)

theorem carry_here (v : Volume) (c : Change) (w : Path) :
    carry v c (here w) = here (carryFrom v c w w.length) := by
  simp [carry, here]

theorem carry_above {v : Volume} {c : Change} {l : Location} (h : l.above ≠ 0) :
    carry v c l = l := by
  simp [carry, h]

theorem carry_above_eq (v : Volume) (c : Change) (l : Location) : (carry v c l).above = l.above := by
  by_cases h : l.above = 0
  · simp [carry, h, here]
  · rw [carry_above h]

theorem carry_cases (v : Volume) (c : Change) (w : Path) :
    (carry v c (here w) = here w ∧ ∀ j, 0 < j → j ≤ w.length → ∀ g ∈ c.folders,
      pick v c.knownFolders (w.take j) ≠ some g.old) ∨
    ∃ g ∈ c.folders, ∃ k, 0 < k ∧ k ≤ w.length ∧ pick v c.knownFolders (w.take k) = some g.old ∧
      (∀ j, k < j → j ≤ w.length → ∀ h ∈ c.folders,
        pick v c.knownFolders (w.take j) ≠ some h.old) ∧
      carry v c (here w) = here (g.new ++ w.drop k) := by
  rw [carry_here]
  rcases carryFrom_cases v c w w.length with ⟨h1, h2⟩ | ⟨g, hg, k, h1, h2, h3, h4, h5⟩
  · exact Or.inl ⟨by rw [h1], h2⟩
  · exact Or.inr ⟨g, hg, k, h1, h2, h3, h4, by rw [h5]⟩

theorem carry_of_not_under {v : Volume} {c : Change} {w : Path}
    (h : ∀ g ∈ c.folders, under v g.old w = false) : carry v c (here w) = here w := by
  rcases carry_cases v c w with ⟨h1, _⟩ | ⟨g, hg, k, _, _, hp, _, _⟩
  · exact h1
  · have := under_of_key_take (pick_key hp)
    simp [h g hg] at this

theorem carries_by_deepest_folder : CarriedByDeepestRenamedFolder carry := by
  intro v c hn
  refine ⟨fun l hl => carry_above hl, fun w g hg n hn0 hnw hp hlast => ?_, fun w hw => ?_⟩
  · rcases carry_cases v c w with ⟨_, h2⟩ | ⟨g', hg', k, h1, h2, h3, h4, h5⟩
    · exact absurd hp (h2 n hn0 hnw g hg)
    · have hkn : k = n := by
        rcases Nat.lt_trichotomy k n with h | h | h
        · exact absurd hp (h4 n h hnw g hg)
        · exact h
        · exact absurd h3 (hlast k h h2 g' hg')
      subst hkn
      rw [hp] at h3
      rw [h5, inj_of_nodup_map hn hg hg' (Option.some.inj h3)]
  · rcases carry_cases v c w with ⟨h1, _⟩ | ⟨g, hg, k, h1, h2, h3, _, _⟩
    · exact h1
    · exact absurd h3 (hw k h1 h2 g hg)

theorem move_reverse_cases (c : Change) (q : Path) :
    (∃ m ∈ c.moves, m.new = q ∧ c.reverse.move q = m.old) ∨
      ((∀ m ∈ c.moves, m.new ≠ q) ∧ c.reverse.move q = q) := by
  rcases moveAll_cases (reverseMoves c.moves) q with ⟨m, hm, ho, hq⟩ | ⟨h, hq⟩
  · simp only [reverseMoves, List.mem_map] at hm
    obtain ⟨m', hm', rfl⟩ := hm
    exact Or.inl ⟨m', hm', ho, hq⟩
  · refine Or.inr ⟨fun m hm => h ⟨m.new, m.old⟩ ?_, hq⟩
    exact List.mem_map.2 ⟨m, hm, rfl⟩

section

variable {v : Volume} {c : Change}

theorem RenameOk.move_old (ok : RenameOk v c) {m : Move} (hm : m ∈ c.moves) :
    c.move m.old = m.new := moveAll_of_mem ok.oldsNodup hm

theorem RenameOk.move_inj (ok : RenameOk v c) {p q : Path} (hp : p ∈ c.before) (hq : q ∈ c.before)
    (h : c.move p = c.move q) : p = q :=
  inj_of_nodup_map (ok.afterIsMoved.nodup_iff.1 ok.afterNodup) hp hq h

theorem RenameOk.move_mem (ok : RenameOk v c) {p : Path} (hp : p ∈ c.before) :
    c.move p ∈ c.after := ok.afterIsMoved.mem_iff.2 (List.mem_map_of_mem hp)

theorem RenameOk.of_mem_after (ok : RenameOk v c) {q : Path} (hq : q ∈ c.after) :
    ∃ p ∈ c.before, c.move p = q := List.mem_map.1 (ok.afterIsMoved.mem_iff.1 hq)

theorem RenameOk.news_inj (ok : RenameOk v c) {m m' : Move} (hm : m ∈ c.moves) (hm' : m' ∈ c.moves)
    (h : m.new = m'.new) : m = m' := by
  refine inj_of_nodup_map ok.oldsNodup hm hm'
    (ok.move_inj (ok.oldsExist m hm) (ok.oldsExist m' hm') ?_)
  rw [ok.move_old hm, ok.move_old hm', h]

theorem RenameOk.moved_or_kept (ok : RenameOk v c) {p : Path} (hp : p ∈ c.before) :
    (∃ m ∈ c.moves, m.old = p ∧ m.new = c.move p) ∨
      (c.move p = p ∧ (∀ m ∈ c.moves, m.old ≠ p) ∧ ∀ m ∈ c.moves, m.new ≠ p) := by
  rcases moveAll_cases c.moves p with ⟨m, hm, ho, hn⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨m, hm, ho, hn.symm⟩
  · refine Or.inr ⟨h2, h1, fun m hm hn => h1 m hm (ok.move_inj (ok.oldsExist m hm) hp ?_)⟩
    rw [ok.move_old hm, hn]
    exact h2.symm

theorem RenameOk.follow_eq (ok : RenameOk v c) {p : Path} (hp : p ∈ c.before) :
    c.follow p = some (c.move p) := by
  refine follow_eq_some.2 ⟨rfl, ok.move_mem hp, fun h => ?_⟩
  rcases ok.moved_or_kept hp with ⟨m, hm, ho, _⟩ | ⟨_, _, h3⟩
  · exact absurd ho (h m hm)
  · exact h3

theorem RenameOk.reverse_move (ok : RenameOk v c) {p : Path} (hp : p ∈ c.before) :
    c.reverse.move (c.move p) = p := by
  rcases ok.moved_or_kept hp with ⟨m, hm, ho, hn⟩ | ⟨h1, _, h3⟩
  · rcases move_reverse_cases c (c.move p) with ⟨m', hm', hn', ho'⟩ | ⟨h, _⟩
    · rw [ho', ok.news_inj hm' hm (hn'.trans hn.symm), ho]
    · exact absurd hn (h m hm)
  · rw [h1]
    rcases move_reverse_cases c p with ⟨m', hm', hn', _⟩ | ⟨_, h⟩
    · exact absurd hn' (h3 m' hm')
    · exact h

theorem RenameOk.reverse_follow (ok : RenameOk v c) {p : Path} (hp : p ∈ c.before) :
    c.reverse.follow (c.move p) = some p := by
  refine follow_eq_some.2 ⟨ok.reverse_move hp, hp, fun h m hm => ?_⟩
  simp only [Change.reverse, reverseMoves, List.mem_map] at h hm
  obtain ⟨m', hm', rfl⟩ := hm
  rcases ok.moved_or_kept hp with ⟨m, hm, _, hn⟩ | ⟨h1, h2, _⟩
  · exact absurd hn (h _ ⟨m, hm, rfl⟩)
  · rw [h1]
    exact h2 m' hm'

theorem RenameOk.wellFormed (ok : RenameOk v c) : WellFormed c where
  beforePaths := ok.beforePaths
  afterPaths := ok.afterPaths
  movePaths m hm := ⟨ok.beforePaths _ (ok.oldsExist m hm),
    ok.afterPaths _ (ok.move_old hm ▸ ok.move_mem (ok.oldsExist m hm))⟩
  folderPaths := ok.folderPaths

end

theorem WellFormed.reverse {c : Change} (wf : WellFormed c) : WellFormed c.reverse where
  beforePaths := wf.afterPaths
  afterPaths := wf.beforePaths
  movePaths m hm := by
    simp only [Change.reverse, reverseMoves, List.mem_map] at hm
    obtain ⟨m', hm', rfl⟩ := hm
    exact (wf.movePaths m' hm').symm
  folderPaths m hm := by
    simp only [Change.reverse, reverseMoves, List.mem_map] at hm
    obtain ⟨m', hm', rfl⟩ := hm
    exact (wf.folderPaths m' hm').symm

theorem mem_reverse_folders {c : Change} {g : Move} :
    g ∈ c.reverse.folders ↔ ⟨g.new, g.old⟩ ∈ c.folders := by
  simp only [Change.reverse, reverseMoves, List.mem_map]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact hm
  · exact fun h => ⟨_, h, rfl⟩

end AnthologyLinks
