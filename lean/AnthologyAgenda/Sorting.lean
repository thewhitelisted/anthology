import AnthologyAgenda.Model

namespace AnthologyAgenda

open Anthology

theorem lexLt_cons (a b : Int) (as bs : List Int) :
    lexLt (a :: as) (b :: bs) = (a < b || (a == b && lexLt as bs)) := rfl

theorem lexLt_irrefl (a : List Int) : lexLt a a = false := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [lexLt_cons, ih]

theorem lexLt_asymm {a b : List Int} (h : lexLt a b = true) : lexLt b a = false := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [lexLt]
  | cons x xs ih =>
    cases b with
    | nil => simp [lexLt] at h
    | cons y ys =>
      rw [lexLt_cons] at h ⊢
      by_cases h1 : x < y
      · have h2 : ¬ y < x := by omega
        have h3 : (y == x) = false := by simp; omega
        simp [h2, h3]
      · simp [h1] at h
        obtain ⟨rfl, h⟩ := h
        simp [ih h]

theorem lexLt_trans {a b c : List Int} (hab : lexLt a b = true) (hbc : lexLt b c = true) :
    lexLt a c = true := by
  induction a generalizing b c with
  | nil => cases b <;> cases c <;> simp_all [lexLt]
  | cons x xs ih =>
    cases b with
    | nil => simp [lexLt] at hab
    | cons y ys =>
      cases c with
      | nil => simp [lexLt] at hbc
      | cons z zs =>
        simp only [lexLt_cons, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
          beq_iff_eq] at *
        rcases hab with h1 | ⟨rfl, h1⟩ <;> rcases hbc with h2 | ⟨rfl, h2⟩
        · exact Or.inl (by omega)
        · exact Or.inl h1
        · exact Or.inl h2
        · exact Or.inr ⟨rfl, ih h1 h2⟩

theorem lexLt_total {a b : List Int} (hne : a ≠ b) (h : lexLt a b = false) : lexLt b a = true := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [lexLt]
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      rw [lexLt_cons] at h ⊢
      by_cases h1 : y < x
      · simp [h1]
      · by_cases h2 : x = y
        · subst h2
          have hne' : xs ≠ ys := fun e => hne (e ▸ rfl)
          simp at h
          simp [ih hne' h]
        · have : x < y := by omega
          simp [this] at h

theorem lexLt_append_same (p a b : List Int) : lexLt (p ++ a) (p ++ b) = lexLt a b := by
  induction p with
  | nil => rfl
  | cons x xs ih => simp [lexLt_cons, ih]

def KeyLt (key : Task → List Int) (a b : Task) : Prop := lexLt (key a) (key b) = true

theorem mem_insertBy_sub {key : Task → List Int} {t x : Task} {l : List Task}
    (h : x ∈ insertBy key t l) : x = t ∨ x ∈ l := by
  induction l with
  | nil => simp_all [insertBy]
  | cons y ys ih =>
    simp only [insertBy] at h
    split at h
    · simp_all
    · split at h
      · simp only [List.mem_cons] at h
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · simp only [List.mem_cons] at h
        rcases h with h | h
        · exact Or.inr (h ▸ List.mem_cons_self)
        · rcases ih h with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)

theorem insertBy_sorted {key : Task → List Int} (t : Task) {l : List Task}
    (hs : l.Pairwise (KeyLt key)) : (insertBy key t l).Pairwise (KeyLt key) := by
  induction l with
  | nil => simp [insertBy]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hs
    simp only [insertBy]
    split
    · rename_i hlt
      refine List.Pairwise.cons ?_ (List.Pairwise.cons hs.1 hs.2)
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hlt
      · exact lexLt_trans hlt (hs.1 z hz)
    · split
      · rename_i _ heq
        have heq : key t = key y := by simpa using heq
        refine List.Pairwise.cons ?_ hs.2
        intro z hz
        unfold KeyLt
        rw [heq]
        exact hs.1 z hz
      · rename_i hlt hne
        have hne : key t ≠ key y := by simpa using hne
        have hgt : KeyLt key y t := lexLt_total hne (by simpa using hlt)
        refine List.Pairwise.cons ?_ (ih hs.2)
        intro z hz
        rcases mem_insertBy_sub hz with rfl | hz
        · exact hgt
        · exact hs.1 z hz

theorem insertBy_perm {key : Task → List Int} {t : Task} {l : List Task}
    (h : ∀ y ∈ l, key y ≠ key t) : (insertBy key t l).Perm (t :: l) := by
  induction l with
  | nil => simp [insertBy]
  | cons y ys ih =>
    simp only [insertBy]
    split
    · exact List.Perm.refl _
    · split
      · rename_i _ heq
        have heq : key t = key y := by simpa using heq
        exact absurd heq.symm (h y List.mem_cons_self)
      · have := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
        exact (List.Perm.cons y this).trans (List.Perm.swap t y ys)

theorem mem_insertBy {key : Task → List Int} {t x : Task} {l : List Task}
    (h : ∀ y ∈ l, key y ≠ key t) : x ∈ insertBy key t l ↔ x = t ∨ x ∈ l := by
  rw [(insertBy_perm h).mem_iff, List.mem_cons]

theorem sortBy_sorted (key : Task → List Int) (l : List Task) :
    (sortBy key l).Pairwise (KeyLt key) := by
  induction l with
  | nil => simp [sortBy]
  | cons y ys ih =>
    show (insertBy key y (sortBy key ys)).Pairwise (KeyLt key)
    exact insertBy_sorted y ih

theorem sortBy_perm {key : Task → List Int} {l : List Task}
    (h : l.Pairwise (fun a b => key a ≠ key b)) : (sortBy key l).Perm l := by
  induction l with
  | nil => simp [sortBy]
  | cons y ys ih =>
    rw [List.pairwise_cons] at h
    have hp := ih h.2
    show (insertBy key y (sortBy key ys)).Perm (y :: ys)
    refine (insertBy_perm ?_).trans (List.Perm.cons y hp)
    intro z hz
    exact fun e => h.1 z (hp.mem_iff.mp hz) e.symm

theorem eq_of_sorted_mem {key : Task → List Int} {xs ys : List Task}
    (hx : xs.Pairwise (KeyLt key)) (hy : ys.Pairwise (KeyLt key))
    (hm : ∀ z, z ∈ xs ↔ z ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs => exact absurd ((hm b).mpr List.mem_cons_self) (by simp)
  | cons a as ih =>
    cases ys with
    | nil => exact absurd ((hm a).mp List.mem_cons_self) (by simp)
    | cons b bs =>
      rw [List.pairwise_cons] at hx hy
      have hab : a = b := by
        rcases List.mem_cons.mp ((hm a).mp List.mem_cons_self) with h | h
        · exact h
        rcases List.mem_cons.mp ((hm b).mpr List.mem_cons_self) with h' | h'
        · exact h'.symm
        have h1 := hy.1 a h
        have h2 := hx.1 b h'
        unfold KeyLt at h1 h2
        rw [lexLt_asymm h1] at h2
        cases h2
      subst hab
      congr 1
      refine ih hx.2 hy.2 (fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
      · rcases List.mem_cons.mp ((hm z).mp (List.mem_cons_of_mem _ hz)) with h | h
        · subst h
          have := hx.1 _ hz
          unfold KeyLt at this
          rw [lexLt_irrefl] at this
          cases this
        · exact h
      · rcases List.mem_cons.mp ((hm z).mpr (List.mem_cons_of_mem _ hz)) with h | h
        · subst h
          have := hy.1 _ hz
          unfold KeyLt at this
          rw [lexLt_irrefl] at this
          cases this
        · exact h

theorem mem_eraseLoc {l : Loc} {xs : List Task} {x : Task} :
    x ∈ eraseLoc l xs ↔ x ∈ xs ∧ x.loc ≠ l := by
  simp [eraseLoc]

theorem eraseLoc_sorted {key : Task → List Int} (l : Loc) {xs : List Task}
    (h : xs.Pairwise (KeyLt key)) : (eraseLoc l xs).Pairwise (KeyLt key) :=
  h.filter _

def LocSuffix (key : Task → List Int) : Prop := ∀ a b, key a = key b → a.loc = b.loc

theorem locSuffix_of {key : Task → List Int} (pre : Task → List Int) (n : Nat)
    (hk : ∀ t, key t = pre t ++ locKey t.loc) (hn : ∀ t, (pre t).length = n) : LocSuffix key := by
  intro a b h
  rw [hk a, hk b] at h
  have := (List.append_inj h (by rw [hn, hn])).2
  simp only [locKey, List.cons.injEq, Int.ofNat_inj, and_true] at this
  rcases a with ⟨⟨p1, o1⟩⟩
  rcases b with ⟨⟨p2, o2⟩⟩
  simp_all

theorem overdueKey_loc : LocSuffix overdueKey :=
  locSuffix_of (fun t => dateKey (t.due.getD noDate) ++ rankKey t) 4
    (fun t => by simp [overdueKey]) (fun t => by simp [dateKey, rankKey])

theorem todayFullKey_loc : LocSuffix todayFullKey :=
  locSuffix_of (fun t => rankKey t ++ dateKey (t.placement.getD noDate)) 4
    (fun t => by simp [todayFullKey]) (fun t => by simp [dateKey, rankKey])

theorem todayRankKey_loc : LocSuffix todayRankKey :=
  locSuffix_of (fun t => dateKey (t.placement.getD noDate)) 3
    (fun t => rfl) (fun t => by simp [dateKey])

theorem upcomingKey_loc : LocSuffix upcomingKey :=
  locSuffix_of (fun t => dateKey (t.placement.getD noDate) ++ rankKey t) 4
    (fun t => by simp [upcomingKey]) (fun t => by simp [dateKey, rankKey])

theorem inboxKey_loc : LocSuffix inboxKey :=
  locSuffix_of rankKey 1 (fun t => rfl) (fun t => by simp [rankKey])

theorem dueAuxKey_loc : LocSuffix dueAuxKey :=
  locSuffix_of (fun t => dateKey (t.due.getD noDate)) 3 (fun t => rfl) (fun t => by simp [dateKey])

theorem cfgUpcomingKey_loc (cfg : Config) : LocSuffix cfg.upcomingKey := by
  unfold Config.upcomingKey
  split
  · exact upcomingKey_loc
  · exact locSuffix_of (fun t => rankKey t ++ dateKey (t.placement.getD noDate)) 4
      (fun t => by simp) (fun t => by simp [dateKey, rankKey])

theorem pairwise_loc_of_nodupLocs {l : List Task} (h : nodupLocs l = true) :
    l.Pairwise (fun a b => a.loc ≠ b.loc) := by
  unfold nodupLocs at h
  have := of_decide_eq_true h
  exact List.pairwise_map.mp this

theorem nodupLocs_of_pairwise {l : List Task} (h : l.Pairwise (fun a b => a.loc ≠ b.loc)) :
    nodupLocs l = true := by
  unfold nodupLocs
  exact decide_eq_true (List.pairwise_map.mpr h)

theorem keys_distinct {key : Task → List Int} (hk : LocSuffix key) {l : List Task}
    (h : l.Pairwise (fun a b => a.loc ≠ b.loc)) : l.Pairwise (fun a b => key a ≠ key b) :=
  h.imp (fun hne e => hne (hk _ _ e))

theorem nodup_of_locs {l : List Task} (h : l.Pairwise (fun a b => a.loc ≠ b.loc)) : l.Nodup :=
  h.imp (fun hne e => hne (congrArg Task.loc e))

end AnthologyAgenda
