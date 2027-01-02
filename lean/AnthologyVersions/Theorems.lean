import AnthologyVersions.Consequences

namespace AnthologyVersions

theorem joins_iff (c : Config) (a b : Version) :
    joinsWith .correct c a b = true ↔ Together c a b := by
  simp [joinsWith, Policy.correct, Together, and_assoc]

theorem sessions_cons (c : Config) (v : Version) (vs : List Version) :
    sessionsWith .correct c (v :: vs) =
      match sessionsWith .correct c vs with
      | [] => [⟨[v], vs.head?⟩]
      | s :: rest =>
        if s.versions.head?.any (joinsWith .correct c v) then
          ⟨v :: s.versions, s.baseline⟩ :: rest
        else ⟨[v], vs.head?⟩ :: s :: rest := rfl

theorem sessions_nil_iff {c : Config} {vs : List Version} :
    sessionsWith .correct c vs = [] ↔ vs = [] := by
  cases vs with
  | nil => simp [sessionsWith]
  | cons v vs =>
    rw [sessions_cons]
    split
    · simp
    · split <;> simp

theorem only_newest_changes : OnlyNewestChanges .correct := by
  intro c v vs
  rw [sessions_cons]
  split
  · rename_i h
    rw [h]
    exact .inl rfl
  · rename_i s rest h
    split
    · exact .inr ⟨s, rest, h, rfl⟩
    · rw [h]
      exact .inl rfl

theorem nothing_lost : NothingLost .correct := by
  intro c vs
  induction vs with
  | nil => simp [sessionsWith, listed]
  | cons v vs ih =>
    rcases only_newest_changes c v vs with h | ⟨s, rest, h1, h2⟩
    · rw [h]
      refine ⟨by simpa [listed] using ih.1, fun s hs => ?_⟩
      simp at hs
      rcases hs with rfl | hs
      · simp
      · exact ih.2 s hs
    · rw [h2]
      rw [h1] at ih
      refine ⟨by simpa [listed] using ih.1, fun q hq => ?_⟩
      simp at hq
      rcases hq with rfl | hq
      · simp
      · exact ih.2 q (by simp [hq])

theorem sessions_head {c : Config} {vs : List Version} {s : Session} {rest : List Session}
    (h : sessionsWith .correct c vs = s :: rest) : s.versions.head? = vs.head? := by
  have hn := nothing_lost c vs
  rw [h] at hn
  have h1 := hn.2 s (by simp)
  rw [← hn.1]
  cases hv : s.versions with
  | nil => exact absurd hv h1
  | cons a l => simp [listed, hv]

def Grouped (c : Config) : List (List Version) → Prop
  | [] => True
  | g :: gs => (∀ l a b r, g = l ++ a :: b :: r → Together c a b) ∧
    (∀ a b, g.getLast? = some a → (gs.head?.bind List.head?) = some b → ¬ Together c a b) ∧
    Grouped c gs

theorem grouped_iff {c : Config} {gs : List (List Version)} :
    Grouped c gs ↔ Inside c gs ∧ Apart c gs := by
  induction gs with
  | nil => simp [Grouped, Inside, Apart]
  | cons g gs ih =>
    rw [Grouped, ih]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨fun q hq => ?_, fun l q h r a b e ha hb => ?_⟩
      · simp at hq
        rcases hq with rfl | hq
        · exact h1
        · exact h3 q hq
      · cases l with
        | nil =>
          simp at e
          obtain ⟨rfl, rfl⟩ := e
          exact h2 a b ha (by simpa using hb)
        | cons k l =>
          simp at e
          exact h4 l q h r a b e.2 ha hb
    · rintro ⟨h1, h2⟩
      refine ⟨h1 g (by simp), fun a b ha hb => ?_, fun q hq => h1 q (by simp [hq]),
        fun l q h r a b e ha hb => h2 (g :: l) q h r a b (by simp [e]) ha hb⟩
      cases gs with
      | nil => simp at hb
      | cons h r => exact h2 [] g h r a b rfl ha (by simpa using hb)

theorem grouped_single (c : Config) (v : Version) (gs : List (List Version)) :
    Grouped c ([v] :: gs) ↔
      (∀ b, (gs.head?.bind List.head?) = some b → ¬ Together c v b) ∧ Grouped c gs := by
  rw [Grouped]
  constructor
  · rintro ⟨-, h2, h3⟩
    exact ⟨fun b => h2 v b rfl, h3⟩
  · rintro ⟨h2, h3⟩
    refine ⟨fun l a b r h => ?_, fun a b ha => ?_, h3⟩
    · have := congrArg List.length h
      simp at this
      omega
    · simp at ha
      exact ha ▸ h2 b

theorem grouped_extend (c : Config) (v w : Version) (g : List Version) (gs : List (List Version)) :
    Grouped c ((v :: w :: g) :: gs) ↔ Together c v w ∧ Grouped c ((w :: g) :: gs) := by
  rw [Grouped, Grouped]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1 [] v w g rfl, fun l a b r h => h1 (v :: l) a b r (by simp [h]),
      fun a b ha => h2 a b (by simpa using ha), h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨fun l a b r h => ?_, fun a b ha => h2 a b (by simpa using ha), h3⟩
    cases l with
    | nil =>
      simp at h
      exact h.1 ▸ h.2.1 ▸ h0
    | cons k l =>
      simp at h
      exact h1 l a b r h.2

def groupsOf (c : Config) (vs : List Version) : List (List Version) :=
  (sessionsWith .correct c vs).map Session.versions

theorem groups_grouped (c : Config) (vs : List Version) : Grouped c (groupsOf c vs) := by
  induction vs with
  | nil => simp [groupsOf, sessionsWith, Grouped]
  | cons v vs ih =>
    rw [groupsOf, sessions_cons]
    have hn := nothing_lost c vs
    unfold groupsOf at ih
    split
    · simp [Grouped]
      intro l a b r h
      have := congrArg List.length h
      simp at this
      omega
    · rename_i s rest h
      rw [h] at ih hn
      obtain ⟨sv, sb⟩ := s
      cases sv with
      | nil => exact absurd rfl (hn.2 ⟨[], sb⟩ (by simp))
      | cons w g =>
        split
        · rename_i hj
          simp [joins_iff] at hj
          simp only [List.map_cons]
          exact (grouped_extend c v w g _).2 ⟨hj, ih⟩
        · rename_i hj
          simp [joins_iff] at hj
          simp only [List.map_cons]
          refine (grouped_single c v _).2 ⟨fun b hb => ?_, ih⟩
          simp at hb
          exact hb ▸ hj

theorem sessions_hold_together : SessionsHoldTogether .correct := fun c vs =>
  (grouped_iff.1 (groups_grouped c vs)).1

theorem sessions_are_maximal : SessionsAreMaximal .correct := fun c vs =>
  (grouped_iff.1 (groups_grouped c vs)).2

theorem grouped_unique {c : Config} : ∀ {gs hs : List (List Version)}, gs.flatten = hs.flatten →
    (∀ g ∈ gs, g ≠ []) → (∀ g ∈ hs, g ≠ []) → Grouped c gs → Grouped c hs → gs = hs := by
  intro gs hs hf ng nh hg hh
  generalize hv : gs.flatten = vs at hf
  induction vs generalizing gs hs with
  | nil =>
    cases gs with
    | cons g gs => simp [ng g (by simp)] at hv
    | nil =>
      cases hs with
      | nil => rfl
      | cons h hs => simp [nh h (by simp)] at hf
  | cons v vs ih =>
    cases gs with
    | nil => simp at hv
    | cons g gs =>
    cases hs with
    | nil => simp at hf
    | cons h hs =>
    cases g with
    | nil => exact absurd rfl (ng [] (by simp))
    | cons a g =>
    cases h with
    | nil => exact absurd rfl (nh [] (by simp))
    | cons b h =>
    simp at hv hf
    obtain ⟨rfl, hv⟩ := hv
    obtain ⟨rfl, hf⟩ := hf
    have headOf : ∀ (qs : List (List Version)) (u : Version) (us : List Version),
        (∀ q ∈ qs, q ≠ []) → qs.flatten = u :: us → qs.head?.bind List.head? = some u := by
      intro qs u us hq he
      cases qs with
      | nil => simp at he
      | cons q qs =>
        cases q with
        | nil => exact absurd rfl (hq [] (by simp))
        | cons w q =>
          simp at he
          simp [he.1]
    have ngs : ∀ q ∈ gs, q ≠ [] := fun q hq => ng q (by simp [hq])
    have nhs : ∀ q ∈ hs, q ≠ [] := fun q hq => nh q (by simp [hq])
    cases g with
    | nil =>
      cases h with
      | nil =>
        rw [grouped_single] at hg hh
        simp at hv hf
        rw [ih ngs nhs hg.2 hh.2 hv hf]
      | cons w h =>
        rw [grouped_single] at hg
        rw [grouped_extend] at hh
        simp at hv hf
        exact absurd hh.1 (hg.1 w (headOf gs w _ ngs (by rw [hv, hf])))
    | cons w g =>
      cases h with
      | nil =>
        rw [grouped_single] at hh
        rw [grouped_extend] at hg
        simp at hv hf
        exact absurd hg.1 (hh.1 w (headOf hs w _ nhs (by rw [← hf, ← hv])))
      | cons u h =>
        rw [grouped_extend] at hg hh
        have := ih (gs := (w :: g) :: gs) (hs := (u :: h) :: hs)
          (fun q hq => by
            simp at hq
            rcases hq with rfl | hq
            · simp
            · exact ngs q hq)
          (fun q hq => by
            simp at hq
            rcases hq with rfl | hq
            · simp
            · exact nhs q hq) hg.2 hh.2 (by simpa using hv) (by simpa using hf)
        simp at this
        simp [this]

theorem only_grouping : OnlyGrouping .correct := by
  intro c vs gs hf hn hi ha
  have h := nothing_lost c vs
  refine grouped_unique (c := c) ?_ ?_ hn (groups_grouped c vs) (grouped_iff.2 ⟨hi, ha⟩)
  · rw [hf]
    simpa [listed, List.flatMap_def] using h.1
  · intro g hg
    simp at hg
    obtain ⟨s, hs, rfl⟩ := hg
    exact h.2 s hs

theorem one_day_of_inside {c : Config} : ∀ {g : List Version},
    (∀ l a b r, g = l ++ a :: b :: r → Together c a b) → ∀ a ∈ g, ∀ b ∈ g, a.day = b.day := by
  intro g
  induction g with
  | nil => simp
  | cons v g ih =>
    intro h
    have h1 := ih (fun l a b r e => h (v :: l) a b r (by simp [e]))
    have h2 : ∀ b ∈ g, v.day = b.day := by
      cases g with
      | nil => simp
      | cons w g => exact fun b hb => (h [] v w g rfl).2.2.1.trans (h1 w (by simp) b hb)
    intro a ha b hb
    simp at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact h2 b hb
    · exact (h2 a ha).symm
    · exact h1 a ha b hb

theorem one_day : OneDay .correct := by
  intro c vs s hs
  exact one_day_of_inside (sessions_hold_together c vs s.versions (List.mem_map_of_mem hs))

theorem baseline_head {c : Config} (vs : List Version) : ∀ (l : List Session) (s : Session) (r : List Session),
    sessionsWith .correct c vs = l ++ s :: r → s.baseline = (listed r).head? := by
  induction vs with
  | nil => intro l s r h; simp [sessionsWith] at h
  | cons v vs ih =>
    intro l s r h
    rcases only_newest_changes c v vs with h1 | ⟨q, rest, h1, h2⟩
    · rw [h1] at h
      cases l with
      | nil =>
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        rw [(nothing_lost c vs).1]
      | cons k l =>
        simp at h
        exact ih l s r h.2
    · rw [h2] at h
      cases l with
      | nil =>
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        exact ih [] q rest (by simp [h1])
      | cons k l =>
        simp at h
        exact ih (q :: l) s r (by simp [h1, h.2])

theorem baseline_is_version_before : BaselineIsVersionBefore .correct := by
  intro c vs l s r h
  rw [baseline_head vs l s r h]
  have hn := (nothing_lost c vs).1
  have e : vs = listed (l ++ [s]) ++ listed r := by
    rw [← hn, h]
    simp [listed]
  generalize listed (l ++ [s]) = a at e
  subst e
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.head?_eq_getElem?]

theorem restore_points_shown : RestorePointsShown .correct := by
  intro c vs v hv hr
  have hn := nothing_lost c vs
  rw [← hn.1] at hv
  simp only [listed, List.mem_flatMap] at hv
  obtain ⟨s, hs, hvs⟩ := hv
  refine ⟨s, hs, ?_⟩
  have hi := sessions_hold_together c vs s.versions (List.mem_map_of_mem hs)
  obtain ⟨l, r, e⟩ := List.append_of_mem hvs
  rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
  · simp [Session.shown, e]
  · have := hi l' a v r (by simp [e])
    exact absurd (this.2.2.2.symm.trans hr) (by decide)

theorem marking_newest_keeps_sessions : MarkingNewestKeepsSessions .correct := by
  intro c v vs
  have hj : joinsWith .correct c { v with restorePoint := true } = joinsWith .correct c v := rfl
  rw [sessions_cons, sessions_cons, hj]
  split
  · exact ⟨[], _, [], rfl, rfl⟩
  · split
    · exact ⟨_, _, _, rfl, rfl⟩
    · exact ⟨[], _, _, rfl, rfl⟩

theorem older_page_keeps_sessions : OlderPageKeepsSessions .correct := by
  intro c vs older
  induction vs with
  | nil => simp [sessionsWith]
  | cons v vs ih =>
    cases vs with
    | nil => simp [sessionsWith]
    | cons w ws =>
      have s1 := sessions_cons c v (w :: ws)
      have s2 := sessions_cons c v (w :: ws ++ older)
      rw [List.cons_append, s1, s2]
      cases h1 : sessionsWith .correct c (w :: ws) with
      | nil => simp [sessions_nil_iff] at h1
      | cons s rest =>
        cases h2 : sessionsWith .correct c (w :: ws ++ older) with
        | nil => simp [sessions_nil_iff] at h2
        | cons q rest' =>
          have e1 := sessions_head h1
          have e2 := sessions_head h2
          rw [h1, h2] at ih
          simp only [e1, e2, List.head?_cons, List.cons_append]
          split
          · cases rest with
            | nil => simp
            | cons a rest =>
              simp only [List.dropLast_cons_cons, List.cons_prefix_cons] at ih ⊢
              exact ⟨by rw [ih.1], ih.2⟩
          · simp only [List.dropLast_cons_cons, List.cons_prefix_cons]
            exact ⟨trivial, ih⟩

theorem baseline_none_iff {c : Config} {vs : List Version} {l r : List Session} {s : Session}
    (h : sessionsWith .correct c vs = l ++ s :: r) : s.baseline = none ↔ r = [] := by
  rw [baseline_head vs l s r h]
  cases r with
  | nil => simp [listed]
  | cons q r =>
    have hq := (nothing_lost c vs).2 q (by simp [h])
    cases hv : q.versions with
    | nil => exact absurd hv hq
    | cons v g => simp [listed, hv]

theorem baseline_never_guessed : BaselineNeverGuessed .correct := by
  intro c vs older l versions baseline r h
  unfold pageWith at h
  obtain ⟨l', t', h1, rfl, h2⟩ := List.map_eq_append_iff.1 h
  obtain ⟨s, r', rfl, h3, rfl⟩ := List.map_eq_cons_iff.1 h2
  simp at h3
  obtain ⟨rfl, rfl⟩ := h3
  have hb := baseline_none_iff h1
  cases hs : s.baseline with
  | none =>
    have hr := hb.1 hs
    subst hr
    cases older <;> simp [baselineWith, hs, Policy.correct]
  | some v =>
    have hr : r' ≠ [] := fun e => by simp [hb.2 e] at hs
    refine ⟨by simp [baselineWith, hs, hr], by simp [baselineWith, hs, hr], ?_⟩
    intro w hw
    simp [baselineWith, hs] at hw
    subst hw
    refine ⟨s, ?_, rfl, hs⟩
    have hp := older_page_keeps_sessions c vs older
    refine hp.subset ?_
    rw [h1, List.dropLast_append_cons, List.dropLast_cons_of_ne_nil hr]
    simp

theorem restore_versions_shown : RestoreVersionsShown .correct := by
  intro c a es time day t i hi hm
  have e : t = t.take i ++ t[i] :: t.drop (i + 1) := by simp
  have hr := (restore_needs_version c a es _ _ _ e).1 hm
  exact restore_points_shown c _ ⟨i, time i, day i, true⟩ (by
    simp only [historyOf, List.mem_reverse, List.mem_filterMap]
    exact ⟨(t[i], i), by simp [List.mem_zipIdx_iff_getElem?], by simp [hr]⟩) rfl

end AnthologyVersions
