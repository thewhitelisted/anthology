import AnthologyVersions.Spec

namespace AnthologyVersions

theorem everySplit_snoc {l : List Entry} {z : Entry}
    {P : List Entry → Entry → List Entry → Prop} :
    EverySplit (l ++ [z]) P ↔ P l z [] ∧ EverySplit l fun a x m => P a x (m ++ [z]) := by
  constructor
  · exact fun h => ⟨h l z [] rfl, fun a x m e => h a x (m ++ [z]) (by simp [e])⟩
  · rintro ⟨h1, h2⟩ a x m e
    rcases List.eq_nil_or_concat m with rfl | ⟨m', w, rfl⟩
    · obtain ⟨rfl, e2⟩ := List.append_inj' e rfl
      simp at e2
      exact e2 ▸ h1
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at e
      obtain ⟨e1, e2⟩ := List.append_inj' e rfl
      simp at e2
      subst e2
      simpa using h2 a x m' e1

theorem someSplit_snoc {l : List Entry} {z : Entry}
    {P : List Entry → Entry → List Entry → Prop} :
    SomeSplit (l ++ [z]) P ↔ P l z [] ∨ SomeSplit l fun a x m => P a x (m ++ [z]) := by
  have h := everySplit_snoc (l := l) (z := z) (P := fun a x m => ¬ P a x m)
  have e : ∀ (l : List Entry) (Q : List Entry → Entry → List Entry → Prop),
      SomeSplit l Q ↔ ¬ EverySplit l fun a x m => ¬ Q a x m := by
    intro l Q
    simp [SomeSplit, EverySplit]
  rw [e, h, e, Classical.not_and_iff_not_or_not, Classical.not_not]

theorem someSplit_congr {l : List Entry} {P Q : List Entry → Entry → List Entry → Prop}
    (h : ∀ a x m, l = a ++ x :: m → (P a x m ↔ Q a x m)) : SomeSplit l P ↔ SomeSplit l Q := by
  constructor <;> rintro ⟨a, x, m, e, hp⟩
  · exact ⟨a, x, m, e, (h a x m e).1 hp⟩
  · exact ⟨a, x, m, e, (h a x m e).2 hp⟩

def lastOf (t : Nat) (l : List Entry) : Nat := l.foldl (fun _ z => z.now) t

theorem lastOf_split {t : Nat} {l a : List Entry} {x : Entry} {m : List Entry}
    (h : l = a ++ x :: m) : lastOf x.now m = lastOf t l := by
  subst h
  simp [lastOf, List.foldl_append]

theorem travel_snoc (t : Nat) (m : List Entry) (z : Entry) :
    travel t (readings (m ++ [z])) = travel t (readings m) + (z.now - lastOf t m) := by
  induction m generalizing t with
  | nil => simp [readings, travel, lastOf]
  | cons x m ih =>
    have := ih x.now
    simp only [readings, List.cons_append, List.map_cons, travel, lastOf, List.foldl_cons] at *
    omega

theorem fate_snoc (m : List Entry) (z : Entry) : fate (m ++ [z]) = fateStep (fate m) z := by
  simp [fate, List.foldl_append]

theorem inFlight_snoc (m : List Entry) (z : Entry) :
    inFlight (m ++ [z]) = inFlightStep (inFlight m) z := by
  simp [inFlight, List.foldl_append]

theorem outcomeOf_snoc (m : List Entry) (z : Entry) :
    outcomeOf (m ++ [z]) = (outcomeOf m).or z.kind.outcome? := by
  cases h : z.kind.outcome? <;> simp [outcomeOf, List.findSome?_append, h]

def total (s : State) : Nat :=
  match s.flight with
  | none => s.waited
  | some f => f.waited + s.waited

structure Inv (c : Config) (a : Launch) (l : List Entry) (s : State) : Prop where
  seen : s.seen = lastOf a.now l
  flight : s.flight.map Flight.purpose = inFlight l
  upper : ∀ p x m, l = p ++ x :: m → x.kind = .edit → fate m = .unsaved →
    s.dirty = true ∧ travel x.now (readings m) ≤ s.age ∧
      ((∃ w ∈ m, w.kind.notices = true) → s.wanted = true ∨ s.waited ≤ s.age)
  first : s.dirty = true → ∃ p x m, l = p ++ x :: m ∧ x.kind = .edit ∧ fate m = .unsaved ∧
    travel x.now (readings m) = s.age ∧ (s.wanted = true → ∃ w ∈ m, w.kind.notices = true)
  heldUpper : ∀ p x m, l = p ++ x :: m → x.kind = .edit → fate m = .held →
    ∃ f, s.flight = some f ∧ f.dirty = true ∧ travel x.now (readings m) ≤ f.age + s.waited
  heldFirst : ∀ f, s.flight = some f → f.dirty = true → ∃ p x m, l = p ++ x :: m ∧
    x.kind = .edit ∧ fate m = .held ∧ travel x.now (readings m) = f.age + s.waited
  running : ∀ p x m, l = p ++ x :: m → x.began ≠ none → outcomeOf m = none →
    x.began = s.flight.map Flight.purpose ∧ s.waited = travel x.now (readings m)
  launched : ∀ f, s.flight = some f → ∃ p x m, l = p ++ x :: m ∧ x.began = some f.purpose ∧
    outcomeOf m = none
  low : ∀ p x m, l = p ++ x :: m → Counted x m → total s ≤ travel x.now (readings m)
  lowLaunch : ∀ last ∈ a.last, total s ≤ (a.now - last) + travel a.now (readings l)
  reach : (∃ p x m, l = p ++ x :: m ∧ Counted x m ∧ travel x.now (readings m) = total s) ∨
    (∃ last ∈ a.last, total s = (a.now - last) + travel a.now (readings l)) ∨
    c.interval ≤ total s
  wantedDirty : s.wanted = true → s.dirty = true
  youngInFlight : s.flight ≠ none → s.age ≤ s.waited
  wantedHeld : s.wanted = true → ∀ p x m, l = p ++ x :: m → x.kind = .edit → fate m = .held →
    ∃ w ∈ m, w.kind.notices = true
  wantedInFlight : s.flight ≠ none → ∀ p x m, l = p ++ x :: m → x.kind = .edit →
    fate m = .unsaved → (∃ w ∈ m, w.kind.notices = true) → s.wanted = true

theorem inv_start (c : Config) (a : Launch) : Inv c a [] (start c a) := by
  cases h : a.last <;>
    constructor <;> simp [start, startWith, Policy.correct, h, lastOf, inFlight, total, readings, travel]
  omega

theorem forall_snoc {l : List Entry} {z : Entry} {P : List Entry → Entry → List Entry → Prop}
    (h1 : P l z []) (h2 : ∀ p x m, l = p ++ x :: m → P p x (m ++ [z])) :
    ∀ p x m, l ++ [z] = p ++ x :: m → P p x m :=
  everySplit_snoc.2 ⟨h1, h2⟩

theorem exists_snoc {l : List Entry} {z : Entry} {P : List Entry → Entry → List Entry → Prop}
    (h : ∃ p x m, l = p ++ x :: m ∧ P p x (m ++ [z])) : ∃ p x m, l ++ [z] = p ++ x :: m ∧ P p x m :=
  someSplit_snoc.2 (.inr h)

theorem fateStep_quiet {f : Fate} {z : Entry} (h : z.began = none) :
    fateStep f z = f.finish z.kind.outcome? := by
  cases f <;> simp [fateStep, h, Fate.begin, Fate.finish] <;> split <;> rfl

theorem not_counted_nil (x : Entry) : ¬ Counted x [] := by
  simp [Counted, outcomeOf]

theorem inv_plain {c : Config} {a : Launch} {l : List Entry} {s t : State} {z : Entry}
    (h : Inv c a l s) (hz : z.began = none) (ho : z.kind.outcome? = none ∨ s.flight = none)
    (ht : t = { s with
      waited := s.waited + (z.now - s.seen)
      age := if s.dirty then s.age + (z.now - s.seen) else 0
      seen := z.now
      dirty := s.dirty || decide (z.kind = .edit)
      wanted := s.wanted || (z.kind.notices && s.dirty)
      owed := t.owed
      owedRestore := t.owedRestore }) : Inv c a (l ++ [z]) t := by
  have hd : ∀ {p x m}, l = p ++ x :: m → travel x.now (readings (m ++ [z])) =
      travel x.now (readings m) + (z.now - s.seen) := by
    intro p x m e
    rw [travel_snoc, h.seen, lastOf_split e]
  have hf : ∀ {p x m}, l = p ++ x :: m → x.kind = .edit → fate (m ++ [z]) = fate m := by
    intro p x m e he
    rw [fate_snoc, fateStep_quiet hz]
    rcases ho with ho | ho
    · rw [ho]
      cases fate m <;> rfl
    · cases hm : fate m with
      | held =>
        obtain ⟨f, h1, -⟩ := h.heldUpper p x m e he hm
        simp [ho] at h1
      | _ => rfl
  have hg : ∀ {p x m}, l = p ++ x :: m → x.began ≠ none → outcomeOf (m ++ [z]) = outcomeOf m := by
    intro p x m e hb
    rw [outcomeOf_snoc]
    rcases ho with ho | ho
    · simp [ho]
    · cases hm : outcomeOf m with
      | some o => rfl
      | none =>
        have h1 := (h.running p x m e hb hm).1
        simp [ho, hb] at h1
  have counted_snoc : ∀ {p x m}, l = p ++ x :: m → (Counted x (m ++ [z]) ↔ Counted x m) := by
    intro p x m e
    by_cases hb : x.began = none
    · simp [Counted, hb]
    · simp [Counted, hg e hb]
  have hw : total t = total s + (z.now - s.seen) := by
    rw [ht]
    cases hfl : s.flight <;> simp [total, hfl, Nat.add_assoc]
  have tw : t.waited = s.waited + (z.now - s.seen) := by rw [ht]
  have ta : s.dirty = true → t.age = s.age + (z.now - s.seen) := by
    intro hh
    rw [ht]
    simp [hh]
  have ta' : s.dirty = false → t.age = 0 := by
    intro hh
    rw [ht]
    simp [hh]
  have td : t.dirty = (s.dirty || decide (z.kind = .edit)) := by rw [ht]
  have tn : t.wanted = (s.wanted || (z.kind.notices && s.dirty)) := by rw [ht]
  have tf : t.flight = s.flight := by rw [ht]
  have ts : t.seen = z.now := by rw [ht]
  constructor
  · simp [ts, lastOf, List.foldl_append]
  · rw [tf, h.flight, inFlight_snoc]
    rcases ho with ho | ho
    · simp [inFlightStep, hz, ho]
    · simp [inFlightStep, hz, ← h.flight, ho]
  · refine forall_snoc (fun he _ => ?_) fun p x m e he hm => ?_
    · simp [td, he, readings, travel]
    · rw [hf e he] at hm
      obtain ⟨h1, h2, h3⟩ := h.upper p x m e he hm
      rw [hd e, ta h1]
      refine ⟨by simp [td, h1], by omega, ?_⟩
      rintro ⟨w, hw1, hw2⟩
      simp at hw1
      rcases hw1 with hw1 | rfl
      · rcases h3 ⟨w, hw1, hw2⟩ with h3 | h3
        · simp [tn, h3]
        · omega
      · simp [tn, hw2, h1]
  · intro hdt
    cases hds : s.dirty with
    | true =>
      obtain ⟨p, x, m, e, he, hm, h1, h2⟩ := h.first hds
      refine exists_snoc ⟨p, x, m, e, he, by rw [hf e he, hm], by rw [hd e, ta hds, h1], ?_⟩
      intro hq
      simp [tn, hds] at hq
      rcases hq with hq | hq
      · obtain ⟨w, hw1, hw2⟩ := h2 hq
        exact ⟨w, by simp [hw1], hw2⟩
      · exact ⟨z, by simp, hq⟩
    | false =>
      simp [td, hds] at hdt
      refine ⟨l, z, [], rfl, hdt, rfl, by simp [readings, travel, ta' hds], fun hq => ?_⟩
      simp [tn, hds] at hq
      simp [h.wantedDirty hq] at hds
  · refine forall_snoc (fun _ hm => by simp [fate] at hm) fun p x m e he hm => ?_
    rw [hf e he] at hm
    obtain ⟨f, h1, h2, h3⟩ := h.heldUpper p x m e he hm
    exact ⟨f, tf.trans h1, h2, by rw [hd e, tw]; omega⟩
  · intro f h1 h2
    obtain ⟨p, x, m, e, he, hm, h3⟩ := h.heldFirst f (tf ▸ h1) h2
    exact exists_snoc ⟨p, x, m, e, he, by rw [hf e he, hm], by rw [hd e, tw, h3]; omega⟩
  · refine forall_snoc (fun hb => absurd hz hb) fun p x m e hb hm => ?_
    rw [hg e hb] at hm
    obtain ⟨h1, h2⟩ := h.running p x m e hb hm
    exact ⟨tf ▸ h1, by rw [hd e, tw, h2]⟩
  · intro f h1
    obtain ⟨p, x, m, e, hb, hm⟩ := h.launched f (tf ▸ h1)
    exact exists_snoc ⟨p, x, m, e, hb, by rw [hg e (by simp [hb]), hm]⟩
  · refine forall_snoc (fun hc => absurd hc (not_counted_nil z)) fun p x m e hc => ?_
    have := h.low p x m e ((counted_snoc e).1 hc)
    rw [hd e, hw]
    omega
  · intro last hl
    have := h.lowLaunch last hl
    rw [travel_snoc, ← h.seen, hw]
    omega
  · rcases h.reach with ⟨p, x, m, e, hc, h1⟩ | ⟨last, hl, h1⟩ | h1
    · exact .inl (exists_snoc ⟨p, x, m, e, (counted_snoc e).2 hc, by rw [hd e, hw, h1]⟩)
    · refine .inr (.inl ⟨last, hl, ?_⟩)
      rw [travel_snoc, ← h.seen, hw]
      omega
    · exact .inr (.inr (by omega))
  · intro hq
    simp [tn] at hq
    rcases hq with hq | hq
    · simp [td, h.wantedDirty hq]
    · simp [td, hq.2]
  · intro hq
    have h1 := h.youngInFlight (tf ▸ hq)
    cases hds : s.dirty with
    | true => rw [ta hds, tw]; omega
    | false => rw [ta' hds]; omega
  · intro hq
    refine forall_snoc (fun _ hm => by simp [fate] at hm) fun p x m e he hm => ?_
    rw [hf e he] at hm
    simp [tn] at hq
    rcases hq with hq | hq
    · obtain ⟨w, h1, h2⟩ := h.wantedHeld hq p x m e he hm
      exact ⟨w, by simp [h1], h2⟩
    · exact ⟨z, by simp, hq.1⟩
  · intro hq
    refine forall_snoc (fun _ _ hw => by simp at hw) fun p x m e he hm hw => ?_
    rw [hf e he] at hm
    obtain ⟨w, hw1, hw2⟩ := hw
    simp at hw1
    rcases hw1 with hw1 | rfl
    · simp [tn, h.wantedInFlight (tf ▸ hq) p x m e he hm ⟨w, hw1, hw2⟩]
    · simp [tn, hw2, (h.upper p x m e he hm).1]

theorem inv_finished {c : Config} {a : Launch} {l : List Entry} {s : State} {z : Entry}
    {f : Flight} {o : Outcome} (h : Inv c a l s) (hz : z.began = none) (hk : z.kind = .finished o)
    (hfl : s.flight = some f) :
    Inv c a (l ++ [z]) (settle .correct
      { s with
        waited := s.waited + (z.now - s.seen)
        age := if s.dirty then s.age + (z.now - s.seen) else 0
        seen := z.now } f (resultOf .correct f.purpose o)) := by
  have hd : ∀ {p x m}, l = p ++ x :: m → travel x.now (readings (m ++ [z])) =
      travel x.now (readings m) + (z.now - s.seen) := by
    intro p x m e
    rw [travel_snoc, h.seen, lastOf_split e]
  have hf : ∀ m, fate (m ++ [z]) = (fate m).finish (some o) := by
    intro m
    rw [fate_snoc, fateStep_quiet hz, hk]
    rfl
  have hg : ∀ m, outcomeOf (m ++ [z]) = some ((outcomeOf m).getD o) := by
    intro m
    rw [outcomeOf_snoc, hk]
    cases outcomeOf m <;> rfl
  have hne : z.kind ≠ .edit := by simp [hk]
  have hnn : z.kind.notices = false := by simp [hk, Kind.notices]
  have hlast : z.now = lastOf a.now (l ++ [z]) := by simp [lastOf, List.foldl_append]
  have hfly : (none : Option Purpose) = inFlight (l ++ [z]) := by
    simp [inFlight_snoc, inFlightStep, hz, hk, Kind.outcome?]
  have hT : total s = f.waited + s.waited := by simp [total, hfl]
  have hcount : ∀ {p x m}, l = p ++ x :: m → Counted x (m ++ [z]) →
      Counted x m ∨ (outcomeOf m = none ∧ s.waited = travel x.now (readings m) ∧
        ¬ (f.purpose = .changes ∧ o = .treeSame)) := by
    intro p x m e hc
    cases hm : outcomeOf m with
    | some q =>
      simp [Counted, hg, hm] at hc ⊢
      exact hc
    | none =>
      obtain ⟨r1, r2⟩ := h.running p x m e hc.1 hm
      simp [hfl] at r1
      simp [Counted, hg, hm, r1] at hc
      exact .inr ⟨rfl, r2, by simpa using hc⟩
  have hcount' : ∀ {p x m}, l = p ++ x :: m → Counted x m → Counted x (m ++ [z]) := by
    intro p x m e hc
    obtain ⟨h1, q, h2, h3⟩ := hc
    exact ⟨h1, q, by rw [hg, Option.mem_def.1 h2]; rfl, h3⟩
  have hunsaved : ∀ {p x m}, l = p ++ x :: m → x.kind = .edit → fate (m ++ [z]) = .unsaved →
      fate m = .unsaved ∨ (fate m = .held ∧ o = .error) := by
    intro p x m e he hm
    rw [hf] at hm
    cases h1 : fate m <;> cases o <;> simp_all [Fate.finish]
  have hnoheld : ∀ m, fate (m ++ [z]) ≠ .held := by
    intro m
    rw [hf]
    cases fate m <;> cases o <;> simp [Fate.finish]
  have hkeep : ∀ m, fate m = .unsaved → fate (m ++ [z]) = .unsaved := by
    intro m hm
    rw [hf, hm]
    rfl
  have hstay : ∀ {p x m}, l = p ++ x :: m → x.kind = .edit → fate m = .unsaved →
      s.dirty = true ∧ travel x.now (readings (m ++ [z])) ≤ s.age + (z.now - s.seen) ∧
      ((∃ w ∈ m ++ [z], w.kind.notices = true) →
        s.wanted = true ∨ s.waited + (z.now - s.seen) ≤ s.age + (z.now - s.seen)) := by
    intro p x m e he hm
    obtain ⟨h1, h2, h3⟩ := h.upper p x m e he hm
    refine ⟨h1, by rw [hd e]; omega, ?_⟩
    rintro ⟨w, hw1, hw2⟩
    simp at hw1
    rcases hw1 with hw1 | rfl
    · rcases h3 ⟨w, hw1, hw2⟩ with h3 | h3
      · exact .inl h3
      · exact .inr (by omega)
    · simp [hnn] at hw2
  have hfirst : s.dirty = true → ∃ p x m, l ++ [z] = p ++ x :: m ∧ x.kind = .edit ∧
      fate m = .unsaved ∧ travel x.now (readings m) = s.age + (z.now - s.seen) ∧
      (s.wanted = true → ∃ w ∈ m, w.kind.notices = true) := by
    intro hds
    obtain ⟨p, x, m, e, he, hm, h1, h2⟩ := h.first hds
    refine exists_snoc ⟨p, x, m, e, he, hkeep m hm, by rw [hd e, h1], fun hq => ?_⟩
    obtain ⟨w, hw1, hw2⟩ := h2 hq
    exact ⟨w, by simp [hw1], hw2⟩
  have hlowL : ∀ last ∈ a.last, f.waited + (s.waited + (z.now - s.seen)) ≤
      (a.now - last) + travel a.now (readings (l ++ [z])) := by
    intro last hl
    have := h.lowLaunch last hl
    rw [travel_snoc, ← h.seen]
    omega
  have hnew : ¬ (f.purpose = .changes ∧ o = .treeSame) →
      ∃ p x m, l ++ [z] = p ++ x :: m ∧ Counted x m ∧
        travel x.now (readings m) = s.waited + (z.now - s.seen) := by
    intro hn
    obtain ⟨p, x, m, e, hb, hm⟩ := h.launched f hfl
    have r := (h.running p x m e (by simp [hb]) hm).2
    exact exists_snoc ⟨p, x, m, e, ⟨by simp [hb], o, by simp [hg, hm], by simpa [hb] using hn⟩,
      by rw [hd e, r]⟩
  have hlow : ∀ p x m, l = p ++ x :: m → Counted x (m ++ [z]) →
      s.waited + (z.now - s.seen) ≤ travel x.now (readings (m ++ [z])) := by
    intro p x m e hc
    rw [hd e]
    rcases hcount e hc with h1 | h1
    · have := h.low p x m e h1
      omega
    · omega
  have hnone : ¬ Counted z [] := not_counted_nil z
  have hrun : ∀ p x m, l ++ [z] = p ++ x :: m → x.began ≠ none → outcomeOf m = none → False :=
    forall_snoc (fun hb _ => hb hz) fun p x m _ _ hm => by simp [hg] at hm
  by_cases ho : o = .error
  · subst ho
    have hr : resultOf .correct f.purpose .error = .failed := by cases f.purpose <;> rfl
    rw [hr]
    have hn : ¬ (f.purpose = .changes ∧ Outcome.error = .treeSame) := by simp
    constructor
    · exact hlast
    · exact hfly
    · refine forall_snoc (fun he => absurd he hne) fun p x m e he hm => ?_
      rcases hunsaved e he hm with h1 | ⟨h1, -⟩
      · obtain ⟨g1, g2, g3⟩ := hstay e he h1
        have hy := h.youngInFlight (by simp [hfl])
        refine ⟨by simp [settle, g1], ?_, fun hw => ?_⟩
        · show _ ≤ if (f.dirty && true) = true then f.age + (s.waited + (z.now - s.seen)) else _
          simp only [g1, ite_true]
          split <;> omega
        · show s.wanted = true ∨ s.waited + (z.now - s.seen) ≤
            if (f.dirty && true) = true then f.age + (s.waited + (z.now - s.seen)) else _
          simp only [g1, ite_true]
          split
          · exact .inr (by omega)
          · exact g3 hw
      · obtain ⟨f', h2, h3, h4⟩ := h.heldUpper p x m e he h1
        rw [hfl] at h2
        cases h2
        have ha : (settle .correct
            { s with
              waited := s.waited + (z.now - s.seen)
              age := if s.dirty then s.age + (z.now - s.seen) else 0
              seen := z.now } f .failed).age = f.age + (s.waited + (z.now - s.seen)) := by
          simp [settle, Policy.correct, h3]
        refine ⟨by simp [settle, Policy.correct, h3], by rw [ha, hd e]; omega, fun _ => .inr ?_⟩
        rw [ha]
        exact Nat.le_add_left _ _
    · intro hdt
      cases hfd : f.dirty with
      | false =>
        simp [settle, Policy.correct, hfd] at hdt
        simpa [settle, Policy.correct, hfd, hdt] using hfirst hdt
      | true =>
        obtain ⟨p, x, m, e, he, hm, h3⟩ := h.heldFirst f hfl hfd
        refine exists_snoc ⟨p, x, m, e, he, by rw [hf, hm]; rfl, ?_, fun hq => ?_⟩
        · simp [settle, Policy.correct, hfd, hd e, h3, Nat.add_assoc]
        · obtain ⟨w, h1, h2⟩ := h.wantedHeld hq p x m e he hm
          exact ⟨w, by simp [h1], h2⟩
    · exact fun p x m e he hm => absurd hm (forall_snoc (P := fun _ _ m => fate m ≠ .held)
        (by simp [fate]) (fun _ _ m _ => hnoheld m) p x m e)
    · simp [settle]
    · exact fun p x m e hb hm => absurd (hrun p x m e hb hm) id
    · simp [settle]
    · refine forall_snoc (fun hc => absurd hc hnone) fun p x m e hc => ?_
      simpa [settle, total, Policy.correct] using hlow p x m e hc
    · intro last hl
      have := hlowL last hl
      simp [settle, total, Policy.correct]
      omega
    · obtain ⟨p, x, m, e, h1, h2⟩ := hnew hn
      exact .inl ⟨p, x, m, e, h1, by simp [settle, total, Policy.correct, h2]⟩
    · intro hq
      simp [settle] at hq ⊢
      exact .inl (h.wantedDirty hq)
    · simp [settle]
    · exact fun _ p x m e he hm => absurd hm (forall_snoc (P := fun _ _ m => fate m ≠ .held)
        (by simp [fate]) (fun _ _ m _ => hnoheld m) p x m e)
    · simp [settle]
  · have hU : ∀ p x m, l ++ [z] = p ++ x :: m → x.kind = .edit → fate m = .unsaved →
        s.dirty = true ∧ travel x.now (readings m) ≤ s.age + (z.now - s.seen) ∧
        ((∃ w ∈ m, w.kind.notices = true) → s.wanted = true ∨ s.waited ≤ s.age) := by
      refine forall_snoc (fun he => absurd he hne) fun p x m e he hm => ?_
      rcases hunsaved e he hm with h1 | ⟨-, h1⟩
      · obtain ⟨g1, g2, g3⟩ := hstay e he h1
        exact ⟨g1, g2, fun hw => (g3 hw).imp id fun g => by omega⟩
      · exact absurd h1 ho
    have hH : ∀ p x m, l ++ [z] = p ++ x :: m → fate m ≠ .held :=
      forall_snoc (P := fun _ _ m => fate m ≠ .held) (by simp [fate]) (fun _ _ m _ => hnoheld m)
    have hrc : resultOf .correct f.purpose o = .wrote ∧ ¬ (f.purpose = .changes ∧ o = .treeSame) ∨
        resultOf .correct f.purpose o = .unchanged ∧ f.purpose = .changes ∧ o = .treeSame := by
      cases f.purpose <;> cases o <;> simp_all [resultOf, Policy.correct]
    rcases hrc with ⟨hr, hn⟩ | ⟨hr, hp, hs⟩
    · rw [hr]
      constructor
      · exact hlast
      · exact hfly
      · intro p x m e he hm
        obtain ⟨g1, g2, g3⟩ := hU p x m e he hm
        refine ⟨by simp [settle, Policy.correct, g1], by simpa [settle, g1] using g2, fun hw => ?_⟩
        simp only [settle, g1, ite_true]
        exact (g3 hw).imp id fun g => by omega
      · intro hdt
        simp [settle, Policy.correct] at hdt
        simpa [settle, hdt] using hfirst hdt
      · exact fun p x m e _ hm => absurd hm (hH p x m e)
      · simp [settle]
      · exact fun p x m e hb hm => absurd (hrun p x m e hb hm) id
      · simp [settle]
      · exact forall_snoc (fun hc => absurd hc hnone) fun p x m e hc => hlow p x m e hc
      · intro last hl
        have := hlowL last hl
        simp only [settle, total]
        omega
      · obtain ⟨p, x, m, e, h1, h2⟩ := hnew hn
        exact .inl ⟨p, x, m, e, h1, h2⟩
      · intro hq
        simpa [settle, Policy.correct] using h.wantedDirty hq
      · simp [settle]
      · exact fun _ p x m e _ hm => absurd hm (hH p x m e)
      · simp [settle]
    · rw [hr]
      have hone : ∀ {p x m}, l = p ++ x :: m → Counted x (m ++ [z]) → Counted x m := by
        intro p x m e hc
        rcases hcount e hc with h1 | ⟨-, -, h1⟩
        · exact h1
        · exact absurd ⟨hp, hs⟩ h1
      constructor
      · exact hlast
      · exact hfly
      · intro p x m e he hm
        obtain ⟨g1, g2, g3⟩ := hU p x m e he hm
        refine ⟨by simp [settle, Policy.correct, g1], by simpa [settle, g1] using g2, ?_⟩
        refine fun hw => .inl (?_ : s.wanted = true)
        clear g1 g2 g3
        revert p x m
        refine forall_snoc (fun he => absurd he hne) fun p x m e he hm hw => ?_
        rcases hunsaved e he hm with h1 | ⟨-, h1⟩
        · obtain ⟨w, hw1, hw2⟩ := hw
          simp at hw1
          rcases hw1 with hw1 | rfl
          · exact h.wantedInFlight (by simp [hfl]) p x m e he h1 ⟨w, hw1, hw2⟩
          · simp [hnn] at hw2
        · exact absurd h1 ho
      · intro hdt
        simp [settle, Policy.correct] at hdt
        simpa [settle, hdt] using hfirst hdt
      · exact fun p x m e _ hm => absurd hm (hH p x m e)
      · simp [settle]
      · exact fun p x m e hb hm => absurd (hrun p x m e hb hm) id
      · simp [settle]
      · refine forall_snoc (fun hc => absurd hc hnone) fun p x m e hc => ?_
        have := h.low p x m e (hone e hc)
        rw [hd e]
        simp only [settle, total, Policy.correct, ite_true]
        omega
      · intro last hl
        have := hlowL last hl
        simpa [settle, total, Policy.correct] using this
      · have ht : total (settle .correct
            { s with
              waited := s.waited + (z.now - s.seen)
              age := if s.dirty then s.age + (z.now - s.seen) else 0
              seen := z.now } f .unchanged) = total s + (z.now - s.seen) := by
          simp [settle, total, Policy.correct, hfl, Nat.add_assoc]
        rw [ht]
        rcases h.reach with ⟨p, x, m, e, hc, h1⟩ | ⟨last, hl, h1⟩ | h1
        · exact .inl (exists_snoc ⟨p, x, m, e, hcount' e hc, by rw [hd e, h1]⟩)
        · refine .inr (.inl ⟨last, hl, ?_⟩)
          rw [travel_snoc, ← h.seen]
          omega
        · exact .inr (.inr (by omega))
      · intro hq
        simpa [settle, Policy.correct] using h.wantedDirty hq
      · simp [settle]
      · exact fun _ p x m e _ hm => absurd hm (hH p x m e)
      · simp [settle]

theorem inv_begin {c : Config} {a : Launch} {l : List Entry} {s : State} {z z' : Entry}
    {purpose : Purpose} (h : Inv c a (l ++ [z]) s) (hz : z.began = none) (he : z'.event = z.event)
    (hb : z'.began = some purpose) (hk : z.kind ≠ .edit) (hfl : s.flight = none) :
    Inv c a (l ++ [z']) (launchFlight s purpose) := by
  have hk' : z'.kind = z.kind := by simp [Entry.kind, he]
  have hn' : z'.now = z.now := by simp [Entry.now, he]
  have hr : ∀ m, readings (m ++ [z']) = readings (m ++ [z]) := by simp [readings, hn']
  have ho : ∀ m, outcomeOf (m ++ [z']) = outcomeOf (m ++ [z]) := by simp [outcomeOf_snoc, hk']
  have hf : ∀ m, fate (m ++ [z']) = (fate (m ++ [z])).begin (some purpose) := by
    intro m
    rw [fate_snoc, fate_snoc, fateStep_quiet hz, fateStep, hb, hk']
  have hc : ∀ x m, Counted x (m ++ [z']) ↔ Counted x (m ++ [z]) := by simp [Counted, ho]
  have back : ∀ {p x m}, l = p ++ x :: m → l ++ [z] = p ++ x :: (m ++ [z]) := by simp_all
  have hnoheld : ∀ p x m, l = p ++ x :: m → x.kind = .edit → fate (m ++ [z]) ≠ .held := by
    intro p x m e h1 h2
    obtain ⟨f, h3, -⟩ := h.heldUpper p x _ (back e) h1 h2
    simp [hfl] at h3
  have hclosed : ∀ p x m, l = p ++ x :: m → x.began ≠ none → outcomeOf (m ++ [z]) ≠ none := by
    intro p x m e h1 h2
    have h3 := (h.running p x _ (back e) h1 h2).1
    simp [hfl, h1] at h3
  have ht : total (launchFlight s purpose) = total s := by simp [total, launchFlight, hfl]
  have hnotU : ∀ m, fate (m ++ [z']) ≠ .unsaved := by
    intro m
    rw [hf]
    cases fate (m ++ [z]) <;> simp [Fate.begin]
  constructor
  · have := h.seen
    simpa [launchFlight, lastOf, List.foldl_append, hn'] using this
  · simp [launchFlight, inFlight_snoc, inFlightStep, hb]
  · exact forall_snoc (fun h1 => absurd (hk' ▸ h1) hk) fun p x m e h1 h2 => absurd h2 (hnotU m)
  · simp [launchFlight]
  · refine forall_snoc (fun _ hm => by simp [fate] at hm) fun p x m e h1 h2 => ?_
    have h3 : fate (m ++ [z]) = .unsaved := by
      have := hnoheld p x m e h1
      rw [hf] at h2
      cases h4 : fate (m ++ [z]) <;> simp_all [Fate.begin]
    obtain ⟨g1, g2, -⟩ := h.upper p x _ (back e) h1 h3
    exact ⟨_, rfl, g1, by rw [hr]; exact Nat.le_trans g2 (Nat.le_add_right _ _)⟩
  · intro f h1 h2
    simp only [launchFlight, Option.some.injEq] at h1
    subst h1
    have h3 := h.first h2
    have h4 := (someSplit_snoc (P := fun p x m => x.kind = .edit ∧ fate m = .unsaved ∧
      travel x.now (readings m) = s.age ∧ (s.wanted = true → ∃ w ∈ m, w.kind.notices = true))).1 h3
    rcases h4 with ⟨h4, -⟩ | ⟨p, x, m, e, h4, h5, h6, -⟩
    · exact absurd h4 hk
    · exact exists_snoc ⟨p, x, m, e, h4, by rw [hf, h5]; rfl, by rw [hr, h6]; rfl⟩
  · refine forall_snoc (fun _ _ => ?_) fun p x m e h1 h2 => ?_
    · simp [launchFlight, hb, readings, travel]
    · rw [ho] at h2
      exact absurd h2 (hclosed p x m e h1)
  · intro f h1
    simp only [launchFlight, Option.some.injEq] at h1
    subst h1
    exact ⟨l, z', [], rfl, hb, rfl⟩
  · refine forall_snoc (fun h1 => absurd h1 (not_counted_nil z')) fun p x m e h1 => ?_
    rw [ht, hr]
    exact h.low p x _ (back e) ((hc x m).1 h1)
  · rw [ht, hr]
    exact h.lowLaunch
  · rw [ht, hr]
    refine h.reach.imp (fun h1 => ?_) id
    have h4 := (someSplit_snoc (P := fun p x m => Counted x m ∧
      travel x.now (readings m) = total s)).1 h1
    rcases h4 with ⟨h4, -⟩ | ⟨p, x, m, e, h4, h5⟩
    · exact absurd h4 (not_counted_nil z)
    · exact exists_snoc ⟨p, x, m, e, (hc x m).2 h4, by rw [hr, h5]⟩
  · simp [launchFlight]
  · simp [launchFlight]
  · simp [launchFlight]
  · exact fun _ => forall_snoc (fun h1 => absurd (hk' ▸ h1) hk) fun p x m e h1 h2 =>
      absurd h2 (hnotU m)

theorem inv_arrive {c : Config} {a : Launch} {l : List Entry} {s : State} {z : Entry}
    (h : Inv c a l s) (hz : z.began = none) : Inv c a (l ++ [z]) (arrive .correct c s z.event) := by
  cases hk : z.event.kind with
  | edit =>
    refine inv_plain h hz (.inl (by simp [Entry.kind, hk, Kind.outcome?])) ?_
    simp [arrive, advance, note, Policy.correct, Entry.kind, Entry.now, hk, Kind.notices]
  | trigger cause =>
    refine inv_plain h hz (.inl (by simp [Entry.kind, hk, Kind.outcome?])) ?_
    cases hf : cause.forced <;>
      simp [arrive, advance, note, Policy.correct, Entry.kind, Entry.now, hk, Kind.notices, hf]
    split <;> simp
  | tick =>
    refine inv_plain h hz (.inl (by simp [Entry.kind, hk, Kind.outcome?])) ?_
    simp [arrive, advance, note, Policy.correct, Entry.kind, Entry.now, hk, Kind.notices]
  | finished o =>
    cases hfl : s.flight with
    | none =>
      refine inv_plain h hz (.inr hfl) ?_
      simp [arrive, advance, note, Policy.correct, Entry.kind, Entry.now, hk, Kind.notices, hfl]
    | some f =>
      have := inv_finished h hz (show z.kind = .finished o from hk) hfl
      simpa [arrive, note, advance, Policy.correct, hk, hfl, Entry.now] using this

theorem inv_clear {c : Config} {a : Launch} {l : List Entry} {s : State} (k : Kind)
    (h : Inv c a l s) : Inv c a l (clearOwed s k) := by
  cases k with
  | finished o => exact { h with }
  | _ => exact h

structure OwedInv (l : List Entry) (s : State) : Prop where
  owed : s.owed = true ↔ Owed l
  owedRestore : s.owedRestore = true ↔ RestoreOwed l

theorem edit_never_begins (c : Config) (s : State) : beginsWith .correct c s .edit = none := by
  simp [beginsWith, Policy.correct]

theorem flying_never_begins {c : Config} {s : State} (k : Kind) (h : s.flight ≠ none) :
    beginsWith .correct c s k = none := by
  cases hf : s.flight <;> simp_all [beginsWith, Policy.correct]

theorem inv_step {c : Config} {a : Launch} {l : List Entry} {s : State} (e : Event)
    (h : Inv c a l s) :
    Inv c a (l ++ [entryWith .correct c s e]) (stepWith .correct c s e) := by
  have h1 := inv_arrive (z := { event := e }) h rfl
  unfold stepWith proceed
  cases hb : beginsWith .correct c (arrive .correct c s e) e.kind with
  | none =>
    refine inv_clear e.kind (inv_arrive (z := entryWith .correct c s e) h ?_)
    simp [entryWith, hb]
  | some purpose =>
    refine inv_clear e.kind (inv_begin (z := { event := e }) h1 rfl rfl ?_ ?_ ?_)
    · simp [entryWith, hb]
    · intro hk
      rw [show e.kind = .edit from hk, edit_never_begins] at hb
      cases hb
    · apply Classical.byContradiction
      intro hf
      rw [flying_never_begins e.kind hf] at hb
      cases hb

theorem owed_snoc (l : List Entry) (z : Entry) : Owed (l ++ [z]) ↔
    (z.kind.isForced = true ∧ inFlight l ≠ none) ∨ (Owed l ∧ z.kind.outcome? = none) := by
  unfold Owed
  rw [someSplit_snoc]
  refine or_congr (by simp [outcomeOf]) ?_
  simp only [outcomeOf_snoc, SomeSplit]
  constructor
  · rintro ⟨p, x, m, e, h1, h2, h3⟩
    simp at h3
    exact ⟨⟨p, x, m, e, h1, h2, h3.1⟩, h3.2⟩
  · rintro ⟨⟨p, x, m, e, h1, h2, h3⟩, h4⟩
    exact ⟨p, x, m, e, h1, h2, by simp [h3, h4]⟩

theorem restoreOwed_snoc (l : List Entry) (z : Entry) : RestoreOwed (l ++ [z]) ↔
    (z.kind = .trigger .beforeRestore ∧ inFlight l ≠ none) ∨
      (RestoreOwed l ∧ z.kind.outcome? = none) := by
  unfold RestoreOwed
  rw [someSplit_snoc]
  refine or_congr (by simp [outcomeOf]) ?_
  simp only [outcomeOf_snoc, SomeSplit]
  constructor
  · rintro ⟨p, x, m, e, h1, h2, h3⟩
    simp at h3
    exact ⟨⟨p, x, m, e, h1, h2, h3.1⟩, h3.2⟩
  · rintro ⟨⟨p, x, m, e, h1, h2, h3⟩, h4⟩
    exact ⟨p, x, m, e, h1, h2, by simp [h3, h4]⟩

theorem proceed_owed (s : State) (k : Kind) (b : Option Purpose) :
    (proceed s k b).owed = (clearOwed s k).owed ∧
    (proceed s k b).owedRestore = (clearOwed s k).owedRestore := by
  cases b <;> cases k <;> simp [proceed, clearOwed, launchFlight]

theorem owed_step {c : Config} {a : Launch} {l : List Entry} {s : State} (e : Event)
    (h : Inv c a l s) (ho : OwedInv l s) :
    OwedInv (l ++ [entryWith .correct c s e]) (stepWith .correct c s e) := by
  have hf : inFlight l ≠ none ↔ s.flight.isSome = true := by
    rw [← h.flight]
    cases s.flight <;> simp
  obtain ⟨h1, h2⟩ := proceed_owed (arrive .correct c s e) e.kind
    (beginsWith .correct c (arrive .correct c s e) e.kind)
  have hk : (entryWith .correct c s e).kind = e.kind := rfl
  constructor
  · rw [owed_snoc, hk, hf, ← ho.owed]
    refine (Bool.eq_iff_iff.1 h1).trans ?_
    cases hek : e.kind with
    | trigger cause =>
      cases hc : cause.forced <;> cases hfl : s.flight <;>
        simp [clearOwed, arrive, note, advance, hek, hc, hfl, Policy.correct, Kind.isForced, Kind.outcome?]
    | finished o => simp [clearOwed, Kind.isForced, Kind.outcome?]
    | _ => simp [clearOwed, arrive, note, advance, hek, Policy.correct, Kind.isForced, Kind.outcome?]
  · rw [restoreOwed_snoc, hk, hf, ← ho.owedRestore]
    refine (Bool.eq_iff_iff.1 h2).trans ?_
    cases hek : e.kind with
    | trigger cause =>
      cases cause <;> cases hfl : s.flight <;>
        simp [clearOwed, arrive, note, advance, hek, Cause.forced, hfl, Policy.correct, Kind.outcome?,
          or_comm]
    | finished o => simp [clearOwed, Kind.outcome?]
    | _ => simp [clearOwed, arrive, note, advance, hek, Policy.correct, Kind.outcome?]

theorem owed_start (c : Config) (a : Launch) : OwedInv [] (start c a) := by
  constructor <;> simp [start, startWith, Owed, RestoreOwed, SomeSplit]

end AnthologyVersions
