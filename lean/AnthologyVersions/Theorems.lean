import AnthologyVersions.Spec

namespace AnthologyVersions

def Logged (c : Config) (s : State) (t : List Entry) : Prop :=
  logWith .correct c s (t.map Entry.event) = t

def after (c : Config) (s : State) (t : List Entry) : State :=
  runWith .correct c s (t.map Entry.event)

theorem log_events (p : Policy) (c : Config) (s : State) (es : List Event) :
    (logWith p c s es).map Entry.event = es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => simp [logWith, ih]

theorem logged_log (c : Config) (s : State) (es : List Event) :
    Logged c s (logWith .correct c s es) := by
  simp [Logged, log_events]

theorem logged_cons {c : Config} {s : State} {x : Entry} {l : List Entry} :
    Logged c s (x :: l) ↔
      x.taken = taken .correct c s x.event ∧ Logged c (stepWith .correct c s x.event) l := by
  cases x with
  | mk e b => simp [Logged, logWith, eq_comm]

theorem after_cons (c : Config) (s : State) (x : Entry) (l : List Entry) :
    after c s (x :: l) = after c (stepWith .correct c s x.event) l := rfl

theorem after_append (c : Config) (s : State) (a b : List Entry) :
    after c s (a ++ b) = after c (after c s a) b := by
  simp [after, runWith, List.foldl_append]

theorem logged_append {c : Config} {s : State} {a b : List Entry} :
    Logged c s (a ++ b) ↔ Logged c s a ∧ Logged c (after c s a) b := by
  induction a generalizing s with
  | nil => simp [Logged, logWith, after, runWith]
  | cons x a ih => simp [logged_cons, ih, after_cons, and_assoc]

theorem logOf_logged {c : Config} {t : List Entry} (h : LogOf .correct c t) :
    ∃ now last, Logged c (start c now last) t := by
  obtain ⟨now, last, es, rfl⟩ := h
  exact ⟨now, last, logged_log _ _ _⟩

theorem step_seen (c : Config) (s : State) (e : Event) :
    (stepWith .correct c s e).seen = e.now := by
  unfold stepWith
  split
  · cases h : e.result <;> simp [settle, advance]
  · cases h : e.kind <;> simp [note, advance]

theorem step_waited_le (c : Config) (s : State) (e : Event) :
    (stepWith .correct c s e).waited ≤ s.waited + (e.now - s.seen) := by
  unfold stepWith
  split
  · cases h : e.result <;> simp [settle, advance, Policy.correct]
  · cases h : e.kind <;> simp [note, advance, Policy.correct]

theorem step_waited_eq {c : Config} {s : State} {e : Event}
    (h : taken .correct c s e = true → e.result = .unchanged) :
    (stepWith .correct c s e).waited = s.waited + (e.now - s.seen) := by
  unfold stepWith
  split
  · rename_i ht
    simp [h ht, settle, advance, Policy.correct]
  · cases h : e.kind <;> simp [note, advance, Policy.correct]

theorem step_waited_reset {c : Config} {s : State} {e : Event}
    (ht : taken .correct c s e = true) (hr : e.result ≠ .unchanged) :
    (stepWith .correct c s e).waited = 0 := by
  unfold stepWith
  cases h : e.result <;> simp_all [settle, Policy.correct]

theorem step_quiet {c : Config} {s : State} {e : Event} (hd : s.dirty = true)
    (ht : taken .correct c s e = false) :
    (stepWith .correct c s e).dirty = true ∧
    (stepWith .correct c s e).age = s.age + (e.now - s.seen) ∧
    (s.wanted = true → (stepWith .correct c s e).wanted = true) := by
  unfold stepWith
  cases h : e.kind <;> simp_all [note, advance, Policy.correct]

theorem step_edit {c : Config} {s : State} {e : Event} (hk : e.kind = .edit) :
    (stepWith .correct c s e).dirty = true := by
  unfold stepWith
  simp [taken, due, hk, note]

theorem step_failed {c : Config} {s : State} {e : Event}
    (ht : taken .correct c s e = true) (hr : e.result = .failed) :
    (stepWith .correct c s e).dirty = s.dirty ∧
    (stepWith .correct c s e).age = (if s.dirty then s.age + (e.now - s.seen) else 0) ∧
    (stepWith .correct c s e).wanted = s.wanted := by
  have h : stepWith .correct c s e = settle .correct (advance .correct c s e.now) e.result :=
    ite_eq_left ht
  rw [h, hr]
  simp [settle, advance, Policy.correct]

theorem taken_dirty {c : Config} {s : State} {e : Event} (h : taken .correct c s e = true) :
    s.dirty = true := by
  cases hk : e.kind <;> simp_all [taken, due, advance, Policy.correct]

theorem taken_automatic {c : Config} {s : State} {e : Event}
    (h : taken .correct c s e = true) (ha : e.kind.automatic = true) :
    c.interval ≤ s.waited + (e.now - s.seen) := by
  cases hk : e.kind with
  | edit => simp [hk, Kind.automatic] at ha
  | trigger cause =>
    simp [hk, Kind.automatic] at ha
    simp [taken, due, ripe, advance, Policy.correct, hk, ha] at h
    exact of_decide_eq_true h.2
  | tick =>
    simp [taken, due, ripe, advance, Policy.correct, hk] at h
    exact of_decide_eq_true h.1.2

theorem taken_forced {c : Config} {s : State} {e : Event} (hd : s.dirty = true)
    (hf : e.kind.isForced = true) : taken .correct c s e = true := by
  cases hk : e.kind <;> simp_all [taken, due, advance, Policy.correct, Kind.isForced]

theorem taken_ripe {c : Config} {s : State} {e : Event} (hd : s.dirty = true)
    (hk : e.kind ≠ .edit) (hw : c.interval ≤ s.waited + (e.now - s.seen))
    (hr : s.wanted = true ∨ c.interval ≤ s.age + (e.now - s.seen)) :
    taken .correct c s e = true := by
  cases h : e.kind <;> simp_all [taken, due, ripe, advance, Policy.correct]

theorem travel_steady {t : Nat} {l : List Nat} {u : Nat} (h : Steady (t :: (l ++ [u]))) :
    travel t (l ++ [u]) = u - t ∧ t ≤ u := by
  induction l generalizing t with
  | nil =>
    simp [Steady] at h
    simp [travel, h]
  | cons v l ih =>
    simp only [Steady, List.cons_append, List.pairwise_cons] at h
    have h1 := h.1 v (by simp)
    have h2 := ih (t := v) (by simpa [Steady, List.pairwise_cons] using h.2)
    simp only [List.cons_append, travel, h2.1]
    omega

theorem travel_append (t : Nat) (a : List Nat) (u : Nat) (b : List Nat) :
    travel u b ≤ travel t (a ++ u :: b) := by
  induction a generalizing t with
  | nil => simp [travel]
  | cons v a ih =>
    have := ih v
    simp only [List.cons_append, travel]
    omega

theorem waited_le {c : Config} {y : Entry} (mid : List Entry) (s : State) :
    (after c s mid).waited + (y.now - (after c s mid).seen) ≤
      s.waited + travel s.seen (readings (mid ++ [y])) := by
  induction mid generalizing s with
  | nil => simp [after, runWith, readings, travel]
  | cons x mid ih =>
    have h1 := ih (stepWith .correct c s x.event)
    have h2 := step_waited_le c s x.event
    rw [step_seen] at h1
    simp only [after_cons, List.cons_append, readings, List.map_cons, travel, Entry.now] at *
    omega

theorem waited_eq {c : Config} {y : Entry} (mid : List Entry) (s : State)
    (hl : Logged c s mid) (hq : ∀ z ∈ mid, z.taken = true → z.result = .unchanged) :
    (after c s mid).waited + (y.now - (after c s mid).seen) =
      s.waited + travel s.seen (readings (mid ++ [y])) := by
  induction mid generalizing s with
  | nil => simp [after, runWith, readings, travel]
  | cons x mid ih =>
    rw [logged_cons] at hl
    have h1 := ih (stepWith .correct c s x.event) hl.2 (fun z hz => hq z (by simp [hz]))
    have h2 := step_waited_eq (c := c) (s := s) (e := x.event)
      (fun ht => hq x (by simp) (hl.1.trans ht))
    rw [step_seen] at h1
    simp only [after_cons, List.cons_append, readings, List.map_cons, travel, Entry.now] at *
    omega

theorem quiet_keeps {c : Config} {y : Entry} (mid : List Entry) (s : State)
    (hl : Logged c s mid) (hq : ∀ z ∈ mid, z.taken = false) (hd : s.dirty = true) :
    (after c s mid).dirty = true ∧
    (after c s mid).age + (y.now - (after c s mid).seen) =
      s.age + travel s.seen (readings (mid ++ [y])) ∧
    (s.wanted = true → (after c s mid).wanted = true) := by
  induction mid generalizing s with
  | nil => simp [after, runWith, readings, travel, hd]
  | cons x mid ih =>
    rw [logged_cons] at hl
    have hs := step_quiet (c := c) (s := s) (e := x.event) hd (hl.1 ▸ hq x (by simp))
    have h1 := ih (stepWith .correct c s x.event) hl.2 (fun z hz => hq z (by simp [hz])) hs.1
    rw [step_seen] at h1
    refine ⟨h1.1, ?_, fun hw => h1.2.2 (hs.2.2 hw)⟩
    have h2 := h1.2.1
    have h3 := hs.2.1
    simp only [after_cons, List.cons_append, readings, List.map_cons, travel, Entry.now] at *
    omega

theorem unsaved_snoc (pre : List Entry) (z : Entry) :
    Unsaved (pre ++ [z]) ↔
      z.kind = .edit ∨ (Unsaved pre ∧ (z.taken = true → z.result = .failed)) := by
  constructor
  · rintro ⟨a, x, m, h, hx, hm⟩
    rcases List.eq_nil_or_concat m with rfl | ⟨m', w, rfl⟩
    · obtain ⟨-, h2⟩ := List.append_inj' h rfl
      simp at h2
      exact .inl (h2 ▸ hx)
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at h
      obtain ⟨h1, h2⟩ := List.append_inj' h rfl
      simp at h2
      subst h2
      exact .inr ⟨⟨a, x, m', h1, hx, fun q hq => hm q (by simp [hq])⟩, hm z (by simp)⟩
  · rintro (h | ⟨⟨a, x, m, rfl, hx, hm⟩, hz⟩)
    · exact ⟨pre, z, [], rfl, h, by simp [Uncaptured]⟩
    · refine ⟨a, x, m ++ [z], by simp, hx, fun q hq => ?_⟩
      simp at hq
      rcases hq with hq | rfl
      · exact hm q hq
      · exact hz

theorem snoc_induction {P : List Entry → Prop} (nil : P [])
    (snoc : ∀ l z, P l → P (l ++ [z])) (l : List Entry) : P l := by
  have h : ∀ l : List Entry, P l.reverse := by
    intro l
    induction l with
    | nil => exact nil
    | cons z l ih => simpa using snoc _ z ih
  simpa using h l.reverse

theorem edit_untaken (c : Config) (s : State) (e : Event) (h : e.kind = .edit) :
    taken .correct c s e = false := by
  simp [taken, due, h]

theorem step_dirty_iff (c : Config) (s : State) (e : Event) :
    (stepWith .correct c s e).dirty = true ↔
      e.kind = .edit ∨ (s.dirty = true ∧ (taken .correct c s e = true → e.result = .failed)) := by
  unfold stepWith
  split
  · rename_i ht
    have hk : e.kind ≠ .edit := fun h => by simp [edit_untaken c s e h] at ht
    have hd := taken_dirty ht
    rw [ht]
    cases hr : e.result <;> simp [settle, advance, Policy.correct, hk, hd]
  · rename_i ht
    cases hk : e.kind <;> simp [note, advance, ht]

theorem dirty_iff_unsaved {c : Config} {s : State} (h0 : s.dirty = false) (pre : List Entry) :
    Logged c s pre → ((after c s pre).dirty = true ↔ Unsaved pre) := by
  induction pre using snoc_induction with
  | nil => simp [after, runWith, h0, Unsaved]
  | snoc l z ih =>
    intro hl
    rw [logged_append, logged_cons] at hl
    rw [unsaved_snoc, after_append, ← ih hl.1, hl.2.1]
    exact step_dirty_iff c (after c s l) z.event

theorem automatic_spacing : AutomaticSpacing .correct := by
  intro c t pre x mid y post ht hs hx hr hy ha
  obtain ⟨now, last, hl⟩ := logOf_logged ht
  rw [hs, logged_append, logged_cons, logged_append, logged_cons] at hl
  obtain ⟨-, hx', -, hy', -⟩ := hl
  have h1 := taken_automatic (hy'.symm.trans hy) ha
  have h2 := waited_le (c := c) (y := y) mid (stepWith .correct c (after c (start c now last) pre) x.event)
  rw [step_waited_reset (hx'.symm.trans hx) hr, step_seen] at h2
  simp only [Entry.now] at *
  omega

theorem steady_spacing : SteadySpacing .correct := by
  intro c t pre x mid y post ht hs hm hx hr hy ha
  have h := automatic_spacing c t pre x mid y post ht hs hx hr hy ha
  have hst : Steady (x.now :: (readings mid ++ [y.now])) := by
    rw [hs] at hm
    unfold Steady readings at *
    refine hm.sublist ?_
    simp only [List.map_append, List.map_cons]
    refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
    refine List.Sublist.cons_cons _ (List.Sublist.append (List.Sublist.refl _) ?_)
    simp
  have h2 := travel_steady hst
  simp only [readings, List.map_append, List.map_cons, List.map_nil] at *
  omega

theorem launch_spacing : LaunchSpacing .correct := by
  intro c now last es pre y post hs hm hy ha
  have hl := logged_log c (startWith .correct c now (some last)) es
  rw [hs, logged_append, logged_cons] at hl
  have h1 := taken_automatic (hl.2.1.symm.trans hy) ha
  have h2 := waited_le (c := c) (y := y) pre (startWith .correct c now (some last))
  have hln : last ≤ now := by
    simp only [Steady, List.pairwise_cons] at hm
    exact hm.1 now (by simp)
  have hst : Steady (now :: (readings pre ++ [y.now])) := by
    unfold Steady readings at *
    refine hm.sublist ?_
    simp only [List.map_append, List.map_cons]
    refine List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.append (List.Sublist.refl _) ?_))
    simp
  have h3 := travel_steady hst
  simp only [startWith, Policy.correct, readings, List.map_append, List.map_cons, List.map_nil,
    Entry.now, Option.map_some, Option.getD_some, ite_true] at *
  omega

theorem only_unsaved_changes : OnlyUnsavedChanges .correct := by
  intro c t pre y post ht hs hy
  obtain ⟨now, last, hl⟩ := logOf_logged ht
  rw [hs, logged_append, logged_cons] at hl
  exact (dirty_iff_unsaved rfl pre hl.1).1 (taken_dirty (hl.2.1.symm.trans hy))

theorem forced_always : ForcedAlways .correct := by
  intro c t pre y post ht hs hf hu
  obtain ⟨now, last, hl⟩ := logOf_logged ht
  rw [hs, logged_append, logged_cons] at hl
  exact hl.2.1.trans (taken_forced ((dirty_iff_unsaved rfl pre hl.1).2 hu) hf)

theorem none_taken {l : List Entry} (h : ¬ ∃ z ∈ l, z.taken = true) : ∀ z ∈ l, z.taken = false := by
  intro z hz
  cases hb : z.taken with
  | false => rfl
  | true => exact absurd ⟨z, hz, hb⟩ h

theorem overdue_taken {c : Config} {s : State} {mid : List Entry} {y : Entry} {post : List Entry}
    (hd : s.dirty = true) (hl : Logged c s (mid ++ y :: post)) (hy : y.kind ≠ .edit)
    (hi : c.interval ≤ travel s.seen (readings (mid ++ [y]))) :
    ∃ z ∈ mid ++ [y], z.taken = true := by
  apply Classical.byContradiction
  intro hn
  have hq := none_taken hn
  rw [logged_append, logged_cons] at hl
  have hqm : ∀ z ∈ mid, z.taken = false := fun z hz => hq z (by simp [hz])
  have h1 := quiet_keeps (y := y) mid s hl.1 hqm hd
  have h2 := waited_eq (y := y) mid s hl.1 (fun z hz ht => by simp [hqm z hz] at ht)
  have h3 := taken_ripe (c := c) (e := y.event) h1.1 hy
    (by simp only [Entry.now] at *; omega) (.inr (by simp only [Entry.now] at *; omega))
  have h4 := hq y (by simp)
  rw [hl.2.1, h3] at h4
  exact absurd h4 (by decide)

theorem change_bound : ChangeBound .correct := by
  intro c t pre x mid y post ht hs hx hy hi
  obtain ⟨now, last, hl⟩ := logOf_logged ht
  rw [hs, logged_append, logged_cons] at hl
  exact overdue_taken (step_edit hx) hl.2.2 hy (by rw [step_seen]; exact hi)

theorem step_cannot_block : StepCannotBlock .correct := by
  intro c t pre x before b later y post ht hs hx hy hm hi
  have h2 := travel_steady (t := b.now) (l := readings later) (u := y.now)
    (by simpa [readings] using hm)
  have h3 := travel_append x.now (readings before) b.now (readings later ++ [y.now])
  have h := change_bound c t pre x (before ++ b :: later) y post ht (by simp [hs]) hx hy
    (by
      simp only [readings, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.cons_append] at *
      omega)
  simpa using h

theorem failure_retried : FailureRetried .correct := by
  intro c t pre x mid y post ht hs hx hr hy hi
  obtain ⟨now, last, hl⟩ := logOf_logged ht
  rw [hs, logged_append, logged_cons] at hl
  have hx' := hl.2.1.symm.trans hx
  exact overdue_taken ((step_failed hx' hr).1.trans (taken_dirty hx')) hl.2.2 hy
    (by rw [step_seen]; exact hi)

theorem travel_split (t : Nat) (a : List Nat) (u : Nat) (b : List Nat) :
    travel t (a ++ u :: b) = travel t (a ++ [u]) + travel u b := by
  induction a generalizing t with
  | nil => simp [travel]
  | cons v a ih =>
    simp only [List.cons_append, travel, ih v]
    omega

theorem step_notices {c : Config} {s : State} {e : Event} (hd : s.dirty = true)
    (hk : e.kind.notices = true) (ht : taken .correct c s e = false) :
    (stepWith .correct c s e).wanted = true := by
  unfold stepWith
  cases h : e.kind <;> simp_all [note, advance, Policy.correct, Kind.notices]

theorem trigger_served : TriggerServed .correct := by
  intro c t pre h m0 e m1 x m2 y post ht hs hh hhr hm0 he hx hy hi
  obtain ⟨now, last, hl⟩ := logOf_logged ht
  rw [hs, logged_append, logged_cons, logged_append, logged_cons, logged_append, logged_cons,
    logged_append, logged_cons] at hl
  obtain ⟨-, hh', l0, he', l1, hx', l2, hy', -⟩ := hl
  apply Classical.byContradiction
  intro hn
  have hq := none_taken hn
  have q1 : ∀ z ∈ m1, z.taken = false := fun z hz => hq z (by simp [hz])
  have qx := hq x (by simp)
  have q2 : ∀ z ∈ m2, z.taken = false := fun z hz => hq z (by simp [hz])
  have qy := hq y (by simp)
  generalize after c (start c now last) pre = s at *
  have w0 := step_waited_reset (hh'.symm.trans hh) hhr
  have n0 := step_seen c s h.event
  generalize stepWith .correct c s h.event = s0 at *
  have a0 := waited_eq (y := e) m0 s0 l0 hm0
  generalize after c s0 m0 = s1 at *
  have d1 := step_edit (c := c) (s := s1) he
  have w1 := step_waited_eq (c := c) (s := s1) (e := e.event)
    (fun h => by simp [edit_untaken c s1 e.event he] at h)
  have n1 := step_seen c s1 e.event
  generalize stepWith .correct c s1 e.event = s2 at *
  have k1 := (quiet_keeps (y := x) m1 s2 l1 q1 d1).1
  have a1 := waited_eq (y := x) m1 s2 l1 (fun z hz ht => by simp [q1 z hz] at ht)
  generalize after c s2 m1 = s3 at *
  have tx := hx'.symm.trans qx
  have d3 := (step_quiet k1 tx).1
  have v3 := step_notices k1 hx tx
  have w3 := step_waited_eq (c := c) (s := s3) (e := x.event) (fun h => by simp [tx] at h)
  have n3 := step_seen c s3 x.event
  generalize stepWith .correct c s3 x.event = s4 at *
  have k2 := quiet_keeps (y := y) m2 s4 l2 q2 d3
  have a2 := waited_eq (y := y) m2 s4 l2 (fun z hz ht => by simp [q2 z hz] at ht)
  generalize after c s4 m2 = s5 at *
  have ty := taken_ripe (c := c) (e := y.event) k2.1 hy ?_ (.inl (k2.2.2 v3))
  · simp [hy'.trans ty] at qy
  · simp only [readings, List.map_append, List.map_cons, List.map_nil] at *
    rw [travel_split h.now, travel_split e.now] at hi
    simp only [Entry.now, n0, n1, n3] at *
    omega

theorem step_wanted {c : Config} {s : State} {e : Event} (hi : s.dirty = false → s.wanted = false) :
    ((stepWith .correct c s e).dirty = false → (stepWith .correct c s e).wanted = false) ∧
    ((stepWith .correct c s e).wanted = true → s.wanted = true ∨
      (s.dirty = true ∧ taken .correct c s e = false ∧ e.kind.notices = true)) := by
  unfold stepWith
  cases hd : s.dirty <;> cases hw : s.wanted <;> cases ht : taken .correct c s e <;>
    cases hr : e.result <;> cases hk : e.kind with
    | trigger cause => cases hf : cause.forced <;>
        simp_all [settle, note, advance, Policy.correct, Kind.notices, taken, due]
    | _ => simp_all [settle, note, advance, Policy.correct, Kind.notices, taken, due]

theorem last_seen (c : Config) (s : State) (l : List Entry) (z : Entry) :
    (after c s (l ++ [z])).seen = z.now := by
  rw [after_append]
  exact step_seen c _ z.event

theorem travel_snoc (t : Nat) (a : List Nat) (u v : Nat) :
    travel t (a ++ [u, v]) = travel t (a ++ [u]) + (v - u) := by
  rw [travel_split]
  simp [travel]

theorem step_age {c : Config} {s : State} {e : Event}
    (hd : s.dirty = true) (hn : (stepWith .correct c s e).dirty = true) :
    (stepWith .correct c s e).age = s.age + (e.now - s.seen) := by
  unfold stepWith at *
  cases ht : taken .correct c s e <;> cases hr : e.result <;> cases hk : e.kind <;>
    simp_all [settle, note, advance, Policy.correct]

theorem step_fresh_age {c : Config} {s : State} {e : Event} (hd : s.dirty = false) :
    (stepWith .correct c s e).age = 0 := by
  unfold stepWith
  cases ht : taken .correct c s e <;> cases hr : e.result <;> cases hk : e.kind <;>
    simp_all [settle, note, advance, Policy.correct]

theorem tick_reason_invariant {c : Config} {s : State} (h0 : s.dirty = false)
    (h1 : s.wanted = false) (pre : List Entry) :
    Logged c s pre →
      ((after c s pre).dirty = false → (after c s pre).wanted = false) ∧
      ((after c s pre).dirty = true →
        ∃ a x m, pre = a ++ x :: m ∧ x.kind = .edit ∧ Uncaptured m ∧
          ((after c s pre).wanted = true → ∃ w ∈ m, w.kind.notices = true) ∧
          ∀ now, (after c s pre).age + (now - (after c s pre).seen) =
            travel x.now (readings m ++ [now])) := by
  induction pre using snoc_induction with
  | nil => simp [after, runWith, h0, h1]
  | snoc l z ih =>
    intro hl
    rw [logged_append, logged_cons] at hl
    have hsn := last_seen c s l z
    obtain ⟨i1, i2⟩ := ih hl.1
    have hz := hl.2.1
    rw [after_append] at *
    change _ ∧ ((stepWith .correct c (after c s l) z.event).dirty = true → _)
    change (stepWith .correct c (after c s l) z.event).seen = z.now at hsn
    have hw := step_wanted (c := c) (e := z.event) i1
    refine ⟨hw.1, fun hd => ?_⟩
    change ∃ a x m, _ ∧ _ ∧ _ ∧ ((stepWith .correct c (after c s l) z.event).wanted = true → _) ∧
      ∀ now, (stepWith .correct c (after c s l) z.event).age +
        (now - (stepWith .correct c (after c s l) z.event).seen) = _
    cases hp : (after c s l).dirty with
    | false =>
      have hk := (step_dirty_iff c _ _).1 hd
      simp only [hp, Bool.false_eq_true, false_and, or_false] at hk
      refine ⟨l, z, [], rfl, hk, by simp [Uncaptured], fun h => ?_, fun now => ?_⟩
      · have := hw.2 h
        simp [i1 hp, hp] at this
      · rw [step_fresh_age hp, hsn]
        simp [readings, travel]
    | true =>
      obtain ⟨a, x, m, rfl, hx, hm, hn, ha⟩ := i2 hp
      refine ⟨a, x, m ++ [z], by simp, hx, fun q hq ht => ?_, fun h => ?_, fun now => ?_⟩
      · simp at hq
        rcases hq with hq | rfl
        · exact hm q hq ht
        · rcases (step_dirty_iff c _ _).1 hd with hk | hk
          · rw [hz, edit_untaken _ _ _ hk] at ht
            exact absurd ht (by decide)
          · exact hk.2 (hz.symm.trans ht)
      · rcases hw.2 h with h | h
        · obtain ⟨w, hw1, hw2⟩ := hn h
          exact ⟨w, by simp [hw1], hw2⟩
        · exact ⟨z, by simp, h.2.2⟩
      · rw [step_age hp hd, hsn]
        have := ha z.now
        have t := travel_snoc x.now (readings m) z.now now
        simp only [readings, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.cons_append, List.nil_append] at *
        rw [t, ← this]
        rfl

theorem tick_needs_reason : TickNeedsReason .correct := by
  intro c t pre y post ht hs hk hy
  obtain ⟨now, last, hl⟩ := logOf_logged ht
  rw [hs, logged_append, logged_cons] at hl
  have hy' := hl.2.1.symm.trans hy
  obtain ⟨a, x, m, h1, h2, h3, h4, h5⟩ :=
    (tick_reason_invariant rfl rfl pre hl.1).2 (taken_dirty hy')
  refine ⟨a, x, m, h1, h2, h3, ?_⟩
  have h6 := h5 y.now
  have hd := taken_dirty hy'
  have hk' : y.event.kind = .tick := hk
  generalize after c (start c now last) pre = s at *
  simp [taken, due, hk', advance, Policy.correct, hd] at hy'
  rcases hy'.2 with h | h
  · exact .inl (h4 h)
  · refine .inr ?_
    simp only [readings, List.map_append, List.map_cons, List.map_nil] at *
    simp only [Entry.now] at *
    omega

theorem wake_exact : WakeExact .correct := by
  intro c s
  cases hd : s.dirty with
  | false => simp [wakeWith, hd, taken, due, advance]
  | true =>
    cases hw : s.wanted <;>
      simp [wakeWith, hd, hw, taken, due, advance, ripe, Policy.correct] <;> intro wait <;> omega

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

end AnthologyVersions
