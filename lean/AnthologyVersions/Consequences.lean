import AnthologyVersions.Rules

namespace AnthologyVersions

theorem log_events (p : Policy) (c : Config) (s : State) (es : List Event) :
    (logWith p c s es).map Entry.event = es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => simp [logWith, ih, entryWith]

theorem log_obeys_from {c : Config} {a : Launch} {es : List Event} : ∀ {l : List Entry} {s : State},
    Inv c a l s → OwedInv l s → ∀ {pre y post}, logWith .correct c s es = pre ++ y :: post →
      Obeys c a (l ++ pre) y := by
  induction es with
  | nil => intro l s _ _ pre y post e; simp [logWith] at e
  | cons e es ih =>
    intro l s h ho pre y post he
    cases pre with
    | nil =>
      simp [logWith] at he
      rw [← he.1, List.append_nil]
      exact obeys_step e h ho
    | cons z pre =>
      simp [logWith] at he
      have := ih (inv_step e h) (owed_step e h ho) he.2
      rw [← he.1]
      simpa using this

theorem log_obeys {c : Config} {a : Launch} {es : List Event} {pre : List Entry} {y : Entry}
    {post : List Entry} (h : logWith .correct c (startWith .correct c a) es = pre ++ y :: post) :
    Obeys c a pre y := by
  simpa using log_obeys_from (inv_start c a) (owed_start c a) h

theorem rules_unique {c : Config} {a : Launch} {pre : List Entry} {y y' : Entry}
    (h : Obeys c a pre y) (h' : Obeys c a pre y') (e : y.event = y'.event) : y = y' := by
  obtain ⟨ev, b, r, m⟩ := y
  obtain ⟨ev', b', r', m'⟩ := y'
  subst e
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ := h'
  have hr : r = r' := by
    simp only [VersionsRecorded, RestoreAlwaysRecorded, Entry.kind] at h11 h13 g11 g13
    have h15 := h11.2.2
    have g15 := g11.2.2
    clear h11 g11
    cases hf : inFlight pre with
    | none => cases r <;> cases r' <;> simp_all
    | some q =>
      cases q <;> cases hk : ev.kind with
      | finished o => cases o <;> cases r <;> cases r' <;> simp_all [Kind.outcome?]
      | _ => cases r <;> cases r' <;> simp_all [Kind.outcome?]
  have hm : m = m' := by
    simp only [RestoreNeedsVersion] at h14 g14
    rw [← hr, ← h14] at g14
    cases m <;> cases m' <;> simp_all
  have hsnoc : inFlight (arrived pre { event := ev }) =
      if ev.kind.outcome?.isSome then none else inFlight pre := by
    rw [arrived, inFlight_snoc]
    rfl
  have hRU : Reason c (arrived pre { event := ev }) → Unsaved (arrived pre { event := ev }) := by
    rintro ⟨p, x, n, e, h1, h2, -⟩
    exact ⟨p, x, n, e, h1, h2⟩
  have hRO : RestoreOwed pre → Owed pre := by
    rintro ⟨p, x, n, e, h1, h2⟩
    exact ⟨p, x, n, e, by simp [h1, Kind.isForced, Cause.forced], h2⟩
  have hb : b = b' := by
    have A : ∀ r m b, arrived pre { event := ev, began := b, recorded := r, mayRestore := m } =
      arrived pre { event := ev } := fun _ _ _ => rfl
    clear h13 h14 g13 g14 hr hm
    unfold EditsNeverTake OneAtATime OnlyUnsavedChanges AutomaticSpacing LaunchSpacing
      TickNeedsReason ForcedAlways DueTriggerTakenAtOnce NeedServedWhenDue ForcedServedAfterFlight
      RestoreAlwaysRecorded OnlyRestoresMark Unforced at *
    simp only [A, Entry.kind] at *
    cases hk : ev.kind with
    | trigger cause =>
      cases hcf : cause.forced <;> rcases b with _ | _ | _ <;> rcases b' with _ | _ | _ <;>
        simp_all [Kind.notices, Kind.isForced, Kind.outcome?]
    | _ =>
      rcases b with _ | _ | _ <;> rcases b' with _ | _ | _ <;>
        simp_all [Kind.notices, Kind.isForced, Kind.outcome?] <;> grind
  rw [hb, hr, hm]

theorem obeys_fixes {c : Config} {a : Launch} {t : List Entry} : ∀ {l : List Entry} {s : State},
    Inv c a l s → OwedInv l s →
    (∀ pre y post, t = pre ++ y :: post → Obeys c a (l ++ pre) y) →
      t = logWith .correct c s (t.map Entry.event) := by
  induction t with
  | nil => intros; rfl
  | cons y t ih =>
    intro l s h ho hall
    have h1 : y = entryWith .correct c s y.event :=
      rules_unique (by simpa using hall [] y t rfl) (obeys_step y.event h ho) rfl
    have h2 := ih (inv_step y.event h) (owed_step y.event h ho) fun pre z post e => by
      have := hall (y :: pre) z post (by simp [e])
      rw [← h1]
      simpa using this
    simp only [List.map_cons, logWith]
    rw [← h1, ← h2]

theorem rules_fix_the_log : RulesFixTheLog := by
  intro c a t
  constructor
  · intro h
    exact obeys_fixes (inv_start c a) (owed_start c a) fun pre y post e => by
      simpa using h pre y post e
  · intro h pre y post e
    rw [h] at e
    exact log_obeys e

theorem keeps_rules : Keeps .correct Obeys := fun _ _ _ _ _ _ e => log_obeys e

theorem keeps_of {r : Rule} (h : ∀ c a pre y, Obeys c a pre y → r c a pre y) :
    Keeps .correct r := fun c a es pre y post e => h c a pre y (keeps_rules c a es pre y post e)

theorem edits_never_take : Keeps .correct EditsNeverTake := keeps_of fun _ _ _ _ h => h.1

theorem one_at_a_time : Keeps .correct OneAtATime := keeps_of fun _ _ _ _ h => h.2.1

theorem only_unsaved_changes : Keeps .correct OnlyUnsavedChanges :=
  keeps_of fun _ _ _ _ h => h.2.2.1

theorem automatic_spacing : Keeps .correct AutomaticSpacing := keeps_of fun _ _ _ _ h => h.2.2.2.1

theorem launch_spacing : Keeps .correct LaunchSpacing := keeps_of fun _ _ _ _ h => h.2.2.2.2.1

theorem tick_needs_reason : Keeps .correct TickNeedsReason :=
  keeps_of fun _ _ _ _ h => h.2.2.2.2.2.1

theorem forced_always : Keeps .correct ForcedAlways := keeps_of fun _ _ _ _ h => h.2.2.2.2.2.2.1

theorem due_trigger_taken_at_once : Keeps .correct DueTriggerTakenAtOnce :=
  keeps_of fun _ _ _ _ h => h.2.2.2.2.2.2.2.1

theorem need_served_when_due : Keeps .correct NeedServedWhenDue :=
  keeps_of fun _ _ _ _ h => h.2.2.2.2.2.2.2.2.1

theorem forced_served_after_flight : Keeps .correct ForcedServedAfterFlight :=
  keeps_of fun _ _ _ _ h => h.2.2.2.2.2.2.2.2.2.1

theorem restore_always_recorded : Keeps .correct RestoreAlwaysRecorded :=
  keeps_of fun _ _ _ _ h => h.2.2.2.2.2.2.2.2.2.2.1

theorem only_restores_mark : Keeps .correct OnlyRestoresMark :=
  keeps_of fun _ _ _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.1

theorem versions_recorded : Keeps .correct VersionsRecorded :=
  keeps_of fun _ _ _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem restore_needs_version : Keeps .correct RestoreNeedsVersion :=
  keeps_of fun _ _ _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.2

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

theorem travel_later (t : Nat) (p : List Entry) (x : Entry) (m : List Entry) :
    travel x.now (readings m) ≤ travel t (readings (p ++ x :: m)) := by
  simpa [readings] using travel_append t (readings p) x.now (readings m)

theorem steady_spacing : SteadySpacing .correct := by
  intro c a es pre x mid y post e hs hc hu
  have h := (log_obeys (c := c) (a := a) (es := es) (pre := pre ++ x :: mid) (y := y) (post := post) (by simp [e])).2.2.2.1 hu
  have h1 := h pre x (mid ++ [{ event := y.event }]) (by simp [arrived]) hc
  have h2 := travel_steady (t := x.now) (l := readings mid) (u := y.now)
    (by simpa [readings] using hs)
  have h3 : readings (mid ++ [{ event := y.event }]) = readings mid ++ [y.now] := by
    simp [readings, Entry.now]
  rw [h3] at h1
  omega

theorem must_begin {c : Config} {a : Launch} {pre : List Entry} {y : Entry}
    (h : Obeys c a pre y) (hk : y.kind ≠ .edit) (hf : inFlight (arrived pre y) = none)
    (hr : Reason c (arrived pre y)) (h1 : RestedSinceAttempts c (arrived pre y))
    (h2 : RestedSinceLaunch c a (arrived pre y)) : y.began ≠ none := by
  have hu : Unsaved (arrived pre y) := by
    obtain ⟨p, x, n, e, g1, g2, -⟩ := hr
    exact ⟨p, x, n, e, g1, g2⟩
  obtain ⟨-, -, -, -, -, -, g1, g2, g3, -⟩ := h
  have hp : y.kind.outcome? = none → inFlight pre = none := by
    intro ho
    have ho' : ({ event := y.event } : Entry).kind.outcome? = none := ho
    simpa [arrived, inFlight_snoc, inFlightStep, ho'] using hf
  cases hy : y.kind with
  | edit => exact absurd hy hk
  | trigger cause =>
    have hp := hp (by simp [hy, Kind.outcome?])
    cases hc : cause.forced with
    | true => exact g1 (by simp [hy, Kind.isForced, hc]) hp hu
    | false => exact g2 (by simp [hy, Kind.notices, hc]) hp hu h1 h2
  | tick => exact g3 (.inl hy) hf hr h1 h2
  | finished o => exact g3 (.inr (by simp [hy, Kind.outcome?])) hf hr h1 h2

theorem rested_of_quiet {c : Config} {pre : List Entry} {x : Entry} {m : List Entry}
    (hq : Quiet m) (hi : c.interval ≤ travel x.now (readings m)) :
    RestedSinceAttempts c (pre ++ x :: m) := by
  intro p w n e hc
  rcases List.append_eq_append_iff.1 e with ⟨k, rfl, h2⟩ | ⟨k, rfl, h2⟩
  · cases k with
    | nil =>
      simp at h2
      rw [← h2.1, ← h2.2]
      exact hi
    | cons b k =>
      simp at h2
      exact absurd (hq w (by simp [h2.2])) hc.1
  · cases k with
    | nil =>
      simp at h2
      rw [h2.1, h2.2]
      exact hi
    | cons b k =>
      simp at h2
      rw [h2.1, h2.2] at *
      exact Nat.le_trans hi (travel_later _ k x m)

theorem launch_of_late {c : Config} {a : Launch} {pre : List Entry} {x : Entry} {m : List Entry}
    (hi : c.interval ≤ travel x.now (readings m)) : RestedSinceLaunch c a (pre ++ x :: m) := by
  intro last _
  have := travel_later a.now pre x m
  omega

theorem fold_quiet {f : Fate} (hf : f ≠ .held) {m : List Entry} (h : Quiet m) :
    m.foldl fateStep f = f := by
  induction m with
  | nil => rfl
  | cons z m ih =>
    have h1 : fateStep f z = f := by
      rw [fateStep_quiet (h z (by simp))]
      cases f <;> first | rfl | exact absurd rfl hf
    rw [List.foldl_cons, h1]
    exact ih fun w hw => h w (by simp [hw])

theorem fold_held_open {m : List Entry} (h : Quiet m) (ho : outcomeOf m = none) :
    m.foldl fateStep .held = .held := by
  induction m with
  | nil => rfl
  | cons z m ih =>
    cases hk : z.kind.outcome? with
    | some o => simp [outcomeOf, hk] at ho
    | none =>
      have h1 : fateStep .held z = .held := by rw [fateStep_quiet (h z (by simp)), hk]; rfl
      rw [List.foldl_cons, h1]
      exact ih (fun w hw => h w (by simp [hw])) (by simpa [outcomeOf, hk] using ho)

theorem fold_held_failed {m : List Entry} (h : Quiet m) (ho : outcomeOf m = some .error) :
    m.foldl fateStep .held = .unsaved := by
  induction m with
  | nil => simp [outcomeOf] at ho
  | cons z m ih =>
    have hm : Quiet m := fun w hw => h w (by simp [hw])
    cases hk : z.kind.outcome? with
    | some o =>
      simp [outcomeOf, hk] at ho
      have h1 : fateStep .held z = .unsaved := by
        rw [fateStep_quiet (h z (by simp)), hk, ho]; rfl
      rw [List.foldl_cons, h1]
      exact fold_quiet (by simp) hm
    | none =>
      have h1 : fateStep .held z = .held := by rw [fateStep_quiet (h z (by simp)), hk]; rfl
      rw [List.foldl_cons, h1]
      exact ih hm (by simpa [outcomeOf, hk] using ho)

theorem quiet_arrived {m : List Entry} {y : Entry} (h : Quiet (m ++ [y])) :
    Quiet (m ++ [{ event := y.event }]) := by
  intro z hz
  simp at hz
  rcases hz with hz | rfl
  · exact h z (by simp [hz])
  · rfl

theorem change_bound : ChangeBound .correct := by
  intro c a es pre x mid y post e hx hy hf hi hq
  have ho := log_obeys (c := c) (a := a) (es := es) (pre := pre ++ x :: mid) (y := y) (post := post) (by simp [e])
  have hA : arrived (pre ++ x :: mid) y = pre ++ x :: (mid ++ [{ event := y.event }]) := by
    simp [arrived]
  have hq' := quiet_arrived hq
  have hi' : c.interval ≤ travel x.now (readings (mid ++ [{ event := y.event }])) := by
    simpa [readings, Entry.now] using hi
  refine must_begin ho hy hf ?_ ?_ ?_ (hq y (by simp))
  · rw [hA]
    exact ⟨pre, x, _, rfl, hx, fold_quiet (by simp) hq', .inr hi'⟩
  · rw [hA]
    exact rested_of_quiet hq' hi'
  · rw [hA]
    exact launch_of_late hi'

theorem step_cannot_block : StepCannotBlock .correct := by
  intro c a es pre x before b later y post e hx hy hf hs hi
  have h2 := travel_steady (t := b.now) (l := readings later) (u := y.now)
    (by simpa [readings] using hs)
  have h3 := travel_append x.now (readings before) b.now (readings later ++ [y.now])
  have h := change_bound c a es pre x (before ++ b :: later) y post (by simp [e]) hx hy hf
    (by
      simp only [readings, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.cons_append] at *
      omega)
  simpa using h

theorem trigger_served : TriggerServed .correct := by
  intro c a es pre x m1 w m2 y post e hx hw hy hf h1 h2 hq
  have ho := log_obeys (c := c) (a := a) (es := es) (pre := pre ++ x :: (m1 ++ w :: m2)) (y := y) (post := post) (by simp [e])
  refine must_begin ho (by simp [hy]) hf ?_ h1 h2 (hq y (by simp))
  refine ⟨pre, x, m1 ++ w :: (m2 ++ [{ event := y.event }]), by simp [arrived], hx, ?_,
    .inl ⟨w, by simp, hw⟩⟩
  have hq' := quiet_arrived (m := m1 ++ w :: m2) (y := y) (by simpa using hq)
  exact fold_quiet (by simp) (by simpa using hq')

theorem held_edit {c : Config} {a : Launch} {pre : List Entry} {x : Entry} (h : Obeys c a pre x)
    (hb : x.began ≠ none) (hu : Unsaved (arrived pre x)) :
    ∃ p e n, pre = p ++ e :: n ∧ e.kind = .edit ∧ fate (n ++ [x]) = .held := by
  rcases someSplit_snoc.1 hu with ⟨h1, -⟩ | ⟨p, e, n, h1, h2, h3⟩
  · exact absurd (h.1 h1) hb
  · refine ⟨p, e, n, h1, h2, ?_⟩
    rw [fate_snoc] at h3 ⊢
    rw [fateStep_quiet rfl] at h3
    have h4 : x.kind.outcome? = ({ event := x.event } : Entry).kind.outcome? := rfl
    rw [fateStep, h4, h3]
    cases hx : x.began with
    | none => exact absurd hx hb
    | some q => rfl

theorem failure_retried : FailureRetried .correct := by
  intro c a es pre x mid y post e hb hu ho hy hi hq
  obtain ⟨p, d, n, rfl, h1, h2⟩ := held_edit (log_obeys e) hb hu
  have hA : arrived ((p ++ d :: n) ++ x :: mid) y =
      (p ++ d :: n) ++ x :: (mid ++ [{ event := y.event }]) := by simp [arrived]
  have hq' := quiet_arrived hq
  have hi' : c.interval ≤ travel x.now (readings (mid ++ [{ event := y.event }])) := by
    simpa [readings, Entry.now] using hi
  have ho' : outcomeOf (mid ++ [{ event := y.event }]) = some .error := by
    simpa [outcomeOf, List.findSome?_append, Entry.kind] using ho
  have hfin : ∀ (m : List Entry) (q : Option Purpose), Quiet m → outcomeOf m ≠ none →
      m.foldl inFlightStep q = none := by
    intro m
    induction m with
    | nil => intro q _ h; simp [outcomeOf] at h
    | cons z m ih =>
      intro q hm h
      have hz := hm z (by simp)
      have hm' : Quiet m := fun w hw => hm w (by simp [hw])
      by_cases h5 : outcomeOf m = none
      · have h6 : z.kind.outcome?.isSome = true := by
          cases h7 : z.kind.outcome? with
          | none => simp [outcomeOf, h7] at h h5; exact absurd h5 (by simpa using h)
          | some o => rfl
        have h8 : inFlightStep q z = none := by simp [inFlightStep, hz, h6]
        rw [List.foldl_cons, h8]
        clear h h5 ih
        induction m with
        | nil => rfl
        | cons w m ih =>
          have h9 : inFlightStep none w = none := by
            simp [inFlightStep, hm' w (by simp)]
          rw [List.foldl_cons, h9]
          exact ih (fun v hv => hm v (by simp at hv ⊢; rcases hv with h | h <;> simp [h]))
            (fun v hv => hm' v (by simp [hv]))
      · rw [List.foldl_cons]
        exact ih _ hm' h5
  have hobs := log_obeys (c := c) (a := a) (es := es) (pre := (p ++ d :: n) ++ x :: mid) (y := y) (post := post) (by simp [e])
  refine must_begin hobs hy ?_ ?_ ?_ ?_ (hq y (by simp))
  · rw [hA]
    have : inFlight ((p ++ d :: n) ++ x :: (mid ++ [{ event := y.event }])) =
        (mid ++ [({ event := y.event } : Entry)]).foldl inFlightStep (inFlight ((p ++ d :: n) ++ [x])) := by
      simp [inFlight, List.foldl_append]
    rw [this]
    exact hfin _ _ hq' (by simp [ho'])
  · rw [hA]
    refine ⟨p, d, n ++ x :: (mid ++ [{ event := y.event }]), by simp, h1, ?_, .inr ?_⟩
    · have : fate (n ++ x :: (mid ++ [{ event := y.event }])) =
          (mid ++ [({ event := y.event } : Entry)]).foldl fateStep (fate (n ++ [x])) := by
        simp [fate, List.foldl_append]
      rw [this, h2]
      exact fold_held_failed hq' ho'
    · exact Nat.le_trans hi' (travel_later _ n x _)
  · rw [hA]
    exact rested_of_quiet hq' hi'
  · rw [hA]
    exact launch_of_late hi'

theorem flight_goes_on {c : Config} {a : Launch} {es : List Event} {pre : List Entry} {x : Entry}
    (hb : x.began ≠ none) (mid : List Entry) : ∀ post,
    logWith .correct c (startWith .correct c a) es = pre ++ x :: (mid ++ post) →
    outcomeOf mid = none → inFlight (pre ++ x :: mid) ≠ none ∧ Quiet mid := by
  have h : ∀ r : List Entry, ∀ post,
      logWith .correct c (startWith .correct c a) es = pre ++ x :: (r.reverse ++ post) →
      outcomeOf r.reverse = none → inFlight (pre ++ x :: r.reverse) ≠ none ∧ Quiet r.reverse := by
    intro r
    induction r with
    | nil =>
      intro post _ _
      refine ⟨?_, by simp [Quiet]⟩
      simp only [List.reverse_nil, inFlight_snoc, inFlightStep]
      cases hx : x.began <;> simp_all
    | cons z r ih =>
      intro post e ho
      simp only [List.reverse_cons] at *
      rw [outcomeOf_snoc] at ho
      simp at ho
      obtain ⟨h1, h2⟩ := ih (z :: post) (by simpa using e) ho.1
      have hz := (log_obeys (c := c) (a := a) (es := es) (pre := pre ++ x :: r.reverse) (y := z) (post := post)
        (by simpa using e)).2.1
      have ho' : ({ event := z.event } : Entry).kind.outcome? = none := ho.2
      have h3 := hz (by
        rw [arrived, inFlight_snoc]
        simpa [inFlightStep, ho'] using h1)
      refine ⟨?_, ?_⟩
      · rw [← List.cons_append, ← List.append_assoc, inFlight_snoc]
        simpa [inFlightStep, h3, ho.2] using h1
      · intro w hw
        simp at hw
        rcases hw with hw | rfl
        · exact h2 w (by simp [hw])
        · exact h3
  intro post
  simpa using h mid.reverse post

theorem landed {l m : List Entry} {f y : Entry} (ho : f.kind.outcome? ≠ none)
    (hq : Quiet (f :: (m ++ [y]))) :
    inFlight (l ++ f :: m) = none := by
  have h1 : inFlight (l ++ [f]) = none := by
    rw [inFlight_snoc]
    simp [inFlightStep, hq f (by simp), Option.isSome_iff_ne_none, ho]
  have h2 : ∀ m : List Entry, Quiet m → m.foldl inFlightStep none = none := by
    intro m
    induction m with
    | nil => intro _; rfl
    | cons z m ih =>
      intro h
      have : inFlightStep none z = none := by simp [inFlightStep, h z (by simp)]
      rw [List.foldl_cons, this]
      exact ih fun w hw => h w (by simp [hw])
  have h3 : inFlight (l ++ f :: m) = m.foldl inFlightStep (inFlight (l ++ [f])) := by
    simp [inFlight, List.foldl_append]
  rw [h3, h1]
  exact h2 m fun w hw => hq w (by simp [hw])

theorem edit_during_flight_kept : EditDuringFlightKept .correct := by
  intro c a es pre x m1 d m2 f m3 y post e hb ho hd hf hy hq
  have hg := (flight_goes_on (c := c) (a := a) (es := es) (pre := pre) hb (m1 ++ d :: m2) (f :: (m3 ++ y :: post)) (by simp [e]) ho).2
  have hobs := log_obeys (c := c) (a := a) (es := es) (pre := pre ++ x :: (m1 ++ d :: (m2 ++ f :: m3))) (y := y) (post := post)
    (by simp [e])
  refine hobs.2.2.2.2.2.2.1 hy ?_ ?_ (hq y (by simp))
  · have := landed (l := pre ++ x :: (m1 ++ d :: m2)) hf hq
    simpa using this
  · refine ⟨pre ++ x :: m1, d, m2 ++ f :: (m3 ++ [{ event := y.event }]), by simp [arrived], hd, ?_⟩
    refine fold_quiet (by simp) fun w hw => ?_
    have hq' := quiet_arrived (m := f :: m3) (y := y) (by simpa using hq)
    simp only [List.mem_append] at hw
    rcases hw with hw | hw
    · exact hg w (by simp [hw])
    · exact hq' w (by simpa using hw)

theorem failed_flight_keeps_old_edits : FailedFlightKeepsOldEdits .correct := by
  intro c a es pre x mid f m3 y post e hb hu ho hf hy hq
  have hg := (flight_goes_on hb mid (f :: (m3 ++ y :: post)) e ho).2
  obtain ⟨p, d, n, rfl, h1, h2⟩ := held_edit (log_obeys e) hb hu
  have hobs := log_obeys (c := c) (a := a) (es := es) (pre := (p ++ d :: n) ++ x :: (mid ++ f :: m3)) (y := y) (post := post)
    (by simp [e])
  refine hobs.2.2.2.2.2.2.1 hy ?_ ?_ (hq y (by simp))
  · have := landed (l := (p ++ d :: n) ++ x :: mid) (by simp [hf, Kind.outcome?]) hq
    simpa using this
  · refine ⟨p, d, n ++ x :: (mid ++ f :: (m3 ++ [{ event := y.event }])), by simp [arrived], h1, ?_⟩
    have hq' := quiet_arrived (m := f :: m3) (y := y) (by simpa using hq)
    have h3 : fate (n ++ x :: (mid ++ f :: (m3 ++ [{ event := y.event }]))) =
        (f :: m3 ++ [({ event := y.event } : Entry)]).foldl fateStep
          (mid.foldl fateStep (fate (n ++ [x]))) := by
      simp [fate, List.foldl_append]
    rw [h3, h2, fold_held_open hg ho]
    exact fold_held_failed hq' (by simp [outcomeOf, hf, Kind.outcome?])

theorem wake_exact : WakeExact .correct := by
  intro c s hf
  have hr : ∀ now, (arrive .correct c s ⟨.tick, now⟩).flight = none := fun _ => hf
  have hb : ∀ now, (entryWith .correct c s ⟨.tick, now⟩).began =
      if needed .correct c (arrive .correct c s ⟨.tick, now⟩) = true then some .changes else none :=
    fun now => begins_tick (hr now)
  cases hd : s.dirty with
  | false =>
    simp [wakeWith, hd, hb, needed_iff, arrive, note, advance]
  | true =>
    have hwk : wakeWith .correct c s = some (if s.wanted then c.interval - s.waited
        else max (c.interval - s.waited) (c.interval - s.age)) := by
      simp [wakeWith, hd, hf, Policy.correct]
    simp only [hwk]
    intro wait
    have hn := needed_iff c (arrive .correct c s ⟨.tick, s.seen + wait⟩)
    have h1 : (arrive .correct c s ⟨.tick, s.seen + wait⟩).waited = s.waited + wait := by
      simp [arrive, note, advance, Policy.correct]
    have h2 : (arrive .correct c s ⟨.tick, s.seen + wait⟩).age = s.age + wait := by
      simp [arrive, note, advance, hd]
    have h3 : (arrive .correct c s ⟨.tick, s.seen + wait⟩).wanted = s.wanted := rfl
    have h4 : (arrive .correct c s ⟨.tick, s.seen + wait⟩).dirty = true := hd
    rw [h1, h2, h3, h4] at hn
    rw [hb]
    have h5 : ∀ b : Bool, (if b = true then some Purpose.changes else none) ≠ none ↔ b = true := by
      decide
    rw [h5, hn]
    cases s.wanted <;> simp <;> omega

end AnthologyVersions
