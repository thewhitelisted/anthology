import AnthologyVersions.Cadence

namespace AnthologyVersions

theorem unsaved_iff {c : Config} {a : Launch} {l : List Entry} {s : State} (h : Inv c a l s) :
    Unsaved l ↔ s.dirty = true := by
  constructor
  · rintro ⟨p, x, m, e, h1, h2⟩
    exact (h.upper p x m e h1 h2).1
  · intro hd
    obtain ⟨p, x, m, e, h1, h2, -⟩ := h.first hd
    exact ⟨p, x, m, e, h1, h2⟩

theorem rested_iff {c : Config} {a : Launch} {l : List Entry} {s : State} (h : Inv c a l s)
    (hf : s.flight = none) :
    (RestedSinceAttempts c l ∧ RestedSinceLaunch c a l) ↔ c.interval ≤ s.waited := by
  have ht : total s = s.waited := by simp [total, hf]
  constructor
  · rintro ⟨h1, h2⟩
    rcases h.reach with ⟨p, x, m, e, h3, h4⟩ | ⟨last, h3, h4⟩ | h3
    · have := h1 p x m e h3
      omega
    · have := h2 last h3
      omega
    · omega
  · intro hw
    refine ⟨fun p x m e h3 => ?_, fun last h3 => ?_⟩
    · have := h.low p x m e h3
      omega
    · have := h.lowLaunch last h3
      omega

theorem reason_of {c : Config} {a : Launch} {l : List Entry} {s : State} (h : Inv c a l s)
    (hd : s.dirty = true) (hw : s.wanted = true ∨ c.interval ≤ s.age) : Reason c l := by
  obtain ⟨p, x, m, e, h1, h2, h3, h4⟩ := h.first hd
  exact ⟨p, x, m, e, h1, h2, hw.imp h4 fun h5 => by omega⟩

theorem of_reason {c : Config} {a : Launch} {l : List Entry} {s : State} (h : Inv c a l s)
    (hi : c.interval ≤ s.waited) (hr : Reason c l) :
    s.dirty = true ∧ (s.wanted = true ∨ c.interval ≤ s.age) := by
  obtain ⟨p, x, m, e, h1, h2, h3⟩ := hr
  obtain ⟨g1, g2, g3⟩ := h.upper p x m e h1 h2
  refine ⟨g1, ?_⟩
  rcases h3 with h3 | h3
  · exact (g3 h3).imp id fun g => by omega
  · exact .inr (by omega)

theorem needed_iff (c : Config) (s : State) : needed .correct c s = true ↔
    s.dirty = true ∧ c.interval ≤ s.waited ∧ (s.wanted = true ∨ c.interval ≤ s.age) := by
  simp [needed, ripe, Policy.correct, and_assoc]

theorem begins_trigger {c : Config} {s : State} (hf : s.flight = none) (cause : Cause) :
    beginsWith .correct c s (.trigger cause) =
      if cause = .beforeRestore then some .restorePoint
      else if s.dirty = true ∧ (cause.forced = true ∨ c.interval ≤ s.waited) then some .changes
      else none := by
  cases hc : cause.forced <;> simp [beginsWith, hf, Policy.correct, restorePurpose, ripe, hc]

theorem begins_tick {c : Config} {s : State} (hf : s.flight = none) :
    beginsWith .correct c s .tick = if needed .correct c s = true then some .changes else none := by
  simp [beginsWith, hf]

theorem begins_finished {c : Config} {s : State} (hf : s.flight = none) (o : Outcome) :
    beginsWith .correct c s (.finished o) =
      if s.owedRestore = true then some .restorePoint
      else if s.owed = true ∧ s.dirty = true ∨ needed .correct c s = true then some .changes
      else none := by
  simp only [beginsWith, hf, restorePurpose, Option.isSome_none, Bool.false_and, Bool.or_eq_true,
    Bool.and_eq_true]
  rfl

theorem recorded_correct (s : State) (k : Kind) (purpose : Purpose) :
    recordedWith .correct s k = some purpose ↔
      ∃ o f, k = .finished o ∧ s.flight = some f ∧ f.purpose = purpose ∧ o ≠ .error ∧
        ¬ (purpose = .changes ∧ o = .treeSame) := by
  cases k with
  | finished o =>
    cases hf : s.flight with
    | none => simp [recordedWith, hf]
    | some f =>
      obtain ⟨q, d, g, w⟩ := f
      cases q <;> cases o <;> cases purpose <;> simp [recordedWith, hf, resultOf, Policy.correct]
  | _ => simp [recordedWith]

theorem recorded_rules {l : List Entry} {s : State} {y : Entry} {k : Kind}
    (hk : y.kind = k) (hr : y.recorded = recordedWith .correct s k)
    (hm : y.mayRestore = mayRestoreWith .correct s k)
    (hf : s.flight.map Flight.purpose = inFlight l) (c : Config) (a : Launch) :
    VersionsRecorded c a l y ∧ RestoreNeedsVersion c a l y ∧
    (inFlight l = some .restorePoint → ∀ o ∈ y.kind.outcome?, o ≠ .error →
      y.recorded = some .restorePoint) := by
  unfold VersionsRecorded RestoreNeedsVersion
  rw [hr, hm, hk, ← hf]
  cases k with
  | finished o =>
    cases hfl : s.flight with
    | none => simp [recordedWith, mayRestoreWith, hfl]
    | some f =>
      obtain ⟨q, d, g, w⟩ := f
      cases q <;> cases o <;>
        simp [recordedWith, mayRestoreWith, hfl, resultOf, Policy.correct, Kind.outcome?]
  | _ => simp [recordedWith, mayRestoreWith, Kind.outcome?]

theorem arrive_owed (c : Config) (s : State) (now : Nat) (o : Outcome) :
    (arrive .correct c s ⟨.finished o, now⟩).owed = s.owed ∧
    (arrive .correct c s ⟨.finished o, now⟩).owedRestore = s.owedRestore := by
  cases hf : s.flight with
  | none => simp [arrive, note, advance, hf]
  | some f => cases hr : resultOf .correct f.purpose o <;>
      simp [arrive, note, advance, hf, hr, settle]

theorem obeys_step {c : Config} {a : Launch} {l : List Entry} {s : State} (e : Event)
    (h : Inv c a l s) (ho : OwedInv l s) : Obeys c a l (entryWith .correct c s e) := by
  have hr := inv_arrive (z := { event := e }) h rfl
  obtain ⟨v1, v2, v3⟩ := recorded_rules (y := entryWith .correct c s e) (k := e.kind) rfl rfl rfl
    h.flight c a
  have hA : arrived l (entryWith .correct c s e) = l ++ [{ event := e }] := rfl
  have hb : (entryWith .correct c s e).began =
      beginsWith .correct c (arrive .correct c s e) e.kind := rfl
  have hK : (entryWith .correct c s e).kind = e.kind := rfl
  have hU := unsaved_iff hr
  have hfl : inFlight (l ++ [{ event := e }]) = none ↔ (arrive .correct c s e).flight = none := by
    rw [← hr.flight]
    simp
  have hsnoc : inFlight (l ++ [{ event := e }]) =
      if e.kind.outcome?.isSome then none else inFlight l := by
    rw [inFlight_snoc]
    rfl
  have hrest := fun h1 => rested_iff hr h1
  have hreason := fun h1 h2 => reason_of (c := c) hr h1 h2
  have hreason' := fun h1 h2 => of_reason (c := c) hr h1 h2
  have hown := ho.owed
  have hownR := ho.owedRestore
  have hN := needed_iff c (arrive .correct c s e)
  have hOwed : e.kind.outcome? ≠ none → (arrive .correct c s e).owed = s.owed ∧
      (arrive .correct c s e).owedRestore = s.owedRestore := by
    obtain ⟨k, now⟩ := e
    cases k with
    | finished o => exact fun _ => arrive_owed c s now o
    | _ => exact fun h => absurd rfl h
  have bfly := flying_never_begins (c := c) (s := arrive .correct c s e) e.kind
  have bt := fun h1 cause => begins_trigger (c := c) (s := arrive .correct c s e) h1 cause
  have bk := fun h1 => begins_tick (c := c) (s := arrive .correct c s e) h1
  have bf := fun h1 o => begins_finished (c := c) (s := arrive .correct c s e) h1 o
  have be := edit_never_begins c (arrive .correct c s e)
  generalize arrive .correct c s e = r at *
  generalize entryWith .correct c s e = y at *
  generalize l ++ [{ event := e }] = l' at *
  unfold Obeys EditsNeverTake OneAtATime OnlyUnsavedChanges AutomaticSpacing LaunchSpacing
    TickNeedsReason ForcedAlways DueTriggerTakenAtOnce NeedServedWhenDue ForcedServedAfterFlight
    RestoreAlwaysRecorded OnlyRestoresMark Unforced
  rw [hK] at v3
  rw [hA, hK, hb]
  clear hA hb hK h hr ho
  generalize e.kind = k at *
  cases k with
  | edit =>
    simp [be, Kind.notices, Kind.isForced, Kind.outcome?, v1, v2]
  | trigger cause =>
    simp only [Kind.outcome?, Option.isSome_none, Bool.false_eq_true, ite_false] at hsnoc
    cases hcf : cause.forced <;> cases hrf : r.flight <;>
      simp_all [Kind.notices, Kind.isForced, Kind.outcome?] <;> grind [Cause.forced]
  | tick =>
    simp only [Kind.outcome?, Option.isSome_none, Bool.false_eq_true, ite_false] at hsnoc
    cases hrf : r.flight <;> simp_all [Kind.notices, Kind.isForced, Kind.outcome?] <;> grind
  | finished o =>
    simp only [Kind.outcome?, Option.isSome_some, ite_true] at hsnoc
    have hrf := hfl.1 hsnoc
    simp_all [Kind.notices, Kind.isForced, Kind.outcome?]
    grind

end AnthologyVersions
