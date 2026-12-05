import StrataAgenda.Refinement

namespace StrataAgenda

open Strata

theorem agenda_partition : Partition agenda := agenda_partition_proof

theorem agenda_section_rules : SectionRules agenda := agenda_section_rules_proof

theorem agenda_sorted : Sorted agenda := agenda_sorted_proof

theorem agenda_perm_invariant : PermInvariant agenda := agenda_perm_invariant_proof

theorem agenda_forward_monotone : ForwardMonotone agenda := agenda_forward_monotone_proof

theorem agenda_moves_only_across_boundary : MovesOnlyAcrossBoundary agenda :=
  agenda_moves_only_proof

theorem index_correct : IndexCorrect {} := by
  intro init t0 ops hw
  have h := rel_run hw t0
  refine ⟨?_, h.store, h.today⟩
  rw [view_eq h.core.sec h.locs, h.store, h.today]

theorem optimistic_refusal {i : Index} {s : State} (h : Rel i s) (loc : Loc) (a : Action) :
    (i.optimistic Cfg0 loc a).refusal = (actOn true true s.display s.today loc a).refusal := by
  cases ha : actOn true true s.display s.today loc a with
  | refused r =>
    rw [optimistic_refused h ha]
    rfl
  | updated t' =>
    obtain ⟨_, _, _, _, ho⟩ := optimistic_updated h ha
    rw [ho]
    rfl

theorem actOn_refusal {D : List Task} (hD : D.Pairwise LocNe) (today : Date) (loc : Loc)
    (a : Action) (r : Refusal) (hr : r ≠ .notOnAgenda) :
    (actOn true true D today loc a).refusal = some r ↔
      ∃ t ∈ D, t.loc = loc ∧ t.status = .open_ ∧ (applyAction true true today t a).refusal = some r := by
  unfold actOn
  rcases hf : D.find? (fun x => x.loc == loc) with _ | t
  · rw [hf]
    simp only [Local.refusal, Option.some.injEq]
    constructor
    · intro e
      exact absurd e.symm hr
    · rintro ⟨t, ht, hl, _⟩
      have := List.find?_eq_none.mp hf t ht
      simp [hl] at this
  · have htm := List.mem_of_find?_eq_some hf
    have htl : t.loc = loc := by simpa using List.find?_some hf
    rw [hf]
    simp only
    constructor
    · intro e
      split at e
      · simp [Local.refusal] at e
        exact absurd e.symm hr
      · rename_i hs
        exact ⟨t, htm, htl, by simpa using hs, e⟩
    · rintro ⟨u, hu, hul, hus, he⟩
      have hut : u = t := eq_of_loc hD hu htm (hul.trans htl.symm)
      subst hut
      simp [hus, he]

theorem rpm_iff (today : Date) (t : Task) (a : Action) :
    (applyAction true true today t a).refusal = some .repeatPastMax ↔
      a = .done ∧ ∃ r, t.rule = some r ∧
        (overflows (advance ⟨t.sched, t.due⟩ r today).sched = true ∨
          overflows (advance ⟨t.sched, t.due⟩ r today).due = true) := by
  cases a <;> simp only [applyAction, reduceCtorEq, false_and, iff_false, true_and]
  · cases hr : t.rule with
    | none => simp [Local.refusal]
    | some r =>
      simp only [Bool.true_and, Option.some.injEq, exists_eq_left']
      split <;> simp_all [Local.refusal]
  · simp [Local.refusal]
  · split <;> simp [Local.refusal]
  · simp [Local.refusal]
  · split <;> simp [Local.refusal]
  · split <;> simp [Local.refusal]

theorem dpm_iff (today : Date) (t : Task) (a : Action) :
    (applyAction true true today t a).refusal = some .deferPastMax ↔
      a = .deferDay ∧ overflows (some (nextDay (deferBase today t))) = true := by
  cases a <;> simp only [applyAction, reduceCtorEq, false_and, iff_false, true_and]
  · cases t.rule with
    | none => simp [Local.refusal]
    | some r => simp only; split <;> simp [Local.refusal]
  · simp [Local.refusal]
  · split <;> simp_all [Local.refusal]
  · simp [Local.refusal]
  · split <;> simp [Local.refusal]
  · split <;> simp [Local.refusal]

theorem refusal_exact : RefusalExact {} := by
  intro init t0 ops loc a hw
  have h := rel_run hw t0
  have hD := display_locs h.disk
  rw [optimistic_refusal h, actOn_refusal hD _ _ _ _ (by decide),
    actOn_refusal hD _ _ _ _ (by decide)]
  refine ⟨?_, ?_⟩ <;> simp only [rpm_iff, dpm_iff] <;> first | trivial | exact Iff.rfl

theorem wf_append_act {init : List Task} {ops : List Op} (hw : wf init ops = true) (loc : Loc)
    (a : Action) : wf init (ops ++ [.act loc a]) = true := by
  unfold wf at *
  simp_all [List.all_append, opWF]

theorem specRun_append (init : List Task) (t0 : Date) (ops more : List Op) :
    specRun init t0 (ops ++ more) = more.foldl specStep (specRun init t0 ops) := by
  simp [specRun, List.foldl_append]

theorem act_step {s : State} {loc : Loc} {a : Action} {t' : Task}
    (ha : actOn true true s.display s.today loc a = .updated t') :
    specStep s (.act loc a) =
      { s with pending := s.pending ++ [⟨s.nextId, t'⟩], nextId := s.nextId + 1 } := by
  simp [specStep, ha]

theorem success_view : SuccessView {} := by
  intro init t0 ops loc a t' hw ha
  have h := rel_run hw t0
  have h' := rel_run (wf_append_act hw loc a) t0
  have hs : specRun init t0 (ops ++ [.act loc a]) =
      { specRun init t0 ops with
        pending := (specRun init t0 ops).pending ++ [⟨(specRun init t0 ops).nextId, t'⟩],
        nextId := (specRun init t0 ops).nextId + 1 } := by
    rw [specRun_append]
    exact act_step ha
  have hd : (specRun init t0 (ops ++ [.act loc a])).display =
      replaceLoc (specRun init t0 ops).display t' := by
    rw [hs]
    show List.foldl _ _ (_ ++ _) = _
    rw [List.foldl_append]
    rfl
  have ht : (specRun init t0 (ops ++ [.act loc a])).today = (specRun init t0 ops).today := by
    rw [hs]
  refine ⟨?_, by rw [h'.store, hd], by rw [view_eq h'.core.sec h'.locs, h'.store, h'.today, hd, ht]⟩
  have := optimistic_refusal h loc a
  rw [ha] at this
  revert this
  cases (run {} init t0 ops).optimistic {} loc a <;> simp [WriteBack.refusal, WriteBack.isApplied, Local.refusal]

theorem specStep_ids {s : State} (h : ∀ p ∈ s.pending, p.id < s.nextId) (op : Op) :
    ∀ p ∈ (specStep s op).pending, p.id < (specStep s op).nextId := by
  cases op with
  | file f ts =>
    intro p hp
    exact h p (List.mem_filter.mp hp).1
  | date d => exact h
  | act loc a =>
    simp only [specStep]
    split
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact Nat.lt_succ_of_lt (h p hp)
      · rw [List.mem_singleton] at hp
        subst hp
        exact Nat.lt_succ_self _
    · exact h
  | resolve k o =>
    cases o with
    | fail =>
      intro p hp
      exact h p (List.mem_filter.mp hp).1
    | ok f ts =>
      intro p hp
      exact h p (List.mem_filter.mp (List.mem_filter.mp hp).1).1

theorem spec_ids (init : List Task) (t0 : Date) (ops : List Op) :
    ∀ p ∈ (specRun init t0 ops).pending, p.id < (specRun init t0 ops).nextId := by
  unfold specRun
  have base : ∀ p ∈ (initState init t0).pending, p.id < (initState init t0).nextId := by
    intro p hp
    cases hp
  generalize initState init t0 = s at base
  induction ops generalizing s with
  | nil => exact base
  | cons op ops ih => exact ih _ (specStep_ids base op)

structure SimR (n : Nat) (q : Pending) (a b : State) : Prop where
  disk : a.disk = b.disk
  today : a.today = b.today
  pend : a.pending = b.pending ∨ a.pending = b.pending ++ [q]
  ids : ∀ p ∈ b.pending, p.id < n

theorem simR_step {n : Nat} {q : Pending} {a b : State} (h : SimR n q a b) (op : Op)
    (hop : op.isFileOrDate = true) : SimR n q (specStep a op) (specStep b op) := by
  cases op with
  | file f ts =>
    refine ⟨by simp [specStep, State.applyFile, h.disk], h.today, ?_,
      fun p hp => h.ids p (List.mem_filter.mp hp).1⟩
    simp only [specStep, State.applyFile]
    rcases h.pend with e | e
    · exact Or.inl (by rw [e])
    · rw [e, List.filter_append]
      by_cases hq : (q.row.loc.path != f) = true
      · exact Or.inr (by simp [hq])
      · exact Or.inl (by simp at hq; simp [hq])
  | date d => exact ⟨h.disk, rfl, h.pend, h.ids⟩
  | act loc a => cases hop
  | resolve k o => cases hop

theorem simR_mid {n : Nat} {q : Pending} {a b : State} (h : SimR n q a b) (mid : List Op)
    (hm : mid.all Op.isFileOrDate = true) :
    SimR n q (mid.foldl specStep a) (mid.foldl specStep b) := by
  induction mid generalizing a b with
  | nil => exact h
  | cons op ops ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hm
    exact ih (simR_step h op hm.1) hm.2

theorem simR_drop {n : Nat} {t' : Task} {a b : State} (h : SimR n ⟨n, t'⟩ a b) :
    a.pending.filter (fun p => p.id != n) = b.pending := by
  have hb : b.pending.filter (fun p => p.id != n) = b.pending := by
    rw [List.filter_eq_self]
    intro p hp
    have := h.ids p hp
    simp
    omega
  rcases h.pend with e | e
  · rw [e, hb]
  · rw [e, List.filter_append, hb]
    simp

theorem act_sim {init : List Task} {t0 : Date} {ops : List Op} {loc : Loc} {a : Action} {t' : Task}
    (ha : actOn true true (specRun init t0 ops).display (specRun init t0 ops).today loc a =
      .updated t') (mid : List Op) (hm : mid.all Op.isFileOrDate = true) :
    SimR (specRun init t0 ops).nextId ⟨(specRun init t0 ops).nextId, t'⟩
      (mid.foldl specStep (specStep (specRun init t0 ops) (.act loc a)))
      (specRun init t0 (ops ++ mid)) := by
  rw [specRun_append]
  refine simR_mid ⟨?_, ?_, ?_, spec_ids init t0 ops⟩ mid hm
  · rw [act_step ha]
  · rw [act_step ha]
  · rw [act_step ha]
    exact Or.inr rfl

theorem wf_mid {init : List Task} {ops mid : List Op} (hw : wf init (ops ++ mid) = true)
    (extra : List Op) (he : extra.all opWF = true) (loc : Loc) (a : Action) :
    wf init (ops ++ .act loc a :: mid ++ extra) = true := by
  unfold wf at *
  simp_all [List.all_append, opWF]

theorem specStep_fail (s : State) (k : Nat) :
    specStep s (.resolve k .fail) = { s with pending := s.pending.filter (fun p => p.id != k) } := rfl

theorem specStep_ok (s : State) (k f : Nat) (ts : List Task) :
    specStep s (.resolve k (.ok f ts)) =
      ({ s with pending := s.pending.filter (fun p => p.id != k) } : State).applyFile f ts := rfl

theorem fail_revert_exact : FailRevertExact {} := by
  intro init t0 ops mid loc a t' hw hm ha
  have h := rel_run (wf_mid hw [.resolve (specRun init t0 ops).nextId .fail] rfl loc a) t0
  have hsim := act_sim ha mid hm
  have hs : specRun init t0 (ops ++ .act loc a :: mid ++ [.resolve (specRun init t0 ops).nextId .fail]) =
      { mid.foldl specStep (specStep (specRun init t0 ops) (.act loc a)) with
        pending := (specRun init t0 (ops ++ mid)).pending } := by
    rw [show ops ++ .act loc a :: mid ++ [.resolve (specRun init t0 ops).nextId .fail] =
      ops ++ (.act loc a :: (mid ++ [.resolve (specRun init t0 ops).nextId .fail])) by simp,
      specRun_append]
    simp only [List.foldl_cons, List.foldl_append, List.foldl_nil]
    rw [specStep_fail, simR_drop hsim]
  have hd : (specRun init t0 (ops ++ .act loc a :: mid ++
      [.resolve (specRun init t0 ops).nextId .fail])).display = (specRun init t0 (ops ++ mid)).display := by
    rw [hs]
    unfold State.display
    simp only
    rw [hsim.disk]
  have ht : (specRun init t0 (ops ++ .act loc a :: mid ++
      [.resolve (specRun init t0 ops).nextId .fail])).today = (specRun init t0 (ops ++ mid)).today := by
    rw [hs]
    exact hsim.today
  exact ⟨by rw [view_eq h.core.sec h.locs, h.store, h.today, hd, ht], by rw [h.store, hd]⟩

theorem success_reparse : SuccessReparse {} := by
  intro init t0 ops mid loc a t' f ts hw hm ha
  have hw0 : wf init (ops ++ mid) = true := by
    unfold wf at *
    simp_all [List.all_append]
  have hf : fileWF f ts = true := by
    unfold wf at hw
    simp_all [List.all_append, opWF]
  have h := rel_run (wf_mid hw0 [.resolve (specRun init t0 ops).nextId (.ok f ts)]
    (by simp [opWF, hf]) loc a) t0
  have hsim := act_sim ha mid hm
  have hs : specRun init t0 (ops ++ .act loc a :: mid ++
      [.resolve (specRun init t0 ops).nextId (.ok f ts)]) =
      ({ mid.foldl specStep (specStep (specRun init t0 ops) (.act loc a)) with
        pending := (specRun init t0 (ops ++ mid)).pending } : State).applyFile f ts := by
    rw [show ops ++ .act loc a :: mid ++ [.resolve (specRun init t0 ops).nextId (.ok f ts)] =
      ops ++ (.act loc a :: (mid ++ [.resolve (specRun init t0 ops).nextId (.ok f ts)])) by simp,
      specRun_append]
    simp only [List.foldl_cons, List.foldl_append, List.foldl_nil]
    rw [specStep_ok, simR_drop hsim]
  have hs2 : specRun init t0 (ops ++ mid ++ [.file f ts]) =
      (specRun init t0 (ops ++ mid)).applyFile f ts := by
    rw [specRun_append]
    rfl
  have hd : (specRun init t0 (ops ++ .act loc a :: mid ++
      [.resolve (specRun init t0 ops).nextId (.ok f ts)])).display =
      (specRun init t0 (ops ++ mid ++ [.file f ts])).display := by
    rw [hs, hs2]
    unfold State.display State.applyFile
    simp only
    rw [hsim.disk]
  have ht : (specRun init t0 (ops ++ .act loc a :: mid ++
      [.resolve (specRun init t0 ops).nextId (.ok f ts)])).today =
      (specRun init t0 (ops ++ mid ++ [.file f ts])).today := by
    rw [hs, hs2]
    exact hsim.today
  exact ⟨by rw [view_eq h.core.sec h.locs, h.store, h.today, hd, ht], by rw [h.store, hd]⟩

theorem fail_revert_after_date : FailRevertAfterDate {} := by
  intro init t0 ops loc a t' d hw ha
  have hw' : wf init (ops ++ [.date d]) = true := by
    unfold wf at *
    simp_all [List.all_append, opWF]
  have := fail_revert_exact init t0 ops [.date d] loc a t' hw' rfl ha
  have e : ops ++ .act loc a :: [.date d] ++ [.resolve (specRun init t0 ops).nextId .fail] =
      ops ++ [.act loc a, .date d, .resolve (specRun init t0 ops).nextId .fail] := by simp
  rw [e] at this
  have hs : specRun init t0 (ops ++ [.date d]) = { specRun init t0 ops with today := d } := by
    rw [specRun_append]
    rfl
  rw [hs] at this
  exact ⟨this.2, this.1⟩

theorem deferBase_eq (today : Date) (t : Task) :
    deferBase today t = later (t.sched.getD today) today := by
  unfold deferBase later
  cases hs : t.sched with
  | none => simp [before_irrefl]
  | some s =>
    simp only [Option.getD_some]
    by_cases h1 : before s today = true
    · simp [h1, before_asymm _ _ h1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : before today s = true
      · simp [h2]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        have e : s = today := by
          rw [date_eq_iff]
          simp only [Bool.not_eq_true, before_false_iff] at h1 h2
          omega
        exact e

theorem defer_one_day : DeferOneDay (applyAction true true) := by
  intro today t
  simp only [applyAction, deferBase_eq, overflows, Bool.true_and]
  constructor
  · by_cases hb : before maxDate (nextDay (later (t.sched.getD today) today)) = true <;> simp [hb]
  · intro hb
    simp [hb]

theorem token_removal : TokenRemoval (applyAction true true) := by
  intro today t
  refine ⟨fun h => by simp [applyAction, h], fun h => by simp [applyAction, h],
    fun h => by simp [applyAction, h], fun h => by simp [applyAction, h], ?_⟩
  rintro a t' (rfl | rfl) ht
  · simp only [applyAction] at ht
    split at ht
    · cases ht
    · cases ht
      rfl
  · simp only [applyAction] at ht
    split at ht
    · cases ht
      rfl
    · cases ht

end StrataAgenda
