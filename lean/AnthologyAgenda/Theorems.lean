import AnthologyAgenda.Refinement

namespace AnthologyAgenda

open Anthology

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
  · simp [Local.refusal]
  · simp [Local.refusal]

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
  · simp [Local.refusal]
  · simp [Local.refusal]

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
      { s with
        pending := s.pending ++ [⟨s.nextId, loc, a, s.today, t'.text⟩],
        tickets := s.tickets ++ [(s.nextId, loc.path)],
        nextId := s.nextId + 1 } := by
  simp [specStep, ha]

theorem success_view : SuccessView {} := by
  intro init t0 ops loc a t' hw ha
  have h := rel_run hw t0
  have h' := rel_run (wf_append_act hw loc a) t0
  obtain ⟨t, hf, hst, hap, _⟩ := optimistic_updated h ha
  have hs : specRun init t0 (ops ++ [.act loc a]) =
      { specRun init t0 ops with
        pending := (specRun init t0 ops).pending ++
          [⟨(specRun init t0 ops).nextId, loc, a, (specRun init t0 ops).today, t'.text⟩],
        tickets := (specRun init t0 ops).tickets ++ [((specRun init t0 ops).nextId, loc.path)],
        nextId := (specRun init t0 ops).nextId + 1 } := by
    rw [specRun_append]
    exact act_step ha
  have hd : (specRun init t0 (ops ++ [.act loc a])).display =
      replaceLoc (specRun init t0 ops).display t' := by
    rw [hs]
    exact display_act h.disk hf hst hap _
  have ht : (specRun init t0 (ops ++ [.act loc a])).today = (specRun init t0 ops).today := by
    rw [hs]
  refine ⟨?_, by rw [h'.store, hd], by rw [view_eq h'.core.sec h'.locs, h'.store, h'.today, hd, ht]⟩
  have := optimistic_refusal h loc a
  rw [ha] at this
  revert this
  cases (run {} init t0 ops).optimistic {} loc a <;>
    simp [WriteBack.refusal, WriteBack.isApplied, Local.refusal]

structure SimR (ok : Pending → Prop) (n : Nat) (l : Loc) (a b : State) : Prop where
  disk : a.disk = b.disk
  today : a.today = b.today
  pend : ∃ X, a.pending = b.pending ++ X ∧ (∀ q ∈ X, ok q ∧ q.loc = l) ∧
    (X = [] ∨ ∃ q ∈ X, q.id = n)
  ids : ∀ p ∈ b.pending, p.id < n
  next : n ≤ a.nextId

theorem simR_step {ok : Pending → Prop} {n : Nat} {l : Loc} {a b : State} (h : SimR ok n l a b)
    (op : Op) (hop : op.isFileOrDate = true) : SimR ok n l (specStep a op) (specStep b op) := by
  cases op with
  | file f ts =>
    obtain ⟨X, hX, hok, hn⟩ := h.pend
    refine ⟨by simp [specStep, State.applyFile, h.disk], h.today, ?_,
      fun p hp => h.ids p (List.mem_filter.mp hp).1, h.next⟩
    simp only [specStep, State.applyFile]
    rw [hX, List.filter_append]
    by_cases hc : (l.path != f) = true
    · have e : X.filter (fun p => p.loc.path != f) = X :=
        List.filter_eq_self.mpr (fun q hq => by rw [(hok q hq).2]; exact hc)
      exact ⟨X, by rw [e], hok, hn⟩
    · have e : X.filter (fun p => p.loc.path != f) = [] :=
        List.filter_eq_nil_iff.mpr (fun q hq => by rw [(hok q hq).2]; exact hc)
      exact ⟨[], by rw [e], (fun (q : Pending) (hq : q ∈ ([] : List Pending)) => nomatch hq), Or.inl rfl⟩
  | date d => exact ⟨h.disk, rfl, h.pend, h.ids, h.next⟩
  | act loc a => cases hop
  | resolve k o => cases hop

theorem simR_mid {ok : Pending → Prop} {n : Nat} {l : Loc} {a b : State} (h : SimR ok n l a b)
    (mid : List Op) (hm : mid.all Op.isFileOrDate = true) :
    SimR ok n l (mid.foldl specStep a) (mid.foldl specStep b) := by
  induction mid generalizing a b with
  | nil => exact h
  | cons op ops ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hm
    exact ih (simR_step h op hm.1) hm.2

structure StackR (n : Nat) (l : Loc) (a b : State) : Prop where
  disk : a.disk = b.disk
  today : a.today = b.today
  pend : ∃ X, a.pending = b.pending ++ X ∧ (∀ q ∈ X, n ≤ q.id ∧ q.loc = l) ∧ ∃ q ∈ X, q.id = n
  ids : ∀ p ∈ b.pending, p.id < n
  next : n ≤ a.nextId

theorem stackR_simR {n : Nat} {l : Loc} {a b : State} (h : StackR n l a b) :
    SimR (fun q => n ≤ q.id) n l a b := by
  obtain ⟨X, hX, hok, hn⟩ := h.pend
  exact ⟨h.disk, h.today, ⟨X, hX, hok, Or.inr hn⟩, h.ids, h.next⟩

theorem stackR_step {n : Nat} {l : Loc} {a b : State} (h : StackR n l a b) (x : Action) :
    StackR n l (specStep a (.act l x)) b := by
  rw [specStep_act]
  split
  · rename_i t' _
    obtain ⟨X, hX, hok, hn⟩ := h.pend
    refine ⟨h.disk, h.today, ⟨X ++ [⟨a.nextId, l, x, a.today, t'.text⟩], ?_, ?_, ?_⟩, h.ids, ?_⟩
    · show a.pending ++ _ = _
      rw [hX, List.append_assoc]
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hok q hq
      · rw [List.mem_singleton] at hq
        subst hq
        exact ⟨h.next, rfl⟩
    · obtain ⟨q, hq, e⟩ := hn
      exact ⟨q, List.mem_append_left _ hq, e⟩
    · exact Nat.le_succ_of_le h.next
  · exact h

theorem stackR_stack {n : Nat} {l : Loc} {b : State} (stack : List Action) :
    ∀ a, StackR n l a b → StackR n l ((stack.map (Op.act l)).foldl specStep a) b := by
  induction stack with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro a h
    exact ih _ (stackR_step h x)

theorem act_stackR {init : List Task} {t0 : Date} {ops : List Op} {loc : Loc} {a : Action}
    {t' : Task} (hw : wf init ops = true)
    (ha : actOn true true (specRun init t0 ops).display (specRun init t0 ops).today loc a =
      .updated t') :
    StackR (specRun init t0 ops).nextId loc (specStep (specRun init t0 ops) (.act loc a))
      (specRun init t0 ops) := by
  rw [act_step ha]
  exact ⟨rfl, rfl, ⟨_, rfl, fun q hq => by rw [List.mem_singleton] at hq; subst hq; exact ⟨Nat.le_refl _, rfl⟩,
    _, List.mem_singleton_self _, rfl⟩, (rel_run hw t0).idsLt, Nat.le_succ _⟩

theorem simR_fail {n : Nat} {l : Loc} {a b : State} (h : SimR (fun q => n ≤ q.id) n l a b) :
    dropFrom a.pending n = b.pending := by
  obtain ⟨X, hX, hok, hn⟩ := h.pend
  have hb : b.pending.find? (fun p => p.id == n) = none :=
    List.find?_eq_none.mpr (fun q hq => by have := h.ids q hq; simp; omega)
  rw [hX]
  rcases hn with rfl | ⟨q, hq, hqn⟩
  · rw [List.append_nil, dropFrom_none hb]
  · cases hf : X.find? (fun p => p.id == n) with
    | none =>
      have := List.find?_eq_none.mp hf q hq
      simp [hqn] at this
    | some p =>
      have hpX := List.mem_of_find?_eq_some hf
      have hall : (b.pending ++ X).find? (fun p => p.id == n) = some p := by
        rw [List.find?_append, hb, hf]
        rfl
      rw [dropFrom_some hall, List.filter_append]
      have e1 : b.pending.filter (fun q => !(q.loc == p.loc && decide (n ≤ q.id))) = b.pending := by
        rw [List.filter_eq_self]
        intro q hq
        have := h.ids q hq
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
        exact Or.inr this
      have e2 : X.filter (fun q => !(q.loc == p.loc && decide (n ≤ q.id))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        have h1 : q.loc = p.loc := (hok q hq).2.trans (hok p hpX).2.symm
        have h2 : n ≤ q.id := (hok q hq).1
        simp [h1, h2]
      rw [e1, e2, List.append_nil]

theorem simR_success {n : Nat} {l : Loc} {a b : State} (h : SimR (fun q => q.id = n) n l a b) :
    a.pending.filter (fun p => p.id != n) = b.pending := by
  obtain ⟨X, hX, hok, _⟩ := h.pend
  rw [hX, List.filter_append]
  have e1 : b.pending.filter (fun p => p.id != n) = b.pending := by
    rw [List.filter_eq_self]
    intro q hq
    have := h.ids q hq
    simp only [bne_iff_ne, ne_eq]
    omega
  have e2 : X.filter (fun p => p.id != n) = [] := by
    rw [List.filter_eq_nil_iff]
    intro q hq
    simp [(hok q hq).1]
  rw [e1, e2, List.append_nil]

theorem wf_prefix {init : List Task} {ops mid : List Op} (hw : wf init (ops ++ mid) = true) :
    wf init ops = true := by
  unfold wf at *
  simp_all [List.all_append]

theorem wf_around {init : List Task} {ops mid : List Op} (hw : wf init (ops ++ mid) = true)
    (pre extra : List Op) (hp : pre.all opWF = true) (he : extra.all opWF = true) :
    wf init (ops ++ pre ++ mid ++ extra) = true := by
  unfold wf at *
  simp_all [List.all_append]

theorem acts_wf (loc : Loc) (xs : List Action) : (xs.map (Op.act loc)).all opWF = true := by
  simp [List.all_map, opWF]

theorem specStep_fail (s : State) (k : Nat) :
    specStep s (.resolve k .fail) = { s with pending := dropFrom s.pending k } := rfl

theorem specStep_ok (s : State) (k f : Nat) (ts : List Task) (e : Edit) :
    specStep s (.resolve k (.ok f ts e)) =
      if ticketPathOk s.tickets k f then
        ({ s with pending := s.pending.filter (fun p => p.id != k) } : State).applyOwn f ts e
      else s := rfl

theorem specRun_split (init : List Task) (t0 : Date) (ops pre mid extra : List Op) :
    specRun init t0 (ops ++ pre ++ mid ++ extra) =
      extra.foldl specStep (mid.foldl specStep (pre.foldl specStep (specRun init t0 ops))) := by
  simp [specRun, List.foldl_append]

theorem fail_revert_exact : FailRevertExact {} := by
  intro init t0 ops mid stack loc a t' hw hm ha
  have h := rel_run (wf_around hw (.act loc a :: stack.map (Op.act loc))
    [.resolve (specRun init t0 ops).nextId .fail]
    (by simp only [List.all_cons, acts_wf, opWF, Bool.and_self]) rfl) t0
  have hsim := simR_mid (stackR_simR (stackR_stack stack _ (act_stackR (wf_prefix hw) ha))) mid hm
  have hs : specRun init t0 (ops ++ .act loc a :: stack.map (Op.act loc) ++ mid ++
      [.resolve (specRun init t0 ops).nextId .fail]) =
      { mid.foldl specStep ((stack.map (Op.act loc)).foldl specStep
          (specStep (specRun init t0 ops) (.act loc a))) with
        pending := (mid.foldl specStep (specRun init t0 ops)).pending } := by
    rw [specRun_split]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [specStep_fail, simR_fail hsim]
  have hd : (specRun init t0 (ops ++ .act loc a :: stack.map (Op.act loc) ++ mid ++
      [.resolve (specRun init t0 ops).nextId .fail])).display =
      (specRun init t0 (ops ++ mid)).display := by
    rw [hs, specRun_append]
    unfold State.display
    simp only
    rw [hsim.disk]
  have ht : (specRun init t0 (ops ++ .act loc a :: stack.map (Op.act loc) ++ mid ++
      [.resolve (specRun init t0 ops).nextId .fail])).today =
      (specRun init t0 (ops ++ mid)).today := by
    rw [hs, specRun_append]
    exact hsim.today
  exact ⟨by rw [view_eq h.core.sec h.locs, h.store, h.today, hd, ht], by rw [h.store, hd]⟩

theorem act_simR_once {init : List Task} {t0 : Date} {ops : List Op} {loc : Loc} {a : Action}
    {t' : Task} (hw : wf init ops = true)
    (ha : actOn true true (specRun init t0 ops).display (specRun init t0 ops).today loc a =
      .updated t') :
    SimR (fun q => q.id = (specRun init t0 ops).nextId) (specRun init t0 ops).nextId loc
      (specStep (specRun init t0 ops) (.act loc a)) (specRun init t0 ops) := by
  rw [act_step ha]
  exact ⟨rfl, rfl, ⟨_, rfl, fun q hq => by rw [List.mem_singleton] at hq; subst hq; exact ⟨rfl, rfl⟩,
    Or.inr ⟨_, List.mem_singleton_self _, rfl⟩⟩, (rel_run hw t0).idsLt, Nat.le_succ _⟩

theorem specRun_tickets_lt (init : List Task) (t0 : Date) (ops : List Op) :
    ∀ t ∈ (specRun init t0 ops).tickets, t.1 < (specRun init t0 ops).nextId := by
  suffices ∀ (ops : List Op) (s : State),
      (∀ t ∈ s.tickets, t.1 < s.nextId) →
      ∀ t ∈ (ops.foldl specStep s).tickets, t.1 < (ops.foldl specStep s).nextId from
    this ops (initState init t0) (fun _ ht => nomatch ht)
  intro ops
  induction ops with
  | nil => intro s hs; exact hs
  | cons op ops ih =>
    intro s hs
    apply ih
    cases op with
    | file f ts => exact hs
    | date d => exact hs
    | act loc a =>
      rw [specStep_act]
      split
      · intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact Nat.lt_succ_of_lt (hs t ht)
        · rw [List.mem_singleton] at ht
          subst ht
          exact Nat.lt_succ_self _
      · exact hs
    | resolve k o =>
      cases o with
      | fail => exact hs
      | ok f ts e =>
        rw [specStep_ok]
        split <;> exact hs

theorem tickets_mid (s : State) (mid : List Op) (hm : mid.all Op.isFileOrDate = true) :
    (mid.foldl specStep s).tickets = s.tickets := by
  induction mid generalizing s with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hm
    rw [List.foldl_cons, ih _ hm.2]
    cases op with
    | file f ts => rfl
    | date d => rfl
    | act _ _ => cases hm.1
    | resolve _ _ => cases hm.1

theorem ticketPathOk_fresh {s : State} (ht : ∀ t ∈ s.tickets, t.1 < s.nextId) (p f : Nat) :
    ticketPathOk (s.tickets ++ [(s.nextId, p)]) s.nextId f = (p == f) := by
  unfold ticketPathOk
  have hnone : s.tickets.find? (fun t => t.1 == s.nextId) = none :=
    List.find?_eq_none.mpr (fun t htm => by have := ht t htm; simp; omega)
  rw [List.find?_append, hnone]
  simp

section Stage1Followups

theorem success_reparse : SuccessReparse {} := by
  intro init t0 ops mid loc a t' f ts e hw hm ha hf
  have hwf_ops : wf init ops = true := by
    unfold wf at *
    simp_all [List.all_append]
  have hwf_ts : fileWF f ts = true := by
    unfold wf at hw
    simp_all [List.all_append, opWF]
  have hwf_full : wf init (ops ++ .act loc a :: mid ++
      [.resolve (specRun init t0 ops).nextId (.ok f ts e)]) = true := by
    unfold wf at *
    simp_all [List.all_append, opWF]
  have h := rel_run hwf_full t0
  have hsim := simR_mid (act_simR_once hwf_ops ha) mid hm
  have ht_mid : (mid.foldl specStep (specStep (specRun init t0 ops) (.act loc a))).tickets =
      (specRun init t0 ops).tickets ++ [((specRun init t0 ops).nextId, loc.path)] := by
    rw [tickets_mid _ mid hm, act_step ha]
  have htok : ticketPathOk
      (mid.foldl specStep (specStep (specRun init t0 ops) (.act loc a))).tickets
      (specRun init t0 ops).nextId f = true := by
    rw [ht_mid, ticketPathOk_fresh (specRun_tickets_lt init t0 ops), hf]
    simp
  have hs : specRun init t0 (ops ++ .act loc a :: mid ++
      [.resolve (specRun init t0 ops).nextId (.ok f ts e)]) =
      ({ mid.foldl specStep (specStep (specRun init t0 ops) (.act loc a)) with
        pending := (mid.foldl specStep (specRun init t0 ops)).pending } : State).applyOwn f ts e := by
    rw [specRun_append, specRun_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [specStep_ok, htok, simR_success hsim]
    rfl
  have hd : (specRun init t0 (ops ++ .act loc a :: mid ++
      [.resolve (specRun init t0 ops).nextId (.ok f ts e)])).display =
      ownSuccessDisplay (specRun init t0 (ops ++ mid)) f ts e := by
    rw [hs, specRun_append]
    unfold State.display State.applyOwn ownSuccessDisplay
    simp only [hsim.disk]
  have htoday : (specRun init t0 (ops ++ .act loc a :: mid ++
      [.resolve (specRun init t0 ops).nextId (.ok f ts e)])).today =
      (specRun init t0 (ops ++ mid)).today := by
    rw [hs, specRun_append]
    exact hsim.today
  exact ⟨by rw [view_eq h.core.sec h.locs, h.store, h.today, hd, htoday], by rw [h.store, hd]⟩

theorem succeed_wrong_path_no_op : SucceedWrongPathNoOp {} := by
  intro init t0 ops mid loc a t' f ts e hw hm ha hne
  have hwf_before : wf init (ops ++ .act loc a :: mid) = true := by
    unfold wf at *
    simp_all [List.all_append, opWF]
  have hwf_after : wf init (ops ++ .act loc a :: mid ++
      [.resolve (specRun init t0 ops).nextId (.ok f ts e)]) = true := by
    unfold wf at *
    simp_all [List.all_append, opWF]
  have hb := rel_run hwf_before t0
  have ha' := rel_run hwf_after t0
  have ht_mid : (mid.foldl specStep (specStep (specRun init t0 ops) (.act loc a))).tickets =
      (specRun init t0 ops).tickets ++ [((specRun init t0 ops).nextId, loc.path)] := by
    rw [tickets_mid _ mid hm, act_step ha]
  have htok : ticketPathOk
      (mid.foldl specStep (specStep (specRun init t0 ops) (.act loc a))).tickets
      (specRun init t0 ops).nextId f = false := by
    rw [ht_mid, ticketPathOk_fresh (specRun_tickets_lt init t0 ops)]
    simp [Ne.symm hne]
  have hs : specRun init t0 (ops ++ .act loc a :: mid ++
      [.resolve (specRun init t0 ops).nextId (.ok f ts e)]) =
      specRun init t0 (ops ++ .act loc a :: mid) := by
    rw [specRun_append, specRun_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [specStep_ok, htok]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [view_eq ha'.core.sec ha'.locs, view_eq hb.core.sec hb.locs,
      ha'.store, hb.store, ha'.today, hb.today, hs]
  · rw [ha'.store, hb.store, hs]
  · rw [ha'.today, hb.today, hs]

theorem remap_text_guard : RemapTextGuard remapPending := by
  intro f e ts p o x hwf hpf hrem hx hxl htext
  obtain ⟨_, hts⟩ := fileWF_facts hwf
  unfold remapPending remapPendingWith
  simp only [hpf, ne_eq, not_true_eq_false, ↓reduceIte, hrem]
  cases hf : ts.find? (fun y => y.loc == ⟨f, o⟩) with
  | none => rfl
  | some y =>
    have hym := List.mem_of_find?_eq_some hf
    have hyl : y.loc = ⟨f, o⟩ := by simpa using List.find?_some hf
    have hyx : y = x := eq_of_loc hts hym hx (hyl.trans hxl.symm)
    subst hyx
    simp [htext]

theorem success_drops_text_mismatch : SuccessDropsTextMismatch {} := by
  intro init t0 loc1 loc2 a1 a2 t1' t2' x ts e o hwf hp _ ha1 ha2 hrem hx hxl htext
  have hwf_ts : fileWF loc1.path ts = true := by
    unfold wf at hwf
    simp_all [opWF]
  have hwf_run : wf init [.act loc1 a1, .act loc2 a2, .resolve 0 (.ok loc1.path ts e)] = true := by
    unfold wf at *
    simp_all [opWF]
  have h := rel_run hwf_run t0
  have hs1 : specRun init t0 [.act loc1 a1] =
      { initState init t0 with
        pending := [⟨0, loc1, a1, t0, t1'.text⟩],
        tickets := [(0, loc1.path)],
        nextId := 1 } := by
    have hstep : specRun init t0 [.act loc1 a1] =
        specStep (specRun init t0 []) (.act loc1 a1) :=
      specRun_append init t0 [] [.act loc1 a1]
    have ha1' : actOn true true (specRun init t0 []).display (specRun init t0 []).today loc1 a1 =
        .updated t1' := ha1
    rw [hstep, act_step ha1']
    rfl
  have hs2 : specRun init t0 [.act loc1 a1, .act loc2 a2] =
      { initState init t0 with
        pending := [⟨0, loc1, a1, t0, t1'.text⟩, ⟨1, loc2, a2, t0, t2'.text⟩],
        tickets := [(0, loc1.path), (1, loc2.path)],
        nextId := 2 } := by
    have hstep : specRun init t0 [.act loc1 a1, .act loc2 a2] =
        specStep (specRun init t0 [.act loc1 a1]) (.act loc2 a2) :=
      specRun_append init t0 [.act loc1 a1] [.act loc2 a2]
    have ht1 : (specRun init t0 [.act loc1 a1]).today = t0 := by
      rw [hs1]
      rfl
    have ha2' : actOn true true (specRun init t0 [.act loc1 a1]).display
        (specRun init t0 [.act loc1 a1]).today loc2 a2 = .updated t2' := by
      rw [ht1]
      exact ha2
    rw [hstep, act_step ha2', hs1]
    rfl
  have hdrop : remapPending loc1.path e ts ⟨1, loc2, a2, t0, t2'.text⟩ = none :=
    remap_text_guard loc1.path e ts ⟨1, loc2, a2, t0, t2'.text⟩ o x
      hwf_ts hp.symm hrem hx hxl htext
  have hs3 : specRun init t0 [.act loc1 a1, .act loc2 a2, .resolve 0 (.ok loc1.path ts e)] =
      { disk := init.filter (fun y => y.loc.path != loc1.path) ++ ts,
        today := t0,
        pending := [],
        tickets := [(0, loc1.path), (1, loc2.path)],
        nextId := 2 } := by
    have hstep : specRun init t0 [.act loc1 a1, .act loc2 a2, .resolve 0 (.ok loc1.path ts e)] =
        specStep (specRun init t0 [.act loc1 a1, .act loc2 a2]) (.resolve 0 (.ok loc1.path ts e)) :=
      specRun_append init t0 [.act loc1 a1, .act loc2 a2] [.resolve 0 (.ok loc1.path ts e)]
    rw [hstep, hs2, specStep_ok]
    have htok : ticketPathOk [(0, loc1.path), (1, loc2.path)] 0 loc1.path = true := by
      simp [ticketPathOk]
    rw [htok]
    simp only [↓reduceIte, State.applyOwn, List.filter_cons, List.filter_nil, initState]
    have h0 : ((0 : Nat) != 0) = false := rfl
    have h1 : ((1 : Nat) != 0) = true := rfl
    rw [h0, h1]
    simp only [Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, List.filterMap_nil, hdrop]
  rw [h.store]
  have hxd : x ∈ (specRun init t0 [.act loc1 a1, .act loc2 a2, .resolve 0 (.ok loc1.path ts e)]).disk := by
    rw [hs3]
    exact List.mem_append_right _ hx
  have hfind := find_display_some h.disk hxd
  rw [hfind, hs3]
  rfl

theorem edit_remap_strict_mono : RemapStrictMono Edit.remap := by
  intro e o1 o2 r1 r2 h1 h2 hlt
  unfold Edit.remap at h1 h2
  split at h1
  · cases h1
    split at h2
    · cases h2; omega
    · split at h2
      · cases h2; omega
      · split at h2
        · cases h2
        · cases h2; omega
  · split at h1
    · rename_i hc1
      cases h1
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hc1
      split at h2
      · cases h2; omega
      · split at h2
        · rename_i hc2
          simp only [Bool.and_eq_true, beq_iff_eq] at hc2
          omega
        · split at h2
          · cases h2
          · cases h2; omega
    · split at h1
      · cases h1
      · cases h1
        split at h2
        · cases h2; omega
        · split at h2
          · rename_i hc2
            simp only [Bool.and_eq_true, beq_iff_eq] at hc2
            omega
          · split at h2
            · cases h2
            · cases h2; omega

theorem edit_remap_injective : RemapInjective Edit.remap := by
  intro e o1 o2 r h1 h2
  by_cases hlt : o1 < o2
  · exact absurd (edit_remap_strict_mono e o1 o2 r r h1 h2 hlt) (Nat.lt_irrefl r)
  · by_cases hgt : o2 < o1
    · exact absurd (edit_remap_strict_mono e o2 o1 r r h2 h1 hgt) (Nat.lt_irrefl r)
    · omega

theorem edit_remap_deleted_span : RemapDeletedSpan Edit.remap := by
  intro e o hnew hge hlt
  unfold Edit.remap
  split
  · omega
  · split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hc
      omega
    · rfl

end Stage1Followups

theorem fail_revert_after_date : FailRevertAfterDate {} := by
  intro init t0 ops loc a t' d hw ha
  have hw' : wf init (ops ++ [.date d]) = true := by
    unfold wf at *
    simp_all [List.all_append, opWF]
  have := fail_revert_exact init t0 ops [.date d] [] loc a t' hw' rfl ha
  have e : ops ++ .act loc a :: ([] : List Action).map (Op.act loc) ++ [.date d] ++
      [.resolve (specRun init t0 ops).nextId .fail] =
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

end AnthologyAgenda
