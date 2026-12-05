import StrataAgenda.IndexOps

namespace StrataAgenda

open Strata

def toPending (p : PendingRow) : Pending := ⟨p.id, p.row⟩

def sel (ps : List Pending) (l : Loc) (x : Task) : Task :=
  ps.foldl (fun acc p => if p.row.loc = l then p.row else acc) x

theorem sel_loc (ps : List Pending) (x : Task) : (sel ps x.loc x).loc = x.loc := by
  unfold sel
  generalize hx : x.loc = l
  have : x.loc = l := hx
  clear hx
  induction ps generalizing x with
  | nil => simpa using this
  | cons p ps ih =>
    simp only [List.foldl_cons]
    apply ih
    split
    · assumption
    · exact this

theorem foldl_replace_map (disk : List Task) (ps : List Pending) :
    ps.foldl (fun ts p => replaceLoc ts p.row) disk = disk.map (fun x => sel ps x.loc x) := by
  induction ps generalizing disk with
  | nil => simp [sel]
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [ih, replaceLoc, List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp, sel, List.foldl_cons]
    by_cases h : x.loc = p.row.loc
    · simp only [h, ↓reduceIte]
    · have h' : ¬ p.row.loc = x.loc := fun e => h e.symm
      simp only [h, h', ↓reduceIte]

theorem display_eq (s : State) : s.display = s.disk.map (fun x => sel s.pending x.loc x) :=
  foldl_replace_map _ _

theorem sel_none {ps : List Pending} {l : Loc} (x : Task) (h : ∀ p ∈ ps, p.row.loc ≠ l) :
    sel ps l x = x := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    simp only [sel, List.foldl_cons]
    have hp := h p List.mem_cons_self
    simp only [hp, ↓reduceIte]
    exact ih x (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem sel_filter {ps : List Pending} {l : Loc} (q : Pending → Bool) (x : Task)
    (h : ∀ p ∈ ps, q p = false → p.row.loc ≠ l) : sel (ps.filter q) l x = sel ps l x := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    have ih' := fun y => ih y (fun r hr => h r (List.mem_cons_of_mem _ hr))
    rw [List.filter_cons]
    split
    · simp only [sel, List.foldl_cons]
      exact ih' _
    · rename_i hq
      simp only [sel, List.foldl_cons]
      have hp := h p List.mem_cons_self (by simpa using hq)
      simp only [hp, ↓reduceIte]
      exact ih' x

theorem target_eq (ps : List PendingRow) (l : Loc) (x : Task) :
    target ps l x = sel (ps.map toPending) l x := by
  unfold target sel
  rw [List.foldl_map]
  rfl

theorem filter_map_toPending (ps : List PendingRow) (q : Pending → Bool) :
    (ps.filter (fun p => q (toPending p))).map toPending = (ps.map toPending).filter q := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.filter_cons, List.map_cons]
    split <;> simp [ih]

theorem ids_unique {ps : List PendingRow} (h : (ps.map (·.id)).Pairwise (· < ·)) {p q : PendingRow}
    (hp : p ∈ ps) (hq : q ∈ ps) (e : p.id = q.id) : p = q := by
  induction ps with
  | nil => cases hp
  | cons r rs ih =>
    rw [List.map_cons, List.pairwise_cons] at h
    rcases List.mem_cons.mp hp with h1 | hp' <;> rcases List.mem_cons.mp hq with h2 | hq'
    · rw [h1, h2]
    · have := h.1 _ (List.mem_map_of_mem hq')
      rw [h1] at e
      omega
    · have := h.1 _ (List.mem_map_of_mem hp')
      rw [h2] at e
      omega
    · exact ih h.2 hp' hq'

structure Rel (i : Index) (s : State) : Prop where
  core : Core i i.store
  locs : i.store.Pairwise LocNe
  store : i.store = s.display
  today : i.today = s.today
  nextId : i.nextId = s.nextId
  pend : i.pending.map toPending = s.pending
  prior : ∀ p ∈ i.pending, p.prior ∈ s.disk ∧ p.prior.loc = p.row.loc
  ids : (i.pending.map (·.id)).Pairwise (· < ·)
  idsLt : ∀ p ∈ i.pending, p.id < i.nextId
  disk : s.disk.Pairwise LocNe

theorem rel_build {init : List Task} (h : nodupLocs init = true) (t0 : Date) :
    Rel (build Cfg0 init t0) (initState init t0) := by
  have hl := pairwise_loc_of_nodupLocs h
  have c := core_addAll init (core_empty t0) (by rw [List.append_nil]; exact hl)
  have r := addAll_rest init (Index.empty t0)
  have c' : Core (init.foldl (Index.addTask Cfg0) (Index.empty t0)) init :=
    core_perm (by simpa using c) (List.reverse_perm _)
  refine ⟨core_store c' init, hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hl⟩
  · simp [build, State.display, initState]
  · show (init.foldl (Index.addTask Cfg0) (Index.empty t0)).today = t0
    rw [r.1]
    rfl
  · show (init.foldl (Index.addTask Cfg0) (Index.empty t0)).nextId = 0
    rw [r.2.2.2]
    rfl
  · show (init.foldl (Index.addTask Cfg0) (Index.empty t0)).pending.map toPending = []
    rw [r.2.2.1]
    rfl
  · intro p hp
    have : p ∈ (init.foldl (Index.addTask Cfg0) (Index.empty t0)).pending := hp
    rw [r.2.2.1] at this
    cases this
  · show ((init.foldl (Index.addTask Cfg0) (Index.empty t0)).pending.map (·.id)).Pairwise _
    rw [r.2.2.1]
    exact List.Pairwise.nil
  · intro p hp
    have : p ∈ (init.foldl (Index.addTask Cfg0) (Index.empty t0)).pending := hp
    rw [r.2.2.1] at this
    cases this

theorem display_applyFile (s : State) (f : Nat) (ts : List Task) (hp : ∀ x ∈ ts, x.loc.path = f) :
    (s.applyFile f ts).display = s.display.filter (fun x => x.loc.path != f) ++ ts := by
  rw [display_eq, display_eq]
  simp only [State.applyFile, List.map_append]
  congr 1
  · rw [List.filter_map]
    have e : (fun x => x.loc.path != f) ∘ (fun x => sel s.pending x.loc x) =
        (fun x => x.loc.path != f) := by
      funext x
      simp [Function.comp, sel_loc]
    rw [e]
    apply List.map_congr_left
    intro x hx
    have hx' := (List.mem_filter.mp hx).2
    apply sel_filter
    intro p _ hq e
    rw [e] at hq
    simp_all
  · rw [List.map_congr_left (fun x hx => sel_none x (fun p hp' e => by
      have := (List.mem_filter.mp hp').2
      rw [e, hp x hx] at this
      simp at this)), List.map_id']

theorem rel_file {i : Index} {s : State} {f : Nat} {ts : List Task} (h : Rel i s)
    (hw : fileWF f ts = true) : Rel (i.applyFile Cfg0 f ts) (s.applyFile f ts) := by
  obtain ⟨hpath, hts⟩ := fileWF_facts hw
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := applyFile_spec h.core h.locs hw
  refine ⟨c1, c2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c3, display_applyFile s f ts hpath, h.store]
  · rw [c4, h.today]
    rfl
  · rw [c6, h.nextId]
    rfl
  · rw [c5]
    have := filter_map_toPending i.pending (fun q : Pending => q.row.loc.path != f)
    rw [h.pend] at this
    exact this
  · intro p hp
    rw [c5] at hp
    have hp' := List.mem_filter.mp hp
    obtain ⟨hd, hl⟩ := h.prior p hp'.1
    refine ⟨List.mem_append_left _ (List.mem_filter.mpr ⟨hd, ?_⟩), hl⟩
    rw [hl]
    exact hp'.2
  · rw [c5]
    exact h.ids.sublist (List.filter_sublist.map _)
  · intro p hp
    rw [c5] at hp
    rw [c6]
    exact h.idsLt p (List.mem_filter.mp hp).1
  · exact pairwise_split_paths h.disk hts hpath

theorem rel_date {i : Index} {s : State} (h : Rel i s) (d : Date) :
    Rel (i.setToday Cfg0 d) { s with today := d } := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := setToday_spec h.core h.locs d
  refine ⟨c1, by rw [c2]; exact h.locs, by rw [c2, h.store]; rfl, c3, by rw [c5, h.nextId],
    by rw [c4, h.pend], fun p hp => h.prior p (c4 ▸ hp), by rw [c4]; exact h.ids,
    fun p hp => by rw [c5]; exact h.idsLt p (c4 ▸ hp), h.disk⟩

theorem applyAction_loc {cd cf : Bool} {today : Date} {t t' : Task} {a : Action}
    (h : applyAction cd cf today t a = .updated t') : t'.loc = t.loc := by
  cases a <;> simp only [applyAction] at h <;> (repeat' split at h) <;> cases h <;> rfl

theorem display_locs {s : State} (h : s.disk.Pairwise LocNe) : s.display.Pairwise LocNe := by
  rw [display_eq, List.pairwise_map]
  exact h.imp (fun hne e => hne (by rw [← sel_loc s.pending, e, sel_loc]))

theorem mem_display {s : State} {t : Task} (ht : t ∈ s.display) :
    ∃ x ∈ s.disk, t = sel s.pending x.loc x := by
  rw [display_eq] at ht
  obtain ⟨x, hx, e⟩ := List.mem_map.mp ht
  exact ⟨x, hx, e.symm⟩

theorem step_act (i : Index) (loc : Loc) (a : Action) :
    i.step Cfg0 (.act loc a) =
      match i.optimistic Cfg0 loc a with
      | .refused _ => i
      | .applied i' _ => i' := rfl

theorem specStep_act (s : State) (loc : Loc) (a : Action) :
    specStep s (.act loc a) =
      match actOn true true s.display s.today loc a with
      | .updated t => { s with pending := s.pending ++ [⟨s.nextId, t⟩], nextId := s.nextId + 1 }
      | .refused _ => s := rfl

theorem optimistic_refused {i : Index} {s : State} (h : Rel i s) {loc : Loc} {a : Action}
    {r : Refusal} (ha : actOn true true s.display s.today loc a = .refused r) :
    i.optimistic Cfg0 loc a = .refused r := by
  unfold Index.optimistic
  unfold actOn at ha
  rw [h.store, h.today]
  cases hf : s.display.find? (fun x => x.loc == loc) with
  | none =>
    rw [hf] at ha
    simp only at ha ⊢
    cases ha
    rfl
  | some t =>
    rw [hf] at ha
    simp only at ha ⊢
    by_cases hs : t.status = .open_
    · simp only [hs, ne_eq, not_true_eq_false, ↓reduceIte] at ha ⊢
      show (match applyAction true true s.today t a with
        | .refused r => WriteBack.refused r
        | .updated t' => _) = _
      rw [ha]
    · simp only [ne_eq, hs, not_false_eq_true, ↓reduceIte] at ha ⊢
      cases ha
      rfl

theorem optimistic_updated {i : Index} {s : State} (h : Rel i s) {loc : Loc} {a : Action}
    {t' : Task} (ha : actOn true true s.display s.today loc a = .updated t') :
    ∃ t, s.display.find? (fun x => x.loc == loc) = some t ∧ t.status = .open_ ∧
      applyAction true true s.today t a = .updated t' ∧
      i.optimistic Cfg0 loc a =
        .applied { i.replaceRow Cfg0 t t' with
          pending := i.pending ++
            [⟨i.nextId, ((i.pending.find? (fun p => p.row.loc == loc)).map (·.prior)).getD t, t'⟩],
          nextId := i.nextId + 1 } i.nextId := by
  unfold actOn at ha
  cases hf : s.display.find? (fun x => x.loc == loc) with
  | none =>
    rw [hf] at ha
    cases ha
  | some t =>
    rw [hf] at ha
    simp only at ha
    by_cases hs : t.status = .open_
    · simp only [hs, ne_eq, not_true_eq_false, ↓reduceIte] at ha
      refine ⟨t, rfl, hs, ha, ?_⟩
      unfold Index.optimistic
      rw [h.store, h.today, hf]
      simp only
      simp only [hs, ne_eq, not_true_eq_false, ↓reduceIte]
      show (match applyAction true true s.today t a with
        | .refused r => WriteBack.refused r
        | .updated t' => _) = _
      rw [ha]
    · simp only [ne_eq, hs, not_false_eq_true, ↓reduceIte] at ha
      cases ha

theorem rel_act {i : Index} {s : State} (h : Rel i s) (loc : Loc) (a : Action) :
    Rel (i.step Cfg0 (.act loc a)) (specStep s (.act loc a)) := by
  rw [step_act, specStep_act]
  rcases ha : actOn true true s.display s.today loc a with r | t'
  · rw [optimistic_refused h ha]
    exact h
  · obtain ⟨t, hf, _, hap, ho⟩ := optimistic_updated h ha
    rw [ho]
    have htm : t ∈ s.display := List.mem_of_find?_eq_some hf
    have htl : t.loc = loc := by simpa using List.find?_some hf
    have hl' := applyAction_loc hap
    have hstore : t ∈ i.store := by rw [h.store]; exact htm
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := replaceRow_spec h.core h.locs hstore hl'
    refine ⟨core_pending c1 _ _, c2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.disk⟩
    · show _ = (s.pending ++ [(⟨s.nextId, t'⟩ : Pending)]).foldl
        (fun ts (p : Pending) => replaceLoc ts p.row) s.disk
      rw [List.foldl_append, c3, h.store]
      rfl
    · show (i.replaceRow Cfg0 t t').today = s.today
      rw [c4, h.today]
    · show i.nextId + 1 = s.nextId + 1
      rw [h.nextId]
    · show (i.pending ++ _ : List PendingRow).map toPending = s.pending ++ [(⟨s.nextId, t'⟩ : Pending)]
      rw [List.map_append, h.pend, h.nextId]
      rfl
    · intro p hp
      have hp' : p ∈ i.pending ++ _ := hp
      rw [List.mem_append] at hp'
      rcases hp' with hp' | hp'
      · exact h.prior p hp'
      · rw [List.mem_singleton] at hp'
        subst hp'
        rcases hq : i.pending.find? (fun p => p.row.loc == loc) with _ | q
        · rw [hq, Option.map_none, Option.getD_none]
          refine ⟨?_, hl'.symm⟩
          obtain ⟨x, hx, e⟩ := mem_display htm
          have hxl : x.loc = loc := by rw [← htl, e, sel_loc]
          have hnone : ∀ p ∈ s.pending, p.row.loc ≠ x.loc := by
            intro p hp e'
            rw [← h.pend] at hp
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
            have := List.find?_eq_none.mp hq r hr
            simp only [toPending] at e'
            rw [e', hxl] at this
            simp at this
          rw [e, sel_none x hnone]
          exact hx
        · rw [hq, Option.map_some, Option.getD_some]
          obtain ⟨hd, hl⟩ := h.prior q (List.mem_of_find?_eq_some hq)
          refine ⟨hd, ?_⟩
          rw [hl, hl', htl]
          simpa using List.find?_some hq
    · show ((i.pending ++ _).map (·.id)).Pairwise _
      rw [List.map_append, List.pairwise_append]
      refine ⟨h.ids, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
      rw [List.map_singleton, List.mem_singleton] at hy
      subst hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact h.idsLt p hp
    · intro p hp
      show p.id < i.nextId + 1
      have hp' : p ∈ i.pending ++ _ := hp
      rw [List.mem_append] at hp'
      rcases hp' with hp' | hp'
      · exact Nat.lt_succ_of_lt (h.idsLt p hp')
      · rw [List.mem_singleton] at hp'
        subst hp'
        exact Nat.lt_succ_self _

theorem find_display_some {s : State} (hd : s.disk.Pairwise LocNe) {x : Task} (hx : x ∈ s.disk) :
    s.display.find? (fun y => y.loc == x.loc) = some (sel s.pending x.loc x) := by
  have hm : sel s.pending x.loc x ∈ s.display := by
    rw [display_eq]
    exact List.mem_map_of_mem hx
  cases hf : s.display.find? (fun y => y.loc == x.loc) with
  | none =>
    have := List.find?_eq_none.mp hf _ hm
    simp [sel_loc] at this
  | some c =>
    have hc := List.mem_of_find?_eq_some hf
    have hcl : c.loc = x.loc := by simpa using List.find?_some hf
    exact congrArg some (eq_of_loc (display_locs hd) hc hm (by rw [hcl, sel_loc]))

theorem fail_none {i : Index} (k : Nat) (hp : i.pending.find? (fun p => p.id == k) = none) :
    i.fail Cfg0 k = i := by
  unfold Index.fail
  rw [hp]

theorem fail_some {i : Index} (k : Nat) {p : PendingRow} {cur : Task}
    (hp : i.pending.find? (fun p => p.id == k) = some p)
    (hc : i.store.find? (fun x => x.loc == p.row.loc) = some cur) :
    i.fail Cfg0 k =
      ({ i with pending := i.pending.filter (fun q => q.id != k) } : Index).replaceRow Cfg0 cur
        (target (i.pending.filter (fun q => q.id != k)) p.row.loc p.prior) := by
  unfold Index.fail
  rw [hp]
  simp only
  rw [hc]

theorem rel_fail {i : Index} {s : State} (h : Rel i s) (k : Nat) :
    Rel (i.fail Cfg0 k) { s with pending := s.pending.filter (fun p => p.id != k) } := by
  rcases hp : i.pending.find? (fun p => p.id == k) with _ | p
  · have e : s.pending.filter (fun p => p.id != k) = s.pending := by
      rw [List.filter_eq_self]
      intro q hq
      rw [← h.pend] at hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      have := List.find?_eq_none.mp hp r hr
      simpa [toPending] using this
    rw [fail_none k hp, e]
    exact h
  · have hpm := List.mem_of_find?_eq_some hp
    have hpk : p.id = k := by simpa using List.find?_some hp
    obtain ⟨hpd, hpl⟩ := h.prior p hpm
    have hfind : i.store.find? (fun x => x.loc == p.row.loc) =
        some (sel s.pending p.prior.loc p.prior) := by
      rw [h.store, ← hpl]
      exact find_display_some h.disk hpd
    rw [fail_some k hp hfind]
    have hcur : sel s.pending p.prior.loc p.prior ∈
        ({ i with pending := i.pending.filter (fun q => q.id != k) } : Index).store := by
      show _ ∈ i.store
      rw [h.store, display_eq]
      exact List.mem_map_of_mem hpd
    have hT : (target (i.pending.filter (fun q => q.id != k)) p.row.loc p.prior).loc =
        (sel s.pending p.prior.loc p.prior).loc := by
      rw [target_eq, ← hpl, sel_loc, sel_loc]
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ :=
      replaceRow_spec (core_pending h.core (i.pending.filter (fun q => q.id != k)) i.nextId)
        h.locs hcur hT
    have hpend' : (i.pending.filter (fun q => q.id != k)).map toPending =
        s.pending.filter (fun q => q.id != k) := by
      rw [← h.pend]
      exact filter_map_toPending i.pending (fun q => q.id != k)
    refine ⟨c1, c2, ?_, by rw [c4]; exact h.today, by rw [c6]; exact h.nextId,
      by rw [c5]; exact hpend',
      fun q hq => by rw [c5] at hq; exact h.prior q (List.mem_filter.mp hq).1,
      by rw [c5]; exact h.ids.sublist (List.filter_sublist.map _),
      fun q hq => by rw [c5] at hq; rw [c6]; exact h.idsLt q (List.mem_filter.mp hq).1, h.disk⟩
    rw [c3]
    show replaceLoc i.store _ = State.display ⟨s.disk, s.today, _, s.nextId⟩
    rw [h.store, display_eq, display_eq, replaceLoc, List.map_map]
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp]
    by_cases hxl : x.loc = p.prior.loc
    · have hxe : x = p.prior := eq_of_loc h.disk hx hpd hxl
      subst hxe
      have hc : (sel s.pending p.prior.loc p.prior).loc =
          (target (i.pending.filter (fun q => q.id != k)) p.row.loc p.prior).loc := by
        rw [sel_loc, hT, sel_loc]
      simp only [hc, ↓reduceIte]
      rw [target_eq, hpend', ← hpl]
    · have hc : ¬ (sel s.pending x.loc x).loc =
          (target (i.pending.filter (fun q => q.id != k)) p.row.loc p.prior).loc := by
        rw [sel_loc, hT, sel_loc]
        exact hxl
      simp only [hc, ↓reduceIte]
      symm
      apply sel_filter
      intro q hq hqk e
      rw [← h.pend] at hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      have hrk : r.id = k := by simpa [toPending] using hqk
      have := ids_unique h.ids hr hpm (by rw [hrk, hpk])
      subst this
      exact hxl (e.symm.trans hpl.symm)

theorem rel_step {i : Index} {s : State} (h : Rel i s) (op : Op) (hw : opWF op = true) :
    Rel (i.step Cfg0 op) (specStep s op) := by
  cases op with
  | file f ts => exact rel_file h hw
  | date d => exact rel_date h d
  | act loc a => exact rel_act h loc a
  | resolve k o =>
    cases o with
    | fail => exact rel_fail h k
    | ok f ts => exact rel_file (rel_fail h k) hw

theorem rel_fold (ops : List Op) (hw : ∀ o ∈ ops, opWF o = true) :
    ∀ (i : Index) (s : State), Rel i s →
      Rel (ops.foldl (Index.step Cfg0) i) (ops.foldl specStep s) := by
  induction ops with
  | nil => exact fun _ _ h => h
  | cons op ops ih =>
    intro i s h
    exact ih (fun o ho => hw o (List.mem_cons_of_mem _ ho)) _ _
      (rel_step h op (hw op List.mem_cons_self))

theorem rel_run {init : List Task} {ops : List Op} (h : wf init ops = true) (t0 : Date) :
    Rel (run Cfg0 init t0 ops) (specRun init t0 ops) := by
  unfold wf at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact rel_fold ops h.2 _ _ (rel_build h.1 t0)

end StrataAgenda
