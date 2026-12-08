import AnthologyAgenda.IndexOps

namespace AnthologyAgenda

open Anthology

theorem applyAction_loc {cd cf : Bool} {today : Date} {t t' : Task} {a : Action}
    (h : applyAction cd cf today t a = .updated t') : t'.loc = t.loc := by
  cases a <;> simp only [applyAction] at h <;> (repeat' split at h) <;> cases h <;> rfl

theorem replayOne_loc (p : Pending) (t : Task) : (replayOne p t).loc = t.loc := by
  unfold replayOne
  split
  · rfl
  · cases h : applyAction true true p.today t p.action with
    | refused r => rfl
    | updated t' => exact applyAction_loc h

theorem replayAt_cons (p : Pending) (ps : List Pending) (l : Loc) (x : Task) :
    replayAt (p :: ps) l x = replayAt ps l (if p.loc = l then replayOne p x else x) := rfl

theorem replayAt_loc (ps : List Pending) (l : Loc) (x : Task) : (replayAt ps l x).loc = x.loc := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    rw [replayAt_cons, ih]
    split
    · exact replayOne_loc p x
    · rfl

theorem replayAt_none {ps : List Pending} {l : Loc} (x : Task) (h : ∀ p ∈ ps, p.loc ≠ l) :
    replayAt ps l x = x := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    rw [replayAt_cons, ite_eq_right (h p List.mem_cons_self)]
    exact ih x (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem replayAt_filter {ps : List Pending} {l : Loc} (q : Pending → Bool) (x : Task)
    (h : ∀ p ∈ ps, q p = false → p.loc ≠ l) : replayAt (ps.filter q) l x = replayAt ps l x := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    have ih' := fun y => ih y (fun r hr => h r (List.mem_cons_of_mem _ hr))
    rw [List.filter_cons]
    split
    · rw [replayAt_cons, replayAt_cons]
      exact ih' _
    · rename_i hq
      rw [replayAt_cons, ite_eq_right (h p List.mem_cons_self (by simpa using hq))]
      exact ih' x

theorem replayAt_append (ps qs : List Pending) (l : Loc) (x : Task) :
    replayAt (ps ++ qs) l x = replayAt qs l (replayAt ps l x) := by
  unfold replayAt
  rw [List.foldl_append]

theorem replayAt_filterMap {ps : List Pending} {f : Nat} {e : Edit} {ts : List Task} {l : Loc}
    (hl : l.path ≠ f) (x : Task) :
    replayAt (ps.filterMap (remapPending f e ts)) l x = replayAt ps l x := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    rw [List.filterMap_cons]
    by_cases hp : p.loc.path ≠ f
    · have e1 : remapPending f e ts p = some p := by simp [remapPending, remapPendingWith, hp]
      rw [e1, replayAt_cons, replayAt_cons]
      exact ih _
    · have hpl : p.loc ≠ l := fun e' => hp (by rw [e']; exact hl)
      rw [replayAt_cons, ite_eq_right hpl]
      have hpf : p.loc.path = f := by simpa using hp
      cases hr : remapPending f e ts p with
      | none => exact ih x
      | some q =>
        have hq : q.loc.path = f := by
          simp only [remapPending, remapPendingWith, hp, ↓reduceIte] at hr
          split at hr
          · cases hr
          · split at hr
            · cases hr
            · split at hr
              · cases hr
                rfl
              · cases hr
        rw [replayAt_cons, ite_eq_right (fun e' => hl (by rw [← e', hq]))]
        exact ih x

theorem display_locs {s : State} (h : s.disk.Pairwise LocNe) : s.display.Pairwise LocNe := by
  unfold State.display
  rw [List.pairwise_map]
  exact h.imp (fun hne e => hne (by rw [← replayAt_loc s.pending _ _, e, replayAt_loc]))

theorem mem_display {s : State} {t : Task} (ht : t ∈ s.display) :
    ∃ x ∈ s.disk, t = replayAt s.pending x.loc x := by
  obtain ⟨x, hx, e⟩ := List.mem_map.mp ht
  exact ⟨x, hx, e.symm⟩

theorem find_display_some {s : State} (hd : s.disk.Pairwise LocNe) {x : Task} (hx : x ∈ s.disk) :
    s.display.find? (fun y => y.loc == x.loc) = some (replayAt s.pending x.loc x) := by
  have hm : replayAt s.pending x.loc x ∈ s.display := List.mem_map_of_mem hx
  cases hf : s.display.find? (fun y => y.loc == x.loc) with
  | none =>
    have := List.find?_eq_none.mp hf _ hm
    simp [replayAt_loc] at this
  | some c =>
    have hc := List.mem_of_find?_eq_some hf
    have hcl : c.loc = x.loc := by simpa using List.find?_some hf
    exact congrArg some (eq_of_loc (display_locs hd) hc hm (by rw [hcl, replayAt_loc]))

theorem ids_unique {ps : List Pending} (h : (ps.map (·.id)).Pairwise (· < ·)) {p q : Pending}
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

theorem remapPending_id {f : Nat} {e : Edit} {ts : List Task} {p q : Pending}
    (h : remapPending f e ts p = some q) : q.id = p.id := by
  unfold remapPending remapPendingWith at h
  split at h
  · cases h
    rfl
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
          rfl
        · cases h

theorem filterMap_ids_sublist (ps : List Pending) (f : Nat) (e : Edit) (ts : List Task) :
    ((ps.filterMap (remapPending f e ts)).map (·.id)).Sublist (ps.map (·.id)) := by
  induction ps with
  | nil => exact List.Sublist.slnil
  | cons p ps ih =>
    rw [List.filterMap_cons]
    cases hr : remapPending f e ts p with
    | none => exact ih.cons _
    | some q =>
      rw [List.map_cons, List.map_cons, remapPending_id hr]
      exact ih.cons_cons _

structure Rel (i : Index) (s : State) : Prop where
  core : Core i i.store
  locs : i.store.Pairwise LocNe
  store : i.store = s.display
  today : i.today = s.today
  nextId : i.nextId = s.nextId
  pend : i.pending.actions = s.pending
  tickets : i.pending.tickets = s.tickets
  base : ∀ y ∈ i.pending.base, y ∈ s.disk
  cover : ∀ p ∈ s.pending, ∃ y ∈ i.pending.base, y.loc = p.loc
  ids : (s.pending.map (·.id)).Pairwise (· < ·)
  idsLt : ∀ p ∈ s.pending, p.id < s.nextId
  disk : s.disk.Pairwise LocNe

theorem baseRow_eq {i : Index} {s : State} (h : Rel i s) {l : Loc} (hc : ∃ y ∈ i.pending.base, y.loc = l)
    {x : Task} (hx : x ∈ s.disk) (hxl : x.loc = l) (d : Task) : i.pending.baseRow l d = x := by
  unfold Writes.baseRow
  obtain ⟨y, hy, hyl⟩ := hc
  cases hf : i.pending.base.find? (fun z => z.loc == l) with
  | none =>
    have := List.find?_eq_none.mp hf y hy
    simp [hyl] at this
  | some z =>
    have hz := List.mem_of_find?_eq_some hf
    have hzl : z.loc = l := by simpa using List.find?_some hf
    exact eq_of_loc h.disk (h.base z hz) hx (hzl.trans hxl.symm)

theorem rel_build {init : List Task} (h : nodupLocs init = true) (t0 : Date) :
    Rel (build Cfg0 init t0) (initState init t0) := by
  have hl := pairwise_loc_of_nodupLocs h
  have c := core_addAll init (core_empty t0) (by rw [List.append_nil]; exact hl)
  have r := addAll_rest init (Index.empty t0)
  have c' : Core (init.foldl (Index.addTask Cfg0) (Index.empty t0)) init :=
    core_perm (by simpa using c) (List.reverse_perm _)
  have hpend : (init.foldl (Index.addTask Cfg0) (Index.empty t0)).pending = ⟨[], [], []⟩ := r.2.2.1
  refine ⟨core_store c' init, hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.Pairwise.nil, ?_, hl⟩
  · show init = init.map (fun x => replayAt [] x.loc x)
    exact (List.map_id' init).symm
  · show (init.foldl (Index.addTask Cfg0) (Index.empty t0)).today = t0
    rw [r.1]
    rfl
  · show (init.foldl (Index.addTask Cfg0) (Index.empty t0)).nextId = 0
    rw [r.2.2.2]
    rfl
  · show (init.foldl (Index.addTask Cfg0) (Index.empty t0)).pending.actions = []
    rw [hpend]
  · show (init.foldl (Index.addTask Cfg0) (Index.empty t0)).pending.tickets = []
    rw [hpend]
  · intro y hy
    have : y ∈ (init.foldl (Index.addTask Cfg0) (Index.empty t0)).pending.base := hy
    rw [hpend] at this
    cases this
  · intro p hp
    cases hp
  · intro p hp
    cases hp

theorem display_applyFile (s : State) (f : Nat) (ts : List Task) (hp : ∀ x ∈ ts, x.loc.path = f) :
    (s.applyFile f ts).display = s.display.filter (fun x => x.loc.path != f) ++ ts := by
  unfold State.display
  simp only [State.applyFile, List.map_append]
  congr 1
  · rw [List.filter_map]
    have e : (fun x => x.loc.path != f) ∘ (fun x => replayAt s.pending x.loc x) =
        (fun x => x.loc.path != f) := by
      funext x
      simp [Function.comp, replayAt_loc]
    rw [e]
    apply List.map_congr_left
    intro x hx
    have hx' := (List.mem_filter.mp hx).2
    apply replayAt_filter
    intro p _ hq e
    rw [e] at hq
    simp_all
  · rw [List.map_congr_left (fun x hx => replayAt_none x (fun p hp' e => by
      have := (List.mem_filter.mp hp').2
      rw [e, hp x hx] at this
      simp at this)), List.map_id']

theorem applyFile_cfg0 (i : Index) (f : Nat) (ts : List Task) :
    i.applyFile Cfg0 f ts =
      { i.applyRows Cfg0 f ts with
        pending := ⟨i.pending.actions.filter (fun p => p.loc.path != f),
          i.pending.base.filter (fun x => x.loc.path != f), i.pending.tickets⟩ } := rfl

theorem rel_file {i : Index} {s : State} {f : Nat} {ts : List Task} (h : Rel i s)
    (hw : fileWF f ts = true) : Rel (i.applyFile Cfg0 f ts) (s.applyFile f ts) := by
  obtain ⟨hpath, hts⟩ := fileWF_facts hw
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := applyRows_spec h.core h.locs hw
  rw [applyFile_cfg0]
  refine ⟨core_pending c1 _ _, c2, ?_, ?_, ?_, ?_, h.tickets, ?_, ?_, ?_, ?_, ?_⟩
  · show (i.applyRows Cfg0 f ts).store = _
    rw [c3, display_applyFile s f ts hpath, h.store]
  · show (i.applyRows Cfg0 f ts).today = _
    rw [c4, h.today]
    rfl
  · show (i.applyRows Cfg0 f ts).nextId = _
    rw [c6, h.nextId]
    rfl
  · show i.pending.actions.filter _ = s.pending.filter _
    rw [h.pend]
  · intro y hy
    have hy' := List.mem_filter.mp hy
    exact List.mem_append_left _ (List.mem_filter.mpr ⟨h.base y hy'.1, hy'.2⟩)
  · intro p hp
    have hp' := List.mem_filter.mp hp
    obtain ⟨y, hy, hyl⟩ := h.cover p hp'.1
    refine ⟨y, List.mem_filter.mpr ⟨hy, ?_⟩, hyl⟩
    rw [hyl]
    exact hp'.2
  · exact h.ids.sublist (List.filter_sublist.map _)
  · intro p hp
    exact h.idsLt p (List.mem_filter.mp hp).1
  · exact pairwise_split_paths h.disk hts hpath

theorem rel_date {i : Index} {s : State} (h : Rel i s) (d : Date) :
    Rel (i.setToday Cfg0 d) { s with today := d } := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := setToday_spec h.core h.locs d
  refine ⟨c1, by rw [c2]; exact h.locs, by rw [c2, h.store]; rfl, c3, by rw [c5, h.nextId],
    by rw [c4, h.pend], by rw [c4, h.tickets], fun y hy => h.base y (c4 ▸ hy),
    fun p hp => by rw [c4]; exact h.cover p hp, h.ids, h.idsLt, h.disk⟩

theorem display_act {s : State} (hd : s.disk.Pairwise LocNe) {loc : Loc} {a : Action} {t t' : Task}
    (hf : s.display.find? (fun x => x.loc == loc) = some t) (hs : t.status = .open_)
    (ha : applyAction true true s.today t a = .updated t') (n : Nat) :
    ({ s with
      pending := s.pending ++ [⟨n, loc, a, s.today, t'.text⟩],
      tickets := s.tickets ++ [(n, loc.path)],
      nextId := n + 1 } : State).display =
      replaceLoc s.display t' := by
  have htm : t ∈ s.display := List.mem_of_find?_eq_some hf
  have htl : t.loc = loc := by simpa using List.find?_some hf
  have hl' := applyAction_loc ha
  obtain ⟨z, hz, hzt⟩ := mem_display htm
  have hzl : z.loc = loc := by rw [← htl, hzt, replayAt_loc]
  unfold State.display replaceLoc
  simp only [List.map_map]
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp, replayAt_append, replayAt_cons, replayAt_loc]
  by_cases hxl : x.loc = loc
  · have hxz : x = z := eq_of_loc hd hx hz (hxl.trans hzl.symm)
    subst hxz
    have e1 : (⟨n, loc, a, s.today, t'.text⟩ : Pending).loc = x.loc := hxl.symm
    rw [ite_eq_left e1, ← hzt, ite_eq_left (by rw [hl', htl, hxl])]
    show replayAt [] x.loc (replayOne ⟨n, loc, a, s.today, t'.text⟩ t) = t'
    unfold replayOne
    simp only [hs, ne_eq, not_true_eq_false, ↓reduceIte]
    show (match applyAction true true s.today t a with
      | .updated t' => t'
      | .refused _ => t) = t'
    rw [ha]
  · have e1 : ¬ (⟨n, loc, a, s.today, t'.text⟩ : Pending).loc = x.loc := fun e => hxl e.symm
    rw [ite_eq_right e1, ite_eq_right (by rw [hl', htl]; exact hxl)]
    rfl

theorem step_act (i : Index) (loc : Loc) (a : Action) :
    i.step Cfg0 (.act loc a) =
      match i.optimistic Cfg0 loc a with
      | .refused _ => i
      | .applied i' _ => i' := rfl

theorem specStep_act (s : State) (loc : Loc) (a : Action) :
    specStep s (.act loc a) =
      match actOn true true s.display s.today loc a with
      | .updated t' =>
        { s with
          pending := s.pending ++ [⟨s.nextId, loc, a, s.today, t'.text⟩],
          tickets := s.tickets ++ [(s.nextId, loc.path)],
          nextId := s.nextId + 1 }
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
          pending := ⟨i.pending.actions ++ [⟨i.nextId, loc, a, i.today, t'.text⟩],
            if i.pending.actions.any (fun p => p.loc == loc) then i.pending.base
            else t :: i.pending.base,
            i.pending.tickets ++ [(i.nextId, loc.path)]⟩,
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
  · obtain ⟨t, hf, hst, hap, ho⟩ := optimistic_updated h ha
    rw [ho]
    simp only
    have htm : t ∈ s.display := List.mem_of_find?_eq_some hf
    have htl : t.loc = loc := by simpa using List.find?_some hf
    have hl' := applyAction_loc hap
    have hstore : t ∈ i.store := by rw [h.store]; exact htm
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := replaceRow_spec h.core h.locs hstore hl'
    obtain ⟨z, hz, hzt⟩ := mem_display htm
    have hzl : z.loc = loc := by rw [← htl, hzt, replayAt_loc]
    refine ⟨core_pending c1 _ _, c2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.disk⟩
    · show (i.replaceRow Cfg0 t t').store = _
      rw [c3, h.store, display_act h.disk hf hst hap]
    · show (i.replaceRow Cfg0 t t').today = s.today
      rw [c4, h.today]
    · show i.nextId + 1 = s.nextId + 1
      rw [h.nextId]
    · show i.pending.actions ++ [⟨i.nextId, loc, a, i.today, t'.text⟩] =
        s.pending ++ [⟨s.nextId, loc, a, s.today, t'.text⟩]
      rw [h.pend, h.nextId, h.today]
    · show i.pending.tickets ++ [(i.nextId, loc.path)] = s.tickets ++ [(s.nextId, loc.path)]
      rw [h.tickets, h.nextId]
    · intro y hy
      split at hy
      · exact h.base y hy
      · rename_i hany
        rcases List.mem_cons.mp hy with e | hy
        · subst e
          have hnone : ∀ p ∈ s.pending, p.loc ≠ z.loc := by
            intro p hp e
            rw [← h.pend] at hp
            apply hany
            exact List.any_eq_true.mpr ⟨p, hp, by simp [e, hzl]⟩
          rw [hzt, replayAt_none z hnone]
          exact hz
        · exact h.base y hy
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨y, hy, hyl⟩ := h.cover p hp
        refine ⟨y, ?_, hyl⟩
        split
        · exact hy
        · exact List.mem_cons_of_mem _ hy
      · rw [List.mem_singleton] at hp
        subst hp
        split
        · rename_i hany
          obtain ⟨q, hq, hql⟩ := List.any_eq_true.mp hany
          rw [h.pend] at hq
          obtain ⟨y, hy, hyl⟩ := h.cover q hq
          exact ⟨y, hy, hyl.trans (by simpa using hql)⟩
        · exact ⟨t, List.mem_cons_self, htl⟩
    · rw [List.map_append, List.pairwise_append]
      refine ⟨h.ids, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
      rw [List.map_singleton, List.mem_singleton] at hy
      subst hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact h.idsLt p hp
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact Nat.lt_succ_of_lt (h.idsLt p hp)
      · rw [List.mem_singleton] at hp
        subst hp
        exact Nat.lt_succ_self _

theorem reshow_some {i : Index} {acts : List Pending} {l : Loc} {cur : Task}
    (hc : i.store.find? (fun x => x.loc == l) = some cur) :
    i.reshow Cfg0 acts l =
      ({ i with pending := { i.pending with actions := acts } } : Index).replaceRow Cfg0 cur
        (replayAt acts l (i.pending.baseRow l cur)) := by
  unfold Index.reshow
  rw [hc]

theorem rel_reshow {i : Index} {s : State} (h : Rel i s) {p : Pending} (hp : p ∈ s.pending)
    (r : Pending → Bool) (hr : ∀ q ∈ s.pending, r q = false → q.loc = p.loc) :
    Rel (i.reshow Cfg0 (s.pending.filter r) p.loc) { s with pending := s.pending.filter r } := by
  obtain ⟨x, hxb, hxl⟩ := h.cover p hp
  have hx := h.base x hxb
  have hfind : i.store.find? (fun y => y.loc == p.loc) = some (replayAt s.pending x.loc x) := by
    rw [h.store, ← hxl]
    exact find_display_some h.disk hx
  rw [reshow_some hfind, baseRow_eq h ⟨x, hxb, hxl⟩ hx hxl]
  have hcur : replayAt s.pending x.loc x ∈
      ({ i with pending := { i.pending with actions := s.pending.filter r } } : Index).store := by
    show _ ∈ i.store
    rw [h.store]
    exact List.mem_map_of_mem hx
  have hT : (replayAt (s.pending.filter r) p.loc x).loc = (replayAt s.pending x.loc x).loc := by
    rw [replayAt_loc, replayAt_loc]
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ :=
    replaceRow_spec (core_pending h.core { i.pending with actions := s.pending.filter r } i.nextId)
      h.locs hcur hT
  refine ⟨c1, c2, ?_, by rw [c4]; exact h.today, by rw [c6]; exact h.nextId,
    by rw [c5], by rw [c5]; exact h.tickets, fun y hy => by rw [c5] at hy; exact h.base y hy,
    fun q hq => by rw [c5]; exact h.cover q (List.mem_filter.mp hq).1,
    h.ids.sublist (List.filter_sublist.map _),
    fun q hq => h.idsLt q (List.mem_filter.mp hq).1, h.disk⟩
  rw [c3]
  show replaceLoc i.store _ = List.map _ s.disk
  rw [h.store]
  unfold State.display replaceLoc
  rw [List.map_map]
  apply List.map_congr_left
  intro y hy
  show (if (replayAt s.pending y.loc y).loc = (replayAt (s.pending.filter r) p.loc x).loc
      then replayAt (s.pending.filter r) p.loc x else replayAt s.pending y.loc y) =
    replayAt (s.pending.filter r) y.loc y
  rw [replayAt_loc, replayAt_loc]
  by_cases hyl : y.loc = x.loc
  · have hyx : y = x := eq_of_loc h.disk hy hx hyl
    subst hyx
    rw [ite_eq_left rfl, hxl]
  · rw [ite_eq_right hyl]
    symm
    apply replayAt_filter
    intro q hq hqr e
    exact hyl (by rw [← e, hr q hq hqr, hxl])

theorem find_id_none {ps : List Pending} {k : Nat} (h : ps.find? (fun p => p.id == k) = none) :
    ps.filter (fun p => p.id != k) = ps := by
  rw [List.filter_eq_self]
  intro q hq
  have := List.find?_eq_none.mp h q hq
  simpa using this

theorem fail_none {i : Index} {k : Nat} (hp : i.pending.actions.find? (fun p => p.id == k) = none) :
    i.fail Cfg0 k = i := by
  unfold Index.fail
  rw [hp]

theorem fail_some {i : Index} {k : Nat} {p : Pending}
    (hp : i.pending.actions.find? (fun p => p.id == k) = some p) :
    i.fail Cfg0 k = i.reshow Cfg0 (dropFrom i.pending.actions k) p.loc := by
  unfold Index.fail
  rw [hp]

theorem dropFrom_none {ps : List Pending} {k : Nat} (hp : ps.find? (fun p => p.id == k) = none) :
    dropFrom ps k = ps := by
  unfold dropFrom
  rw [hp]

theorem dropFrom_some {ps : List Pending} {k : Nat} {p : Pending}
    (hp : ps.find? (fun p => p.id == k) = some p) :
    dropFrom ps k = ps.filter (fun q => !(q.loc == p.loc && decide (k ≤ q.id))) := by
  unfold dropFrom
  rw [hp]

theorem dropOne_none {i : Index} {k : Nat}
    (hp : i.pending.actions.find? (fun p => p.id == k) = none) : i.dropOne Cfg0 k = i := by
  unfold Index.dropOne
  rw [hp]

theorem dropOne_some {i : Index} {k : Nat} {p : Pending}
    (hp : i.pending.actions.find? (fun p => p.id == k) = some p) :
    i.dropOne Cfg0 k = i.reshow Cfg0 (i.pending.actions.filter (fun q => q.id != k)) p.loc := by
  unfold Index.dropOne
  rw [hp]

theorem rel_fail {i : Index} {s : State} (h : Rel i s) (k : Nat) :
    Rel (i.fail Cfg0 k) { s with pending := dropFrom s.pending k } := by
  rcases hp : i.pending.actions.find? (fun p => p.id == k) with _ | p
  · rw [fail_none hp]
    rw [h.pend] at hp
    rw [dropFrom_none hp]
    exact h
  · rw [fail_some hp, h.pend]
    rw [h.pend] at hp
    rw [dropFrom_some hp]
    apply rel_reshow h (List.mem_of_find?_eq_some hp)
    intro q _ hq
    simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hq
    exact hq.1

theorem rel_dropOne {i : Index} {s : State} (h : Rel i s) (k : Nat) :
    Rel (i.dropOne Cfg0 k) { s with pending := s.pending.filter (fun p => p.id != k) } := by
  rcases hp : i.pending.actions.find? (fun p => p.id == k) with _ | p
  · rw [dropOne_none hp]
    rw [h.pend] at hp
    rw [find_id_none hp]
    exact h
  · rw [dropOne_some hp, h.pend]
    rw [h.pend] at hp
    have hpm := List.mem_of_find?_eq_some hp
    have hpk : p.id = k := by simpa using List.find?_some hp
    apply rel_reshow h hpm
    intro q hq hqk
    have : q.id = k := by simpa using hqk
    rw [ids_unique h.ids hq hpm (this.trans hpk.symm)]

theorem fileWF_map {f : Nat} {ts : List Task} (g : Task → Task) (hg : ∀ x, (g x).loc = x.loc)
    (hw : fileWF f ts = true) : fileWF f (ts.map g) = true := by
  obtain ⟨hpath, hts⟩ := fileWF_facts hw
  unfold fileWF
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_map]
  refine ⟨fun y ⟨x, hx, e⟩ => by rw [← e, hg]; exact hpath x hx, nodupLocs_of_pairwise ?_⟩
  rw [List.pairwise_map]
  exact hts.imp (fun hne e => hne (by rw [← hg, e, hg]))

theorem applyOwn_cfg0 (i : Index) (f : Nat) (ts : List Task) (e : Edit) :
    i.applyOwn Cfg0 f ts e =
      { i.applyRows Cfg0 f
          (ts.map (fun x => replayAt (i.pending.actions.filterMap (remapPending f e ts)) x.loc x)) with
        pending := ⟨i.pending.actions.filterMap (remapPending f e ts),
          i.pending.base.filter (fun x => x.loc.path != f) ++ ts, i.pending.tickets⟩ } := rfl

theorem rel_own {i : Index} {s : State} {f : Nat} {ts : List Task} (e : Edit) (h : Rel i s)
    (hw : fileWF f ts = true) : Rel (i.applyOwn Cfg0 f ts e) (s.applyOwn f ts e) := by
  obtain ⟨hpath, hts⟩ := fileWF_facts hw
  let acts := s.pending.filterMap (remapPending f e ts)
  have hw' := fileWF_map (fun x => replayAt acts x.loc x) (fun x => replayAt_loc _ _ _) hw
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := applyRows_spec h.core h.locs hw'
  rw [applyOwn_cfg0, h.pend]
  refine ⟨core_pending c1 _ _, c2, ?_, ?_, ?_, rfl, h.tickets, ?_, ?_, ?_, ?_, ?_⟩
  · show (i.applyRows Cfg0 f _).store = _
    rw [c3, h.store]
    unfold State.display State.applyOwn
    simp only [List.map_append]
    congr 1
    rw [List.filter_map]
    have ef : (fun x => x.loc.path != f) ∘ (fun x => replayAt s.pending x.loc x) =
        (fun x => x.loc.path != f) := by
      funext x
      simp [Function.comp, replayAt_loc]
    rw [ef]
    apply List.map_congr_left
    intro x hx
    have hx' : x.loc.path ≠ f := by simpa using (List.mem_filter.mp hx).2
    exact (replayAt_filterMap hx' x).symm
  · show (i.applyRows Cfg0 f _).today = _
    rw [c4, h.today]
    rfl
  · show (i.applyRows Cfg0 f _).nextId = _
    rw [c6, h.nextId]
    rfl
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · have hy' := List.mem_filter.mp hy
      exact List.mem_append_left _ (List.mem_filter.mpr ⟨h.base y hy'.1, hy'.2⟩)
    · exact List.mem_append_right _ hy
  · intro q hq
    obtain ⟨p, hp, hr⟩ := List.mem_filterMap.mp hq
    unfold remapPending remapPendingWith at hr
    split at hr
    · rename_i hpf
      cases hr
      obtain ⟨y, hy, hyl⟩ := h.cover q hp
      refine ⟨y, List.mem_append_left _ (List.mem_filter.mpr ⟨hy, ?_⟩), hyl⟩
      rw [hyl]
      simpa using hpf
    · split at hr
      · cases hr
      · rename_i o _
        split at hr
        · cases hr
        · rename_i x hfind
          split at hr
          · cases hr
            exact ⟨x, List.mem_append_right _ (List.mem_of_find?_eq_some hfind),
              by simpa using List.find?_some hfind⟩
          · cases hr
  · exact h.ids.sublist (filterMap_ids_sublist _ _ _ _)
  · intro q hq
    obtain ⟨p, hp, hr⟩ := List.mem_filterMap.mp hq
    rw [remapPending_id hr]
    exact h.idsLt p hp
  · exact pairwise_split_paths h.disk hts hpath

theorem succeed_cfg0 (i : Index) (k f : Nat) (ts : List Task) (e : Edit) :
    i.succeed Cfg0 k f ts e =
      if ticketPathOk i.pending.tickets k f then (i.dropOne Cfg0 k).applyOwn Cfg0 f ts e
      else i := by
  unfold Index.succeed
  cases ticketPathOk i.pending.tickets k f <;> simp [Cfg0]

theorem rel_step {i : Index} {s : State} (h : Rel i s) (op : Op) (hw : opWF op = true) :
    Rel (i.step Cfg0 op) (specStep s op) := by
  cases op with
  | file f ts => exact rel_file h hw
  | date d => exact rel_date h d
  | act loc a => exact rel_act h loc a
  | resolve k o =>
    cases o with
    | fail => exact rel_fail h k
    | ok f ts e =>
      show Rel (i.succeed Cfg0 k f ts e) _
      rw [succeed_cfg0, h.tickets]
      simp only [specStep]
      split
      · exact rel_own e (rel_dropOne h k) hw
      · exact h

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

end AnthologyAgenda
