import AnthologyIndex.CurrentProofs
import AnthologyAgenda.Theorems

namespace AnthologyIndex

open AnthologyWatch (Path Meta Table find keys inoAt wanted dedup
  find_none_iff find_some_mem find_of_mem mem_dedup nodup_dedup)

private theorem outside_path (env : Env) (q : Path) (a b : Option Content) (c : Change)
    (hc : c ∈ outside env q a b) : c.path = q := by
  unfold outside at hc
  split at hc
  · cases hc
  · cases hc with
    | head => rfl
    | tail _ h => cases h

private theorem filter_outside_eq (env : Env) (p : Path) (a b : Option Content) :
    (outside env p a b).filter (fun c => c.path == p) = outside env p a b := by
  apply List.filter_eq_self.2
  intro c hc
  exact beq_iff_eq.2 (outside_path env p a b c hc)

private theorem filter_outside_ne (env : Env) {q p : Path} (hne : q ≠ p) (a b : Option Content) :
    (outside env q a b).filter (fun c => c.path == p) = [] := by
  apply List.filter_eq_nil_iff.2
  intro c hc
  rw [outside_path env q a b c hc]
  rw [beq_false_of_ne hne]; simp

private theorem writeBack_none_content {msg : Msg} {b : WriteBack}
    (hb : writeBack msg = some b) (he : b.edit = none) : b.content = b.base := by
  cases msg with
  | own _ w =>
    cases w with
    | none => simp [writeBack, writeBackWith] at hb
    | some w0 =>
      unfold writeBack writeBackWith at hb
      cases hw : w0.what with
      | saved _ => simp [hw] at hb
      | edited _ _ _ _ => simp [hw, correct] at hb; subst hb; cases he
      | stopped _ _ => simp [hw] at hb; subst hb; rfl
  | _ => simp [writeBack, writeBackWith] at hb

private theorem filter_feedBack_eq (env : Env) (i j : Index) {b : WriteBack} {p : Path}
    (hbp : b.path = p) (hnone : b.edit = none → b.content = b.base) :
    (feedBack correct env i j b).filter (fun c => c.path == p) =
      outside env p (i.contentAt p) (shownAs j p b.base) ++
      [match b.edit with
        | some e => .ours p (tasksOf env p (shownAs j p b.content)) b.id e
        | none => .failed p b.id] ++
      outside env p (shownAs j p b.content) (j.contentAt p) := by
  subst hbp
  unfold feedBack
  have hbh : correct.baseIsHeld = false := rfl
  have hss : correct.stoppedIsSilent = false := rfl
  simp only [hbh, hss, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    List.filter_append, filter_outside_eq]
  have hafter : (if b.edit.isNone = true then shownAs j b.path b.base else shownAs j b.path b.content) =
      shownAs j b.path b.content := by
    cases he : b.edit with
    | none => simp [hnone he]
    | some _ => simp
  rw [hafter]
  unfold resultOf
  cases b.edit <;> simp [Change.path]

private theorem filter_feedBack_ne (env : Env) (i j : Index) {b : WriteBack} {p : Path}
    (hne : b.path ≠ p) :
    (feedBack correct env i j b).filter (fun c => c.path == p) = [] := by
  unfold feedBack
  simp only [List.filter_append, filter_outside_ne env hne, List.nil_append, List.append_nil]
  unfold resultOf
  cases b.edit <;> simp [Change.path, beq_false_of_ne hne]

private theorem filter_flatMap_outside (env : Env) (i j : Index) (p : Path) :
    ∀ (l : List Path), l.Nodup →
      (l.flatMap (fun q => outside env q (i.contentAt q) (j.contentAt q))).filter (fun c => c.path == p) =
        if p ∈ l then outside env p (i.contentAt p) (j.contentAt p) else []
  | [], _ => rfl
  | a :: as, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.filter_append, filter_flatMap_outside env i j p as hnd.2]
    by_cases hap : a = p
    · subst hap
      rw [filter_outside_eq]
      simp [hnd.1]
    · rw [filter_outside_ne env hap, List.nil_append]
      have hiff : p ∈ a :: as ↔ p ∈ as := by
        simp [List.mem_cons, Ne.symm hap]
      by_cases hmem : p ∈ as
      · simp [hiff.2 hmem, hmem]
      · simp [mt hiff.1 hmem, hmem]

theorem agenda_changes_exact_proof : AgendaChangesExact correct := by
  intro env steps s p hl
  dsimp only
  let i := run correct env steps
  let out := stepWith correct env i s
  have hwi : IndexWF env i := indexWF_run hl steps
  change out.agenda.filter (fun c => c.path == p) = changesAt env s.msg i out.index p
  by_cases hrl : s.msg = .rootLost
  · have hout : out = quiet i := by unfold out stepWith; rw [hrl]; rfl
    rw [hout]
    simp [quiet, changesAt, writeBack, writeBackWith, hrl, outside]
  · have hstep : out = refresh correct env i s := by
      unfold out stepWith
      cases hm : s.msg with
      | rootLost => exact absurd hm hrl
      | _ => rfl
    have htbl_r : out.index.table = prune correct env (nextUnreadable correct env i s.msg) s.view
        (filesWith correct (nextEntries correct i s)) := by
      change out.index.table = _; rw [hstep]; rfl
    have hunr_r : out.index.unreadable = nextUnreadable correct env i s.msg := by
      change out.index.unreadable = _; rw [hstep]; rfl
    have hmem_r : out.index.memory = (gather correct env i (prune correct env (nextUnreadable correct env i s.msg) s.view
        (filesWith correct (nextEntries correct i s))) (nextUnreadable correct env i s.msg) s).memory := by
      change out.index.memory = _; rw [hstep]; rfl
    let sc := (dedup (keys out.index.table ++ i.paths)).filter (fun q =>
      touched i.state ⟨out.index.table, out.index.unreadable, out.index.memory⟩ q ||
        (correct.rewritesTouched && namesWith correct env s.msg q))
    have hsc_nd : sc.Nodup := (List.filter_sublist).nodup (nodup_dedup _)
    have haeq : out.agenda = feedWith correct env s.msg sc i out.index := by
      have h1 : out.agenda = (refresh correct env i s).agenda := by rw [hstep]
      have h2 : out.index = (refresh correct env i s).index := by rw [hstep]
      rw [h1]; unfold refresh; dsimp only
      simp only [sc, htbl_r, hunr_r, hmem_r]
      exact congrArg (feedWith correct env s.msg _ i) h2.symm
    have hnot_sc : p ∉ sc → i.contentAt p = out.index.contentAt p := by
      intro hnp
      have hwj : IndexWF env out.index := by
        have h := indexWF_run hl (steps ++ [s])
        rw [run_snoc] at h; exact h
      unfold Index.contentAt
      rw [hwi.rows_exact p, hwj.rows_exact p]
      have hset := not_scope_settle_eq hwi out.index.table out.index.unreadable out.index.memory s.msg p hnp
      change (Option.map (linked correct env _) (settle correct env [] i.state p)).bind FileRow.content =
        (Option.map (linked correct env _) (settle correct env [] ⟨out.index.table, out.index.unreadable, out.index.memory⟩ p)).bind FileRow.content
      rw [hset]
      cases settle correct env [] i.state p <;> rfl
    rw [haeq]
    unfold feedWith changesAt
    have hfd : correct.feed = .changed := rfl
    have hwb_eq : writeBackWith correct s.msg = writeBack s.msg := rfl
    simp only [hfd, hwb_eq, List.filter_append]
    cases hwb : writeBack s.msg with
    | none =>
      simp only [Option.toList_none, List.flatMap_nil, List.filter_nil, List.nil_append,
        Option.any_none, Bool.not_false, Option.filter_none]
      have hsc_f : sc.filter (fun _ => true) = sc := List.filter_eq_self.2 (fun _ _ => rfl)
      rw [hsc_f, filter_flatMap_outside env i out.index p sc hsc_nd]
      by_cases hp : p ∈ sc
      · simp [hp]
      · simp [hp, outside, hnot_sc hp]
    | some b =>
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Option.any_some, Option.filter_some]
      by_cases hbp : b.path = p
      · have hbp_beq : (b.path == p) = true := beq_iff_eq.2 hbp
        rw [hbp_beq]
        simp only [↓reduceIte]
        rw [filter_feedBack_eq env i out.index hbp (writeBack_none_content hwb)]
        have hnd' : (sc.filter (fun q => !(b.path == q))).Nodup := List.filter_sublist.nodup hsc_nd
        rw [filter_flatMap_outside env i out.index p _ hnd']
        have hnp : p ∉ sc.filter (fun q => !(b.path == q)) := by
          intro hmem
          have h2 := (List.mem_filter.1 hmem).2
          simp [hbp] at h2
        simp [hnp]; rfl
      · have hbp_beq : (b.path == p) = false := beq_false_of_ne hbp
        rw [hbp_beq]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [filter_feedBack_ne env i out.index hbp, List.nil_append]
        have hnd' : (sc.filter (fun q => !(b.path == q))).Nodup := List.filter_sublist.nodup hsc_nd
        rw [filter_flatMap_outside env i out.index p _ hnd']
        by_cases hp : p ∈ sc
        · have hpin : p ∈ sc.filter (fun q => !(b.path == q)) :=
            List.mem_filter.2 ⟨hp, by simp [beq_false_of_ne hbp]⟩
          simp [hpin]
        · have hnp : p ∉ sc.filter (fun q => !(b.path == q)) := fun h => hp (List.mem_filter.1 h).1
          simp [hnp, outside, hnot_sc hp]

private theorem specStep_change_tickets (env : Env) (st : AnthologyAgenda.State) (c : Change) :
    (AnthologyAgenda.specStep st (c.op env)).tickets = st.tickets := by
  cases c with
  | external p ts => rfl
  | ours p ts k e =>
    simp only [Change.op, AnthologyAgenda.specStep]
    split <;> rfl
  | failed p k => rfl

private theorem specStep_changes_tickets (env : Env) (st : AnthologyAgenda.State) (cs : List Change) :
    ((cs.map (Change.op env)).foldl AnthologyAgenda.specStep st).tickets = st.tickets := by
  induction cs generalizing st with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [ih, specStep_change_tickets]

private theorem remapPending_preserves_id_path (f : Nat) (e : AnthologyAgenda.Edit) (ts : List Task)
    (x y : AnthologyAgenda.Pending) (h : AnthologyAgenda.remapPending f e ts x = some y) :
    y.id = x.id ∧ y.loc.path = x.loc.path := by
  unfold AnthologyAgenda.remapPending AnthologyAgenda.remapPendingWith at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · rename_i hpf
    have hpf' : x.loc.path = f := Classical.byContradiction hpf
    cases hrm : e.remap x.loc.offset with
    | none => simp [hrm] at h
    | some o =>
      simp only [hrm] at h
      cases hf : ts.find? (fun z => z.loc == ⟨f, o⟩) with
      | none => simp [hf] at h
      | some z =>
        simp only [hf] at h
        split at h
        · cases h; exact ⟨rfl, hpf'.symm⟩
        · cases h

private theorem specStep_change_preserves_pending_inv (env : Env) (st : AnthologyAgenda.State)
    (c : Change) (P : AnthologyAgenda.Pending → Bool)
    (hP : ∀ x y, y.id = x.id → y.loc.path = x.loc.path → P x = true → P y = true)
    (hall : st.pending.all P = true) :
    (AnthologyAgenda.specStep st (c.op env)).pending.all P = true := by
  rw [List.all_eq_true] at hall ⊢
  cases c with
  | external p ts =>
    intro x hx
    exact hall x (List.mem_filter.1 hx).1
  | ours p ts k e =>
    intro x hx
    simp only [Change.op, AnthologyAgenda.specStep] at hx
    split at hx
    · simp only [AnthologyAgenda.State.applyOwn, List.mem_filterMap] at hx
      obtain ⟨y, hy, hrm⟩ := hx
      have ⟨hid, hpath⟩ := remapPending_preserves_id_path _ _ _ y x hrm
      exact hP y x hid hpath (hall y (List.mem_filter.1 hy).1)
    · exact hall x hx
  | failed p k =>
    intro x hx
    simp only [Change.op, AnthologyAgenda.specStep] at hx
    unfold AnthologyAgenda.dropFrom at hx
    cases hf : st.pending.find? (fun y => y.id == k) with
    | none => rw [hf] at hx; exact hall x hx
    | some y => rw [hf] at hx; exact hall x (List.mem_filter.1 hx).1

private theorem pendingAt_specStep_ne {env : Env} (hl : Laws env) (st : AnthologyAgenda.State)
    (p : Path) (c : Change) (hne : c.path ≠ p)
    (hfit : ∀ q k, (c = .failed q k ∨ ∃ ts e, c = .ours q ts k e) →
      st.pending.all (fun x => x.id != k || x.loc.path == env.pathId q) = true) :
    pendingAt env (AnthologyAgenda.specStep st (c.op env)).pending p = pendingAt env st.pending p := by
  have hpid : env.pathId c.path ≠ env.pathId p := fun h => hne (hl.pathId_injective _ _ h)
  cases c with
  | external q ts =>
    unfold pendingAt
    simp only [Change.op, AnthologyAgenda.specStep, AnthologyAgenda.State.applyFile]
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases hxp : x.loc.path = env.pathId p
    · simp [hxp]; exact hpid.symm
    · simp [beq_false_of_ne hxp]
  | ours q ts k e =>
    have hall := hfit q k (Or.inr ⟨ts, e, rfl⟩)
    unfold pendingAt
    simp only [Change.op, AnthologyAgenda.specStep]
    split
    · simp only [AnthologyAgenda.State.applyOwn]
      have hgen : ∀ (ps : List AnthologyAgenda.Pending),
          ps.all (fun x => x.id != k || x.loc.path == env.pathId q) = true →
          ((ps.filter (fun x => x.id != k)).filterMap (AnthologyAgenda.remapPending (env.pathId q) e ts)).filter
            (fun x => x.loc.path == env.pathId p) = ps.filter (fun x => x.loc.path == env.pathId p) := by
        intro ps
        induction ps with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro hps
          simp only [List.all_cons, Bool.and_eq_true] at hps
          rw [List.filter_cons, List.filter_cons]
          by_cases hxp : x.loc.path = env.pathId p
          · have hxq : x.loc.path ≠ env.pathId q := by rw [hxp]; exact hpid.symm
            have hxk : (x.id != k) = true := by
              rcases Bool.or_eq_true_iff.1 hps.1 with h1 | h2
              · exact h1
              · exact absurd (eq_of_beq h2) hxq
            have hrm : AnthologyAgenda.remapPending (env.pathId q) e ts x = some x := by
              unfold AnthologyAgenda.remapPending AnthologyAgenda.remapPendingWith
              simp [hxq]
            simp only [hxk, ↓reduceIte, List.filterMap_cons, hrm, List.filter_cons, hxp, beq_self_eq_true]
            exact congrArg (x :: ·) (ih hps.2)
          · have hxp_f : (x.loc.path == env.pathId p) = false := beq_false_of_ne hxp
            simp only [hxp_f, Bool.false_eq_true, ↓reduceIte]
            by_cases hxk : (x.id != k) = true
            · simp only [hxk, ↓reduceIte, List.filterMap_cons]
              cases hrm : AnthologyAgenda.remapPending (env.pathId q) e ts x with
              | none => exact ih hps.2
              | some y =>
                have ⟨_, hyp⟩ := remapPending_preserves_id_path _ _ _ x y hrm
                have hyp_f : (y.loc.path == env.pathId p) = false := by rw [hyp]; exact hxp_f
                simp only [List.filter_cons, hyp_f, Bool.false_eq_true, ↓reduceIte]
                exact ih hps.2
            · simp only [hxk, Bool.false_eq_true, ↓reduceIte]
              exact ih hps.2
      exact hgen st.pending hall
    · rfl
  | failed q k =>
    have hall := hfit q k (Or.inl rfl)
    unfold pendingAt
    simp only [Change.op, AnthologyAgenda.specStep, AnthologyAgenda.dropFrom]
    cases hf : st.pending.find? (fun y => y.id == k) with
    | none => rfl
    | some y =>
      have hym := List.mem_of_find?_eq_some hf
      have hyk : y.id = k := by
        have h := List.find?_some hf
        exact eq_of_beq h
      have hyq : y.loc.path = env.pathId q := by
        have h1 := List.all_eq_true.1 hall y hym
        simp only [hyk, bne_self_eq_false, Bool.false_or, beq_iff_eq] at h1
        exact h1
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases hxp : x.loc.path = env.pathId p
      · have hne_loc : (x.loc == y.loc) = false := by
          apply beq_false_of_ne
          intro heq
          have hpath : x.loc.path = y.loc.path := congrArg AnthologyAgenda.Loc.path heq
          rw [hxp, hyq] at hpath
          exact hpid hpath.symm
        simp [hxp, hne_loc]
      · simp [beq_false_of_ne hxp]

private theorem pendingAt_specStep_eq (env : Env) (st : AnthologyAgenda.State)
    (p : Path) (c : Change) (hcp : c.path = p)
    (hfit : ∀ q k, (c = .failed q k ∨ ∃ ts e, c = .ours q ts k e) →
      st.pending.all (fun x => x.id != k || x.loc.path == env.pathId q) = true) :
    pendingAt env (AnthologyAgenda.specStep st (c.op env)).pending p =
      match c with
      | .external _ _ => []
      | .ours _ ts k e =>
        if AnthologyAgenda.ticketPathOk st.tickets k (env.pathId p) then
          ((pendingAt env st.pending p).filter (fun x => x.id != k)).filterMap
            (AnthologyAgenda.remapPending (env.pathId p) e ts)
        else pendingAt env st.pending p
      | .failed _ k => AnthologyAgenda.dropFrom (pendingAt env st.pending p) k := by
  cases c with
  | external q ts =>
    have hqp : q = p := hcp
    subst hqp
    unfold pendingAt
    simp only [Change.op, AnthologyAgenda.specStep, AnthologyAgenda.State.applyFile]
    rw [List.filter_filter]
    apply List.filter_eq_nil_iff.2
    intro x _
    by_cases hxp : x.loc.path = env.pathId q <;> simp [hxp]
  | ours q ts k e =>
    have hqp : q = p := hcp
    subst hqp
    unfold pendingAt
    simp only [Change.op, AnthologyAgenda.specStep]
    split
    · simp only [AnthologyAgenda.State.applyOwn]
      have hgen : ∀ (ps : List AnthologyAgenda.Pending),
          ((ps.filter (fun x => x.id != k)).filterMap (AnthologyAgenda.remapPending (env.pathId q) e ts)).filter
            (fun x => x.loc.path == env.pathId q) =
          ((ps.filter (fun x => x.loc.path == env.pathId q)).filter (fun x => x.id != k)).filterMap
            (AnthologyAgenda.remapPending (env.pathId q) e ts) := by
        intro ps
        induction ps with
        | nil => rfl
        | cons x xs ih =>
          rw [List.filter_cons, List.filter_cons]
          by_cases hxq : x.loc.path = env.pathId q
          · by_cases hxk : (x.id != k) = true
            · simp only [hxq, beq_self_eq_true, hxk, ↓reduceIte, List.filter_cons, List.filterMap_cons]
              cases hrm : AnthologyAgenda.remapPending (env.pathId q) e ts x with
              | none => exact ih
              | some y =>
                have ⟨_, hyp⟩ := remapPending_preserves_id_path _ _ _ x y hrm
                simp only [List.filter_cons, hyp, hxq, beq_self_eq_true, ↓reduceIte]
                exact congrArg (y :: ·) ih
            · simp only [hxq, beq_self_eq_true, hxk, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
              exact ih
          · have hxq_f : (x.loc.path == env.pathId q) = false := beq_false_of_ne hxq
            simp only [hxq_f, Bool.false_eq_true, ↓reduceIte]
            by_cases hxk : (x.id != k) = true
            · simp only [hxk, ↓reduceIte, List.filterMap_cons]
              have hrm : AnthologyAgenda.remapPending (env.pathId q) e ts x = some x := by
                unfold AnthologyAgenda.remapPending AnthologyAgenda.remapPendingWith
                simp [hxq]
              simp only [hrm, List.filter_cons, hxq_f, Bool.false_eq_true, ↓reduceIte]
              exact ih
            · simp only [hxk, Bool.false_eq_true, ↓reduceIte]
              exact ih
      exact hgen st.pending
    · rfl
  | failed q k =>
    have hqp : q = p := hcp
    subst hqp
    have hall := hfit q k (Or.inl rfl)
    unfold pendingAt
    simp only [Change.op, AnthologyAgenda.specStep, AnthologyAgenda.dropFrom]
    have hfind : (st.pending.filter (fun x => x.loc.path == env.pathId q)).find? (fun y => y.id == k) =
        st.pending.find? (fun y => y.id == k) := by
      clear hcp hfit
      revert hall
      induction st.pending with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro hall
        simp only [List.all_cons, Bool.and_eq_true] at hall
        rw [List.filter_cons, List.find?_cons]
        by_cases hxq : x.loc.path = env.pathId q
        · simp only [hxq, beq_self_eq_true, ↓reduceIte, List.find?_cons]
          cases x.id == k <;> simp [ih hall.2]
        · have hxk : (x.id == k) = false := by
            rcases Bool.or_eq_true_iff.1 hall.1 with h1 | h2
            · exact beq_false_of_ne (bne_iff_ne.1 h1)
            · exact absurd (eq_of_beq h2) hxq
          simp [beq_false_of_ne hxq, hxk, ih hall.2]
    rw [hfind]
    cases hf : st.pending.find? (fun y => y.id == k) with
    | none => rfl
    | some y =>
      dsimp only
      rw [List.filter_filter, List.filter_filter]
      apply List.filter_congr
      intro x _
      exact Bool.and_comm _ _

private theorem pendingAt_foldl_filter {env : Env} (hl : Laws env) (p : Path)
    (cs : List Change) (st : AnthologyAgenda.State)
    (hfit : ∀ c ∈ cs, ∀ q k, (c = .failed q k ∨ ∃ ts e, c = .ours q ts k e) →
      st.pending.all (fun x => x.id != k || x.loc.path == env.pathId q) = true) :
    pendingAt env ((cs.map (Change.op env)).foldl AnthologyAgenda.specStep st).pending p =
      pendingAt env (((cs.filter (fun c => c.path == p)).map (Change.op env)).foldl
        AnthologyAgenda.specStep st).pending p := by
  have hgen : ∀ (cs : List Change) (s1 s2 : AnthologyAgenda.State),
      pendingAt env s1.pending p = pendingAt env s2.pending p →
      s1.tickets = s2.tickets →
      (∀ c ∈ cs, ∀ q k, (c = .failed q k ∨ ∃ ts e, c = .ours q ts k e) →
        s1.pending.all (fun x => x.id != k || x.loc.path == env.pathId q) = true ∧
        s2.pending.all (fun x => x.id != k || x.loc.path == env.pathId q) = true) →
      pendingAt env ((cs.map (Change.op env)).foldl AnthologyAgenda.specStep s1).pending p =
        pendingAt env (((cs.filter (fun c => c.path == p)).map (Change.op env)).foldl
          AnthologyAgenda.specStep s2).pending p := by
    intro cs
    induction cs with
    | nil => intro s1 s2 hp _ _; exact hp
    | cons c rest ih =>
      intro s1 s2 hp ht hcs
      simp only [List.map_cons, List.foldl_cons, List.filter_cons]
      have hpres1 : ∀ q k, s1.pending.all (fun x => x.id != k || x.loc.path == env.pathId q) = true →
          (AnthologyAgenda.specStep s1 (c.op env)).pending.all
            (fun x => x.id != k || x.loc.path == env.pathId q) = true := by
        intro q k hall
        exact specStep_change_preserves_pending_inv env s1 c _ (fun x y hid hpath hx => by rw [hid, hpath]; exact hx) hall
      by_cases hcp : c.path = p
      · simp only [hcp, beq_self_eq_true, ↓reduceIte, List.map_cons, List.foldl_cons]
        have hpres2 : ∀ q k, s2.pending.all (fun x => x.id != k || x.loc.path == env.pathId q) = true →
            (AnthologyAgenda.specStep s2 (c.op env)).pending.all
              (fun x => x.id != k || x.loc.path == env.pathId q) = true := by
          intro q k hall
          exact specStep_change_preserves_pending_inv env s2 c _ (fun x y hid hpath hx => by rw [hid, hpath]; exact hx) hall
        apply ih
        · rw [pendingAt_specStep_eq env s1 p c hcp (fun q k h => (hcs c (List.mem_cons_self ..) q k h).1),
              pendingAt_specStep_eq env s2 p c hcp (fun q k h => (hcs c (List.mem_cons_self ..) q k h).2)]
          cases c <;> simp [hp, ht]
        · rw [specStep_change_tickets, specStep_change_tickets, ht]
        · intro c' hc' q k h
          have h0 := hcs c' (List.mem_cons_of_mem c hc') q k h
          exact ⟨hpres1 q k h0.1, hpres2 q k h0.2⟩
      · simp only [beq_false_of_ne hcp, Bool.false_eq_true, ↓reduceIte]
        apply ih
        · rw [pendingAt_specStep_ne hl s1 p c hcp (fun q k h => (hcs c (List.mem_cons_self ..) q k h).1), hp]
        · rw [specStep_change_tickets, ht]
        · intro c' hc' q k h
          have h0 := hcs c' (List.mem_cons_of_mem c hc') q k h
          exact ⟨hpres1 q k h0.1, h0.2⟩
  exact hgen cs st st rfl rfl (fun c hc q k h => ⟨hfit c hc q k h, hfit c hc q k h⟩)

private theorem agenda_change_ticketFits {env : Env} {steps : List Step} {s : Step}
    {st : AnthologyAgenda.State} (htf : ticketFits st env s.msg = true)
    (c : Change) (hc : c ∈ (stepWith correct env (run correct env steps) s).agenda) :
    ∀ q k, (c = .failed q k ∨ ∃ ts e, c = .ours q ts k e) →
      st.pending.all (fun x => x.id != k || x.loc.path == env.pathId q) = true := by
  intro q k hck
  cases hm : s.msg with
  | rootLost =>
    simp [stepWith, hm, correct, quiet] at hc
  | _ =>
    have hstep : stepWith correct env (run correct env steps) s =
        refresh correct env (run correct env steps) s := by unfold stepWith; rw [hm]
    rw [hstep] at hc
    unfold refresh feedWith at hc
    dsimp only at hc
    have hfd : correct.feed = .changed := rfl
    have hwb_eq : writeBackWith correct s.msg = writeBack s.msg := rfl
    rw [hfd, hwb_eq] at hc
    dsimp only at hc
    have hnot_out : ∀ a' b' p', c ∉ outside env p' a' b' := by
      intro a' b' p' hout
      unfold outside at hout
      split at hout
      · cases hout
      · rw [List.mem_singleton] at hout
        rcases hck with h | ⟨_, _, h⟩ <;> rw [h] at hout <;> cases hout
    rcases List.mem_append.1 hc with h1 | h2
    · obtain ⟨b, hb, hcb⟩ := List.mem_flatMap.1 h1
      have hwb : writeBack s.msg = some b := Option.mem_toList.1 hb
      unfold feedBack at hcb
      rcases List.mem_append.1 hcb with h1a | h1b
      · rcases List.mem_append.1 h1a with h1a1 | h1a2
        · exact absurd h1a1 (hnot_out _ _ _)
        · rw [List.mem_singleton] at h1a2
          unfold ticketFits at htf
          rw [hwb] at htf
          simp only [Option.all_some, Bool.and_eq_true] at htf
          unfold resultOf at h1a2
          cases he : b.edit with
          | none =>
            rw [he] at h1a2
            rcases hck with h | ⟨_, _, h⟩
            · rw [h] at h1a2; cases h1a2; exact htf.2
            · rw [h] at h1a2; cases h1a2
          | some e0 =>
            rw [he] at h1a2
            rcases hck with h | ⟨_, _, h⟩
            · rw [h] at h1a2; cases h1a2
            · rw [h] at h1a2; cases h1a2; exact htf.2
      · exact absurd h1b (hnot_out _ _ _)
    · obtain ⟨q', _, hcq⟩ := List.mem_flatMap.1 h2
      exact absurd hcq (hnot_out _ _ _)

theorem pending_actions_exact_proof : PendingActionsExact correct := by
  intro env steps s st p hl
  dsimp only
  intro htf
  let i := run correct env steps
  let out := stepWith correct env i s
  let j := out.index
  have hfold : pendingAt env ((out.agenda.map (Change.op env)).foldl AnthologyAgenda.specStep st).pending p =
      pendingAt env (((changesAt env s.msg i j p).map (Change.op env)).foldl AnthologyAgenda.specStep st).pending p := by
    rw [pendingAt_foldl_filter hl p out.agenda st (fun c hc => agenda_change_ticketFits htf c hc)]
    rw [agenda_changes_exact_proof env steps s p hl]
  have hout_clear : ∀ (s0 : AnthologyAgenda.State) (a b : Option Content),
      pendingAt env (((outside env p a b).map (Change.op env)).foldl AnthologyAgenda.specStep s0).pending p =
        if a = b then pendingAt env s0.pending p else [] := by
    intro s0 a b
    unfold outside
    split
    · rfl
    · simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
      exact pendingAt_specStep_eq env s0 p (.external p (tasksOf env p b)) rfl (fun _ _ h => by rcases h with h | ⟨_, _, h⟩ <;> cases h)
  constructor
  · intro hne
    rw [hfold]
    unfold changesAt
    have hfil : (writeBack s.msg).filter (fun b => b.path == p) = none := by
      cases hwb : writeBack s.msg with
      | none => rfl
      | some b => simp [Option.filter, beq_false_of_ne (hne b hwb)]
    rw [hfil]
    exact hout_clear st (i.contentAt p) (j.contentAt p)
  · intro b hwb hbp
    rw [hfold]
    unfold changesAt
    rw [hwb]
    simp only [Option.filter_some, hbp, beq_self_eq_true, ↓reduceIte, List.map_append, List.foldl_append]
    rw [hout_clear]
    by_cases h2 : shownAs j p b.content = j.contentAt p
    · simp only [ite_eq_left h2, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
      have htf_b : (b.edit.isNone || AnthologyAgenda.ticketPathOk st.tickets b.id (env.pathId p)) = true ∧
          st.pending.all (fun x => x.id != b.id || x.loc.path == env.pathId p) = true := by
        unfold ticketFits at htf
        rw [hwb] at htf
        simp only [Option.all_some, Bool.and_eq_true, hbp] at htf
        exact htf
      have hmid_all : (((outside env p (i.contentAt p) (shownAs j p b.base)).map (Change.op env)).foldl
          AnthologyAgenda.specStep st).pending.all
          (fun x => x.id != b.id || x.loc.path == env.pathId p) = true := by
        unfold outside
        split
        · exact htf_b.2
        · simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
          exact specStep_change_preserves_pending_inv env st _ _
            (fun x y hid hpath hx => by rw [hid, hpath]; exact hx) htf_b.2
      cases he : b.edit with
      | none =>
        have hmid_step := pendingAt_specStep_eq env
            (((outside env p (i.contentAt p) (shownAs j p b.base)).map (Change.op env)).foldl
              AnthologyAgenda.specStep st) p (.failed p b.id) rfl
            (fun q k h => by
              rcases h with h | ⟨_, _, h⟩
              · cases h; exact hmid_all
              · cases h)
        change pendingAt env (AnthologyAgenda.specStep
            (((outside env p (i.contentAt p) (shownAs j p b.base)).map (Change.op env)).foldl
              AnthologyAgenda.specStep st)
            (Change.op env (.failed p b.id))).pending p =
          if i.contentAt p = shownAs j p b.base ∧ j.contentAt p = shownAs j p b.content then
            AnthologyAgenda.dropFrom (pendingAt env st.pending p) b.id else []
        rw [hmid_step, hout_clear]
        by_cases h1 : i.contentAt p = shownAs j p b.base
        · simp [h1, h2.symm]
        · simp [h1]; rfl
      | some e0 =>
        have hmid_step := pendingAt_specStep_eq env
            (((outside env p (i.contentAt p) (shownAs j p b.base)).map (Change.op env)).foldl
              AnthologyAgenda.specStep st) p (.ours p (tasksOf env p (shownAs j p b.content)) b.id e0) rfl
            (fun q k h => by
              rcases h with h | ⟨_, _, h⟩
              · cases h
              · cases h; exact hmid_all)
        change pendingAt env (AnthologyAgenda.specStep
            (((outside env p (i.contentAt p) (shownAs j p b.base)).map (Change.op env)).foldl
              AnthologyAgenda.specStep st)
            (Change.op env (.ours p (tasksOf env p (shownAs j p b.content)) b.id e0))).pending p =
          if i.contentAt p = shownAs j p b.base ∧ j.contentAt p = shownAs j p b.content then
            ((pendingAt env st.pending p).filter (fun x => x.id != b.id)).filterMap
              (AnthologyAgenda.remapPending (env.pathId p) e0 (j.tasksAt env p)) else []
        rw [hmid_step, specStep_changes_tickets, hout_clear]
        have htok : AnthologyAgenda.ticketPathOk st.tickets b.id (env.pathId p) = true := by
          have := htf_b.1; rw [he] at this; simpa using this
        by_cases h1 : i.contentAt p = shownAs j p b.base
        · simp only [h1, h2.symm, and_self, htok, ↓reduceIte]
          rw [h2]; rfl
        · simp [h1, htok]
    · simp only [h2, ↓reduceIte]
      have hne2 : ¬ (i.contentAt p = shownAs j p b.base ∧ j.contentAt p = shownAs j p b.content) :=
        fun h => h2 h.2.symm
      change [] = if i.contentAt p = shownAs j p b.base ∧ j.contentAt p = shownAs j p b.content then _ else []
      simp [hne2]

private theorem tasksOf_fileWF {env : Env} (hl : Laws env) (p : Path) (c : Option Content) :
    AnthologyAgenda.fileWF (env.pathId p) (tasksOf env p c) = true := by
  unfold AnthologyAgenda.fileWF AnthologyAgenda.nodupLocs tasksOf
  apply Bool.and_eq_true_iff.2
  constructor
  · rw [List.all_eq_true]
    intro t ht
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 ht
    simp
  · rw [decide_eq_true_eq, List.map_map]
    cases c with
    | none => simp
    | some x =>
      simp only [Option.map_some, Option.getD_some]
      have hnd := hl.offsets_distinct x
      have hinj : ∀ (a b : Task), ({ a with loc := ⟨env.pathId p, a.loc.offset⟩ } : Task).loc =
          ({ b with loc := ⟨env.pathId p, b.loc.offset⟩ } : Task).loc → a.loc.offset = b.loc.offset := by
        intro a b h
        exact congrArg (fun l => l.offset) h
      have hgen : ∀ (l : List Task), (l.map (fun t => t.loc.offset)).Nodup →
          (l.map (fun t => ({ t with loc := ⟨env.pathId p, t.loc.offset⟩ } : Task).loc)).Nodup := by
        intro l
        induction l with
        | nil => intro _; exact List.nodup_nil
        | cons a as ih =>
          intro h
          simp only [List.map_cons, List.nodup_cons] at h ⊢
          refine ⟨fun hm => ?_, ih h.2⟩
          obtain ⟨b, hb, hba⟩ := List.mem_map.1 hm
          exact h.1 (List.mem_map.2 ⟨b, hb, hinj b a hba⟩)
      exact hgen (env.parse x).tasks hnd

private theorem index_tasks_nodupLocs {env : Env} (hl : Laws env) {i : Index} (hw : IndexWF env i) :
    AnthologyAgenda.nodupLocs (i.tasks env) = true := by
  unfold AnthologyAgenda.nodupLocs Index.tasks
  rw [decide_eq_true_eq]
  have hnd := hw.paths_nodup
  have hgen : ∀ (rs : List FileRow), (rs.map (·.path)).Nodup →
      ((rs.flatMap (fun r => tasksOf env r.path r.content)).map (·.loc)).Nodup := by
    intro rs
    induction rs with
    | nil => intro _; exact List.nodup_nil
    | cons r rs ih =>
      intro hrnd
      simp only [List.map_cons, List.nodup_cons] at hrnd
      rw [List.flatMap_cons, List.map_append, List.nodup_append]
      have hwf := tasksOf_fileWF hl r.path r.content
      unfold AnthologyAgenda.fileWF AnthologyAgenda.nodupLocs at hwf
      have hwf' := Bool.and_eq_true_iff.1 hwf
      refine ⟨of_decide_eq_true hwf'.2, ih hrnd.2, ?_⟩
      intro a ha b hb hab
      subst hab
      obtain ⟨t1, ht1, rfl⟩ := List.mem_map.1 ha
      obtain ⟨t2, ht2, hloc⟩ := List.mem_map.1 hb
      obtain ⟨r2, hr2, ht2'⟩ := List.mem_flatMap.1 ht2
      have hp1 : t1.loc.path = env.pathId r.path := eq_of_beq (List.all_eq_true.1 hwf'.1 t1 ht1)
      have hwf2 := Bool.and_eq_true_iff.1 (tasksOf_fileWF hl r2.path r2.content)
      have hp2 : t2.loc.path = env.pathId r2.path := eq_of_beq (List.all_eq_true.1 hwf2.1 t2 ht2')
      have hpeq : r.path = r2.path := hl.pathId_injective r.path r2.path (by rw [← hp1, ← hloc, hp2])
      exact hrnd.1 (List.mem_map.2 ⟨r2, hr2, hpeq.symm⟩)
  exact hgen i.rows hnd

private theorem agendaOps_all_opWF {env : Env} (hl : Laws env) (i : Index) (life : List Life)
    (hfair : life.all Life.fair = true) :
    (agendaOps correct env i life).all AnthologyAgenda.opWF = true := by
  induction life generalizing i with
  | nil => rfl
  | cons l rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hfair
    cases l with
    | user op =>
      simp only [agendaOps, List.all_cons, Bool.and_eq_true]
      refine ⟨?_, ih i hfair.2⟩
      cases op with
      | act _ _ => rfl
      | date _ => rfl
      | resolve _ o =>
        cases o with
        | fail => rfl
        | ok _ _ _ => simp [Life.fair, byUser] at hfair
      | file _ _ => simp [Life.fair, byUser] at hfair
    | step s =>
      simp only [agendaOps, List.all_append, Bool.and_eq_true]
      refine ⟨?_, ih (stepWith correct env i s).index hfair.2⟩
      rw [List.all_eq_true]
      intro op hop
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hop
      cases hm : s.msg with
      | rootLost => simp [stepWith, hm, correct, quiet] at hc
      | _ =>
        have hstep : stepWith correct env i s = refresh correct env i s := by unfold stepWith; rw [hm]
        rw [hstep] at hc
        unfold refresh feedWith at hc
        dsimp only at hc
        have hfd : correct.feed = .changed := rfl
        rw [hfd] at hc
        have hout_wf : ∀ p a b, c ∈ outside env p a b → AnthologyAgenda.opWF (c.op env) = true := by
          intro p a b hout
          unfold outside at hout
          split at hout
          · cases hout
          · rw [List.mem_singleton] at hout; subst hout
            exact tasksOf_fileWF hl p b
        rcases List.mem_append.1 hc with h1 | h2
        · obtain ⟨b, _, hcb⟩ := List.mem_flatMap.1 h1
          unfold feedBack at hcb
          rcases List.mem_append.1 hcb with h1a | h1b
          · rcases List.mem_append.1 h1a with h1a1 | h1a2
            · exact hout_wf _ _ _ h1a1
            · rw [List.mem_singleton] at h1a2; subst h1a2
              unfold resultOf
              cases b.edit with
              | none => rfl
              | some e => exact tasksOf_fileWF hl b.path _
          · exact hout_wf _ _ _ h1b
        · obtain ⟨q, _, hcq⟩ := List.mem_flatMap.1 h2
          exact hout_wf _ _ _ hcq

private theorem index_tasks_filter_path {env : Env} (hl : Laws env) {i : Index} (hw : IndexWF env i) (p : Path) :
    (i.tasks env).filter (fun x => x.loc.path == env.pathId p) = i.tasksAt env p := by
  unfold Index.tasks Index.tasksAt Index.contentAt Index.rowAt
  have hnd := hw.paths_nodup
  have hgen : ∀ (rs : List FileRow), (rs.map (·.path)).Nodup →
      (rs.flatMap (fun r => tasksOf env r.path r.content)).filter (fun x => x.loc.path == env.pathId p) =
      tasksOf env p ((rowIn rs p).bind FileRow.content) := by
    intro rs
    induction rs with
    | nil => intro _; rfl
    | cons r rs ih =>
      intro hrnd
      simp only [List.map_cons, List.nodup_cons] at hrnd
      rw [List.flatMap_cons, List.filter_append, rowIn_cons]
      have hwf := Bool.and_eq_true_iff.1 (tasksOf_fileWF hl r.path r.content)
      by_cases hrp : r.path = p
      · subst hrp
        have h1 : (tasksOf env r.path r.content).filter (fun x => x.loc.path == env.pathId r.path) =
            tasksOf env r.path r.content :=
          List.filter_eq_self.2 (fun x hx => List.all_eq_true.1 hwf.1 x hx)
        have h2 : (rs.flatMap (fun r' => tasksOf env r'.path r'.content)).filter
            (fun x => x.loc.path == env.pathId r.path) = [] := by
          rw [ih hrnd.2, rowIn_none_iff.2 hrnd.1]; rfl
        simp [h1, h2]
      · have h1 : (tasksOf env r.path r.content).filter (fun x => x.loc.path == env.pathId p) = [] := by
          apply List.filter_eq_nil_iff.2
          intro x hx
          have hxp : x.loc.path = env.pathId r.path := eq_of_beq (List.all_eq_true.1 hwf.1 x hx)
          rw [hxp, beq_false_of_ne (fun h => hrp (hl.pathId_injective _ _ h))]
          simp
        simp [h1, hrp, ih hrnd.2]
  exact hgen i.rows hnd

private def DiskMatches (env : Env) (i : Index) (d : List Task) : Prop :=
  (∀ p, d.filter (fun x => x.loc.path == env.pathId p) = i.tasksAt env p) ∧
  (∀ x ∈ d, ∃ q, x.loc.path = env.pathId q)

private theorem diskMatches_init {env : Env} (hl : Laws env) {i : Index} (hw : IndexWF env i) :
    DiskMatches env i (i.tasks env) := by
  refine ⟨index_tasks_filter_path hl hw, ?_⟩
  intro x hx
  obtain ⟨r, _, hxr⟩ := List.mem_flatMap.1 hx
  have hwf := Bool.and_eq_true_iff.1 (tasksOf_fileWF hl r.path r.content)
  exact ⟨r.path, eq_of_beq (List.all_eq_true.1 hwf.1 x hxr)⟩

private theorem count_filter_eq {α : Type} [BEq α] [LawfulBEq α] (l : List α) (P : α → Bool) (x : α)
    (hx : P x = true) : (l.filter P).count x = l.count x := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.filter_cons, List.count_cons]
    by_cases hax : a = x
    · subst hax
      simp [hx, ih]
    · cases hp : P a with
      | true => simp [List.count_cons, beq_false_of_ne hax, ih]
      | false => simp [ih, hax]

private theorem diskMatches_perm {env : Env} (hl : Laws env) {i : Index} (hw : IndexWF env i)
    {d : List Task} (hm : DiskMatches env i d) : d.Perm (i.tasks env) := by
  rw [List.perm_iff_count]
  intro x
  by_cases hq : ∃ q, x.loc.path = env.pathId q
  · obtain ⟨q, hxq⟩ := hq
    have hpx : (x.loc.path == env.pathId q) = true := beq_iff_eq.2 hxq
    rw [← count_filter_eq d (fun y => y.loc.path == env.pathId q) x hpx,
        ← count_filter_eq (i.tasks env) (fun y => y.loc.path == env.pathId q) x hpx,
        hm.1 q, index_tasks_filter_path hl hw q]
  · have h1 : x ∉ d := fun hx => hq (hm.2 x hx)
    have h2 : x ∉ i.tasks env := fun hx => hq ((diskMatches_init hl hw).2 x hx)
    rw [List.count_eq_zero.2 h1, List.count_eq_zero.2 h2]

private theorem disk_filter_specStep_ne {env : Env} (hl : Laws env) (st : AnthologyAgenda.State)
    (p : Path) (c : Change) (hne : c.path ≠ p)
    (htasks : ∀ ts, (c = .external c.path ts ∨ ∃ k e, c = .ours c.path ts k e) →
      ts.all (fun x => x.loc.path == env.pathId c.path) = true) :
    (AnthologyAgenda.specStep st (c.op env)).disk.filter (fun x => x.loc.path == env.pathId p) =
      st.disk.filter (fun x => x.loc.path == env.pathId p) := by
  have hpid : env.pathId c.path ≠ env.pathId p := fun h => hne (hl.pathId_injective _ _ h)
  have hfilt : ∀ (ts : List Task), ts.all (fun x => x.loc.path == env.pathId c.path) = true →
      (st.disk.filter (fun x => x.loc.path != env.pathId c.path) ++ ts).filter
        (fun x => x.loc.path == env.pathId p) = st.disk.filter (fun x => x.loc.path == env.pathId p) := by
    intro ts hts
    rw [List.filter_append, List.filter_filter]
    have hts_nil : ts.filter (fun x => x.loc.path == env.pathId p) = [] := by
      apply List.filter_eq_nil_iff.2
      intro x hx
      have hxc := eq_of_beq (List.all_eq_true.1 hts x hx)
      rw [hxc, beq_false_of_ne hpid]; simp
    rw [hts_nil, List.append_nil]
    apply List.filter_congr
    intro x _
    by_cases hxp : x.loc.path = env.pathId p
    · simp [hxp]; exact hpid.symm
    · simp [beq_false_of_ne hxp]
  cases c with
  | external q ts => exact hfilt ts (htasks ts (Or.inl rfl))
  | ours q ts k e =>
    simp only [Change.op, AnthologyAgenda.specStep]
    split
    · exact hfilt ts (htasks ts (Or.inr ⟨k, e, rfl⟩))
    · rfl
  | failed q k => rfl

private theorem disk_filter_specStep_eq (env : Env) (st : AnthologyAgenda.State)
    (p : Path) (c : Change) (hcp : c.path = p)
    (htasks : ∀ ts, (c = .external p ts ∨ ∃ k e, c = .ours p ts k e) →
      ts.all (fun x => x.loc.path == env.pathId p) = true) :
    (AnthologyAgenda.specStep st (c.op env)).disk.filter (fun x => x.loc.path == env.pathId p) =
      match c with
      | .external _ ts => ts
      | .ours _ ts k _ =>
        if AnthologyAgenda.ticketPathOk st.tickets k (env.pathId p) then ts
        else st.disk.filter (fun x => x.loc.path == env.pathId p)
      | .failed _ _ => st.disk.filter (fun x => x.loc.path == env.pathId p) := by
  have hfilt : ∀ (ts : List Task), ts.all (fun x => x.loc.path == env.pathId p) = true →
      (st.disk.filter (fun x => x.loc.path != env.pathId p) ++ ts).filter
        (fun x => x.loc.path == env.pathId p) = ts := by
    intro ts hts
    rw [List.filter_append, List.filter_filter]
    have hnil : st.disk.filter (fun x => (x.loc.path == env.pathId p) && (x.loc.path != env.pathId p)) = [] := by
      apply List.filter_eq_nil_iff.2
      intro x _
      by_cases hxp : x.loc.path = env.pathId p <;> simp [hxp]
    rw [hnil, List.nil_append]
    exact List.filter_eq_self.2 (fun x hx => List.all_eq_true.1 hts x hx)
  cases c with
  | external q ts =>
    have hqp : q = p := hcp; subst hqp
    exact hfilt ts (htasks ts (Or.inl rfl))
  | ours q ts k e =>
    have hqp : q = p := hcp; subst hqp
    simp only [Change.op, AnthologyAgenda.specStep]
    split
    · exact hfilt ts (htasks ts (Or.inr ⟨k, e, rfl⟩))
    · rfl
  | failed q k => rfl

private theorem disk_filter_foldl_filter {env : Env} (hl : Laws env) (p : Path)
    (cs : List Change) (st : AnthologyAgenda.State)
    (htasks : ∀ c ∈ cs, ∀ ts, (c = .external c.path ts ∨ ∃ k e, c = .ours c.path ts k e) →
      ts.all (fun x => x.loc.path == env.pathId c.path) = true) :
    ((cs.map (Change.op env)).foldl AnthologyAgenda.specStep st).disk.filter
        (fun x => x.loc.path == env.pathId p) =
      (((cs.filter (fun c => c.path == p)).map (Change.op env)).foldl
        AnthologyAgenda.specStep st).disk.filter (fun x => x.loc.path == env.pathId p) := by
  have hgen : ∀ (cs : List Change) (s1 s2 : AnthologyAgenda.State),
      s1.disk.filter (fun x => x.loc.path == env.pathId p) = s2.disk.filter (fun x => x.loc.path == env.pathId p) →
      s1.tickets = s2.tickets →
      (∀ c ∈ cs, ∀ ts, (c = .external c.path ts ∨ ∃ k e, c = .ours c.path ts k e) →
        ts.all (fun x => x.loc.path == env.pathId c.path) = true) →
      ((cs.map (Change.op env)).foldl AnthologyAgenda.specStep s1).disk.filter
          (fun x => x.loc.path == env.pathId p) =
        (((cs.filter (fun c => c.path == p)).map (Change.op env)).foldl
          AnthologyAgenda.specStep s2).disk.filter (fun x => x.loc.path == env.pathId p) := by
    intro cs
    induction cs with
    | nil => intro s1 s2 hd _ _; exact hd
    | cons c rest ih =>
      intro s1 s2 hd ht hcs
      simp only [List.map_cons, List.foldl_cons, List.filter_cons]
      by_cases hcp : c.path = p
      · simp only [hcp, beq_self_eq_true, ↓reduceIte, List.map_cons, List.foldl_cons]
        have hct : ∀ ts, (c = .external p ts ∨ ∃ k e, c = .ours p ts k e) →
            ts.all (fun x => x.loc.path == env.pathId p) = true := by
          intro ts h; rw [← hcp] at h ⊢; exact hcs c (List.mem_cons_self ..) ts h
        apply ih
        · rw [disk_filter_specStep_eq env s1 p c hcp hct, disk_filter_specStep_eq env s2 p c hcp hct, hd, ht]
        · rw [specStep_change_tickets, specStep_change_tickets, ht]
        · exact fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')
      · simp only [beq_false_of_ne hcp, Bool.false_eq_true, ↓reduceIte]
        apply ih
        · rw [disk_filter_specStep_ne hl s1 p c hcp (hcs c (List.mem_cons_self ..)), hd]
        · rw [specStep_change_tickets, ht]
        · exact fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')
  exact hgen cs st st rfl rfl htasks

private theorem agenda_changes_tasks_path {env : Env} (hl : Laws env) (i : Index) (s : Step) :
    ∀ c ∈ (stepWith correct env i s).agenda, ∀ ts,
      (c = .external c.path ts ∨ ∃ k e, c = .ours c.path ts k e) →
      ts.all (fun x => x.loc.path == env.pathId c.path) = true := by
  intro c hc ts hts
  have hwf := agendaOps_all_opWF hl i [.step s] (by simp [Life.fair])
  simp only [agendaOps, List.append_nil, List.all_map] at hwf
  have hop := List.all_eq_true.1 hwf c hc
  rcases hts with h | ⟨k, e, h⟩
  · have : c.op env = .file (env.pathId c.path) ts := by rw [h]; rfl
    rw [Function.comp_apply, this] at hop
    exact (Bool.and_eq_true_iff.1 hop).1
  · have : c.op env = .resolve k (.ok (env.pathId c.path) ts e) := by rw [h]; rfl
    rw [Function.comp_apply, this] at hop
    exact (Bool.and_eq_true_iff.1 hop).1

private theorem diskMatches_step {env : Env} (hl : Laws env) {steps : List Step} {s : Step}
    {st : AnthologyAgenda.State}
    (hm : DiskMatches env (run correct env steps) st.disk)
    (htf : ticketFits st env s.msg = true) :
    DiskMatches env (run correct env (steps ++ [s]))
      (((stepWith correct env (run correct env steps) s).agenda.map (Change.op env)).foldl
        AnthologyAgenda.specStep st).disk := by
  let i := run correct env steps
  let out := stepWith correct env i s
  let j := out.index
  have hj_eq : run correct env (steps ++ [s]) = j := run_snoc correct env steps s
  rw [hj_eq]
  have htasks := agenda_changes_tasks_path hl i s
  constructor
  · intro p
    rw [disk_filter_foldl_filter hl p out.agenda st htasks]
    rw [agenda_changes_exact_proof env steps s p hl]
    have hout_disk : ∀ (s0 : AnthologyAgenda.State) (a b : Option Content),
        s0.disk.filter (fun x => x.loc.path == env.pathId p) = tasksOf env p a →
        (((outside env p a b).map (Change.op env)).foldl AnthologyAgenda.specStep s0).disk.filter
          (fun x => x.loc.path == env.pathId p) = tasksOf env p b := by
      intro s0 a b hs0
      unfold outside
      split
      · rename_i hab; rw [← hab]; exact hs0
      · simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
        exact disk_filter_specStep_eq env s0 p (.external p (tasksOf env p b)) rfl
          (fun ts h => by
            rcases h with h | ⟨_, _, h⟩
            · cases h; exact (Bool.and_eq_true_iff.1 (tasksOf_fileWF hl p b)).1
            · cases h)
    unfold changesAt
    cases hwb : writeBack s.msg with
    | none =>
      simp only [Option.filter_none]
      exact hout_disk st (i.contentAt p) (j.contentAt p) (hm.1 p)
    | some b =>
      simp only [Option.filter_some]
      by_cases hbp : b.path = p
      · simp only [hbp, beq_self_eq_true, ↓reduceIte, List.map_append, List.foldl_append]
        apply hout_disk
        simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
        have hstep1 := hout_disk st (i.contentAt p) (shownAs j p b.base) (hm.1 p)
        cases he : b.edit with
        | none =>
          have hres_eq := disk_filter_specStep_eq env
              (((outside env p (i.contentAt p) (shownAs j p b.base)).map (Change.op env)).foldl AnthologyAgenda.specStep st)
              p (.failed p b.id) rfl (fun _ h => by rcases h with h | ⟨_, _, h⟩ <;> cases h)
          change (AnthologyAgenda.specStep
              (((outside env p (i.contentAt p) (shownAs j p b.base)).map (Change.op env)).foldl AnthologyAgenda.specStep st)
              (Change.op env (.failed p b.id))).disk.filter (fun x => x.loc.path == env.pathId p) =
            tasksOf env p (shownAs j p b.content)
          rw [hres_eq, hstep1, writeBack_none_content hwb he]
        | some e0 =>
          have hres_eq := disk_filter_specStep_eq env
              (((outside env p (i.contentAt p) (shownAs j p b.base)).map (Change.op env)).foldl AnthologyAgenda.specStep st)
              p (.ours p (tasksOf env p (shownAs j p b.content)) b.id e0) rfl
              (fun ts h => by
                rcases h with h | ⟨_, _, h⟩
                · cases h
                · cases h; exact (Bool.and_eq_true_iff.1 (tasksOf_fileWF hl p _)).1)
          change (AnthologyAgenda.specStep
              (((outside env p (i.contentAt p) (shownAs j p b.base)).map (Change.op env)).foldl AnthologyAgenda.specStep st)
              (Change.op env (.ours p (tasksOf env p (shownAs j p b.content)) b.id e0))).disk.filter
              (fun x => x.loc.path == env.pathId p) =
            tasksOf env p (shownAs j p b.content)
          rw [hres_eq, specStep_changes_tickets]
          have htok : AnthologyAgenda.ticketPathOk st.tickets b.id (env.pathId p) = true := by
            unfold ticketFits at htf
            rw [hwb] at htf
            simp only [Option.all_some, Bool.and_eq_true, hbp, he, Option.isNone_some, Bool.false_or] at htf
            exact htf.1
          simp [htok]
      · simp only [beq_false_of_ne hbp, Bool.false_eq_true, ↓reduceIte]
        exact hout_disk st (i.contentAt p) (j.contentAt p) (hm.1 p)
  · have hpres : ∀ (cs : List Change) (s0 : AnthologyAgenda.State),
        (∀ c ∈ cs, ∀ ts, (c = .external c.path ts ∨ ∃ k e, c = .ours c.path ts k e) →
          ts.all (fun x => x.loc.path == env.pathId c.path) = true) →
        (∀ x ∈ s0.disk, ∃ q, x.loc.path = env.pathId q) →
        ∀ x ∈ ((cs.map (Change.op env)).foldl AnthologyAgenda.specStep s0).disk, ∃ q, x.loc.path = env.pathId q := by
      intro cs
      induction cs with
      | nil => intro s0 _ hs0; exact hs0
      | cons c rest ih =>
        intro s0 hcs hs0
        simp only [List.map_cons, List.foldl_cons]
        apply ih _ (fun c' hc' => hcs c' (List.mem_cons_of_mem c hc'))
        intro x hx
        cases c with
        | external q ts =>
          rcases List.mem_append.1 hx with h1 | h2
          · exact hs0 x (List.mem_filter.1 h1).1
          · exact ⟨q, eq_of_beq (List.all_eq_true.1 (hcs _ (List.mem_cons_self ..) ts (Or.inl rfl)) x h2)⟩
        | ours q ts k e =>
          simp only [Change.op, AnthologyAgenda.specStep] at hx
          split at hx
          · rcases List.mem_append.1 hx with h1 | h2
            · exact hs0 x (List.mem_filter.1 h1).1
            · exact ⟨q, eq_of_beq (List.all_eq_true.1 (hcs _ (List.mem_cons_self ..) ts (Or.inr ⟨k, e, rfl⟩)) x h2)⟩
          · exact hs0 x hx
        | failed q k => exact hs0 x hx
    exact hpres out.agenda st htasks hm.2

private theorem diskMatches_life {env : Env} (hl : Laws env) (steps : List Step)
    (life : List Life) (st : AnthologyAgenda.State)
    (hfair : life.all Life.fair = true)
    (htf : ticketsFit correct env (run correct env steps) st life = true)
    (hm : DiskMatches env (run correct env steps) st.disk) :
    DiskMatches env (run correct env (steps ++ Life.steps life))
      ((agendaOps correct env (run correct env steps) life).foldl AnthologyAgenda.specStep st).disk := by
  induction life generalizing steps st with
  | nil => simpa [Life.steps, agendaOps] using hm
  | cons l rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hfair
    cases l with
    | user op =>
      simp only [Life.steps, List.filterMap_cons, agendaOps, List.foldl_cons]
      simp only [ticketsFit] at htf
      have hdisk : (AnthologyAgenda.specStep st op).disk = st.disk := by
        cases op with
        | act _ _ =>
          simp only [AnthologyAgenda.specStep]
          split <;> rfl
        | date _ => rfl
        | resolve _ o =>
          cases o with
          | fail => rfl
          | ok _ _ _ => simp [Life.fair, byUser] at hfair
        | file _ _ => simp [Life.fair, byUser] at hfair
      exact ih steps (AnthologyAgenda.specStep st op) hfair.2 htf (hdisk ▸ hm)
    | step s =>
      simp only [Life.steps, List.filterMap_cons, agendaOps, List.foldl_append]
      simp only [ticketsFit, Bool.and_eq_true] at htf
      have hdm := diskMatches_step hl hm htf.1
      have hsteps : steps ++ s :: Life.steps rest = (steps ++ [s]) ++ Life.steps rest := by simp
      change DiskMatches env (run correct env (steps ++ s :: Life.steps rest)) _
      rw [hsteps]
      have hrun : (stepWith correct env (run correct env steps) s).index = run correct env (steps ++ [s]) :=
        (run_snoc correct env steps s).symm
      rw [hrun] at htf ⊢
      exact ih (steps ++ [s]) _ hfair.2 htf.2 hdm

private theorem replayAt_loc (ps : List AnthologyAgenda.Pending) (l : AnthologyAgenda.Loc) (x : Task) :
    (AnthologyAgenda.replayAt ps l x).loc = x.loc := by
  unfold AnthologyAgenda.replayAt
  have hgen : ∀ (ps : List AnthologyAgenda.Pending) (acc : Task),
      (ps.foldl (fun acc p => if p.loc = l then AnthologyAgenda.replayOne p acc else acc) acc).loc = acc.loc := by
    intro ps
    induction ps with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro acc
      rw [List.foldl_cons, ih]
      split
      · unfold AnthologyAgenda.replayOne
        split
        · rfl
        · cases h : AnthologyAgenda.applyAction true true p.today acc p.action with
          | refused _ => rfl
          | updated t' =>
            cases ha : p.action with
            | done =>
              rw [ha] at h; unfold AnthologyAgenda.applyAction at h; dsimp only at h
              cases hr : acc.rule with
              | none => rw [hr] at h; cases h; rfl
              | some r => rw [hr] at h; dsimp only at h; split at h <;> cases h <;> rfl
            | setRepeat _ _ => rw [ha] at h; cases h; rfl
            | setDue _ => rw [ha] at h; cases h; rfl
            | cancel => rw [ha] at h; unfold AnthologyAgenda.applyAction at h; dsimp only at h; cases h; rfl
            | defer d => rw [ha] at h; unfold AnthologyAgenda.applyAction at h; dsimp only at h; cases h; rfl
            | deferDay => rw [ha] at h; unfold AnthologyAgenda.applyAction at h; dsimp only at h; split at h <;> cases h <;> rfl
            | removeInvalid => rw [ha] at h; unfold AnthologyAgenda.applyAction at h; dsimp only at h; split at h <;> cases h <;> rfl
            | removeRepeat => rw [ha] at h; unfold AnthologyAgenda.applyAction at h; dsimp only at h; split at h <;> cases h <;> rfl
      · rfl
  exact hgen ps x

theorem agenda_follows_index_proof : AgendaFollowsIndex correct := by
  intro env steps life today hl hfair
  dsimp only
  intro htf
  let i := run correct env steps
  let j := run correct env (steps ++ Life.steps life)
  let ops := agendaOps correct env i life
  let st := AnthologyAgenda.specRun (i.tasks env) today ops
  have hwi : IndexWF env i := indexWF_run hl steps
  have hwj : IndexWF env j := indexWF_run hl (steps ++ Life.steps life)
  have hwf : AnthologyAgenda.wf (i.tasks env) ops = true := by
    unfold AnthologyAgenda.wf
    exact Bool.and_eq_true_iff.2 ⟨index_tasks_nodupLocs hl hwi, agendaOps_all_opWF hl i life hfair⟩
  have hdm : DiskMatches env j st.disk :=
    diskMatches_life hl steps life (AnthologyAgenda.initState (i.tasks env) today)
      hfair htf (diskMatches_init hl hwi)
  have hperm : st.disk.Perm (j.tasks env) := diskMatches_perm hl hwj hdm
  have hdisp_perm : st.display.Perm ((j.tasks env).map (fun x => AnthologyAgenda.replayAt st.pending x.loc x)) := by
    unfold AnthologyAgenda.State.display
    exact hperm.map (fun x => AnthologyAgenda.replayAt st.pending x.loc x)
  have hdisp_nd : AnthologyAgenda.nodupLocs st.display = true := by
    unfold AnthologyAgenda.nodupLocs AnthologyAgenda.State.display
    rw [List.map_map, decide_eq_true_eq]
    have hloc_eq : ((fun x : Task => x.loc) ∘ fun x => AnthologyAgenda.replayAt st.pending x.loc x) = (fun x => x.loc) := by
      funext x; exact replayAt_loc st.pending x.loc x
    rw [hloc_eq]
    have hndj : ((j.tasks env).map (·.loc)).Nodup := of_decide_eq_true (index_tasks_nodupLocs hl hwj)
    exact (hperm.map (·.loc)).nodup_iff.2 hndj
  have hcorr := (AnthologyAgenda.index_correct (i.tasks env) today ops hwf).1
  rw [hcorr, AnthologyAgenda.agenda_perm_invariant st.display _ st.today hdisp_nd hdisp_perm]
  exact ⟨rfl, hdm.1⟩

end AnthologyIndex
