import AnthologyWriteback.SessionFinishProofs

namespace AnthologyWriteback

open Anthology AnthologyAgenda
open AnthologyParse (Span)

private theorem filter_comm_local {α : Type} (p q : α → Bool) (l : List α) :
    (l.filter p).filter q = (l.filter q).filter p := by
  rw [List.filter_filter, List.filter_filter]
  refine List.filter_congr (fun _ _ => Bool.and_comm _ _)

theorem written_zip_text_eq {parse : Parser} {path : Nat} {file : Bytes} {req : Request}
    {w : Written} (hw : (run parse path file req).verdict = .written w)
    {y : Entry × Entry} (hy : y ∈ (entriesOf parse path (bodyOf file)).zip w.after)
    (halone : AloneOnItsLine (entriesOf parse path (bodyOf file)) y.1) :
    y.2.task.text = y.1.task.text := by
  have hsurv := everything_else_survives_proof parse path file req w hw
  obtain ⟨e, he, ht_e, _, hafter, _, _, hzip⟩ := hsurv
  have hcar := run_carries_out_the_request parse path file
  have hutf : isUtf8 file = true := by
    cases hu : isUtf8 file with
    | true => rfl
    | false => rw [hcar.1 hu] at hw; cases hw
  have hfrom_commit : ∀ (e0 : Entry) (new : Task) (cands : List (List Splice)),
      e0 ∈ entriesOf parse path (bodyOf file) →
      IsTarget parse path file req e0 →
      WritesTheFirstSafeEdit parse path file e0 new cands (run parse path file req) →
      y.2.task.text = y.1.task.text := by
    intro e0 new cands he0 ht_e0 hwf
    cases hfind : cands.find? (fun edits => insideLine (bodyOf file) e0.offset edits && faithful parse path (bodyOf file) e0 new edits) with
    | none =>
      have hall : ∀ edits ∈ cands, (insideLine (bodyOf file) e0.offset edits && faithful parse path (bodyOf file) e0 new edits) = false := by
        intro edits he'
        have := List.find?_eq_none.1 hfind edits he'
        exact Bool.eq_false_iff.2 this
      rw [hwf.2 hall] at hw; cases hw
    | some edits =>
      have ⟨hok_b, ⟨before, after, hcands, hbefore⟩⟩ := List.find?_eq_some_iff_append.1 hfind
      have hok := Bool.and_eq_true_iff.1 hok_b
      have hne0 : e0.offset = e.offset := isTarget_offset_eq ht_e0 ht_e
      by_cases hoff : y.1.offset = e.offset
      · have hy1_eq : y.1 = e0 := by
          have hy1_mem : y.1 ∈ entriesOf parse path (bodyOf file) := (List.of_mem_zip hy).1
          unfold AloneOnItsLine at halone
          have h1 : ∀ a ∈ entriesOf parse path (bodyOf file), ∀ b ∈ entriesOf parse path (bodyOf file),
              a.offset = y.1.offset → b.offset = y.1.offset → a = b := by
            intro a ha b hb hoa hob
            have hfl : ((entriesOf parse path (bodyOf file)).filter (fun o => o.offset == y.1.offset)).length = 1 := by
              rw [← List.countP_eq_length_filter]; exact halone
            cases hf : (entriesOf parse path (bodyOf file)).filter (fun o => o.offset == y.1.offset) with
            | nil => rw [hf] at hfl; simp at hfl
            | cons u us =>
              cases us with
              | cons _ _ => rw [hf] at hfl; simp at hfl
              | nil =>
                have ha' : a ∈ [u] := by rw [← hf]; exact List.mem_filter.2 ⟨ha, beq_iff_eq.2 hoa⟩
                have hb' : b ∈ [u] := by rw [← hf]; exact List.mem_filter.2 ⟨hb, beq_iff_eq.2 hob⟩
                simp at ha' hb'; rw [ha', hb']
          exact h1 y.1 hy1_mem e0 he0 rfl (hne0.trans hoff.symm)
        have hwf2 := hwf.1 before edits after hcands
          (fun b hb => by
            have := hbefore b hb
            cases hx : (insideLine (bodyOf file) e0.offset b && faithful parse path (bodyOf file) e0 new b) with
            | false => exact hx
            | true => rw [hx] at this; cases this) hok_b
        have hnext_eq : bodyOf (run parse path file req).file = splice (bodyOf file) edits := by
          have hfile_eq : (run parse path file req).file = bomOf file ++ splice (bodyOf file) edits := by
            rw [hwf2]
          rw [hfile_eq]
          have hbom := bomOf_run_eq_of_written hw
          rw [hfile_eq] at hbom
          exact bodyOf_eq_of_bomOf_eq hbom
        have hfaith := hok.2
        unfold faithful at hfaith
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfaith
        have htitle : e0.task.text = new.text := hfaith.1.1.2.symm
        have htasks : (entriesOf parse path (splice (bodyOf file) edits)).map (·.toFacts) =
            (entriesOf parse path (bodyOf file)).map (fun x =>
              if x.offset = e0.offset then ⟨new, lineAt (splice (bodyOf file) edits) e0.offset⟩
              else carried e0.offset (bodyOf file).length (splice (bodyOf file) edits).length x.toFacts) := hfaith.2
        rw [← hnext_eq, ← hafter] at htasks
        have hy_facts := zip_map_eq_at htasks.symm y hy
        have hye : y.1.offset = e0.offset := hoff.trans hne0.symm
        rw [ite_eq_left hye] at hy_facts
        have ht2 : y.2.task = new := congrArg Facts.task hy_facts.symm
        rw [ht2, ← htitle, hy1_eq]
      · have hyf := hzip y hy
        rw [ite_eq_right hoff] at hyf
        have ht2 : y.2.task.text = (carried e.offset (bodyOf file).length (bodyOf (run parse path file req).file).length y.1.toFacts).task.text :=
          congrArg (fun f => f.task.text) hyf
        rw [ht2]
        unfold carried; split <;> rfl
  cases req with
  | act st today a =>
    have hact := hcar.2.1 hutf st today a
    cases hloc : locate file (entriesOf parse path (bodyOf file)) st with
    | notFound => rw [hact.1 hloc] at hw; cases hw
    | ambiguous => rw [hact.2.1 hloc] at hw; cases hw
    | found e0 =>
      have he0 := locate_mem hloc
      have ht0 : IsTarget parse path file (.act st today a) e0 :=
        ((follows_locate_rule_proof file (entriesOf parse path (bodyOf file)) st).1 e0).1 hloc
      cases ha : actOn true true [e0.task] today e0.task.loc a with
      | refused why => rw [(hact.2.2 e0 hloc).1 why ha] at hw; cases hw
      | updated new => exact hfrom_commit e0 (reflag new) _ he0 ht0 ((hact.2.2 e0 hloc).2 new ha)
  | undo rc =>
    have hundo := hcar.2.2 hutf rc
    cases hpl : rc.place (bodyOf file) with
    | none => rw [hundo.1 hpl] at hw; cases hw
    | some at_ =>
      cases hth : (entriesOf parse path (bodyOf file)).filter (fun e => e.offset == at_) with
      | nil => rw [(hundo.2 at_ hpl).1 (by simp [hth])] at hw; cases hw
      | cons e0 rest =>
        cases rest with
        | nil =>
          have he0 : e0 ∈ entriesOf parse path (bodyOf file) :=
            (List.mem_filter.1 (by rw [hth]; simp)).1
          have hsp : spots rc (bodyOf file) = [at_] :=
            (place_eq_some_iff_spots rc (bodyOf file) at_).1 hpl
          have hat : e0.offset = at_ := by
            have he0_f : e0 ∈ (entriesOf parse path (bodyOf file)).filter (fun e => e.offset == at_) := by
              rw [hth]; simp
            exact beq_iff_eq.1 (List.mem_filter.1 he0_f).2
          have ht0 : IsTarget parse path file (.undo rc) e0 := by
            simp only [IsTarget, hsp, hat]
          exact hfrom_commit e0 { rc.task with loc := e0.task.loc } _ he0 ht0 ((hundo.2 at_ hpl).2 e0 hth)
        | cons _ _ => rw [(hundo.2 at_ hpl).1 (by simp [hth])] at hw; cases hw

theorem write_own_pend_new {parse : Parser} {path : Nat} {s : Session} {h : History}
    (hr : Rel parse s h) (hheld : s.held = s.disk)
    {first : Queued} {rest : List Queued} {hq : Asked} {hrest : List Asked}
    (hsq : s.queue = first :: rest) (hhw : h.waiting = hq :: hrest)
    {req : Request} {w : Written} (hw : (run parse path s.disk req).verdict = .written w)
    (h' : History) (dropPred : Asked → Bool)
    (hh' : h' = h.writesFor parse path hq (run parse path s.disk req).file w.receipt)
    (hdp_eq : dropPred = fun o => o.want.isAct && (h'.whereIs parse o (run parse path s.disk req).file).isNone) :
    ((hrest.filter dropPred).map (·.id)).foldl dropFrom
      (((ownPend parse path h).filter (fun p => p.id != ticketFor s.agenda first)).filterMap
        (remapPending path w.edit (w.after.map (·.task)))) =
      ownPend parse path h' := by
  let r := run parse path s.disk req
  let written : History := { h with disk := r.file, shown := r.file, writes := h.writes ++ [⟨path, h.disk, r.file⟩] }
  let next := written.answer [hq] (some w.receipt)
  let ticket := ticketFor s.agenda first
  have hsd : s.disk = h.disk := hr.hdisk
  have hw_hd : (run parse path h.disk req).verdict = .written w := by rw [← hsd]; exact hw
  have hr_eq : r = run parse path h.disk req := by dsimp only [r]; rw [hsd]
  have hsh : h.shown = h.disk := by rw [← hr.hheld, hheld, hr.hdisk]
  have hjm0 : JobMatches parse h first hq :=
    hr.hqueue_zip (first, hq) (by rw [hsq, hhw]; exact List.mem_cons_self)
  have hq_wait : hq ∈ h.waiting := by rw [hhw]; exact List.mem_cons_self
  have hq_asked : hq ∈ h.asked := (List.mem_filter.1 hq_wait).1
  have hrest_wait : ∀ o ∈ hrest, o ∈ h.waiting := fun o ho => by
    rw [hhw]; exact List.mem_cons_of_mem _ ho
  have hrest_asked : ∀ o ∈ hrest, o ∈ h.asked := fun o ho => (List.mem_filter.1 (hrest_wait o ho)).1
  have hwait_nd : (h.waiting.map (·.id)).Nodup := by
    unfold History.waiting
    exact (hr.hasked_pw.imp (fun hlt => Nat.ne_of_lt hlt)).sublist (List.Sublist.map _ List.filter_sublist)
  have ⟨_, _, hnext⟩ := rel_meta hr
  have h'writes : h'.writes = h.writes ++ [⟨path, h.disk, r.file⟩] := by
    rw [hh']; unfold History.writesFor
    by_cases hren : hq.renames = h.renames
    · rw [ite_eq_left hren]; rfl
    · rw [ite_eq_right hren]; rfl
  have h'where_eq : ∀ o f, h'.whereIs parse o f = next.whereIs parse o f := by
    intro o f
    unfold History.whereIs
    have h1 : next.writes = h.writes ++ [⟨path, h.disk, r.file⟩] := rfl
    rw [h'writes, h1]
  have hdp_next : dropPred = fun o => o.want.isAct && (next.whereIs parse o r.file).isNone := by
    rw [hdp_eq]; funext o; rw [h'where_eq]
  have h'shown : h'.shown = r.file := by
    rw [hh']; unfold History.writesFor
    by_cases hren : hq.renames = h.renames
    · rw [ite_eq_left hren]; rfl
    · rw [ite_eq_right hren]; rfl
  have h'ref : h'.refreshes = h.refreshes := by
    rw [hh']; unfold History.writesFor
    by_cases hren : hq.renames = h.renames
    · rw [ite_eq_left hren]; rfl
    · rw [ite_eq_right hren]; rfl
  have hnext_wait : next.waiting = hrest := by
    have hw_eq : written.waiting = h.waiting := rfl
    have := waiting_answer written [hq] (some w.receipt)
    rw [this, hw_eq, hhw, List.filter_cons]
    simp only [List.all_cons, List.all_nil, bne_self_eq_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
    rw [List.filter_eq_self]
    intro o ho
    simp only [bne_iff_ne]
    intro heq
    rw [hhw, List.map_cons, List.nodup_cons] at hwait_nd
    exact hwait_nd.1 (List.mem_map.2 ⟨o, ho, heq.symm⟩)
  have hfinal_wait : h'.waiting = hrest.filter (fun o => !dropPred o) := by
    have hw_count : ∀ (x : History), x.count.waiting = x.waiting := fun _ => rfl
    have hcore : (next.answer (next.waiting.filter dropPred) none).waiting =
        hrest.filter (fun o => !dropPred o) := by
      rw [waiting_answer, hnext_wait]
      refine List.filter_congr (fun o ho => ?_)
      rw [Bool.eq_iff_iff, List.all_eq_true]
      constructor
      · intro hall
        cases hd : dropPred o with
        | false => rfl
        | true =>
          have := hall o (List.mem_filter.2 ⟨ho, hd⟩)
          simp at this
      · intro hnd' a ha
        obtain ⟨ham, had⟩ := List.mem_filter.1 ha
        simp only [bne_iff_ne, ne_eq]
        intro heq
        have hna : a = o := asked_id_eq hr.hasked_pw (hrest_asked a ham) (hrest_asked o ho) heq
        change dropPred a = true at had
        rw [hna] at had; rw [had] at hnd'; cases hnd'
    rw [hh']; unfold History.writesFor
    by_cases hren : hq.renames = h.renames
    · rw [ite_eq_left hren]; rw [← hdp_next]; exact hcore
    · rw [ite_eq_right hren, hw_count]; rw [← hdp_next]; exact hcore
  have hsurv := everything_else_survives_proof parse path h.disk req w hw_hd
  obtain ⟨_, _, _, hutf_new, hafter, _, hlen_after, _⟩ := hsurv
  have htasks_after : tasksOf parse path r.file = w.after.map (·.task) := by
    unfold tasksOf; rw [hr_eq, hutf_new, ite_eq_left rfl, hafter]
  have hutf_old : isUtf8 h.disk = true := by
    cases hu : isUtf8 h.disk with
    | true => rfl
    | false =>
      have := (run_carries_out_the_request parse path h.disk).1 hu req
      rw [this] at hw_hd; cases hw_hd
  have htasks_old : tasksOf parse path h.disk = (entriesOf parse path (bodyOf h.disk)).map (·.task) := by
    unfold tasksOf; rw [hutf_old]; rfl
  have hwhere_step : ∀ o, o ∈ h.asked → h'.whereIs parse o r.file =
      (h.whereIs parse o h.disk).bind (fun n =>
        if (tasksOnLine parse path h.disk n).length = 1 then some n else none) := by
    intro o ho
    unfold History.whereIs
    rw [h'writes, List.drop_append_of_le_length (hr.hasked_wr o ho)]
    cases o.line with
    | none => rfl
    | some n =>
      simp only [Option.bind_some]
      rw [whereIsIt_append]
      dsimp only
      cases whereIsIt parse o.shown n h.disk (h.writes.drop o.writes) with
      | none => rfl
      | some m =>
        simp only [Option.bind_some]
        split
        · simp [acrossOutsideEdits]
        · rfl
  have hown_filter_tkt : (ownPend parse path h).filter (fun p => p.id != ticket) =
      (hrest.filter (fun q => q.refreshes == h.refreshes)).filterMap (fun q =>
        match q.want with
        | .act today a =>
          ((h.whereIs parse q h.disk).bind (fun n =>
            (tasksOf parse path h.disk).find? (fun t => lineNumber h.disk t.loc.offset == n))).map
            (fun t => Pending.mk q.id t.loc a today t.text)
        | .undo _ => none) := by
    unfold ownPend
    rw [hsh, hhw, List.filter_cons]
    have hrest_ne_tkt : ∀ q ∈ hrest.filter (fun q => q.refreshes == h.refreshes), q.id ≠ ticket := by
      intro q hq'
      have hqm : q ∈ hrest := (List.mem_filter.1 hq').1
      dsimp only [ticket, ticketFor]
      cases hfr : first.renamed with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hjm0.1]
        intro heq
        rw [hhw, List.map_cons, List.nodup_cons] at hwait_nd
        exact hwait_nd.1 (List.mem_map.2 ⟨q, hqm, heq⟩)
      | true =>
        simp only [↓reduceIte, hnext]
        exact Nat.ne_of_lt (hr.hasked_id q (hrest_asked q hqm))
    have hfilt_rest : ((hrest.filter (fun q => q.refreshes == h.refreshes)).filterMap (fun q =>
        match q.want with
        | .act today a =>
          ((h.whereIs parse q h.disk).bind (fun n =>
            (tasksOf parse path h.disk).find? (fun t => lineNumber h.disk t.loc.offset == n))).map
            (fun t => Pending.mk q.id t.loc a today t.text)
        | .undo _ => none)).filter (fun p => p.id != ticket) =
        (hrest.filter (fun q => q.refreshes == h.refreshes)).filterMap (fun q =>
        match q.want with
        | .act today a =>
          ((h.whereIs parse q h.disk).bind (fun n =>
            (tasksOf parse path h.disk).find? (fun t => lineNumber h.disk t.loc.offset == n))).map
            (fun t => Pending.mk q.id t.loc a today t.text)
        | .undo _ => none) := by
      rw [List.filter_eq_self]
      intro p hp'
      obtain ⟨q, hq', hfq⟩ := List.mem_filterMap.1 hp'
      have hpid : p.id = q.id := by
        cases hqw : q.want with
        | undo _ => rw [hqw] at hfq; cases hfq
        | act today a =>
          rw [hqw] at hfq
          cases hb : (h.whereIs parse q h.disk).bind _ with
          | none => rw [hb] at hfq; cases hfq
          | some t => rw [hb] at hfq; simp only [Option.map_some, Option.some.injEq] at hfq; rw [← hfq]
      simp only [bne_iff_ne, ne_eq, hpid]
      exact hrest_ne_tkt q hq'
    cases hqref : (hq.refreshes == h.refreshes) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hfilt_rest
    | true =>
      simp only [↓reduceIte, List.filterMap_cons]
      have hfr_false : first.renamed = false := by
        cases hfr : first.renamed with
        | false => rfl
        | true =>
          have hren : hq.renames < h.renames := by
            rw [hjm0.2.2.2.1] at hfr; simpa using hfr
          have := hr.hasked_ref_ren hq hq_asked (beq_iff_eq.1 hqref)
          omega
      have htkt_hq : ticket = hq.id := by simp [ticket, ticketFor, hfr_false, hjm0.1]
      split
      · exact hfilt_rest
      · rename_i p hfm
        have hpid : p.id = hq.id := by
          cases hqw : hq.want with
          | undo _ => rw [hqw] at hfm; cases hfm
          | act today a =>
            rw [hqw] at hfm
            cases hb : (h.whereIs parse hq h.disk).bind _ with
            | none => rw [hb] at hfm; cases hfm
            | some t => rw [hb] at hfm; simp only [Option.map_some, Option.some.injEq] at hfm; rw [← hfm]
        rw [List.filter_cons, hpid, htkt_hq]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [← htkt_hq]
        exact hfilt_rest
  rw [hown_filter_tkt]
  let ps_old := (hrest.filter (fun q => q.refreshes == h.refreshes)).filterMap (fun q =>
    match q.want with
    | .act today a =>
      ((h.whereIs parse q h.disk).bind (fun n =>
        (tasksOf parse path h.disk).find? (fun t => lineNumber h.disk t.loc.offset == n))).map
        (fun t => Pending.mk q.id t.loc a today t.text)
    | .undo _ => none)
  let ps_rem := ps_old.filterMap (remapPending path w.edit (w.after.map (·.task)))
  let dropIds := (hrest.filter dropPred).map (·.id)
  have hps_loc_closed : ∀ k ∈ dropIds, ∀ p1 ∈ ps_rem, p1.id = k → ∀ p2 ∈ ps_rem, p2.loc = p1.loc → p2.id ∈ dropIds := by
    intro k hk p1 hp1 hp1k p2 hp2 hloc
    obtain ⟨p1_old, hp1o, hrm1⟩ := List.mem_filterMap.1 hp1
    obtain ⟨p2_old, hp2o, hrm2⟩ := List.mem_filterMap.1 hp2
    obtain ⟨o1, ho1, hfo1⟩ := List.mem_filterMap.1 hp1o
    obtain ⟨o2, ho2, hfo2⟩ := List.mem_filterMap.1 hp2o
    have ho1_r : o1 ∈ hrest := (List.mem_filter.1 ho1).1
    have ho2_r : o2 ∈ hrest := (List.mem_filter.1 ho2).1
    have hp1o_path : p1_old.loc.path = path := by
      cases hqw : o1.want with
      | undo _ => rw [hqw] at hfo1; cases hfo1
      | act today a =>
        rw [hqw] at hfo1
        cases hb : (h.whereIs parse o1 h.disk).bind _ with
        | none => rw [hb] at hfo1; cases hfo1
        | some t =>
          rw [hb] at hfo1; simp only [Option.map_some, Option.some.injEq] at hfo1; subst hfo1
          cases hwh : h.whereIs parse o1 h.disk with
          | none => rw [hwh] at hb; cases hb
          | some n => rw [hwh] at hb; exact tasksOf_path parse path h.disk t (List.mem_of_find?_eq_some hb)
    have hp2o_path : p2_old.loc.path = path := by
      cases hqw : o2.want with
      | undo _ => rw [hqw] at hfo2; cases hfo2
      | act today a =>
        rw [hqw] at hfo2
        cases hb : (h.whereIs parse o2 h.disk).bind _ with
        | none => rw [hb] at hfo2; cases hfo2
        | some t =>
          rw [hb] at hfo2; simp only [Option.map_some, Option.some.injEq] at hfo2; subst hfo2
          cases hwh : h.whereIs parse o2 h.disk with
          | none => rw [hwh] at hb; cases hb
          | some n => rw [hwh] at hb; exact tasksOf_path parse path h.disk t (List.mem_of_find?_eq_some hb)
    have hpa1 := (pending_actions_follow_their_task_proof parse path h.disk req w p1_old hw_hd).2 hp1o_path p1 (Option.mem_def.2 hrm1)
    have hpa2 := (pending_actions_follow_their_task_proof parse path h.disk req w p2_old hw_hd).2 hp2o_path p2 (Option.mem_def.2 hrm2)
    obtain ⟨y1, hy1, hloc1, hp1_eq⟩ := hpa1
    obtain ⟨y2, hy2, hloc2, hp2_eq⟩ := hpa2
    have hbase_hd : (run parse path h.disk req).base = h.disk := (unchanged_unless_written_proof parse path h.disk req).1
    rw [hbase_hd] at hy1 hy2
    have hln_eq : lineNumber h.disk y1.1.offset = lineNumber h.disk y2.1.offset := by
      rw [← lineNumber_after_write hw_hd hy1, ← lineNumber_after_write hw_hd hy2]
      have hoff_eq : y2.2.offset = y1.2.offset := by
        have : p2.loc.offset = p1.loc.offset := congrArg Loc.offset hloc
        rw [hp1_eq, hp2_eq] at this; exact this
      rw [hoff_eq]
    have ho1_info : o1.want.isAct = true ∧ p1.id = o1.id ∧ h.whereIs parse o1 h.disk = some (lineNumber h.disk y1.1.offset) := by
      cases hqw : o1.want with
      | undo _ => rw [hqw] at hfo1; cases hfo1
      | act today a =>
        rw [hqw] at hfo1
        cases hwh : h.whereIs parse o1 h.disk with
        | none => rw [hwh] at hfo1; cases hfo1
        | some n =>
          rw [hwh] at hfo1
          simp only [Option.bind_some] at hfo1
          cases hfd : (tasksOf parse path h.disk).find? (fun t => lineNumber h.disk t.loc.offset == n) with
          | none => rw [hfd] at hfo1; cases hfo1
          | some t =>
            rw [hfd] at hfo1; simp only [Option.map_some, Option.some.injEq] at hfo1
            have htn : lineNumber h.disk t.loc.offset = n := beq_iff_eq.1 (by simpa using List.find?_some hfd)
            have hpo1 : p1_old.loc.offset = t.loc.offset := congrArg (fun p => p.loc.offset) hfo1.symm
            have hpo1_y : p1_old.loc.offset = y1.1.offset := congrArg Loc.offset hloc1
            rw [hpo1_y] at hpo1
            exact ⟨rfl, by rw [hp1_eq]; exact congrArg Pending.id hfo1.symm, by rw [hpo1, htn]⟩
    have ho2_info : o2.want.isAct = true ∧ p2.id = o2.id ∧ h.whereIs parse o2 h.disk = some (lineNumber h.disk y2.1.offset) := by
      cases hqw : o2.want with
      | undo _ => rw [hqw] at hfo2; cases hfo2
      | act today a =>
        rw [hqw] at hfo2
        cases hwh : h.whereIs parse o2 h.disk with
        | none => rw [hwh] at hfo2; cases hfo2
        | some n =>
          rw [hwh] at hfo2
          simp only [Option.bind_some] at hfo2
          cases hfd : (tasksOf parse path h.disk).find? (fun t => lineNumber h.disk t.loc.offset == n) with
          | none => rw [hfd] at hfo2; cases hfo2
          | some t =>
            rw [hfd] at hfo2; simp only [Option.map_some, Option.some.injEq] at hfo2
            have htn : lineNumber h.disk t.loc.offset = n := beq_iff_eq.1 (by simpa using List.find?_some hfd)
            have hpo2 : p2_old.loc.offset = t.loc.offset := congrArg (fun p => p.loc.offset) hfo2.symm
            have hpo2_y : p2_old.loc.offset = y2.1.offset := congrArg Loc.offset hloc2
            rw [hpo2_y] at hpo2
            exact ⟨rfl, by rw [hp2_eq]; exact congrArg Pending.id hfo2.symm, by rw [hpo2, htn]⟩
    obtain ⟨od, hod, hod_id⟩ := List.mem_map.1 hk
    obtain ⟨hod_r, hod_dp⟩ := List.mem_filter.1 hod
    have ho1_eq : o1 = od := asked_id_eq hr.hasked_pw (hrest_asked o1 ho1_r) (hrest_asked od hod_r) (ho1_info.2.1.symm.trans (hp1k.trans hod_id.symm))
    rw [← ho1_eq] at hod_dp
    have hnone1 : h'.whereIs parse o1 r.file = none := by
      rw [hdp_eq] at hod_dp
      simp only [ho1_info.1, Bool.true_and, Option.isNone_iff_eq_none] at hod_dp
      exact hod_dp
    have hnot1 : (tasksOnLine parse path h.disk (lineNumber h.disk y1.1.offset)).length ≠ 1 := by
      rw [hwhere_step o1 (hrest_asked o1 ho1_r), ho1_info.2.2] at hnone1
      simp only [Option.bind_some] at hnone1
      intro h1; rw [ite_eq_left h1] at hnone1; cases hnone1
    have hnone2 : h'.whereIs parse o2 r.file = none := by
      rw [hwhere_step o2 (hrest_asked o2 ho2_r), ho2_info.2.2, ← hln_eq]
      simp only [Option.bind_some, ite_eq_right hnot1]
    have hdp2 : dropPred o2 = true := by
      rw [hdp_eq]; dsimp only [r] at hnone2; simp only [ho2_info.1, Bool.true_and, hnone2, Option.isNone_none]
    rw [ho2_info.2.1]
    exact List.mem_map.2 ⟨o2, List.mem_filter.2 ⟨ho2_r, hdp2⟩, rfl⟩
  have hps_nd : (ps_rem.map (·.id)).Nodup := by
    have hnd_r : (hrest.map (·.id)).Nodup := by
      rw [hhw, List.map_cons, List.nodup_cons] at hwait_nd; exact hwait_nd.2
    have hnd_f : ((hrest.filter (fun q => q.refreshes == h.refreshes)).map (·.id)).Nodup :=
      hnd_r.sublist (List.Sublist.map _ List.filter_sublist)
    have haux_nd : ∀ (l : List Asked), (l.map (·.id)).Nodup →
        ((l.filterMap (fun q =>
          match q.want with
          | .act today a =>
            ((h.whereIs parse q h.disk).bind (fun n =>
              (tasksOf parse path h.disk).find? (fun t => lineNumber h.disk t.loc.offset == n))).map
              (fun t => Pending.mk q.id t.loc a today t.text)
          | .undo _ => none)).map (·.id)).Nodup := by
      intro l hl
      induction l with
      | nil => exact List.Pairwise.nil
      | cons a as ih =>
        rw [List.map_cons, List.nodup_cons] at hl
        simp only [List.filterMap_cons]
        split
        · exact ih hl.2
        · rename_i p hfp
          have hpid : p.id = a.id := by
            cases haw : a.want with
            | undo _ => rw [haw] at hfp; cases hfp
            | act today act' =>
              rw [haw] at hfp
              cases hb : (h.whereIs parse a h.disk).bind _ with
              | none => rw [hb] at hfp; cases hfp
              | some t => rw [hb] at hfp; simp only [Option.map_some, Option.some.injEq] at hfp; exact congrArg Pending.id hfp.symm
          rw [List.map_cons, List.nodup_cons, hpid]
          refine ⟨fun hm => ?_, ih hl.2⟩
          obtain ⟨p2, hp2, hp2id⟩ := List.mem_map.1 hm
          obtain ⟨a2, ha2, hfa2⟩ := List.mem_filterMap.1 hp2
          have hp2_a2 : p2.id = a2.id := by
            cases haw2 : a2.want with
            | undo _ => rw [haw2] at hfa2; cases hfa2
            | act today act' =>
              rw [haw2] at hfa2
              cases hb : (h.whereIs parse a2 h.disk).bind _ with
              | none => rw [hb] at hfa2; cases hfa2
              | some t => rw [hb] at hfa2; simp only [Option.map_some, Option.some.injEq] at hfa2; exact congrArg Pending.id hfa2.symm
          exact hl.1 (List.mem_map.2 ⟨a2, ha2, hp2_a2.symm.trans hp2id⟩)
    have hnd_old : (ps_old.map (·.id)).Nodup := haux_nd _ hnd_f
    have hrm_id : ∀ p p', remapPending path w.edit (w.after.map (·.task)) p = some p' → p'.id = p.id := by
      intro p p' hrm
      unfold remapPending remapPendingWith at hrm
      by_cases hpp : p.loc.path = path
      · rw [ite_eq_right (fun h => h hpp)] at hrm
        cases hrem : w.edit.remap p.loc.offset with
        | none => rw [hrem] at hrm; cases hrm
        | some off' =>
          rw [hrem] at hrm; dsimp only at hrm
          cases hfd : (w.after.map (·.task)).find? (fun t => t.loc == ⟨path, off'⟩) with
          | none => rw [hfd] at hrm; cases hrm
          | some t =>
            rw [hfd] at hrm; dsimp only at hrm
            split at hrm
            · simp only [Option.some.injEq] at hrm; rw [← hrm]
            · cases hrm
      · rw [ite_eq_left hpp] at hrm; simp only [Option.some.injEq] at hrm; exact congrArg Pending.id hrm.symm
    have haux_rm : ∀ (l : List Pending), (l.map (·.id)).Nodup →
        ((l.filterMap (remapPending path w.edit (w.after.map (·.task)))).map (·.id)).Nodup := by
      intro l hl
      induction l with
      | nil => exact List.Pairwise.nil
      | cons a as ih =>
        rw [List.map_cons, List.nodup_cons] at hl
        simp only [List.filterMap_cons]
        cases hrm : remapPending path w.edit (w.after.map (·.task)) a with
        | none => exact ih hl.2
        | some b =>
          rw [List.map_cons, List.nodup_cons, hrm_id a b hrm]
          refine ⟨fun hm => ?_, ih hl.2⟩
          obtain ⟨p2, hp2, hp2id⟩ := List.mem_map.1 hm
          obtain ⟨a2, ha2, hrm2⟩ := List.mem_filterMap.1 hp2
          exact hl.1 (List.mem_map.2 ⟨a2, ha2, (hrm_id a2 p2 hrm2).symm.trans hp2id⟩)
    exact haux_rm ps_old hnd_old
  have hfold_drop : ∀ (ks : List Nat) (ps : List Pending),
      (ps.map (·.id)).Nodup →
      (∀ k ∈ ks, k ∈ dropIds) → (∀ p ∈ ps, p ∈ ps_rem) →
      (∀ p ∈ ps, ∀ k ∈ ks, p.id = k → ∀ p2 ∈ ps, p2.loc = p.loc → p2.id ∈ ks) →
      ks.foldl dropFrom ps = ps.filter (fun p => !ks.contains p.id) := by
    intro ks
    induction ks with
    | nil => intro ps _ _ _ _; exact (List.filter_eq_self.2 (fun _ _ => rfl)).symm
    | cons k rest_ks ih =>
      intro ps hps_nodup hks_sub hps_sub hcl
      simp only [List.foldl_cons]
      have hstep_sub : ∀ p ∈ dropFrom ps k, p ∈ ps := fun p hp' => by
        unfold dropFrom at hp'
        cases hfd : ps.find? (fun p => p.id == k) with
        | none => rw [hfd] at hp'; exact hp'
        | some p0 => rw [hfd] at hp'; exact (List.mem_filter.1 hp').1
      have hstep_nd : ((dropFrom ps k).map (·.id)).Nodup := by
        unfold dropFrom
        cases ps.find? (fun p => p.id == k) with
        | none => exact hps_nodup
        | some _ => exact hps_nodup.sublist (List.Sublist.map _ List.filter_sublist)
      have hstep_cl : ∀ p ∈ dropFrom ps k, ∀ k2 ∈ rest_ks, p.id = k2 →
          ∀ p2 ∈ dropFrom ps k, p2.loc = p.loc → p2.id ∈ rest_ks := by
        intro p hp' k2 hk2 hpk2 p2 hp2 hloc
        have hmem := hcl p (hstep_sub p hp') k2 (List.mem_cons_of_mem _ hk2) hpk2 p2 (hstep_sub p2 hp2) hloc
        rcases List.mem_cons.1 hmem with heq | hmem'
        · unfold dropFrom at hp2
          cases hfd : ps.find? (fun p => p.id == k) with
          | none =>
            have hne_f := List.find?_eq_none.1 hfd p2 (hstep_sub p2 hp2)
            exact absurd (beq_iff_eq.2 heq) hne_f
          | some p0 =>
            rw [hfd] at hp2
            dsimp only at hp2
            have hp0_mem : p0 ∈ ps := List.mem_of_find?_eq_some hfd
            have hp0_id : p0.id = k := beq_iff_eq.1 (by simpa using List.find?_some hfd)
            have hp2_eq : p2 = p0 := nodup_id_eq hps_nodup (List.mem_filter.1 hp2).1 hp0_mem (heq.trans hp0_id.symm)
            have hne := (List.mem_filter.1 hp2).2
            rw [hp2_eq] at hne; simp [hp0_id] at hne
        · exact hmem'
      rw [ih (dropFrom ps k) hstep_nd (fun x hx => hks_sub x (List.mem_cons_of_mem _ hx))
        (fun p hp' => hps_sub p (hstep_sub p hp')) hstep_cl]
      unfold dropFrom
      cases hfd : ps.find? (fun p => p.id == k) with
      | none =>
        refine List.filter_congr (fun p hp' => ?_)
        have hne : p.id ≠ k := by
          intro heq; exact absurd (beq_iff_eq.2 heq) (List.find?_eq_none.1 hfd p hp')
        rw [Bool.eq_iff_iff]; simp [List.contains_eq_mem, hne]
      | some p0 =>
        have hp0_mem : p0 ∈ ps := List.mem_of_find?_eq_some hfd
        have hp0_id : p0.id = k := beq_iff_eq.1 (by simpa using List.find?_some hfd)
        rw [List.filter_filter]
        refine List.filter_congr (fun p hp' => ?_)
        rw [Bool.eq_iff_iff]
        by_cases h1 : p.id = k
        · have hpeq : p = p0 := nodup_id_eq hps_nodup hp' hp0_mem (h1.trans hp0_id.symm)
          simp [hpeq, hp0_id, List.contains_eq_mem]
        · by_cases h2 : p.id ∈ rest_ks
          · simp [h1, h2, List.contains_eq_mem]
          · by_cases hloc : p.loc = p0.loc
            · exfalso
              have hmem := hcl p0 hp0_mem k List.mem_cons_self hp0_id p hp' hloc
              rcases List.mem_cons.1 hmem with ha | hb
              · exact h1 ha
              · exact h2 hb
            · simp [h1, h2, hloc, List.contains_eq_mem]
  change dropIds.foldl dropFrom ps_rem = ownPend parse path h'
  rw [hfold_drop dropIds ps_rem hps_nd (fun _ h' => h') (fun _ h' => h')
    (fun p hp k hk hpk p2 hp2 hloc => hps_loc_closed k hk p hp hpk p2 hp2 hloc)]
  have haux_list : ∀ (l : List Asked), (∀ o ∈ l, o ∈ hrest) →
      ((l.filterMap (fun q =>
        match q.want with
        | .act today a =>
          ((h.whereIs parse q h.disk).bind (fun n =>
            (tasksOf parse path h.disk).find? (fun t => lineNumber h.disk t.loc.offset == n))).map
            (fun t => Pending.mk q.id t.loc a today t.text)
        | .undo _ => none)).filterMap (remapPending path w.edit (w.after.map (·.task)))).filter
          (fun p => !dropIds.contains p.id) =
      (l.filter (fun o => !dropPred o)).filterMap (fun q =>
        match q.want with
        | .act today a =>
          ((h'.whereIs parse q r.file).bind (fun n =>
            (tasksOf parse path r.file).find? (fun t => lineNumber r.file t.loc.offset == n))).map
            (fun t => Pending.mk q.id t.loc a today t.text)
        | .undo _ => none) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have hx_r : x ∈ hrest := hl x List.mem_cons_self
      have hx_a : x ∈ h.asked := hrest_asked x hx_r
      have hih := ih (fun o ho => hl o (List.mem_cons_of_mem _ ho))
      have hmem_drop : x.id ∈ dropIds ↔ dropPred x = true := by
        constructor
        · intro hm
          obtain ⟨o, ho, hoid⟩ := List.mem_map.1 hm
          obtain ⟨hor, hodp⟩ := List.mem_filter.1 ho
          have hoeq : o = x := asked_id_eq hr.hasked_pw (hrest_asked o hor) hx_a hoid
          rw [← hoeq]; exact hodp
        · intro hd
          exact List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx_r, hd⟩, rfl⟩
      cases hxw : x.want with
      | undo id =>
        have hdp : dropPred x = false := by rw [hdp_eq]; simp [hxw, Want.isAct]
        simp only [List.filterMap_cons, List.filter_cons, hxw, hdp, Bool.not_false, ↓reduceIte]
        exact hih
      | act today a =>
        simp only [List.filterMap_cons, List.filter_cons, hxw]
        cases hwh : h.whereIs parse x h.disk with
        | none =>
          have hwh' : h'.whereIs parse x r.file = none := by
            rw [hwhere_step x hx_a, hwh]; rfl
          have hdp : dropPred x = true := by
            rw [hdp_eq]; dsimp only [r] at hwh'; simp [hxw, Want.isAct, hwh']
          simp only [Option.bind_none, Option.map_none, hdp, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte]
          exact hih
        | some n =>
          by_cases hlen1 : (tasksOnLine parse path h.disk n).length = 1
          · have hwh' : h'.whereIs parse x r.file = some n := by
              rw [hwhere_step x hx_a, hwh]; simp [hlen1]
            have hdp : dropPred x = false := by
              rw [hdp_eq]; dsimp only [r] at hwh'; simp [hxw, Want.isAct, hwh']
            cases htol : tasksOnLine parse path h.disk n with
            | nil => rw [htol] at hlen1; simp at hlen1
            | cons e1 es1 =>
              cases es1 with
              | cons _ _ => rw [htol] at hlen1; simp at hlen1
              | nil =>
                have he1_in : e1 ∈ tasksOnLine parse path h.disk n := by rw [htol]; simp
                obtain ⟨he1_mem, he1_ln⟩ := List.mem_filter.1 he1_in
                have he1_ln' : lineNumber h.disk e1.offset = n := beq_iff_eq.1 he1_ln
                have hfind_old : (tasksOf parse path h.disk).find? (fun t => lineNumber h.disk t.loc.offset == n) =
                    some e1.task := by
                  rw [htasks_old]
                  have haux_f : ∀ (es : List Entry),
                      es.filter (fun e => lineNumber h.disk e.offset == n) = [e1] →
                      (es.map (·.task)).find? (fun t => lineNumber h.disk t.loc.offset == n) = some e1.task := by
                    intro es hes
                    induction es with
                    | nil => simp at hes
                    | cons u us ihu =>
                      simp only [List.filter_cons] at hes
                      simp only [List.map_cons, List.find?_cons]
                      cases hlu : (lineNumber h.disk u.offset == n) with
                      | true =>
                        rw [hlu] at hes; simp only [↓reduceIte, List.cons.injEq] at hes
                        have hlu' : (lineNumber h.disk u.task.loc.offset == n) = true := hlu
                        rw [hlu']; simp [hes.1]
                      | false =>
                        rw [hlu] at hes; simp only [Bool.false_eq_true, ↓reduceIte] at hes
                        have hlu' : (lineNumber h.disk u.task.loc.offset == n) = false := hlu
                        rw [hlu']; exact ihu hes
                  exact haux_f _ htol
                have halone : AloneOnItsLine (entriesOf parse path (bodyOf h.disk)) e1 := by
                  unfold AloneOnItsLine
                  rw [List.countP_eq_length_filter]
                  have hsub : (entriesOf parse path (bodyOf h.disk)).filter (fun o => o.offset == e1.offset) = [e1] := by
                    have h2 : e1 ∈ (entriesOf parse path (bodyOf h.disk)).filter (fun o => o.offset == e1.offset) :=
                      List.mem_filter.2 ⟨he1_mem, by simp⟩
                    have hlen_le : ((entriesOf parse path (bodyOf h.disk)).filter (fun o => o.offset == e1.offset)).length ≤
                        (tasksOnLine parse path h.disk n).length := by
                      have hsub_l : ∀ (l : List Entry),
                          (l.filter (fun o => o.offset == e1.offset)).length ≤
                          (l.filter (fun o => lineNumber h.disk o.offset == n)).length := by
                        intro l
                        induction l with
                        | nil => exact Nat.le_refl 0
                        | cons u us ihu =>
                          simp only [List.filter_cons]
                          by_cases hu : u.offset = e1.offset
                          · simp [hu, he1_ln']; exact ihu
                          · have hbf : (u.offset == e1.offset) = false := beq_false_of_ne hu
                            rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
                            cases (lineNumber h.disk u.offset == n) <;> simp <;> omega
                      exact hsub_l _
                    rw [htol] at hlen_le
                    cases hf : (entriesOf parse path (bodyOf h.disk)).filter (fun o => o.offset == e1.offset) with
                    | nil => rw [hf] at h2; cases h2
                    | cons u us =>
                      cases us with
                      | cons _ _ => rw [hf] at hlen_le; simp at hlen_le
                      | nil =>
                        rw [hf] at h2; simp at h2; rw [h2]
                  rw [hsub]; rfl
                obtain ⟨i, hi, he1_get⟩ := List.getElem_of_mem he1_mem
                let e2 := w.after[i]'(by omega)
                have hzip_e : (e1, e2) ∈ (entriesOf parse path (bodyOf h.disk)).zip w.after := by
                  have := List.getElem_mem (l := (entriesOf parse path (bodyOf h.disk)).zip w.after)
                    (n := i) (by simp [hlen_after, hi])
                  simpa [List.getElem_zip, he1_get] using this
                have htxt_eq : e2.task.text = e1.task.text := written_zip_text_eq hw_hd hzip_e halone
                have hbase_hd : (run parse path h.disk req).base = h.disk :=
                  (unchanged_unless_written_proof parse path h.disk req).1
                have hrem_p : remapPending path w.edit (w.after.map (·.task))
                    ⟨x.id, e1.task.loc, a, today, e1.task.text⟩ =
                    some ⟨x.id, e2.task.loc, a, today, e1.task.text⟩ := by
                  have hpa := (pending_actions_follow_their_task_proof parse path h.disk req w
                    ⟨x.id, e1.task.loc, a, today, e1.task.text⟩ hw_hd).1
                  rw [hbase_hd] at hpa
                  exact hpa (e1, e2) hzip_e halone rfl htxt_eq.symm
                have hfind_new : (tasksOf parse path r.file).find? (fun t => lineNumber r.file t.loc.offset == n) =
                    some e2.task := by
                  rw [htasks_after]
                  have haux_fn : ∀ (l1 l2 : List Entry), l1.length = l2.length →
                      (∀ z ∈ l1.zip l2, lineNumber r.file z.2.offset = lineNumber h.disk z.1.offset) →
                      l1.filter (fun e => lineNumber h.disk e.offset == n) = [e1] →
                      (e1, e2) ∈ l1.zip l2 →
                      (l2.map (·.task)).find? (fun t => lineNumber r.file t.loc.offset == n) = some e2.task := by
                    intro l1 l2 hlen hln_z hfl hmem_z
                    induction l1 generalizing l2 with
                    | nil => simp at hfl
                    | cons u1 us1 ih1 =>
                      cases l2 with
                      | nil => simp at hlen
                      | cons u2 us2 =>
                        simp only [List.length_cons, Nat.succ.injEq] at hlen
                        have hln_u : lineNumber r.file u2.offset = lineNumber h.disk u1.offset :=
                          hln_z (u1, u2) List.mem_cons_self
                        simp only [List.filter_cons] at hfl
                        simp only [List.map_cons, List.find?_cons]
                        cases hlu : (lineNumber h.disk u1.offset == n) with
                        | true =>
                          rw [hlu] at hfl; simp only [↓reduceIte, List.cons.injEq] at hfl
                          have hlu2 : (lineNumber r.file u2.task.loc.offset == n) = true := by
                            change (lineNumber r.file u2.offset == n) = true; rw [hln_u, hlu]
                          rw [hlu2]; dsimp only
                          rcases List.mem_cons.1 hmem_z with heq | hmem_tail
                          · cases heq; rfl
                          · exfalso
                            have he1_tail : e1 ∈ us1 := (List.of_mem_zip hmem_tail).1
                            have : e1 ∈ us1.filter (fun e => lineNumber h.disk e.offset == n) :=
                              List.mem_filter.2 ⟨he1_tail, he1_ln⟩
                            rw [hfl.2] at this; cases this
                        | false =>
                          rw [hlu] at hfl; simp only [Bool.false_eq_true, ↓reduceIte] at hfl
                          have hlu2 : (lineNumber r.file u2.task.loc.offset == n) = false := by
                            change (lineNumber r.file u2.offset == n) = false; rw [hln_u, hlu]
                          rw [hlu2]; dsimp only
                          rcases List.mem_cons.1 hmem_z with heq | hmem_tail
                          · cases heq; rw [he1_ln] at hlu; cases hlu
                          · exact ih1 us2 hlen (fun z hz => hln_z z (List.mem_cons_of_mem _ hz)) hfl hmem_tail
                  exact haux_fn _ _ hlen_after.symm (fun z hz => by rw [hr_eq]; exact lineNumber_after_write hw_hd hz) htol hzip_e
                have hcnt_f : dropIds.contains x.id = false := by
                  rw [List.contains_eq_mem, decide_eq_false_iff_not]
                  intro hm; rw [hmem_drop.1 hm] at hdp; cases hdp
                simp only [hwh', hfind_old, hfind_new, hxw, Option.bind_some, Option.map_some,
                  List.filterMap_cons, hrem_p, List.filter_cons, hcnt_f, Bool.not_false, hdp, ↓reduceIte]
                rw [htxt_eq]
                exact congrArg _ hih
          · have hwh' : h'.whereIs parse x r.file = none := by
              rw [hwhere_step x hx_a, hwh]; simp [hlen1]
            have hdp : dropPred x = true := by
              rw [hdp_eq]; dsimp only [r] at hwh'; simp [hxw, Want.isAct, hwh']
            have hcnt_t : dropIds.contains x.id = true := by
              rw [List.contains_eq_mem, decide_eq_true_eq]; exact hmem_drop.2 hdp
            simp only [Option.bind_some, hdp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases hfd : (tasksOf parse path h.disk).find? (fun t => lineNumber h.disk t.loc.offset == n) with
            | none => exact hih
            | some t =>
              simp only [Option.map_some, List.filterMap_cons]
              cases hrm : remapPending path w.edit (w.after.map (·.task)) ⟨x.id, t.loc, a, today, t.text⟩ with
              | none => exact hih
              | some p' =>
                have hp'id : p'.id = x.id := by
                  have htp : t.loc.path = path := tasksOf_path parse path h.disk t (List.mem_of_find?_eq_some hfd)
                  obtain ⟨_, _, _, hp'eq⟩ := (pending_actions_follow_their_task_proof parse path h.disk req w
                    ⟨x.id, t.loc, a, today, t.text⟩ hw_hd).2 htp p' (Option.mem_def.2 hrm)
                  rw [hp'eq]
                simp only [List.filter_cons, hp'id, hcnt_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                exact hih
  unfold ownPend
  rw [hfinal_wait, h'shown, h'ref, filter_comm_local]
  exact haux_list (hrest.filter (fun q => q.refreshes == h.refreshes)) (fun o ho => (List.mem_filter.1 ho).1)

private theorem remapPending_filter_path (path : Nat) (ed : Edit) (tasks : List Task) (l : List Pending) :
    (l.filterMap (remapPending path ed tasks)).filter (fun p => p.loc.path == path) =
      (l.filter (fun p => p.loc.path == path)).filterMap (remapPending path ed tasks) := by
  have hrm_path : ∀ p, ∀ p' ∈ remapPending path ed tasks p, p'.loc.path = p.loc.path := by
    intro p p' hp'
    unfold remapPending remapPendingWith at hp'
    by_cases hpp : p.loc.path = path
    · rw [ite_eq_right (fun h => h hpp)] at hp'
      cases hrem : ed.remap p.loc.offset with
      | none => rw [hrem] at hp'; cases hp'
      | some off' =>
        rw [hrem] at hp'; dsimp only at hp'
        cases hfind : tasks.find? (fun t => t.loc == ⟨path, off'⟩) with
        | none => rw [hfind] at hp'; cases hp'
        | some t =>
          rw [hfind] at hp'; dsimp only at hp'
          by_cases htxt : t.text = p.text
          · simp only [htxt, beq_self_eq_true, Bool.or_true, ↓reduceIte, Option.mem_def, Option.some.injEq] at hp'
            subst hp'; exact hpp.symm
          · simp only [beq_false_of_ne htxt, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hp'
            cases hp'
    · rw [ite_eq_left hpp] at hp'
      simp only [Option.mem_def, Option.some.injEq] at hp'
      subst hp'; rfl
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    cases hrm : remapPending path ed tasks a with
    | none =>
      by_cases hap : a.loc.path = path
      · simp [hap, hrm, ih]
      · simp [hap, ih]
    | some b =>
      have hbp : b.loc.path = a.loc.path := hrm_path a b (Option.mem_def.2 hrm)
      by_cases hap : a.loc.path = path
      · simp [hap, hbp, hrm, ih]
      · simp [hap, hbp, ih]

private theorem write_results_nodup {h : History} {hq : Asked} {hrest : List Asked}
    {rc : Receipt} {dropPred : Asked → Bool}
    (hhw : h.waiting = hq :: hrest)
    (hres_nd : (h.results.map (·.1)).Nodup)
    (hwait_nd : (h.waiting.map (·.id)).Nodup) :
    ((h.results ++ (hq.id, some rc) :: (hrest.filter dropPred).map (fun q => (q.id, none))).map (·.1)).Nodup := by
  rw [List.map_append, List.nodup_append]
  have hwait_nd' : hq.id ∉ hrest.map (·.id) ∧ (hrest.map (·.id)).Nodup := by
    rw [hhw, List.map_cons, List.nodup_cons] at hwait_nd; exact hwait_nd
  have hnd_new : (((hq.id, some rc) :: (hrest.filter dropPred).map (fun q => (q.id, none))).map (·.1)).Nodup := by
    have hmap_id : ((hrest.filter dropPred).map (fun q => (q.id, (none : Option Receipt)))).map (·.1) =
        (hrest.filter dropPred).map (·.id) := by
      rw [List.map_map]; rfl
    rw [List.map_cons, hmap_id, List.nodup_cons]
    refine ⟨fun hm => ?_, hwait_nd'.2.sublist (List.Sublist.map _ List.filter_sublist)⟩
    obtain ⟨o, ho, hoid⟩ := List.mem_map.1 hm
    exact hwait_nd'.1 (List.mem_map.2 ⟨o, (List.mem_filter.1 ho).1, hoid⟩)
  refine ⟨hres_nd, hnd_new, fun a ha b hb heq => ?_⟩
  subst heq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  obtain ⟨y, hy, hy1⟩ := List.mem_map.1 hb
  rcases List.mem_cons.1 hy with rfl | hy'
  · have hq_wait : hq ∈ h.waiting := by rw [hhw]; exact List.mem_cons_self
    have hall := (List.mem_filter.1 hq_wait).2
    have := List.all_eq_true.1 hall x hx
    rw [← hy1] at this; simp at this
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hy'
    have ho_wait : o ∈ h.waiting := by rw [hhw]; exact List.mem_cons_of_mem _ (List.mem_filter.1 ho).1
    have hall := (List.mem_filter.1 ho_wait).2
    have := List.all_eq_true.1 hall x hx
    rw [← hy1] at this; simp at this

theorem rel_step_finish_write_same {parse : Parser} {path : Nat} {s : Session} {h : History}
    (hr : Rel parse s h) (hp : h.path = some path) (hheld : s.held = s.disk)
    {first : Queued} {rest : List Queued} {hq : Asked} {hrest : List Asked}
    (hsq : s.queue = first :: rest) (hhw : h.waiting = hq :: hrest)
    {req : Request} (hreq : s.request first.job = some req)
    {w : Written} (hw : (run parse path s.disk req).verdict = .written w) :
    Rel parse (finish {} parse path s first rest s.disk (some (run parse path s.disk req)))
      (h.writesFor parse path hq (run parse path s.disk req).file w.receipt) := by
  let r := run parse path s.disk req
  let h' := h.writesFor parse path hq r.file w.receipt
  let written : History := { h with disk := r.file, shown := r.file, writes := h.writes ++ [⟨path, h.disk, r.file⟩] }
  let next := written.answer [hq] (some w.receipt)
  let dropPred : Asked → Bool := fun o => o.want.isAct && (next.whereIs parse o r.file).isNone
  let kept := keep parse path first r
  let ticket := ticketFor s.agenda first
  let dropped := (rest.filter (fun q => (kept q).isNone)).map (fun q => Op.resolve q.id .fail)
  have hsd : s.disk = h.disk := hr.hdisk
  have hw_hd : (run parse path h.disk req).verdict = .written w := by rw [← hsd]; exact hw
  have hr_eq : r = run parse path h.disk req := by dsimp only [r]; rw [hsd]
  have hbase : r.base = s.disk := (unchanged_unless_written_proof parse path s.disk req).1
  have hwr_is : r.verdict.isWritten = true := by dsimp only [r]; rw [hw]; rfl
  have hjm0 : JobMatches parse h first hq :=
    hr.hqueue_zip (first, hq) (by rw [hsq, hhw]; exact List.mem_cons_self)
  have hrest_len : rest.length = hrest.length := by
    have := hr.hqueue_len; rw [hsq, hhw] at this; exact Nat.succ.inj this
  have hrest_zip : ∀ z ∈ rest.zip hrest, JobMatches parse h z.1 z.2 := fun z hz =>
    hr.hqueue_zip z (by rw [hsq, hhw]; exact List.mem_cons_of_mem _ hz)
  have hq_wait : hq ∈ h.waiting := by rw [hhw]; exact List.mem_cons_self
  have hq_asked : hq ∈ h.asked := (List.mem_filter.1 hq_wait).1
  have hrest_wait : ∀ o ∈ hrest, o ∈ h.waiting := fun o ho => by
    rw [hhw]; exact List.mem_cons_of_mem _ ho
  have hrest_asked : ∀ o ∈ hrest, o ∈ h.asked := fun o ho => (List.mem_filter.1 (hrest_wait o ho)).1
  have hwait_nd : (h.waiting.map (·.id)).Nodup := by
    unfold History.waiting
    exact (hr.hasked_pw.imp (fun hlt => Nat.ne_of_lt hlt)).sublist (List.Sublist.map _ List.filter_sublist)
  have hnext_wait : next.waiting = hrest := by
    have hw_eq : written.waiting = h.waiting := rfl
    have := waiting_answer written [hq] (some w.receipt)
    rw [this, hw_eq, hhw, List.filter_cons]
    simp only [List.all_cons, List.all_nil, bne_self_eq_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
    rw [List.filter_eq_self]
    intro o ho
    simp only [bne_iff_ne]
    intro heq
    rw [hhw, List.map_cons, List.nodup_cons] at hwait_nd
    exact hwait_nd.1 (List.mem_map.2 ⟨o, ho, heq.symm⟩)
  have h'writes : h'.writes = h.writes ++ [⟨path, h.disk, r.file⟩] := by
    unfold h' History.writesFor
    by_cases hren : hq.renames = h.renames
    · rw [ite_eq_left hren]; rfl
    · rw [ite_eq_right hren]; rfl
  have h'where_eq : ∀ o f, h'.whereIs parse o f = next.whereIs parse o f := by
    intro o f
    unfold History.whereIs
    have h1 : next.writes = h.writes ++ [⟨path, h.disk, r.file⟩] := rfl
    rw [h'writes, h1]
  have h'path : h'.path = some path := by
    unfold h' History.writesFor
    by_cases hren : hq.renames = h.renames
    · rw [ite_eq_left hren]; exact hp
    · rw [ite_eq_right hren]; exact hp
  have h'disk : h'.disk = r.file := by
    unfold h' History.writesFor
    by_cases hren : hq.renames = h.renames
    · rw [ite_eq_left hren]; rfl
    · rw [ite_eq_right hren]; rfl
  have h'shown : h'.shown = r.file := by
    unfold h' History.writesFor
    by_cases hren : hq.renames = h.renames
    · rw [ite_eq_left hren]; rfl
    · rw [ite_eq_right hren]; rfl
  have h'ren : h'.renames = h.renames := by
    unfold h' History.writesFor
    by_cases hren : hq.renames = h.renames
    · rw [ite_eq_left hren]; rfl
    · rw [ite_eq_right hren]; rfl
  have h'ref : h'.refreshes = h.refreshes := by
    unfold h' History.writesFor
    by_cases hren : hq.renames = h.renames
    · rw [ite_eq_left hren]; rfl
    · rw [ite_eq_right hren]; rfl
  have h'asked : h'.asked = h.asked := by
    unfold h' History.writesFor
    by_cases hren : hq.renames = h.renames
    · rw [ite_eq_left hren]; rfl
    · rw [ite_eq_right hren]; rfl
  have hres_writes : h'.results =
      h.results ++ (hq.id, some w.receipt) :: (hrest.filter dropPred).map (fun q => (q.id, none)) := by
    have h1 : ∀ (x : History), x.count.results = x.results := fun _ => rfl
    unfold h' History.writesFor
    by_cases hren : hq.renames = h.renames
    · rw [ite_eq_left hren]
      change next.results ++ (next.waiting.filter dropPred).map (fun q => (q.id, none)) = _
      rw [hnext_wait]
      unfold next written History.answer
      simp [List.append_assoc]
    · rw [ite_eq_right hren, h1]
      change next.results ++ (next.waiting.filter dropPred).map (fun q => (q.id, none)) = _
      rw [hnext_wait]
      unfold next written History.answer
      simp [List.append_assoc]
  have hfinal_wait : h'.waiting = hrest.filter (fun o => !dropPred o) := by
    have hw_count : ∀ (x : History), x.count.waiting = x.waiting := fun _ => rfl
    have hcore : (next.answer (next.waiting.filter dropPred) none).waiting =
        hrest.filter (fun o => !dropPred o) := by
      rw [waiting_answer, hnext_wait]
      refine List.filter_congr (fun o ho => ?_)
      rw [Bool.eq_iff_iff, List.all_eq_true]
      constructor
      · intro hall
        cases hd : dropPred o with
        | false => rfl
        | true =>
          have := hall o (List.mem_filter.2 ⟨ho, hd⟩)
          simp at this
      · intro hnd' a ha
        obtain ⟨ham, had⟩ := List.mem_filter.1 ha
        simp only [bne_iff_ne, ne_eq]
        intro heq
        have hna : a = o := asked_id_eq hr.hasked_pw (hrest_asked a ham) (hrest_asked o ho) heq
        change dropPred a = true at had
        rw [hna] at had; rw [had] at hnd'; cases hnd'
    unfold h' History.writesFor
    by_cases hren : hq.renames = h.renames
    · rw [ite_eq_left hren]; exact hcore
    · rw [ite_eq_right hren, hw_count]; exact hcore
  have hkept_matches : ∀ z ∈ rest.zip hrest,
      (kept z.1).isNone = dropPred z.2 ∧
      ∀ q', kept z.1 = some q' → JobMatches parse h' q' z.2 := by
    intro z hz
    have hjm := hrest_zip z hz
    have ho_mem : z.2 ∈ hrest := (List.of_mem_zip hz).2
    have ho_asked : z.2 ∈ h.asked := hrest_asked z.2 ho_mem
    unfold JobMatches at hjm ⊢
    cases hzj : z.1.job with
    | undo id =>
      rw [hzj] at hjm
      cases hzw : z.2.want with
      | act _ _ => rw [hzw] at hjm; exact False.elim hjm.2.2.2.2
      | undo id' =>
        rw [hzw] at hjm
        have hkz : kept z.1 = some z.1 := by simp [kept, keep, hzj]
        rw [hkz]
        refine ⟨by simp [dropPred, hzw, Want.isAct], fun q' hq' => ?_⟩
        simp only [Option.some.injEq] at hq'
        subst hq'
        rw [hzj, h'ren]
        exact hjm
    | act st today a =>
      rw [hzj] at hjm
      cases hzw : z.2.want with
      | undo _ => rw [hzw] at hjm; exact False.elim hjm.2.2.2.2
      | act today' a' =>
        rw [hzw] at hjm
        obtain ⟨ht_eq, ha_eq, hsf⟩ := hjm.2.2.2.2
        subst ht_eq; subst ha_eq
        have hkz : kept z.1 = (follow parse path st r).map (fun moved => { z.1 with job := .act moved today a }) := by
          simp [kept, keep, hzj, hwr_is]
        have hfol := follow_preserves_storedFor (parse := parse) (path := path) (h := h) (h' := h')
          (hq := z.2) (req := req) (x := w) (os := some st) hw_hd
          (by rw [← hr_eq]; exact h'writes) (hr.hasked_wr z.2 ho_asked) hsf
        simp only [Option.bind_some] at hfol
        have hfol' : StoredFor parse h' z.2 (follow parse path st r) ∧
            (follow parse path st r).isNone = (h'.whereIs parse z.2 r.file).isNone := by
          dsimp only [r]; rw [hsd]; exact hfol
        rw [hkz]
        refine ⟨?_, fun q' hq' => ?_⟩
        · simp only [Option.isNone_map, dropPred, hzw, Want.isAct, Bool.true_and]
          rw [← h'where_eq]
          exact hfol'.2
        · cases hf : follow parse path st r with
          | none => rw [hf] at hq'; cases hq'
          | some moved =>
            rw [hf] at hq' hfol'
            simp only [Option.map_some, Option.some.injEq] at hq'
            subst hq'
            dsimp only
            rw [h'ren]
            exact ⟨hjm.1, hjm.2.1, hjm.2.2.1, hjm.2.2.2.1, rfl, rfl, hfol'.1⟩
  have hfilt_drop := filter_zip_of_pred (p1 := fun q => (kept q).isNone) (p2 := dropPred) hrest_len
    (fun z hz => (hkept_matches z hz).1)
  have hkept_zip := filterMap_zip_of_pred hrest_len (f := kept) (p2 := fun o => !dropPred o)
    (fun z hz => by
      have h1 := (hkept_matches z hz).1
      cases hk : kept z.1 <;> simp [hk] at h1 ⊢ <;> simp [← h1])
  have hdrop_ids : (rest.filter (fun q => (kept q).isNone)).map (·.id) =
      (hrest.filter dropPred).map (·.id) := by
    have haux : ∀ (l1 : List Queued) (l2 : List Asked), l1.length = l2.length →
        (∀ z ∈ l1.zip l2, z.1.id = z.2.id) → l1.map (·.id) = l2.map (·.id) := by
      intro l1 l2 hlen hids
      induction l1 generalizing l2 with
      | nil => cases l2 with | nil => rfl | cons _ _ => simp at hlen
      | cons a as ih =>
        cases l2 with
        | nil => simp at hlen
        | cons b bs =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have hhd : a.id = b.id := hids (a, b) List.mem_cons_self
          simp only [List.map_cons, hhd]
          exact congrArg _ (ih bs hlen (fun z hz => hids z (List.mem_cons_of_mem _ hz)))
    exact haux _ _ hfilt_drop.1 (fun z hz => (hrest_zip z (hfilt_drop.2 z hz)).1)
  have htold_drop : dropped.filterMap reported = (hrest.filter dropPred).map (fun q => (q.id, false)) := by
    have h1 : dropped.filterMap reported = (rest.filter (fun q => (kept q).isNone)).map (fun q => (q.id, false)) := by
      dsimp only [dropped]
      rw [List.filterMap_map]
      have : (reported ∘ fun q : Queued => Op.resolve q.id .fail) = fun q => some (q.id, false) := rfl
      rw [this]
      induction (rest.filter (fun q => (kept q).isNone)) with
      | nil => rfl
      | cons a as ih => simp [ih]
    rw [h1]
    have h2 : ∀ (l : List Queued), l.map (fun q => (q.id, false)) = (l.map (·.id)).map (fun id => (id, false)) := by
      intro l; rw [List.map_map]; rfl
    have h3 : ∀ (l : List Asked), l.map (fun q => (q.id, false)) = (l.map (·.id)).map (fun id => (id, false)) := by
      intro l; rw [List.map_map]; rfl
    rw [h2, h3, hdrop_ids]
  have ⟨htoday, htickets, hnext⟩ := rel_meta hr
  have hfirst_id_lt : first.id < s.agenda.nextId := by
    rw [hjm0.1, hnext]; exact hr.hasked_id hq hq_asked
  have hothers_meta : h'.others.today = h.others.today ∧
      h'.others.tickets = h.others.tickets ∧
      h'.others.disk = h.others.disk ∧
      h'.others.pending = h.others.pending ∧
      h'.others.nextId = max s.agenda.nextId (ticket + 1) := by
    have hren_le : hq.renames ≤ h.renames := hr.hasked_ren hq hq_asked
    unfold h' History.writesFor
    by_cases hren : hq.renames = h.renames
    · rw [ite_eq_left hren]
      have hfr : first.renamed = false := by
        rw [hjm0.2.2.2.1]; simp [hren]
      have htkt : ticket = first.id := by simp [ticket, ticketFor, hfr]
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      change h.others.nextId = max s.agenda.nextId (ticket + 1)
      rw [htkt, ← hnext]; omega
    · rw [ite_eq_right hren]
      have hlt : hq.renames < h.renames := by omega
      have hfr : first.renamed = true := by
        rw [hjm0.2.2.2.1]; simp [hlt]
      have htkt : ticket = s.agenda.nextId := by simp [ticket, ticketFor, hfr]
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      change h.others.nextId + 1 = max s.agenda.nextId (ticket + 1)
      rw [htkt, ← hnext]; omega
  have hnext_le : h.others.nextId ≤ h'.others.nextId := by
    rw [hothers_meta.2.2.2.2, ← hnext]; omega
  have hfor_old : ∀ note, SameFor (fun f => f == note) s.agenda (h.agenda parse) :=
    ((sameAgenda_iff _ _).1 hr.hagenda).1
  have hoth_p_nil : h.others.pending.filter (fun p => p.loc.path == path) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp'
    simp only [beq_iff_eq]
    intro heq
    exact hr.hothers_pend_path p hp' (by rw [heq, hp])
  have hdisk_own : s.agenda.disk.filter (fun t => t.loc.path == path) = tasksOf parse path s.held := by
    have h1 := (hfor_old path).1
    rw [history_agenda_some parse h path hp] at h1
    dsimp only at h1
    rw [List.filter_append] at h1
    have hoth_d : h.others.disk.filter (fun t => t.loc.path == path) = [] := by
      rw [List.filter_eq_nil_iff]; intro t ht; simp only [beq_iff_eq]
      intro heq; exact hr.hothers_disk t ht (by rw [heq, hp])
    have hts : (tasksOf parse path h.shown).filter (fun t => t.loc.path == path) = tasksOf parse path h.shown :=
      List.filter_eq_self.2 (fun t ht => beq_iff_eq.2 (tasksOf_path parse path h.shown t ht))
    rw [hoth_d, List.nil_append, hts, ← hr.hheld] at h1
    exact h1
  have hown_pend_old : s.agenda.pending.filter (fun p => p.loc.path == path) = ownPend parse path h := by
    have hp_path := (hfor_old path).2
    rw [history_agenda_some parse h path hp] at hp_path
    dsimp only at hp_path
    have hop : (ownPend parse path h).filter (fun p => p.loc.path == path) = ownPend parse path h :=
      List.filter_eq_self.2 (fun p hp' => beq_iff_eq.2 (ownPend_all_path parse path h p hp'))
    rw [List.filter_append, hoth_p_nil, List.nil_append, hop] at hp_path
    exact hp_path
  have htkt_ok : ticketPathOk s.agenda.tickets ticket path = true := by
    rw [htickets]
    dsimp only [ticket, ticketFor]
    cases hfr : first.renamed with
    | false =>
      have hren : hq.renames = h.renames := by
        rw [hjm0.2.2.2.1] at hfr
        have hle := hr.hasked_ren hq hq_asked
        have hnot : ¬ hq.renames < h.renames := by simpa using hfr
        omega
      rw [hjm0.1]
      exact hr.htkt_asked hq hq_asked hren path hp
    | true =>
      rw [hnext]
      simp only [↓reduceIte, ticketPathOk]
      have hfn : h.others.tickets.find? (fun t => t.1 == h.others.nextId) = none :=
        List.find?_eq_none.2 (fun t ht => by simp [Nat.ne_of_lt (hr.hothers_tkt t ht)])
      rw [hfn]
  have htkt_pend : ∀ p ∈ s.agenda.pending, p.id = ticket → p.loc.path = path := by
    intro p hp' hpid
    by_cases hpp : p.loc.path = path
    · exact hpp
    · exfalso
      have h1 := (hfor_old p.loc.path).2
      rw [history_agenda_some parse h path hp] at h1
      dsimp only at h1
      have hop : (ownPend parse path h).filter (fun x => x.loc.path == p.loc.path) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; simp only [beq_iff_eq]
        rw [ownPend_all_path parse path h x hx]; exact Ne.symm hpp
      rw [List.filter_append, hop, List.append_nil] at h1
      have hpm : p ∈ h.others.pending.filter (fun x => x.loc.path == p.loc.path) := by
        rw [← h1]; exact List.mem_filter.2 ⟨hp', by simp⟩
      have hpm' : p ∈ h.others.pending := (List.mem_filter.1 hpm).1
      dsimp only [ticket, ticketFor] at hpid
      cases hfr : first.renamed with
      | false =>
        rw [hfr] at hpid; simp only [Bool.false_eq_true, ↓reduceIte] at hpid
        rw [hjm0.1] at hpid
        exact hr.hothers_pend_disj p hpm' hq hq_asked hpid
      | true =>
        rw [hfr] at hpid; simp only [↓reduceIte] at hpid
        have hlt := hr.hothers_pend_id p hpm'
        rw [hnext] at hpid; omega
  let st0 : State := { s.agenda with nextId := max s.agenda.nextId (ticket + 1) }
  let st1 : State := (feed parse path s.held ticket r).foldl specStep st0
  have haff := agenda_follows_the_file_proof parse path s.held s.disk req ticket st0 htkt_ok htkt_pend hdisk_own
  have hst1_disk_eq : st1.disk.filter (fun t => t.loc.path == path) = tasksOf parse path r.file := haff.1
  have hst1_disk_ne : st1.disk.filter (fun t => t.loc.path != path) = s.agenda.disk.filter (fun t => t.loc.path != path) := haff.2.1
  have hst1_meta : (st1.today, st1.tickets, st1.nextId) = (st0.today, st0.tickets, st0.nextId) := haff.2.2.1
  have hst1_pend_ne : st1.pending.filter (fun p => p.loc.path != path) = s.agenda.pending.filter (fun p => p.loc.path != path) := haff.2.2.2.1
  have hst1_pend : st1.pending =
      (s.agenda.pending.filter (fun p => p.id != ticket)).filterMap
        (remapPending path w.edit (w.after.map (·.task))) := by
    have h := haff.2.2.2.2.2 hheld
    dsimp only [st1, r] at h ⊢
    rw [hw] at h
    exact h
  have hdrop_fold : dropped.foldl specStep st1 =
      { st1 with pending := ((rest.filter (fun q => (kept q).isNone)).map (·.id)).foldl dropFrom st1.pending } := by
    dsimp only [dropped]
    have haux := foldl_resolve_fail st1 ((rest.filter (fun q => (kept q).isNone)).map (·.id))
    rw [List.map_map] at haux
    exact haux
  have hids_own : ∀ k ∈ (hrest.filter dropPred).map (·.id),
      ∀ p ∈ st1.pending, p.id = k → p.loc.path = path := by
    intro k hk p hp' hpid
    by_cases hpp : p.loc.path = path
    · exact hpp
    · exfalso
      have hpm : p ∈ st1.pending.filter (fun x => x.loc.path != path) :=
        List.mem_filter.2 ⟨hp', by simp [hpp]⟩
      rw [hst1_pend_ne] at hpm
      have hpm_s : p ∈ s.agenda.pending := (List.mem_filter.1 hpm).1
      have h1 := (hfor_old p.loc.path).2
      rw [history_agenda_some parse h path hp] at h1
      dsimp only at h1
      have hop : (ownPend parse path h).filter (fun x => x.loc.path == p.loc.path) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; simp only [beq_iff_eq]
        rw [ownPend_all_path parse path h x hx]; exact Ne.symm hpp
      rw [List.filter_append, hop, List.append_nil] at h1
      have hpm_o : p ∈ h.others.pending := by
        have : p ∈ h.others.pending.filter (fun x => x.loc.path == p.loc.path) := by
          rw [← h1]; exact List.mem_filter.2 ⟨hpm_s, by simp⟩
        exact (List.mem_filter.1 this).1
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hk
      exact hr.hothers_pend_disj p hpm_o o (hrest_asked o (List.mem_filter.1 ho).1) hpid
  have hst1_pend_own : st1.pending.filter (fun p => p.loc.path == path) =
      ((ownPend parse path h).filter (fun p => p.id != ticket)).filterMap
        (remapPending path w.edit (w.after.map (·.task))) := by
    rw [hst1_pend, remapPending_filter_path, filter_comm_local, hown_pend_old]
  have hown_pend_new : ((hrest.filter dropPred).map (·.id)).foldl dropFrom
      (st1.pending.filter (fun p => p.loc.path == path)) = ownPend parse path h' := by
    rw [hst1_pend_own]
    exact write_own_pend_new hr hheld hsq hhw hw h' dropPred rfl
      (funext fun o => by dsimp only [dropPred]; rw [h'where_eq])
  have hres_nd' : (h'.results.map (·.1)).Nodup := by
    rw [hres_writes]
    exact write_results_nodup hhw hr.hres_nd hwait_nd
  have hfin_eq : finish {} parse path s first rest s.disk (some r) =
      { s with
        disk := r.file
        held := r.file
        agenda := dropped.foldl specStep st1
        queue := rest.filterMap kept
        done := remember parse path first r s.done
        saves := s.saves ++ [(path, r.file)]
        told := s.told ++ (first.id, true) :: dropped.filterMap reported } := by
    unfold finish
    have hr_base' : r.base = s.held := hbase.trans hheld.symm
    have hfold_app : (feed parse path s.held ticket r ++ dropped).foldl specStep st0 =
        dropped.foldl specStep st1 := List.foldl_append
    dsimp only [kept, ticket, dropped, st0, st1] at hfold_app ⊢
    simp only [Option.getD_some, Option.isSome_some, ↓reduceIte, hwr_is, hr_base', hfold_app]
  rw [hfin_eq]
  refine
    { hpath := by rw [hr.hpath, hp, h'path]
      hdisk := by rw [h'disk]
      hheld := by rw [h'shown]
      href := by rw [hr.href, h'ref]
      hsaves := by
        rw [hr.hsaves]
        unfold History.saves
        rw [h'writes, List.map_append]; rfl
      htold := by
        rw [htold_drop, hr.htold, hjm0.1]
        unfold History.told
        rw [hres_writes, List.map_append, List.map_cons, List.map_map]; rfl
      hagenda := by
        dsimp only
        rw [hdrop_fold, hdrop_ids, sameAgenda_iff]
        refine ⟨fun note => ?_, ?_⟩
        · unfold SameFor
          rw [history_agenda_some parse h' path h'path]
          dsimp only
          constructor
          · by_cases hpn : path = note
            · subst hpn
              rw [hst1_disk_eq, h'shown, List.filter_append]
              have hoth_d : h'.others.disk.filter (fun t => t.loc.path == path) = [] := by
                rw [hothers_meta.2.2.1, List.filter_eq_nil_iff]
                intro t ht; simp only [beq_iff_eq]; intro heq; exact hr.hothers_disk t ht (by rw [heq, hp])
              rw [hoth_d, List.nil_append, List.filter_eq_self.2 (fun t ht => by
                simp only [beq_iff_eq]; exact tasksOf_path parse path r.file t ht)]
            · have hcomm1 := filter_path_ne_and_eq (fun t : Task => t.loc.path) st1.disk path note
              have hcomm2 := filter_path_ne_and_eq (fun t : Task => t.loc.path) s.agenda.disk path note
              rw [ite_eq_right hpn] at hcomm1 hcomm2
              rw [← hcomm1, hst1_disk_ne, hcomm2]
              have hd := (hfor_old note).1
              rw [history_agenda_some parse h path hp] at hd
              dsimp only at hd
              have htn1 : (tasksOf parse path h.shown).filter (fun t => t.loc.path == note) = [] := by
                rw [List.filter_eq_nil_iff]; intro t ht; simp only [beq_iff_eq]
                rw [tasksOf_path parse path h.shown t ht]; exact hpn
              have htn2 : (tasksOf parse path h'.shown).filter (fun t => t.loc.path == note) = [] := by
                rw [List.filter_eq_nil_iff]; intro t ht; simp only [beq_iff_eq]
                rw [tasksOf_path parse path h'.shown t ht]; exact hpn
              rw [List.filter_append, htn1, List.append_nil] at hd
              rw [List.filter_append, htn2, List.append_nil, hothers_meta.2.2.1]
              exact hd
          · by_cases hpn : path = note
            · subst hpn
              have hdrop_eq : ∀ (ids : List Nat) (ps : List Pending),
                  (∀ k ∈ ids, ∀ p ∈ ps, p.id = k → p.loc.path = path) →
                  (ids.foldl dropFrom ps).filter (fun p => p.loc.path == path) =
                    ids.foldl dropFrom (ps.filter (fun p => p.loc.path == path)) := by
                intro ids
                induction ids with
                | nil => intro _ _; rfl
                | cons k ks ih =>
                  intro ps hks
                  simp only [List.foldl_cons]
                  rw [ih (dropFrom ps k) (fun k' hk' p hp' hpk' => by
                    have hpm : p ∈ ps := by
                      unfold dropFrom at hp'
                      cases hfd : ps.find? (fun p => p.id == k) with
                      | none => rw [hfd] at hp'; exact hp'
                      | some _ => rw [hfd] at hp'; exact (List.mem_filter.1 hp').1
                    exact hks k' (List.mem_cons_of_mem _ hk') p hpm hpk')]
                  rw [dropFrom_filter_path_eq ps k path (hks k List.mem_cons_self)]
              rw [hdrop_eq _ _ hids_own, hown_pend_new, List.filter_append,
                hothers_meta.2.2.2.1, hoth_p_nil, List.nil_append,
                List.filter_eq_self.2 (fun p hp' => by simp only [beq_iff_eq]; exact ownPend_all_path parse path h' p hp')]
            · have hdrop_ne : ∀ (ids : List Nat) (ps : List Pending),
                  (∀ k ∈ ids, ∀ p ∈ ps, p.id = k → p.loc.path = path) →
                  (ids.foldl dropFrom ps).filter (fun p => p.loc.path != path) =
                    ps.filter (fun p => p.loc.path != path) := by
                intro ids
                induction ids with
                | nil => intro _ _; rfl
                | cons k ks ih =>
                  intro ps hks
                  simp only [List.foldl_cons]
                  rw [ih (dropFrom ps k) (fun k' hk' p hp' hpk' => by
                    have hpm : p ∈ ps := by
                      unfold dropFrom at hp'
                      cases hfd : ps.find? (fun p => p.id == k) with
                      | none => rw [hfd] at hp'; exact hp'
                      | some _ => rw [hfd] at hp'; exact (List.mem_filter.1 hp').1
                    exact hks k' (List.mem_cons_of_mem _ hk') p hpm hpk')]
                  exact dropFrom_filter_path_ne ps k path (hks k List.mem_cons_self)
              have hcomm1 := filter_path_ne_and_eq (fun p : Pending => p.loc.path)
                (((hrest.filter dropPred).map (·.id)).foldl dropFrom st1.pending) path note
              have hcomm3 := filter_path_ne_and_eq (fun p : Pending => p.loc.path) s.agenda.pending path note
              rw [ite_eq_right hpn] at hcomm1 hcomm3
              rw [← hcomm1, hdrop_ne _ _ hids_own, hst1_pend_ne, hcomm3]
              have hpn' := (hfor_old note).2
              rw [history_agenda_some parse h path hp] at hpn'
              dsimp only at hpn'
              have hop1 : (ownPend parse path h).filter (fun p => p.loc.path == note) = [] := by
                rw [List.filter_eq_nil_iff]; intro p hp'; simp only [beq_iff_eq]
                rw [ownPend_all_path parse path h p hp']; exact hpn
              have hop2 : (ownPend parse path h').filter (fun p => p.loc.path == note) = [] := by
                rw [List.filter_eq_nil_iff]; intro p hp'; simp only [beq_iff_eq]
                rw [ownPend_all_path parse path h' p hp']; exact hpn
              rw [List.filter_append, hop1, List.append_nil] at hpn'
              rw [List.filter_append, hop2, List.append_nil, hothers_meta.2.2.2.1]
              exact hpn'
        · rw [history_agenda_meta, hst1_meta]
          dsimp only [st0]
          rw [htoday, htickets, ← hothers_meta.1, ← hothers_meta.2.1, ← hothers_meta.2.2.2.2]
      hothers_disk := fun t ht => by
        rw [h'path, ← hp]
        rw [hothers_meta.2.2.1] at ht
        exact hr.hothers_disk t ht
      hothers_pend_path := fun x hx => by
        rw [h'path, ← hp]
        rw [hothers_meta.2.2.2.1] at hx
        exact hr.hothers_pend_path x hx
      hothers_pend_id := fun p hp' => by
        rw [hothers_meta.2.2.2.1] at hp'
        exact Nat.lt_of_lt_of_le (hr.hothers_pend_id p hp') hnext_le
      hothers_pend_nd := by rw [hothers_meta.2.2.2.1]; exact hr.hothers_pend_nd
      hothers_pend_disj := by rw [hothers_meta.2.2.2.1, h'asked]; exact hr.hothers_pend_disj
      hothers_tkt := fun t ht => by
        rw [hothers_meta.2.1] at ht
        exact Nat.lt_of_lt_of_le (hr.hothers_tkt t ht) hnext_le
      hasked_id := fun o ho => by
        rw [h'asked] at ho
        exact Nat.lt_of_lt_of_le (hr.hasked_id o ho) hnext_le
      hasked_pw := by rw [h'asked]; exact hr.hasked_pw
      hasked_ren := by rw [h'asked, h'ren]; exact hr.hasked_ren
      hasked_ref := by rw [h'asked, h'ref]; exact hr.hasked_ref
      hasked_wr := fun o ho => by
        rw [h'asked] at ho
        rw [h'writes, List.length_append]
        exact Nat.le_trans (hr.hasked_wr o ho) (Nat.le_add_right _ _)
      hres_asked := fun x hx => by
        rw [h'asked]
        rw [hres_writes] at hx
        rcases List.mem_append.1 hx with h1 | h2
        · exact hr.hres_asked x h1
        · rcases List.mem_cons.1 h2 with rfl | h3
          · exact ⟨hq, hq_asked, rfl⟩
          · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 h3
            exact ⟨o, hrest_asked o (List.mem_filter.1 ho).1, rfl⟩
      hres_nd := hres_nd'
      hundo_after := by rw [h'asked]; exact hr.hundo_after
      hundo_live := fun o1 ho1 o2 ho2 id hu1 hu2 hlt => by
        rw [h'asked] at ho1 ho2
        rw [hres_writes]
        exact List.mem_append_left _ (hr.hundo_live o1 ho1 o2 ho2 id hu1 hu2 hlt)
      hundo_ok_after := fun o ho id rc' hu hmem => by
        rw [h'asked] at ho
        rw [hres_writes] at hmem ⊢
        rcases List.mem_append.1 hmem with h1 | h2
        · obtain ⟨rc, hrc⟩ := hr.hundo_ok_after o ho id rc' hu h1
          exact ⟨rc, List.mem_append_left _ hrc⟩
        · rcases List.mem_cons.1 h2 with heq | h3
          · have hoid : o.id = hq.id := (Prod.mk.inj heq).1
            have hoeq : o = hq := asked_id_eq hr.hasked_pw ho hq_asked hoid
            subst hoeq
            have hfj_u : first.job = .undo id := by
              unfold JobMatches at hjm0
              cases hfj : first.job with
              | act _ _ _ => rw [hfj, hu] at hjm0; exact False.elim hjm0.2.2.2.2
              | undo id' => rw [hfj, hu] at hjm0; rw [hjm0.2.2.2.2]
            rw [hfj_u] at hreq
            simp only [Session.request] at hreq
            cases hfd : s.done.find? (fun x => x.id == id) with
            | none => rw [hfd] at hreq; cases hreq
            | some x =>
              have hx_mem : x ∈ s.done := List.mem_of_find?_eq_some hfd
              have hx_id : x.id = id := beq_iff_eq.1 (by simpa using List.find?_some hfd)
              obtain ⟨q0, _, _, _, hlk0, _, _⟩ := hr.hdone.2.1 x hx_mem
              rw [hx_id] at hlk0
              exact ⟨x.receipt, List.mem_append_left _ (mem_of_lookup_eq_some hlk0)⟩
          · obtain ⟨q0, _, hq0eq⟩ := List.mem_map.1 h3
            have := (Prod.mk.inj hq0eq).2; cases this
      htkt_asked := fun o ho hren p hp' => by
        rw [h'path, Option.some.injEq] at hp'; subst hp'
        rw [h'asked] at ho; rw [h'ren] at hren; rw [hothers_meta.2.1]
        exact hr.htkt_asked o ho hren path hp
      hasked_ref_ren := by rw [h'asked, h'ren, h'ref]; exact hr.hasked_ref_ren
      hact_tkt := fun o ho hact hren p hp' => by
        rw [h'path, Option.some.injEq] at hp'; subst hp'
        rw [h'asked] at ho; rw [h'ren] at hren; rw [hothers_meta.2.1]
        exact hr.hact_tkt o ho hact hren path hp
      hwhere_ref := fun o ho hwr => by
        rw [h'asked] at ho
        rw [h'ref] at hwr
        have hlen := hr.hasked_wr o ho
        have hsh : h.shown = h.disk := by rw [← hr.hheld, hheld, hr.hdisk]
        rw [h'shown]
        unfold History.whereIs
        rw [h'writes, List.drop_append_of_le_length hlen]
        have hold := hr.hwhere_ref o ho hwr
        unfold History.whereIs at hold
        rw [hsh] at hold
        cases hql : o.line with
        | none => exact Or.inl rfl
        | some n =>
          rw [hql] at hold
          simp only [Option.bind_some] at hold ⊢
          rw [whereIsIt_append]
          cases hw0 : whereIsIt parse o.shown n h.disk (h.writes.drop o.writes) with
          | none => exact Or.inl rfl
          | some m =>
            rw [hw0] at hold
            simp only [Option.bind_some]
            have hmn : m = n := by
              rcases hold with h1 | h2
              · cases h1
              · exact Option.some.inj h2
            split
            · right; simp [acrossOutsideEdits, hmn]
            · exact Or.inl rfl
      hnone_wait := fun h0 => by rw [h'path] at h0; cases h0
      hqueue_len := by rw [hfinal_wait]; exact hkept_zip.1
      hqueue_zip := fun p hp' => by
        dsimp only at hp'
        rw [hfinal_wait] at hp'
        obtain ⟨a, ham, hfa⟩ := hkept_zip.2 p hp'
        exact (hkept_matches (a, p.2) ham).2 p.1 hfa
      hdone := by
        unfold DoneMatches
        have hrem_unfold : remember parse path first r s.done =
            ((s.done.filter (fun x => !(first.job == .undo x.id))) ++
              (match first.job with
               | .act st _ _ => [Done.mk first.id w.receipt (some st)]
               | .undo _ => [])).map
              (fun x => { x with stored := x.stored.bind (fun st => follow parse path st r) }) := by
          unfold remember
          have hwr' : r.verdict = .written w := hw
          rw [hwr']
          cases first.job <;> rfl
        rw [hrem_unfold]
        have hdone_nd : (((s.done.filter (fun x => !(first.job == .undo x.id))) ++
            (match first.job with
             | .act st _ _ => [Done.mk first.id w.receipt (some st)]
             | .undo _ => [])).map (·.id)).Nodup := by
          rw [List.map_append, List.nodup_append]
          refine ⟨hr.hdone.1.sublist (List.Sublist.map _ List.filter_sublist), ?_, fun a ha b hb heq => ?_⟩
          · cases first.job with
            | undo _ => exact List.Pairwise.nil
            | act _ _ _ => exact List.pairwise_singleton _ _
          · subst heq
            cases hfj : first.job with
            | undo _ => rw [hfj] at hb; simp at hb
            | act _ _ _ =>
              rw [hfj] at hb; simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
              subst hb
              obtain ⟨x, hx, hxid⟩ := List.mem_map.1 ha
              obtain ⟨q0, _, hq0id, _, hlk0, _, _⟩ := hr.hdone.2.1 x (List.mem_filter.1 hx).1
              have hmem0 := mem_of_lookup_eq_some hlk0
              have hall := (List.mem_filter.1 hq_wait).2
              have := List.all_eq_true.1 hall (x.id, some x.receipt) hmem0
              rw [hxid, hjm0.1] at this; simp at this
        refine ⟨by rw [List.map_map]; exact hdone_nd, fun x hx => ?_, fun q hqa hact rc hlk hall => ?_⟩
        · obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
          rcases List.mem_append.1 hx0 with h1 | h2
          · obtain ⟨hx0_mem, hx0_nu⟩ := List.mem_filter.1 h1
            obtain ⟨q, hqa, hqid, hact, hlk, hsf, hu⟩ := hr.hdone.2.1 x0 hx0_mem
            have hfol := follow_preserves_storedFor (parse := parse) (path := path) (h := h) (h' := h')
              (hq := q) (req := req) (x := w) (os := x0.stored) hw_hd
              (by rw [← hr_eq]; exact h'writes) (hr.hasked_wr q hqa) hsf
            have hfol1 : StoredFor parse h' q (x0.stored.bind (fun st => follow parse path st r)) := by
              rw [hr_eq]; exact hfol.1
            refine ⟨q, by rw [h'asked]; exact hqa, hqid, hact, ?_, hfol1, fun o ho huo => ?_⟩
            · rw [hres_writes]; exact lookup_append_left hlk
            · rw [h'asked] at ho
              rcases hu o ho huo with hw' | hres
              · rw [hhw] at hw'
                rcases List.mem_cons.1 hw' with rfl | hwr
                · exfalso
                  have hfj_u : first.job = .undo x0.id := by
                    unfold JobMatches at hjm0
                    cases hfj : first.job with
                    | act _ _ _ => rw [hfj, huo] at hjm0; exact False.elim hjm0.2.2.2.2
                    | undo id' => rw [hfj, huo] at hjm0; rw [hjm0.2.2.2.2]
                  rw [hfj_u] at hx0_nu; simp at hx0_nu
                · left; rw [hfinal_wait]
                  exact List.mem_filter.2 ⟨hwr, by simp [dropPred, huo, Want.isAct]⟩
              · right; rw [hres_writes]; exact List.mem_append_left _ hres
          · cases hfj : first.job with
            | undo _ => rw [hfj] at h2; cases h2
            | act st today a =>
              rw [hfj] at h2
              simp only [List.mem_singleton] at h2
              subst h2
              unfold JobMatches at hjm0
              rw [hfj] at hjm0
              cases hqw : hq.want with
              | undo _ => rw [hqw] at hjm0; exact False.elim hjm0.2.2.2.2
              | act today' a' =>
                rw [hqw] at hjm0
                obtain ⟨_, _, hsf⟩ := hjm0.2.2.2.2
                have hfol := follow_preserves_storedFor (parse := parse) (path := path) (h := h) (h' := h')
                  (hq := hq) (req := req) (x := w) (os := some st) hw_hd
                  (by rw [← hr_eq]; exact h'writes) (hr.hasked_wr hq hq_asked) hsf
                have hfol1 : StoredFor parse h' hq ((some st).bind (fun st => follow parse path st r)) := by
                  rw [hr_eq]; exact hfol.1
                refine ⟨hq, by rw [h'asked]; exact hq_asked, hjm0.1.symm, by simp [hqw, Want.isAct], ?_, hfol1, fun o ho huo => ?_⟩
                · dsimp only
                  rw [hjm0.1]
                  exact lookup_of_mem_nodup hres_nd' (by rw [hres_writes]; exact List.mem_append_right _ List.mem_cons_self)
                · rw [h'asked] at ho
                  dsimp only at huo
                  rw [hjm0.1] at huo
                  have hnot_eq : o ≠ hq := fun heq => by rw [heq, hqw] at huo; cases huo
                  have hres_or : o ∈ h.waiting ∨ ∃ v, (o.id, v) ∈ h.results := by
                    by_cases hall : h.results.all (fun p => p.1 != o.id) = true
                    · exact Or.inl (List.mem_filter.2 ⟨ho, hall⟩)
                    · right
                      have hne := Bool.eq_false_iff.2 hall
                      rw [List.all_eq_false] at hne
                      obtain ⟨p, hp_mem, hp_eq⟩ := hne
                      have hp1 : p.1 = o.id := by simpa using hp_eq
                      cases p with | mk p1 p2 => dsimp only at hp1; subst hp1; exact ⟨p2, hp_mem⟩
                  rcases hres_or with hw' | ⟨v, hv⟩
                  · rw [hhw] at hw'
                    rcases List.mem_cons.1 hw' with rfl | hwr
                    · exact False.elim (hnot_eq rfl)
                    · left; rw [hfinal_wait]
                      exact List.mem_filter.2 ⟨hwr, by simp [dropPred, huo, Want.isAct]⟩
                  · cases v with
                    | none => right; rw [hres_writes]; exact List.mem_append_left _ hv
                    | some rc' =>
                      exfalso
                      obtain ⟨rc0, hrc0⟩ := hr.hundo_ok_after o ho hq.id rc' huo hv
                      have hall := (List.mem_filter.1 hq_wait).2
                      have := List.all_eq_true.1 hall (hq.id, some rc0) hrc0
                      simp at this
        · rw [h'asked] at hqa
          have hmem := mem_of_lookup_eq_some hlk
          rw [hres_writes] at hmem
          rcases List.mem_append.1 hmem with h1 | h2
          · have hlk_old : h.results.lookup q.id = some (some rc) := lookup_of_mem_nodup hr.hres_nd h1
            have hall_old : ∀ o ∈ h.asked, o.want = .undo q.id → o ∈ h.waiting ∨ (o.id, none) ∈ h.results := by
              intro o ho huo
              rcases hall o (by rw [h'asked]; exact ho) huo with hw' | hres
              · rw [hfinal_wait] at hw'
                exact Or.inl (hrest_wait o (List.mem_filter.1 hw').1)
              · rw [hres_writes] at hres
                rcases List.mem_append.1 hres with h1' | h2'
                · exact Or.inr h1'
                · rcases List.mem_cons.1 h2' with heq | h3'
                  · have := (Prod.mk.inj heq).2; cases this
                  · obtain ⟨o0, ho0, ho0eq⟩ := List.mem_map.1 h3'
                    have := (List.mem_filter.1 ho0).2
                    have hoid : o0.id = o.id := (Prod.mk.inj ho0eq).1
                    have hoeq : o0 = o := asked_id_eq hr.hasked_pw (hrest_asked o0 (List.mem_filter.1 ho0).1) ho hoid
                    rw [hoeq] at this; simp [dropPred, huo, Want.isAct] at this
            obtain ⟨x0, hx0_mem, hx0_id, hx0_rc⟩ := hr.hdone.2.2 q hqa hact rc hlk_old hall_old
            have hnot_undo : first.job ≠ .undo x0.id := by
              intro hfu
              have hqw_u : hq.want = .undo q.id := by
                unfold JobMatches at hjm0
                rw [hfu] at hjm0
                cases hqw : hq.want with
                | act _ _ => rw [hqw] at hjm0; exact False.elim hjm0.2.2.2.2
                | undo id' => rw [hqw] at hjm0; rw [← hjm0.2.2.2.2, hx0_id]
              rcases hall hq (by rw [h'asked]; exact hq_asked) hqw_u with hw' | hres
              · rw [hfinal_wait] at hw'
                have hqr : hq ∈ hrest := (List.mem_filter.1 hw').1
                rw [hhw, List.map_cons, List.nodup_cons] at hwait_nd
                exact hwait_nd.1 (List.mem_map.2 ⟨hq, hqr, rfl⟩)
              · have h1 := lookup_of_mem_nodup hres_nd' hres
                have h2 := lookup_of_mem_nodup hres_nd' (by rw [hres_writes]; exact List.mem_append_right _ List.mem_cons_self)
                rw [h1] at h2; cases h2
            refine ⟨{ x0 with stored := x0.stored.bind (fun st => follow parse path st r) }, ?_, hx0_id, hx0_rc⟩
            exact List.mem_map.2 ⟨x0, List.mem_append_left _ (List.mem_filter.2 ⟨hx0_mem, by simp [hnot_undo]⟩), rfl⟩
          · rcases List.mem_cons.1 h2 with heq | h3
            · have hqid : q.id = hq.id := (Prod.mk.inj heq).1
              have hrc_eq : some rc = some w.receipt := (Prod.mk.inj heq).2
              have hq_eq : q = hq := asked_id_eq hr.hasked_pw hqa hq_asked hqid
              subst hq_eq
              cases hrc_eq
              cases hfj : first.job with
              | undo _ =>
                unfold JobMatches at hjm0
                rw [hfj] at hjm0
                cases hqw : q.want with
                | act _ _ => rw [hqw] at hjm0; exact False.elim hjm0.2.2.2.2
                | undo _ => rw [hqw] at hact; simp [Want.isAct] at hact
              | act st today a =>
                refine ⟨⟨first.id, w.receipt, follow parse path st r⟩, ?_, hjm0.1, rfl⟩
                exact List.mem_map.2 ⟨⟨first.id, w.receipt, some st⟩, List.mem_append_right _ List.mem_cons_self, rfl⟩
            · obtain ⟨o0, _, ho0eq⟩ := List.mem_map.1 h3
              have := (Prod.mk.inj ho0eq).2; cases this }

theorem rel_step_write {parse : Parser} {s : Session} {h : History} (hr : Rel parse s h) :
    Rel parse (step {} parse s .write) (History.next parse h .write) := by
  cases hp : h.path with
  | none =>
    have hsp : s.path = none := by rw [hr.hpath, hp]
    simp [step, History.next, hp, hsp]; exact hr
  | some path =>
    have hsp : s.path = some path := by rw [hr.hpath, hp]
    simp only [step, History.next, hp, hsp]
    cases hsq : s.queue with
    | nil =>
      have hhw : h.waiting = [] := by
        have := hr.hqueue_len; rw [hsq] at this
        cases hw : h.waiting with
        | nil => rfl
        | cons _ _ => rw [hw] at this; simp at this
      rw [hhw]; exact hr
    | cons first rest =>
      cases hhw : h.waiting with
      | nil =>
        have := hr.hqueue_len; rw [hsq, hhw] at this; simp at this
      | cons hq hrest =>
        dsimp only
        have hrt := request_matches_turn (path := path) hr hsq hhw
        cases hreq : s.request first.job with
        | none =>
          have hturn := hrt.2.2 hreq
          rw [hturn]
          dsimp only [Option.map_none]
          have htr : (none : Option Result).isSome = h.tries hq := by
            have := hrt.1; rw [hreq] at this; exact this
          by_cases hhd : s.held = s.disk
          · have hsh : h.shown = h.disk := by rw [← hr.hheld, hhd, hr.hdisk]
            have hlook : h.look = h := by unfold History.look; rw [ite_eq_left hsh]
            rw [hlook]
            have hfin := rel_step_finish_fail_same hr hp hsq hhw rfl none htr rfl rfl rfl
            have heq : finish {} parse path s first rest s.disk none =
                { finish {} parse path s first rest s.held none with disk := s.disk } := by
              rw [hhd]; unfold finish; simp [stopped]
            rw [heq]; exact hfin
          · have hsh : h.shown ≠ h.disk := by intro heq; apply hhd; rw [hr.hheld, heq, ← hr.hdisk]
            have hlook : h.look = h.notice := by unfold History.look; rw [ite_eq_right hsh]
            rw [hlook]
            rw [finish_eq_after_noticed (parse := parse) (path := path) (s := s) (first := first)
              (rest := rest) (attempt := none) hsp hhd rfl]
            have hr' := rel_step_noticed hr
            have hnot_eq : History.next parse h .noticed = h.notice := by simp [History.next, hp]
            rw [hnot_eq] at hr'
            have hp' : h.notice.path = some path := hp
            have hsq' : (step {} parse s .noticed).queue = first :: rest := by simp [step, hsp, hsq]
            have hhw' : h.notice.waiting = hq :: hrest := hhw
            have hheld' : (step {} parse s .noticed).held = s.disk := by simp [step, hsp]
            have hdisk' : (step {} parse s .noticed).disk = s.disk := by simp [step, hsp]
            have htr' : (none : Option Result).isSome = h.notice.tries hq := htr
            have hfin := rel_step_finish_fail_same hr' hp' hsq' hhw' rfl none htr' rfl rfl rfl
            have heq : finish {} parse path (step {} parse s .noticed) first rest s.disk none =
                { finish {} parse path (step {} parse s .noticed) first rest (step {} parse s .noticed).held none with
                  disk := (step {} parse s .noticed).disk } := by
              rw [hheld', hdisk']; unfold finish; simp [stopped]
            rw [heq]; exact hfin
        | some req =>
          have hturn := hrt.2.1 req hreq
          dsimp only [Option.map_some]
          have htr : (some (run parse path s.disk req)).isSome = h.tries hq := by
            have := hrt.1; rw [hreq] at this; exact this
          cases hv : (run parse path s.disk req).verdict with
          | written w =>
            have hnf : newFile (run parse path s.disk req) = some ((run parse path s.disk req).file, w.receipt) := by
              unfold newFile; rw [hv]
            rw [← hturn, hnf]
            by_cases hhd : s.held = s.disk
            · have hsh : h.shown = h.disk := by rw [← hr.hheld, hhd, hr.hdisk]
              have hlook : h.look = h := by unfold History.look; rw [ite_eq_left hsh]
              rw [hlook]
              exact rel_step_finish_write_same hr hp hhd hsq hhw hreq hv
            · have hsh : h.shown ≠ h.disk := by intro heq; apply hhd; rw [hr.hheld, heq, ← hr.hdisk]
              have hlook : h.look = h.notice := by unfold History.look; rw [ite_eq_right hsh]
              rw [hlook]
              have hbase := (unchanged_unless_written_proof parse path s.disk req).1
              rw [finish_eq_after_noticed (parse := parse) (path := path) (s := s) (first := first)
                (rest := rest) (attempt := some (run parse path s.disk req)) hsp hhd (by simp [hbase])]
              have hr' := rel_step_noticed hr
              have hnot_eq : History.next parse h .noticed = h.notice := by simp [History.next, hp]
              rw [hnot_eq] at hr'
              have hp' : h.notice.path = some path := hp
              have hheld' : (step {} parse s .noticed).held = (step {} parse s .noticed).disk := by simp [step, hsp]
              have hdisk' : (step {} parse s .noticed).disk = s.disk := by simp [step, hsp]
              have hsq' : (step {} parse s .noticed).queue = first :: rest := by simp [step, hsp, hsq]
              have hhw' : h.notice.waiting = hq :: hrest := hhw
              have hreq' : (step {} parse s .noticed).request first.job = some req := by
                unfold Session.request at hreq ⊢
                cases hfj : first.job <;> (rw [hfj] at hreq; simpa [step, hsp] using hreq)
              have hv' : (run parse path (step {} parse s .noticed).disk req).verdict = .written w := by
                rw [hdisk']; exact hv
              have hres := rel_step_finish_write_same hr' hp' hheld' hsq' hhw' hreq' hv'
              simpa [hdisk'] using hres
          | refused why =>
            have hnf : newFile (run parse path s.disk req) = none := by unfold newFile; rw [hv]
            rw [← hturn, hnf]
            have hbase := (unchanged_unless_written_proof parse path s.disk req).1
            have hfile := (unchanged_unless_written_proof parse path s.disk req).2 (by rw [hv]; rfl)
            have hnotw : (run parse path s.disk req).verdict.isWritten = false := by rw [hv]; rfl
            by_cases hhd : s.held = s.disk
            · have hsh : h.shown = h.disk := by rw [← hr.hheld, hhd, hr.hdisk]
              have hlook : h.look = h := by unfold History.look; rw [ite_eq_left hsh]
              rw [hlook]
              have hfin := rel_step_finish_fail_same hr hp hsq hhw rfl (some (run parse path s.disk req))
                htr (by simp [hbase, hhd]) (by simp [hfile, hhd]) (by simp [hnotw])
              have heq : finish {} parse path s first rest s.disk (some (run parse path s.disk req)) =
                  { finish {} parse path s first rest s.held (some (run parse path s.disk req)) with disk := s.disk } := by
                rw [hhd]; unfold finish; simp [hfile]
              rw [heq]; exact hfin
            · have hsh : h.shown ≠ h.disk := by intro heq; apply hhd; rw [hr.hheld, heq, ← hr.hdisk]
              have hlook : h.look = h.notice := by unfold History.look; rw [ite_eq_right hsh]
              rw [hlook]
              rw [finish_eq_after_noticed (parse := parse) (path := path) (s := s) (first := first)
                (rest := rest) (attempt := some (run parse path s.disk req)) hsp hhd (by simp [hbase])]
              have hr' := rel_step_noticed hr
              have hnot_eq : History.next parse h .noticed = h.notice := by simp [History.next, hp]
              rw [hnot_eq] at hr'
              have hp' : h.notice.path = some path := hp
              have hheld' : (step {} parse s .noticed).held = s.disk := by simp [step, hsp]
              have hdisk' : (step {} parse s .noticed).disk = s.disk := by simp [step, hsp]
              have hsq' : (step {} parse s .noticed).queue = first :: rest := by simp [step, hsp, hsq]
              have hhw' : h.notice.waiting = hq :: hrest := hhw
              have htr' : (some (run parse path s.disk req)).isSome = h.notice.tries hq := htr
              have hfin := rel_step_finish_fail_same hr' hp' hsq' hhw' rfl (some (run parse path s.disk req))
                htr' (by simp [hbase, hheld']) (by simp [hfile, hheld']) (by simp [hnotw])
              have heq : finish {} parse path (step {} parse s .noticed) first rest s.disk (some (run parse path s.disk req)) =
                  { finish {} parse path (step {} parse s .noticed) first rest (step {} parse s .noticed).held (some (run parse path s.disk req)) with
                    disk := (step {} parse s .noticed).disk } := by
                rw [hheld', hdisk']; unfold finish; simp [hfile]
              rw [heq]; exact hfin
          | aborted why =>
            have hnf : newFile (run parse path s.disk req) = none := by unfold newFile; rw [hv]
            rw [← hturn, hnf]
            have hbase := (unchanged_unless_written_proof parse path s.disk req).1
            have hfile := (unchanged_unless_written_proof parse path s.disk req).2 (by rw [hv]; rfl)
            have hnotw : (run parse path s.disk req).verdict.isWritten = false := by rw [hv]; rfl
            by_cases hhd : s.held = s.disk
            · have hsh : h.shown = h.disk := by rw [← hr.hheld, hhd, hr.hdisk]
              have hlook : h.look = h := by unfold History.look; rw [ite_eq_left hsh]
              rw [hlook]
              have hfin := rel_step_finish_fail_same hr hp hsq hhw rfl (some (run parse path s.disk req))
                htr (by simp [hbase, hhd]) (by simp [hfile, hhd]) (by simp [hnotw])
              have heq : finish {} parse path s first rest s.disk (some (run parse path s.disk req)) =
                  { finish {} parse path s first rest s.held (some (run parse path s.disk req)) with disk := s.disk } := by
                rw [hhd]; unfold finish; simp [hfile]
              rw [heq]; exact hfin
            · have hsh : h.shown ≠ h.disk := by intro heq; apply hhd; rw [hr.hheld, heq, ← hr.hdisk]
              have hlook : h.look = h.notice := by unfold History.look; rw [ite_eq_right hsh]
              rw [hlook]
              rw [finish_eq_after_noticed (parse := parse) (path := path) (s := s) (first := first)
                (rest := rest) (attempt := some (run parse path s.disk req)) hsp hhd (by simp [hbase])]
              have hr' := rel_step_noticed hr
              have hnot_eq : History.next parse h .noticed = h.notice := by simp [History.next, hp]
              rw [hnot_eq] at hr'
              have hp' : h.notice.path = some path := hp
              have hheld' : (step {} parse s .noticed).held = s.disk := by simp [step, hsp]
              have hdisk' : (step {} parse s .noticed).disk = s.disk := by simp [step, hsp]
              have hsq' : (step {} parse s .noticed).queue = first :: rest := by simp [step, hsp, hsq]
              have hhw' : h.notice.waiting = hq :: hrest := hhw
              have htr' : (some (run parse path s.disk req)).isSome = h.notice.tries hq := htr
              have hfin := rel_step_finish_fail_same hr' hp' hsq' hhw' rfl (some (run parse path s.disk req))
                htr' (by simp [hbase, hheld']) (by simp [hfile, hheld']) (by simp [hnotw])
              have heq : finish {} parse path (step {} parse s .noticed) first rest s.disk (some (run parse path s.disk req)) =
                  { finish {} parse path (step {} parse s .noticed) first rest (step {} parse s .noticed).held (some (run parse path s.disk req)) with
                    disk := (step {} parse s .noticed).disk } := by
                rw [hheld', hdisk']; unfold finish; simp [hfile]
              rw [heq]; exact hfin

theorem rel_step_writeError {parse : Parser} {s : Session} {h : History} (hr : Rel parse s h) :
    Rel parse (step {} parse s .writeError) (History.next parse h .writeError) := by
  cases hp : h.path with
  | none =>
    have hsp : s.path = none := by rw [hr.hpath, hp]
    simp [step, History.next, hp, hsp]; exact hr
  | some path =>
    have hsp : s.path = some path := by rw [hr.hpath, hp]
    simp only [step, History.next, hp, hsp]
    cases hsq : s.queue with
    | nil =>
      have hhw : h.waiting = [] := by
        have := hr.hqueue_len; rw [hsq] at this
        cases hw : h.waiting with
        | nil => rfl
        | cons _ _ => rw [hw] at this; simp at this
      rw [hhw]; exact hr
    | cons first rest =>
      cases hhw : h.waiting with
      | nil =>
        have := hr.hqueue_len; rw [hsq, hhw] at this; simp at this
      | cons hq hrest =>
        dsimp only
        have hrt := request_matches_turn (path := path) hr hsq hhw
        let att := (s.request first.job).map (fun _ => stopped s.disk .unsafeEdit)
        change Rel parse (finish {} parse path s first rest s.disk att) (h.look.fails hq)
        have htr : att.isSome = h.tries hq := by simp [att, hrt.1]
        have hbase : (att.getD (stopped s.disk .notFound)).base = s.disk := by
          dsimp only [att]; cases s.request first.job <;> rfl
        have hfile : (att.getD (stopped s.disk .notFound)).file = s.disk := by
          dsimp only [att]; cases s.request first.job <;> rfl
        have hnotw : (att.getD (stopped s.disk .notFound)).verdict.isWritten = false := by
          dsimp only [att]; cases s.request first.job <;> rfl
        by_cases hhd : s.held = s.disk
        · have hsh : h.shown = h.disk := by rw [← hr.hheld, hhd, hr.hdisk]
          have hlook : h.look = h := by unfold History.look; rw [ite_eq_left hsh]
          rw [hlook]
          have hfin := rel_step_finish_fail_same hr hp hsq hhw rfl att htr
            (by rw [hhd]; exact hbase) (by rw [hhd]; exact hfile) (by rw [hhd]; exact hnotw)
          have heq : finish {} parse path s first rest s.disk att =
              { finish {} parse path s first rest s.held att with disk := s.disk } := by
            rw [hhd]; unfold finish; simp [hfile]
          rw [heq]; exact hfin
        · have hsh : h.shown ≠ h.disk := by intro heq; apply hhd; rw [hr.hheld, heq, ← hr.hdisk]
          have hlook : h.look = h.notice := by unfold History.look; rw [ite_eq_right hsh]
          rw [hlook]
          rw [finish_eq_after_noticed (parse := parse) (path := path) (s := s) (first := first)
            (rest := rest) (attempt := att) hsp hhd hbase]
          have hr' := rel_step_noticed hr
          have hnot_eq : History.next parse h .noticed = h.notice := by simp [History.next, hp]
          rw [hnot_eq] at hr'
          have hp' : h.notice.path = some path := hp
          have hheld' : (step {} parse s .noticed).held = s.disk := by simp [step, hsp]
          have hdisk' : (step {} parse s .noticed).disk = s.disk := by simp [step, hsp]
          have hsq' : (step {} parse s .noticed).queue = first :: rest := by simp [step, hsp, hsq]
          have hhw' : h.notice.waiting = hq :: hrest := hhw
          have hfin := rel_step_finish_fail_same hr' hp' hsq' hhw' rfl att htr
            (by rw [hheld']; exact hbase) (by rw [hheld']; exact hfile) (by rw [hheld']; exact hnotw)
          have heq : finish {} parse path (step {} parse s .noticed) first rest s.disk att =
              { finish {} parse path (step {} parse s .noticed) first rest (step {} parse s .noticed).held att with
                disk := (step {} parse s .noticed).disk } := by
            rw [hheld', hdisk']; unfold finish; simp [hfile]
          rw [heq]; exact hfin

theorem rel_step_readError {parse : Parser} {s : Session} {h : History} (hr : Rel parse s h) :
    Rel parse (step {} parse s .readError) (History.next parse h .readError) := by
  cases hp : h.path with
  | none =>
    have hsp : s.path = none := by rw [hr.hpath, hp]
    simp [step, History.next, hp, hsp]; exact hr
  | some path =>
    have hsp : s.path = some path := by rw [hr.hpath, hp]
    simp only [step, History.next, hp, hsp]
    cases hsq : s.queue with
    | nil =>
      have hhw : h.waiting = [] := by
        have := hr.hqueue_len; rw [hsq] at this
        cases hw : h.waiting with
        | nil => rfl
        | cons _ _ => rw [hw] at this; simp at this
      rw [hhw]; exact hr
    | cons first rest =>
      cases hhw : h.waiting with
      | nil =>
        have := hr.hqueue_len; rw [hsq, hhw] at this; simp at this
      | cons hq hrest =>
        have hrt := request_matches_turn (path := path) hr hsq hhw
        let att := (s.request first.job).map (fun _ => stopped s.held .notFound)
        have htr : att.isSome = h.tries hq := by simp [att, hrt.1]
        have hbase : (att.getD (stopped s.held .notFound)).base = s.held := by
          dsimp only [att]; cases s.request first.job <;> rfl
        have hfile : (att.getD (stopped s.held .notFound)).file = s.held := by
          dsimp only [att]; cases s.request first.job <;> rfl
        have hnotw : (att.getD (stopped s.held .notFound)).verdict.isWritten = false := by
          dsimp only [att]; cases s.request first.job <;> rfl
        exact rel_step_finish_fail_same hr hp hsq hhw rfl att htr hbase hfile hnotw

theorem rel_step {parse : Parser} {s : Session} {h : History} (hr : Rel parse s h) (e : Event) :
    Rel parse (step {} parse s e) (History.next parse h e) := by
  cases e with
  | click offset a => exact rel_step_click hr offset a
  | undo id => exact rel_step_undo hr id
  | date today => exact rel_step_date hr today
  | outside file => exact rel_step_outside hr file
  | noticed => exact rel_step_noticed hr
  | renamed to left => exact rel_step_renamed hr to left
  | deleted left => exact rel_step_deleted hr left
  | write => exact rel_step_write hr
  | writeError => exact rel_step_writeError hr
  | readError => exact rel_step_readError hr
  | elsewhere op => exact rel_step_elsewhere hr op
  | countedElsewhere => exact rel_step_countedElsewhere hr

theorem rel_foldl (parse : Parser) (path : Nat) (file : Bytes) (start : State) (events : List Event)
    (hstart : StartsFrom parse path file start) :
    Rel parse (session parse path file start events) (history parse path file start events) := by
  unfold session sessionWith history
  have haux : ∀ (es : List Event) (s : Session) (h : History),
      Rel parse s h → Rel parse (es.foldl (step {} parse) s) (es.foldl (History.next parse) h) := by
    intro es
    induction es with
    | nil => intro s h hr; exact hr
    | cons e rest ih => intro s h hr; exact ih _ _ (rel_step hr e)
  exact haux events _ _ (rel_init parse path file start hstart)

theorem does_exactly_what_was_clicked_proof : DoesExactlyWhatWasClicked session := by
  intro parse path file start events hstart
  have hr := rel_foldl parse path file start events hstart
  exact ⟨hr.hpath, hr.hdisk, hr.hsaves, hr.htold⟩

theorem shows_the_file_and_what_waits_proof : ShowsTheFileAndWhatWaits session := by
  intro parse path file start events hstart
  exact (rel_foldl parse path file start events hstart).hagenda

end AnthologyWriteback
