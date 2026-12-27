import AnthologyWriteback.SessionFinalProofs

namespace AnthologyWriteback

open Anthology AnthologyAgenda
open AnthologyParse (Span)

theorem request_matches_turn {parse : Parser} {path : Nat} {s : Session} {h : History}
    (hr : Rel parse s h)
    {first : Queued} {rest : List Queued} {hq : Asked} {hrest : List Asked}
    (hsq : s.queue = first :: rest) (hhw : h.waiting = hq :: hrest) :
    (s.request first.job).isSome = h.tries hq ∧
    (∀ req, s.request first.job = some req →
      newFile (run parse path s.disk req) = h.turn parse path hq) ∧
    (s.request first.job = none → h.turn parse path hq = none) := by
  have hjm : JobMatches parse h first hq := by
    have := hr.hqueue_zip (first, hq) (by rw [hsq, hhw]; exact List.mem_cons_self)
    exact this
  have hq_wait : hq ∈ h.waiting := by rw [hhw]; exact List.mem_cons_self
  have hq_asked : hq ∈ h.asked := (List.mem_filter.1 hq_wait).1
  unfold JobMatches at hjm
  cases hfj : first.job with
  | act st today a =>
    rw [hfj] at hjm
    cases hqw : hq.want with
    | undo _ => rw [hqw] at hjm; exact False.elim hjm.2.2.2.2
    | act today' a' =>
      rw [hqw] at hjm
      obtain ⟨ht_eq, ha_eq, hsf⟩ := hjm.2.2.2.2
      subst ht_eq; subst ha_eq
      refine ⟨by simp [Session.request, History.tries, hqw], fun req hreq => ?_, fun hnone => by simp [Session.request] at hnone⟩
      simp only [Session.request, Option.some.injEq] at hreq
      subst hreq
      rw [hr.hdisk]
      unfold History.turn
      rw [hqw]
      have hwh := hsf.2 h.disk
      have hcar := run_carries_out_the_request parse path h.disk
      cases hu : isUtf8 h.disk with
      | false =>
        rw [hcar.1 hu]; dsimp only [newFile]
        cases htol : (h.whereIs parse hq h.disk).map (tasksOnLine parse path h.disk) with
        | none => rfl
        | some es =>
          cases es with
          | nil => rfl
          | cons e rest' =>
            cases rest' with
            | nil => dsimp only; rw [hcar.1 hu]
            | cons _ _ => rfl
      | true =>
        cases hloc : locate h.disk (entriesOf parse path (bodyOf h.disk)) st with
        | found e =>
          have hloc_iff := locate_eq_found_iff_tasksOnLine (parse := parse) (path := path) (now := h.disk) (e := e) hsf.1
          rw [← hwh] at hloc_iff
          have htol : (h.whereIs parse hq h.disk).map (tasksOnLine parse path h.disk) = some [e] :=
            hloc_iff.1 hloc
          rw [htol]
          have he_mem : e ∈ entriesOf parse path (bodyOf h.disk) := locate_mem hloc
          have he_line : IsLineAt (bodyOf h.disk) e.offset e.line := entry_line he_mem
          have hv' : ValidStored ⟨⟨h.disk, linesOf (bodyOf h.disk)⟩, e.offset, e.line⟩ := ⟨rfl, he_line⟩
          have hloc' : locate h.disk (entriesOf parse path (bodyOf h.disk))
              ⟨⟨h.disk, linesOf (bodyOf h.disk)⟩, e.offset, e.line⟩ = .found e := by
            rw [locate_eq_found_iff_tasksOnLine hv']
            have htol_m : ∃ m, h.whereIs parse hq h.disk = some m ∧ tasksOnLine parse path h.disk m = [e] := by
              cases h1 : h.whereIs parse hq h.disk with
              | none => rw [h1] at htol; cases htol
              | some m => rw [h1] at htol; simp only [Option.map_some, Option.some.injEq] at htol; exact ⟨m, rfl, htol⟩
            obtain ⟨m, _, htm⟩ := htol_m
            have hln_e : lineNumber h.disk e.offset = m := by
              have : e ∈ tasksOnLine parse path h.disk m := by rw [htm]; simp
              exact beq_iff_eq.1 (List.mem_filter.1 this).2
            simp [acrossOutsideEdits, hln_e, htm]
          have hrun_eq : run parse path h.disk (.act st today a) =
              run parse path h.disk (.act ⟨⟨h.disk, linesOf (bodyOf h.disk)⟩, e.offset, e.line⟩ today a) := by
            simp only [run, runWith, hu, ↓reduceIte, actWith, hloc, hloc']
          rw [hrun_eq]
        | notFound =>
          have hnot_one : ∀ e, (h.whereIs parse hq h.disk).map (tasksOnLine parse path h.disk) ≠ some [e] := by
            intro e heq
            have hloc_iff := locate_eq_found_iff_tasksOnLine (parse := parse) (path := path) (now := h.disk) (e := e) hsf.1
            rw [← hwh] at hloc_iff
            have := hloc_iff.2 heq; rw [hloc] at this; cases this
          rw [(hcar.2.1 hu st today a).1 hloc, newFile]
          cases htol : (h.whereIs parse hq h.disk).map (tasksOnLine parse path h.disk) with
          | none => rfl
          | some es =>
            cases es with
            | nil => rfl
            | cons e rest' =>
              cases rest' with
              | nil => exact absurd htol (hnot_one e)
              | cons _ _ => rfl
        | ambiguous =>
          have hnot_one : ∀ e, (h.whereIs parse hq h.disk).map (tasksOnLine parse path h.disk) ≠ some [e] := by
            intro e heq
            have hloc_iff := locate_eq_found_iff_tasksOnLine (parse := parse) (path := path) (now := h.disk) (e := e) hsf.1
            rw [← hwh] at hloc_iff
            have := hloc_iff.2 heq; rw [hloc] at this; cases this
          rw [(hcar.2.1 hu st today a).2.1 hloc, newFile]
          cases htol : (h.whereIs parse hq h.disk).map (tasksOnLine parse path h.disk) with
          | none => rfl
          | some es =>
            cases es with
            | nil => rfl
            | cons e rest' =>
              cases rest' with
              | nil => exact absurd htol (hnot_one e)
              | cons _ _ => rfl
  | undo id =>
    rw [hfj] at hjm
    cases hqw : hq.want with
    | act _ _ => rw [hqw] at hjm; exact False.elim hjm.2.2.2.2
    | undo id' =>
      rw [hqw] at hjm
      have hid_eq : id = id' := hjm.2.2.2.2
      subst hid_eq
      obtain ⟨q0, hq0_asked, hq0_id, hq0_act, _⟩ := hr.hundo_after hq hq_asked id hqw
      have hother_undos : ∀ o ∈ h.asked, o.want = .undo id → o ∈ h.waiting ∨ (o.id, none) ∈ h.results := by
        intro o ho how
        rcases Nat.lt_trichotomy o.id hq.id with hlt | heq | hgt
        · exact Or.inr (hr.hundo_live o ho hq hq_asked id how hqw hlt)
        · left; rw [asked_id_eq hr.hasked_pw ho hq_asked heq]; exact hq_wait
        · exfalso
          have hfail := hr.hundo_live hq hq_asked o ho id hqw how hgt
          have hall := (List.mem_filter.1 hq_wait).2
          have := List.all_eq_true.1 hall (hq.id, none) hfail
          simp at this
      cases hfd : s.done.find? (fun x => x.id == id) with
      | some x =>
        have hxm : x ∈ s.done := List.mem_of_find?_eq_some hfd
        have hxid : x.id = id := beq_iff_eq.1 (by simpa using List.find?_some hfd)
        obtain ⟨q1, _, hq1_id, _, hlk, _, _⟩ := hr.hdone.2.1 x hxm
        rw [hxid] at hlk
        have hmem_res : (id, some x.receipt) ∈ h.results := mem_of_lookup_eq_some hlk
        have htries : h.tries hq = true := by
          unfold History.tries; rw [hqw]
          rw [List.any_eq_true]
          exact ⟨(id, some x.receipt), hmem_res, by simp⟩
        refine ⟨by simp [Session.request, hfd, htries], fun req hreq => ?_, fun hnone => by simp [Session.request, hfd] at hnone⟩
        simp only [Session.request, hfd, Option.map_some, Option.some.injEq] at hreq
        subst hreq
        rw [hr.hdisk]
        unfold History.turn
        rw [hqw]
        dsimp only
        rw [hlk]
      | none =>
        have hlk_not_some : ∀ rc, h.results.lookup id ≠ some (some rc) := by
          intro rc hlk
          rw [← hq0_id] at hlk
          obtain ⟨x, hx, hxid, _⟩ := hr.hdone.2.2 q0 hq0_asked hq0_act rc hlk (by
            rw [hq0_id]; exact hother_undos)
          have := List.find?_eq_none.1 hfd x hx
          rw [hxid, hq0_id] at this; simp at this
        have htries : h.tries hq = false := by
          unfold History.tries; rw [hqw]
          cases ha : h.results.any (fun x => x.1 == id && x.2.isSome) with
          | false => exact ha
          | true =>
            exfalso
            rw [List.any_eq_true] at ha
            obtain ⟨y, hy, hyp⟩ := ha
            simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hyp
            obtain ⟨hy1, rc, hy2⟩ := hyp
            have hye : y = (id, some rc) := Prod.ext hy1 hy2
            rw [hye] at hy
            exact hlk_not_some rc (lookup_of_mem_nodup hr.hres_nd hy)
        refine ⟨by simp [Session.request, hfd, htries], fun req hreq => by simp [Session.request, hfd] at hreq, fun _ => ?_⟩
        unfold History.turn
        rw [hqw]
        dsimp only
        cases hlk : h.results.lookup id with
        | none => rfl
        | some o =>
          cases o with
          | none => rfl
          | some rc => exact absurd hlk (hlk_not_some rc)

theorem rel_step_finish_fail_same {parse : Parser} {path : Nat} {s : Session} {h : History}
    (hr : Rel parse s h) (hp : h.path = some path)
    {first : Queued} {rest : List Queued} {hq : Asked} {hrest : List Asked}
    (hsq : s.queue = first :: rest) (hhw : h.waiting = hq :: hrest)
    {seen : Bytes} (hseen : seen = s.held)
    (attempt : Option Result) (hatt_tries : attempt.isSome = h.tries hq)
    (hr_base : (attempt.getD (stopped seen .notFound)).base = seen)
    (hr_file : (attempt.getD (stopped seen .notFound)).file = seen)
    (hr_not : (attempt.getD (stopped seen .notFound)).verdict.isWritten = false) :
    Rel parse { finish {} parse path s first rest seen attempt with disk := s.disk }
      (h.fails hq) := by
  subst hseen
  let r := attempt.getD (stopped s.held .notFound)
  let kept := if attempt.isSome then keep parse path first r else some
  let dropped := (rest.filter (fun q => (kept q).isNone)).map (fun q => Op.resolve q.id .fail)
  have hjm0 : JobMatches parse h first hq := hr.hqueue_zip (first, hq) (by rw [hsq, hhw]; exact List.mem_cons_self)
  have hrest_len : rest.length = hrest.length := by
    have := hr.hqueue_len; rw [hsq, hhw] at this; simp at this; exact this
  have hrest_zip : ∀ z ∈ rest.zip hrest, JobMatches parse h z.1 z.2 := fun z hz =>
    hr.hqueue_zip z (by rw [hsq, hhw]; exact List.mem_cons_of_mem _ hz)
  have hq_wait : hq ∈ h.waiting := by rw [hhw]; exact List.mem_cons_self
  have hq_asked : hq ∈ h.asked := (List.mem_filter.1 hq_wait).1
  have hrest_wait : ∀ o ∈ hrest, o ∈ h.waiting := fun o ho => by rw [hhw]; exact List.mem_cons_of_mem _ ho
  have hrest_asked : ∀ o ∈ hrest, o ∈ h.asked := fun o ho => (List.mem_filter.1 (hrest_wait o ho)).1
  have hwait_nd : (h.waiting.map (·.id)).Nodup :=
    (pairwise_lt_nodup hr.hasked_pw).sublist (List.Sublist.map _ List.filter_sublist)
  have hnext_wait : (h.answer [hq] none).waiting = hrest := by
    rw [waiting_answer, hhw, List.filter_cons]
    simp only [List.all_cons, List.all_nil, Bool.and_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [List.filter_eq_self]
    intro o ho
    rw [hhw, List.map_cons, List.nodup_cons] at hwait_nd
    simp only [bne_iff_ne, ne_eq]
    intro heq
    exact hwait_nd.1 (List.mem_map.2 ⟨o, ho, heq.symm⟩)
  let dropPred : Asked → Bool := fun o =>
    o.want.isAct && h.tries hq && o.refreshes == hq.refreshes && o.line == hq.line
  have hkept_matches : ∀ z ∈ rest.zip hrest,
      (kept z.1).isNone = dropPred z.2 ∧
      (∀ q', kept z.1 = some q' → q' = z.1) := by
    intro z hz
    have hjm := hrest_zip z hz
    have hfol : ∀ st, follow parse path st r = some st := fun st =>
      by
        unfold follow
        cases hv : r.verdict with
        | aborted _ => rfl
        | refused _ => rfl
        | written _ => rw [hv] at hr_not; cases hr_not
    dsimp only [kept]
    rw [hatt_tries]
    cases ht : h.tries hq with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.isNone_some, dropPred, ht, Bool.and_false,
        Bool.false_and, true_and]
      intro q' hq'; cases hq'; rfl
    | true =>
      simp only [↓reduceIte, dropPred]
      unfold keep
      unfold JobMatches at hjm hjm0
      cases hzj : z.1.job with
      | undo id =>
        rw [hzj] at hjm
        cases hzw : z.2.want with
        | act _ _ => rw [hzw] at hjm; exact False.elim hjm.2.2.2.2
        | undo _ => simp [Want.isAct]
      | act st today a =>
        rw [hzj] at hjm
        cases hzw : z.2.want with
        | undo _ => rw [hzw] at hjm; exact False.elim hjm.2.2.2.2
        | act today' a' =>
          simp only [Want.isAct, Bool.true_and, ht]
          have hrow_iff : (first.row = z.1.row) ↔ (z.2.refreshes = hq.refreshes ∧ z.2.line = hq.line) := by
            rw [← hjm0.2.1, ← hjm0.2.2.1, ← hjm.2.1, ← hjm.2.2.1]
            cases first.row; cases z.1.row
            simp only [Row.mk.injEq]
            exact ⟨fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩⟩
          by_cases hreq : first.row = z.1.row
          · rw [ite_eq_left ⟨hr_not, hreq⟩]
            have ⟨h1, h2⟩ := hrow_iff.1 hreq
            exact ⟨by simp [h1, h2], fun _ h0 => by cases h0⟩
          · rw [ite_eq_right (fun h' => hreq h'.2), hfol st]
            simp only [Option.map_some, Option.isNone_some]
            have hnb : ((z.2.refreshes == hq.refreshes) && (z.2.line == hq.line)) = false := by
              cases hb1 : (z.2.refreshes == hq.refreshes) with
              | false => simp
              | true =>
                cases hb2 : (z.2.line == hq.line) with
                | false => simp
                | true => exact absurd (hrow_iff.2 ⟨beq_iff_eq.1 hb1, beq_iff_eq.1 hb2⟩) hreq
            refine ⟨hnb.symm, fun q' hq' => ?_⟩
            cases hq'
            cases z with | mk z1 z2 =>
            cases z1; dsimp only at hzj ⊢; rw [hzj]
  have hfilt_drop := filter_zip_of_pred (p1 := fun q => (kept q).isNone) (p2 := dropPred)
    hrest_len (fun z hz => (hkept_matches z hz).1)
  have hkept_zip := filterMap_zip_of_pred hrest_len (f := kept) (p2 := fun o => !dropPred o)
    (fun z hz => by
      have h1 := (hkept_matches z hz).1
      cases hk : kept z.1 with
      | none => rw [hk] at h1; simp only [Option.isNone_none] at h1; simp [← h1]
      | some _ => rw [hk] at h1; simp only [Option.isNone_some] at h1; simp [← h1])
  have hfinal_wait : (h.fails hq).waiting = hrest.filter (fun o => !dropPred o) := by
    unfold History.fails
    rw [waiting_answer, hnext_wait]
    refine List.filter_congr (fun o ho => ?_)
    have hnd_r : (hrest.map (·.id)).Nodup := by
      rw [hhw, List.map_cons, List.nodup_cons] at hwait_nd; exact hwait_nd.2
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
      generalize rest.filter (fun q => (kept q).isNone) = l
      induction l with
      | nil => rfl
      | cons q qs ih => simp [reported, ih]
    rw [h1]
    have h2 : ∀ (l1 : List Queued) (l2 : List Asked), l1.map (·.id) = l2.map (·.id) →
        l1.map (fun q => (q.id, false)) = l2.map (fun q => (q.id, false)) := by
      intro l1 l2 heq
      rw [show l1.map (fun q => (q.id, false)) = (l1.map (·.id)).map (fun id => (id, false)) by rw [List.map_map]; rfl,
        show l2.map (fun q => (q.id, false)) = (l2.map (·.id)).map (fun id => (id, false)) by rw [List.map_map]; rfl, heq]
    exact h2 _ _ hdrop_ids
  obtain ⟨htoday, htickets, hnext⟩ := rel_meta hr
  have hfirst_id_lt : first.id < s.agenda.nextId := by
    rw [hjm0.1, hnext]; exact hr.hasked_id hq hq_asked
  have hmax_eq : max s.agenda.nextId (first.id + 1) = s.agenda.nextId := Nat.max_eq_left hfirst_id_lt
  have hfeed_fail : feed parse path s.held first.id r = [.resolve first.id .fail] := by
    unfold feed
    rw [hr_base, ite_eq_left rfl, List.nil_append]
    cases hv : r.verdict with
    | aborted _ => rfl
    | refused _ => rfl
    | written _ => rw [hv] at hr_not; cases hr_not
  have hag_fold : (feed parse path s.held first.id r ++ dropped).foldl specStep
      { s.agenda with nextId := max s.agenda.nextId (first.id + 1) } =
      { s.agenda with
        pending := (first.id :: (rest.filter (fun q => (kept q).isNone)).map (·.id)).foldl
          dropFrom s.agenda.pending } := by
    rw [hmax_eq, hfeed_fail]
    dsimp only [dropped]
    rw [show (rest.filter (fun q => (kept q).isNone)).map (fun q => Op.resolve q.id .fail) =
        ((rest.filter (fun q => (kept q).isNone)).map (·.id)).map (fun id => Op.resolve id .fail)
      by rw [List.map_map]; rfl]
    exact foldl_resolve_fail s.agenda (first.id :: (rest.filter (fun q => (kept q).isNone)).map (·.id))
  have hfor_old := ((sameAgenda_iff s.agenda (h.agenda parse)).1 hr.hagenda).1
  have hoth_p_nil : h.others.pending.filter (fun p => p.loc.path == path) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp'; simp only [beq_iff_eq]
    intro heq; exact hr.hothers_pend_path p hp' (by rw [hp, heq])
  have hids_own : ∀ k ∈ hq.id :: (hrest.filter dropPred).map (·.id),
      ∀ p ∈ s.agenda.pending, p.id = k → p.loc.path = path := by
    intro k hk p hp' hid
    have hq_ex : ∃ q ∈ h.asked, q.id = k := by
      rcases List.mem_cons.1 hk with rfl | hk'
      · exact ⟨hq, hq_asked, rfl⟩
      · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hk'
        exact ⟨o, hrest_asked o (List.mem_filter.1 ho).1, rfl⟩
    obtain ⟨q, hqa, hqid⟩ := hq_ex
    by_cases hpp : p.loc.path = path
    · exact hpp
    · exfalso
      have hp_in : p ∈ (h.agenda parse).pending.filter (fun x => x.loc.path == p.loc.path) := by
        rw [← (hfor_old p.loc.path).2]; exact List.mem_filter.2 ⟨hp', beq_self_eq_true _⟩
      rw [history_agenda_some parse h path hp] at hp_in
      dsimp only at hp_in
      have hop_nil : (ownPend parse path h).filter (fun x => x.loc.path == p.loc.path) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; simp only [beq_iff_eq]
        rw [ownPend_all_path parse path h x hx]; exact Ne.symm hpp
      rw [List.filter_append, hop_nil, List.append_nil] at hp_in
      exact hr.hothers_pend_disj p (List.mem_filter.1 hp_in).1 q hqa (hid.trans hqid.symm)
  have hdrop_ne : ∀ (ids : List Nat) (ps : List Pending),
      (∀ k ∈ ids, ∀ p ∈ ps, p.id = k → p.loc.path = path) →
      (ids.foldl dropFrom ps).filter (fun p => p.loc.path != path) =
        ps.filter (fun p => p.loc.path != path) := by
    intro ids
    induction ids with
    | nil => intro ps _; rfl
    | cons k ks ih =>
      intro ps hids
      have h1 := dropFrom_filter_path_ne ps k path (hids k List.mem_cons_self)
      have hsub : ∀ p ∈ dropFrom ps k, p ∈ ps := by
        intro p hp'; unfold dropFrom at hp'
        cases hfd : ps.find? (fun p => p.id == k) with
        | none => rw [hfd] at hp'; exact hp'
        | some _ => rw [hfd] at hp'; exact (List.mem_filter.1 hp').1
      rw [List.foldl_cons, ih (dropFrom ps k) (fun k' hk' p hp' hid =>
        hids k' (List.mem_cons_of_mem _ hk') p (hsub p hp') hid), h1]
  have hdrop_eq : ∀ (ids : List Nat) (ps : List Pending),
      (∀ k ∈ ids, ∀ p ∈ ps, p.id = k → p.loc.path = path) →
      (ids.foldl dropFrom ps).filter (fun p => p.loc.path == path) =
        ids.foldl dropFrom (ps.filter (fun p => p.loc.path == path)) := by
    intro ids
    induction ids with
    | nil => intro ps _; rfl
    | cons k ks ih =>
      intro ps hids
      have h1 := dropFrom_filter_path_eq ps k path (hids k List.mem_cons_self)
      have hsub : ∀ p ∈ dropFrom ps k, p ∈ ps := by
        intro p hp'; unfold dropFrom at hp'
        cases hfd : ps.find? (fun p => p.id == k) with
        | none => rw [hfd] at hp'; exact hp'
        | some _ => rw [hfd] at hp'; exact (List.mem_filter.1 hp').1
      rw [List.foldl_cons, List.foldl_cons, ih (dropFrom ps k) (fun k' hk' p hp' hid =>
        hids k' (List.mem_cons_of_mem _ hk') p (hsub p hp') hid), h1]
  have hown_pend_old : s.agenda.pending.filter (fun p => p.loc.path == path) = ownPend parse path h := by
    have h1 := (hfor_old path).2
    rw [history_agenda_some parse h path hp] at h1
    dsimp only at h1
    have hself : (ownPend parse path h).filter (fun p => p.loc.path == path) = ownPend parse path h :=
      List.filter_eq_self.2 (fun p hp' => by simp only [beq_iff_eq]; exact ownPend_all_path parse path h p hp')
    rw [List.filter_append, hoth_p_nil, List.nil_append, hself] at h1
    exact h1
  have hown_pend_new : (hq.id :: (hrest.filter dropPred).map (·.id)).foldl dropFrom (ownPend parse path h) =
      ownPend parse path (h.fails hq) := by
    have hrow_of_mem : ∀ q ∈ h.asked, q.refreshes = h.refreshes →
        ∀ t, ((h.whereIs parse q h.shown).bind (fun n =>
          (tasksOf parse path h.shown).find? (fun t => lineNumber h.shown t.loc.offset == n))) = some t →
        q.line = some (lineNumber h.shown t.loc.offset) := by
      intro q hqa hqref t hbind
      rcases hr.hwhere_ref q hqa hqref with hnone | hline
      · rw [hnone] at hbind; cases hbind
      · rw [hline] at hbind
        cases hql : q.line with
        | none => rw [hql] at hbind; cases hbind
        | some n =>
          rw [hql] at hbind; simp only [Option.bind_some] at hbind
          have hln : lineNumber h.shown t.loc.offset = n := beq_iff_eq.1 (by simpa using List.find?_some hbind)
          rw [hln]
    have hpw_wait : (h.waiting.map (·.id)).Pairwise (· < ·) :=
      hr.hasked_pw.sublist (List.Sublist.map _ List.filter_sublist)
    have hhq_lt_rest : ∀ o ∈ hrest, hq.id < o.id := by
      rw [hhw, List.map_cons, List.pairwise_cons] at hpw_wait
      intro o ho; exact hpw_wait.1 o.id (List.mem_map.2 ⟨o, ho, rfl⟩)
    have hown_new_eq : ownPend parse path (h.fails hq) =
        (ownPend parse path h).filter (fun p => !(hq.id :: (hrest.filter dropPred).map (·.id)).contains p.id) := by
      unfold ownPend
      rw [hfinal_wait]
      have hsh_eq : (h.fails hq).shown = h.shown := rfl
      have href_eq : (h.fails hq).refreshes = h.refreshes := rfl
      simp only [hsh_eq, href_eq]
      rw [hhw, List.filter_cons]
      have hfilt_comm : (hrest.filter (fun o => !dropPred o)).filter (fun q => q.refreshes == h.refreshes) =
          (hrest.filter (fun q => q.refreshes == h.refreshes)).filter (fun o => !dropPred o) := by
        rw [List.filter_filter, List.filter_filter]
        exact List.filter_congr (fun q _ => Bool.and_comm _ _)
      rw [hfilt_comm]
      have haux : ∀ (l : List Asked), (∀ o ∈ l, o ∈ hrest) →
          (l.filter (fun o => !dropPred o)).filterMap (fun q => match q.want with
            | .act today a => ((h.whereIs parse q h.shown).bind (fun n =>
                (tasksOf parse path h.shown).find? (fun t => lineNumber h.shown t.loc.offset == n))).map
                (fun (t : Task) => Pending.mk q.id t.loc a today t.text)
            | .undo _ => none) =
          (l.filterMap (fun q => match q.want with
            | .act today a => ((h.whereIs parse q h.shown).bind (fun n =>
                (tasksOf parse path h.shown).find? (fun t => lineNumber h.shown t.loc.offset == n))).map
                (fun (t : Task) => Pending.mk q.id t.loc a today t.text)
            | .undo _ => none)).filter (fun p => !(hq.id :: (hrest.filter dropPred).map (·.id)).contains p.id) := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro hl
          have hxm := hl x List.mem_cons_self
          have hih := ih (fun o ho => hl o (List.mem_cons_of_mem _ ho))
          simp only [List.filter_cons]
          have hne_hq : x.id ≠ hq.id := Nat.ne_of_gt (hhq_lt_rest x hxm)
          have hmem_drop : x.id ∈ (hrest.filter dropPred).map (·.id) ↔ dropPred x = true := by
            constructor
            · intro hm
              obtain ⟨y, hy, hyid⟩ := List.mem_map.1 hm
              obtain ⟨hym, hyd⟩ := List.mem_filter.1 hy
              have hxy : y = x := asked_id_eq hr.hasked_pw (hrest_asked y hym) (hrest_asked x hxm) hyid
              rw [← hxy]; exact hyd
            · intro hd; exact List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hxm, hd⟩, rfl⟩
          cases hdx : dropPred x with
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons]
            rw [hih]
            cases hfm : (match x.want with
              | .act today a => ((h.whereIs parse x h.shown).bind (fun n =>
                  (tasksOf parse path h.shown).find? (fun (t : Task) => lineNumber h.shown t.loc.offset == n))).map
                  (fun (t : Task) => Pending.mk x.id t.loc a today t.text)
              | .undo _ => none) with
            | none => rfl
            | some p =>
              have hpid : p.id = x.id := by
                cases hxw : x.want with
                | undo _ => rw [hxw] at hfm; cases hfm
                | act today a =>
                  rw [hxw] at hfm
                  cases hb : (h.whereIs parse x h.shown).bind _ with
                  | none => rw [hb] at hfm; cases hfm
                  | some t => rw [hb] at hfm; simp only [Option.map_some, Option.some.injEq] at hfm; rw [← hfm]
              have hcnt : (hq.id :: (hrest.filter dropPred).map (·.id)).contains p.id = true := by
                rw [hpid, List.contains_eq_mem, decide_eq_true_eq]
                exact List.mem_cons_of_mem _ (hmem_drop.2 hdx)
              simp only [List.filter_cons, hcnt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          | false =>
            simp only [Bool.not_false, ↓reduceIte, List.filterMap_cons]
            cases hfm : (match x.want with
              | .act today a => ((h.whereIs parse x h.shown).bind (fun n =>
                  (tasksOf parse path h.shown).find? (fun (t : Task) => lineNumber h.shown t.loc.offset == n))).map
                  (fun (t : Task) => Pending.mk x.id t.loc a today t.text)
              | .undo _ => none) with
            | none => exact hih
            | some p =>
              have hpid : p.id = x.id := by
                cases hxw : x.want with
                | undo _ => rw [hxw] at hfm; cases hfm
                | act today a =>
                  rw [hxw] at hfm
                  cases hb : (h.whereIs parse x h.shown).bind _ with
                  | none => rw [hb] at hfm; cases hfm
                  | some t => rw [hb] at hfm; simp only [Option.map_some, Option.some.injEq] at hfm; rw [← hfm]
              have hcnt : (hq.id :: (hrest.filter dropPred).map (·.id)).contains p.id = false := by
                rw [hpid, List.contains_eq_mem, decide_eq_false_iff_not]
                intro hm
                rcases List.mem_cons.1 hm with h1 | h2
                · exact hne_hq h1
                · have := hmem_drop.1 h2; rw [hdx] at this; cases this
              rw [List.filter_cons, hcnt]
              simp only [Bool.not_false, ↓reduceIte, hih]
      have hrest_sub : ∀ o ∈ hrest.filter (fun q => q.refreshes == h.refreshes), o ∈ hrest :=
        fun o ho => (List.mem_filter.1 ho).1
      have hwhere_eq : ∀ o f, History.whereIs parse (h.fails hq) o f = History.whereIs parse h o f :=
        fun _ _ => rfl
      simp only [hwhere_eq]
      cases hqref : (hq.refreshes == h.refreshes) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact haux _ hrest_sub
      | true =>
        simp only [↓reduceIte, List.filterMap_cons]
        have haux_rest := haux _ hrest_sub
        split
        · exact haux_rest
        · rename_i p hfm
          have hpid : p.id = hq.id := by
            cases hqw : hq.want with
            | undo _ => rw [hqw] at hfm; cases hfm
            | act today a =>
              rw [hqw] at hfm
              cases hb : (h.whereIs parse hq h.shown).bind _ with
              | none => rw [hb] at hfm; cases hfm
              | some t => rw [hb] at hfm; simp only [Option.map_some, Option.some.injEq] at hfm; rw [← hfm]
          rw [List.filter_cons]
          have hcnt : (hq.id :: (hrest.filter dropPred).map (·.id)).contains p.id = true := by
            simp [hpid]
          rw [hcnt]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact haux_rest
    rw [hown_new_eq]
    have hpend_same_loc : ∀ p1 ∈ ownPend parse path h, ∀ p2 ∈ ownPend parse path h,
        p1.loc = p2.loc →
        ∃ q1 q2, q1 ∈ h.waiting ∧ q2 ∈ h.waiting ∧ q1.id = p1.id ∧ q2.id = p2.id ∧
          q1.want.isAct = true ∧ q2.want.isAct = true ∧
          q1.refreshes = h.refreshes ∧ q2.refreshes = h.refreshes ∧ q1.line = q2.line := by
      intro p1 hp1 p2 hp2 hloc
      obtain ⟨q1, hq1, hfq1⟩ := List.mem_filterMap.1 hp1
      obtain ⟨q2, hq2, hfq2⟩ := List.mem_filterMap.1 hp2
      obtain ⟨hq1w, hq1r⟩ := List.mem_filter.1 hq1
      obtain ⟨hq2w, hq2r⟩ := List.mem_filter.1 hq2
      cases hq1_w : q1.want with
      | undo _ => rw [hq1_w] at hfq1; cases hfq1
      | act td1 a1 =>
        rw [hq1_w] at hfq1
        cases hb1 : (h.whereIs parse q1 h.shown).bind _ with
        | none => rw [hb1] at hfq1; cases hfq1
        | some t1 =>
          rw [hb1] at hfq1; simp only [Option.map_some, Option.some.injEq] at hfq1
          cases hq2_w : q2.want with
          | undo _ => rw [hq2_w] at hfq2; cases hfq2
          | act td2 a2 =>
            rw [hq2_w] at hfq2
            cases hb2 : (h.whereIs parse q2 h.shown).bind _ with
            | none => rw [hb2] at hfq2; cases hfq2
            | some t2 =>
              rw [hb2] at hfq2; simp only [Option.map_some, Option.some.injEq] at hfq2
              have hln1 := hrow_of_mem q1 (List.mem_filter.1 hq1w).1 (beq_iff_eq.1 hq1r) t1 hb1
              have hln2 := hrow_of_mem q2 (List.mem_filter.1 hq2w).1 (beq_iff_eq.1 hq2r) t2 hb2
              have htloc : t1.loc = t2.loc := by rw [← hfq1, ← hfq2] at hloc; exact hloc
              refine ⟨q1, q2, hq1w, hq2w, by rw [← hfq1], by rw [← hfq2], by simp [hq1_w, Want.isAct],
                by simp [hq2_w, Want.isAct], beq_iff_eq.1 hq1r, beq_iff_eq.1 hq2r, ?_⟩
              rw [hln1, hln2, htloc]
    have hfold_drop_eq : ∀ (ks : List Nat) (ps : List Pending),
        (∀ p ∈ ps, p ∈ ownPend parse path h) →
        (∀ k ∈ ks, k ∈ hq.id :: (hrest.filter dropPred).map (·.id)) →
        (∀ k ∈ ks, ∀ p ∈ ps, p.id = k → ∀ q ∈ ps, q.loc = p.loc → k ≤ q.id →
          q.id ∈ hq.id :: (hrest.filter dropPred).map (·.id)) →
        (ks.foldl dropFrom ps).filter (fun p => !(hq.id :: (hrest.filter dropPred).map (·.id)).contains p.id) =
          ps.filter (fun p => !(hq.id :: (hrest.filter dropPred).map (·.id)).contains p.id) ∧
        (∀ k ∈ ks, ∀ p ∈ ks.foldl dropFrom ps, p.id ≠ k) := by
      intro ks
      induction ks with
      | nil => intro ps _ _ _; exact ⟨rfl, fun _ hk => by simp at hk⟩
      | cons k rest_k ih =>
        intro ps hps_sub hks_in hks_loc
        have hdrop_sub : ∀ p ∈ dropFrom ps k, p ∈ ps := by
          intro p hp'; unfold dropFrom at hp'
          cases hfd : ps.find? (fun p => p.id == k) with
          | none => rw [hfd] at hp'; exact hp'
          | some _ => rw [hfd] at hp'; exact (List.mem_filter.1 hp').1
        have hfilt1 : (dropFrom ps k).filter (fun p => !(hq.id :: (hrest.filter dropPred).map (·.id)).contains p.id) =
            ps.filter (fun p => !(hq.id :: (hrest.filter dropPred).map (·.id)).contains p.id) := by
          unfold dropFrom
          cases hfd : ps.find? (fun p => p.id == k) with
          | none => rfl
          | some p0 =>
            rw [List.filter_filter]
            refine List.filter_congr (fun q hqm => ?_)
            cases hc : (hq.id :: (hrest.filter dropPred).map (·.id)).contains q.id with
            | true => simp
            | false =>
              simp only [Bool.not_false]
              by_cases hloc : q.loc = p0.loc
              · by_cases hle : k ≤ q.id
                · exfalso
                  have hqin := hks_loc k List.mem_cons_self p0 (List.mem_of_find?_eq_some hfd)
                    (beq_iff_eq.1 (by simpa using List.find?_some hfd)) q hqm hloc hle
                  rw [List.contains_eq_mem, decide_eq_false_iff_not] at hc
                  exact hc hqin
                · simp [hloc, hle]
              · simp [hloc]
        have hnot_k : ∀ p ∈ dropFrom ps k, p.id ≠ k := by
          intro p hp' heq
          unfold dropFrom at hp'
          cases hfd : ps.find? (fun p => p.id == k) with
          | none => rw [hfd] at hp'; have := List.find?_eq_none.1 hfd p hp'; simp [heq] at this
          | some p0 =>
            rw [hfd] at hp'
            obtain ⟨hpm, hpred⟩ := List.mem_filter.1 hp'
            have hnd_op : (ownPend parse path h |>.map (·.id)).Nodup := by
              rw [← hown_pend_old]
              exact (agenda_pending_nodup hr).sublist (List.Sublist.map _ List.filter_sublist)
            have hpeq : p = p0 := nodup_id_eq hnd_op (hps_sub p hpm) (hps_sub p0 (List.mem_of_find?_eq_some hfd))
              (heq.trans (beq_iff_eq.1 (by simpa using List.find?_some hfd)).symm)
            subst hpeq; simp [heq] at hpred
        have hih := ih (dropFrom ps k) (fun p hp' => hps_sub p (hdrop_sub p hp'))
          (fun k' hk' => hks_in k' (List.mem_cons_of_mem _ hk'))
          (fun k' hk' p hp' hid q hq' hloc hle =>
            hks_loc k' (List.mem_cons_of_mem _ hk') p (hdrop_sub p hp') hid q (hdrop_sub q hq') hloc hle)
        have hsub_rest : ∀ p ∈ rest_k.foldl dropFrom (dropFrom ps k), p ∈ dropFrom ps k := by
          have haux : ∀ (ls : List Nat) (qs : List Pending), ∀ q ∈ ls.foldl dropFrom qs, q ∈ qs := by
            intro ls; induction ls with
            | nil => intro _ _ h; exact h
            | cons a as ih' =>
              intro qs q hq'
              have := ih' (dropFrom qs a) q hq'
              unfold dropFrom at this
              cases hfd : qs.find? (fun p => p.id == a) with
              | none => rw [hfd] at this; exact this
              | some _ => rw [hfd] at this; exact (List.mem_filter.1 this).1
          exact haux rest_k (dropFrom ps k)
        refine ⟨by rw [List.foldl_cons, hih.1, hfilt1], fun k' hk' p hp' => ?_⟩
        rw [List.foldl_cons] at hp'
        rcases List.mem_cons.1 hk' with rfl | hk''
        · exact hnot_k p (hsub_rest p hp')
        · exact hih.2 k' hk'' p hp'
    have hks_loc_all : ∀ k ∈ hq.id :: (hrest.filter dropPred).map (·.id),
        ∀ p ∈ ownPend parse path h, p.id = k → ∀ q ∈ ownPend parse path h, q.loc = p.loc → k ≤ q.id →
          q.id ∈ hq.id :: (hrest.filter dropPred).map (·.id) := by
      intro k hk p hp' hid q hq' hloc _
      obtain ⟨q1, q2, hq1w, hq2w, hq1id, hq2id, hq1act, hq2act, hq1r, hq2r, hq12l⟩ :=
        hpend_same_loc p hp' q hq' hloc.symm
      rw [hhw] at hq2w
      rcases List.mem_cons.1 hq2w with rfl | hq2r'
      · rw [← hq2id]; exact List.mem_cons_self
      · apply List.mem_cons_of_mem
        have hq1_props : h.tries hq = true ∧ q1.refreshes = hq.refreshes ∧ q1.line = hq.line := by
          rcases List.mem_cons.1 hk with rfl | hk'
          · have hq1_eq : q1 = hq := asked_id_eq hr.hasked_pw
              (List.mem_filter.1 hq1w).1 hq_asked (hq1id.trans hid)
            subst hq1_eq
            refine ⟨?_, rfl, rfl⟩
            unfold History.tries
            cases hqw : q1.want with
            | act _ _ => rfl
            | undo _ => rw [hqw] at hq1act; cases hq1act
          · obtain ⟨o, ho, hoid⟩ := List.mem_map.1 hk'
            obtain ⟨hom, hod⟩ := List.mem_filter.1 ho
            have hq1_eq : q1 = o := asked_id_eq hr.hasked_pw
              (List.mem_filter.1 hq1w).1 (hrest_asked o hom)
              (hq1id.trans (hid.trans hoid.symm))
            subst hq1_eq
            simp only [dropPred, Bool.and_eq_true, beq_iff_eq] at hod
            exact ⟨hod.1.1.2, hod.1.2, hod.2⟩
        refine List.mem_map.2 ⟨q2, List.mem_filter.2 ⟨hq2r', ?_⟩, hq2id⟩
        simp only [dropPred, hq2act, hq1_props.1, Bool.true_and, Bool.and_eq_true, beq_iff_eq]
        exact ⟨hq2r.trans (hq1r.symm.trans hq1_props.2.1), hq12l.symm.trans hq1_props.2.2⟩
    obtain ⟨hfilt_all, hnot_in_all⟩ := hfold_drop_eq
      (hq.id :: (hrest.filter dropPred).map (·.id)) (ownPend parse path h)
      (fun _ h' => h') (fun _ h' => h') hks_loc_all
    rw [← hfilt_all]
    symm; rw [List.filter_eq_self]
    intro p hp'
    rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    intro hm
    exact hnot_in_all p.id hm p hp' rfl
  have hres_fails : (h.fails hq).results =
      h.results ++ (hq.id, none) :: (hrest.filter dropPred).map (fun q => (q.id, none)) := by
    unfold History.fails
    change (h.answer [hq] none).results ++ ((h.answer [hq] none).waiting.filter dropPred).map (fun q => (q.id, none)) = _
    rw [hnext_wait]
    unfold History.answer
    simp [List.append_assoc]
  have hres_nd' : ((h.fails hq).results.map (·.1)).Nodup := by
    rw [hres_fails, List.map_append, List.nodup_append]
    have hnd_new : (((hq.id, (none : Option Receipt)) :: (hrest.filter dropPred).map (fun q => (q.id, none))).map (·.1)).Nodup := by
      rw [List.map_cons, List.map_map, List.nodup_cons]
      have hnd_r : (hrest.map (·.id)).Nodup := by
        rw [hhw, List.map_cons, List.nodup_cons] at hwait_nd; exact hwait_nd.2
      refine ⟨fun hm => ?_, hnd_r.sublist (List.Sublist.map _ List.filter_sublist)⟩
      obtain ⟨o, ho, hoid⟩ := List.mem_map.1 hm
      rw [hhw, List.map_cons, List.nodup_cons] at hwait_nd
      exact hwait_nd.1 (List.mem_map.2 ⟨o, (List.mem_filter.1 ho).1, hoid⟩)
    refine ⟨hr.hres_nd, hnd_new, fun a ha b hb heq => ?_⟩
    subst heq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, hy, hy1⟩ := List.mem_map.1 hb
    rcases List.mem_cons.1 hy with rfl | hy'
    · have hall := (List.mem_filter.1 hq_wait).2
      have := List.all_eq_true.1 hall x hx
      rw [← hy1] at this; simp at this
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hy'
      have ho_wait : o ∈ h.waiting := hrest_wait o (List.mem_filter.1 ho).1
      have hall := (List.mem_filter.1 ho_wait).2
      have := List.all_eq_true.1 hall x hx
      rw [← hy1] at this; simp at this
  have hrem_eq : remember parse path first r s.done = s.done := by
    unfold remember
    have hr_not' : r.verdict.isWritten = false := hr_not
    have hkept_done : s.done.filter (fun x => !(r.verdict.isWritten && (first.job == .undo x.id))) = s.done := by
      rw [hr_not']; exact List.filter_eq_self.2 (fun _ _ => rfl)
    have hfol : ∀ st, follow parse path st r = some st := fun st => by
      unfold follow; cases hv : r.verdict <;> (try rfl) <;> (rw [hv] at hr_not; cases hr_not)
    have hmap : s.done.map (fun x => { x with stored := x.stored.bind (fun st => follow parse path st r) }) = s.done := by
      induction s.done with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, ih]
        congr 1
        cases x with | mk id rc ost =>
        cases ost <;> simp [hfol]
    cases hv : r.verdict with
    | written w => rw [hv] at hr_not; cases hr_not
    | refused _ =>
      cases first.job <;> (dsimp only; rw [List.append_nil, ← hv, hr_not']; simp only [Bool.false_and, Bool.not_false, List.filter_eq_self.2 (fun _ _ => rfl)]; exact hmap)
    | aborted _ =>
      cases first.job <;> (dsimp only; rw [List.append_nil, ← hv, hr_not']; simp only [Bool.false_and, Bool.not_false, List.filter_eq_self.2 (fun _ _ => rfl)]; exact hmap)
  have hfin_eq : { finish {} parse path s first rest s.held attempt with disk := s.disk } =
      { s with
        agenda := (feed parse path s.held first.id r ++ dropped).foldl specStep
          { s.agenda with nextId := max s.agenda.nextId (first.id + 1) }
        queue := rest.filterMap kept
        done := s.done
        told := s.told ++ (first.id, false) :: dropped.filterMap reported } := by
    unfold finish
    have hr_not' : r.verdict.isWritten = false := hr_not
    have hr_base' : r.base = s.held := hr_base
    have hr_file' : r.file = s.held := hr_file
    dsimp only [r, kept, dropped] at hr_not' hr_base' hr_file' hrem_eq ⊢
    simp only [hr_not', Bool.false_eq_true, ↓reduceIte, hr_base', hr_file', hrem_eq]
  rw [hfin_eq]
  refine
    { hpath := hr.hpath
      hdisk := hr.hdisk
      hheld := hr.hheld
      href := hr.href
      hsaves := hr.hsaves
      htold := by
        rw [htold_drop, hr.htold, hjm0.1]
        unfold History.told
        rw [hres_fails, List.map_append, List.map_cons, List.map_map]
        rfl
      hagenda := by
        dsimp only
        rw [hag_fold, hjm0.1, hdrop_ids, sameAgenda_iff]
        refine ⟨fun note => ?_, ?_⟩
        · unfold SameFor
          rw [history_agenda_some parse (h.fails hq) path hp]
          dsimp only
          constructor
          · have hd := (hfor_old note).1
            rw [history_agenda_some parse h path hp] at hd
            exact hd
          · by_cases hpn : path = note
            · subst hpn
              have hoth_eq : (h.fails hq).others = h.others := rfl
              rw [hdrop_eq _ _ hids_own, hown_pend_old, hown_pend_new, List.filter_append,
                hoth_eq, hoth_p_nil, List.nil_append,
                List.filter_eq_self.2 (fun p hp' => by simp only [beq_iff_eq]; exact ownPend_all_path parse path (h.fails hq) p hp')]
            · have hcomm1 := filter_path_ne_and_eq (fun p : Pending => p.loc.path)
                ((hq.id :: (hrest.filter dropPred).map (·.id)).foldl dropFrom s.agenda.pending) path note
              have hcomm2 := filter_path_ne_and_eq (fun p : Pending => p.loc.path)
                s.agenda.pending path note
              rw [ite_eq_right hpn] at hcomm1 hcomm2
              rw [← hcomm1, hdrop_ne _ _ hids_own, hcomm2]
              have hpn' := (hfor_old note).2
              rw [history_agenda_some parse h path hp] at hpn'
              dsimp only at hpn'
              have hop1 : (ownPend parse path h).filter (fun p => p.loc.path == note) = [] := by
                rw [List.filter_eq_nil_iff]; intro p hp'; simp only [beq_iff_eq]
                rw [ownPend_all_path parse path h p hp']; exact hpn
              have hop2 : (ownPend parse path (h.fails hq)).filter (fun p => p.loc.path == note) = [] := by
                rw [List.filter_eq_nil_iff]; intro p hp'; simp only [beq_iff_eq]
                rw [ownPend_all_path parse path (h.fails hq) p hp']; exact hpn
              rw [List.filter_append, hop1, List.append_nil] at hpn'
              rw [List.filter_append, hop2, List.append_nil]
              exact hpn'
        · rw [history_agenda_meta]
          dsimp only [History.fails, History.answer]
          simp [htoday, htickets, hnext]
      hothers_disk := hr.hothers_disk
      hothers_pend_path := hr.hothers_pend_path
      hothers_pend_id := hr.hothers_pend_id
      hothers_pend_nd := hr.hothers_pend_nd
      hothers_pend_disj := hr.hothers_pend_disj
      hothers_tkt := hr.hothers_tkt
      hasked_id := hr.hasked_id
      hasked_pw := hr.hasked_pw
      hasked_ren := hr.hasked_ren
      hasked_ref := hr.hasked_ref
      hasked_wr := hr.hasked_wr
      hres_asked := fun x hx => by
        rw [hres_fails] at hx
        rcases List.mem_append.1 hx with h1 | h2
        · exact hr.hres_asked x h1
        · rcases List.mem_cons.1 h2 with rfl | h3
          · exact ⟨hq, hq_asked, rfl⟩
          · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 h3
            exact ⟨o, hrest_asked o (List.mem_filter.1 ho).1, rfl⟩
      hres_nd := hres_nd'
      hundo_after := hr.hundo_after
      hundo_live := fun o1 ho1 o2 ho2 id hu1 hu2 hlt => by
        rw [hres_fails]
        exact List.mem_append_left _ (hr.hundo_live o1 ho1 o2 ho2 id hu1 hu2 hlt)
      hundo_ok_after := fun o ho id rc' hu hmem => by
        rw [hres_fails] at hmem ⊢
        rcases List.mem_append.1 hmem with h1 | h2
        · obtain ⟨rc, hrc⟩ := hr.hundo_ok_after o ho id rc' hu h1
          exact ⟨rc, List.mem_append_left _ hrc⟩
        · rcases List.mem_cons.1 h2 with heq | h3
          · have := (Prod.mk.inj heq).2; cases this
          · obtain ⟨q0, _, hq0eq⟩ := List.mem_map.1 h3
            have := (Prod.mk.inj hq0eq).2; cases this
      htkt_asked := hr.htkt_asked
      hasked_ref_ren := hr.hasked_ref_ren
      hact_tkt := hr.hact_tkt
      hwhere_ref := hr.hwhere_ref
      hnone_wait := fun h0 => by dsimp only [History.fails, History.answer] at h0; rw [hp] at h0; cases h0
      hqueue_len := by rw [hfinal_wait]; exact hkept_zip.1
      hqueue_zip := fun p hp' => by
        dsimp only at hp'
        rw [hfinal_wait] at hp'
        obtain ⟨a, ham, hfa⟩ := hkept_zip.2 p hp'
        have ha_eq := (hkept_matches (a, p.2) ham).2 p.1 hfa
        rw [ha_eq]
        exact hrest_zip (a, p.2) ham
      hdone := by
        refine ⟨hr.hdone.1, fun x hx => ?_, fun q hqa hact rc hlk hall => ?_⟩
        · obtain ⟨q, hqa, hqid, hact, hlk, hsf, hu⟩ := hr.hdone.2.1 x hx
          refine ⟨q, hqa, hqid, hact, ?_, hsf, fun o ho huo => ?_⟩
          · rw [hres_fails]; exact lookup_append_left hlk
          · rcases hu o ho huo with hw | hres
            · rw [hhw] at hw
              rcases List.mem_cons.1 hw with rfl | hwr
              · right; rw [hres_fails]; exact List.mem_append_right _ List.mem_cons_self
              · left; rw [hfinal_wait]
                exact List.mem_filter.2 ⟨hwr, by simp [dropPred, huo, Want.isAct]⟩
            · right; rw [hres_fails]; exact List.mem_append_left _ hres
        · have hlk_old : h.results.lookup q.id = some (some rc) := by
            have hmem := mem_of_lookup_eq_some hlk
            rw [hres_fails] at hmem
            rcases List.mem_append.1 hmem with h1 | h2
            · exact lookup_of_mem_nodup hr.hres_nd h1
            · rcases List.mem_cons.1 h2 with heq | h3
              · have := (Prod.mk.inj heq).2; cases this
              · obtain ⟨q0, _, hq0eq⟩ := List.mem_map.1 h3
                have := (Prod.mk.inj hq0eq).2; cases this
          exact hr.hdone.2.2 q hqa hact rc hlk_old (fun o ho huo => by
            rcases hall o ho huo with hw | hres
            · rw [hfinal_wait] at hw
              exact Or.inl (hrest_wait o (List.mem_filter.1 hw).1)
            · rw [hres_fails] at hres
              rcases List.mem_append.1 hres with h1 | h2
              · exact Or.inr h1
              · rcases List.mem_cons.1 h2 with heq | h3
                · have hoid : o.id = hq.id := (Prod.mk.inj heq).1
                  have hoeq : o = hq := asked_id_eq hr.hasked_pw ho hq_asked hoid
                  rw [hoeq]; exact Or.inl hq_wait
                · obtain ⟨o0, ho0, ho0eq⟩ := List.mem_map.1 h3
                  have hoid : o0.id = o.id := (Prod.mk.inj ho0eq).1
                  have hoeq : o0 = o := asked_id_eq hr.hasked_pw (hrest_asked o0 (List.mem_filter.1 ho0).1) ho hoid
                  rw [← hoeq]; exact Or.inl (hrest_wait o0 (List.mem_filter.1 ho0).1)) }

end AnthologyWriteback
