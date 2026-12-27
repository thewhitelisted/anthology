import AnthologyWriteback.SessionHelpers

namespace AnthologyWriteback

open Anthology AnthologyAgenda
open AnthologyParse (Span)

def JobMatches (parse : Parser) (h : History) (sq : Queued) (hq : Asked) : Prop :=
  sq.id = hq.id ∧
  sq.row.refreshes = hq.refreshes ∧
  sq.row.line = hq.line ∧
  sq.renamed = decide (hq.renames < h.renames) ∧
  match sq.job, hq.want with
  | .act st today a, .act today' a' =>
    today = today' ∧ a = a' ∧ StoredFor parse h hq (some st)
  | .undo id, .undo id' => id = id'
  | _, _ => False

def DoneMatches (parse : Parser) (h : History) (s : Session) : Prop :=
  (s.done.map (·.id)).Nodup ∧
  (∀ x ∈ s.done,
    ∃ hq ∈ h.asked, hq.id = x.id ∧ hq.want.isAct = true ∧
      h.results.lookup x.id = some (some x.receipt) ∧
      StoredFor parse h hq x.stored ∧
      ∀ o ∈ h.asked, o.want = .undo x.id →
        o ∈ h.waiting ∨ (o.id, none) ∈ h.results) ∧
  (∀ hq ∈ h.asked, hq.want.isAct = true →
    ∀ rc, h.results.lookup hq.id = some (some rc) →
      (∀ o ∈ h.asked, o.want = .undo hq.id → o ∈ h.waiting ∨ (o.id, none) ∈ h.results) →
      ∃ x ∈ s.done, x.id = hq.id ∧ x.receipt = rc)

structure Rel (parse : Parser) (s : Session) (h : History) : Prop where
  hpath : s.path = h.path
  hdisk : s.disk = h.disk
  hheld : s.held = h.shown
  href : s.refreshes = h.refreshes
  hsaves : s.saves = h.saves
  htold : s.told = h.told
  hagenda : SameAgenda s.agenda (h.agenda parse)
  hothers_disk : ∀ t ∈ h.others.disk, some t.loc.path ≠ h.path
  hothers_pend_path : ∀ p ∈ h.others.pending, some p.loc.path ≠ h.path
  hothers_pend_id : ∀ p ∈ h.others.pending, p.id < h.others.nextId
  hothers_pend_nd : (h.others.pending.map (·.id)).Nodup
  hothers_pend_disj : ∀ p ∈ h.others.pending, ∀ q ∈ h.asked, p.id ≠ q.id
  hothers_tkt : ∀ t ∈ h.others.tickets, t.1 < h.others.nextId
  hasked_id : ∀ q ∈ h.asked, q.id < h.others.nextId
  hasked_pw : (h.asked.map (·.id)).Pairwise (· < ·)
  hasked_ren : ∀ q ∈ h.asked, q.renames ≤ h.renames
  hasked_ref : ∀ q ∈ h.asked, q.refreshes ≤ h.refreshes
  hasked_wr : ∀ q ∈ h.asked, q.writes ≤ h.writes.length
  hres_asked : ∀ x ∈ h.results, ∃ q ∈ h.asked, q.id = x.1
  hres_nd : (h.results.map (·.1)).Nodup
  hundo_after : ∀ o ∈ h.asked, ∀ id, o.want = .undo id →
    ∃ q ∈ h.asked, q.id = id ∧ q.want.isAct = true ∧ q.id < o.id
  hundo_live : ∀ o1 ∈ h.asked, ∀ o2 ∈ h.asked, ∀ id,
    o1.want = .undo id → o2.want = .undo id → o1.id < o2.id → (o1.id, none) ∈ h.results
  hundo_ok_after : ∀ o ∈ h.asked, ∀ id rc',
    o.want = .undo id → (o.id, some rc') ∈ h.results → ∃ rc, (id, some rc) ∈ h.results
  htkt_asked : ∀ q ∈ h.asked, q.renames = h.renames → ∀ p, h.path = some p →
    ticketPathOk h.others.tickets q.id p = true
  hasked_ref_ren : ∀ q ∈ h.asked, q.refreshes = h.refreshes → q.renames = h.renames
  hact_tkt : ∀ q ∈ h.asked, q.want.isAct = true → q.renames = h.renames → ∀ p, h.path = some p →
    (q.id, p) ∈ h.others.tickets
  hwhere_ref : ∀ q ∈ h.asked, q.refreshes = h.refreshes →
    h.whereIs parse q h.shown = none ∨ h.whereIs parse q h.shown = q.line
  hnone_wait : h.path = none → h.waiting = []
  hqueue_len : s.queue.length = h.waiting.length
  hqueue_zip : ∀ p ∈ s.queue.zip h.waiting, JobMatches parse h p.1 p.2
  hdone : DoneMatches parse h s

theorem pairwise_lt_nodup {l : List Nat} (h : l.Pairwise (· < ·)) : l.Nodup :=
  h.imp (fun hlt => Nat.ne_of_lt hlt)

theorem pairwise_lt_append {l : List Nat} {n : Nat} (h : l.Pairwise (· < ·))
    (hlt : ∀ x ∈ l, x < n) : (l ++ [n]).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  exact ⟨h, List.pairwise_singleton _ _, fun a ha b hb => by
    simp only [List.mem_singleton] at hb; subst hb; exact hlt a ha⟩

theorem lookup_of_mem_nodup {α : Type} {l : List (Nat × α)} {k : Nat} {v : α}
    (hnd : (l.map (·.1)).Nodup) (hmem : (k, v) ∈ l) : l.lookup k = some v := by
  induction l with
  | nil => simp at hmem
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hmem with rfl | hrest
    · simp [List.lookup]
    · have hne : (k == x.1) = false := by
        cases h : (k == x.1) with
        | false => rfl
        | true =>
          exfalso; apply hnd.1
          exact List.mem_map.2 ⟨(k, v), hrest, beq_iff_eq.1 h⟩
      simp only [List.lookup, hne]
      exact ih hnd.2 hrest

theorem mem_of_lookup_eq_some {α : Type} {l : List (Nat × α)} {k : Nat} {v : α}
    (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons x xs ih =>
    simp only [List.lookup] at h
    cases heq : (k == x.1) with
    | true =>
      rw [heq] at h; cases h
      have : k = x.1 := beq_iff_eq.1 heq
      cases x with | mk a b => simp only at this; subst this; exact List.mem_cons_self
    | false =>
      rw [heq] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem lookup_append_left {α : Type} {l1 l2 : List (Nat × α)} {k : Nat} {v : α}
    (h : l1.lookup k = some v) : (l1 ++ l2).lookup k = some v := by
  induction l1 with
  | nil => simp [List.lookup] at h
  | cons x xs ih =>
    simp only [List.cons_append, List.lookup] at h ⊢
    cases heq : (k == x.1) with
    | true => rw [heq] at h; exact h
    | false => rw [heq] at h; exact ih h

theorem lookup_append_none_left {α : Type} {l1 l2 : List (Nat × α)} {k : Nat}
    (h : l1.lookup k = none) : (l1 ++ l2).lookup k = l2.lookup k := by
  induction l1 with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.lookup] at h ⊢
    cases heq : (k == x.1) with
    | true => rw [heq] at h; cases h
    | false => rw [heq] at h; exact ih h

theorem lookup_eq_none_of_all {α : Type} {l : List (Nat × α)} {k : Nat}
    (h : l.all (fun x => x.1 != k) = true) : l.lookup k = none := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at h
    simp only [List.lookup]
    have hne : (k == x.1) = false := by
      cases heq : (k == x.1) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.1 heq).symm h.1
    rw [hne]
    exact ih h.2

theorem agenda_pending_nodup {parse : Parser} {s : Session} {h : History} (hr : Rel parse s h) :
    (s.agenda.pending.map (·.id)).Nodup := by
  have hnd_h : ((h.agenda parse).pending.map (·.id)).Nodup := by
    unfold History.agenda
    cases hp : h.path with
    | none => exact hr.hothers_pend_nd
    | some path =>
      simp only [List.map_append, List.nodup_append]
      have hnd_w : (h.waiting.map (·.id)).Nodup :=
        (pairwise_lt_nodup hr.hasked_pw).sublist (List.Sublist.map _ List.filter_sublist)
      have hnd_own : (((h.waiting.filter (fun q => q.refreshes == h.refreshes)).filterMap
          (fun q => match q.want with
            | .act today a => ((h.whereIs parse q h.shown).bind (fun n =>
                (if isUtf8 h.shown then (entriesOf parse path (bodyOf h.shown)).map (·.task) else []).find?
                  (fun t => lineNumber h.shown t.loc.offset == n))).map
                (fun t => Pending.mk q.id t.loc a today t.text)
            | .undo _ => none)).map (·.id)).Nodup := by
        have hsub : ∀ (l : List Asked) (f : Asked → Option Pending),
            (∀ q p, f q = some p → p.id = q.id) →
            ((l.filterMap f).map (·.id)).Sublist (l.map (·.id)) := by
          intro l f hf
          induction l with
          | nil => simp
          | cons q qs ih =>
            simp only [List.filterMap_cons, List.map_cons]
            cases hfq : f q with
            | none => exact List.Sublist.cons _ ih
            | some p =>
              simp only [List.map_cons, hf q p hfq]
              exact List.Sublist.cons_cons _ ih
        refine (hnd_w.sublist (List.Sublist.map _ List.filter_sublist)).sublist
          (hsub (h.waiting.filter (fun q => q.refreshes == h.refreshes)) _ (fun q p hp' => ?_))
        cases hqw : q.want with
        | undo _ => rw [hqw] at hp'; cases hp'
        | act today a =>
          rw [hqw] at hp'
          cases hbind : (h.whereIs parse q h.shown).bind _ with
          | none => rw [hbind] at hp'; cases hp'
          | some t => rw [hbind] at hp'; simp only [Option.map_some, Option.some.injEq] at hp'; rw [← hp']
      refine ⟨hr.hothers_pend_nd, hnd_own, fun id hid1 id2 hid2 heq => ?_⟩
      subst heq
      obtain ⟨p1, hp1, rfl⟩ := List.mem_map.1 hid1
      obtain ⟨p2, hp2, hid_eq⟩ := List.mem_map.1 hid2
      obtain ⟨q, hq, hfq⟩ := List.mem_filterMap.1 hp2
      have hq_asked : q ∈ h.asked := (List.mem_filter.1 (List.mem_filter.1 hq).1).1
      have hpid : p2.id = q.id := by
        cases hqw : q.want with
        | undo _ => rw [hqw] at hfq; cases hfq
        | act today a =>
          rw [hqw] at hfq
          cases hbind : (h.whereIs parse q h.shown).bind _ with
          | none => rw [hbind] at hfq; cases hfq
          | some t => rw [hbind] at hfq; simp only [Option.map_some, Option.some.injEq] at hfq; rw [← hfq]
      exact hr.hothers_pend_disj p1 hp1 q hq_asked (hid_eq.symm.trans hpid)
  have hfor := ((sameAgenda_iff s.agenda (h.agenda parse)).1 hr.hagenda).1
  have hmap_cnt : ∀ (l : List Pending) (id : Nat),
      l.countP (fun p => p.id == id) = (l.map (·.id)).count id := by
    intro l id
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.countP_cons, List.map_cons, List.count_cons, ih]
  have haux : ∀ (l1 l2 : List Pending),
      (∀ note, l1.filter (fun p => p.loc.path == note) = l2.filter (fun p => p.loc.path == note)) →
      (l2.map (·.id)).Nodup → (l1.map (·.id)).Nodup := by
    intro l1 l2 hfilt hnd2
    have hcnt : ∀ id, l1.countP (fun p => p.id == id) ≤ 1 := by
      intro id
      by_cases hmem : ∃ p ∈ l1, p.id = id
      · obtain ⟨p0, hp0, hid0⟩ := hmem
        have hp0_l2 : p0 ∈ l2 := by
          have : p0 ∈ l1.filter (fun p => p.loc.path == p0.loc.path) :=
            List.mem_filter.2 ⟨hp0, beq_self_eq_true _⟩
          rw [hfilt p0.loc.path] at this
          exact (List.mem_filter.1 this).1
        have hall_same_path : ∀ p ∈ l1, p.id = id → p.loc.path = p0.loc.path := by
          intro p hp hidp
          have hp_l2 : p ∈ l2 := by
            have : p ∈ l1.filter (fun q => q.loc.path == p.loc.path) :=
              List.mem_filter.2 ⟨hp, beq_self_eq_true _⟩
            rw [hfilt p.loc.path] at this
            exact (List.mem_filter.1 this).1
          have hpeq : p = p0 := nodup_id_eq hnd2 hp_l2 hp0_l2 (hidp.trans hid0.symm)
          rw [hpeq]
        have hcp_eq : l1.countP (fun p => p.id == id) =
            (l1.filter (fun p => p.loc.path == p0.loc.path)).countP (fun p => p.id == id) := by
          rw [List.countP_eq_length_filter, List.countP_eq_length_filter, List.filter_filter]
          congr 1
          refine List.filter_congr (fun p hp => ?_)
          cases hpi : (p.id == id) with
          | false => simp
          | true =>
            have hpth := hall_same_path p hp (beq_iff_eq.1 hpi)
            simp [hpth]
        rw [hcp_eq, hfilt p0.loc.path]
        have hle1 : (l2.filter (fun p => p.loc.path == p0.loc.path)).countP (fun p => p.id == id) ≤
            l2.countP (fun p => p.id == id) := by
          rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
          have hcomm : (l2.filter (fun p => p.loc.path == p0.loc.path)).filter (fun p => p.id == id) =
              (l2.filter (fun p => p.id == id)).filter (fun p => p.loc.path == p0.loc.path) := by
            rw [List.filter_filter, List.filter_filter]
            exact List.filter_congr (fun p _ => Bool.and_comm _ _)
          rw [hcomm]
          exact List.filter_sublist.length_le
        have hle2 : l2.countP (fun p => p.id == id) ≤ 1 := by
          rw [hmap_cnt l2 id]
          have hnd_le : ∀ (xs : List Nat), xs.Nodup → xs.count id ≤ 1 := by
            intro xs
            induction xs with
            | nil => intro _; simp
            | cons y ys ih =>
              intro hnd'
              rw [List.nodup_cons] at hnd'
              rw [List.count_cons]
              by_cases hy : y = id
              · subst hy
                have h0 : ys.count y = 0 := List.count_eq_zero.2 hnd'.1
                simp [h0]
              · have hb : (y == id) = false := by cases h : (y == id); rfl; exact absurd (beq_iff_eq.1 h) hy
                simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                exact ih hnd'.2
          exact hnd_le _ hnd2
        omega
      · have : l1.countP (fun p => p.id == id) = 0 := by
          rw [List.countP_eq_zero]
          intro p hp
          simp only [beq_iff_eq]
          intro hid; exact hmem ⟨p, hp, hid⟩
        omega
    have hnodup_of_cnt : ∀ l : List Nat, (∀ x, l.count x ≤ 1) → l.Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons x xs ih =>
        intro hc
        rw [List.nodup_cons]
        constructor
        · intro hmem
          have hpos : 0 < xs.count x := List.count_pos_iff.2 hmem
          have h1 := hc x
          rw [List.count_cons, beq_self_eq_true, ite_eq_left rfl] at h1
          omega
        · exact ih (fun y => by have h1 := hc y; rw [List.count_cons] at h1; split at h1 <;> omega)
    refine hnodup_of_cnt (l1.map (·.id)) (fun id => ?_)
    rw [← hmap_cnt l1 id]
    exact hcnt id
  exact haux s.agenda.pending (h.agenda parse).pending (fun note => (hfor note).2) hnd_h

theorem rel_init (parse : Parser) (path : Nat) (file : Bytes) (start : State)
    (hs : StartsFrom parse path file start) :
    Rel parse ⟨some path, file, file, start, 0, [], [], [], []⟩
      ⟨some path, file, file, { start with disk := start.disk.filter (fun t => t.loc.path != path) },
        0, 0, [], [], []⟩ := by
  obtain ⟨hdisk, hpend, hnd, htkt⟩ := hs
  refine
    { hpath := rfl
      hdisk := rfl
      hheld := rfl
      href := rfl
      hsaves := rfl
      htold := rfl
      hagenda := by
        rw [sameAgenda_iff]
        refine ⟨fun note => ?_, rfl⟩
        unfold SameFor History.agenda
        simp only [History.waiting, List.filter_nil, List.filterMap_nil, List.append_nil,
          List.filter_append]
        constructor
        · rw [filter_path_ne_and_eq (fun t : Task => t.loc.path) start.disk path note]
          by_cases hnp : path = note
          · subst hnp
            simp only [↓reduceIte, List.nil_append]
            rw [hdisk]
            unfold tasksOf
            cases isUtf8 file with
            | false => rfl
            | true =>
              simp only [↓reduceIte]
              symm; rw [List.filter_eq_self]
              intro t ht
              obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
              have := ((entry_is_its_whole_line_proof parse path (bodyOf file)).2 e he).1
              simp [this]
          · simp only [hnp, ↓reduceIte]
            have hnil : (if isUtf8 file then (entriesOf parse path (bodyOf file)).map (·.task) else []).filter
                (fun t => t.loc.path == note) = [] := by
              cases isUtf8 file with
              | false => rfl
              | true =>
                simp only [↓reduceIte, List.filter_eq_nil_iff]
                intro t ht
                obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
                have := ((entry_is_its_whole_line_proof parse path (bodyOf file)).2 e he).1
                simp [this, hnp]
            rw [hnil, List.append_nil]
        · trivial
      hothers_disk := fun t ht heq => by
        have hne := (List.mem_filter.1 ht).2
        simp only [Option.some.injEq] at heq
        simp [heq] at hne
      hothers_pend_path := fun p hp heq => by
        simp only [Option.some.injEq] at heq
        exact (hpend p hp).1 heq
      hothers_pend_id := fun p hp => (hpend p hp).2
      hothers_pend_nd := hnd
      hothers_pend_disj := fun _ _ _ hq => by simp at hq
      hothers_tkt := htkt
      hasked_id := fun _ hq => by simp at hq
      hasked_pw := List.Pairwise.nil
      hasked_ren := fun _ hq => by simp at hq
      hasked_ref := fun _ hq => by simp at hq
      hasked_wr := fun _ hq => by simp at hq
      hres_asked := fun _ hx => by simp at hx
      hres_nd := List.nodup_nil
      hundo_after := fun _ ho => by simp at ho
      hundo_live := fun _ ho => by simp at ho
      hundo_ok_after := fun _ ho => by simp at ho
      htkt_asked := fun _ hq => by simp at hq
      hasked_ref_ren := fun _ hq => by simp at hq
      hact_tkt := fun _ hq => by simp at hq
      hwhere_ref := fun _ hq => by simp at hq
      hnone_wait := fun h => by cases h
      hqueue_len := rfl
      hqueue_zip := fun _ hp => by simp at hp
      hdone := ⟨List.nodup_nil, fun _ hx => by simp at hx, fun _ hq => by simp at hq⟩ }

theorem tasksOf_all_path (parse : Parser) (path : Nat) (file : Bytes) :
    ∀ t ∈ tasksOf parse path file, t.loc.path = path := by
  intro t ht
  unfold tasksOf at ht
  cases hu : isUtf8 file with
  | false => simp [hu] at ht
  | true =>
    simp only [hu, ↓reduceIte] at ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
    exact ((entry_is_its_whole_line_proof parse path (bodyOf file)).2 e he).1

theorem tasksOf_filter_eq (parse : Parser) (path note : Nat) (file : Bytes) :
    (tasksOf parse path file).filter (fun t => t.loc.path == note) =
      if path = note then tasksOf parse path file else [] := by
  by_cases hpn : path = note
  · subst hpn
    rw [ite_eq_left rfl, List.filter_eq_self]
    intro t ht; simp [tasksOf_all_path parse path file t ht]
  · rw [ite_eq_right hpn, List.filter_eq_nil_iff]
    intro t ht; simp [tasksOf_all_path parse path file t ht, hpn]

theorem filter_zip_of_pred {α β : Type} {l1 : List α} {l2 : List β}
    {p1 : α → Bool} {p2 : β → Bool}
    (hlen : l1.length = l2.length)
    (hpred : ∀ z ∈ l1.zip l2, p1 z.1 = p2 z.2) :
    (l1.filter p1).length = (l2.filter p2).length ∧
    ∀ z ∈ (l1.filter p1).zip (l2.filter p2), z ∈ l1.zip l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases l2 with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hhd := hpred (a, b) List.mem_cons_self
      have htl := ih hlen (fun z hz => hpred z (List.mem_cons_of_mem _ hz))
      simp only [List.filter_cons, hhd]
      cases p2 b with
      | false =>
        exact ⟨htl.1, fun z hz => List.mem_cons_of_mem _ (htl.2 z hz)⟩
      | true =>
        refine ⟨by simp [htl.1], fun z hz => ?_⟩
        rcases List.mem_cons.1 hz with rfl | hz'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (htl.2 z hz')

theorem filterMap_zip_of_pred {α β γ : Type} {l1 : List α} {l2 : List β}
    {f : α → Option γ} {p2 : β → Bool}
    (hlen : l1.length = l2.length)
    (hpred : ∀ z ∈ l1.zip l2, (f z.1).isSome = p2 z.2) :
    (l1.filterMap f).length = (l2.filter p2).length ∧
    ∀ z ∈ (l1.filterMap f).zip (l2.filter p2),
      ∃ a, (a, z.2) ∈ l1.zip l2 ∧ f a = some z.1 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases l2 with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hhd := hpred (a, b) List.mem_cons_self
      have htl := ih hlen (fun z hz => hpred z (List.mem_cons_of_mem _ hz))
      simp only [List.filterMap_cons, List.filter_cons]
      cases hfa : f a with
      | none =>
        rw [hfa] at hhd
        simp only [Option.isSome_none] at hhd
        rw [← hhd]
        exact ⟨htl.1, fun z hz => by
          obtain ⟨a', hm, hfa'⟩ := htl.2 z hz
          exact ⟨a', List.mem_cons_of_mem _ hm, hfa'⟩⟩
      | some c =>
        rw [hfa] at hhd
        simp only [Option.isSome_some] at hhd
        rw [← hhd]
        refine ⟨by simp [htl.1], fun z hz => ?_⟩
        rcases List.mem_cons.1 hz with rfl | hz'
        · exact ⟨a, List.mem_cons_self, hfa⟩
        · obtain ⟨a', hm, hfa'⟩ := htl.2 z hz'
          exact ⟨a', List.mem_cons_of_mem _ hm, hfa'⟩

theorem waiting_answer (h : History) (asked : List Asked) (rc : Option Receipt) :
    (h.answer asked rc).waiting =
      h.waiting.filter (fun q => asked.all (fun a => a.id != q.id)) := by
  unfold History.waiting History.answer
  rw [List.filter_filter]
  refine List.filter_congr (fun q _ => ?_)
  simp only [List.all_append, List.all_map]
  exact Bool.and_comm _ _

theorem drop_pending_list (ps : List Pending) (qs : List Queued) :
    ((qs.map (fun q => Op.resolve q.id .fail)).foldl specStep
      { disk := [], today := ⟨2020, 1, 1⟩, pending := ps, tickets := [], nextId := 0 }).pending =
      (qs.map (·.id)).foldl dropFrom ps := by
  induction qs generalizing ps with
  | nil => rfl
  | cons q rest ih =>
    simp only [List.map_cons, List.foldl_cons, specStep]
    exact ih (dropFrom ps q.id)

theorem foldl_resolve_fail (st : State) (ids : List Nat) :
    (ids.map (fun id => Op.resolve id .fail)).foldl specStep st =
      { st with pending := ids.foldl dropFrom st.pending } := by
  induction ids generalizing st with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, List.foldl_cons, specStep]
    exact ih { st with pending := dropFrom st.pending k }

theorem dropFrom_filter_path_ne (ps : List Pending) (k path : Nat)
    (hk : ∀ p ∈ ps, p.id = k → p.loc.path = path) :
    (dropFrom ps k).filter (fun p => p.loc.path != path) =
      ps.filter (fun p => p.loc.path != path) := by
  unfold dropFrom
  cases hfd : ps.find? (fun p => p.id == k) with
  | none => rfl
  | some p0 =>
    have hp0_path := hk p0 (List.mem_of_find?_eq_some hfd) (beq_iff_eq.1 (by simpa using List.find?_some hfd))
    rw [List.filter_filter]
    refine List.filter_congr (fun q _ => ?_)
    cases hq : (q.loc.path != path) with
    | false => simp
    | true =>
      have hne : q.loc ≠ p0.loc := fun heq => by rw [heq, hp0_path] at hq; simp at hq
      simp [hne]

theorem dropFrom_filter_path_eq (ps : List Pending) (k path : Nat)
    (hk : ∀ p ∈ ps, p.id = k → p.loc.path = path) :
    (dropFrom ps k).filter (fun p => p.loc.path == path) =
      dropFrom (ps.filter (fun p => p.loc.path == path)) k := by
  unfold dropFrom
  have hfd_eq : (ps.filter (fun p => p.loc.path == path)).find? (fun p => p.id == k) =
      ps.find? (fun p => p.id == k) := by
    induction ps with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons, List.find?_cons]
      cases hxk : (x.id == k) with
      | true =>
        have hxp : x.loc.path = path := hk x List.mem_cons_self (beq_iff_eq.1 hxk)
        simp [hxp, hxk]
      | false =>
        cases hxp : (x.loc.path == path) with
        | false => exact ih (fun p hp => hk p (List.mem_cons_of_mem _ hp))
        | true =>
          simp only [↓reduceIte, List.find?_cons, hxk]
          exact ih (fun p hp => hk p (List.mem_cons_of_mem _ hp))
  rw [hfd_eq]
  cases ps.find? (fun p => p.id == k) with
  | none => rfl
  | some p0 =>
    dsimp only
    rw [List.filter_filter, List.filter_filter]
    exact List.filter_congr (fun q _ => Bool.and_comm _ _)

theorem history_agenda_meta (parse : Parser) (h : History) :
    ((h.agenda parse).today, (h.agenda parse).tickets, (h.agenda parse).nextId) =
      (h.others.today, h.others.tickets, h.others.nextId) := by
  unfold History.agenda
  cases h.path <;> rfl

theorem rel_meta {parse : Parser} {s : Session} {h : History} (hr : Rel parse s h) :
    s.agenda.today = h.others.today ∧
    s.agenda.tickets = h.others.tickets ∧
    s.agenda.nextId = h.others.nextId := by
  have h1 := ((sameAgenda_iff s.agenda (h.agenda parse)).1 hr.hagenda).2
  rw [history_agenda_meta] at h1
  exact ⟨(Prod.mk.inj h1).1, (Prod.mk.inj (Prod.mk.inj h1).2).1, (Prod.mk.inj (Prod.mk.inj h1).2).2⟩

def ownPend (parse : Parser) (path : Nat) (h : History) : List Pending :=
  let rows := tasksOf parse path h.shown
  (h.waiting.filter (fun q => q.refreshes == h.refreshes)).filterMap (fun q =>
    match q.want with
    | .act today a =>
      ((h.whereIs parse q h.shown).bind (fun n =>
        rows.find? (fun t => lineNumber h.shown t.loc.offset == n))).map
        (fun t => ⟨q.id, t.loc, a, today, t.text⟩)
    | .undo _ => none)

theorem ownPend_all_path (parse : Parser) (path : Nat) (h : History) :
    ∀ p ∈ ownPend parse path h, p.loc.path = path := by
  intro p hp
  obtain ⟨q, _, hfq⟩ := List.mem_filterMap.1 hp
  cases hqw : q.want with
  | undo _ => rw [hqw] at hfq; cases hfq
  | act today a =>
    rw [hqw] at hfq
    cases hwh : h.whereIs parse q h.shown with
    | none => rw [hwh] at hfq; cases hfq
    | some n =>
      rw [hwh] at hfq
      simp only [Option.bind_some] at hfq
      cases hfd : (tasksOf parse path h.shown).find? (fun t => lineNumber h.shown t.loc.offset == n) with
      | none => rw [hfd] at hfq; cases hfq
      | some t =>
        rw [hfd] at hfq; simp only [Option.map_some, Option.some.injEq] at hfq
        rw [← hfq]
        exact tasksOf_all_path parse path h.shown t (List.mem_of_find?_eq_some hfd)

theorem history_agenda_some (parse : Parser) (h : History) (path : Nat) (hp : h.path = some path) :
    h.agenda parse =
      { h.others with
        disk := h.others.disk ++ tasksOf parse path h.shown
        pending := h.others.pending ++ ownPend parse path h } := by
  unfold History.agenda
  rw [hp]
  rfl

theorem rel_step_date {parse : Parser} {s : Session} {h : History} (hr : Rel parse s h)
    (today : Date) :
    Rel parse (step {} parse s (.date today)) (History.next parse h (.date today)) := by
  have hpath := hr.hpath
  simp only [step, History.next]
  refine
    { hr with
      hagenda := by
        have h1 := sameAgenda_specStep hr.hagenda (agenda_pending_nodup hr) (.date today)
        have h2 : specStep (h.agenda parse) (.date today) =
            ({ h with others := { h.others with today := today } } : History).agenda parse := by
          unfold History.agenda
          cases h.path <;> rfl
        rw [h2] at h1
        exact h1
      hdone := hr.hdone }

theorem rel_step_outside {parse : Parser} {s : Session} {h : History} (hr : Rel parse s h)
    (file : Bytes) :
    Rel parse (step {} parse s (.outside file)) (History.next parse h (.outside file)) := by
  cases hp : h.path with
  | none =>
    have hsp : s.path = none := hr.hpath.trans hp
    simp only [step, History.next, hsp, hp]
    exact hr
  | some path =>
    have hsp : s.path = some path := hr.hpath.trans hp
    simp only [step, History.next, hsp, hp]
    exact
      { hr with
        hpath := rfl
        hdisk := rfl
        hagenda := by
          have hag : (History.mk (some path) file h.shown h.others h.renames h.refreshes
              h.asked h.writes h.results).agenda parse = h.agenda parse := by
            unfold History.agenda; rw [hp]; rfl
          rw [hag]; exact hr.hagenda
        hothers_disk := fun t ht => by rw [← hp]; exact hr.hothers_disk t ht
        hothers_pend_path := fun p hp' => by rw [← hp]; exact hr.hothers_pend_path p hp'
        htkt_asked := fun q hq hren p hp' => hr.htkt_asked q hq hren p (hp.trans hp')
        hact_tkt := fun q hq hact hren p hp' => hr.hact_tkt q hq hact hren p (hp.trans hp')
        hnone_wait := fun h' => by cases h'
        hdone := hr.hdone }

theorem rel_step_countedElsewhere {parse : Parser} {s : Session} {h : History} (hr : Rel parse s h) :
    Rel parse (step {} parse s .countedElsewhere) (History.next parse h .countedElsewhere) := by
  simp only [step, History.next, History.count]
  obtain ⟨htoday, htickets, hnext⟩ := rel_meta hr
  refine
    { hr with
      hagenda := by
        obtain ⟨hfor, _⟩ := (sameAgenda_iff s.agenda (h.agenda parse)).1 hr.hagenda
        rw [sameAgenda_iff]
        refine ⟨fun note => ?_, ?_⟩
        · have h1 := hfor note
          unfold SameFor History.agenda at h1 ⊢
          cases hp : h.path <;> rw [hp] at h1 <;> exact h1
        · rw [history_agenda_meta]
          simp [htoday, htickets, hnext]
      hothers_pend_id := fun p hp => Nat.lt_succ_of_lt (hr.hothers_pend_id p hp)
      hothers_tkt := fun t ht => Nat.lt_succ_of_lt (hr.hothers_tkt t ht)
      hasked_id := fun q hq => Nat.lt_succ_of_lt (hr.hasked_id q hq) }

theorem rel_step_noticed {parse : Parser} {s : Session} {h : History} (hr : Rel parse s h) :
    Rel parse (step {} parse s .noticed) (History.next parse h .noticed) := by
  cases hp : h.path with
  | none =>
    have hsp : s.path = none := hr.hpath.trans hp
    simp only [step, History.next, hsp, hp]
    exact hr
  | some path =>
    have hsp : s.path = some path := hr.hpath.trans hp
    simp only [step, History.next, hsp, hp, History.notice]
    refine
      { hr with
        hpath := rfl
        hheld := hr.hdisk
        href := by simp [hr.href]
        hagenda := by
          have h1 := sameAgenda_specStep hr.hagenda (agenda_pending_nodup hr)
            (.file path (tasksOf parse path s.disk))
          rw [sameAgenda_iff] at h1 ⊢
          refine ⟨fun note => ?_, ?_⟩
          · have hn := h1.1 note
            unfold SameFor at hn ⊢
            simp only [specStep, State.applyFile, History.agenda, hp] at hn ⊢
            have hwait_nil : ((History.mk (some path) h.disk h.disk h.others h.renames
                (h.refreshes + 1) h.asked h.writes h.results).waiting.filter
                (fun q => q.refreshes == h.refreshes + 1)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro q hq
              have hle := hr.hasked_ref q (List.mem_filter.1 hq).1
              simp only [beq_iff_eq]; omega
            rw [hwait_nil, List.filterMap_nil, List.append_nil]
            simp only [List.filter_append] at hn ⊢
            rw [filter_path_ne_and_eq (fun t : Task => t.loc.path) s.agenda.disk path note,
              filter_path_ne_and_eq (fun p : Pending => p.loc.path) s.agenda.pending path note] at hn ⊢
            rw [filter_path_ne_and_eq (fun t : Task => t.loc.path) h.others.disk path note,
              filter_path_ne_and_eq (fun t : Task => t.loc.path) _ path note,
              filter_path_ne_and_eq (fun p : Pending => p.loc.path) h.others.pending path note,
              filter_path_ne_and_eq (fun p : Pending => p.loc.path) _ path note] at hn
            have hoth_d_eq : h.others.disk.filter (fun t => t.loc.path == path) = [] := by
              rw [List.filter_eq_nil_iff]
              intro t ht; simp only [beq_iff_eq]
              intro heq; exact hr.hothers_disk t ht (by rw [hp, heq])
            have hoth_p_eq : h.others.pending.filter (fun p => p.loc.path == path) = [] := by
              rw [List.filter_eq_nil_iff]
              intro p hp'; simp only [beq_iff_eq]
              intro heq; exact hr.hothers_pend_path p hp' (by rw [hp, heq])
            have hrows_path : ∀ t ∈ (if isUtf8 h.shown then (entriesOf parse path (bodyOf h.shown)).map (·.task) else []),
                t.loc.path = path := tasksOf_all_path parse path h.shown
            have hpend_own_path : ∀ p ∈ (h.waiting.filter (fun q => q.refreshes == h.refreshes)).filterMap
                (fun q => match q.want with
                  | .act today a => ((h.whereIs parse q h.shown).bind (fun n =>
                      (if isUtf8 h.shown then (entriesOf parse path (bodyOf h.shown)).map (·.task) else []).find?
                        (fun t => lineNumber h.shown t.loc.offset == n))).map
                      (fun t => Pending.mk q.id t.loc a today t.text)
                  | .undo _ => none),
                p.loc.path = path := by
              intro p hp'
              obtain ⟨q, _, hfq⟩ := List.mem_filterMap.1 hp'
              cases hqw : q.want with
              | undo _ => rw [hqw] at hfq; cases hfq
              | act today a =>
                rw [hqw] at hfq
                cases hbind : (h.whereIs parse q h.shown).bind _ with
                | none => rw [hbind] at hfq; cases hfq
                | some t =>
                  rw [hbind] at hfq
                  simp only [Option.map_some, Option.some.injEq] at hfq
                  rw [← hfq]
                  cases hwh : h.whereIs parse q h.shown with
                  | none => rw [hwh] at hbind; cases hbind
                  | some n =>
                    rw [hwh] at hbind
                    exact hrows_path t (List.mem_of_find?_eq_some hbind)
            rw [hr.hdisk] at hn
            by_cases hpn : path = note
            · subst hpn
              simp only [↓reduceIte, List.nil_append, hoth_d_eq, hoth_p_eq, hr.hdisk] at hn ⊢
              exact ⟨rfl, trivial⟩
            · simp only [hpn, ↓reduceIte] at hn ⊢
              have hr_nil : (if isUtf8 h.shown then (entriesOf parse path (bodyOf h.shown)).map (·.task) else []).filter
                  (fun t => t.loc.path == note) = [] := by
                rw [List.filter_eq_nil_iff]; intro t ht; simp [hrows_path t ht, hpn]
              have hr_nil2 : (if isUtf8 h.disk then (entriesOf parse path (bodyOf h.disk)).map (·.task) else []).filter
                  (fun t => t.loc.path == note) = [] := tasksOf_filter_eq parse path note h.disk ▸ (by simp [hpn])
              have hp_nil : (ownPend parse path h).filter (fun p : Pending => p.loc.path == note) = [] := by
                rw [List.filter_eq_nil_iff]; intro p hp'; simp [ownPend_all_path parse path h p hp', hpn]
              change _ ∧ List.filter (fun p => p.loc.path == note) s.agenda.pending =
                  List.filter (fun p => p.loc.path == note) h.others.pending ++
                  (ownPend parse path h).filter (fun p => p.loc.path == note) at hn
              rw [hr.hdisk]
              rw [hr_nil, hp_nil, List.append_nil, List.append_nil] at hn
              change List.filter (fun x => x.loc.path == note) s.agenda.disk ++
                  List.filter (fun x => x.loc.path == note) (if isUtf8 h.disk = true then List.map (fun x => x.task) (entriesOf parse path (bodyOf h.disk)) else []) =
                  List.filter (fun x => x.loc.path == note) h.others.disk ++
                  List.filter (fun x => x.loc.path == note) (if isUtf8 h.disk = true then List.map (fun x => x.task) (entriesOf parse path (bodyOf h.disk)) else []) ∧ _ at hn ⊢
              rw [hr_nil2, List.append_nil, List.append_nil] at hn ⊢
              exact hn
          · have htri := h1.2
            simp only [specStep, State.applyFile, History.agenda, hp] at htri ⊢
            exact htri
        hasked_ref := fun q hq => Nat.le_succ_of_le (hr.hasked_ref q hq)
        hothers_disk := fun t ht => by rw [← hp]; exact hr.hothers_disk t ht
        hothers_pend_path := fun p hp' => by rw [← hp]; exact hr.hothers_pend_path p hp'
        htkt_asked := fun q hq hren p hp' => hr.htkt_asked q hq hren p (hp.trans hp')
        hact_tkt := fun q hq hact hren p hp' => hr.hact_tkt q hq hact hren p (hp.trans hp')
        hasked_ref_ren := fun q hq heq => by dsimp only at heq; have := hr.hasked_ref q hq; omega
        hwhere_ref := fun q hq heq => by
          dsimp only at heq; have := hr.hasked_ref q hq; omega
        hnone_wait := fun h' => by cases h'
        hqueue_zip := fun p hp' => hr.hqueue_zip p hp'
        hdone := hr.hdone }

theorem rel_step_elsewhere {parse : Parser} {s : Session} {h : History} (hr : Rel parse s h)
    (op : Op) :
    Rel parse (step {} parse s (.elsewhere op)) (History.next parse h (.elsewhere op)) := by
  have htkt_eq : s.agenda.tickets = h.others.tickets := (rel_meta hr).2.1
  simp only [step, History.next, hr.hpath, htkt_eq]
  cases hab : aboutOther h.path h.others.tickets op with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hr
  | true =>
    simp only [↓reduceIte]
    have hwf : opWF op = true := (Bool.and_eq_true _ _ ▸ hab).1
    have hoth := (Bool.and_eq_true _ _ ▸ hab).2
    have hnext_le : h.others.nextId ≤ (specStep h.others op).nextId := by
      cases op with
      | file _ _ => exact Nat.le_refl _
      | date _ => exact Nat.le_refl _
      | act loc a =>
        simp only [specStep]
        cases actOn true true h.others.display h.others.today loc a with
        | refused _ => exact Nat.le_refl _
        | updated _ => exact Nat.le_succ _
      | resolve k o =>
        cases o with
        | fail => exact Nat.le_refl _
        | ok _ _ _ => simp only [specStep]; split <;> exact Nat.le_refl _
    have hspec_comm : SameAgenda (specStep (h.agenda parse) op)
        (({ h with others := specStep h.others op } : History).agenda parse) := by
      rw [sameAgenda_iff]
      cases hp : h.path with
      | none =>
        unfold History.agenda; simp only [hp]
        exact ⟨fun _ => ⟨rfl, rfl⟩, trivial⟩
      | some path =>
        unfold History.agenda; simp only [hp]
        have hw_eq : (History.mk (some path) h.disk h.shown (specStep h.others op) h.renames
            h.refreshes h.asked h.writes h.results).waiting = h.waiting := rfl
        have hwh_eq : ∀ q, (History.mk (some path) h.disk h.shown (specStep h.others op) h.renames
            h.refreshes h.asked h.writes h.results).whereIs parse q h.shown =
            h.whereIs parse q h.shown := fun _ => rfl
        simp only [hw_eq, hwh_eq]
        cases op with
        | date d => rw [hp] at hoth; cases hoth
        | file f ts =>
          simp only [hp, bne_iff_ne, ne_eq, Option.some.injEq] at hoth
          simp only [opWF, fileWF, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwf
          refine ⟨fun note => ?_, rfl⟩
          have hr_ne : (if isUtf8 h.shown then (entriesOf parse path (bodyOf h.shown)).map (·.task) else []).filter
              (fun t => t.loc.path != f) =
              if isUtf8 h.shown then (entriesOf parse path (bodyOf h.shown)).map (·.task) else [] := by
            rw [List.filter_eq_self]; intro t ht
            simp [tasksOf_all_path parse path h.shown t ht, Ne.symm hoth]
          simp only [SameFor, specStep, State.applyFile, List.filter_append, hr_ne]
          constructor
          · by_cases hfn : f = note
            · subst hfn
              have hr_nil : (if isUtf8 h.shown then (entriesOf parse path (bodyOf h.shown)).map (·.task) else []).filter
                  (fun t => t.loc.path == f) = [] := by
                rw [List.filter_eq_nil_iff]; intro t ht
                simp [tasksOf_all_path parse path h.shown t ht, Ne.symm hoth]
              simp [hr_nil]
            · have hts_nil : ts.filter (fun t => t.loc.path == note) = [] := by
                rw [List.filter_eq_nil_iff]; intro t ht; simp [hwf.1 t ht, hfn]
              simp [hts_nil]
          · congr 1; congr 1
            rw [List.filter_eq_self]; intro p hp'
            obtain ⟨q, _, hfq⟩ := List.mem_filterMap.1 hp'
            cases hqw : q.want with
            | undo _ => rw [hqw] at hfq; cases hfq
            | act today a =>
              rw [hqw] at hfq
              cases hbind : (h.whereIs parse q h.shown).bind _ with
              | none => rw [hbind] at hfq; cases hfq
              | some t =>
                rw [hbind] at hfq; simp only [Option.map_some, Option.some.injEq] at hfq
                rw [← hfq]
                cases hwh : h.whereIs parse q h.shown with
                | none => rw [hwh] at hbind; cases hbind
                | some n =>
                  rw [hwh] at hbind
                  simp [tasksOf_all_path parse path h.shown t (List.mem_of_find?_eq_some hbind), Ne.symm hoth]
        | act loc a =>
          simp only [hp, bne_iff_ne, ne_eq, Option.some.injEq] at hoth
          have hact_eq : actOn true true (h.agenda parse).display h.others.today loc a =
              actOn true true h.others.display h.others.today loc a := by
            rw [history_agenda_some parse h path hp]
            unfold actOn
            rw [find?_display_filter_path _ loc, find?_display_filter_path h.others loc]
            have hr_nil : (tasksOf parse path h.shown).filter (fun t => t.loc.path == loc.path) = [] := by
              rw [List.filter_eq_nil_iff]; intro t ht
              simp [tasksOf_all_path parse path h.shown t ht, Ne.symm hoth]
            have hp_nil : (ownPend parse path h).filter (fun p => p.loc.path == loc.path) = [] := by
              rw [List.filter_eq_nil_iff]; intro p hp'
              simp [ownPend_all_path parse path h p hp', Ne.symm hoth]
            simp only [List.filter_append, hr_nil, hp_nil, List.append_nil]
          rw [history_agenda_some parse h path hp] at hact_eq
          have hgoal_eq : ∀ (st1 : State),
              st1 = State.mk (h.others.disk ++ tasksOf parse path h.shown) h.others.today
                (h.others.pending ++ ownPend parse path h) h.others.tickets h.others.nextId →
              (∀ note, SameFor (fun f => f == note) (specStep st1 (.act loc a))
                (State.mk ((specStep h.others (.act loc a)).disk ++ tasksOf parse path h.shown)
                  (specStep h.others (.act loc a)).today
                  ((specStep h.others (.act loc a)).pending ++ ownPend parse path h)
                  (specStep h.others (.act loc a)).tickets (specStep h.others (.act loc a)).nextId)) ∧
              ((specStep st1 (.act loc a)).today, (specStep st1 (.act loc a)).tickets,
                (specStep st1 (.act loc a)).nextId) =
              ((specStep h.others (.act loc a)).today, (specStep h.others (.act loc a)).tickets,
                (specStep h.others (.act loc a)).nextId) := by
            rintro _ rfl
            simp only [specStep, hact_eq]
            cases actOn true true h.others.display h.others.today loc a with
            | refused _ => exact ⟨fun _ => ⟨rfl, rfl⟩, rfl⟩
            | updated t' =>
              refine ⟨fun note => ?_, rfl⟩
              simp only [SameFor, List.filter_append, true_and]
              by_cases hln : loc.path = note
              · subst hln
                have hp_nil : (ownPend parse path h).filter (fun p => p.loc.path == loc.path) = [] := by
                  rw [List.filter_eq_nil_iff]; intro p hp'
                  simp [ownPend_all_path parse path h p hp', Ne.symm hoth]
                rw [hp_nil, List.append_nil, List.append_nil]
              · simp [hln]
          exact hgoal_eq _ rfl
        | resolve k o =>
          cases o with
          | fail =>
            simp only [hp, Option.all_some, Bool.not_eq_true'] at hoth
            refine ⟨fun note => ?_, rfl⟩
            simp only [SameFor, specStep, true_and]
            have hnot_own : ∀ (p : Pending), p ∈ ownPend parse path h → p.id ≠ k := by
              intro p hp' heq
              obtain ⟨q, hq, hfq⟩ := List.mem_filterMap.1 hp'
              have hq_asked : q ∈ h.asked := (List.mem_filter.1 (List.mem_filter.1 hq).1).1
              have hq_ref : q.refreshes = h.refreshes := beq_iff_eq.1 (List.mem_filter.1 hq).2
              cases hqw : q.want with
              | undo _ => rw [hqw] at hfq; cases hfq
              | act today' a' =>
                rw [hqw] at hfq
                cases hbind : (h.whereIs parse q h.shown).bind _ with
                | none => rw [hbind] at hfq; cases hfq
                | some t =>
                  rw [hbind] at hfq; simp only [Option.map_some, Option.some.injEq] at hfq
                  have hq_id : q.id = k := by rw [← hfq] at heq; exact heq
                  have hren : q.renames = h.renames := hr.hasked_ref_ren q hq_asked hq_ref
                  have hmem_t : (k, path) ∈ h.others.tickets := by
                    rw [← hq_id]
                    exact hr.hact_tkt q hq_asked (by simp [hqw, Want.isAct]) hren path hp
                  simp [hmem_t] at hoth
            have hfd_eq : (h.others.pending ++ ownPend parse path h).find?
                (fun p : Pending => p.id == k) = h.others.pending.find? (fun p : Pending => p.id == k) := by
              rw [List.find?_append]
              cases h.others.pending.find? (fun p => p.id == k) with
              | some _ => rfl
              | none =>
                dsimp only [Option.or]
                rw [List.find?_eq_none]
                intro p hp'
                have := hnot_own p hp'
                simp [this]
            change (dropFrom (h.others.pending ++ ownPend parse path h) k).filter (fun p => p.loc.path == note) =
              (dropFrom h.others.pending k ++ ownPend parse path h).filter (fun p => p.loc.path == note)
            unfold dropFrom
            rw [hfd_eq]
            cases hfd : h.others.pending.find? (fun p => p.id == k) with
            | none => rfl
            | some p0 =>
              have hp0_path : some p0.loc.path ≠ some path :=
                hp ▸ hr.hothers_pend_path p0 (List.mem_of_find?_eq_some hfd)
              simp only [List.filter_append]
              congr 1; congr 1
              rw [List.filter_eq_self]
              intro p hp'
              have hp_path : p.loc.path = path := ownPend_all_path parse path h p hp'
              have hne : p.loc ≠ p0.loc := fun heq => hp0_path (by rw [← heq, hp_path])
              simp [hne]
          | ok f ts e =>
            simp only [hp, bne_iff_ne, ne_eq, Option.some.injEq] at hoth
            simp only [opWF, fileWF, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwf
            simp only [specStep]
            cases htk : ticketPathOk h.others.tickets k f with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨fun _ => ⟨rfl, rfl⟩, trivial⟩
            | true =>
              simp only [↓reduceIte]
              refine ⟨fun note => ?_, rfl⟩
              simp only [SameFor, State.applyOwn, List.filter_append]
              constructor
              · have hr_ne : (if isUtf8 h.shown then (entriesOf parse path (bodyOf h.shown)).map (·.task) else []).filter
                    (fun t => t.loc.path != f) =
                    if isUtf8 h.shown then (entriesOf parse path (bodyOf h.shown)).map (·.task) else [] := by
                  rw [List.filter_eq_self]; intro t ht
                  simp [tasksOf_all_path parse path h.shown t ht, Ne.symm hoth]
                rw [hr_ne]
                by_cases hfn : f = note
                · subst hfn
                  have hr_nil : (if isUtf8 h.shown then (entriesOf parse path (bodyOf h.shown)).map (·.task) else []).filter
                      (fun t => t.loc.path == f) = [] := by
                    rw [List.filter_eq_nil_iff]; intro t ht
                    simp [tasksOf_all_path parse path h.shown t ht, Ne.symm hoth]
                  simp [hr_nil]
                · have hts_nil : ts.filter (fun t => t.loc.path == note) = [] := by
                    rw [List.filter_eq_nil_iff]; intro t ht; simp [hwf.1 t ht, hfn]
                  simp [hts_nil]
              · have hown_keep : ∀ p ∈ ownPend parse path h,
                    p.id ≠ k ∧ remapPending f e ts p = some p := by
                  intro p hp'
                  obtain ⟨q, hq, hfq⟩ := List.mem_filterMap.1 hp'
                  have hq_asked : q ∈ h.asked := (List.mem_filter.1 (List.mem_filter.1 hq).1).1
                  have hq_ref : q.refreshes = h.refreshes := beq_iff_eq.1 (List.mem_filter.1 hq).2
                  have hp_path : p.loc.path = path := ownPend_all_path parse path h p hp'
                  have hne_pf : p.loc.path ≠ f := by rw [hp_path]; exact Ne.symm hoth
                  refine ⟨fun heq => ?_, by unfold remapPending remapPendingWith; simp [hne_pf]⟩
                  cases hqw : q.want with
                  | undo _ => rw [hqw] at hfq; cases hfq
                  | act today' a' =>
                    rw [hqw] at hfq
                    cases hbind : (h.whereIs parse q h.shown).bind _ with
                    | none => rw [hbind] at hfq; cases hfq
                    | some t =>
                      rw [hbind] at hfq; simp only [Option.map_some, Option.some.injEq] at hfq
                      have hq_id : q.id = k := by rw [← hfq] at heq; exact heq
                      have hren : q.renames = h.renames := hr.hasked_ref_ren q hq_asked hq_ref
                      have hmem_t : (k, path) ∈ h.others.tickets := by
                        rw [← hq_id]
                        exact hr.hact_tkt q hq_asked (by simp [hqw, Want.isAct]) hren path hp
                      have htk_p : ticketPathOk h.others.tickets k path = true := by
                        rw [← hq_id]; exact hr.htkt_asked q hq_asked hren path hp
                      unfold ticketPathOk at htk htk_p
                      cases hfd : h.others.tickets.find? (fun t => t.1 == k) with
                      | none =>
                        have := List.find?_eq_none.1 hfd (k, path) hmem_t
                        simp at this
                      | some tk =>
                        rw [hfd] at htk htk_p
                        exact hoth ((beq_iff_eq.1 htk).symm.trans (beq_iff_eq.1 htk_p))
                change (((h.others.pending.filter (fun p => p.id != k) ++ (ownPend parse path h).filter (fun p => p.id != k)).filterMap
                    (remapPending f e ts))).filter (fun p => p.loc.path == note) =
                  ((h.others.pending.filter (fun p => p.id != k)).filterMap (remapPending f e ts)).filter (fun p => p.loc.path == note) ++
                  (ownPend parse path h).filter (fun p => p.loc.path == note)
                rw [List.filterMap_append, List.filter_append]
                congr 1; congr 1
                have hfilt_id : (ownPend parse path h).filter (fun p => p.id != k) = ownPend parse path h := by
                  rw [List.filter_eq_self]
                  intro p hp'; simp [(hown_keep p hp').1]
                have hfm_id : (ownPend parse path h).filterMap (remapPending f e ts) = ownPend parse path h := by
                  have haux : ∀ (l : List Pending), (∀ p ∈ l, remapPending f e ts p = some p) →
                      l.filterMap (remapPending f e ts) = l := by
                    intro l; induction l with
                    | nil => intro _; rfl
                    | cons x xs ih =>
                      intro hl
                      simp only [List.filterMap_cons, hl x List.mem_cons_self]
                      exact congrArg (x :: ·) (ih (fun p hp' => hl p (List.mem_cons_of_mem _ hp')))
                  exact haux _ (fun p hp' => (hown_keep p hp').2)
                rw [hfilt_id, hfm_id]
    have h1 := sameAgenda_specStep hr.hagenda (agenda_pending_nodup hr) op
    have h2 : SameAgenda (specStep s.agenda op)
        (({ h with others := specStep h.others op } : History).agenda parse) := by
      rw [sameAgenda_iff] at h1 hspec_comm ⊢
      exact ⟨fun note => ⟨(h1.1 note).1.trans (hspec_comm.1 note).1,
        (h1.1 note).2.trans (hspec_comm.1 note).2⟩, h1.2.trans hspec_comm.2⟩
    have hoth_disk : ∀ t ∈ (specStep h.others op).disk, some t.loc.path ≠ h.path := by
      cases op with
      | date _ => exact hr.hothers_disk
      | act loc a =>
        simp only [specStep]
        cases actOn true true h.others.display h.others.today loc a <;> exact hr.hothers_disk
      | file f ts =>
        simp only [specStep, State.applyFile]
        intro t ht
        rcases List.mem_append.1 ht with ht1 | ht2
        · exact hr.hothers_disk t (List.mem_filter.1 ht1).1
        · simp only [opWF, fileWF, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwf
          rw [hwf.1 t ht2]
          simpa using hoth
      | resolve k o =>
        cases o with
        | fail => exact hr.hothers_disk
        | ok f ts e =>
          simp only [specStep]
          split
          · simp only [State.applyOwn]
            intro t ht
            rcases List.mem_append.1 ht with ht1 | ht2
            · exact hr.hothers_disk t (List.mem_filter.1 ht1).1
            · simp only [opWF, fileWF, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwf
              rw [hwf.1 t ht2]
              simpa using hoth
          · exact hr.hothers_disk
    have hoth_pend : (∀ p ∈ (specStep h.others op).pending, some p.loc.path ≠ h.path) ∧
        (∀ p ∈ (specStep h.others op).pending, p.id < (specStep h.others op).nextId) ∧
        (((specStep h.others op).pending.map (·.id)).Nodup) ∧
        (∀ p ∈ (specStep h.others op).pending, ∀ q ∈ h.asked, p.id ≠ q.id) := by
      cases op with
      | date _ => exact ⟨hr.hothers_pend_path, hr.hothers_pend_id, hr.hothers_pend_nd, hr.hothers_pend_disj⟩
      | file f ts =>
        simp only [specStep, State.applyFile]
        exact ⟨fun p hp => hr.hothers_pend_path p (List.mem_filter.1 hp).1,
          fun p hp => hr.hothers_pend_id p (List.mem_filter.1 hp).1,
          hr.hothers_pend_nd.sublist (List.Sublist.map _ List.filter_sublist),
          fun p hp => hr.hothers_pend_disj p (List.mem_filter.1 hp).1⟩
      | act loc a =>
        simp only [specStep]
        cases actOn true true h.others.display h.others.today loc a with
        | refused _ => exact ⟨hr.hothers_pend_path, hr.hothers_pend_id, hr.hothers_pend_nd, hr.hothers_pend_disj⟩
        | updated t' =>
          refine ⟨fun p hp => ?_, fun p hp => ?_, ?_, fun p hp q hq => ?_⟩
          · rcases List.mem_append.1 hp with hp1 | hp2
            · exact hr.hothers_pend_path p hp1
            · simp only [List.mem_singleton] at hp2; subst hp2; simpa using hoth
          · rcases List.mem_append.1 hp with hp1 | hp2
            · exact Nat.lt_succ_of_lt (hr.hothers_pend_id p hp1)
            · simp only [List.mem_singleton] at hp2; subst hp2; exact Nat.lt_succ_self _
          · rw [List.map_append, List.map_singleton, List.nodup_append]
            refine ⟨hr.hothers_pend_nd, List.pairwise_singleton _ _, fun x hx y hy heq => ?_⟩
            simp only [List.mem_singleton] at hy; subst hy; subst heq
            obtain ⟨p, hp, hpeq⟩ := List.mem_map.1 hx
            have := hr.hothers_pend_id p hp
            omega
          · rcases List.mem_append.1 hp with hp1 | hp2
            · exact hr.hothers_pend_disj p hp1 q hq
            · simp only [List.mem_singleton] at hp2; subst hp2
              exact Nat.ne_of_gt (hr.hasked_id q hq)
      | resolve k o =>
        cases o with
        | fail =>
          simp only [specStep, dropFrom]
          cases h.others.pending.find? (fun p => p.id == k) with
          | none => exact ⟨hr.hothers_pend_path, hr.hothers_pend_id, hr.hothers_pend_nd, hr.hothers_pend_disj⟩
          | some _ =>
            exact ⟨fun p hp => hr.hothers_pend_path p (List.mem_filter.1 hp).1,
              fun p hp => hr.hothers_pend_id p (List.mem_filter.1 hp).1,
              hr.hothers_pend_nd.sublist (List.Sublist.map _ List.filter_sublist),
              fun p hp => hr.hothers_pend_disj p (List.mem_filter.1 hp).1⟩
        | ok f ts e =>
          simp only [specStep]
          split
          · simp only [State.applyOwn]
            have hrm : ∀ p p', remapPending f e ts p = some p' → p'.id = p.id ∧ p'.loc.path = p.loc.path := by
              intro p p' hr'
              unfold remapPending remapPendingWith at hr'
              by_cases hpf : p.loc.path = f
              · rw [ite_eq_right (by simp [hpf])] at hr'
                cases hm : e.remap p.loc.offset with
                | none => simp [hm] at hr'
                | some o =>
                  simp only [hm] at hr'
                  cases hfd : ts.find? (fun x => x.loc == ⟨f, o⟩) with
                  | none => simp [hfd] at hr'
                  | some x =>
                    simp only [hfd] at hr'; split at hr'
                    · cases hr'; exact ⟨rfl, hpf.symm⟩
                    · cases hr'
              · rw [ite_eq_left hpf] at hr'; cases hr'; exact ⟨rfl, rfl⟩
            have hsub : (((h.others.pending.filter (fun p => p.id != k)).filterMap
                (remapPending f e ts)).map (·.id)).Sublist (h.others.pending.map (·.id)) := by
              have h1 : ∀ (l : List Pending), ((l.filterMap (remapPending f e ts)).map (·.id)).Sublist (l.map (·.id)) := by
                intro l; induction l with
                | nil => simp
                | cons x xs ih =>
                  simp only [List.filterMap_cons, List.map_cons]
                  cases hx : remapPending f e ts x with
                  | none => exact List.Sublist.cons _ ih
                  | some x' => simp only [List.map_cons, (hrm x x' hx).1]; exact List.Sublist.cons_cons _ ih
              exact (h1 _).trans (List.Sublist.map _ List.filter_sublist)
            refine ⟨fun p hp => ?_, fun p hp => ?_, hr.hothers_pend_nd.sublist hsub, fun p hp q hq => ?_⟩
            · obtain ⟨p0, hp0, hrm0⟩ := List.mem_filterMap.1 hp
              rw [(hrm p0 p hrm0).2]; exact hr.hothers_pend_path p0 (List.mem_filter.1 hp0).1
            · obtain ⟨p0, hp0, hrm0⟩ := List.mem_filterMap.1 hp
              rw [(hrm p0 p hrm0).1]; exact hr.hothers_pend_id p0 (List.mem_filter.1 hp0).1
            · obtain ⟨p0, hp0, hrm0⟩ := List.mem_filterMap.1 hp
              rw [(hrm p0 p hrm0).1]; exact hr.hothers_pend_disj p0 (List.mem_filter.1 hp0).1 q hq
          · exact ⟨hr.hothers_pend_path, hr.hothers_pend_id, hr.hothers_pend_nd, hr.hothers_pend_disj⟩
    have hoth_tkt : (∀ t ∈ (specStep h.others op).tickets, t.1 < (specStep h.others op).nextId) ∧
        (∀ q ∈ h.asked, q.renames = h.renames → ∀ p, h.path = some p →
          ticketPathOk (specStep h.others op).tickets q.id p = true) ∧
        (∀ q ∈ h.asked, q.want.isAct = true → q.renames = h.renames → ∀ p, h.path = some p →
          (q.id, p) ∈ (specStep h.others op).tickets) := by
      cases op with
      | date _ => exact ⟨hr.hothers_tkt, hr.htkt_asked, hr.hact_tkt⟩
      | file _ _ => exact ⟨hr.hothers_tkt, hr.htkt_asked, hr.hact_tkt⟩
      | resolve _ o =>
        cases o with
        | fail => exact ⟨hr.hothers_tkt, hr.htkt_asked, hr.hact_tkt⟩
        | ok _ _ _ => simp only [specStep]; split <;> exact ⟨hr.hothers_tkt, hr.htkt_asked, hr.hact_tkt⟩
      | act loc a =>
        simp only [specStep]
        cases actOn true true h.others.display h.others.today loc a with
        | refused _ => exact ⟨hr.hothers_tkt, hr.htkt_asked, hr.hact_tkt⟩
        | updated _ =>
          refine ⟨fun t ht => ?_, fun q hq hren p hp => ?_, fun q hq hact hren p hp => ?_⟩
          · rcases List.mem_append.1 ht with ht1 | ht2
            · exact Nat.lt_succ_of_lt (hr.hothers_tkt t ht1)
            · simp only [List.mem_singleton] at ht2; subst ht2; exact Nat.lt_succ_self _
          · have hlt := hr.hasked_id q hq
            have htk := hr.htkt_asked q hq hren p hp
            unfold ticketPathOk at htk ⊢
            rw [List.find?_append]
            cases hfd : h.others.tickets.find? (fun t => t.1 == q.id) with
            | some _ => rw [hfd] at htk; exact htk
            | none =>
              simp only [Option.or, List.find?_cons]
              have hne : (h.others.nextId == q.id) = false := by
                cases h1 : (h.others.nextId == q.id)
                · rfl
                · have := beq_iff_eq.1 h1; omega
              simp [hne]
          · exact List.mem_append_left _ (hr.hact_tkt q hq hact hren p hp)
    exact
      { hr with
        hpath := rfl
        hagenda := h2
        hothers_disk := hoth_disk
        hothers_pend_path := hoth_pend.1
        hothers_pend_id := hoth_pend.2.1
        hothers_pend_nd := hoth_pend.2.2.1
        hothers_pend_disj := hoth_pend.2.2.2
        hothers_tkt := hoth_tkt.1
        hasked_id := fun q hq => Nat.lt_of_lt_of_le (hr.hasked_id q hq) hnext_le
        htkt_asked := hoth_tkt.2.1
        hact_tkt := hoth_tkt.2.2 }

end AnthologyWriteback
