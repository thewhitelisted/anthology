import AnthologyWriteback.SessionStepProofs

namespace AnthologyWriteback

open Anthology AnthologyAgenda
open AnthologyParse (Span)

theorem asked_id_eq {h : History} (hpw : (h.asked.map (·.id)).Pairwise (· < ·))
    {a b : Asked} (ha : a ∈ h.asked) (hb : b ∈ h.asked) (hid : a.id = b.id) : a = b := by
  have hnd := pairwise_lt_nodup hpw
  generalize h.asked = l at hnd ha hb
  induction l with
  | nil => simp at ha
  | cons u us ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (List.mem_map.2 ⟨b, hb', hid.symm⟩) hnd.1
    · exact absurd (List.mem_map.2 ⟨a, ha', hid⟩) hnd.1
    · exact ih hnd.2 ha' hb'

theorem done_id_eq {s : Session} (hnd : (s.done.map (·.id)).Nodup)
    {a b : Done} (ha : a ∈ s.done) (hb : b ∈ s.done) (hid : a.id = b.id) : a = b := by
  generalize s.done = l at hnd ha hb
  induction l with
  | nil => simp at ha
  | cons u us ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (List.mem_map.2 ⟨b, hb', hid.symm⟩) hnd.1
    · exact absurd (List.mem_map.2 ⟨a, ha', hid⟩) hnd.1
    · exact ih hnd.2 ha' hb'

theorem queue_mem_iff_waiting {parse : Parser} {s : Session} {h : History} (hr : Rel parse s h) :
    (∀ sq ∈ s.queue, ∃ hq ∈ h.waiting, JobMatches parse h sq hq) ∧
    (∀ hq ∈ h.waiting, ∃ sq ∈ s.queue, JobMatches parse h sq hq) := by
  constructor
  · intro sq hsq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hsq
    have hi' : i < h.waiting.length := hr.hqueue_len ▸ hi
    refine ⟨h.waiting[i], List.getElem_mem hi', hr.hqueue_zip (s.queue[i], h.waiting[i]) ?_⟩
    have := List.getElem_mem (l := s.queue.zip h.waiting) (n := i) (by simp [hr.hqueue_len]; exact hi')
    simpa [List.getElem_zip] using this
  · intro hq hhq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hhq
    have hi' : i < s.queue.length := hr.hqueue_len.symm ▸ hi
    refine ⟨s.queue[i], List.getElem_mem hi', hr.hqueue_zip (s.queue[i], h.waiting[i]) ?_⟩
    have := List.getElem_mem (l := s.queue.zip h.waiting) (n := i) (by simp [hr.hqueue_len]; exact hi)
    simpa [List.getElem_zip] using this

theorem undoable_matches_canUndo {parse : Parser} {s : Session} {h : History} (hr : Rel parse s h)
    (id : Nat) :
    (s.undoable id = none ∧ h.asked.find? (fun q => q.id == id && h.canUndo q) = none) ∨
    ∃ stored hq, s.undoable id = some stored ∧
      h.asked.find? (fun q => q.id == id && h.canUndo q) = some hq ∧
      hq ∈ h.asked ∧ hq.id = id ∧ hq.want.isAct = true ∧
      StoredFor parse h hq stored ∧
      stored.bind (lineNow s.held) = h.whereIs parse hq h.shown := by
  have hqw := queue_mem_iff_waiting hr
  have hline_eq : ∀ (hq : Asked) (stored : Option Stored),
      StoredFor parse h hq stored →
      stored.bind (lineNow s.held) = h.whereIs parse hq h.shown := by
    intro hq stored hsf
    cases stored with
    | none => simp only [Option.bind_none]; exact (hsf h.shown).symm
    | some st =>
      simp only [Option.bind_some, hr.hheld]
      rw [lineNow_eq_acrossOutsideEdits hsf.1 h.shown, hsf.2 h.shown]
  have hany_iff : s.queue.any (fun q => q.job == .undo id) = true ↔
      ∃ o ∈ h.waiting, o.want = .undo id := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨sq, hsq, hjob⟩
      obtain ⟨hq, hhq, hjm⟩ := hqw.1 sq hsq
      have hjb : sq.job = .undo id := beq_iff_eq.1 hjob
      unfold JobMatches at hjm
      rw [hjb] at hjm
      cases hw : hq.want with
      | act _ _ => rw [hw] at hjm; exact False.elim hjm.2.2.2.2
      | undo id' =>
        rw [hw] at hjm
        exact ⟨hq, hhq, by rw [hw, hjm.2.2.2.2]⟩
    · rintro ⟨hq, hhq, hw⟩
      obtain ⟨sq, hsq, hjm⟩ := hqw.2 hq hhq
      unfold JobMatches at hjm
      rw [hw] at hjm
      cases hjb : sq.job with
      | act _ _ _ => rw [hjb] at hjm; exact False.elim hjm.2.2.2.2
      | undo id' =>
        rw [hjb] at hjm
        exact ⟨sq, hsq, by simp [hjb, hjm.2.2.2.2]⟩
  cases hu : s.undoable id with
  | none =>
    left; refine ⟨rfl, ?_⟩
    rw [List.find?_eq_none]
    intro hq hhq hpred
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    obtain ⟨hqid, hcan⟩ := hpred
    unfold History.canUndo at hcan
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, Bool.or_eq_true,
      List.contains_eq_mem, decide_eq_true_eq] at hcan
    obtain ⟨⟨hact, hnot_fail⟩, hundos⟩ := hcan
    have hno_wait_undo : s.queue.any (fun q => q.job == .undo id) = false := by
      cases ha : s.queue.any (fun q => q.job == .undo id) with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨o, ho, how⟩ := hany_iff.1 ha
        have ho_asked : o ∈ h.asked := (List.mem_filter.1 ho).1
        rcases hundos o ho_asked with hne | hfail
        · exact hne (by rw [how, hqid])
        · have hall := (List.mem_filter.1 ho).2
          have := List.all_eq_true.1 hall (o.id, none) hfail
          simp at this
    unfold Session.undoable at hu
    rw [hno_wait_undo] at hu
    simp only [Bool.false_eq_true, ↓reduceIte] at hu
    by_cases hwait : hq ∈ h.waiting
    · obtain ⟨sq, hsq, hjm⟩ := hqw.2 hq hwait
      cases hjb : sq.job with
      | undo _ =>
        unfold JobMatches at hjm
        rw [hjb] at hjm
        cases hw : hq.want with
        | act _ _ => rw [hw] at hjm; exact hjm.2.2.2.2
        | undo _ => rw [hw] at hact; cases hact
      | act st today a =>
        have hsq_id : sq.id = id := hjm.1.trans hqid
        have hfs : (s.queue.findSome? (fun q => match q.job with
            | .act stored _ _ => if q.id = id then some (some stored) else none
            | .undo _ => none)).isSome = true := by
          cases hf : s.queue.findSome? (fun q => match q.job with
              | .act stored _ _ => if q.id = id then some (some stored) else none
              | .undo _ => none) with
          | some _ => rfl
          | none =>
            have := List.findSome?_eq_none_iff.1 hf sq hsq
            simp [hjb, hsq_id] at this
        generalize hfg : s.queue.findSome? (fun q => match q.job with
            | .act stored _ _ => if q.id = id then some (some stored) else none
            | .undo _ => none) = fs at hu hfs
        cases fs with
        | none => cases hfs
        | some _ => cases hu
    · have hex_res : ∃ rc, (hq.id, some rc) ∈ h.results := by
        unfold History.waiting at hwait
        rw [List.mem_filter] at hwait
        have hnot_all : h.results.all (fun x => x.1 != hq.id) = false := by
          cases ha : h.results.all (fun x => x.1 != hq.id) with
          | false => rfl
          | true => exact absurd ⟨hhq, ha⟩ hwait
        rw [List.all_eq_false] at hnot_all
        obtain ⟨x, hx, hxb⟩ := hnot_all
        have hx1 : x.1 = hq.id := by
          cases heq : (x.1 == hq.id) with
          | true => exact beq_iff_eq.1 heq
          | false => simp [bne, heq] at hxb
        cases hx2 : x.2 with
        | none =>
          have hxe : x = (hq.id, none) := Prod.ext hx1 hx2
          rw [hxe] at hx
          exact absurd rfl (hnot_fail _ hx)
        | some rc =>
          have hxe : x = (hq.id, some rc) := Prod.ext hx1 hx2
          rw [hxe] at hx
          exact ⟨rc, hx⟩
      obtain ⟨rc, hrc⟩ := hex_res
      have hlk : h.results.lookup hq.id = some (some rc) := lookup_of_mem_nodup hr.hres_nd hrc
      obtain ⟨x, hx, hxid, _⟩ := hr.hdone.2.2 hq hhq hact rc hlk (fun o ho how => by
        rcases hundos o ho with hne | hfail
        · exact absurd how hne
        · exact Or.inr hfail)
      have hfd : (s.done.find? (fun x => x.id == id)).isSome = true := by
        cases hf : s.done.find? (fun x => x.id == id) with
        | some _ => rfl
        | none =>
          have := List.find?_eq_none.1 hf x hx
          simp [hxid, hqid] at this
      cases hf1 : s.queue.findSome? _ with
      | some _ => rw [hf1] at hu; cases hu
      | none =>
        rw [hf1] at hu
        cases hf2 : s.done.find? (fun x => x.id == id) with
        | none => rw [hf2] at hfd; cases hfd
        | some _ => rw [hf2] at hu; cases hu
  | some stored =>
    right
    unfold Session.undoable at hu
    cases hany : s.queue.any (fun q => q.job == .undo id) with
    | true => rw [hany] at hu; simp at hu
    | false =>
      rw [hany] at hu
      simp only [Bool.false_eq_true, ↓reduceIte] at hu
      have hno_wait_undo : ∀ o ∈ h.waiting, o.want ≠ .undo id := by
        intro o ho how
        have := hany_iff.2 ⟨o, ho, how⟩
        rw [hany] at this; cases this
      have hex_hq : ∃ hq ∈ h.asked, hq.id = id ∧ hq.want.isAct = true ∧
          h.canUndo hq = true ∧ StoredFor parse h hq stored := by
        generalize hfg : s.queue.findSome? (fun q => match q.job with
            | .act stored _ _ => if q.id = id then some (some stored) else none
            | .undo _ => none) = fs at hu
        cases fs with
        | some os =>
          dsimp only [Option.or] at hu
          have hos : os = stored := Option.some.inj hu
          subst hos
          have haux : ∀ (l : List Queued),
              l.findSome? (fun q => match q.job with
                | .act stored _ _ => if q.id = id then some (some stored) else none
                | .undo _ => none) = some os →
              ∃ sq ∈ l, sq.id = id ∧ ∃ st today a, sq.job = .act st today a ∧ os = some st := by
            intro l; induction l with
            | nil => intro h0; cases h0
            | cons x xs ih =>
              intro h0; simp only [List.findSome?_cons] at h0
              cases hxj : x.job with
              | undo _ => rw [hxj] at h0; obtain ⟨sq, hm, r⟩ := ih h0; exact ⟨sq, List.mem_cons_of_mem _ hm, r⟩
              | act st today a =>
                rw [hxj] at h0
                by_cases hxi : x.id = id
                · simp only [hxi, ↓reduceIte] at h0; cases h0
                  exact ⟨x, List.mem_cons_self, hxi, st, today, a, hxj, rfl⟩
                · simp only [hxi, ↓reduceIte] at h0
                  obtain ⟨sq, hm, r⟩ := ih h0; exact ⟨sq, List.mem_cons_of_mem _ hm, r⟩
          obtain ⟨sq, hsq, hsqid, st, today, a, hsqj, rfl⟩ := haux s.queue hfg
          obtain ⟨hq, hhq, hjm⟩ := hqw.1 sq hsq
          have hq_asked : hq ∈ h.asked := (List.mem_filter.1 hhq).1
          have hq_not_res : h.results.all (fun x => x.1 != hq.id) = true := (List.mem_filter.1 hhq).2
          have hqid : hq.id = id := hjm.1.symm.trans hsqid
          unfold JobMatches at hjm
          rw [hsqj] at hjm
          cases hqw' : hq.want with
          | undo _ => rw [hqw'] at hjm; exact False.elim hjm.2.2.2.2
          | act today' a' =>
            rw [hqw'] at hjm
            refine ⟨hq, hq_asked, hqid, by simp [hqw', Want.isAct], ?_, hjm.2.2.2.2.2.2⟩
            unfold History.canUndo
            simp only [hqw', Want.isAct, Bool.true_and, Bool.and_eq_true, List.all_eq_true,
              bne_iff_ne, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq]
            refine ⟨fun x hx heq => ?_, fun o ho => ?_⟩
            · have := List.all_eq_true.1 hq_not_res x hx
              rw [heq] at this; simp at this
            · by_cases how : o.want = .undo hq.id
              · right
                have ho_nw : o ∉ h.waiting := fun hw => hno_wait_undo o hw (hqid ▸ how)
                unfold History.waiting at ho_nw
                rw [List.mem_filter] at ho_nw
                have hnot_all : h.results.all (fun x => x.1 != o.id) = false := by
                  cases ha : h.results.all (fun x => x.1 != o.id) with
                  | false => rfl
                  | true => exact absurd ⟨ho, ha⟩ ho_nw
                rw [List.all_eq_false] at hnot_all
                obtain ⟨x, hx, hxb⟩ := hnot_all
                have hx1 : x.1 = o.id := by
                  cases heq : (x.1 == o.id) with
                  | true => exact beq_iff_eq.1 heq
                  | false => simp [bne, heq] at hxb
                cases hx2 : x.2 with
                | none =>
                  have hxe : x = (o.id, none) := Prod.ext hx1 hx2
                  rw [← hxe]; exact hx
                | some rc' =>
                  exfalso
                  have hxe : x = (o.id, some rc') := Prod.ext hx1 hx2
                  rw [hxe] at hx
                  obtain ⟨rc, hrc⟩ := hr.hundo_ok_after o ho hq.id rc' how hx
                  have := List.all_eq_true.1 hq_not_res (hq.id, some rc) hrc
                  simp at this
              · exact Or.inl how
        | none =>
          dsimp only [Option.or] at hu
          cases hfd : s.done.find? (fun x => x.id == id) with
          | none => rw [hfd] at hu; cases hu
          | some x =>
            rw [hfd] at hu
            simp only [Option.map_some, Option.some.injEq] at hu
            subst hu
            have hxm : x ∈ s.done := List.mem_of_find?_eq_some hfd
            have hxid : x.id = id := beq_iff_eq.1 (by simpa using List.find?_some hfd)
            obtain ⟨hq, hq_asked, hqid, hact, hlk, hsf, hundos⟩ := hr.hdone.2.1 x hxm
            refine ⟨hq, hq_asked, hqid.trans hxid, hact, ?_, hsf⟩
            unfold History.canUndo
            simp only [hact, Bool.true_and, Bool.and_eq_true, List.all_eq_true, bne_iff_ne,
              Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq]
            refine ⟨fun y hy heq => ?_, fun o ho => ?_⟩
            · rw [heq] at hy
              have hlk2 := lookup_of_mem_nodup hr.hres_nd hy
              rw [hqid] at hlk2; rw [hlk] at hlk2; cases hlk2
            · by_cases how : o.want = .undo hq.id
              · right
                rw [hqid] at how
                rcases hundos o ho how with hw | hfail
                · exact absurd (hxid ▸ how) (hno_wait_undo o hw)
                · exact hfail
              · exact Or.inl how
      obtain ⟨hq, hq_asked, hqid, hact, hcan, hsf⟩ := hex_hq
      have hfd_h : h.asked.find? (fun q => q.id == id && h.canUndo q) = some hq := by
        cases hf : h.asked.find? (fun q => q.id == id && h.canUndo q) with
        | none =>
          have := List.find?_eq_none.1 hf hq hq_asked
          simp [hqid, hcan] at this
        | some q' =>
          have hqm := List.mem_of_find?_eq_some hf
          have hfs := List.find?_some hf
          simp only [Bool.and_eq_true, beq_iff_eq] at hfs
          have hqeq : q' = hq := asked_id_eq hr.hasked_pw hqm hq_asked (hfs.1.trans hqid.symm)
          rw [hqeq]
      exact ⟨stored, hq, rfl, hfd_h, hq_asked, hqid, hact, hsf, hline_eq hq stored hsf⟩

theorem rel_step_undo {parse : Parser} {s : Session} {h : History} (hr : Rel parse s h)
    (id : Nat) :
    Rel parse (step {} parse s (.undo id)) (History.next parse h (.undo id)) := by
  obtain ⟨htoday, htickets, hnext⟩ := rel_meta hr
  simp only [step, History.next, hr.hpath]
  rcases undoable_matches_canUndo hr id with ⟨hu, hf⟩ | ⟨stored, hq, hu, hf, hq_asked, hqid, hact, hsf, hln⟩
  · rw [hu, hf]; exact hr
  · rw [hu, hf]
    dsimp only
    let hq_new : Asked := ⟨h.others.nextId, .undo id, h.renames, h.shown,
      h.whereIs parse hq h.shown, h.refreshes, h.writes.length⟩
    have hasked_id_new : ∀ q ∈ h.asked ++ [hq_new], q.id < h.others.nextId + 1 := fun q hq' => by
      rcases List.mem_append.1 hq' with h1 | h2
      · exact Nat.lt_succ_of_lt (hr.hasked_id q h1)
      · simp only [List.mem_singleton] at h2; subst h2; exact Nat.lt_succ_self _
    have hcan : h.canUndo hq = true := by
      have hfs := List.find?_some hf
      simp only [Bool.and_eq_true] at hfs
      exact hfs.2
    have hundos_old : ∀ o ∈ h.asked, o.want = .undo id → (o.id, none) ∈ h.results := by
      unfold History.canUndo at hcan
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne,
        List.contains_eq_mem, decide_eq_true_eq] at hcan
      intro o ho how
      rcases hcan.2 o ho with hne | hfail
      · exact absurd (hqid ▸ how) hne
      · exact hfail
    cases hp : h.path with
    | none =>
      simp only [Option.isNone_none, ↓reduceIte, History.ask, Want.isAct, hp,
        Bool.false_eq_true, List.append_nil, History.answer]
      let h_mid : History := ⟨none, h.disk, h.shown,
        { h.others with nextId := h.others.nextId + 1 },
        h.renames, h.refreshes, h.asked ++ [hq_new], h.writes, h.results⟩
      have hwait_old : h.waiting = [] := hr.hnone_wait hp
      have hwait_next : h_mid.waiting = [hq_new] := by
        unfold History.waiting
        dsimp only [h_mid]
        rw [List.filter_append]
        have h1 : h.asked.filter (fun q => h.results.all (fun x => x.1 != q.id)) = [] := hwait_old
        rw [h1, List.nil_append, List.filter_cons, List.filter_nil]
        have hall : h.results.all (fun x => x.1 != h.others.nextId) = true := by
          rw [List.all_eq_true]; intro x hx
          obtain ⟨q, hq', hid⟩ := hr.hres_asked x hx
          have := hr.hasked_id q hq'; simp only [bne_iff_ne, ne_eq]; omega
        simp [hq_new, hall]
      have hwait_final : (h_mid.answer [hq_new] none).waiting = [] := by
        rw [waiting_answer, hwait_next]; simp
      have hres_nd' : ((h.results ++ [(h.others.nextId, (none : Option Receipt))]).map (·.1)).Nodup := by
        rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hr.hres_nd, List.pairwise_singleton _ _, fun a ha b hb heq => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb; subst heq
        obtain ⟨x, hx, hxa⟩ := List.mem_map.1 ha
        obtain ⟨q, hq', hqid'⟩ := hr.hres_asked x hx
        have := hr.hasked_id q hq'; omega
      have hnext_eq : h_mid.waiting.map (fun q => (q.id, (none : Option Receipt))) =
          [(h.others.nextId, none)] := by
        rw [hwait_next]; rfl
      change Rel parse
        (Session.mk none s.disk s.held { s.agenda with nextId := s.agenda.nextId + 1 }
          s.refreshes s.queue s.done s.saves (s.told ++ [(s.agenda.nextId, false)]))
        (h_mid.answer h_mid.waiting none)
      refine
        { hpath := rfl
          hdisk := hr.hdisk
          hheld := hr.hheld
          href := hr.href
          hsaves := hr.hsaves
          htold := by
            rw [hr.htold]
            unfold History.told History.answer
            dsimp only [h_mid]
            rw [hnext_eq, List.map_append, List.map_singleton, hnext]
            rfl
          hagenda := by
            obtain ⟨hfor, _⟩ := (sameAgenda_iff s.agenda (h.agenda parse)).1 hr.hagenda
            rw [sameAgenda_iff]
            refine ⟨fun note => ?_, ?_⟩
            · have h1 := hfor note
              unfold History.agenda at h1 ⊢
              rw [hp] at h1
              exact h1
            · unfold History.agenda History.answer; simp [h_mid, htoday, htickets, hnext]
          hothers_disk := fun t ht => by dsimp only [History.answer, h_mid]; rw [← hp]; exact hr.hothers_disk t ht
          hothers_pend_path := fun p hp' => by dsimp only [History.answer, h_mid]; rw [← hp]; exact hr.hothers_pend_path p hp'
          hothers_pend_id := fun p hp' => Nat.lt_succ_of_lt (hr.hothers_pend_id p hp')
          hothers_pend_nd := hr.hothers_pend_nd
          hothers_pend_disj := fun p hp' q hq' => by
            rcases List.mem_append.1 hq' with h1 | h2
            · exact hr.hothers_pend_disj p hp' q h1
            · simp only [List.mem_singleton] at h2; subst h2
              exact Nat.ne_of_lt (hr.hothers_pend_id p hp')
          hothers_tkt := fun t ht => Nat.lt_succ_of_lt (hr.hothers_tkt t ht)
          hasked_id := hasked_id_new
          hasked_pw := by
            dsimp only [History.answer, h_mid]
            rw [List.map_append, List.map_singleton]
            exact pairwise_lt_append hr.hasked_pw (fun x hx => by
              obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hx; exact hr.hasked_id q hq')
          hasked_ren := fun q hq' => by
            rcases List.mem_append.1 hq' with h1 | h2
            · exact hr.hasked_ren q h1
            · simp only [List.mem_singleton] at h2; subst h2; exact Nat.le_refl _
          hasked_ref := fun q hq' => by
            rcases List.mem_append.1 hq' with h1 | h2
            · exact hr.hasked_ref q h1
            · simp only [List.mem_singleton] at h2; subst h2; exact Nat.le_refl _
          hasked_wr := fun q hq' => by
            rcases List.mem_append.1 hq' with h1 | h2
            · exact hr.hasked_wr q h1
            · simp only [List.mem_singleton] at h2; subst h2; exact Nat.le_refl _
          hres_asked := fun x hx => by
            dsimp only [History.answer, h_mid] at hx
            rw [hnext_eq] at hx
            rcases List.mem_append.1 hx with h1 | h2
            · obtain ⟨q, hq', hqid'⟩ := hr.hres_asked x h1
              exact ⟨q, List.mem_append_left _ hq', hqid'⟩
            · simp only [List.mem_singleton] at h2; subst h2
              exact ⟨hq_new, List.mem_append_right _ List.mem_cons_self, rfl⟩
          hres_nd := by dsimp only [History.answer, h_mid]; rw [hnext_eq]; exact hres_nd'
          hundo_after := fun o ho id' hu' => by
            rcases List.mem_append.1 ho with h1 | h2
            · obtain ⟨q, hq', hqid', hact', hlt⟩ := hr.hundo_after o h1 id' hu'
              exact ⟨q, List.mem_append_left _ hq', hqid', hact', hlt⟩
            · simp only [List.mem_singleton] at h2; subst h2
              cases hu'
              exact ⟨hq, List.mem_append_left _ hq_asked, hqid, hact, hr.hasked_id hq hq_asked⟩
          hundo_live := fun o1 ho1 o2 ho2 id' hu1 hu2 hlt => by
            dsimp only [History.answer, h_mid]
            rw [hnext_eq]
            rcases List.mem_append.1 ho1 with h1 | h1
            · rcases List.mem_append.1 ho2 with h2 | h2
              · exact List.mem_append_left _ (hr.hundo_live o1 h1 o2 h2 id' hu1 hu2 hlt)
              · simp only [List.mem_singleton] at h2; subst h2
                cases hu2
                exact List.mem_append_left _ (hundos_old o1 h1 hu1)
            · simp only [List.mem_singleton] at h1; subst h1
              rcases List.mem_append.1 ho2 with h2 | h2
              · have := hr.hasked_id o2 h2; dsimp only [hq_new] at hlt; omega
              · simp only [List.mem_singleton] at h2; subst h2; omega
          hundo_ok_after := fun o ho id' rc' hu' hmem => by
            dsimp only [History.answer, h_mid] at hmem ⊢
            rw [hnext_eq] at hmem ⊢
            rcases List.mem_append.1 hmem with h1 | h2
            · rcases List.mem_append.1 ho with ho1 | ho2
              · obtain ⟨rc, hrc⟩ := hr.hundo_ok_after o ho1 id' rc' hu' h1
                exact ⟨rc, List.mem_append_left _ hrc⟩
              · simp only [List.mem_singleton] at ho2; subst ho2
                obtain ⟨q, hq', hqid'⟩ := hr.hres_asked _ h1
                have := hr.hasked_id q hq'; dsimp only [hq_new] at hqid'; omega
            · simp only [List.mem_singleton] at h2
              have := (Prod.mk.inj h2).2; cases this
          htkt_asked := fun _ _ _ _ h0 => by cases h0
          hasked_ref_ren := fun q hq' href' => by
            rcases List.mem_append.1 hq' with h1 | h2
            · exact hr.hasked_ref_ren q h1 href'
            · simp only [List.mem_singleton] at h2; subst h2; rfl
          hact_tkt := fun _ _ _ _ _ h0 => by cases h0
          hwhere_ref := fun q hq' href' => by
            rcases List.mem_append.1 hq' with h1 | h2
            · exact hr.hwhere_ref q h1 href'
            · simp only [List.mem_singleton] at h2; subst h2
              right; unfold History.whereIs; simp only [History.answer, h_mid, hq_new, List.drop_length]
              cases h.whereIs parse hq h.shown with
              | none => rfl
              | some n => simp [whereIsIt, acrossOutsideEdits]
          hnone_wait := fun _ => by rw [hwait_next]; exact hwait_final
          hqueue_len := by
            have hql := hr.hqueue_len
            rw [hwait_old] at hql
            rw [hwait_next, hwait_final]; exact hql
          hqueue_zip := fun p hp' => by
            have hql := hr.hqueue_len
            rw [hwait_old] at hql
            cases hsq : s.queue with
            | nil => rw [hsq] at hp'; simp at hp'
            | cons _ _ => rw [hsq] at hql; simp at hql
          hdone := by
            refine ⟨hr.hdone.1, fun x hx => ?_, fun q hq' hact' rc hlk hall => ?_⟩
            · obtain ⟨q, hq', hqid', hact', hlk, hsf', hu'⟩ := hr.hdone.2.1 x hx
              refine ⟨q, List.mem_append_left _ hq', hqid', hact', lookup_append_left hlk, hsf', fun o ho huo => ?_⟩
              dsimp only [History.answer, h_mid]
              rw [hnext_eq]
              rcases List.mem_append.1 ho with ho1 | ho2
              · rcases hu' o ho1 huo with hw | hres
                · rw [hwait_old] at hw; cases hw
                · exact Or.inr (List.mem_append_left _ hres)
              · simp only [List.mem_singleton] at ho2; subst ho2
                exact Or.inr (List.mem_append_right _ List.mem_cons_self)
            · rcases List.mem_append.1 hq' with hq1 | hq2
              · have hlk_old : h.results.lookup q.id = some (some rc) := by
                  have hmem := mem_of_lookup_eq_some hlk
                  dsimp only [History.answer, h_mid] at hmem
                  rw [hnext_eq] at hmem
                  rcases List.mem_append.1 hmem with h1 | h2
                  · exact lookup_of_mem_nodup hr.hres_nd h1
                  · simp only [List.mem_singleton] at h2
                    have := (Prod.mk.inj h2).2; cases this
                exact hr.hdone.2.2 q hq1 hact' rc hlk_old (fun o ho huo => by
                  rcases hall o (List.mem_append_left _ ho) huo with hw | hres
                  · rw [hwait_next, hwait_final] at hw; cases hw
                  · dsimp only [History.answer, h_mid] at hres
                    rw [hnext_eq] at hres
                    rcases List.mem_append.1 hres with h1 | h2
                    · exact Or.inr h1
                    · simp only [List.mem_singleton] at h2
                      have := hr.hasked_id o ho
                      have hoid := (Prod.mk.inj h2).1; omega)
              · simp only [List.mem_singleton] at hq2; subst hq2; cases hact' }
    | some path =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, History.ask, Want.isAct,
        hp, List.append_nil]
      let h' : History := ⟨some path, h.disk, h.shown,
        { h.others with nextId := h.others.nextId + 1 },
        h.renames, h.refreshes, h.asked ++ [hq_new], h.writes, h.results⟩
      have hwait_new : h'.waiting = h.waiting ++ [hq_new] := by
        unfold History.waiting
        simp only [h', List.filter_append, List.filter_cons, List.filter_nil]
        have hall : h.results.all (fun x => x.1 != h.others.nextId) = true := by
          rw [List.all_eq_true]; intro x hx
          obtain ⟨q, hq', hid⟩ := hr.hres_asked x hx
          have := hr.hasked_id q hq'; simp only [bne_iff_ne, ne_eq]; omega
        simp [hq_new, hall]
      have hown_eq : ownPend parse path h' = ownPend parse path h := by
        unfold ownPend
        rw [hwait_new, List.filter_append, List.filter_cons, List.filter_nil]
        simp only [h', hq_new, beq_self_eq_true, ↓reduceIte, List.filterMap_append,
          List.filterMap_cons, List.filterMap_nil, List.append_nil]
        rfl
      refine
        { hpath := rfl
          hdisk := hr.hdisk
          hheld := hr.hheld
          href := hr.href
          hsaves := hr.hsaves
          htold := hr.htold
          hagenda := by
            obtain ⟨hfor, _⟩ := (sameAgenda_iff s.agenda (h.agenda parse)).1 hr.hagenda
            rw [sameAgenda_iff]
            refine ⟨fun note => ?_, ?_⟩
            · have h1 := hfor note
              rw [history_agenda_some parse h path hp] at h1
              change SameFor (fun f => f == note) { s.agenda with nextId := s.agenda.nextId + 1 } (h'.agenda parse)
              rw [history_agenda_some parse h' path rfl, hown_eq]
              exact h1
            · change (s.agenda.today, s.agenda.tickets, s.agenda.nextId + 1) =
                ((h'.agenda parse).today, (h'.agenda parse).tickets, (h'.agenda parse).nextId)
              rw [history_agenda_meta]
              simp [h', htoday, htickets, hnext]
          hothers_disk := fun t ht => by rw [← hp]; exact hr.hothers_disk t ht
          hothers_pend_path := fun p hp' => by rw [← hp]; exact hr.hothers_pend_path p hp'
          hothers_pend_id := fun p hp' => Nat.lt_succ_of_lt (hr.hothers_pend_id p hp')
          hothers_pend_nd := hr.hothers_pend_nd
          hothers_pend_disj := fun p hp' q hq' => by
            rcases List.mem_append.1 hq' with h1 | h2
            · exact hr.hothers_pend_disj p hp' q h1
            · simp only [List.mem_singleton] at h2; subst h2
              exact Nat.ne_of_lt (hr.hothers_pend_id p hp')
          hothers_tkt := fun t ht => Nat.lt_succ_of_lt (hr.hothers_tkt t ht)
          hasked_id := hasked_id_new
          hasked_pw := by
            rw [List.map_append, List.map_singleton]
            exact pairwise_lt_append hr.hasked_pw (fun x hx => by
              obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hx; exact hr.hasked_id q hq')
          hasked_ren := fun q hq' => by
            rcases List.mem_append.1 hq' with h1 | h2
            · exact hr.hasked_ren q h1
            · simp only [List.mem_singleton] at h2; subst h2; exact Nat.le_refl _
          hasked_ref := fun q hq' => by
            rcases List.mem_append.1 hq' with h1 | h2
            · exact hr.hasked_ref q h1
            · simp only [List.mem_singleton] at h2; subst h2; exact Nat.le_refl _
          hasked_wr := fun q hq' => by
            rcases List.mem_append.1 hq' with h1 | h2
            · exact hr.hasked_wr q h1
            · simp only [List.mem_singleton] at h2; subst h2; exact Nat.le_refl _
          hres_asked := fun x hx => by
            obtain ⟨q, hq', hqid'⟩ := hr.hres_asked x hx
            exact ⟨q, List.mem_append_left _ hq', hqid'⟩
          hres_nd := hr.hres_nd
          hundo_after := fun o ho id' hu' => by
            rcases List.mem_append.1 ho with h1 | h2
            · obtain ⟨q, hq', hqid', hact', hlt⟩ := hr.hundo_after o h1 id' hu'
              exact ⟨q, List.mem_append_left _ hq', hqid', hact', hlt⟩
            · simp only [List.mem_singleton] at h2; subst h2
              cases hu'
              exact ⟨hq, List.mem_append_left _ hq_asked, hqid, hact, hr.hasked_id hq hq_asked⟩
          hundo_live := fun o1 ho1 o2 ho2 id' hu1 hu2 hlt => by
            rcases List.mem_append.1 ho1 with h1 | h1
            · rcases List.mem_append.1 ho2 with h2 | h2
              · exact hr.hundo_live o1 h1 o2 h2 id' hu1 hu2 hlt
              · simp only [List.mem_singleton] at h2; subst h2
                cases hu2; exact hundos_old o1 h1 hu1
            · simp only [List.mem_singleton] at h1; subst h1
              rcases List.mem_append.1 ho2 with h2 | h2
              · have := hr.hasked_id o2 h2; dsimp only [hq_new] at hlt; omega
              · simp only [List.mem_singleton] at h2; subst h2; omega
          hundo_ok_after := fun o ho id' rc' hu' hmem => by
            rcases List.mem_append.1 ho with h1 | h2
            · exact hr.hundo_ok_after o h1 id' rc' hu' hmem
            · simp only [List.mem_singleton] at h2; subst h2
              obtain ⟨q, hq', hqid'⟩ := hr.hres_asked _ hmem
              have := hr.hasked_id q hq'; dsimp only [hq_new] at hqid'; omega
          htkt_asked := fun q hq' hren p' hp' => by
            simp only [Option.some.injEq] at hp'; subst hp'
            rcases List.mem_append.1 hq' with h1 | h2
            · exact hr.htkt_asked q h1 hren path hp
            · simp only [List.mem_singleton] at h2; subst h2
              unfold ticketPathOk
              have hnone : h.others.tickets.find? (fun t => t.1 == h.others.nextId) = none := by
                rw [List.find?_eq_none]
                intro t ht; simp only [beq_iff_eq]; exact Nat.ne_of_lt (hr.hothers_tkt t ht)
              rw [hnone]
          hasked_ref_ren := fun q hq' href' => by
            rcases List.mem_append.1 hq' with h1 | h2
            · exact hr.hasked_ref_ren q h1 href'
            · simp only [List.mem_singleton] at h2; subst h2; rfl
          hact_tkt := fun q hq' hact' hren p' hp' => by
            simp only [Option.some.injEq] at hp'; subst hp'
            rcases List.mem_append.1 hq' with h1 | h2
            · exact hr.hact_tkt q h1 hact' hren path hp
            · simp only [List.mem_singleton] at h2; subst h2; cases hact'
          hwhere_ref := fun q hq' href' => by
            rcases List.mem_append.1 hq' with h1 | h2
            · exact hr.hwhere_ref q h1 href'
            · simp only [List.mem_singleton] at h2; subst h2
              right
              change (h.whereIs parse hq h.shown).bind (fun n => whereIsIt parse h.shown n h.shown (h.writes.drop h.writes.length)) =
                h.whereIs parse hq h.shown
              rw [List.drop_length]
              cases h.whereIs parse hq h.shown with
              | none => rfl
              | some n => simp [whereIsIt, acrossOutsideEdits]
          hnone_wait := fun h0 => by cases h0
          hqueue_len := by
            change (s.queue ++ _).length = h'.waiting.length
            rw [hwait_new, List.length_append, List.length_append, hr.hqueue_len]; rfl
          hqueue_zip := by
            change ∀ p ∈ (s.queue ++ _).zip h'.waiting, JobMatches parse h' p.1 p.2
            rw [hwait_new, List.zip_append hr.hqueue_len]
            intro p hp'
            rcases List.mem_append.1 hp' with h1 | h2
            · exact hr.hqueue_zip p h1
            · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at h2
              subst h2
              exact ⟨hnext, hr.href, hln, (decide_eq_false (Nat.lt_irrefl h.renames)).symm, rfl⟩
          hdone := by
            refine ⟨hr.hdone.1, fun x hx => ?_, fun q hq' hact' rc hlk hall => ?_⟩
            · obtain ⟨q, hq', hqid', hact', hlk, hsf', hu'⟩ := hr.hdone.2.1 x hx
              refine ⟨q, List.mem_append_left _ hq', hqid', hact', hlk, hsf', fun o ho huo => ?_⟩
              rcases List.mem_append.1 ho with ho1 | ho2
              · rcases hu' o ho1 huo with hw | hres
                · left; change o ∈ h'.waiting; rw [hwait_new]; exact List.mem_append_left _ hw
                · exact Or.inr hres
              · simp only [List.mem_singleton] at ho2; subst ho2
                left; change hq_new ∈ h'.waiting; rw [hwait_new]; exact List.mem_append_right _ List.mem_cons_self
            · rcases List.mem_append.1 hq' with hq1 | hq2
              · exact hr.hdone.2.2 q hq1 hact' rc hlk (fun o ho huo => by
                  rcases hall o (List.mem_append_left _ ho) huo with hw | hres
                  · change o ∈ h'.waiting at hw; rw [hwait_new] at hw
                    rcases List.mem_append.1 hw with hw1 | hw2
                    · exact Or.inl hw1
                    · simp only [List.mem_singleton] at hw2
                      have := hr.hasked_id o ho; rw [hw2] at this; dsimp only [hq_new] at this; omega
                  · exact Or.inr hres)
              · simp only [List.mem_singleton] at hq2; subst hq2; cases hact' }

theorem finish_eq_after_noticed {parse : Parser} {path : Nat} {s : Session}
    (hsp : s.path = some path) (hne : s.held ≠ s.disk)
    (first : Queued) (rest : List Queued) (attempt : Option Result)
    (hbase : (attempt.getD (stopped s.disk .notFound)).base = s.disk) :
    finish {} parse path s first rest s.disk attempt =
      finish {} parse path (step {} parse s .noticed) first rest s.disk attempt := by
  let r := attempt.getD (stopped s.disk .notFound)
  have hrb : r.base = s.disk := hbase
  simp only [step, hsp, finish]
  have hne1 : ¬ s.held = r.base := by rw [hrb]; exact hne
  have heq2 : s.disk = r.base := hrb.symm
  have hnext_eq : (specStep s.agenda (.file path (tasksOf parse path s.disk))).nextId = s.agenda.nextId := rfl
  have hfeed_eq : feed parse path s.held (if r.verdict.isWritten = true then ticketFor s.agenda first else first.id) r =
      Op.file path (tasksOf parse path s.disk) ::
        feed parse path s.disk (if r.verdict.isWritten = true then ticketFor s.agenda first else first.id) r := by
    unfold feed
    rw [ite_eq_right hne1, ite_eq_left heq2, hrb]
    rfl
  have htick_eq : ticketFor (specStep s.agenda (.file path (tasksOf parse path s.disk))) first =
      ticketFor s.agenda first := by
    unfold ticketFor; simp [hnext_eq]
  have hag_eq : ∀ (st : State) (n : Nat),
      specStep { st with nextId := n } (.file path (tasksOf parse path s.disk)) =
        { specStep st (.file path (tasksOf parse path s.disk)) with nextId := n } := fun _ _ => rfl
  simp only [htick_eq, hnext_eq]
  congr 1
  · rw [hfeed_eq, List.cons_append, List.foldl_cons, hag_eq]
  · change (if s.held = r.base then s.refreshes else s.refreshes + 1) =
      if s.disk = r.base then s.refreshes + 1 else s.refreshes + 1 + 1
    rw [hrb, ite_eq_right hne, ite_eq_left rfl]

end AnthologyWriteback
