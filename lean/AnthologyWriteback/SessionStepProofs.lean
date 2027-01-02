import AnthologyWriteback.SessionProofs

namespace AnthologyWriteback

open Anthology AnthologyAgenda
open AnthologyParse (Span)

theorem applyAction_text {cd cf : Bool} {today : Date} {x t' : Task} {a : Action}
    (h : applyAction cd cf today x a = .updated t') : t'.text = x.text := by
  cases a with
  | done =>
    dsimp only [applyAction] at h
    cases hru : x.rule with
    | none => rw [hru] at h; dsimp only at h; rw [← Local.updated.inj h]
    | some _ =>
      rw [hru] at h; dsimp only at h; split at h
      · cases h
      · rw [← Local.updated.inj h]
  | defer _ => dsimp only [applyAction] at h; rw [← Local.updated.inj h]
  | deferDay =>
    dsimp only [applyAction] at h; split at h
    · cases h
    · rw [← Local.updated.inj h]
  | cancel => dsimp only [applyAction] at h; rw [← Local.updated.inj h]
  | setRepeat _ _ => dsimp only [applyAction] at h; rw [← Local.updated.inj h]
  | setDue _ => dsimp only [applyAction] at h; rw [← Local.updated.inj h]
  | removeInvalid =>
    dsimp only [applyAction] at h; split at h
    · cases h
    · rw [← Local.updated.inj h]
  | removeRepeat =>
    dsimp only [applyAction] at h; split at h
    · rw [← Local.updated.inj h]
    · cases h

theorem replayAt_text (ps : List Pending) (l : Loc) (x : Task) :
    (replayAt ps l x).text = x.text := by
  unfold replayAt
  induction ps generalizing x with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldl_cons]
    split
    · rw [ih]
      unfold replayOne
      split
      · rfl
      · cases ha : applyAction true true p.today x p.action with
        | refused _ => rfl
        | updated t' => exact applyAction_text ha
    · exact ih x

theorem find?_display_tasksOf {parse : Parser} {path : Nat} {h : History} {offset : Nat}
    (hp : h.path = some path)
    (hoth : ∀ t ∈ h.others.disk, some t.loc.path ≠ h.path) :
    ((h.agenda parse).display.find? (fun x => x.loc == ⟨path, offset⟩)).map
        (fun x => (x.loc, x.text)) =
      ((tasksOf parse path h.shown).find? (fun t => t.loc == ⟨path, offset⟩)).map
        (fun t => (t.loc, t.text)) := by
  rw [history_agenda_some parse h path hp]
  unfold State.display
  have hoth_nil : (h.others.disk.map (fun x => replayAt (h.others.pending ++ ownPend parse path h) x.loc x)).find?
      (fun x => x.loc == ⟨path, offset⟩) = none := by
    rw [List.find?_eq_none]
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    rw [replayAt_loc]
    simp only [beq_iff_eq]
    intro heq
    exact hoth t ht (by rw [hp, congrArg Loc.path heq])
  rw [List.map_append, List.find?_append, hoth_nil]
  simp only [Option.or]
  generalize h.others.pending ++ ownPend parse path h = ps
  induction (tasksOf parse path h.shown) with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.find?_cons, replayAt_loc]
    cases hbeq : (t.loc == ⟨path, offset⟩) with
    | true => simp [replayAt_loc, replayAt_text]
    | false => exact ih

theorem rel_step_click {parse : Parser} {s : Session} {h : History} (hr : Rel parse s h)
    (offset : Nat) (a : Action) :
    Rel parse (step {} parse s (.click offset a)) (History.next parse h (.click offset a)) := by
  cases hp : h.path with
  | none =>
    have hsp : s.path = none := hr.hpath.trans hp
    simp only [step, History.next, hsp, hp]
    exact hr
  | some path =>
    have hsp : s.path = some path := hr.hpath.trans hp
    obtain ⟨htoday, htickets, hnext⟩ := rel_meta hr
    have hact_eq := sameAgenda_actOn hr.hagenda ⟨path, offset⟩ a
    have htoday_h : (h.agenda parse).today = h.others.today := by
      rw [history_agenda_some parse h path hp]
    rw [htoday_h] at hact_eq
    simp only [step, History.next, hsp, hp]
    cases hact : actOn true true (h.agenda parse).display h.others.today ⟨path, offset⟩ a with
    | refused why =>
      have hspec : specStep s.agenda (.act ⟨path, offset⟩ a) = s.agenda := by
        simp only [specStep, hact_eq, hact]
      simp only [hspec, ↓reduceIte]
      exact hr
    | updated t' =>
      have hspec : specStep s.agenda (.act ⟨path, offset⟩ a) =
          { s.agenda with
            pending := s.agenda.pending ++ [⟨s.agenda.nextId, ⟨path, offset⟩, a, s.agenda.today, t'.text⟩]
            tickets := s.agenda.tickets ++ [(s.agenda.nextId, path)]
            nextId := s.agenda.nextId + 1 } := by
        simp only [specStep, hact_eq, hact]
      have hne : s.agenda.nextId + 1 ≠ s.agenda.nextId := by omega
      simp only [hspec, hne, ↓reduceIte, History.ask, Want.isAct, Option.toList_some, List.map_cons,
        List.map_nil, hp]
      have hfd_disp : ∃ x, (h.agenda parse).display.find? (fun x => x.loc == ⟨path, offset⟩) = some x ∧
          applyAction true true h.others.today x a = .updated t' := by
        unfold actOn at hact
        cases hfd : (h.agenda parse).display.find? (fun x => x.loc == ⟨path, offset⟩) with
        | none => rw [hfd] at hact; cases hact
        | some x =>
          rw [hfd] at hact
          dsimp only at hact
          split at hact
          · cases hact
          · exact ⟨x, rfl, hact⟩
      obtain ⟨disp_x, hfd_x, happly_x⟩ := hfd_disp
      have hfd_rows_map := find?_display_tasksOf (parse := parse) hp hr.hothers_disk (offset := offset)
      rw [hfd_x] at hfd_rows_map
      cases hfd_r : (tasksOf parse path h.shown).find? (fun t => t.loc == ⟨path, offset⟩) with
      | none => rw [hfd_r] at hfd_rows_map; cases hfd_rows_map
      | some t0 =>
        rw [hfd_r] at hfd_rows_map
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfd_rows_map
        have ht0_mem : t0 ∈ tasksOf parse path h.shown := List.mem_of_find?_eq_some hfd_r
        have ht0_loc : t0.loc = ⟨path, offset⟩ := beq_iff_eq.1 (by simpa using List.find?_some hfd_r)
        have ht0_text : t0.text = t'.text := by
          rw [← hfd_rows_map.2, applyAction_text happly_x]
        have hutf : isUtf8 h.shown = true := by
          unfold tasksOf at ht0_mem
          cases hu : isUtf8 h.shown with
          | true => rfl
          | false => simp [hu] at ht0_mem
        have he0 : ∃ e0 ∈ entriesOf parse path (bodyOf h.shown), e0.task = t0 := by
          unfold tasksOf at ht0_mem
          simp only [hutf, ↓reduceIte] at ht0_mem
          exact List.mem_map.1 ht0_mem
        obtain ⟨e0, he0_mem, he0_task⟩ := he0
        have he0_off : e0.offset = offset := by
          show e0.task.loc.offset = offset
          rw [he0_task, ht0_loc]
        have his_off : IsLineAt (bodyOf h.shown) offset (lineAt (bodyOf h.shown) offset) := by
          have hl := entry_line he0_mem
          rw [he0_off] at hl
          rw [(isLineAt_is_lineAt hl).2]
          exact hl
        have hfd_ln : (tasksOf parse path h.shown).find?
            (fun t => lineNumber h.shown t.loc.offset == lineNumber h.shown offset) = some t0 := by
          have hcongr : ∀ t ∈ tasksOf parse path h.shown,
              (lineNumber h.shown t.loc.offset == lineNumber h.shown offset) =
                (t.loc == ⟨path, offset⟩) := by
            intro t ht
            unfold tasksOf at ht
            simp only [hutf, ↓reduceIte] at ht
            obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
            have he_line := entry_line he
            have he_path := ((entry_is_its_whole_line_proof parse path (bodyOf h.shown)).2 e he).1
            rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
            show lineNumber h.shown e.offset = lineNumber h.shown offset ↔ e.task.loc = ⟨path, offset⟩
            rw [lineNumber_inj_of_isLineAt he_line his_off]
            constructor
            · intro ho
              cases hl : e.task.loc with
              | mk p' o' =>
                simp only [Facts.offset, hl] at he_path ho
                rw [he_path, ho]
            · intro hl; exact congrArg Loc.offset hl
          have haux : ∀ (l : List Task),
              (∀ t ∈ l, (lineNumber h.shown t.loc.offset == lineNumber h.shown offset) =
                (t.loc == ⟨path, offset⟩)) →
              l.find? (fun t => lineNumber h.shown t.loc.offset == lineNumber h.shown offset) =
                l.find? (fun t => t.loc == ⟨path, offset⟩) := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons x xs ih =>
              intro hl
              simp only [List.find?_cons, hl x List.mem_cons_self]
              cases (x.loc == ⟨path, offset⟩) with
              | true => rfl
              | false => exact ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
          rw [haux (tasksOf parse path h.shown) hcongr, hfd_r]
        let hq_new : Asked := ⟨h.others.nextId, .act h.others.today a, h.renames, h.shown,
          some (lineNumber h.shown offset), h.refreshes, h.writes.length⟩
        let h' : History := ⟨some path, h.disk, h.shown,
          { h.others with
            tickets := h.others.tickets ++ [(h.others.nextId, path)]
            nextId := h.others.nextId + 1 },
          h.renames, h.refreshes, h.asked ++ [hq_new], h.writes, h.results⟩
        have hwait_new : h'.waiting = h.waiting ++ [hq_new] := by
          unfold History.waiting
          simp only [h', List.filter_append, List.filter_cons, List.filter_nil]
          have hall : h.results.all (fun x => x.1 != h.others.nextId) = true := by
            rw [List.all_eq_true]
            intro x hx
            obtain ⟨q, hq, hqid⟩ := hr.hres_asked x hx
            have hlt := hr.hasked_id q hq
            simp only [bne_iff_ne, ne_eq]; omega
          simp [hq_new, hall]
        have hwhere_new : ∀ now, h'.whereIs parse hq_new now =
            acrossOutsideEdits h.shown (lineNumber h.shown offset) now := by
          intro now
          unfold History.whereIs
          simp only [h', hq_new, List.drop_length, Option.bind_some, whereIsIt]
        have hown_new : ownPend parse path h' =
            ownPend parse path h ++ [⟨h.others.nextId, ⟨path, offset⟩, a, h.others.today, t'.text⟩] := by
          unfold ownPend
          rw [hwait_new, List.filter_append, List.filter_cons, List.filter_nil]
          simp only [h', hq_new, beq_self_eq_true, ↓reduceIte, List.filterMap_append,
            List.filterMap_cons, List.filterMap_nil]
          congr 1
          have hwh_self : h'.whereIs parse hq_new h.shown = some (lineNumber h.shown offset) := by
            rw [hwhere_new h.shown]; simp [acrossOutsideEdits]
          change (match Want.act h.others.today a with
            | .act today' a' => ((h'.whereIs parse hq_new h.shown).bind (fun n =>
                (tasksOf parse path h.shown).find? (fun (t : Task) => lineNumber h.shown t.loc.offset == n))).map
                (fun (t : Task) => Pending.mk hq_new.id t.loc a' today' t.text)
            | .undo _ => none).toList = _
          rw [hwh_self]
          simp only [Option.bind_some, hfd_ln, Option.map_some, Option.toList_some, hq_new,
            ht0_loc, ht0_text]
        have hag_eq : SameAgenda (specStep s.agenda (.act ⟨path, offset⟩ a)) (h'.agenda parse) := by
          have h1 := sameAgenda_specStep hr.hagenda (agenda_pending_nodup hr) (.act ⟨path, offset⟩ a)
          have h2 : specStep (h.agenda parse) (.act ⟨path, offset⟩ a) = h'.agenda parse := by
            rw [history_agenda_some parse h' path rfl]
            simp only [specStep, htoday_h, hact]
            rw [history_agenda_some parse h path hp, hown_new]
            simp only [h', List.append_assoc]
          rw [h2] at h1
          exact h1
        refine
          { hpath := rfl
            hdisk := hr.hdisk
            hheld := hr.hheld
            href := hr.href
            hsaves := hr.hsaves
            htold := hr.htold
            hagenda := by rw [← hspec]; exact hag_eq
            hothers_disk := fun t ht => by rw [← hp]; exact hr.hothers_disk t ht
            hothers_pend_path := fun p hp' => by rw [← hp]; exact hr.hothers_pend_path p hp'
            hothers_pend_id := fun p hp' => Nat.lt_succ_of_lt (hr.hothers_pend_id p hp')
            hothers_pend_nd := hr.hothers_pend_nd
            hothers_pend_disj := fun p hp' q hq => by
              rcases List.mem_append.1 hq with hq1 | hq2
              · exact hr.hothers_pend_disj p hp' q hq1
              · simp only [List.mem_singleton] at hq2; subst hq2
                exact Nat.ne_of_lt (hr.hothers_pend_id p hp')
            hothers_tkt := fun t ht => by
              rcases List.mem_append.1 ht with ht1 | ht2
              · exact Nat.lt_succ_of_lt (hr.hothers_tkt t ht1)
              · simp only [List.mem_singleton] at ht2; subst ht2; exact Nat.lt_succ_self _
            hasked_id := fun q hq => by
              rcases List.mem_append.1 hq with hq1 | hq2
              · exact Nat.lt_succ_of_lt (hr.hasked_id q hq1)
              · simp only [List.mem_singleton] at hq2; subst hq2; exact Nat.lt_succ_self _
            hasked_pw := by
              rw [List.map_append, List.map_singleton]
              exact pairwise_lt_append hr.hasked_pw (fun x hx => by
                obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx; exact hr.hasked_id q hq)
            hasked_ren := fun q hq => by
              rcases List.mem_append.1 hq with hq1 | hq2
              · exact hr.hasked_ren q hq1
              · simp only [List.mem_singleton] at hq2; subst hq2; exact Nat.le_refl _
            hasked_ref := fun q hq => by
              rcases List.mem_append.1 hq with hq1 | hq2
              · exact hr.hasked_ref q hq1
              · simp only [List.mem_singleton] at hq2; subst hq2; exact Nat.le_refl _
            hasked_wr := fun q hq => by
              rcases List.mem_append.1 hq with hq1 | hq2
              · exact hr.hasked_wr q hq1
              · simp only [List.mem_singleton] at hq2; subst hq2; exact Nat.le_refl _
            hres_asked := fun x hx => by
              obtain ⟨q, hq, hqid⟩ := hr.hres_asked x hx
              exact ⟨q, List.mem_append_left _ hq, hqid⟩
            hres_nd := hr.hres_nd
            hundo_after := fun o ho id hu => by
              rcases List.mem_append.1 ho with ho1 | ho2
              · obtain ⟨q, hq, hqid, hact', hlt⟩ := hr.hundo_after o ho1 id hu
                exact ⟨q, List.mem_append_left _ hq, hqid, hact', hlt⟩
              · simp only [List.mem_singleton] at ho2; subst ho2; cases hu
            hundo_live := fun o1 ho1 o2 ho2 id hu1 hu2 hlt => by
              rcases List.mem_append.1 ho1 with h1 | h1
              · rcases List.mem_append.1 ho2 with h2 | h2
                · exact hr.hundo_live o1 h1 o2 h2 id hu1 hu2 hlt
                · simp only [List.mem_singleton] at h2; subst h2; cases hu2
              · simp only [List.mem_singleton] at h1; subst h1; cases hu1
            hundo_ok_after := fun o ho id rc' hu hmem => by
              rcases List.mem_append.1 ho with ho1 | ho2
              · exact hr.hundo_ok_after o ho1 id rc' hu hmem
              · simp only [List.mem_singleton] at ho2; subst ho2; cases hu
            htkt_asked := fun q hq hren p' hp' => by
              simp only [Option.some.injEq] at hp'; subst hp'
              rcases List.mem_append.1 hq with hq1 | hq2
              · have htk := hr.htkt_asked q hq1 hren path hp
                have hlt := hr.hasked_id q hq1
                unfold ticketPathOk at htk ⊢
                rw [List.find?_append]
                cases hfd : h.others.tickets.find? (fun t => t.1 == q.id) with
                | some _ => rw [hfd] at htk; exact htk
                | none =>
                  simp only [Option.or, List.find?_cons]
                  have hne' : (h.others.nextId == q.id) = false := by
                    cases hb : (h.others.nextId == q.id); rfl; have := beq_iff_eq.1 hb; omega
                  simp [hne']
              · simp only [List.mem_singleton] at hq2; subst hq2
                unfold ticketPathOk
                have hnone : h.others.tickets.find? (fun t => t.1 == h.others.nextId) = none := by
                  rw [List.find?_eq_none]
                  intro t ht; simp only [beq_iff_eq]; exact Nat.ne_of_lt (hr.hothers_tkt t ht)
                rw [List.find?_append, hnone]
                simp
            hasked_ref_ren := fun q hq href' => by
              rcases List.mem_append.1 hq with hq1 | hq2
              · exact hr.hasked_ref_ren q hq1 href'
              · simp only [List.mem_singleton] at hq2; subst hq2; rfl
            hact_tkt := fun q hq hact' hren p' hp' => by
              simp only [Option.some.injEq] at hp'; subst hp'
              rcases List.mem_append.1 hq with hq1 | hq2
              · exact List.mem_append_left _ (hr.hact_tkt q hq1 hact' hren path hp)
              · simp only [List.mem_singleton] at hq2; subst hq2
                exact List.mem_append_right _ List.mem_cons_self
            hwhere_ref := fun q hq href' => by
              rcases List.mem_append.1 hq with hq1 | hq2
              · exact hr.hwhere_ref q hq1 href'
              · simp only [List.mem_singleton] at hq2; subst hq2
                right; rw [hwhere_new h.shown]; simp [acrossOutsideEdits]
            hnone_wait := fun h0 => by cases h0
            hqueue_len := by
              change (s.queue ++ _).length = h'.waiting.length
              rw [hwait_new, List.length_append, List.length_append, hr.hqueue_len]
              rfl
            hqueue_zip := by
              change ∀ p ∈ (s.queue ++ _).zip h'.waiting, JobMatches parse h' p.1 p.2
              rw [hwait_new, List.zip_append hr.hqueue_len]
              intro p hp'
              rcases List.mem_append.1 hp' with hp1 | hp2
              · exact hr.hqueue_zip p hp1
              · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp2
                subst hp2
                refine ⟨hnext, hr.href, by rw [hr.hheld], (decide_eq_false (Nat.lt_irrefl h.renames)).symm, htoday, rfl, ?_⟩
                refine ⟨⟨rfl, by rw [hr.hheld]; exact his_off⟩, fun now => ?_⟩
                rw [hwhere_new now, hr.hheld]
                rfl
            hdone := by
              refine ⟨hr.hdone.1, fun x hx => ?_, fun q hq hact' rc hlk hall => ?_⟩
              · obtain ⟨q, hq, hqid, hact', hlk, hsf, hu⟩ := hr.hdone.2.1 x hx
                refine ⟨q, List.mem_append_left _ hq, hqid, hact', hlk, hsf, fun o ho huo => ?_⟩
                rcases List.mem_append.1 ho with ho1 | ho2
                · rcases hu o ho1 huo with hw | hres
                  · left; change o ∈ h'.waiting; rw [hwait_new]; exact List.mem_append_left _ hw
                  · exact Or.inr hres
                · simp only [List.mem_singleton] at ho2; subst ho2; cases huo
              · rcases List.mem_append.1 hq with hq1 | hq2
                · exact hr.hdone.2.2 q hq1 hact' rc hlk (fun o ho huo => by
                    rcases hall o (List.mem_append_left _ ho) huo with hw | hres
                    · left
                      change o ∈ h'.waiting at hw
                      rw [hwait_new] at hw
                      rcases List.mem_append.1 hw with hw1 | hw2
                      · exact hw1
                      · simp only [List.mem_singleton] at hw2; subst hw2; cases huo
                    · exact Or.inr hres)
                · simp only [List.mem_singleton] at hq2; subst hq2
                  have hmem := mem_of_lookup_eq_some hlk
                  obtain ⟨q0, hq0, hq0id⟩ := hr.hres_asked _ hmem
                  have := hr.hasked_id q0 hq0; dsimp only [hq_new] at hq0id; omega }

theorem rel_step_renamed {parse : Parser} {s : Session} {h : History} (hr : Rel parse s h)
    (to : Nat) (left : Option Bytes) :
    Rel parse (step {} parse s (.renamed to left)) (History.next parse h (.renamed to left)) := by
  cases hp : h.path with
  | none =>
    have hsp : s.path = none := hr.hpath.trans hp
    simp only [step, History.next, hsp, hp]
    exact hr
  | some path =>
    have hsp : s.path = some path := hr.hpath.trans hp
    obtain ⟨htoday, htickets, hnext⟩ := rel_meta hr
    have hnd := agenda_pending_nodup hr
    have hfa1 := failAll_props s.agenda path hnd
    have hnd1 : ((failAll s.agenda path).pending.map (·.id)).Nodup := by
      rw [hfa1.2.2]; exact hnd.sublist (List.Sublist.map _ List.filter_sublist)
    have hfa2 := failAll_props (failAll s.agenda path) to hnd1
    simp only [step, History.next, hsp, hp]
    let failed := failAll (failAll s.agenda path) to
    let leftRows := left.toList.flatMap (tasksOf parse path)
    let ag1 := reload failed path leftRows
    let ag2 := reload ag1 to (tasksOf parse to s.held)
    have hleft_all : ∀ t ∈ leftRows, t.loc.path = path := by
      intro t ht
      obtain ⟨b, _, htb⟩ := List.mem_flatMap.1 ht
      exact tasksOf_all_path parse path b t htb
    have hfa_disk : failed.disk = s.agenda.disk := hfa2.1.trans hfa1.1
    have hfa_meta : (failed.today, failed.tickets, failed.nextId) =
        (s.agenda.today, s.agenda.tickets, s.agenda.nextId) := hfa2.2.1.trans hfa1.2.1
    have hfa_pend : failed.pending =
        (s.agenda.pending.filter (fun p => p.loc.path != path)).filter (fun p => p.loc.path != to) := by
      rw [hfa2.2.2, hfa1.2.2]
    have hreload_props : ∀ (st : State) (f : Nat) (rows : List Task),
        (∀ t ∈ rows, t.loc.path = f) →
        (∀ note, (reload st f rows).disk.filter (fun t => t.loc.path == note) =
          if f = note then rows else st.disk.filter (fun t => t.loc.path == note)) ∧
        (∀ note, (reload st f rows).pending.filter (fun p => p.loc.path == note) =
          if f = note ∧ st.disk.filter (fun t => t.loc.path == f) ≠ rows then []
          else st.pending.filter (fun p => p.loc.path == note)) ∧
        ((reload st f rows).today, (reload st f rows).tickets, (reload st f rows).nextId) =
          (st.today, st.tickets, st.nextId) := by
      intro st f rows hall
      unfold reload
      by_cases heq : st.disk.filter (fun t => t.loc.path == f) = rows
      · rw [ite_eq_left heq]
        refine ⟨fun note => ?_, fun note => ?_, rfl⟩
        · by_cases hfn : f = note
          · subst hfn; rw [ite_eq_left rfl, heq]
          · rw [ite_eq_right hfn]
        · rw [ite_eq_right (by intro h'; exact h'.2 heq)]
      · rw [ite_eq_right heq]
        simp only [specStep, State.applyFile]
        refine ⟨fun note => ?_, fun note => ?_, trivial⟩
        · rw [List.filter_append, filter_path_ne_and_eq (fun t : Task => t.loc.path) st.disk f note]
          by_cases hfn : f = note
          · subst hfn
            rw [ite_eq_left rfl, ite_eq_left rfl, List.nil_append, List.filter_eq_self.2 (fun t ht => by simp only [beq_iff_eq]; exact hall t ht)]
          · have hr_nil : rows.filter (fun t => t.loc.path == note) = [] := by
              rw [List.filter_eq_nil_iff]; intro t ht; simp only [beq_iff_eq]; rw [hall t ht]; exact hfn
            rw [ite_eq_right hfn, ite_eq_right hfn, hr_nil, List.append_nil]
        · rw [filter_path_ne_and_eq (fun p : Pending => p.loc.path) st.pending f note]
          by_cases hfn : f = note
          · subst hfn; rw [ite_eq_left rfl, ite_eq_left ⟨rfl, heq⟩]
          · rw [ite_eq_right hfn, ite_eq_right (fun h' => hfn h'.1)]
    have hr1 := hreload_props failed path leftRows hleft_all
    have hr2 := hreload_props ag1 to (tasksOf parse to s.held) (tasksOf_all_path parse to s.held)
    have hfor_old := ((sameAgenda_iff s.agenda (h.agenda parse)).1 hr.hagenda).1
    have hoth_d_nil : h.others.disk.filter (fun t => t.loc.path == path) = [] := by
      rw [List.filter_eq_nil_iff]; intro t ht; simp only [beq_iff_eq]
      intro heq; exact hr.hothers_disk t ht (by rw [hp, heq])
    have hoth_p_nil : h.others.pending.filter (fun p => p.loc.path == path) = [] := by
      rw [List.filter_eq_nil_iff]; intro p hp'; simp only [beq_iff_eq]
      intro heq; exact hr.hothers_pend_path p hp' (by rw [hp, heq])
    have hag_new : SameAgenda ag2
        ((History.mk (some to) h.disk h.shown
          { h.others with
            disk := (h.others.disk ++ leftRows).filter (fun t => t.loc.path != to)
            pending := h.others.pending.filter (fun p => p.loc.path != to) }
          (h.renames + 1) (h.refreshes + 1) h.asked h.writes h.results).agenda parse) := by
      rw [sameAgenda_iff]
      refine ⟨fun note => ?_, ?_⟩
      · have hwait_nil : ((History.mk (some to) h.disk h.shown
            { h.others with
              disk := (h.others.disk ++ leftRows).filter (fun t => t.loc.path != to)
              pending := h.others.pending.filter (fun p => p.loc.path != to) }
            (h.renames + 1) (h.refreshes + 1) h.asked h.writes h.results).waiting.filter
            (fun q => q.refreshes == h.refreshes + 1)) = [] := by
          rw [List.filter_eq_nil_iff]; intro q hq
          have := hr.hasked_ref q (List.mem_filter.1 hq).1
          simp only [beq_iff_eq]; omega
        rw [history_agenda_some parse _ to rfl]
        have hown_nil : ownPend parse to (History.mk (some to) h.disk h.shown
            { h.others with
              disk := (h.others.disk ++ leftRows).filter (fun t => t.loc.path != to)
              pending := h.others.pending.filter (fun p => p.loc.path != to) }
            (h.renames + 1) (h.refreshes + 1) h.asked h.writes h.results) = [] := by
          unfold ownPend; rw [hwait_nil]; rfl
        rw [hown_nil, List.append_nil]
        unfold SameFor
        dsimp only
        rw [hr2.1 note, hr2.2.1 note, List.filter_append,
          filter_path_ne_and_eq (fun t : Task => t.loc.path) (h.others.disk ++ leftRows) to note,
          filter_path_ne_and_eq (fun p : Pending => p.loc.path) h.others.pending to note,
          tasksOf_filter_eq parse to note h.shown]
        constructor
        · by_cases htn : to = note
          · subst htn
            simp only [↓reduceIte, List.nil_append, hr.hheld]
          · simp only [htn, ↓reduceIte, List.append_nil, List.filter_append]
            rw [hr1.1 note]
            by_cases hpn : path = note
            · subst hpn
              simp only [↓reduceIte, hoth_d_nil, List.nil_append]
              rw [List.filter_eq_self.2 (fun t ht => by simp only [beq_iff_eq]; exact hleft_all t ht)]
            · simp only [hpn, ↓reduceIte, hfa_disk]
              have hl_nil : leftRows.filter (fun t => t.loc.path == note) = [] := by
                rw [List.filter_eq_nil_iff]; intro t ht; simp only [beq_iff_eq]; rw [hleft_all t ht]; exact hpn
              rw [hl_nil, List.append_nil]
              have hdn := (hfor_old note).1
              rw [history_agenda_some parse h path hp] at hdn
              dsimp only at hdn
              rw [List.filter_append, tasksOf_filter_eq parse path note h.shown,
                ite_eq_right hpn, List.append_nil] at hdn
              exact hdn
        · by_cases htn : to = note
          · subst htn
            rw [ite_eq_left rfl]
            split
            · rfl
            · rw [hr1.2.1 to]
              split
              · rfl
              · rw [hfa_pend, filter_path_ne_and_eq (fun p : Pending => p.loc.path) _ to to,
                  ite_eq_left rfl]
          · rw [ite_eq_right htn, ite_eq_right (by intro h'; exact htn h'.1), hr1.2.1 note]
            by_cases hpn : path = note
            · subst hpn
              rw [hoth_p_nil]
              split
              · rfl
              · rw [hfa_pend, filter_path_ne_and_eq (fun p : Pending => p.loc.path) _ to path,
                  ite_eq_right htn, filter_path_ne_and_eq (fun p : Pending => p.loc.path) s.agenda.pending path path,
                  ite_eq_left rfl]
            · rw [ite_eq_right (by intro h'; exact hpn h'.1), hfa_pend,
                filter_path_ne_and_eq (fun p : Pending => p.loc.path) _ to note, ite_eq_right htn,
                filter_path_ne_and_eq (fun p : Pending => p.loc.path) s.agenda.pending path note, ite_eq_right hpn]
              have hpn' := (hfor_old note).2
              rw [history_agenda_some parse h path hp] at hpn'
              dsimp only at hpn'
              have hop_nil : (ownPend parse path h).filter (fun p => p.loc.path == note) = [] := by
                rw [List.filter_eq_nil_iff]; intro p hp'; simp [ownPend_all_path parse path h p hp', hpn]
              rw [List.filter_append, hop_nil, List.append_nil] at hpn'
              exact hpn'
      · rw [hr2.2.2, hr1.2.2, hfa_meta, history_agenda_meta]
        simp [htoday, htickets, hnext]
    refine
      { hpath := rfl
        hdisk := hr.hdisk
        hheld := hr.hheld
        href := by simp [hr.href]
        hsaves := hr.hsaves
        htold := hr.htold
        hagenda := hag_new
        hothers_disk := fun t ht heq => by
          have hne := (List.mem_filter.1 ht).2
          simp only [Option.some.injEq] at heq
          simp [heq] at hne
        hothers_pend_path := fun p hp' heq => by
          have hne := (List.mem_filter.1 hp').2
          simp only [Option.some.injEq] at heq
          simp [heq] at hne
        hothers_pend_id := fun p hp' => hr.hothers_pend_id p (List.mem_filter.1 hp').1
        hothers_pend_nd := hr.hothers_pend_nd.sublist (List.Sublist.map _ List.filter_sublist)
        hothers_pend_disj := fun p hp' => hr.hothers_pend_disj p (List.mem_filter.1 hp').1
        hothers_tkt := hr.hothers_tkt
        hasked_id := hr.hasked_id
        hasked_pw := hr.hasked_pw
        hasked_ren := fun q hq => Nat.le_succ_of_le (hr.hasked_ren q hq)
        hasked_ref := fun q hq => Nat.le_succ_of_le (hr.hasked_ref q hq)
        hasked_wr := hr.hasked_wr
        hres_asked := hr.hres_asked
        hres_nd := hr.hres_nd
        hundo_after := hr.hundo_after
        hundo_live := hr.hundo_live
        hundo_ok_after := hr.hundo_ok_after
        htkt_asked := fun q hq hren => by dsimp only at hren; have := hr.hasked_ren q hq; omega
        hasked_ref_ren := fun q hq href' => by dsimp only at href'; have := hr.hasked_ref q hq; omega
        hact_tkt := fun q hq _ hren => by dsimp only at hren; have := hr.hasked_ren q hq; omega
        hwhere_ref := fun q hq href' => by dsimp only at href'; have := hr.hasked_ref q hq; omega
        hnone_wait := fun h0 => by cases h0
        hqueue_len := by simp only [List.length_map, hr.hqueue_len]; rfl
        hqueue_zip := fun p hp' => by
          have haux : ∀ (l1 : List Queued) (l2 : List Asked),
              ∀ z ∈ (l1.map (fun q => { q with renamed := true })).zip l2,
                ∃ q0, (q0, z.2) ∈ l1.zip l2 ∧ z.1 = { q0 with renamed := true } := by
            intro l1 l2
            induction l1 generalizing l2 with
            | nil => intro z hz; simp at hz
            | cons a as ih =>
              cases l2 with
              | nil => intro z hz; simp at hz
              | cons b bs =>
                intro z hz
                rcases List.mem_cons.1 hz with rfl | hz'
                · exact ⟨a, List.mem_cons_self, rfl⟩
                · obtain ⟨q0, hm, heq⟩ := ih bs z hz'
                  exact ⟨q0, List.mem_cons_of_mem _ hm, heq⟩
          obtain ⟨q0, hmem0, hq0_eq⟩ := haux s.queue h.waiting p hp'
          have hjm := hr.hqueue_zip (q0, p.2) hmem0
          have hren_lt : p.2.renames < h.renames + 1 :=
            Nat.lt_succ_of_le (hr.hasked_ren p.2 (List.mem_filter.1 (List.of_mem_zip hmem0).2).1)
          rw [hq0_eq]
          refine ⟨hjm.1, hjm.2.1, hjm.2.2.1, (decide_eq_true hren_lt).symm, ?_⟩
          exact hjm.2.2.2.2
        hdone := hr.hdone }

theorem rel_step_deleted {parse : Parser} {s : Session} {h : History} (hr : Rel parse s h)
    (left : Option Bytes) :
    Rel parse (step {} parse s (.deleted left)) (History.next parse h (.deleted left)) := by
  cases hp : h.path with
  | none =>
    have hsp : s.path = none := hr.hpath.trans hp
    simp only [step, History.next, hsp, hp]
    exact hr
  | some path =>
    have hsp : s.path = some path := hr.hpath.trans hp
    obtain ⟨htoday, htickets, hnext⟩ := rel_meta hr
    have hnd := agenda_pending_nodup hr
    simp only [step, History.next, hsp, hp]
    let ops := s.queue.map (fun q => Op.resolve q.id .fail)
    let st1 := ops.foldl specStep s.agenda
    let leftRows := left.toList.flatMap (tasksOf parse path)
    let st2 := reload st1 path leftRows
    have hleft_all : ∀ t ∈ leftRows, t.loc.path = path := by
      intro t ht
      obtain ⟨b, _, htb⟩ := List.mem_flatMap.1 ht
      exact tasksOf_all_path parse path b t htb
    have hst1_eq : st1 = { s.agenda with pending := (s.queue.map (·.id)).foldl dropFrom s.agenda.pending } := by
      show (s.queue.map (fun q => Op.resolve q.id .fail)).foldl specStep s.agenda = _
      rw [show (s.queue.map (fun q => Op.resolve q.id .fail)) =
          ((s.queue.map (·.id)).map (fun id => Op.resolve id .fail)) by rw [List.map_map]; rfl]
      exact foldl_resolve_fail s.agenda (s.queue.map (·.id))
    have hq_ids_eq : s.queue.map (·.id) = h.waiting.map (·.id) := by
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
      exact haux s.queue h.waiting hr.hqueue_len (fun z hz => (hr.hqueue_zip z hz).1)
    have hfor_old := ((sameAgenda_iff s.agenda (h.agenda parse)).1 hr.hagenda).1
    have hoth_d_nil : h.others.disk.filter (fun t => t.loc.path == path) = [] := by
      rw [List.filter_eq_nil_iff]; intro t ht; simp only [beq_iff_eq]
      intro heq; exact hr.hothers_disk t ht (by rw [hp, heq])
    have hoth_p_nil : h.others.pending.filter (fun p => p.loc.path == path) = [] := by
      rw [List.filter_eq_nil_iff]; intro p hp'; simp only [beq_iff_eq]
      intro heq; exact hr.hothers_pend_path p hp' (by rw [hp, heq])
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
        (ps.map (·.id)).Nodup →
        (∀ k ∈ ids, ∀ p ∈ ps, p.id = k → p.loc.path = path) →
        (∀ p ∈ ps, p.loc.path = path → p.id ∈ ids) →
        (ids.foldl dropFrom ps).filter (fun p => p.loc.path == path) = [] := by
      intro ids ps hnd' hids hall_in
      have hstep : ∀ (ks : List Nat) (ps' : List Pending),
          (ps'.map (·.id)).Nodup →
          (∀ k ∈ ks, ∀ p ∈ ps', p.id = k → p.loc.path = path) →
          ∀ k ∈ ks, ∀ p ∈ ks.foldl dropFrom ps', p.id ≠ k := by
        intro ks
        induction ks with
        | nil => intro _ _ _ k hk; simp at hk
        | cons k0 rest ih =>
          intro ps' hnd0 hks k hk p hp'
          have hsub0 : ∀ p ∈ dropFrom ps' k0, p ∈ ps' := by
            intro q hq; unfold dropFrom at hq
            cases hfd : ps'.find? (fun p => p.id == k0) with
            | none => rw [hfd] at hq; exact hq
            | some _ => rw [hfd] at hq; exact (List.mem_filter.1 hq).1
          have hnd1 : ((dropFrom ps' k0).map (·.id)).Nodup := by
            unfold dropFrom
            cases ps'.find? (fun p => p.id == k0) with
            | none => exact hnd0
            | some _ => exact hnd0.sublist (List.Sublist.map _ List.filter_sublist)
          have hnot0 : ∀ q ∈ dropFrom ps' k0, q.id ≠ k0 := by
            intro q hq heq
            unfold dropFrom at hq
            cases hfd : ps'.find? (fun p => p.id == k0) with
            | none =>
              rw [hfd] at hq
              have := List.find?_eq_none.1 hfd q hq; simp [heq] at this
            | some p0 =>
              rw [hfd] at hq
              obtain ⟨hqm, hpred⟩ := List.mem_filter.1 hq
              have hqp : q = p0 := nodup_id_eq hnd0 hqm (List.mem_of_find?_eq_some hfd)
                (heq.trans (beq_iff_eq.1 (by simpa using List.find?_some hfd)).symm)
              subst hqp; simp [heq] at hpred
          have hsub_rest : ∀ q ∈ rest.foldl dropFrom (dropFrom ps' k0), q ∈ dropFrom ps' k0 := by
            have haux : ∀ (ls : List Nat) (qs : List Pending), ∀ q ∈ ls.foldl dropFrom qs, q ∈ qs := by
              intro ls; induction ls with
              | nil => intro _ _ h; exact h
              | cons a as ih' =>
                intro qs q hq
                have := ih' (dropFrom qs a) q hq
                unfold dropFrom at this
                cases hfd : qs.find? (fun p => p.id == a) with
                | none => rw [hfd] at this; exact this
                | some _ => rw [hfd] at this; exact (List.mem_filter.1 this).1
            exact haux rest (dropFrom ps' k0)
          rcases List.mem_cons.1 hk with rfl | hk'
          · exact hnot0 p (hsub_rest p hp')
          · exact ih (dropFrom ps' k0) hnd1 (fun k' hk'' q hq => hks k' (List.mem_cons_of_mem _ hk'') q (hsub0 q hq)) k hk' p hp'
      have hsub_all : ∀ q ∈ ids.foldl dropFrom ps, q ∈ ps := by
        have haux : ∀ (ls : List Nat) (qs : List Pending), ∀ q ∈ ls.foldl dropFrom qs, q ∈ qs := by
          intro ls; induction ls with
          | nil => intro _ _ h; exact h
          | cons a as ih' =>
            intro qs q hq
            have := ih' (dropFrom qs a) q hq
            unfold dropFrom at this
            cases hfd : qs.find? (fun p => p.id == a) with
            | none => rw [hfd] at this; exact this
            | some _ => rw [hfd] at this; exact (List.mem_filter.1 this).1
        exact haux ids ps
      rw [List.filter_eq_nil_iff]
      intro p hp'
      simp only [beq_iff_eq]
      intro hpp
      exact hstep ids ps hnd' hids p.id (hall_in p (hsub_all p hp') hpp) p hp' rfl
    have hids_own : ∀ k ∈ s.queue.map (·.id), ∀ p ∈ s.agenda.pending, p.id = k → p.loc.path = path := by
      intro k hk p hp' hid
      rw [hq_ids_eq] at hk
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hk
      have hq_asked : q ∈ h.asked := (List.mem_filter.1 hq).1
      by_cases hpp : p.loc.path = path
      · exact hpp
      · exfalso
        have hp_in : p ∈ (h.agenda parse).pending.filter (fun x => x.loc.path == p.loc.path) := by
          rw [← (hfor_old p.loc.path).2]; exact List.mem_filter.2 ⟨hp', beq_self_eq_true _⟩
        rw [history_agenda_some parse h path hp] at hp_in
        dsimp only at hp_in
        have hop_nil : (ownPend parse path h).filter (fun x => x.loc.path == p.loc.path) = [] := by
          rw [List.filter_eq_nil_iff]; intro x hx; simp [ownPend_all_path parse path h x hx, Ne.symm hpp]
        rw [List.filter_append, hop_nil, List.append_nil] at hp_in
        exact hr.hothers_pend_disj p (List.mem_filter.1 hp_in).1 q hq_asked hid
    have hall_own_in : ∀ p ∈ s.agenda.pending, p.loc.path = path → p.id ∈ s.queue.map (·.id) := by
      intro p hp' hpp
      rw [hq_ids_eq]
      have hp_in : p ∈ (h.agenda parse).pending.filter (fun x => x.loc.path == path) := by
        rw [← (hfor_old path).2]; exact List.mem_filter.2 ⟨hp', by simp [hpp]⟩
      rw [history_agenda_some parse h path hp] at hp_in
      dsimp only at hp_in
      rw [List.filter_append, hoth_p_nil, List.nil_append] at hp_in
      obtain ⟨q, hq, hfq⟩ := List.mem_filterMap.1 (List.mem_filter.1 hp_in).1
      have hq_wait : q ∈ h.waiting := (List.mem_filter.1 hq).1
      have hpid : p.id = q.id := by
        cases hqw : q.want with
        | undo _ => rw [hqw] at hfq; cases hfq
        | act today' a' =>
          rw [hqw] at hfq
          cases hbind : (h.whereIs parse q h.shown).bind _ with
          | none => rw [hbind] at hfq; cases hfq
          | some t => rw [hbind] at hfq; simp only [Option.map_some, Option.some.injEq] at hfq; rw [← hfq]
      rw [hpid]; exact List.mem_map.2 ⟨q, hq_wait, rfl⟩
    have hst1_pend_ne : st1.pending.filter (fun p => p.loc.path != path) =
        s.agenda.pending.filter (fun p => p.loc.path != path) := by
      rw [hst1_eq]; exact hdrop_ne _ _ hids_own
    have hst1_pend_eq : st1.pending.filter (fun p => p.loc.path == path) = [] := by
      rw [hst1_eq]; exact hdrop_eq _ _ hnd hids_own hall_own_in
    have hag_new : SameAgenda st2
        ((History.mk none h.disk h.shown
          { h.others with disk := h.others.disk ++ leftRows }
          h.renames h.refreshes h.asked h.writes
          (h.results ++ h.waiting.map (fun q => (q.id, none)))).agenda parse) := by
      rw [sameAgenda_iff]
      unfold History.agenda
      dsimp only
      refine ⟨fun note => ?_, ?_⟩
      · dsimp only [st2]
        unfold SameFor reload
        by_cases heq : st1.disk.filter (fun t => t.loc.path == path) = leftRows
        · rw [ite_eq_left heq]
          constructor
          · rw [hst1_eq] at heq ⊢
            dsimp only at heq ⊢
            by_cases hpn : path = note
            · subst hpn
              rw [heq, List.filter_append, hoth_d_nil, List.nil_append,
                List.filter_eq_self.2 (fun t ht => by simp only [beq_iff_eq]; exact hleft_all t ht)]
            · have hl_nil : leftRows.filter (fun t => t.loc.path == note) = [] := by
                rw [List.filter_eq_nil_iff]; intro t ht; simp only [beq_iff_eq]; rw [hleft_all t ht]; exact hpn
              rw [List.filter_append, hl_nil, List.append_nil]
              have hdn := (hfor_old note).1
              rw [history_agenda_some parse h path hp] at hdn
              dsimp only at hdn
              rw [List.filter_append, tasksOf_filter_eq parse path note h.shown,
                ite_eq_right hpn, List.append_nil] at hdn
              exact hdn
          · by_cases hpn : path = note
            · subst hpn
              rw [hoth_p_nil]
              exact hst1_pend_eq
            · have h1 : st1.pending.filter (fun p => p.loc.path == note) =
                  s.agenda.pending.filter (fun p => p.loc.path == note) := by
                have hcomm := filter_path_ne_and_eq (fun p : Pending => p.loc.path) st1.pending path note
                have hcomm2 := filter_path_ne_and_eq (fun p : Pending => p.loc.path) s.agenda.pending path note
                rw [ite_eq_right hpn] at hcomm hcomm2
                rw [← hcomm, hst1_pend_ne, hcomm2]
              rw [h1]
              have hpn' := (hfor_old note).2
              rw [history_agenda_some parse h path hp] at hpn'
              dsimp only at hpn'
              have hop_nil : (ownPend parse path h).filter (fun p => p.loc.path == note) = [] := by
                rw [List.filter_eq_nil_iff]; intro p hp'; simp only [beq_iff_eq]; rw [ownPend_all_path parse path h p hp']; exact hpn
              rw [List.filter_append, hop_nil, List.append_nil] at hpn'
              exact hpn'
        · rw [ite_eq_right heq]
          simp only [specStep, State.applyFile, List.filter_append]
          rw [filter_path_ne_and_eq (fun t : Task => t.loc.path) st1.disk path note,
            filter_path_ne_and_eq (fun p : Pending => p.loc.path) st1.pending path note]
          constructor
          · by_cases hpn : path = note
            · subst hpn
              rw [ite_eq_left rfl, List.nil_append, hoth_d_nil, List.nil_append]
            · rw [ite_eq_right hpn, hst1_eq]
              dsimp only
              have hl_nil : leftRows.filter (fun t => t.loc.path == note) = [] := by
                rw [List.filter_eq_nil_iff]; intro t ht; simp only [beq_iff_eq]; rw [hleft_all t ht]; exact hpn
              rw [hl_nil, List.append_nil, List.append_nil]
              have hdn := (hfor_old note).1
              rw [history_agenda_some parse h path hp] at hdn
              dsimp only at hdn
              rw [List.filter_append, tasksOf_filter_eq parse path note h.shown,
                ite_eq_right hpn, List.append_nil] at hdn
              exact hdn
          · by_cases hpn : path = note
            · subst hpn; rw [ite_eq_left rfl, hoth_p_nil]
            · rw [ite_eq_right hpn]
              have hcomm := filter_path_ne_and_eq (fun p : Pending => p.loc.path) st1.pending path note
              have hcomm2 := filter_path_ne_and_eq (fun p : Pending => p.loc.path) s.agenda.pending path note
              rw [ite_eq_right hpn] at hcomm hcomm2
              rw [← hcomm, hst1_pend_ne, hcomm2]
              have hpn' := (hfor_old note).2
              rw [history_agenda_some parse h path hp] at hpn'
              dsimp only at hpn'
              have hop_nil : (ownPend parse path h).filter (fun p => p.loc.path == note) = [] := by
                rw [List.filter_eq_nil_iff]; intro p hp'; simp only [beq_iff_eq]; rw [ownPend_all_path parse path h p hp']; exact hpn
              rw [List.filter_append, hop_nil, List.append_nil] at hpn'
              exact hpn'
      · dsimp only [st2]
        unfold reload
        split <;> simp [hst1_eq, specStep, State.applyFile, htoday, htickets, hnext]
    have hwait_empty : (h.answer h.waiting none).waiting = [] := by
      rw [waiting_answer, List.filter_eq_nil_iff]
      intro q hq hall
      have := List.all_eq_true.1 hall q hq
      simp at this
    have hres_nd' : ((h.results ++ h.waiting.map (fun q => (q.id, (none : Option Receipt)))).map (·.1)).Nodup := by
      rw [List.map_append, List.map_map, List.nodup_append]
      refine ⟨hr.hres_nd, (pairwise_lt_nodup hr.hasked_pw).sublist (List.Sublist.map _ List.filter_sublist),
        fun a ha b hb heq => ?_⟩
      subst heq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨q, hq, hqid⟩ := List.mem_map.1 hb
      have hall := (List.mem_filter.1 hq).2
      have := List.all_eq_true.1 hall x hx
      dsimp only [Function.comp_def] at hqid
      rw [← hqid] at this
      simp at this
    have htold_ops : ops.filterMap reported = h.waiting.map (fun q => (q.id, false)) := by
      have h1 : ops.filterMap reported = s.queue.map (fun q => (q.id, false)) := by
        show (s.queue.map (fun q => Op.resolve q.id .fail)).filterMap reported = _
        rw [List.filterMap_map]
        induction s.queue with
        | nil => rfl
        | cons q qs ih => simp [reported, ih]
      rw [h1]
      have haux : ∀ (l1 : List Queued) (l2 : List Asked), l1.length = l2.length →
          (∀ z ∈ l1.zip l2, z.1.id = z.2.id) →
          l1.map (fun q => (q.id, false)) = l2.map (fun q => (q.id, false)) := by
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
      exact haux s.queue h.waiting hr.hqueue_len (fun z hz => (hr.hqueue_zip z hz).1)
    refine
      { hpath := rfl
        hdisk := hr.hdisk
        hheld := hr.hheld
        href := hr.href
        hsaves := hr.hsaves
        htold := by
          change s.told ++ ops.filterMap reported = _
          rw [htold_ops, hr.htold]
          unfold History.told History.answer
          dsimp only
          rw [List.map_append, List.map_map]
          rfl
        hagenda := hag_new
        hothers_disk := fun _ _ h0 => by cases h0
        hothers_pend_path := fun _ _ h0 => by cases h0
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
          rcases List.mem_append.1 hx with hx1 | hx2
          · exact hr.hres_asked x hx1
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx2
            exact ⟨q, (List.mem_filter.1 hq).1, rfl⟩
        hres_nd := hres_nd'
        hundo_after := hr.hundo_after
        hundo_live := fun o1 ho1 o2 ho2 id hu1 hu2 hlt =>
          List.mem_append_left _ (hr.hundo_live o1 ho1 o2 ho2 id hu1 hu2 hlt)
        hundo_ok_after := fun o ho id rc' hu hmem => by
          rcases List.mem_append.1 hmem with h1 | h2
          · obtain ⟨rc, hrc⟩ := hr.hundo_ok_after o ho id rc' hu h1
            exact ⟨rc, List.mem_append_left _ hrc⟩
          · obtain ⟨q, _, hqeq⟩ := List.mem_map.1 h2
            have h2' := (Prod.mk.inj hqeq).2; cases h2'
        htkt_asked := fun _ _ _ _ h0 => by cases h0
        hasked_ref_ren := hr.hasked_ref_ren
        hact_tkt := fun _ _ _ _ _ h0 => by cases h0
        hwhere_ref := hr.hwhere_ref
        hnone_wait := fun _ => hwait_empty
        hqueue_len := by change 0 = (h.answer h.waiting none).waiting.length; rw [hwait_empty]; rfl
        hqueue_zip := fun p hp' => by
          change p ∈ ([] : List Queued).zip _ at hp'; simp at hp'
        hdone := by
          refine ⟨hr.hdone.1, fun x hx => ?_, fun q hq hact' rc hlk hall => ?_⟩
          · obtain ⟨q, hq, hqid, hact', hlk, hsf, hu⟩ := hr.hdone.2.1 x hx
            refine ⟨q, hq, hqid, hact', lookup_append_left hlk, hsf, fun o ho huo => ?_⟩
            rcases hu o ho huo with hw | hres
            · exact Or.inr (List.mem_append_right _ (List.mem_map.2 ⟨o, hw, rfl⟩))
            · exact Or.inr (List.mem_append_left _ hres)
          · have hlk_old : h.results.lookup q.id = some (some rc) := by
              have hmem := mem_of_lookup_eq_some hlk
              rcases List.mem_append.1 hmem with h1 | h2
              · exact lookup_of_mem_nodup hr.hres_nd h1
              · obtain ⟨q0, _, hq0eq⟩ := List.mem_map.1 h2
                have h2' := (Prod.mk.inj hq0eq).2; cases h2'
            exact hr.hdone.2.2 q hq hact' rc hlk_old (fun o ho huo => by
              rcases hall o ho huo with hw | hres
              · change o ∈ (h.answer h.waiting none).waiting at hw; rw [hwait_empty] at hw; cases hw
              · rcases List.mem_append.1 hres with h1 | h2
                · exact Or.inr h1
                · obtain ⟨q0, hq0, hq0eq⟩ := List.mem_map.1 h2
                  have hoid : q0.id = o.id := (Prod.mk.inj hq0eq).1
                  have hq0_eq : q0 = o := by
                    have hnd_a := pairwise_lt_nodup hr.hasked_pw
                    have haux : ∀ (l : List Asked), (l.map (·.id)).Nodup →
                        ∀ a ∈ l, ∀ b ∈ l, a.id = b.id → a = b := by
                      intro l; induction l with
                      | nil => intro _ a ha; simp at ha
                      | cons u us ih =>
                        intro hnd' a ha b hb hab
                        simp only [List.map_cons, List.nodup_cons] at hnd'
                        rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
                        · rfl
                        · exact absurd (List.mem_map.2 ⟨b, hb', hab.symm⟩) hnd'.1
                        · exact absurd (List.mem_map.2 ⟨a, ha', hab⟩) hnd'.1
                        · exact ih hnd'.2 a ha' b hb' hab
                    exact haux h.asked hnd_a q0 (List.mem_filter.1 hq0).1 o ho hoid
                  rw [← hq0_eq]; exact Or.inl hq0) }

end AnthologyWriteback
