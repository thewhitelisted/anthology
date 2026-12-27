import AnthologyWriteback.UndoProofs
import AnthologyIndex.Theorems
import AnthologyWriteback.IndexComposition

namespace AnthologyWriteback

open Anthology AnthologyAgenda
open AnthologyParse (Span)

theorem zip_map_eq_at {α β : Type} {l1 l2 : List α} {f1 f2 : α → β}
    (h : l1.map f1 = l2.map f2) : ∀ p ∈ l1.zip l2, f1 p.1 = f2 p.2 := by
  induction l1 generalizing l2 with
  | nil => intro p hp; simp at hp
  | cons a as ih =>
    cases l2 with
    | nil => simp at h
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at h
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hrest
      · exact h.1
      · exact ih h.2 p hrest

theorem mem_zip_right {α : Type} {l1 l2 : List α} (hlen : l1.length = l2.length)
    {y : α} (hy : y ∈ l2) : ∃ x, (x, y) ∈ l1.zip l2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  refine ⟨l1[i]'(by omega), ?_⟩
  have := List.getElem_mem (l := l1.zip l2) (n := i) (by simp [hlen, hi])
  simpa [List.getElem_zip] using this

theorem pending_actions_follow_their_task_proof : PendingActionsFollowTheirTask run := by
  intro parse path file q x p hw
  have hexact := edit_is_exact_proof parse path file q x hw
  have hsurv := everything_else_survives_proof parse path file q x hw
  obtain ⟨hbase, _, _, _, _, _, _, _, _, hremap⟩ := hexact
  obtain ⟨_, _, _, _, hafter, _, hlen, _⟩ := hsurv
  have hlen' : (entriesOf parse path (bodyOf (run parse path file q).base)).length = x.after.length := by
    rw [hbase, hlen]
  have hpath_before : ∀ e ∈ entriesOf parse path (bodyOf (run parse path file q).base),
      e.task.loc.path = path :=
    fun e he => ((entry_is_its_whole_line_proof parse path _).2 e he).1
  have hpath_after : ∀ e ∈ x.after, e.task.loc.path = path := by
    intro e he
    rw [hafter] at he
    exact ((entry_is_its_whole_line_proof parse path _).2 e he).1
  constructor
  · intro y hy halone hploc hptext
    have hy1_mem : y.1 ∈ entriesOf parse path (bodyOf (run parse path file q).base) :=
      (List.of_mem_zip hy).1
    have hy2_mem : y.2 ∈ x.after := (List.of_mem_zip hy).2
    have hy1_path : y.1.task.loc.path = path := hpath_before y.1 hy1_mem
    have hy2_path : y.2.task.loc.path = path := hpath_after y.2 hy2_mem
    have hrem_y : x.edit.remap y.1.offset = some y.2.offset := zip_map_eq_at hremap y hy
    have hrem_p : x.edit.remap p.loc.offset = some y.2.offset := by
      rw [hploc]; exact hrem_y
    have hloc_y2 : y.2.task.loc = ⟨path, y.2.offset⟩ := by
      cases h : y.2.task.loc with
      | mk p' off' =>
        simp only [Facts.offset, h] at hy2_path ⊢
        rw [hy2_path]
    have hfind : (x.after.map (·.task)).find? (fun t => t.loc == ⟨path, y.2.offset⟩) = some y.2.task := by
      have huniq : ∀ z ∈ x.after, z.task.loc = ⟨path, y.2.offset⟩ → z = y.2 := by
        intro z hz hzloc
        obtain ⟨w, hwz⟩ := mem_zip_right hlen' hz
        have hrem_w : x.edit.remap w.offset = some z.offset := zip_map_eq_at hremap (w, z) hwz
        have hzoff : z.offset = y.2.offset := by
          show z.task.loc.offset = y.2.offset
          rw [hzloc]
        rw [hzoff] at hrem_w
        have hweq : w.offset = y.1.offset :=
          AnthologyAgenda.edit_remap_injective x.edit w.offset y.1.offset y.2.offset hrem_w hrem_y
        have hwy : w = y.1 :=
          only_one halone (List.of_mem_zip hwz).1 (beq_iff_eq.2 hweq) hy1_mem (beq_self_eq_true _)
        have hw_uniq : ∀ {α : Type} [BEq α] [LawfulBEq α] {l1 l2 : List α} {a : α} {b1 b2 : α},
            l1.countP (· == a) = 1 → (a, b1) ∈ l1.zip l2 → (a, b2) ∈ l1.zip l2 → b1 = b2 := by
          intro α _ _ l1
          induction l1 with
          | nil => intro l2 a b1 b2 _ h1; simp at h1
          | cons u us ih =>
            intro l2 a b1 b2 hc h1 h2
            cases l2 with
            | nil => simp at h1
            | cons v vs =>
              rcases List.mem_cons.1 h1 with h1' | h1' <;> rcases List.mem_cons.1 h2 with h2' | h2'
              · cases h1'; cases h2'; rfl
              · cases h1'
                have hu : (u == u) = true := beq_self_eq_true u
                simp only [List.countP_cons, hu, ite_true] at hc
                have hmem_u : u ∈ us := (List.of_mem_zip h2').1
                have hpos : 0 < us.countP (· == u) := by
                  rw [List.countP_eq_length_filter]
                  exact List.length_pos_of_mem (List.mem_filter.2 ⟨hmem_u, beq_self_eq_true u⟩)
                omega
              · cases h2'
                have hu : (u == u) = true := beq_self_eq_true u
                simp only [List.countP_cons, hu, ite_true] at hc
                have hmem_u : u ∈ us := (List.of_mem_zip h1').1
                have hpos : 0 < us.countP (· == u) := by
                  rw [List.countP_eq_length_filter]
                  exact List.length_pos_of_mem (List.mem_filter.2 ⟨hmem_u, beq_self_eq_true u⟩)
                omega
              · have hne : (u == a) = false := by
                  cases h : u == a with
                  | false => rfl
                  | true =>
                    simp only [List.countP_cons, h, ite_true] at hc
                    have hmem_a : a ∈ us := (List.of_mem_zip h1').1
                    have hpos : 0 < us.countP (· == a) := by
                      rw [List.countP_eq_length_filter]
                      exact List.length_pos_of_mem (List.mem_filter.2 ⟨hmem_a, beq_self_eq_true a⟩)
                    omega
                simp only [List.countP_cons, hne, Bool.false_eq_true, ite_false] at hc
                exact ih hc h1' h2'
        have hcount_y1 : (entriesOf parse path (bodyOf (run parse path file q).base)).countP (· == y.1) = 1 := by
          have hle : (entriesOf parse path (bodyOf (run parse path file q).base)).countP (· == y.1) ≤
              (entriesOf parse path (bodyOf (run parse path file q).base)).countP (fun o => o.offset == y.1.offset) := by
            have : ∀ (l : List Entry) (p1 p2 : Entry → Bool), (∀ x ∈ l, p1 x = true → p2 x = true) →
                l.countP p1 ≤ l.countP p2 := by
              intro l p1 p2 hp12
              induction l with
              | nil => simp
              | cons a as ih =>
                have hih := ih (fun x hx => hp12 x (List.mem_cons_of_mem _ hx))
                cases h1 : p1 a with
                | false =>
                  simp only [List.countP_cons, h1, Bool.false_eq_true, ite_false]
                  cases p2 a <;> simp <;> omega
                | true =>
                  have h2 := hp12 a List.mem_cons_self h1
                  simp only [List.countP_cons, h1, h2, ite_true]
                  omega
            exact this _ _ _ (fun o _ ho => by rw [beq_iff_eq.1 ho]; exact beq_self_eq_true _)
          have hge : 1 ≤ (entriesOf parse path (bodyOf (run parse path file q).base)).countP (· == y.1) := by
            rw [List.countP_eq_length_filter]
            exact List.length_pos_of_mem (List.mem_filter.2 ⟨hy1_mem, beq_self_eq_true _⟩)
          have h1 : (entriesOf parse path (bodyOf (run parse path file q).base)).countP
              (fun o => o.offset == y.1.offset) = 1 := halone
          omega
        rw [hwy] at hwz
        exact hw_uniq hcount_y1 hwz hy
      have hmem_t : y.2.task ∈ x.after.map (·.task) := List.mem_map.2 ⟨y.2, hy2_mem, rfl⟩
      cases hfd : (x.after.map (·.task)).find? (fun t => t.loc == ⟨path, y.2.offset⟩) with
      | none =>
        have hnone := List.find?_eq_none.1 hfd y.2.task hmem_t
        simp [hloc_y2] at hnone
      | some t =>
        have hmem_f := List.mem_of_find?_eq_some hfd
        have hpred := List.find?_some hfd
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hmem_f
        have hz_eq := huniq z hz (beq_iff_eq.1 hpred)
        rw [hz_eq]
    have hppath : p.loc.path = path := by rw [hploc]; exact hy1_path
    rw [← hloc_y2] at hfind
    unfold remapPending remapPendingWith
    simp only [hppath, ne_eq, not_true_eq_false, ite_false, hrem_p, ← hloc_y2,
      hfind, hptext, beq_self_eq_true, Bool.not_true, Bool.false_or, ite_true]
  · intro hppath p' hp'
    unfold remapPending remapPendingWith at hp'
    simp only [hppath, ne_eq, not_true_eq_false, ite_false] at hp'
    cases hrem : x.edit.remap p.loc.offset with
    | none => simp only [hrem] at hp'; cases hp'
    | some off' =>
      simp only [hrem] at hp'
      cases hfd : (x.after.map (·.task)).find? (fun t => t.loc == ⟨path, off'⟩) with
      | none => simp only [hfd] at hp'; cases hp'
      | some t =>
        simp only [hfd] at hp'
        split at hp'
        · simp only [Option.mem_def, Option.some.injEq] at hp'
          have hmem_t := List.mem_of_find?_eq_some hfd
          have hpred : t.loc = ⟨path, off'⟩ := by
            have := List.find?_some hfd
            exact beq_iff_eq.1 this
          obtain ⟨y2, hy2, rfl⟩ := List.mem_map.1 hmem_t
          obtain ⟨y1, hy12⟩ := mem_zip_right hlen' hy2
          have hrem_y1 : x.edit.remap y1.offset = some y2.offset := zip_map_eq_at hremap (y1, y2) hy12
          have hy2_off : y2.offset = off' := by show y2.task.loc.offset = off'; rw [hpred]
          rw [hy2_off] at hrem_y1
          have hoff_eq : p.loc.offset = y1.offset :=
            AnthologyAgenda.edit_remap_injective x.edit p.loc.offset y1.offset off' hrem hrem_y1
          have hy1_path := hpath_before y1 (List.of_mem_zip hy12).1
          have hloc_eq : p.loc = y1.task.loc := by
            cases hp1 : p.loc with
            | mk pp po =>
              cases hy1l : y1.task.loc with
              | mk yp yo =>
                simp only [Facts.offset, hp1, hy1l] at hppath hy1_path hoff_eq
                rw [hppath, hy1_path, hoff_eq]
          exact ⟨(y1, y2), hy12, hloc_eq, by rw [← hp', hpred]⟩
        · cases hp'

theorem queued_writes_follow_their_task_proof : QueuedWritesFollowTheirTask run follow := by
  intro parse path file q s
  have hbase := (unchanged_unless_written_proof parse path file q).1
  refine ⟨fun hnot => ?_, fun x hw => ⟨fun y hy hist => ?_, fun hnone => ?_⟩⟩
  · unfold follow
    cases hv : (run parse path file q).verdict with
    | aborted _ => rfl
    | refused _ => rfl
    | written w => rw [hv] at hnot; cases hnot
  · obtain ⟨_, _, _, _, _, _, _, _, _, hremap⟩ := edit_is_exact_proof parse path file q x hw
    obtain ⟨_, _, _, _, hafter, _, _, _⟩ := everything_else_survives_proof parse path file q x hw
    have hloc : locate (run parse path file q).base
        (entriesOf parse path (bodyOf (run parse path file q).base)) s = .found y.1 := by
      rw [hbase]
      exact ((follows_locate_rule_proof file (entriesOf parse path (bodyOf file)) s).1 y.1).2 hist
    have hrem : x.edit.remap y.1.offset = some y.2.offset := by
      rw [hbase] at hremap
      exact zip_map_eq_at hremap y hy
    have hy2_mem : y.2 ∈ entriesOf parse path (bodyOf (run parse path file q).file) := by
      rw [← hafter]
      exact (List.of_mem_zip hy).2
    have hline_y2 : lineAt (bodyOf (run parse path file q).file) y.2.offset = y.2.line :=
      (isLineAt_is_lineAt (entry_line hy2_mem)).2
    simp only [follow, hw, hloc, hrem, Option.map_some, storedAt, hline_y2]
  · have hloc_not_found : ∀ e, locate (run parse path file q).base
        (entriesOf parse path (bodyOf (run parse path file q).base)) s ≠ .found e := by
      intro e h
      rw [hbase] at h
      have hist := ((follows_locate_rule_proof file (entriesOf parse path (bodyOf file)) s).1 e).1 h
      exact hnone e hist.1 hist
    unfold follow
    rw [hw]
    cases h : locate (run parse path file q).base
        (entriesOf parse path (bodyOf (run parse path file q).base)) s with
    | notFound => rfl
    | ambiguous => rfl
    | found e => exact absurd h (hloc_not_found e)

theorem every_result_is_reported_once_proof : EveryResultIsReportedOnce run feed := by
  intro parse path held file q id
  have hbase := (unchanged_unless_written_proof parse path file q).1
  constructor
  · unfold feed
    by_cases hsame : held = (run parse path file q).base
    · rw [ite_eq_left hsame, List.nil_append]
      cases (run parse path file q).verdict <;> rfl
    · rw [ite_eq_right hsame]
      cases (run parse path file q).verdict <;> rfl
  · intro hone
    have hnodup_file : nodupLocs (tasksOf parse path file) = true := by
      unfold tasksOf
      by_cases hutf : isUtf8 file = true
      · rw [ite_eq_left hutf]
        rw [nodupLocs_has_one_task_per_place]
        have hpw : (((entriesOf parse path (bodyOf file)).map (·.task)).map (·.loc)).Nodup := by
          have hmap : ((entriesOf parse path (bodyOf file)).map (·.task)).map (·.loc) =
              (entriesOf parse path (bodyOf file)).map (fun e => ⟨path, e.offset⟩) := by
            rw [List.map_map]
            refine List.map_congr_left (fun e he => ?_)
            have hp := ((entry_is_its_whole_line_proof parse path (bodyOf file)).2 e he).1
            show e.task.loc = ⟨path, e.offset⟩
            cases hl : e.task.loc with
            | mk p o =>
              simp only [Facts.offset, hl] at hp ⊢
              rw [hp]
          rw [hmap]
          have hinj : Function.Injective (fun o : Nat => (⟨path, o⟩ : Loc)) := by
            intro a b h; cases h; rfl
          have hcomp : (entriesOf parse path (bodyOf file)).map (fun e => (⟨path, e.offset⟩ : Loc)) =
              ((entriesOf parse path (bodyOf file)).map (·.offset)).map (fun o => ⟨path, o⟩) := by
            rw [List.map_map]; rfl
          rw [hcomp]
          have hnodup_map : ∀ {α β : Type} {f : α → β} (hinj : Function.Injective f) {l : List α},
              l.Nodup → (l.map f).Nodup := by
            intro α β f hinj l hnd
            induction l with
            | nil => exact List.Pairwise.nil
            | cons a as ih =>
              rw [List.nodup_cons] at hnd
              rw [List.map_cons, List.nodup_cons]
              exact ⟨fun hm => by obtain ⟨b, hb, hfb⟩ := List.mem_map.1 hm; exact hnd.1 (hinj hfb ▸ hb), ih hnd.2⟩
          exact hnodup_map hinj hone
        exact List.pairwise_map.1 hpw
      · rw [ite_eq_right hutf]
        rfl
    have hwf_file : opWF (.file path (tasksOf parse path (run parse path file q).base)) = true := by
      simp only [opWF, fileWF, hbase, hnodup_file, Bool.and_true]
      exact List.all_eq_true.2 (fun t ht => beq_iff_eq.2 (tasksOf_path parse path file t ht))
    unfold feed
    cases hv : (run parse path file q).verdict with
    | aborted _ =>
      by_cases hsame : held = (run parse path file q).base
      · rw [ite_eq_left hsame]; rfl
      · rw [ite_eq_right hsame]; simp [hwf_file]; rfl
    | refused _ =>
      by_cases hsame : held = (run parse path file q).base
      · rw [ite_eq_left hsame]; rfl
      · rw [ite_eq_right hsame]; simp [hwf_file]; rfl
    | written w =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hrem⟩ := edit_is_exact_proof parse path file q w hv
      obtain ⟨_, _, _, _, hafter, _, _, _⟩ := everything_else_survives_proof parse path file q w hv
      have hnodup_after : (w.after.map (·.offset)).Nodup := by
        rw [hbase] at hrem
        have hnodup_some : (w.after.map (fun y => some y.offset)).Nodup := by
          rw [← hrem]
          have h1 : (entriesOf parse path (bodyOf file)).map (fun y => w.edit.remap y.offset) =
              ((entriesOf parse path (bodyOf file)).map (·.offset)).map w.edit.remap := by
            rw [List.map_map]; rfl
          rw [h1]
          have hpw : ∀ (l : List Nat), l.Nodup → (∀ a ∈ l, (w.edit.remap a).isSome = true) →
              (l.map w.edit.remap).Nodup := by
            intro l hnd hsome
            induction l with
            | nil => exact List.Pairwise.nil
            | cons a as ih =>
              rw [List.nodup_cons] at hnd
              rw [List.map_cons, List.nodup_cons]
              refine ⟨fun hmem => ?_, ih hnd.2 (fun x hx => hsome x (List.mem_cons_of_mem _ hx))⟩
              obtain ⟨b, hb, hbeq⟩ := List.mem_map.1 hmem
              obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.1 (hsome a List.mem_cons_self)
              have ha_eq_b := AnthologyAgenda.edit_remap_injective w.edit b a v (hbeq.trans hv') hv'
              exact hnd.1 (ha_eq_b ▸ hb)
          refine hpw _ hone (fun a ha => ?_)
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
          have hmem_m : w.edit.remap e.offset ∈ w.after.map (fun y => some y.offset) := by
            rw [← hrem]; exact List.mem_map.2 ⟨e, he, rfl⟩
          obtain ⟨y, _, hy⟩ := List.mem_map.1 hmem_m
          rw [← hy]; rfl
        have hcomp : w.after.map (fun y => some y.offset) = (w.after.map (·.offset)).map some := by
          rw [List.map_map]; rfl
        rw [hcomp] at hnodup_some
        have hof_map : ∀ {α β : Type} (f : α → β) (l : List α), (l.map f).Nodup → l.Nodup := by
          intro α β f l h
          induction l with
          | nil => exact List.Pairwise.nil
          | cons a as ih =>
            rw [List.map_cons, List.nodup_cons] at h
            exact List.nodup_cons.2 ⟨fun hm => h.1 (List.mem_map.2 ⟨a, hm, rfl⟩), ih h.2⟩
        exact hof_map some _ hnodup_some
      have hwf_ok : opWF (.resolve id (.ok path (w.after.map (·.task)) w.edit)) = true := by
        simp only [opWF, fileWF, Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · refine List.all_eq_true.2 (fun t ht => ?_)
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
          rw [hafter] at he
          exact beq_iff_eq.2 ((entry_is_its_whole_line_proof parse path _).2 e he).1
        · rw [nodupLocs_has_one_task_per_place]
          have hpw : ((w.after.map (·.task)).map (·.loc)).Nodup := by
            have hmap : (w.after.map (·.task)).map (·.loc) =
                (w.after.map (·.offset)).map (fun o => (⟨path, o⟩ : Loc)) := by
              rw [List.map_map, List.map_map]
              refine List.map_congr_left (fun e he => ?_)
              rw [hafter] at he
              have hp := ((entry_is_its_whole_line_proof parse path _).2 e he).1
              show e.task.loc = ⟨path, e.offset⟩
              cases hl : e.task.loc with
              | mk p o =>
                simp only [Facts.offset, hl] at hp ⊢
                rw [hp]
            rw [hmap]
            have hnodup_map : ∀ {α β : Type} {f : α → β} (hinj : Function.Injective f) {l : List α},
                l.Nodup → (l.map f).Nodup := by
              intro α β f hinj l hnd
              induction l with
              | nil => exact List.Pairwise.nil
              | cons a as ih =>
                rw [List.nodup_cons] at hnd
                rw [List.map_cons, List.nodup_cons]
                exact ⟨fun hm => by obtain ⟨b, hb, hfb⟩ := List.mem_map.1 hm; exact hnd.1 (hinj hfb ▸ hb), ih hnd.2⟩
            exact hnodup_map (fun a b h => by cases h; rfl) hnodup_after
          exact List.pairwise_map.1 hpw
      by_cases hsame : held = (run parse path file q).base
      · rw [ite_eq_left hsame]; simp [hwf_ok]
      · rw [ite_eq_right hsame]; simp [hwf_file, hwf_ok]

theorem agenda_follows_the_file_proof : AgendaFollowsTheFile run feed := by
  intro parse path held file q id st hticket hpend hdisk
  have hbase := (unchanged_unless_written_proof parse path file q).1
  have hnot_w := (unchanged_unless_written_proof parse path file q).2
  have hleaves := feed_leaves_other_notes_alone parse path held id (run parse path file q) st hpend (by
    intro w hw e he
    obtain ⟨_, _, _, _, hafter, _, _, _⟩ := everything_else_survives_proof parse path file q w hw
    rw [hafter] at he
    exact ((entry_is_its_whole_line_proof parse path _).2 e he).1)
  have hdisk_other : ((feed parse path held id (run parse path file q)).foldl specStep st).disk.filter
      (fun t => t.loc.path != path) = st.disk.filter (fun t => t.loc.path != path) := hleaves.1.1
  have hpend_other : ((feed parse path held id (run parse path file q)).foldl specStep st).pending.filter
      (fun p => p.loc.path != path) = st.pending.filter (fun p => p.loc.path != path) := hleaves.1.2
  have hmeta : let st' := (feed parse path held id (run parse path file q)).foldl specStep st
      (st'.today, st'.tickets, st'.nextId) = (st.today, st.tickets, st.nextId) := by
    dsimp only
    unfold feed
    by_cases hsame : held = (run parse path file q).base
    · rw [ite_eq_left hsame, List.nil_append, List.foldl_cons, List.foldl_nil]
      cases (run parse path file q).verdict <;> simp [specStep, State.applyOwn, hticket]
    · rw [ite_eq_right hsame, List.singleton_append, List.foldl_cons, List.foldl_cons, List.foldl_nil]
      cases (run parse path file q).verdict <;> simp [specStep, State.applyFile, State.applyOwn, hticket]
  have hrows_base : ∀ t ∈ tasksOf parse path file, t.loc.path = path :=
    tasksOf_path parse path file
  have hrows_after : ∀ x, (run parse path file q).verdict = .written x →
      x.after.map (·.task) = tasksOf parse path (run parse path file q).file := by
    intro x hw
    obtain ⟨_, _, _, hutf_f, hafter, _, _, _⟩ := everything_else_survives_proof parse path file q x hw
    simp [tasksOf, hutf_f, hafter]
  refine ⟨?_, hdisk_other, hmeta, hpend_other, fun hdiff => ?_, fun hsame => ?_⟩
  · unfold feed
    by_cases hsame : held = (run parse path file q).base
    · rw [ite_eq_left hsame, List.nil_append, List.foldl_cons, List.foldl_nil]
      cases hv : (run parse path file q).verdict with
      | written x =>
        simp only [specStep, State.applyOwn, hticket, ite_true, List.filter_append, List.filter_filter]
        have h1 : st.disk.filter (fun t => (t.loc.path == path) && (t.loc.path != path)) = [] := by
          rw [List.filter_eq_nil_iff]; intro t _; simp
        have h2 : (x.after.map (·.task)).filter (fun t => t.loc.path == path) = x.after.map (·.task) := by
          rw [hrows_after x hv, List.filter_eq_self]
          exact fun t ht => beq_iff_eq.2 (tasksOf_path parse path _ t ht)
        rw [h1, List.nil_append, h2, hrows_after x hv]
      | aborted _ =>
        have hf : (run parse path file q).file = file := hnot_w (by rw [hv]; rfl)
        change st.disk.filter (fun t => t.loc.path == path) = tasksOf parse path (run parse path file q).file
        rw [hdisk, hsame, hbase, hf]
      | refused _ =>
        have hf : (run parse path file q).file = file := hnot_w (by rw [hv]; rfl)
        change st.disk.filter (fun t => t.loc.path == path) = tasksOf parse path (run parse path file q).file
        rw [hdisk, hsame, hbase, hf]
    · rw [ite_eq_right hsame, List.singleton_append, List.foldl_cons, List.foldl_cons, List.foldl_nil]
      cases hv : (run parse path file q).verdict with
      | written x =>
        simp only [specStep, State.applyFile, State.applyOwn, hticket, ite_true, List.filter_append, List.filter_filter]
        have h1 : st.disk.filter (fun t => (t.loc.path == path) && ((t.loc.path != path) && (t.loc.path != path))) = [] := by
          rw [List.filter_eq_nil_iff]; intro t _; simp
        have h2 : (tasksOf parse path (run parse path file q).base).filter
            (fun t => (t.loc.path == path) && (t.loc.path != path)) = [] := by
          rw [List.filter_eq_nil_iff]; intro t _; simp
        have h3 : (x.after.map (·.task)).filter (fun t => t.loc.path == path) = x.after.map (·.task) := by
          rw [hrows_after x hv, List.filter_eq_self]
          exact fun t ht => beq_iff_eq.2 (tasksOf_path parse path _ t ht)
        rw [h1, h2, h3, List.nil_append, List.nil_append, hrows_after x hv]
      | aborted _ =>
        have hf : (run parse path file q).file = file := hnot_w (by rw [hv]; rfl)
        simp only [specStep, State.applyFile, hbase, hf, List.filter_append, List.filter_filter]
        have h1 : st.disk.filter (fun t => (t.loc.path == path) && (t.loc.path != path)) = [] := by
          rw [List.filter_eq_nil_iff]; intro t _; simp
        have h2 : (tasksOf parse path file).filter (fun t => t.loc.path == path) = tasksOf parse path file := by
          rw [List.filter_eq_self]; exact fun t ht => beq_iff_eq.2 (hrows_base t ht)
        rw [h1, List.nil_append, h2]
      | refused _ =>
        have hf : (run parse path file q).file = file := hnot_w (by rw [hv]; rfl)
        simp only [specStep, State.applyFile, hbase, hf, List.filter_append, List.filter_filter]
        have h1 : st.disk.filter (fun t => (t.loc.path == path) && (t.loc.path != path)) = [] := by
          rw [List.filter_eq_nil_iff]; intro t _; simp
        have h2 : (tasksOf parse path file).filter (fun t => t.loc.path == path) = tasksOf parse path file := by
          rw [List.filter_eq_self]; exact fun t ht => beq_iff_eq.2 (hrows_base t ht)
        rw [h1, List.nil_append, h2]
  · intro p hp
    unfold feed at hp
    rw [hbase, ite_eq_right hdiff, List.singleton_append, List.foldl_cons, List.foldl_cons, List.foldl_nil] at hp
    have hdrop_sub : ∀ (ps : List Pending) (k : Nat), (dropFrom ps k).Sublist ps := by
      intro ps k
      unfold dropFrom
      cases ps.find? (fun x => x.id == k) with
      | none => exact List.Sublist.refl ps
      | some _ => exact List.filter_sublist
    cases hv : (run parse path file q).verdict with
    | written x =>
      rw [hv] at hp
      simp only [specStep, State.applyFile, State.applyOwn, hticket, ite_true] at hp
      obtain ⟨p0, hp0, hrem⟩ := List.mem_filterMap.1 hp
      have hp0_path : p0.loc.path ≠ path := by
        have h1 := (List.mem_filter.1 (List.mem_filter.1 hp0).1).2
        simpa using h1
      have hsame_p : p.loc.path = p0.loc.path := remapPending_path path x.edit _ p0 p hrem
      rw [hsame_p]; exact hp0_path
    | aborted _ =>
      rw [hv] at hp
      simp only [specStep, State.applyFile] at hp
      simpa using (List.mem_filter.1 ((hdrop_sub _ id).subset hp)).2
    | refused _ =>
      rw [hv] at hp
      simp only [specStep, State.applyFile] at hp
      simpa using (List.mem_filter.1 ((hdrop_sub _ id).subset hp)).2
  · unfold feed
    rw [hbase, ite_eq_left hsame, List.nil_append, List.foldl_cons, List.foldl_nil]
    cases hv : (run parse path file q).verdict with
    | written x => simp [specStep, State.applyOwn, hticket]
    | aborted _ => rfl
    | refused _ => rfl

theorem rowAt_isSome_of_contentAt {idx : AnthologyIndex.Index} {p : AnthologyWatch.Path}
    {c : AnthologyIndex.Content} (h : idx.contentAt p = some c) :
    ∃ row, idx.rowAt p = some row := by
  unfold AnthologyIndex.Index.contentAt at h
  cases hrow : idx.rowAt p with
  | none => rw [hrow] at h; cases h
  | some row => exact ⟨row, rfl⟩

theorem tasksAt_eq_of_contentAt {env : AnthologyIndex.Env} {idx : AnthologyIndex.Index}
    {p : AnthologyWatch.Path} {c : AnthologyIndex.Content} (h : idx.contentAt p = some c) :
    idx.tasksAt env p = (env.parse c).tasks.map (fun t => { t with loc := ⟨env.pathId p, t.loc.offset⟩ }) := by
  simp [AnthologyIndex.Index.tasksAt, AnthologyIndex.tasksOf, h]

theorem shownAs_of_contentAt {idx : AnthologyIndex.Index} {p : AnthologyWatch.Path}
    {c c' : AnthologyIndex.Content} (h : idx.contentAt p = some c) :
    AnthologyIndex.shownAs idx p c' = some c' := by
  obtain ⟨row, hrow⟩ := rowAt_isSome_of_contentAt h
  simp [AnthologyIndex.shownAs, hrow]

theorem changesAt_tasks_path {env : AnthologyIndex.Env} {msg : AnthologyIndex.Msg}
    {idx1 idx2 : AnthologyIndex.Index} {c : AnthologyIndex.Change} {ts : List AnthologyIndex.Task}
    (hmem_f : c ∈ AnthologyIndex.changesAt env msg idx1 idx2 c.path)
    (hts : c = .external c.path ts ∨ ∃ k e, c = .ours c.path ts k e) :
    ts.all (fun x => x.loc.path == env.pathId c.path) = true := by
  have htasksOf_wf : ∀ (q : AnthologyWatch.Path) (o : Option AnthologyIndex.Content),
      (AnthologyIndex.tasksOf env q o).all (fun x => x.loc.path == env.pathId q) = true := by
    intro q o
    cases o with
    | none => rfl
    | some cnt => simp [AnthologyIndex.tasksOf, List.all_map]
  have hout_wf : ∀ (q : AnthologyWatch.Path) (a b : Option AnthologyIndex.Content),
      ∀ x ∈ AnthologyIndex.outside env q a b, ∀ ts',
        (x = .external x.path ts' ∨ ∃ k e, x = .ours x.path ts' k e) →
        ts'.all (fun t => t.loc.path == env.pathId x.path) = true := by
    intro q a b x hx ts' hxs
    unfold AnthologyIndex.outside at hx
    split at hx
    · cases hx
    · rw [List.mem_singleton] at hx
      subst hx
      rcases hxs with h1 | ⟨_, _, h1⟩
      · cases h1; exact htasksOf_wf q b
      · cases h1
  unfold AnthologyIndex.changesAt at hmem_f
  generalize hwb2 : AnthologyIndex.writeBack msg = wb at hmem_f
  cases wb with
  | none => exact hout_wf _ _ _ c hmem_f ts hts
  | some b2 =>
    simp only [Option.filter_some] at hmem_f
    split at hmem_f
    · exact hout_wf _ _ _ c hmem_f ts hts
    · rename_i b' _
      rcases List.mem_append.1 hmem_f with h1 | h2
      · rcases List.mem_append.1 h1 with h1a | h1b
        · exact hout_wf _ _ _ c h1a ts hts
        · rw [List.mem_singleton] at h1b
          cases hbe2 : b'.edit <;> simp only [hbe2] at h1b
          · rcases hts with h | ⟨_, _, h⟩ <;> rw [h1b] at h <;> cases h
          · rcases hts with h | ⟨_, _, h⟩ <;> rw [h1b] at h
            · cases h
            · cases h; exact htasksOf_wf _ _
      · exact hout_wf _ _ _ c h2 ts hts

theorem composes_with_index_pending_proof : ComposesWithIndexPending run wroteOf := by
  intro parse env encode steps rs view now since id p held file q st hlaws
  dsimp only
  intro hi hj henc hparse_held hparse_file hparse_rfile hdisk hticket
  have hbase := (unchanged_unless_written_proof parse (env.pathId p) file q).1
  have hnot_w := (unchanged_unless_written_proof parse (env.pathId p) file q).2
  let i := AnthologyIndex.run AnthologyIndex.correct env steps
  let r := run parse (env.pathId p) file q
  let s : AnthologyIndex.Step := ⟨.own rs (some ⟨p, wroteOf encode id r, since⟩), view, now⟩
  let out := AnthologyIndex.stepWith AnthologyIndex.correct env i s
  let j := out.index
  let after := (out.agenda.map (AnthologyIndex.Change.op env)).foldl specStep st
  have hpend := (AnthologyIndex.pending_actions_exact env steps s st p hlaws hticket).2
  have hwb : ∃ b, AnthologyIndex.writeBack s.msg = some b ∧ b.path = p ∧ b.id = id ∧
      b.base = encode file ∧ b.content = encode r.file ∧
      b.edit = match r.verdict with | .written x => some x.edit | _ => none := by
    cases hv : (run parse (env.pathId p) file q).verdict with
    | written x =>
      refine ⟨⟨p, id, encode file, encode r.file, some x.edit⟩, ?_, rfl, rfl, rfl, rfl, rfl⟩
      simp only [s, r, AnthologyIndex.writeBack, AnthologyIndex.writeBackWith, AnthologyIndex.correct,
        wroteOf, hv, hbase, Bool.false_eq_true, ite_false]
    | aborted _ =>
      refine ⟨⟨p, id, encode file, encode file, none⟩, ?_, rfl, rfl, rfl, ?_, rfl⟩
      · simp only [s, r, AnthologyIndex.writeBack, AnthologyIndex.writeBackWith, wroteOf, hv, hbase]
      · dsimp only [r]; rw [hnot_w (by rw [hv]; rfl)]
    | refused _ =>
      refine ⟨⟨p, id, encode file, encode file, none⟩, ?_, rfl, rfl, rfl, ?_, rfl⟩
      · simp only [s, r, AnthologyIndex.writeBack, AnthologyIndex.writeBackWith, wroteOf, hv, hbase]
      · dsimp only [r]; rw [hnot_w (by rw [hv]; rfl)]
  obtain ⟨b, hwb_eq, hb_path, hb_id, hb_base, hb_cont, hb_edit⟩ := hwb
  have hpend_eq := hpend b hwb_eq hb_path
  have hshown_base : AnthologyIndex.shownAs j p b.base = some (encode file) := by
    rw [shownAs_of_contentAt hj, hb_base]
  have hshown_cont : AnthologyIndex.shownAs j p b.content = some (encode r.file) := by
    rw [shownAs_of_contentAt hj, hb_cont]
  have hj_tasks : j.tasksAt env p = tasksOf parse (env.pathId p) r.file := by
    rw [tasksAt_eq_of_contentAt hj, hparse_rfile]
    conv => rhs; rw [← List.map_id' (tasksOf parse (env.pathId p) r.file)]
    refine List.map_congr_left (fun t ht => ?_)
    have hp := tasksOf_path parse (env.pathId p) r.file t ht
    cases t with
    | mk loc st0 pr sc du ru inv pm tx =>
      cases loc with
      | mk lp lo =>
        simp only at hp ⊢
        rw [hp]
  have hdisk_after : after.disk.filter (fun t => t.loc.path == env.pathId p) =
      tasksOf parse (env.pathId p) r.file := by
    have hch := AnthologyIndex.agenda_changes_exact env steps s p hlaws
    have htasks_path : ∀ c ∈ out.agenda, ∀ ts,
        (c = .external c.path ts ∨ ∃ k e, c = .ours c.path ts k e) →
        ts.all (fun x => x.loc.path == env.pathId c.path) = true := by
      intro c hc ts hts
      have hch_q := AnthologyIndex.agenda_changes_exact env steps s c.path hlaws
      have hmem_f : c ∈ out.agenda.filter (fun x => x.path == c.path) :=
        List.mem_filter.2 ⟨hc, beq_self_eq_true _⟩
      rw [hch_q] at hmem_f
      exact changesAt_tasks_path hmem_f hts
    have hfold_filter : ∀ (cs : List AnthologyIndex.Change) (st1 st2 : State),
        (∀ c ∈ cs, ∀ ts, (c = .external c.path ts ∨ ∃ k e, c = .ours c.path ts k e) →
          ts.all (fun x => x.loc.path == env.pathId c.path) = true) →
        st1.disk.filter (fun x => x.loc.path == env.pathId p) =
          st2.disk.filter (fun x => x.loc.path == env.pathId p) →
        st1.tickets = st2.tickets →
        ((cs.map (AnthologyIndex.Change.op env)).foldl specStep st1).disk.filter
          (fun x => x.loc.path == env.pathId p) =
        (((cs.filter (fun c => c.path == p)).map (AnthologyIndex.Change.op env)).foldl specStep st2).disk.filter
          (fun x => x.loc.path == env.pathId p) := by
      intro cs
      induction cs with
      | nil => intro st1 st2 _ hd _; exact hd
      | cons c rest ih =>
        intro st1 st2 hwf hd htk
        have hc_wf := hwf c List.mem_cons_self
        have hrest_wf : ∀ c' ∈ rest, ∀ ts, (c' = .external c'.path ts ∨ ∃ k e, c' = .ours c'.path ts k e) →
            ts.all (fun x => x.loc.path == env.pathId c'.path) = true :=
          fun c' hc' => hwf c' (List.mem_cons_of_mem _ hc')
        have htk_step : ∀ (st0 : State) (ch : AnthologyIndex.Change),
            (specStep st0 (ch.op env)).tickets = st0.tickets := by
          intro st0 ch
          cases ch with
          | external _ _ => rfl
          | ours _ _ _ _ => simp only [AnthologyIndex.Change.op, specStep]; split <;> rfl
          | failed _ _ => rfl
        by_cases hcp : c.path = p
        · have hcp_b : (c.path == p) = true := beq_iff_eq.2 hcp
          simp only [List.filter_cons, hcp_b, List.map_cons, List.foldl_cons]
          apply ih _ _ hrest_wf
          · cases c with
            | external q ts =>
              simp only [AnthologyIndex.Change.op, specStep, State.applyFile, List.filter_append, List.filter_filter]
              have hq : env.pathId q = env.pathId p := congrArg env.pathId hcp
              rw [hq]
              have hnil1 : st1.disk.filter (fun x => (x.loc.path == env.pathId p) && (x.loc.path != env.pathId p)) = [] := by
                rw [List.filter_eq_nil_iff]; intro x _; simp
              have hnil2 : st2.disk.filter (fun x => (x.loc.path == env.pathId p) && (x.loc.path != env.pathId p)) = [] := by
                rw [List.filter_eq_nil_iff]; intro x _; simp
              rw [hnil1, hnil2]
            | ours q ts k e0 =>
              simp only [AnthologyIndex.Change.op, specStep, State.applyOwn, htk]
              split
              · simp only [List.filter_append, List.filter_filter]
                have hq : env.pathId q = env.pathId p := congrArg env.pathId hcp
                rw [hq]
                have hcomm1 : st1.disk.filter (fun x => (x.loc.path == env.pathId p) && (x.loc.path != env.pathId p)) = [] := by
                  rw [List.filter_eq_nil_iff]; intro x _; simp
                have hcomm2 : st2.disk.filter (fun x => (x.loc.path == env.pathId p) && (x.loc.path != env.pathId p)) = [] := by
                  rw [List.filter_eq_nil_iff]; intro x _; simp
                rw [hcomm1, hcomm2]
              · exact hd
            | failed q k => exact hd
          · rw [htk_step, htk_step, htk]
        · have hcp_b : (c.path == p) = false := beq_false_of_ne hcp
          simp only [List.filter_cons, hcp_b, List.map_cons, List.foldl_cons]
          apply ih _ _ hrest_wf
          · have hne_id : env.pathId c.path ≠ env.pathId p := fun h => hcp (hlaws.pathId_injective c.path p h)
            have hstep_same : (specStep st1 (c.op env)).disk.filter (fun x => x.loc.path == env.pathId p) =
                st1.disk.filter (fun x => x.loc.path == env.pathId p) := by
              cases c with
              | external q ts =>
                dsimp only [AnthologyIndex.Change.path] at hne_id
                have hts := hc_wf ts (Or.inl rfl)
                simp only [AnthologyIndex.Change.op, specStep, State.applyFile, List.filter_append, List.filter_filter]
                have h1 : st1.disk.filter (fun x => (x.loc.path == env.pathId p) && (x.loc.path != env.pathId q)) =
                    st1.disk.filter (fun x => x.loc.path == env.pathId p) :=
                  List.filter_congr (fun x _ => by
                    cases hxp : x.loc.path == env.pathId p with
                    | false => simp
                    | true =>
                      have : x.loc.path = env.pathId p := beq_iff_eq.1 hxp
                      simp [this, hne_id.symm])
                have h2 : ts.filter (fun x => x.loc.path == env.pathId p) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro x hx
                  have hxq : x.loc.path = env.pathId q := beq_iff_eq.1 (List.all_eq_true.1 hts x hx)
                  simp [hxq, hne_id]
                rw [h1, h2, List.append_nil]
              | ours q ts k e0 =>
                dsimp only [AnthologyIndex.Change.path] at hne_id
                have hts := hc_wf ts (Or.inr ⟨k, e0, rfl⟩)
                simp only [AnthologyIndex.Change.op, specStep, State.applyOwn]
                split
                · simp only [List.filter_append, List.filter_filter]
                  have h1 : st1.disk.filter (fun x => (x.loc.path == env.pathId p) && (x.loc.path != env.pathId q)) =
                      st1.disk.filter (fun x => x.loc.path == env.pathId p) :=
                    List.filter_congr (fun x _ => by
                      cases hxp : x.loc.path == env.pathId p with
                      | false => simp
                      | true =>
                        have : x.loc.path = env.pathId p := beq_iff_eq.1 hxp
                        simp [this, hne_id.symm])
                  have h2 : ts.filter (fun x => x.loc.path == env.pathId p) = [] := by
                    rw [List.filter_eq_nil_iff]
                    intro x hx
                    have hxq : x.loc.path = env.pathId q := beq_iff_eq.1 (List.all_eq_true.1 hts x hx)
                    simp [hxq, hne_id]
                  rw [h1, h2, List.append_nil]
                · rfl
              | failed q k => rfl
            rw [hstep_same, hd]
          · rw [htk_step, htk]
    have hout_disk : ∀ (s0 : State) (a b0 : Option AnthologyIndex.Content),
        s0.disk.filter (fun x => x.loc.path == env.pathId p) = AnthologyIndex.tasksOf env p a →
        (((AnthologyIndex.outside env p a b0).map (AnthologyIndex.Change.op env)).foldl specStep s0).disk.filter
          (fun x => x.loc.path == env.pathId p) = AnthologyIndex.tasksOf env p b0 := by
      intro s0 a b0 hs0
      unfold AnthologyIndex.outside
      split
      · rename_i hab; rw [← hab]; exact hs0
      · simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
          AnthologyIndex.Change.op, specStep, State.applyFile, List.filter_append, List.filter_filter]
        have hnil : s0.disk.filter (fun x => (x.loc.path == env.pathId p) && (x.loc.path != env.pathId p)) = [] := by
          rw [List.filter_eq_nil_iff]; intro x _; simp
        have hself : (AnthologyIndex.tasksOf env p b0).filter (fun x => x.loc.path == env.pathId p) =
            AnthologyIndex.tasksOf env p b0 := by
          rw [List.filter_eq_self]
          intro x hx
          cases b0 with
          | none => simp [AnthologyIndex.tasksOf] at hx
          | some cnt =>
            simp only [AnthologyIndex.tasksOf, List.mem_map] at hx
            obtain ⟨t, _, rfl⟩ := hx
            simp
        rw [hnil, List.nil_append, hself]
    have hst_init : st.disk.filter (fun x => x.loc.path == env.pathId p) =
        AnthologyIndex.tasksOf env p (i.contentAt p) := by
      rw [hi, hdisk]
      simp only [AnthologyIndex.tasksOf, Option.map_some, Option.getD_some, hparse_held]
      symm
      conv => rhs; rw [← List.map_id' (tasksOf parse (env.pathId p) held)]
      refine List.map_congr_left (fun t ht => ?_)
      have hp := tasksOf_path parse (env.pathId p) held t ht
      cases t with
      | mk loc st0 pr sc du ru inv pm tx =>
        cases loc with
        | mk lp lo =>
          simp only at hp ⊢
          rw [hp]
    rw [hfold_filter out.agenda st st htasks_path rfl rfl, hch]
    unfold AnthologyIndex.changesAt
    rw [hwb_eq]
    simp only [Option.filter_some, hb_path, beq_self_eq_true, ite_true, List.map_append, List.foldl_append]
    have hfinal := hout_disk
      ((((AnthologyIndex.outside env p (i.contentAt p) (AnthologyIndex.shownAs j p b.base)).map
        (AnthologyIndex.Change.op env)).foldl specStep st) |> fun s1 =>
        specStep s1 (AnthologyIndex.Change.op env (match b.edit with
          | none => .failed p b.id
          | some e0 => .ours p (AnthologyIndex.tasksOf env p (AnthologyIndex.shownAs j p b.content)) b.id e0)))
      (AnthologyIndex.shownAs j p b.content) (j.contentAt p)
    have hstep1 := hout_disk st (i.contentAt p) (AnthologyIndex.shownAs j p b.base) hst_init
    have hmid : (specStep
        (((AnthologyIndex.outside env p (i.contentAt p) (AnthologyIndex.shownAs j p b.base)).map
          (AnthologyIndex.Change.op env)).foldl specStep st)
        (AnthologyIndex.Change.op env (match b.edit with
          | none => .failed p b.id
          | some e0 => .ours p (AnthologyIndex.tasksOf env p (AnthologyIndex.shownAs j p b.content)) b.id e0))).disk.filter
        (fun x => x.loc.path == env.pathId p) =
        AnthologyIndex.tasksOf env p (AnthologyIndex.shownAs j p b.content) := by
      cases hbe : b.edit with
      | none =>
        have hsame_c : b.content = b.base := by
          cases hv : (run parse (env.pathId p) file q).verdict with
          | written x => rw [hv] at hb_edit; rw [hb_edit] at hbe; cases hbe
          | aborted _ => rw [hb_cont, hb_base, hnot_w (by rw [hv]; rfl)]
          | refused _ => rw [hb_cont, hb_base, hnot_w (by rw [hv]; rfl)]
        rw [hsame_c]
        exact hstep1
      | some e0 =>
        have htok : ticketPathOk st.tickets b.id (env.pathId p) = true := by
          unfold AnthologyIndex.ticketFits at hticket
          rw [hwb_eq] at hticket
          simp only [Option.all_some, Bool.and_eq_true, hb_path, hbe, Option.isNone_some, Bool.false_or] at hticket
          exact hticket.1
        have htk_out : (((AnthologyIndex.outside env p (i.contentAt p) (AnthologyIndex.shownAs j p b.base)).map
            (AnthologyIndex.Change.op env)).foldl specStep st).tickets = st.tickets := by
          unfold AnthologyIndex.outside
          split <;> rfl
        simp only [AnthologyIndex.Change.op, specStep, State.applyOwn, htk_out, htok, ite_true, List.filter_append, List.filter_filter]
        have hnil : ((((AnthologyIndex.outside env p (i.contentAt p) (AnthologyIndex.shownAs j p b.base)).map
            (AnthologyIndex.Change.op env)).foldl specStep st).disk.filter
            (fun x => (x.loc.path == env.pathId p) && (x.loc.path != env.pathId p))) = [] := by
          rw [List.filter_eq_nil_iff]; intro x _; simp
        have hself : (AnthologyIndex.tasksOf env p (AnthologyIndex.shownAs j p b.content)).filter
            (fun x => x.loc.path == env.pathId p) =
            AnthologyIndex.tasksOf env p (AnthologyIndex.shownAs j p b.content) := by
          rw [List.filter_eq_self]
          intro x hx
          cases hs : AnthologyIndex.shownAs j p b.content with
          | none => simp [AnthologyIndex.tasksOf, hs] at hx
          | some cnt =>
            simp only [AnthologyIndex.tasksOf, hs, List.mem_map] at hx
            obtain ⟨t, _, rfl⟩ := hx
            simp
        rw [hnil, List.nil_append, hself]
    have hres := hfinal hmid
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at hres ⊢
    cases hbe : b.edit <;> simp only [hbe] at hres ⊢ <;> rw [hres, ← hj_tasks] <;> rfl
  refine ⟨hdisk_after, fun hdiff => ?_, fun hsame => ?_⟩
  · have hcond : ¬ (i.contentAt p = AnthologyIndex.shownAs j p b.base ∧
        j.contentAt p = AnthologyIndex.shownAs j p b.content) := by
      rw [hi, hshown_base]
      intro ⟨h1, _⟩
      exact hdiff (henc.1 (Option.some.inj h1).symm).symm
    have hp_nil : AnthologyIndex.pendingAt env after.pending p = [] := by
      rw [hpend_eq, ite_eq_right hcond]
    have hdisp : after.display.filter (fun t => t.loc.path == env.pathId p) =
        tasksOf parse (env.pathId p) r.file := by
      unfold State.display
      have hmap_id : ∀ t ∈ after.disk.filter (fun t => t.loc.path == env.pathId p),
          replayAt after.pending t.loc t = t := by
        intro t ht
        have htp := (List.mem_filter.1 ht).2
        have hnone : after.pending.filter (fun o => o.loc == t.loc) = [] := by
          rw [List.filter_eq_nil_iff]
          intro o ho hloc
          have ho_path : o.loc.path = env.pathId p := by
            rw [beq_iff_eq.1 hloc]; exact beq_iff_eq.1 htp
          have hmem : o ∈ AnthologyIndex.pendingAt env after.pending p :=
            List.mem_filter.2 ⟨ho, beq_iff_eq.2 ho_path⟩
          rw [hp_nil] at hmem; cases hmem
        have hreplay : ∀ (ps : List Pending) (l : Loc) (t0 : Task),
            (∀ o ∈ ps, o.loc ≠ l) → replayAt ps l t0 = t0 := by
          intro ps l t0 hno
          induction ps generalizing t0 with
          | nil => rfl
          | cons o os ih =>
            simp only [replayAt, List.foldl_cons, ite_eq_right (hno o List.mem_cons_self)]
            exact ih t0 (fun x hx => hno x (List.mem_cons_of_mem _ hx))
        exact hreplay after.pending t.loc t (fun o ho hloc => by
          have := List.filter_eq_nil_iff.1 hnone o ho
          simp [hloc] at this)
      have hcomm : (after.disk.map (fun t => replayAt after.pending t.loc t)).filter
          (fun t => t.loc.path == env.pathId p) =
          (after.disk.filter (fun t => t.loc.path == env.pathId p)).map
            (fun t => replayAt after.pending t.loc t) := by
        rw [List.filter_map]
        have h1 : (after.disk.filter ((fun t => t.loc.path == env.pathId p) ∘ fun t => replayAt after.pending t.loc t)) =
            after.disk.filter (fun t => t.loc.path == env.pathId p) :=
          List.filter_congr (fun t _ => by simp only [Function.comp_apply, AnthologyAgenda.replayAt_loc])
        rw [h1]
      rw [hcomm, List.map_congr_left hmap_id, List.map_id', hdisk_after]
    refine ⟨hp_nil, hdisp, fun stored today a x hq hv => ?_⟩
    rw [hq] at hv
    have hrep := reparse_gives_the_acted_task_proof parse (env.pathId p) file stored today a x hv
    obtain ⟨e, he, hist, _, new, hnew, y, hy, hyf, _⟩ := hrep
    obtain ⟨_, _, _, hutf_f, _, _, _, _⟩ := everything_else_survives_proof parse (env.pathId p) file (.act stored today a) x hv
    refine ⟨e, he, hist, new, hnew, y.task, ?_, ?_, ?_⟩
    · rw [hdisp]
      simp only [r, hq, tasksOf, hutf_f, ite_true]
      exact List.mem_map.2 ⟨y, hy, rfl⟩
    · exact congrArg Facts.task hyf
    · have h1 := congrArg (fun f : Facts => f.task.loc.offset) hyf
      have hloc := AnthologyAgenda.applyAction_keeps_loc (acted hnew)
      simpa [Facts.offset, reflag, hloc] using h1
  · have hcond : i.contentAt p = AnthologyIndex.shownAs j p b.base ∧
        j.contentAt p = AnthologyIndex.shownAs j p b.content := by
      rw [hi, hj, hshown_base, hshown_cont, hsame]
      exact ⟨rfl, rfl⟩
    rw [hpend_eq, ite_eq_left hcond, hb_id, hb_edit, hj_tasks]
    cases hv : (run parse (env.pathId p) file q).verdict <;> rfl

end AnthologyWriteback
