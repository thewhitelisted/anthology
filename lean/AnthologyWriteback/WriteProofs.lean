import AnthologyWriteback.ActedProofs
import AnthologyWriteback.SetAims

namespace AnthologyWriteback

open Anthology AnthologyAgenda
open AnthologyParse (Span)

theorem meaningTokens_sched_eq (text : Bytes) (r : TaskSyntax) :
    meaningTokens text r Meaning.isSched = (schedTokens text r).map (·.1) := by
  unfold meaningTokens schedTokens
  induction r.lineTokens text with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.filterMap_cons]
    cases hm : meaning text x with
    | none => simp [ih]
    | some m => cases m <;> simp [Meaning.isSched, ih]

theorem meaningTokens_due_eq (text : Bytes) (r : TaskSyntax) :
    meaningTokens text r Meaning.isDue = (dueTokens text r).map (·.1) := by
  unfold meaningTokens dueTokens
  induction r.lineTokens text with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.filterMap_cons]
    cases hm : meaning text x with
    | none => simp [ih]
    | some m => cases m <;> simp [Meaning.isDue, ih]

theorem meaningTokens_repeat_eq (text : Bytes) (r : TaskSyntax) :
    meaningTokens text r Meaning.isRepeat = (repeatTokens text r).map (·.1) := by
  unfold meaningTokens repeatTokens
  induction r.lineTokens text with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.filterMap_cons]
    cases hm : meaning text x with
    | none => simp [ih]
    | some m => cases m <;> simp [Meaning.isRepeat, ih]

theorem meaningTokens_invalid_eq (text : Bytes) (r : TaskSyntax) :
    meaningTokens text r Meaning.isInvalid = invalidTokens text r := by
  unfold meaningTokens invalidTokens
  refine List.filter_congr (fun t _ => ?_)
  cases meaning text t with
  | none => rfl
  | some m => cases m <;> rfl

theorem first_sched_updated {text : Bytes} {r : TaskSyntax} {edits : List Splice}
    {t0 : Token} {d0 d : Date}
    (hhead : (schedTokens text r).head? = some (t0, d0))
    (ht0_upd : meaning (splice text edits) t0 = some (.sched d))
    (hbefore : ∀ t ∈ r.lineTokens text, ∀ d', meaning (splice text edits) t = some (.sched d') →
      t = t0 ∨ meaning text t = some (.sched d')) :
    ((r.lineTokens text).filterMap (fun t =>
      match meaning (splice text edits) t with
      | some (.sched d') => some (t, d')
      | _ => none)).head?.map (·.2) = some d := by
  have haux : ∀ (l : List Token),
      (l.filterMap (fun t => match meaning text t with | some (.sched x) => some (t, x) | _ => none)).head? = some (t0, d0) →
      (∀ t ∈ l, ∀ d', meaning (splice text edits) t = some (.sched d') →
        t = t0 ∨ meaning text t = some (.sched d')) →
      (l.filterMap (fun t => match meaning (splice text edits) t with | some (.sched x) => some (t, x) | _ => none)).head?.map (·.2) = some d := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons x xs ih =>
      intro hh hbef
      simp only [List.filterMap_cons] at hh ⊢
      cases hm : meaning text x with
      | none =>
        simp only [hm] at hh
        cases hm2 : meaning (splice text edits) x with
        | none => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
        | some m2 =>
          cases m2 with
          | sched d' =>
            rcases hbef x List.mem_cons_self d' hm2 with rfl | h0
            · rw [ht0_upd] at hm2; cases hm2; simp
            · rw [hm] at h0; cases h0
          | due _ => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
          | repeats _ => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
          | invalid => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
      | some m =>
        cases m with
        | sched d1 =>
          simp only [hm, List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hh
          obtain ⟨rfl, rfl⟩ := hh
          simp [ht0_upd]
        | due _ =>
          simp only [hm] at hh
          cases hm2 : meaning (splice text edits) x with
          | none => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
          | some m2 =>
            cases m2 with
            | sched d' =>
              rcases hbef x List.mem_cons_self d' hm2 with rfl | h0
              · rw [ht0_upd] at hm2; cases hm2; simp
              · rw [hm] at h0; cases h0
            | due _ => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
            | repeats _ => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
            | invalid => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
        | repeats _ =>
          simp only [hm] at hh
          cases hm2 : meaning (splice text edits) x with
          | none => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
          | some m2 =>
            cases m2 with
            | sched d' =>
              rcases hbef x List.mem_cons_self d' hm2 with rfl | h0
              · rw [ht0_upd] at hm2; cases hm2; simp
              · rw [hm] at h0; cases h0
            | due _ => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
            | repeats _ => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
            | invalid => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
        | invalid =>
          simp only [hm] at hh
          cases hm2 : meaning (splice text edits) x with
          | none => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
          | some m2 =>
            cases m2 with
            | sched d' =>
              rcases hbef x List.mem_cons_self d' hm2 with rfl | h0
              · rw [ht0_upd] at hm2; cases hm2; simp
              · rw [hm] at h0; cases h0
            | due _ => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
            | repeats _ => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
            | invalid => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
  exact haux (r.lineTokens text) hhead hbefore

theorem first_due_updated {text : Bytes} {r : TaskSyntax} {edits : List Splice}
    {t0 : Token} {d0 d : Date} {f : Token → Token}
    (hhead : (dueTokens text r).head? = some (t0, d0))
    (ht0_upd : meaning (splice text edits) (f t0) = some (.due d))
    (hbefore : ∀ t ∈ r.lineTokens text, ∀ d', meaning (splice text edits) (f t) = some (.due d') →
      t = t0 ∨ meaning text t = some (.due d')) :
    ((r.lineTokens text).filterMap (fun t =>
      match meaning (splice text edits) (f t) with
      | some (.due d') => some (f t, d')
      | _ => none)).head?.map (·.2) = some d := by
  have haux : ∀ (l : List Token),
      (l.filterMap (fun t => match meaning text t with | some (.due x) => some (t, x) | _ => none)).head? = some (t0, d0) →
      (∀ t ∈ l, ∀ d', meaning (splice text edits) (f t) = some (.due d') →
        t = t0 ∨ meaning text t = some (.due d')) →
      (l.filterMap (fun t => match meaning (splice text edits) (f t) with | some (.due x) => some (f t, x) | _ => none)).head?.map (·.2) = some d := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons x xs ih =>
      intro hh hbef
      simp only [List.filterMap_cons] at hh ⊢
      cases hm : meaning text x with
      | none =>
        simp only [hm] at hh
        cases hm2 : meaning (splice text edits) (f x) with
        | none => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
        | some m2 =>
          cases m2 with
          | due d' =>
            rcases hbef x List.mem_cons_self d' hm2 with rfl | h0
            · rw [ht0_upd] at hm2; cases hm2; simp
            · rw [hm] at h0; cases h0
          | sched _ => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
          | repeats _ => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
          | invalid => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
      | some m =>
        cases m with
        | due d1 =>
          simp only [hm, List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hh
          obtain ⟨rfl, rfl⟩ := hh
          simp [ht0_upd]
        | sched _ =>
          simp only [hm] at hh
          cases hm2 : meaning (splice text edits) (f x) with
          | none => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
          | some m2 =>
            cases m2 with
            | due d' =>
              rcases hbef x List.mem_cons_self d' hm2 with rfl | h0
              · rw [ht0_upd] at hm2; cases hm2; simp
              · rw [hm] at h0; cases h0
            | sched _ => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
            | repeats _ => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
            | invalid => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
        | repeats _ =>
          simp only [hm] at hh
          cases hm2 : meaning (splice text edits) (f x) with
          | none => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
          | some m2 =>
            cases m2 with
            | due d' =>
              rcases hbef x List.mem_cons_self d' hm2 with rfl | h0
              · rw [ht0_upd] at hm2; cases hm2; simp
              · rw [hm] at h0; cases h0
            | sched _ => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
            | repeats _ => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
            | invalid => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
        | invalid =>
          simp only [hm] at hh
          cases hm2 : meaning (splice text edits) (f x) with
          | none => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
          | some m2 =>
            cases m2 with
            | due d' =>
              rcases hbef x List.mem_cons_self d' hm2 with rfl | h0
              · rw [ht0_upd] at hm2; cases hm2; simp
              · rw [hm] at h0; cases h0
            | sched _ => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
            | repeats _ => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
            | invalid => exact ih hh (fun t ht => hbef t (List.mem_cons_of_mem _ ht))
  exact haux (r.lineTokens text) hhead hbefore

theorem meaning_of_replace_single {text : Bytes} {r : TaskSyntax} {edits : List Splice}
    {t : Token} {d : Date}
    (htok : taskOk text r = true)
    (hok : InOrderWithin text edits)
    (hlen_eq : ∀ ed ∈ edits, ed.put.length = 10 ∧ ed.span.stop - ed.span.start = 10)
    (hed_in_tok : ∀ ed ∈ edits, ∃ t' ∈ r.lineTokens text, ed.span = t'.arg)
    (ht_in : t ∈ r.lineTokens text)
    (hed : ⟨t.arg, formatDate d⟩ ∈ edits)
    (hd : InRange d) :
    (∀ d0, meaning text t = some (.sched d0) → meaning (splice text edits) t = some (.sched d)) ∧
    (∀ d0, meaning text t = some (.due d0) → meaning (splice text edits) t = some (.due d)) := by
  have htoks_ok : ∀ t' ∈ r.tokens, tokenOk text t' = true := by
    simp only [taskOk, Bool.and_eq_true] at htok
    exact fun t' ht' => List.all_eq_true.1 htok.1.1.2 t' ht'
  have htoks_pw : r.tokens.Pairwise (fun a b => a.span.stop ≤ b.span.start) := by
    simp only [taskOk, Bool.and_eq_true, decide_eq_true_eq] at htok; exact htok.1.2
  have hmt := (List.mem_filter.1 ht_in).1
  have htb := tokenOk_boundaries (htoks_ok t hmt)
  have hlen_eq' : ∀ ed ∈ edits, ed.put.length = ed.span.stop - ed.span.start := fun ed h => by
    have := hlen_eq ed h; omega
  have hname_cl : clearOf text edits t.name = true := by
    simp only [clearOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    refine ⟨⟨by omega, by omega⟩, fun ed' hed' => ?_⟩
    obtain ⟨t', ht', harg'⟩ := hed_in_tok ed' hed'
    have hmt' := (List.mem_filter.1 ht').1
    have htb' := tokenOk_boundaries (htoks_ok t' hmt')
    by_cases heq : t' = t
    · subst heq; rw [harg']; exact Or.inr ⟨by omega, by omega⟩
    · rcases pairwise_mem_or_mem htoks_pw hmt' hmt heq with h1 | h2
      · rw [harg']; exact Or.inl (by omega)
      · rw [harg']; exact Or.inr ⟨by omega, by omega⟩
  have ha : slice (splice text edits) t.arg = formatDate d := by
    have h10 := (hlen_eq ⟨t.arg, formatDate d⟩ hed).2
    dsimp only at h10
    have h := slice_splice_put hok hed (fun x hx hle =>
      List.contains_iff_mem.2 (List.mem_filter.2 ⟨hx, decide_eq_true hle⟩)) (by dsimp only; omega)
    dsimp only at h
    have hsp_sh : t.arg.start +
        ((edits.filter (fun e => decide (e.span.stop ≤ t.arg.start))).map (·.put.length)).sum -
        ((edits.filter (fun e => decide (e.span.stop ≤ t.arg.start))).map (fun e => e.span.stop - e.span.start)).sum =
        t.arg.start :=
      congrArg Span.start (shiftSpan_eq_self_of_len_eq hlen_eq')
    rw [hsp_sh] at h
    have hsp_len : (⟨t.arg.start, t.arg.start + (formatDate d).length⟩ : Span) = t.arg := by
      cases harg : t.arg with
      | mk a1 a2 => simp only [formatDate_len] at h10 ⊢; simp only [harg] at h10 htb; congr 1; omega
    rw [hsp_len] at h; exact h
  have hn : slice (splice text edits) t.name = slice text t.name := by
    have h := slice_splice_shiftSpan hok hname_cl
    rw [shiftSpan_eq_self_of_len_eq hlen_eq'] at h; exact h
  constructor
  · intro d0 h0
    have hsn := schedName_of_meaning_sched (by omega) h0
    exact meaning_sched_of_formatDate (by rw [hn, hsn.1]) ha hd
  · intro d0 h0
    have hdn := dueName_of_meaning_due (by omega) h0
    exact meaning_due_of_formatDate (by rw [hn, hdn.1]) ha hd

theorem actedSyntax_toFacts {parse : Parser} {path : Nat} {text : Bytes}
    {e : Entry} {today : Date} {a : Action} {new : Task} {edits : List Splice}
    (he : e ∈ entriesOf parse path text)
    (htok : taskOk text e.source = true)
    (htoday : InRange today)
    (hdefer : actionInRange a)
    (hnew : new ∈ outcomes e today a)
    (hedits : edits ∈ permitted text e.source e.task new a)
    (hsa : editStandsAlone text (parse text) e.source a edits = true)
    (hset : setsTokens a = false)
    (hin : insideLine text e.offset edits = true)
    (hok : InOrderWithin text edits) :
    let next := splice text edits
    (entryOf path next (actedSyntax e.source e.task a edits)).toFacts =
      ⟨reflag new, lineAt next e.offset⟩ := by
  dsimp only
  obtain ⟨r, _, rfl⟩ := List.mem_map.1 he
  dsimp only [entryOf] at htok hnew hedits hsa hin ⊢
  have hlok : lineOk text r = true := by
    simp only [taskOk, Bool.and_eq_true] at htok; exact htok.1.1.1
  have htoks_ok : ∀ t ∈ r.tokens, tokenOk text t = true := by
    simp only [taskOk, Bool.and_eq_true] at htok
    exact fun t ht => List.all_eq_true.1 htok.1.1.2 t ht
  have htoks_pw : r.tokens.Pairwise (fun a b => a.span.stop ≤ b.span.start) := by
    simp only [taskOk, Bool.and_eq_true, decide_eq_true_eq] at htok; exact htok.1.2
  have hbox_in := box_inside hlok
  have hpri_cl : r.priorities.all (fun p => clearOf text edits p.1) = true := by
    simp only [editStandsAlone, Bool.and_eq_true] at hsa; exact hsa.1.1.2
  have htok_cl : r.tokens.all (fun t =>
      edits.any (fun e => cuts e t || t.arg == e.span) ||
        (tokenSpans t).all (clearOf text edits)) = true := by
    simp only [editStandsAlone, changesToken, hset, Bool.and_eq_true] at hsa; exact hsa.1.2
  have hact_eq : actOn true true [taskOf path text r] today (taskOf path text r).loc a = .updated new := by
    unfold outcomes accepted at hnew
    cases ha : actOn true true [taskOf path text r] today (taskOf path text r).loc a with
    | refused why => rw [ha] at hnew; simp at hnew
    | updated t => rw [ha] at hnew; simp only [List.mem_singleton] at hnew; subst hnew; rfl
  have hst_open : (taskOf path text r).status = .open_ := by
    unfold actOn at hact_eq
    simp only [List.find?_cons, beq_self_eq_true] at hact_eq
    split at hact_eq
    · cases hact_eq
    · rename_i hnot; exact Classical.byContradiction (fun h => hnot h)
  have happly : applyAction true true today (taskOf path text r) a = .updated new := by
    unfold actOn at hact_eq
    simp only [List.find?_cons, beq_self_eq_true] at hact_eq
    split at hact_eq
    · cases hact_eq
    · exact hact_eq
  have hnew_dates := new_dates_inRange htoday hdefer hnew
  have hnew_text : new.text = (taskOf path text r).text := applyAction_keeps_text happly
  have hcb_bounds : r.checkbox.start < r.checkbox.stop := by
    have := lineOk_checkbox_bytes hlok; omega
  have hfinish : (actedSyntax r (taskOf path text r) a edits).lineStart (splice text edits) = r.lineStart text ∧
      taskOf path (splice text edits) (actedSyntax r (taskOf path text r) a edits) = reflag new →
      (entryOf path (splice text edits) (actedSyntax r (taskOf path text r) a edits)).toFacts =
        ⟨reflag new, lineAt (splice text edits) (r.lineStart text)⟩ := by
    intro ⟨hls, htf⟩
    simp only [entryOf, htf]
    congr 1
    have hcb_le := fun ed hed => (permitted_boundaries htok rfl hedits ed hed).1
    obtain ⟨hls_cb, _⟩ := splice_lineStop_of_cb hlok hin hok hcb_le
    have hcb_sh : shiftSpan edits r.checkbox = r.checkbox :=
      shiftSpan_eq_self (fun ed hed => ⟨by have := hcb_le ed hed; omega, (hok.1 ed hed).1⟩)
    show lineAt (splice text edits) (shiftSpan edits r.checkbox).start =
      lineAt (splice text edits) (r.lineStart text)
    rw [hcb_sh]
    have hls_next := (line_is_the_whole_line (splice text edits) r.checkbox.start).1 (by
      have hlen := splice_length_eq hok
      have := lineOk_checkbox_bytes hlok
      have hsum_le : (edits.map (fun e => e.span.stop - e.span.start)).sum ≤ text.length - (r.checkbox.start + 1) := by
        have hgen : ∀ (l : List Splice) (lo : Nat),
            (∀ e ∈ l, lo ≤ e.span.start ∧ e.span.start ≤ e.span.stop ∧ e.span.stop ≤ text.length) →
            l.Pairwise (fun x y => x.span.stop ≤ y.span.start) →
            (l.map (fun e => e.span.stop - e.span.start)).sum ≤ text.length - lo := by
          intro l; induction l with
          | nil => intro _ _ _; simp
          | cons x xs ih =>
            intro lo hbd hpw
            have hx := hbd x List.mem_cons_self
            obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hpw
            have hxs := ih x.span.stop (fun y hy => ⟨h1 y hy, (hbd y (List.mem_cons_of_mem _ hy)).2⟩) h2
            simp only [List.map_cons, List.sum_cons]; omega
        exact hgen edits (r.checkbox.start + 1) (fun ed hed => ⟨hcb_le ed hed, hok.1 ed hed⟩) hok.2
      omega)
    have h2 := (isLineAt_is_lineAt hls_next.1).2
    rw [hls_cb] at h2
    exact h2.symm
  apply hfinish
  have hsched_head_mem : ∀ {t0 : Token} {d0 : Date}, (schedTokens text r).head? = some (t0, d0) →
      t0 ∈ r.lineTokens text ∧ meaning text t0 = some (.sched d0) ∧ r.checkbox.stop ≤ t0.arg.start ∧ t0.arg.stop - t0.arg.start = 10 := by
    intro t0 d0 hh
    have hm : (t0, d0) ∈ schedTokens text r := List.mem_of_head? hh
    obtain ⟨t', ht', hmt'⟩ := List.mem_filterMap.1 hm
    cases hm' : meaning text t' with
    | none => rw [hm'] at hmt'; cases hmt'
    | some m =>
      cases m with
      | sched d' =>
        rw [hm'] at hmt'; cases hmt'
        have hht := (List.mem_filter.1 ht').2
        simp only [TaskSyntax.holds, Bool.and_eq_true, decide_eq_true_eq] at hht
        have htb := tokenOk_boundaries (htoks_ok t0 (List.mem_filter.1 ht').1)
        have hsn := schedName_of_meaning_sched (by omega) hm'
        exact ⟨ht', hm', by omega, hsn.2.2⟩
      | due _ => rw [hm'] at hmt'; cases hmt'
      | repeats _ => rw [hm'] at hmt'; cases hmt'
      | invalid => rw [hm'] at hmt'; cases hmt'
  have hdue_head_mem : ∀ {t0 : Token} {d0 : Date}, (dueTokens text r).head? = some (t0, d0) →
      t0 ∈ r.lineTokens text ∧ meaning text t0 = some (.due d0) ∧ r.checkbox.stop ≤ t0.arg.start ∧ t0.arg.stop - t0.arg.start = 10 := by
    intro t0 d0 hh
    have hm : (t0, d0) ∈ dueTokens text r := List.mem_of_head? hh
    obtain ⟨t', ht', hmt'⟩ := List.mem_filterMap.1 hm
    cases hm' : meaning text t' with
    | none => rw [hm'] at hmt'; cases hmt'
    | some m =>
      cases m with
      | due d' =>
        rw [hm'] at hmt'; cases hmt'
        have hht := (List.mem_filter.1 ht').2
        simp only [TaskSyntax.holds, Bool.and_eq_true, decide_eq_true_eq] at hht
        have htb := tokenOk_boundaries (htoks_ok t0 (List.mem_filter.1 ht').1)
        have hdn := dueName_of_meaning_due (by omega) hm'
        exact ⟨ht', hm', by omega, hdn.2.2⟩
      | sched _ => rw [hm'] at hmt'; cases hmt'
      | repeats _ => rw [hm'] at hmt'; cases hmt'
      | invalid => rw [hm'] at hmt'; cases hmt'
  have hsched_ed_cases : ∀ d ed, ed ∈ schedEdits text r (taskOf path text r) d →
      (∃ t0 d0, (schedTokens text r).head? = some (t0, d0) ∧ ed = ⟨t0.arg, formatDate d⟩) ∨
      (schedTokens text r = [] ∧ ∃ p, r.checkbox.stop ≤ p ∧ p ≤ r.lineStop text ∧
        (p = r.checkbox.stop ∨ beforeTrailingBlanks text r p = true) ∧ ed = ⟨⟨p, p⟩, schedText d⟩) := by
    intro d ed hed
    unfold schedEdits at hed
    cases hs : (taskOf path text r).sched with
    | some d0 =>
      simp only [hs, Option.isSome_some, ↓reduceIte, meaningTokens_sched_eq] at hed
      cases hst : schedTokens text r with
      | nil => simp [taskOf, reflag, hst] at hs
      | cons p0 ps =>
        rw [hst] at hed
        simp only [List.map_cons, List.take_succ_cons, List.take_zero, List.map_nil,
          List.mem_singleton] at hed
        simp only [taskOf, reflag, hst, List.head?_cons, Option.map_some, Option.some.injEq] at hs
        left; exact ⟨p0.1, p0.2, rfl, hed⟩
    | none =>
      simp only [hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.mem_map,
        List.mem_append, List.mem_filter, List.mem_singleton] at hed
      obtain ⟨p, hp, rfl⟩ := hed
      have hnil : schedTokens text r = [] := by
        cases hst : schedTokens text r with
        | nil => rfl
        | cons _ _ => simp [taskOf, reflag, hst] at hs
      right
      rcases hp with ⟨hrng, hbtb⟩ | rfl
      · have hmem_r : p ∈ List.range (r.lineStop text + 1) := List.mem_of_mem_drop hrng
        rw [List.mem_range] at hmem_r
        have hge : r.checkbox.stop ≤ p := by
          rw [List.range_eq_range', List.drop_range'] at hrng
          obtain ⟨k, _, rfl⟩ := List.mem_range'.1 hrng; omega
        exact ⟨hnil, p, hge, by omega, Or.inr hbtb, rfl⟩
      · exact ⟨hnil, r.checkbox.stop, Nat.le_refl _, hbox_in.1, Or.inl rfl, rfl⟩
  have hdue_ed_cases : ∀ d ed, ed ∈ dueEdits text r d →
      ∃ t0 d0, (dueTokens text r).head? = some (t0, d0) ∧ ed = ⟨t0.arg, formatDate d⟩ := by
    intro d ed hed
    unfold dueEdits at hed
    rw [meaningTokens_due_eq] at hed
    cases hdt : dueTokens text r with
    | nil => rw [hdt] at hed; simp at hed
    | cons p0 ps =>
      rw [hdt] at hed
      simp only [List.map_cons, List.take_succ_cons, List.take_zero, List.map_nil,
        List.mem_singleton] at hed
      exact ⟨p0.1, p0.2, rfl, hed⟩
  cases a with
  | setRepeat _ _ => cases hset
  | setDue _ => cases hset
  | cancel =>
    simp only [permitted, List.mem_singleton] at hedits
    subst hedits
    unfold applyAction at happly
    cases happly
    exact acted_case_mark htok hin hok hpri_cl htok_cl rfl (by simp [actedStatus]) rfl rfl rfl rfl rfl rfl
  | defer d =>
    simp only [permitted, List.mem_map, List.mem_flatMap, Option.mem_toList] at hedits
    obtain ⟨ed, ⟨d', hd', hed⟩, rfl⟩ := hedits
    unfold applyAction at happly
    cases happly
    simp only [Option.some.injEq] at hd'; subst hd'
    rcases hsched_ed_cases d ed hed with ⟨t0, d0, hhead, rfl⟩ | ⟨hnil, p, hpin1, hpin2, hppos, rfl⟩
    · obtain ⟨ht0_in, hm0, hcb0, h10⟩ := hsched_head_mem hhead
      have hd_in : InRange d := hdefer
      have hlen_eq : ∀ ed : Splice, ed ∈ [⟨t0.arg, formatDate d⟩] → ed.put.length = 10 ∧ ed.span.stop - ed.span.start = 10 := by
        intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨formatDate_len d, h10⟩
      have hed_in_tok : ∀ ed : Splice, ed ∈ [⟨t0.arg, formatDate d⟩] → ∃ t ∈ r.lineTokens text, ed.span = t.arg ∧ (meaning text t).isSome = true := by
        intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨t0, ht0_in, rfl, by rw [hm0]; rfl⟩
      have ht0_upd := (meaning_of_replace_single htok hok hlen_eq
        (fun x hx => by obtain ⟨t, ht, hs, _⟩ := hed_in_tok x hx; exact ⟨t, ht, hs⟩)
        ht0_in List.mem_cons_self hd_in).1 d0 hm0
      have hmean_other : ∀ t ∈ r.lineTokens text, t ≠ t0 →
          meaning (splice text [⟨t0.arg, formatDate d⟩]) t = meaning text t := by
        intro t ht hne
        have hmt := (List.mem_filter.1 ht).1
        have hcl := List.all_eq_true.1 htok_cl t hmt
        simp only [Bool.or_eq_true, List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq] at hcl
        rcases hcl with hc | hgood
        · rcases hc with hcut | harg
          · simp [cuts, formatDate] at hcut
          · exfalso
            have htb := tokenOk_boundaries (htoks_ok t hmt)
            have htb0 := tokenOk_boundaries (htoks_ok t0 (List.mem_filter.1 ht0_in).1)
            rcases pairwise_mem_or_mem htoks_pw hmt (List.mem_filter.1 ht0_in).1 hne with h1 | h2
            · rw [harg] at htb; omega
            · rw [harg] at htb; omega
        · have hlen_eq' : ∀ ed : Splice, ed ∈ [⟨t0.arg, formatDate d⟩] → ed.put.length = ed.span.stop - ed.span.start :=
            fun ed hed' => by have := hlen_eq ed hed'; omega
          have hn := slice_splice_shiftSpan hok (List.all_eq_true.1 hgood t.name (by simp [tokenSpans]))
          have ha := slice_splice_shiftSpan hok (List.all_eq_true.1 hgood t.arg (by simp [tokenSpans]))
          rw [shiftSpan_eq_self_of_len_eq hlen_eq'] at hn ha
          unfold meaning; rw [hn, ha]
      exact acted_case_replace htok hin hok hpri_cl htok_cl
        (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hcb0)
        hlen_eq hed_in_tok
        (fun t ht => by
          by_cases heq : t = t0
          · subst heq; exact Or.inr ⟨d, hd_in, List.mem_cons_self, Or.inl ⟨d0, hm0⟩⟩
          · left; intro x hx harg; simp only [List.mem_singleton] at hx; subst hx
            dsimp only at harg
            have htb := tokenOk_boundaries (htoks_ok t (List.mem_filter.1 ht).1)
            have htb0 := tokenOk_boundaries (htoks_ok t0 (List.mem_filter.1 ht0_in).1)
            rcases pairwise_mem_or_mem htoks_pw (List.mem_filter.1 ht).1 (List.mem_filter.1 ht0_in).1 heq with h1 | h2
            · rw [harg] at htb; omega
            · rw [harg] at htb; omega)
        rfl rfl rfl
        (first_sched_updated hhead ht0_upd (fun t ht d' hm' => by
          by_cases heq : t = t0
          · exact Or.inl heq
          · right; rw [← hmean_other t ht heq]; exact hm')).symm
        (by
          simp only [taskOf, reflag, dueTokens, ← List.head?_map, List.map_filterMap]
          congr 1
          refine list_filterMap_congr (fun t ht => ?_)
          by_cases heq : t = t0
          · subst heq; rw [ht0_upd, hm0]
          · rw [hmean_other t ht heq]; cases meaning text t with | none => rfl | some m => cases m <;> rfl)
        rfl rfl rfl
    · exact acted_case_insert htok hin hok hpri_cl htok_cl
        (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hpin1)
        hdefer ⟨hpin1, hpin2⟩ hppos (by simp)
        (fun x hx hne => by simp only [List.mem_singleton] at hx; exact absurd hx hne)
        hnil rfl rfl rfl rfl
        (by
          simp only [taskOf, reflag, dueTokens]
          have hmean_all : ∀ t ∈ r.lineTokens text,
              meaning (splice text [⟨⟨p, p⟩, schedText d⟩]) (shiftToken [⟨⟨p, p⟩, schedText d⟩] t) = meaning text t := by
            intro t ht
            have hmt := (List.mem_filter.1 ht).1
            have hcl := List.all_eq_true.1 htok_cl t hmt
            simp only [Bool.or_eq_true, List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq] at hcl
            rcases hcl with hc | hgood
            · exfalso
              rcases hc with hcut | harg
              · simp [cuts, schedText] at hcut
              · have htb := tokenOk_boundaries (htoks_ok t hmt)
                have h40 : text[p - 1]? = some 40 := by have := htb.2.2.2.2.2.2.2.1; rw [harg] at this; exact this
                have h41 : text[p]? = some 41 := by have := htb.2.2.2.2.2.2.2.2.1; rw [harg] at this; exact this
                rcases hppos with rfl | hbtb
                · have hcb := lineOk_checkbox_bytes hlok
                  rw [show r.checkbox.stop - 1 = r.checkbox.start + 2 by omega, hcb.2.2.2.2] at h40; cases h40
                · by_cases hlt : p < r.lineStop text
                  · simp only [beforeTrailingBlanks, Bool.and_eq_true, List.all_eq_true] at hbtb
                    have h41_in : (slice text ⟨p, r.lineStop text⟩)[0]? = some 41 := by
                      simp only [slice, List.getElem?_take_of_lt (show 0 < r.lineStop text - p by omega),
                        List.getElem?_drop, Nat.add_zero]; exact h41
                    have := hbtb.1 41 (List.mem_of_getElem? h41_in); simp [isBlank] at this
                  · have hpeq : p = r.lineStop text := by omega
                    subst hpeq
                    have hls_r := (line_is_the_whole_line text r.checkbox.start).1 (by have := lineOk_checkbox_bytes hlok; omega)
                    have h_end := hls_r.1.2.2.2.1
                    rw [show lineStart text r.checkbox.start + (lineAt text r.checkbox.start).length = r.lineStop text from lineStop_eq text r.checkbox.start,
                      List.head?_drop, h41] at h_end
                    simp [isEol] at h_end
            · have hn := slice_splice_shiftSpan hok (List.all_eq_true.1 hgood t.name (by simp [tokenSpans]))
              have ha := slice_splice_shiftSpan hok (List.all_eq_true.1 hgood t.arg (by simp [tokenSpans]))
              unfold meaning; dsimp only [shiftToken]; rw [hn, ha]
          have haux : ∀ l : List Token, (∀ t ∈ l, t ∈ r.lineTokens text) →
              (l.filterMap (fun t => match meaning (splice text [⟨⟨p, p⟩, schedText d⟩]) (shiftToken [⟨⟨p, p⟩, schedText d⟩] t) with
                | some (.due d') => some (shiftToken [⟨⟨p, p⟩, schedText d⟩] t, d')
                | _ => none)).head?.map (·.2) =
              (l.filterMap (fun t => match meaning text t with
                | some (.due d') => some (t, d')
                | _ => none)).head?.map (·.2) := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons x xs ih =>
              intro hl
              simp only [List.filterMap_cons, hmean_all x (hl x List.mem_cons_self)]
              cases meaning text x with
              | none => exact ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
              | some m =>
                cases m with
                | due _ => simp
                | sched _ => exact ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
                | repeats _ => exact ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
                | invalid => exact ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
          exact (haux (r.lineTokens text) (fun _ h => h)).symm)
          rfl rfl rfl
  | deferDay =>
    simp only [permitted, List.mem_map, List.mem_flatMap, Option.mem_toList] at hedits
    obtain ⟨ed, ⟨d', hd', hed⟩, rfl⟩ := hedits
    dsimp only [applyAction] at happly
    split at happly
    · cases happly
    · have hnew_eq : new = { taskOf path text r with sched := some (nextDay (deferBase today (taskOf path text r))) } :=
        (Local.updated.inj happly).symm
      subst hnew_eq
      simp only [Option.some.injEq] at hd'
      have hd_eq : nextDay (deferBase today (taskOf path text r)) = d' := hd'
      rw [hd_eq] at hnew hact_eq happly hnew_dates hnew_text hfinish ⊢
      have hd_in : InRange d' := hnew_dates.1 d' rfl
      rcases hsched_ed_cases d' ed hed with ⟨t0, d0, hhead, rfl⟩ | ⟨hnil, p, hpin1, hpin2, hppos, rfl⟩
      · obtain ⟨ht0_in, hm0, hcb0, h10⟩ := hsched_head_mem hhead
        have hlen_eq : ∀ ed : Splice, ed ∈ [⟨t0.arg, formatDate d'⟩] → ed.put.length = 10 ∧ ed.span.stop - ed.span.start = 10 := by
          intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨formatDate_len d', h10⟩
        have hed_in_tok : ∀ ed : Splice, ed ∈ [⟨t0.arg, formatDate d'⟩] → ∃ t ∈ r.lineTokens text, ed.span = t.arg ∧ (meaning text t).isSome = true := by
          intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨t0, ht0_in, rfl, by rw [hm0]; rfl⟩
        have ht0_upd := (meaning_of_replace_single htok hok hlen_eq
          (fun x hx => by obtain ⟨t, ht, hs, _⟩ := hed_in_tok x hx; exact ⟨t, ht, hs⟩)
          ht0_in List.mem_cons_self hd_in).1 d0 hm0
        have hmean_other : ∀ t ∈ r.lineTokens text, t ≠ t0 →
            meaning (splice text [⟨t0.arg, formatDate d'⟩]) t = meaning text t := by
          intro t ht hne
          have hmt := (List.mem_filter.1 ht).1
          have hcl := List.all_eq_true.1 htok_cl t hmt
          simp only [Bool.or_eq_true, List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq] at hcl
          rcases hcl with hc | hgood
          · rcases hc with hcut | harg
            · simp [cuts, formatDate] at hcut
            · exfalso
              have htb := tokenOk_boundaries (htoks_ok t hmt)
              have htb0 := tokenOk_boundaries (htoks_ok t0 (List.mem_filter.1 ht0_in).1)
              rcases pairwise_mem_or_mem htoks_pw hmt (List.mem_filter.1 ht0_in).1 hne with h1 | h2
              · rw [harg] at htb; omega
              · rw [harg] at htb; omega
          · have hlen_eq' : ∀ ed : Splice, ed ∈ [⟨t0.arg, formatDate d'⟩] → ed.put.length = ed.span.stop - ed.span.start :=
              fun ed hed' => by have := hlen_eq ed hed'; omega
            have hn := slice_splice_shiftSpan hok (List.all_eq_true.1 hgood t.name (by simp [tokenSpans]))
            have ha := slice_splice_shiftSpan hok (List.all_eq_true.1 hgood t.arg (by simp [tokenSpans]))
            rw [shiftSpan_eq_self_of_len_eq hlen_eq'] at hn ha
            unfold meaning; rw [hn, ha]
        exact acted_case_replace htok hin hok hpri_cl htok_cl
          (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hcb0)
          hlen_eq hed_in_tok
          (fun t ht => by
            by_cases heq : t = t0
            · subst heq; exact Or.inr ⟨d', hd_in, List.mem_cons_self, Or.inl ⟨d0, hm0⟩⟩
            · left; intro x hx harg; simp only [List.mem_singleton] at hx; subst hx
              dsimp only at harg
              have htb := tokenOk_boundaries (htoks_ok t (List.mem_filter.1 ht).1)
              have htb0 := tokenOk_boundaries (htoks_ok t0 (List.mem_filter.1 ht0_in).1)
              rcases pairwise_mem_or_mem htoks_pw (List.mem_filter.1 ht).1 (List.mem_filter.1 ht0_in).1 heq with h1 | h2
              · rw [harg] at htb; omega
              · rw [harg] at htb; omega)
          rfl rfl rfl
          (first_sched_updated hhead ht0_upd (fun t ht d1 hm' => by
            by_cases heq : t = t0
            · exact Or.inl heq
            · right; rw [← hmean_other t ht heq]; exact hm')).symm
          (by
            simp only [taskOf, reflag, dueTokens, ← List.head?_map, List.map_filterMap]
            congr 1
            refine list_filterMap_congr (fun t ht => ?_)
            by_cases heq : t = t0
            · subst heq; rw [ht0_upd, hm0]
            · rw [hmean_other t ht heq]; cases meaning text t with | none => rfl | some m => cases m <;> rfl)
          rfl rfl rfl
      · exact acted_case_insert htok hin hok hpri_cl htok_cl
          (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hpin1)
          hd_in ⟨hpin1, hpin2⟩ hppos (by simp)
          (fun x hx hne => by simp only [List.mem_singleton] at hx; exact absurd hx hne)
          hnil rfl rfl rfl rfl
          (by
            simp only [taskOf, reflag, dueTokens]
            have hmean_all : ∀ t ∈ r.lineTokens text,
                meaning (splice text [⟨⟨p, p⟩, schedText d'⟩]) (shiftToken [⟨⟨p, p⟩, schedText d'⟩] t) = meaning text t := by
              intro t ht
              have hmt := (List.mem_filter.1 ht).1
              have hcl := List.all_eq_true.1 htok_cl t hmt
              simp only [Bool.or_eq_true, List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq] at hcl
              rcases hcl with hc | hgood
              · exfalso
                rcases hc with hcut | harg
                · simp [cuts, schedText] at hcut
                · have htb := tokenOk_boundaries (htoks_ok t hmt)
                  have h40 : text[p - 1]? = some 40 := by have := htb.2.2.2.2.2.2.2.1; rw [harg] at this; exact this
                  have h41 : text[p]? = some 41 := by have := htb.2.2.2.2.2.2.2.2.1; rw [harg] at this; exact this
                  rcases hppos with rfl | hbtb
                  · have hcb := lineOk_checkbox_bytes hlok
                    rw [show r.checkbox.stop - 1 = r.checkbox.start + 2 by omega, hcb.2.2.2.2] at h40; cases h40
                  · by_cases hlt : p < r.lineStop text
                    · simp only [beforeTrailingBlanks, Bool.and_eq_true, List.all_eq_true] at hbtb
                      have h41_in : (slice text ⟨p, r.lineStop text⟩)[0]? = some 41 := by
                        simp only [slice, List.getElem?_take_of_lt (show 0 < r.lineStop text - p by omega),
                          List.getElem?_drop, Nat.add_zero]; exact h41
                      have := hbtb.1 41 (List.mem_of_getElem? h41_in); simp [isBlank] at this
                    · have hpeq : p = r.lineStop text := by omega
                      subst hpeq
                      have hls_r := (line_is_the_whole_line text r.checkbox.start).1 (by have := lineOk_checkbox_bytes hlok; omega)
                      have h_end := hls_r.1.2.2.2.1
                      rw [show lineStart text r.checkbox.start + (lineAt text r.checkbox.start).length = r.lineStop text from lineStop_eq text r.checkbox.start,
                        List.head?_drop, h41] at h_end
                      simp [isEol] at h_end
              · have hn := slice_splice_shiftSpan hok (List.all_eq_true.1 hgood t.name (by simp [tokenSpans]))
                have ha := slice_splice_shiftSpan hok (List.all_eq_true.1 hgood t.arg (by simp [tokenSpans]))
                unfold meaning; dsimp only [shiftToken]; rw [hn, ha]
            have haux : ∀ l : List Token, (∀ t ∈ l, t ∈ r.lineTokens text) →
                (l.filterMap (fun t => match meaning (splice text [⟨⟨p, p⟩, schedText d'⟩]) (shiftToken [⟨⟨p, p⟩, schedText d'⟩] t) with
                  | some (.due d1) => some (shiftToken [⟨⟨p, p⟩, schedText d'⟩] t, d1)
                  | _ => none)).head?.map (·.2) =
                (l.filterMap (fun t => match meaning text t with
                  | some (.due d1) => some (t, d1)
                  | _ => none)).head?.map (·.2) := by
              intro l; induction l with
              | nil => intro _; rfl
              | cons x xs ih =>
                intro hl
                simp only [List.filterMap_cons, hmean_all x (hl x List.mem_cons_self)]
                cases meaning text x with
                | none => exact ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
                | some m =>
                  cases m with
                  | due _ => simp
                  | sched _ => exact ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
                  | repeats _ => exact ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
                  | invalid => exact ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
            exact (haux (r.lineTokens text) (fun _ h => h)).symm)
          rfl rfl rfl
  | removeInvalid =>
    simp only [permitted, meaningTokens_invalid_eq, List.mem_map] at hedits
    obtain ⟨t1, ht1_take, rfl⟩ := hedits
    dsimp only [applyAction] at happly
    split at happly
    · cases happly
    · have hnew_eq : new = { taskOf path text r with invalid := (taskOf path text r).invalid - 1 } :=
        (Local.updated.inj happly).symm
      subst hnew_eq
      cases hinv_l : invalidTokens text r with
      | nil => rw [hinv_l] at ht1_take; simp at ht1_take
      | cons t1' ts =>
        rw [hinv_l] at ht1_take
        simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at ht1_take
        subst ht1_take
        have ht1_mem : t1 ∈ invalidTokens text r := by rw [hinv_l]; exact List.mem_cons_self
        have ht1_lt : t1 ∈ r.lineTokens text := (List.mem_filter.1 ht1_mem).1
        have ht1_inv : meaning text t1 = some .invalid := by
          have h := (List.mem_filter.1 ht1_mem).2; simpa using h
        have hcb_le_cut : ∀ ed ∈ [t1].map (cutEdit text), r.checkbox.stop ≤ ed.span.start := by
          intro ed hed; simp only [List.map_cons, List.map_nil, List.mem_singleton] at hed; subst hed
          have hht := (List.mem_filter.1 ht1_lt).2
          simp only [TaskSyntax.holds, Bool.and_eq_true, decide_eq_true_eq] at hht
          have hcp := cutEdit_props (htoks_ok t1 (List.mem_filter.1 ht1_lt).1)
          rcases hcp.2.2 with hs | ⟨hs, _, hbl, _⟩
          · omega
          · by_cases hgt : r.checkbox.stop < t1.span.start
            · omega
            · exfalso
              have heq_st : t1.span.start = r.checkbox.stop := by omega
              have hcb := lineOk_checkbox_bytes hlok
              rw [heq_st, show r.checkbox.stop - 1 = r.checkbox.start + 2 by omega, hcb.2.2.2.2] at hbl
              simp [isBlank] at hbl
        have hkeep_sched :
            (((r.lineTokens text).filter (fun t => ![t1].contains t)).filterMap (fun t =>
              match meaning text t with | some (.sched d) => some (t, d) | _ => none)) =
            schedTokens text r := by
          unfold schedTokens
          have haux : ∀ l : List Token,
              ((l.filter (fun t => ![t1].contains t)).filterMap (fun t =>
                match meaning text t with | some (.sched d) => some (t, d) | _ => none)) =
              (l.filterMap (fun t =>
                match meaning text t with | some (.sched d) => some (t, d) | _ => none)) := by
            intro l; induction l with
            | nil => rfl
            | cons x xs ih =>
              by_cases heq : x = t1
              · rw [heq]
                have hc : ([t1] : List Token).contains t1 = true := by simp
                rw [List.filter_cons, hc]
                simp only [Bool.not_true, List.filterMap_cons, ht1_inv]
                exact ih
              · have hc : ([t1] : List Token).contains x = false := by simp [heq]
                rw [List.filter_cons, hc]
                simp only [Bool.not_false, ↓reduceIte, List.filterMap_cons]
                rw [ih]
          exact haux (r.lineTokens text)
        have hkeep_due :
            (((r.lineTokens text).filter (fun t => ![t1].contains t)).filterMap (fun t =>
              match meaning text t with | some (.due d) => some (t, d) | _ => none)) =
            dueTokens text r := by
          unfold dueTokens
          have haux : ∀ l : List Token,
              ((l.filter (fun t => ![t1].contains t)).filterMap (fun t =>
                match meaning text t with | some (.due d) => some (t, d) | _ => none)) =
              (l.filterMap (fun t =>
                match meaning text t with | some (.due d) => some (t, d) | _ => none)) := by
            intro l; induction l with
            | nil => rfl
            | cons x xs ih =>
              by_cases heq : x = t1
              · rw [heq]
                have hc : ([t1] : List Token).contains t1 = true := by simp
                rw [List.filter_cons, hc]
                simp only [Bool.not_true, List.filterMap_cons, ht1_inv]
                exact ih
              · have hc : ([t1] : List Token).contains x = false := by simp [heq]
                rw [List.filter_cons, hc]
                simp only [Bool.not_false, ↓reduceIte, List.filterMap_cons]
                rw [ih]
          exact haux (r.lineTokens text)
        have hkeep_rep :
            (((r.lineTokens text).filter (fun t => ![t1].contains t)).filterMap (fun t =>
              match meaning text t with | some (.repeats rule) => some (t, rule) | _ => none)) =
            repeatTokens text r := by
          unfold repeatTokens
          have haux : ∀ l : List Token,
              ((l.filter (fun t => ![t1].contains t)).filterMap (fun t =>
                match meaning text t with | some (.repeats rule) => some (t, rule) | _ => none)) =
              (l.filterMap (fun t =>
                match meaning text t with | some (.repeats rule) => some (t, rule) | _ => none)) := by
            intro l; induction l with
            | nil => rfl
            | cons x xs ih =>
              by_cases heq : x = t1
              · rw [heq]
                have hc : ([t1] : List Token).contains t1 = true := by simp
                rw [List.filter_cons, hc]
                simp only [Bool.not_true, List.filterMap_cons, ht1_inv]
                exact ih
              · have hc : ([t1] : List Token).contains x = false := by simp [heq]
                rw [List.filter_cons, hc]
                simp only [Bool.not_false, ↓reduceIte, List.filterMap_cons]
                rw [ih]
          exact haux (r.lineTokens text)
        have hinv_sub1 :
            (((r.lineTokens text).filter (fun t => ![t1].contains t)).filter
              (fun t => meaning text t == some .invalid)).length =
            (invalidTokens text r).length - 1 := by
          have hnd : (r.lineTokens text).Nodup := by
            unfold TaskSyntax.lineTokens
            have hpw_lt := htoks_pw.filter (fun t => r.holds text t.span)
            refine hpw_lt.imp_of_mem (fun {a b} ha _ hab => ?_)
            intro heq; subst heq
            have htb := tokenOk_boundaries (htoks_ok a (List.mem_filter.1 ha).1)
            omega
          have hnd_inv : (invalidTokens text r).Nodup := hnd.filter _
          have hfilt_comm :
              ((r.lineTokens text).filter (fun t => ![t1].contains t)).filter
                (fun t => meaning text t == some .invalid) =
              (invalidTokens text r).filter (fun t => ![t1].contains t) := by
            simp only [invalidTokens, List.filter_filter]
            exact List.filter_congr (fun t _ => Bool.and_comm _ _)
          rw [hfilt_comm, hinv_l]
          rw [hinv_l] at hnd_inv
          have hnot_in : t1 ∉ ts := (List.nodup_cons.1 hnd_inv).1
          have hts_eq : ts.filter (fun t => ![t1].contains t) = ts := by
            rw [List.filter_eq_self]
            intro t ht
            have hne : t ≠ t1 := fun h => hnot_in (h ▸ ht)
            simp [hne]
          have hc : ([t1] : List Token).contains t1 = true := by simp
          rw [List.filter_cons, hc]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hts_eq, List.length_cons, Nat.add_sub_cancel]
        exact acted_case_cut (cutList := [t1]) htok
          (fun t ht => by simp only [List.mem_singleton] at ht; subst ht; exact ⟨ht1_lt, by rw [ht1_inv]; rfl⟩)
          (List.pairwise_singleton _ _) hin hok hpri_cl htok_cl hcb_le_cut
          rfl rfl rfl
          (by exact congrArg (fun l => l.head?.map (·.2)) hkeep_sched.symm)
          (by exact congrArg (fun l => l.head?.map (·.2)) hkeep_due.symm)
          (by exact congrArg (fun l => l.head?.map (·.2)) hkeep_rep.symm)
          (by simp only [taskOf, reflag]; exact hinv_sub1.symm)
          rfl
  | removeRepeat =>
    simp only [permitted, List.mem_singleton] at hedits
    subst hedits
    dsimp only [applyAction] at happly
    split at happly
    · have hnew_eq : new = { taskOf path text r with rule := none, pastMax := false } :=
        (Local.updated.inj happly).symm
      subst hnew_eq
      let cutList := meaningTokens text r Meaning.isRepeat
      have hcut_sub : ∀ t ∈ cutList, t ∈ r.lineTokens text ∧ (meaning text t).isSome = true := by
        intro t ht
        obtain ⟨h1, h2⟩ := List.mem_filter.1 ht
        refine ⟨h1, ?_⟩
        cases hm : meaning text t with
        | none => rw [hm] at h2; simp at h2
        | some _ => rfl
      have hcut_pw : cutList.Pairwise (fun x y => x.span.stop ≤ y.span.start) :=
        (htoks_pw.filter _).filter _
      have hcb_le_cut : ∀ ed ∈ cutList.map (cutEdit text), r.checkbox.stop ≤ ed.span.start := by
        intro ed hed
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hed
        have hht := (List.mem_filter.1 (hcut_sub t ht).1).2
        simp only [TaskSyntax.holds, Bool.and_eq_true, decide_eq_true_eq] at hht
        have hcp := cutEdit_props (htoks_ok t (List.mem_filter.1 (hcut_sub t ht).1).1)
        rcases hcp.2.2 with hs | ⟨hs, _, hbl, _⟩
        · omega
        · by_cases hgt : r.checkbox.stop < t.span.start
          · omega
          · exfalso
            have heq_st : t.span.start = r.checkbox.stop := by omega
            have hcb := lineOk_checkbox_bytes hlok
            rw [heq_st, show r.checkbox.stop - 1 = r.checkbox.start + 2 by omega, hcb.2.2.2.2] at hbl
            simp [isBlank] at hbl
      have hcut_is_rep : ∀ t ∈ r.lineTokens text, cutList.contains t = (meaning text t).any Meaning.isRepeat := by
        intro t ht
        cases hm : (meaning text t).any Meaning.isRepeat with
        | true =>
          exact List.contains_iff_mem.2 (List.mem_filter.2 ⟨ht, hm⟩)
        | false =>
          by_cases hmem : t ∈ cutList
          · have := (List.mem_filter.1 hmem).2; rw [hm] at this; cases this
          · cases hc : cutList.contains t with
            | false => rfl
            | true => exact absurd (List.contains_iff_mem.1 hc) hmem
      have hsched_same :
          (((r.lineTokens text).filter (fun t => !cutList.contains t)).filterMap (fun t =>
            match meaning text t with | some (.sched d) => some (t, d) | _ => none)) =
          schedTokens text r := by
        unfold schedTokens
        have haux : ∀ l : List Token, (∀ t ∈ l, t ∈ r.lineTokens text) →
            ((l.filter (fun t => !cutList.contains t)).filterMap (fun t =>
              match meaning text t with | some (.sched d) => some (t, d) | _ => none)) =
            (l.filterMap (fun t =>
              match meaning text t with | some (.sched d) => some (t, d) | _ => none)) := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons x xs ih =>
            intro hl
            have hih := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
            rw [List.filter_cons, hcut_is_rep x (hl x List.mem_cons_self)]
            cases hm : meaning text x with
            | none => simp only [Option.any_none, Bool.not_false, ↓reduceIte, List.filterMap_cons, hm]; exact hih
            | some m => cases m <;> simp only [Option.any_some, Meaning.isRepeat, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, List.filterMap_cons, hm] <;> rw [hih]
        exact haux (r.lineTokens text) (fun _ h => h)
      have hdue_same :
          (((r.lineTokens text).filter (fun t => !cutList.contains t)).filterMap (fun t =>
            match meaning text t with | some (.due d) => some (t, d) | _ => none)) =
          dueTokens text r := by
        unfold dueTokens
        have haux : ∀ l : List Token, (∀ t ∈ l, t ∈ r.lineTokens text) →
            ((l.filter (fun t => !cutList.contains t)).filterMap (fun t =>
              match meaning text t with | some (.due d) => some (t, d) | _ => none)) =
            (l.filterMap (fun t =>
              match meaning text t with | some (.due d) => some (t, d) | _ => none)) := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons x xs ih =>
            intro hl
            have hih := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
            rw [List.filter_cons, hcut_is_rep x (hl x List.mem_cons_self)]
            cases hm : meaning text x with
            | none => simp only [Option.any_none, Bool.not_false, ↓reduceIte, List.filterMap_cons, hm]; exact hih
            | some m => cases m <;> simp only [Option.any_some, Meaning.isRepeat, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, List.filterMap_cons, hm] <;> rw [hih]
        exact haux (r.lineTokens text) (fun _ h => h)
      have hrep_nil :
          (((r.lineTokens text).filter (fun t => !cutList.contains t)).filterMap (fun t =>
            match meaning text t with | some (.repeats rule) => some (t, rule) | _ => none)) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro t ht
        obtain ⟨h1, h2⟩ := List.mem_filter.1 ht
        rw [hcut_is_rep t h1] at h2
        cases hm : meaning text t with
        | none => rfl
        | some m => cases m with
          | repeats _ => rw [hm] at h2; simp [Meaning.isRepeat] at h2
          | sched _ => rfl
          | due _ => rfl
          | invalid => rfl
      have hinv_same :
          (((r.lineTokens text).filter (fun t => !cutList.contains t)).filter
            (fun t => meaning text t == some .invalid)) = invalidTokens text r := by
        unfold invalidTokens
        rw [List.filter_filter]
        refine List.filter_congr (fun t ht => ?_)
        rw [hcut_is_rep t ht]
        cases meaning text t with
        | none => rfl
        | some m => cases m <;> rfl
      exact acted_case_cut (cutList := cutList) htok hcut_sub hcut_pw hin hok hpri_cl htok_cl hcb_le_cut
        rfl rfl rfl
        (by exact congrArg (fun l => l.head?.map (·.2)) hsched_same.symm)
        (by exact congrArg (fun l => l.head?.map (·.2)) hdue_same.symm)
        (by exact (congrArg (fun l => l.head?.map (·.2)) hrep_nil).symm)
        (by simp only [taskOf, reflag, hinv_same])
        rfl
    · cases happly
  | done =>
    unfold permitted at hedits
    cases hrule_none : (taskOf path text r).rule.isNone with
    | true =>
      simp only [hrule_none, ↓reduceIte, List.mem_singleton] at hedits
      subst hedits
      dsimp only [applyAction] at happly
      cases hru : (taskOf path text r).rule with
      | some _ => rw [hru] at hrule_none; simp at hrule_none
      | none =>
        rw [hru] at happly
        dsimp only at happly
        have hnew_eq : new = { taskOf path text r with status := .done } := by
          have := (Local.updated.inj happly).symm
          simpa [hru] using this
        subst hnew_eq
        exact acted_case_mark htok hin hok hpri_cl htok_cl rfl
          (by simp [actedStatus, hru]) rfl rfl rfl rfl rfl rfl
    | false =>
      simp only [hrule_none, Bool.false_eq_true, ↓reduceIte] at hedits
      dsimp only [applyAction] at happly
      cases hru : (taskOf path text r).rule with
      | none => rw [hru] at hrule_none; simp at hrule_none
      | some rule =>
        rw [hru] at happly
        dsimp only at happly
        split at happly
        · cases happly
        · have hnew_eq : new = { taskOf path text r with
              sched := (advance ⟨(taskOf path text r).sched, (taskOf path text r).due⟩ rule today).sched,
              due := (advance ⟨(taskOf path text r).sched, (taskOf path text r).due⟩ rule today).due } := by
            have := (Local.updated.inj happly).symm
            simpa [hru] using this
          subst hnew_eq
          have hstatus_eq : r.status = .open_ := by
            simp only [taskOf, reflag] at hst_open; exact hst_open
          have hacted_st : actedStatus (taskOf path text r) r.status .done = .open_ := by
            simp [actedStatus, hru, hstatus_eq]
          have hst : (taskOf path text r).status = .open_ := hst_open
          cases hns : (advance ⟨(taskOf path text r).sched, (taskOf path text r).due⟩ rule today).sched with
          | none =>
            cases hnd : (advance ⟨(taskOf path text r).sched, (taskOf path text r).due⟩ rule today).due with
            | none => simp [hns, hnd] at hedits
            | some d_due =>
              rw [hns, hnd] at hedits
              simp only [List.mem_map] at hedits
              obtain ⟨ed, hed, rfl⟩ := hedits
              obtain ⟨t_due, d0, hhead_d, rfl⟩ := hdue_ed_cases d_due ed hed
              obtain ⟨htd_in, hmd0, hcbd0, h10d⟩ := hdue_head_mem hhead_d
              have hdd_in : InRange d_due := hnew_dates.2 d_due hnd
              have hlen_eq : ∀ x : Splice, x ∈ [⟨t_due.arg, formatDate d_due⟩] → x.put.length = 10 ∧ x.span.stop - x.span.start = 10 := by
                intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨formatDate_len d_due, h10d⟩
              have hed_in_tok : ∀ x : Splice, x ∈ [⟨t_due.arg, formatDate d_due⟩] → ∃ t ∈ r.lineTokens text, x.span = t.arg ∧ (meaning text t).isSome = true := by
                intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨t_due, htd_in, rfl, by rw [hmd0]; rfl⟩
              have htd_upd := (meaning_of_replace_single htok hok hlen_eq
                (fun x hx => by obtain ⟨t, ht, hs, _⟩ := hed_in_tok x hx; exact ⟨t, ht, hs⟩)
                htd_in List.mem_cons_self hdd_in).2 d0 hmd0
              have hmean_other : ∀ t ∈ r.lineTokens text, t ≠ t_due →
                  meaning (splice text [⟨t_due.arg, formatDate d_due⟩]) t = meaning text t := by
                intro t ht hne
                have hmt := (List.mem_filter.1 ht).1
                have hcl := List.all_eq_true.1 htok_cl t hmt
                simp only [Bool.or_eq_true, List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq] at hcl
                rcases hcl with hc | hgood
                · rcases hc with hcut | harg
                  · simp [cuts, formatDate] at hcut
                  · exfalso
                    have htb := tokenOk_boundaries (htoks_ok t hmt)
                    have htb0 := tokenOk_boundaries (htoks_ok t_due (List.mem_filter.1 htd_in).1)
                    rcases pairwise_mem_or_mem htoks_pw hmt (List.mem_filter.1 htd_in).1 hne with h1 | h2
                    · rw [harg] at htb; omega
                    · rw [harg] at htb; omega
                · have hlen_eq' : ∀ ed : Splice, ed ∈ [⟨t_due.arg, formatDate d_due⟩] → ed.put.length = ed.span.stop - ed.span.start :=
                    fun ed hed' => by have := hlen_eq ed hed'; omega
                  have hn := slice_splice_shiftSpan hok (List.all_eq_true.1 hgood t.name (by simp [tokenSpans]))
                  have ha := slice_splice_shiftSpan hok (List.all_eq_true.1 hgood t.arg (by simp [tokenSpans]))
                  rw [shiftSpan_eq_self_of_len_eq hlen_eq'] at hn ha
                  unfold meaning; rw [hn, ha]
              have hno_sched_old : (taskOf path text r).sched = none := by
                obtain ⟨placed, _, _, _, noDue, _, both⟩ :=
                  advance_advances_by_the_rule ⟨(taskOf path text r).sched, (taskOf path text r).due⟩ rule today
                cases hts : (taskOf path text r).sched with
                | none => rfl
                | some s0 =>
                  cases htd : (taskOf path text r).due with
                  | none => rw [hts, htd] at noDue hns; rw [noDue rfl] at hns; cases hns
                  | some d1 => rw [hts, htd] at both hns; rw [both s0 d1 rfl rfl] at hns; cases hns
              exact acted_case_replace htok hin hok hpri_cl htok_cl
                (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hcbd0)
                hlen_eq hed_in_tok
                (fun t ht => by
                  by_cases heq : t = t_due
                  · subst heq; exact Or.inr ⟨d_due, hdd_in, List.mem_cons_self, Or.inr ⟨d0, hmd0⟩⟩
                  · left; intro x hx harg; simp only [List.mem_singleton] at hx; subst hx
                    dsimp only at harg
                    have htb := tokenOk_boundaries (htoks_ok t (List.mem_filter.1 ht).1)
                    have htb0 := tokenOk_boundaries (htoks_ok t_due (List.mem_filter.1 htd_in).1)
                    rcases pairwise_mem_or_mem htoks_pw (List.mem_filter.1 ht).1 (List.mem_filter.1 htd_in).1 heq with h1 | h2
                    · rw [harg] at htb; omega
                    · rw [harg] at htb; omega)
                rfl (by simp [hacted_st, hst]) rfl
                (by
                  rw [← hno_sched_old]
                  simp only [taskOf, reflag, schedTokens]
                  congr 1; congr 1
                  refine list_filterMap_congr (fun t ht => ?_)
                  by_cases heq : t = t_due
                  · subst heq; rw [htd_upd, hmd0]
                  · rw [hmean_other t ht heq]; cases meaning text t with | none => rfl | some m => cases m <;> rfl)
                (by
                  exact (first_due_updated (f := id) hhead_d htd_upd (fun t ht d1 hm' => by
                    by_cases heq : t = t_due
                    · exact Or.inl heq
                    · right; rw [← hmean_other t ht heq]; exact hm')).symm)
                rfl rfl rfl
          | some d_sched =>
            have hds_in : InRange d_sched := hnew_dates.1 d_sched hns
            cases hnd : (advance ⟨(taskOf path text r).sched, (taskOf path text r).due⟩ rule today).due with
            | none =>
              rw [hns, hnd] at hedits
              simp only [List.mem_map] at hedits
              obtain ⟨ed, hed, rfl⟩ := hedits
              have hno_due_old : (taskOf path text r).due = none := by
                obtain ⟨placed, _, _, _, _, noSched, both⟩ :=
                  advance_advances_by_the_rule ⟨(taskOf path text r).sched, (taskOf path text r).due⟩ rule today
                cases htd : (taskOf path text r).due with
                | none => rfl
                | some d1 =>
                  cases hts : (taskOf path text r).sched with
                  | none => rw [hts, htd] at noSched hnd; rw [noSched rfl (by simp)] at hnd; cases hnd
                  | some s0 => rw [hts, htd] at both hnd; rw [both s0 d1 rfl rfl] at hnd; cases hnd
              rcases hsched_ed_cases d_sched ed hed with ⟨t0, d0, hhead, rfl⟩ | ⟨hnil, p, hpin1, hpin2, hppos, rfl⟩
              · obtain ⟨ht0_in, hm0, hcb0, h10⟩ := hsched_head_mem hhead
                have hlen_eq : ∀ x : Splice, x ∈ [⟨t0.arg, formatDate d_sched⟩] → x.put.length = 10 ∧ x.span.stop - x.span.start = 10 := by
                  intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨formatDate_len d_sched, h10⟩
                have hed_in_tok : ∀ x : Splice, x ∈ [⟨t0.arg, formatDate d_sched⟩] → ∃ t ∈ r.lineTokens text, x.span = t.arg ∧ (meaning text t).isSome = true := by
                  intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨t0, ht0_in, rfl, by rw [hm0]; rfl⟩
                have ht0_upd := (meaning_of_replace_single htok hok hlen_eq
                  (fun x hx => by obtain ⟨t, ht, hs, _⟩ := hed_in_tok x hx; exact ⟨t, ht, hs⟩)
                  ht0_in List.mem_cons_self hds_in).1 d0 hm0
                have hmean_other : ∀ t ∈ r.lineTokens text, t ≠ t0 →
                    meaning (splice text [⟨t0.arg, formatDate d_sched⟩]) t = meaning text t := by
                  intro t ht hne
                  have hmt := (List.mem_filter.1 ht).1
                  have hcl := List.all_eq_true.1 htok_cl t hmt
                  simp only [Bool.or_eq_true, List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq] at hcl
                  rcases hcl with hc | hgood
                  · rcases hc with hcut | harg
                    · simp [cuts, formatDate] at hcut
                    · exfalso
                      have htb := tokenOk_boundaries (htoks_ok t hmt)
                      have htb0 := tokenOk_boundaries (htoks_ok t0 (List.mem_filter.1 ht0_in).1)
                      rcases pairwise_mem_or_mem htoks_pw hmt (List.mem_filter.1 ht0_in).1 hne with h1 | h2
                      · rw [harg] at htb; omega
                      · rw [harg] at htb; omega
                  · have hlen_eq' : ∀ ed : Splice, ed ∈ [⟨t0.arg, formatDate d_sched⟩] → ed.put.length = ed.span.stop - ed.span.start :=
                      fun ed hed' => by have := hlen_eq ed hed'; omega
                    have hn := slice_splice_shiftSpan hok (List.all_eq_true.1 hgood t.name (by simp [tokenSpans]))
                    have ha := slice_splice_shiftSpan hok (List.all_eq_true.1 hgood t.arg (by simp [tokenSpans]))
                    rw [shiftSpan_eq_self_of_len_eq hlen_eq'] at hn ha
                    unfold meaning; rw [hn, ha]
                exact acted_case_replace htok hin hok hpri_cl htok_cl
                  (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hcb0)
                  hlen_eq hed_in_tok
                  (fun t ht => by
                    by_cases heq : t = t0
                    · subst heq; exact Or.inr ⟨d_sched, hds_in, List.mem_cons_self, Or.inl ⟨d0, hm0⟩⟩
                    · left; intro x hx harg; simp only [List.mem_singleton] at hx; subst hx
                      dsimp only at harg
                      have htb := tokenOk_boundaries (htoks_ok t (List.mem_filter.1 ht).1)
                      have htb0 := tokenOk_boundaries (htoks_ok t0 (List.mem_filter.1 ht0_in).1)
                      rcases pairwise_mem_or_mem htoks_pw (List.mem_filter.1 ht).1 (List.mem_filter.1 ht0_in).1 heq with h1 | h2
                      · rw [harg] at htb; omega
                      · rw [harg] at htb; omega)
                  rfl (by simp [hacted_st, hst]) rfl
                  (by
                    exact (first_sched_updated hhead ht0_upd (fun t ht d1 hm' => by
                      by_cases heq : t = t0
                      · exact Or.inl heq
                      · right; rw [← hmean_other t ht heq]; exact hm')).symm)
                  (by
                    rw [← hno_due_old]
                    simp only [taskOf, reflag, dueTokens, ← List.head?_map, List.map_filterMap]
                    congr 1
                    refine list_filterMap_congr (fun t ht => ?_)
                    by_cases heq : t = t0
                    · subst heq; rw [ht0_upd, hm0]
                    · rw [hmean_other t ht heq]; cases meaning text t with | none => rfl | some m => cases m <;> rfl)
                  rfl rfl rfl
              · exact acted_case_insert htok hin hok hpri_cl htok_cl
                  (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hpin1)
                  hds_in ⟨hpin1, hpin2⟩ hppos (by simp)
                  (fun x hx hne => by simp only [List.mem_singleton] at hx; exact absurd hx hne)
                  hnil rfl (by simp [hacted_st, hst]) rfl rfl
                  (by
                    rw [← hno_due_old]
                    simp only [taskOf, reflag, dueTokens]
                    have hmean_all : ∀ t ∈ r.lineTokens text,
                        meaning (splice text [⟨⟨p, p⟩, schedText d_sched⟩]) (shiftToken [⟨⟨p, p⟩, schedText d_sched⟩] t) = meaning text t := by
                      intro t ht
                      have hmt := (List.mem_filter.1 ht).1
                      have hcl := List.all_eq_true.1 htok_cl t hmt
                      simp only [Bool.or_eq_true, List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq] at hcl
                      rcases hcl with hc | hgood
                      · exfalso
                        rcases hc with hcut | harg
                        · simp [cuts, schedText] at hcut
                        · have htb := tokenOk_boundaries (htoks_ok t hmt)
                          have h40 : text[p - 1]? = some 40 := by have := htb.2.2.2.2.2.2.2.1; rw [harg] at this; exact this
                          have h41 : text[p]? = some 41 := by have := htb.2.2.2.2.2.2.2.2.1; rw [harg] at this; exact this
                          rcases hppos with rfl | hbtb
                          · have hcb := lineOk_checkbox_bytes hlok
                            rw [show r.checkbox.stop - 1 = r.checkbox.start + 2 by omega, hcb.2.2.2.2] at h40; cases h40
                          · by_cases hlt : p < r.lineStop text
                            · simp only [beforeTrailingBlanks, Bool.and_eq_true, List.all_eq_true] at hbtb
                              have h41_in : (slice text ⟨p, r.lineStop text⟩)[0]? = some 41 := by
                                simp only [slice, List.getElem?_take_of_lt (show 0 < r.lineStop text - p by omega),
                                  List.getElem?_drop, Nat.add_zero]; exact h41
                              have := hbtb.1 41 (List.mem_of_getElem? h41_in); simp [isBlank] at this
                            · have hpeq : p = r.lineStop text := by omega
                              subst hpeq
                              have hls_r := (line_is_the_whole_line text r.checkbox.start).1 (by have := lineOk_checkbox_bytes hlok; omega)
                              have h_end := hls_r.1.2.2.2.1
                              rw [show lineStart text r.checkbox.start + (lineAt text r.checkbox.start).length = r.lineStop text from lineStop_eq text r.checkbox.start,
                                List.head?_drop, h41] at h_end
                              simp [isEol] at h_end
                      · have hn := slice_splice_shiftSpan hok (List.all_eq_true.1 hgood t.name (by simp [tokenSpans]))
                        have ha := slice_splice_shiftSpan hok (List.all_eq_true.1 hgood t.arg (by simp [tokenSpans]))
                        unfold meaning; dsimp only [shiftToken]; rw [hn, ha]
                    have haux : ∀ l : List Token, (∀ t ∈ l, t ∈ r.lineTokens text) →
                        (l.filterMap (fun t => match meaning (splice text [⟨⟨p, p⟩, schedText d_sched⟩]) (shiftToken [⟨⟨p, p⟩, schedText d_sched⟩] t) with
                          | some (.due d1) => some (shiftToken [⟨⟨p, p⟩, schedText d_sched⟩] t, d1)
                          | _ => none)).head?.map (·.2) =
                        (l.filterMap (fun t => match meaning text t with
                          | some (.due d1) => some (t, d1)
                          | _ => none)).head?.map (·.2) := by
                      intro l; induction l with
                      | nil => intro _; rfl
                      | cons x xs ih =>
                        intro hl
                        simp only [List.filterMap_cons, hmean_all x (hl x List.mem_cons_self)]
                        cases meaning text x with
                        | none => exact ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
                        | some m => cases m with
                          | due _ => rfl
                          | _ => exact ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
                    exact (haux (r.lineTokens text) (fun _ h => h)).symm)
                  rfl rfl rfl
              | some d_due =>
                have hdd_in : InRange d_due := hnew_dates.2 d_due hnd
                rw [hns, hnd] at hedits
                simp only [List.mem_flatMap, List.mem_map] at hedits
                obtain ⟨ed1, hed1, ed2, hed2, heq_eds⟩ := hedits
                obtain ⟨t_due, d0_due, hhead_d, rfl⟩ := hdue_ed_cases d_due ed2 hed2
                obtain ⟨htd_in, hmd0, hcbd0, h10d⟩ := hdue_head_mem hhead_d
                rcases hsched_ed_cases d_sched ed1 hed1 with ⟨t_sched, d0_sched, hhead_s, rfl⟩ | ⟨hnil, p, hpin1, hpin2, hppos, rfl⟩
                · obtain ⟨hts_in, hms0, hcbs0, h10s⟩ := hsched_head_mem hhead_s
                  have hne_sd : t_sched ≠ t_due := fun h => by subst h; rw [hms0] at hmd0; cases hmd0
                  have hmem_s : ⟨t_sched.arg, formatDate d_sched⟩ ∈ edits := by
                    rw [← heq_eds]; split <;> simp
                  have hmem_d : ⟨t_due.arg, formatDate d_due⟩ ∈ edits := by
                    rw [← heq_eds]; split <;> simp
                  have hmem_cases : ∀ x ∈ edits, x = ⟨t_sched.arg, formatDate d_sched⟩ ∨ x = ⟨t_due.arg, formatDate d_due⟩ := by
                    intro x hx; rw [← heq_eds] at hx; split at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                    · exact hx
                    · exact hx.symm
                  have hlen_eq : ∀ x ∈ edits, x.put.length = 10 ∧ x.span.stop - x.span.start = 10 := by
                    intro x hx; rcases hmem_cases x hx with rfl | rfl
                    · exact ⟨formatDate_len d_sched, h10s⟩
                    · exact ⟨formatDate_len d_due, h10d⟩
                  have hed_in_tok : ∀ x ∈ edits, ∃ t ∈ r.lineTokens text, x.span = t.arg ∧ (meaning text t).isSome = true := by
                    intro x hx; rcases hmem_cases x hx with rfl | rfl
                    · exact ⟨t_sched, hts_in, rfl, by rw [hms0]; rfl⟩
                    · exact ⟨t_due, htd_in, rfl, by rw [hmd0]; rfl⟩
                  have hts_upd := (meaning_of_replace_single htok hok hlen_eq
                    (fun x hx => by obtain ⟨t, ht, hs, _⟩ := hed_in_tok x hx; exact ⟨t, ht, hs⟩)
                    hts_in hmem_s hds_in).1 d0_sched hms0
                  have htd_upd := (meaning_of_replace_single htok hok hlen_eq
                    (fun x hx => by obtain ⟨t, ht, hs, _⟩ := hed_in_tok x hx; exact ⟨t, ht, hs⟩)
                    htd_in hmem_d hdd_in).2 d0_due hmd0
                  have hmean_other : ∀ t ∈ r.lineTokens text, t ≠ t_sched → t ≠ t_due →
                      meaning (splice text edits) t = meaning text t := by
                    intro t ht hne1 hne2
                    have hmt := (List.mem_filter.1 ht).1
                    have hcl := List.all_eq_true.1 htok_cl t hmt
                    simp only [Bool.or_eq_true, List.any_eq_true] at hcl
                    rcases hcl with ⟨ed', hed', hbad⟩ | hgood
                    · exfalso
                      simp only [beq_iff_eq] at hbad
                      rcases hbad with hcut | harg
                      · rcases hmem_cases ed' hed' with rfl | rfl <;> simp [cuts, formatDate] at hcut
                      · have htb := tokenOk_boundaries (htoks_ok t hmt)
                        rcases hmem_cases ed' hed' with rfl | rfl
                        · dsimp only at harg
                          have htb0 := tokenOk_boundaries (htoks_ok t_sched (List.mem_filter.1 hts_in).1)
                          rcases pairwise_mem_or_mem htoks_pw hmt (List.mem_filter.1 hts_in).1 hne1 with h1 | h2 <;>
                            (rw [harg] at htb; omega)
                        · dsimp only at harg
                          have htb0 := tokenOk_boundaries (htoks_ok t_due (List.mem_filter.1 htd_in).1)
                          rcases pairwise_mem_or_mem htoks_pw hmt (List.mem_filter.1 htd_in).1 hne2 with h1 | h2 <;>
                            (rw [harg] at htb; omega)
                    · have hlen_eq' : ∀ ed ∈ edits, ed.put.length = ed.span.stop - ed.span.start :=
                        fun ed hed' => by have := hlen_eq ed hed'; omega
                      have hn := slice_splice_shiftSpan hok (List.all_eq_true.1 hgood t.name (by simp [tokenSpans]))
                      have ha := slice_splice_shiftSpan hok (List.all_eq_true.1 hgood t.arg (by simp [tokenSpans]))
                      rw [shiftSpan_eq_self_of_len_eq hlen_eq'] at hn ha
                      unfold meaning; rw [hn, ha]
                  exact acted_case_replace htok hin hok hpri_cl htok_cl
                    (fun x hx => by rcases hmem_cases x hx with rfl | rfl; exact hcbs0; exact hcbd0)
                    hlen_eq hed_in_tok
                    (fun t ht => by
                      by_cases h1 : t = t_sched
                      · subst h1; exact Or.inr ⟨d_sched, hds_in, hmem_s, Or.inl ⟨d0_sched, hms0⟩⟩
                      · by_cases h2 : t = t_due
                        · subst h2; exact Or.inr ⟨d_due, hdd_in, hmem_d, Or.inr ⟨d0_due, hmd0⟩⟩
                        · left; intro x hx harg
                          have htb := tokenOk_boundaries (htoks_ok t (List.mem_filter.1 ht).1)
                          rcases hmem_cases x hx with rfl | rfl
                          · dsimp only at harg
                            have htb0 := tokenOk_boundaries (htoks_ok t_sched (List.mem_filter.1 hts_in).1)
                            rcases pairwise_mem_or_mem htoks_pw (List.mem_filter.1 ht).1 (List.mem_filter.1 hts_in).1 h1 with ha | hb <;>
                              (rw [harg] at htb; omega)
                          · dsimp only at harg
                            have htb0 := tokenOk_boundaries (htoks_ok t_due (List.mem_filter.1 htd_in).1)
                            rcases pairwise_mem_or_mem htoks_pw (List.mem_filter.1 ht).1 (List.mem_filter.1 htd_in).1 h2 with ha | hb <;>
                              (rw [harg] at htb; omega))
                    rfl (by simp [hacted_st, hst]) rfl
                    (by
                      exact (first_sched_updated hhead_s hts_upd (fun t ht d1 hm' => by
                        by_cases h1 : t = t_sched
                        · exact Or.inl h1
                        · by_cases h2 : t = t_due
                          · subst h2; rw [htd_upd] at hm'; cases hm'
                          · right; rw [← hmean_other t ht h1 h2]; exact hm')).symm)
                    (by
                      exact (first_due_updated (f := id) hhead_d htd_upd (fun t ht d1 hm' => by
                        by_cases h2 : t = t_due
                        · exact Or.inl h2
                        · by_cases h1 : t = t_sched
                          · subst h1; dsimp only [id] at hm'; rw [hts_upd] at hm'; cases hm'
                          · right; rw [← hmean_other t ht h1 h2]; exact hm')).symm)
                    rfl rfl rfl
                · have hne_ins_due : (⟨⟨p, p⟩, schedText d_sched⟩ : Splice) ≠ ⟨t_due.arg, formatDate d_due⟩ := by
                    intro h; have hs := congrArg Splice.span h; dsimp only at hs
                    have : t_due.arg.stop - t_due.arg.start = 0 := by rw [← hs]; simp
                    omega
                  have hmem_ins : ⟨⟨p, p⟩, schedText d_sched⟩ ∈ edits := by
                    rw [← heq_eds]; split <;> simp
                  have hmem_due : ⟨t_due.arg, formatDate d_due⟩ ∈ edits := by
                    rw [← heq_eds]; split <;> simp
                  have hmem_cases : ∀ x ∈ edits, x = ⟨⟨p, p⟩, schedText d_sched⟩ ∨ x = ⟨t_due.arg, formatDate d_due⟩ := by
                    intro x hx; rw [← heq_eds] at hx; split at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                    · exact hx
                    · exact hx.symm
                  have hins_cnt : edits.count ⟨⟨p, p⟩, schedText d_sched⟩ = 1 := by
                    rw [← heq_eds]; split <;> simp [Ne.symm hne_ins_due]
                  have htd_upd : meaning (splice text edits) (shiftToken edits t_due) = some (.due d_due) := by
                    have hmt := (List.mem_filter.1 htd_in).1
                    have htb := tokenOk_boundaries (htoks_ok t_due hmt)
                    have hdn := dueName_of_meaning_due (by omega) hmd0
                    have hname_cl : clearOf text edits t_due.name = true := by
                      simp only [clearOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
                      refine ⟨⟨by omega, by omega⟩, fun ed' hed' => ?_⟩
                      rcases hmem_cases ed' hed' with rfl | rfl
                      · dsimp only
                        rcases hppos with rfl | hbtb
                        · have hht := (List.mem_filter.1 htd_in).2
                          simp only [TaskSyntax.holds, Bool.and_eq_true, decide_eq_true_eq] at hht
                          exact Or.inl (by omega)
                        · by_cases hle : p ≤ t_due.name.start
                          · exfalso
                            simp only [beforeTrailingBlanks, Bool.and_eq_true, List.all_eq_true] at hbtb
                            have hht := (List.mem_filter.1 htd_in).2
                            simp only [TaskSyntax.holds, Bool.and_eq_true, decide_eq_true_eq] at hht
                            have h41 : text[t_due.arg.stop]? = some 41 := htb.2.2.2.2.2.2.2.2.1
                            have h41_in : (slice text ⟨p, r.lineStop text⟩)[t_due.arg.stop - p]? = some 41 := by
                              simp only [slice, List.getElem?_take_of_lt (show t_due.arg.stop - p < r.lineStop text - p by omega),
                                List.getElem?_drop, show p + (t_due.arg.stop - p) = t_due.arg.stop by omega]
                              exact h41
                            have := hbtb.1 41 (List.mem_of_getElem? h41_in); simp [isBlank] at this
                          · by_cases hge : t_due.name.stop ≤ p
                            · exact Or.inr ⟨by omega, by omega⟩
                            · exfalso
                              simp only [beforeTrailingBlanks, Bool.and_eq_true, List.all_eq_true] at hbtb
                              have hht := (List.mem_filter.1 htd_in).2
                              simp only [TaskSyntax.holds, Bool.and_eq_true, decide_eq_true_eq] at hht
                              have h41 : text[t_due.arg.stop]? = some 41 := htb.2.2.2.2.2.2.2.2.1
                              have h41_in : (slice text ⟨p, r.lineStop text⟩)[t_due.arg.stop - p]? = some 41 := by
                                simp only [slice, List.getElem?_take_of_lt (show t_due.arg.stop - p < r.lineStop text - p by omega),
                                  List.getElem?_drop, show p + (t_due.arg.stop - p) = t_due.arg.stop by omega]
                                exact h41
                              have := hbtb.1 41 (List.mem_of_getElem? h41_in); simp [isBlank] at this
                      · dsimp only; exact Or.inr ⟨by omega, by omega⟩
                    have hn : slice (splice text edits) (shiftSpan edits t_due.name) = dueName := by
                      rw [slice_splice_shiftSpan hok hname_cl, hdn.1]
                    have ha : slice (splice text edits) (shiftSpan edits t_due.arg) = formatDate d_due := by
                      have hput := slice_splice_put hok hmem_due (fun x hx hle =>
                        List.contains_iff_mem.2 (List.mem_filter.2 ⟨hx, decide_eq_true hle⟩)) (by dsimp only; omega)
                      dsimp only at hput
                      have hsp_eq : shiftSpan edits t_due.arg =
                          ⟨t_due.arg.start + ((edits.filter (fun e => decide (e.span.stop ≤ t_due.arg.start))).map (·.put.length)).sum -
                            ((edits.filter (fun e => decide (e.span.stop ≤ t_due.arg.start))).map (fun e => e.span.stop - e.span.start)).sum,
                           t_due.arg.start + ((edits.filter (fun e => decide (e.span.stop ≤ t_due.arg.start))).map (·.put.length)).sum -
                            ((edits.filter (fun e => decide (e.span.stop ≤ t_due.arg.start))).map (fun e => e.span.stop - e.span.start)).sum +
                            (formatDate d_due).length⟩ := by
                        have hrem_le : ((edits.filter (fun e => decide (e.span.stop ≤ t_due.arg.start))).map (fun e => e.span.stop - e.span.start)).sum ≤
                            ((edits.filter (fun e => decide (e.span.stop ≤ t_due.arg.start))).map (·.put.length)).sum := by
                          have haux : ∀ l : List Splice, (∀ e ∈ l, e.span.stop - e.span.start ≤ e.put.length) →
                              (l.map (fun e => e.span.stop - e.span.start)).sum ≤ (l.map (·.put.length)).sum := by
                            intro l; induction l with
                            | nil => intro _; simp
                            | cons x xs ih => intro h; simp only [List.map_cons, List.sum_cons]; have := h x List.mem_cons_self; have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)); omega
                          exact haux _ (fun e he => by
                            rcases hmem_cases e (List.mem_filter.1 he).1 with rfl | rfl
                            · simp [schedText]
                            · simp [formatDate_len]; omega)
                        cases harg : t_due.arg with
                        | mk a1 a2 =>
                          simp only [shiftSpan, formatDate_len] at h10d htb hrem_le ⊢
                          simp only [harg] at h10d htb hrem_le
                          congr 1; omega
                      rw [hsp_eq]; exact hput
                    exact meaning_due_of_formatDate hn ha hdd_in
                  have hmean_other : ∀ t ∈ r.lineTokens text, t ≠ t_due →
                      meaning (splice text edits) (shiftToken edits t) = meaning text t := by
                    intro t ht hne
                    have hmt := (List.mem_filter.1 ht).1
                    have hcl := List.all_eq_true.1 htok_cl t hmt
                    simp only [Bool.or_eq_true, List.any_eq_true] at hcl
                    rcases hcl with ⟨ed', hed', hbad⟩ | hgood
                    · exfalso
                      simp only [beq_iff_eq] at hbad
                      rcases hbad with hcut | harg
                      · rcases hmem_cases ed' hed' with rfl | rfl <;> simp [cuts, schedText, formatDate] at hcut
                      · rcases hmem_cases ed' hed' with rfl | rfl
                        · have htb := tokenOk_boundaries (htoks_ok t hmt)
                          have h40 : text[p - 1]? = some 40 := by have := htb.2.2.2.2.2.2.2.1; rw [harg] at this; exact this
                          have h41 : text[p]? = some 41 := by have := htb.2.2.2.2.2.2.2.2.1; rw [harg] at this; exact this
                          rcases hppos with rfl | hbtb
                          · have hcb := lineOk_checkbox_bytes hlok
                            rw [show r.checkbox.stop - 1 = r.checkbox.start + 2 by omega, hcb.2.2.2.2] at h40; cases h40
                          · by_cases hlt : p < r.lineStop text
                            · simp only [beforeTrailingBlanks, Bool.and_eq_true, List.all_eq_true] at hbtb
                              have h41_in : (slice text ⟨p, r.lineStop text⟩)[0]? = some 41 := by
                                simp only [slice, List.getElem?_take_of_lt (show 0 < r.lineStop text - p by omega),
                                  List.getElem?_drop, Nat.add_zero]; exact h41
                              have := hbtb.1 41 (List.mem_of_getElem? h41_in); simp [isBlank] at this
                            · have hpeq : p = r.lineStop text := by omega
                              subst hpeq
                              have hls_r := (line_is_the_whole_line text r.checkbox.start).1 (by have := lineOk_checkbox_bytes hlok; omega)
                              have h_end := hls_r.1.2.2.2.1
                              rw [show lineStart text r.checkbox.start + (lineAt text r.checkbox.start).length = r.lineStop text from lineStop_eq text r.checkbox.start,
                                List.head?_drop, h41] at h_end
                              simp [isEol] at h_end
                        · dsimp only at harg
                          have htb := tokenOk_boundaries (htoks_ok t hmt)
                          have htb0 := tokenOk_boundaries (htoks_ok t_due (List.mem_filter.1 htd_in).1)
                          rcases pairwise_mem_or_mem htoks_pw hmt (List.mem_filter.1 htd_in).1 hne with h1 | h2 <;>
                            (rw [harg] at htb; omega)
                    · have hn := slice_splice_shiftSpan hok (List.all_eq_true.1 hgood t.name (by simp [tokenSpans]))
                      have ha := slice_splice_shiftSpan hok (List.all_eq_true.1 hgood t.arg (by simp [tokenSpans]))
                      unfold meaning; dsimp only [shiftToken]; rw [hn, ha]
                  exact acted_case_insert htok hin hok hpri_cl htok_cl
                    (fun x hx => by rcases hmem_cases x hx with rfl | rfl; exact hpin1; exact hcbd0)
                    hds_in ⟨hpin1, hpin2⟩ hppos hins_cnt
                    (fun x hx hne => by
                      rcases hmem_cases x hx with rfl | rfl
                      · exact absurd rfl hne
                      · exact ⟨formatDate_len d_due, h10d, t_due, htd_in, d_due, d0_due, rfl, hdd_in, hmd0⟩)
                    hnil rfl (by simp [hacted_st, hst]) rfl rfl
                    (by
                      exact (first_due_updated (f := shiftToken edits) hhead_d htd_upd (fun t ht d1 hm' => by
                        by_cases h2 : t = t_due
                        · exact Or.inl h2
                        · right; rw [← hmean_other t ht h2]; exact hm')).symm)
                    rfl rfl rfl

theorem setSyntax_toFacts {parse : Parser} {path : Nat} {text : Bytes}
    {e : Entry} {today : Date} {a : Action} {new : Task} {edits : List Splice}
    (he : e ∈ entriesOf parse path text)
    (htok : taskOk text e.source = true)
    (hdefer : actionInRange a)
    (hnew : new ∈ outcomes e today a)
    (hedits : edits ∈ permitted text e.source e.task new a)
    (hsa : editStandsAlone text (parse text) e.source a edits = true)
    (hset : setsTokens a = true) :
    let next := splice text edits
    (entryOf path next (setSyntax e.source edits)).toFacts =
      ⟨reflag new, lineAt next e.offset⟩ := by
  obtain ⟨r, _, rfl⟩ := List.mem_map.1 he
  have lands : Lands path text r a (splice text edits) (setSyntax r edits) :=
    set_lands htok hdefer hset hedits hsa
  have starts : lineStart (splice text edits) (setSyntax r edits).checkbox.start =
      lineStart text r.checkbox.start :=
    (congrArg (fun t => t.loc.offset) lands.task).trans
      (congrArg (fun k => k.1.offset) (set_keeps a (taskOf path text r)))
  have asked_ : new = setTask a (taskOf path text r) := acts_as_asked hset (acted hnew)
  have whole := isLineAt_is_lineAt
    (isLineAt_everywhere (splice text edits) (setSyntax r edits).checkbox.start)
  show (⟨taskOf path (splice text edits) (setSyntax r edits),
    lineAt (splice text edits) (setSyntax r edits).checkbox.start⟩ : Facts) =
      ⟨reflag new, lineAt (splice text edits) (lineStart text r.checkbox.start)⟩
  rw [lands.task, ← asked_, ← starts, whole.2]

theorem isStoredTask_unique {file : Bytes} {entries : List Entry} {s : Stored} {e1 e2 : Entry}
    (h1 : IsStoredTask file entries s e1) (hm2 : e2 ∈ entries) (hc2 : Candidate file s e2) :
    e2 = e1 := by
  have haux : ∀ (l : List Entry) (p : Entry → Bool),
      l.countP p = 1 → ∀ a ∈ l, ∀ b ∈ l, p a = true → p b = true → a = b := by
    intro l p
    induction l with
    | nil => intro hc; simp at hc
    | cons x xs ih =>
      intro hc a ha b hb hpa hpb
      simp only [List.mem_cons] at ha hb
      cases hpx : p x with
      | true =>
        simp only [List.countP_cons, hpx, ↓reduceIte] at hc
        have hzero : xs.countP p = 0 := by omega
        have hnone : ∀ y ∈ xs, p y = false := by
          intro y hy
          cases hpy : p y with
          | false => rfl
          | true =>
            have hpos : 0 < xs.countP p := List.countP_pos_iff.2 ⟨y, hy, hpy⟩
            omega
        rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
        · rfl
        · rw [hnone b hb'] at hpb; cases hpb
        · rw [hnone a ha'] at hpa; cases hpa
        · rw [hnone a ha'] at hpa; cases hpa
      | false =>
        simp only [List.countP_cons, hpx, Bool.false_eq_true, ↓reduceIte] at hc
        rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
        · rfl
        · rw [hpx] at hpa; cases hpa
        · rw [hpx] at hpb; cases hpb
        · exact ih hc a ha' b hb' hpa hpb
  exact haux entries (fun o => decide (Candidate file s o)) h1.2.2.1 e2 hm2 e1 h1.1
    (decide_eq_true hc2) (decide_eq_true h1.2.1)

theorem writes_when_the_parser_sees_only_the_edit_proof : WritesWhenTheParserSeesOnlyTheEdit run := by
  intro parse path file s today a e new edits
  dsimp only
  intro hutf8 hstored htok htoday hdefer hnew hedits hsa hsees
  let text := bodyOf file
  let next := splice text edits
  have he : e ∈ entriesOf parse path text := hstored.1
  have hlok : lineOk text e.source = true := by
    simp only [taskOk, Bool.and_eq_true] at htok; exact htok.1.1.1
  have hold : e.task = taskOf path text e.source := by
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 he
    rfl
  have hin := permitted_insideLine he hlok hnew hedits
  have hok : InOrderWithin text edits := by
    simp only [insideLine, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hin
    refine ⟨fun ed hed => ?_, hin.2⟩
    have h1 := hin.1.2 ed hed
    have hst_le : lineStop text e.offset ≤ text.length := by
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 he
      have hcb := lineOk_checkbox_bytes hlok
      dsimp only [entryOf] at hcb
      have hls_r := (line_is_the_whole_line text r.checkbox.start).1 (by omega)
      have hls_le : lineStart text r.checkbox.start ≤ text.length := by
        have := hls_r.2.1; omega
      have hoff_eq : (entryOf path text r).offset = lineStart text r.checkbox.start := rfl
      rw [hoff_eq]
      unfold lineStop
      have htw := takeWhile_length_le (fun c => !isEol c) (text.drop (lineStart text r.checkbox.start))
      simp only [List.length_drop, List.length_take_of_le hls_le] at htw ⊢
      omega
    exact ⟨h1.1.1.2, Nat.le_trans h1.1.2 hst_le⟩
  have hfaith : faithful parse path text e (reflag new) edits = true := by
    unfold faithful
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · have hbd := permitted_boundaries htok hold hedits
      exact isUtf8_spliceFrom text edits 0 (by simpa using isUtf8_bodyOf hutf8)
        (fun ed hed => ⟨Nat.zero_le _, (hok.1 ed hed).1, (hok.1 ed hed).2,
          (hbd ed hed).2.1, (hbd ed hed).2.2.1, (hbd ed hed).2.2.2⟩) hok.2
    · have hcb := lineOk_checkbox_bytes hlok
      have hbd := permitted_boundaries htok hold hedits
      by_cases h3 : 3 ≤ e.source.checkbox.start
      · have htk := splice_take_before_all (k := 3) (by omega)
          (fun ed hed => ⟨by have := (hbd ed hed).1; omega, (hok.1 ed hed).1, (hok.1 ed hed).2⟩)
        have hpref_iff : ∀ l : Bytes, bom.isPrefixOf l = (l.take 3 == bom) := by
          intro l
          apply Bool.eq_iff_iff.2
          rw [List.isPrefixOf_iff_prefix, beq_iff_eq]
          constructor
          · rintro ⟨t, rfl⟩; simp [bom]
          · intro h; exact ⟨l.drop 3, by rw [← h, List.take_append_drop]⟩
        unfold bomOf; rw [hpref_iff next, hpref_iff text, htk]
      · have htk_cb := splice_take_before_all (k := e.source.checkbox.start + 1) (by omega)
          (fun ed hed => ⟨(hbd ed hed).1, (hok.1 ed hed).1, (hok.1 ed hed).2⟩)
        have h91_next : next[e.source.checkbox.start]? = some 91 := by
          have h1 := congrArg (fun l => l[e.source.checkbox.start]?) htk_cb
          simp only [List.getElem?_take_of_lt (show e.source.checkbox.start < e.source.checkbox.start + 1 by omega)] at h1
          rw [h1]; exact hcb.2.2.1
        have hno_bom : ∀ (b : Bytes), b[e.source.checkbox.start]? = some 91 → bomOf b = [] := by
          intro b hb
          unfold bomOf
          cases hp : bom.isPrefixOf b with
          | false => simp
          | true =>
            exfalso
            obtain ⟨rest, hrest⟩ := List.isPrefixOf_iff_prefix.1 hp
            rw [← hrest] at hb
            have : e.source.checkbox.start = 0 ∨ e.source.checkbox.start = 1 ∨ e.source.checkbox.start = 2 := by omega
            rcases this with h0 | h1 | h2
            · rw [h0] at hb; simp [bom] at hb
            · rw [h1] at hb; simp [bom] at hb
            · rw [h2] at hb; simp [bom] at hb
        rw [hno_bom next h91_next, hno_bom text hcb.2.2.1]
    · have hact_eq : actOn true true [e.task] today e.task.loc a = .updated new := by
        unfold outcomes accepted at hnew
        cases ha : actOn true true [e.task] today e.task.loc a with
        | refused _ => rw [ha] at hnew; simp at hnew
        | updated t => rw [ha] at hnew; simp only [List.mem_singleton] at hnew; subst hnew; rfl
      have happly : applyAction true true today e.task a = .updated new := by
        unfold actOn at hact_eq; simp only [List.find?_cons, beq_self_eq_true] at hact_eq
        split at hact_eq
        · cases hact_eq
        · exact hact_eq
      show new.text = e.task.text
      exact applyAction_keeps_text happly
    · unfold marksIn
      rw [hsees]
      dsimp only
      rw [List.map_map]
      refine List.map_congr_left (fun m hm => ?_)
      dsimp only [Function.comp]
      congr 1
      rw [List.map_map]
      refine List.map_congr_left (fun sp hsp => ?_)
      dsimp only [Function.comp]
      have hcl_m : clearOf text edits sp = true := by
        simp only [editStandsAlone, Bool.and_eq_true, List.all_eq_true] at hsa
        exact hsa.2 m hm sp hsp
      exact slice_splice_shiftSpan hok hcl_m
    · simp only [entriesOf, List.map_map]
      rw [hsees]
      dsimp only
      rw [List.map_map]
      refine List.map_congr_left (fun x hx => ?_)
      dsimp only [Function.comp]
      by_cases hxr : x = e.source
      · subst hxr
        have h1 : (entryOf path text e.source).offset = e.offset := by
          obtain ⟨r, _, rfl⟩ := List.mem_map.1 he; rfl
        simp only [↓reduceIte, h1]
        unfold syntaxAfter
        cases hset : setsTokens a with
        | true => exact setSyntax_toFacts he htok hdefer hnew hedits hsa hset
        | false => exact actedSyntax_toFacts he htok htoday hdefer hnew hedits hsa hset hin hok
      · simp only [hxr, ↓reduceIte]
        have hoff_ne : (entryOf path text x).offset ≠ e.offset := by
          intro heq
          have hline_eq : (entryOf path text x).line = e.line := by
            obtain ⟨r, _, rfl⟩ := List.mem_map.1 he
            show lineAt text x.checkbox.start = lineAt text r.checkbox.start
            have h1 := (line_is_the_whole_line text x.checkbox.start).1
            have h2 := (line_is_the_whole_line text r.checkbox.start).1
            have hcl_x : clearOf text edits x.checkbox = true := by
              simp only [editStandsAlone, Bool.and_eq_true, List.all_eq_true] at hsa
              have hax := hsa.1.1.1 x hx
              simp only [Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at hax
              rcases hax with rfl | hcl
              · exact absurd rfl hxr
              · exact hcl x.checkbox (by simp [taskSpans])
            have hx_le : x.checkbox.start ≤ text.length := by
              simp only [clearOf, Bool.and_eq_true, decide_eq_true_eq] at hcl_x; omega
            have hr_le : r.checkbox.start ≤ text.length := by
              have hcb := lineOk_checkbox_bytes hlok; dsimp only [entryOf] at hcb; omega
            have hx_line := (isLineAt_is_lineAt (h1 hx_le).1).2
            have hr_line := (isLineAt_is_lineAt (h2 hr_le).1).2
            rw [← hx_line, ← hr_line]
            exact congrArg (lineAt text) heq
          have hcand : Candidate file s (entryOf path text x) := by
            have hce := hstored.2.1
            unfold Candidate at hce ⊢
            refine ⟨?_, ?_⟩
            · rw [hline_eq]; exact hce.1
            · intro hfeq; rw [heq]; exact hce.2 hfeq
          have huniq : entryOf path text x = e :=
            isStoredTask_unique hstored (List.mem_map.2 ⟨x, hx, rfl⟩) hcand
          exact hxr (congrArg Entry.source huniq)
        simp only [hoff_ne, ↓reduceIte]
        have hcl_x : (taskSpans x).all (clearOf text edits) = true := by
          simp only [editStandsAlone, Bool.and_eq_true, List.all_eq_true] at hsa
          have hax := hsa.1.1.1 x hx
          simp only [Bool.or_eq_true, beq_iff_eq] at hax
          rcases hax with rfl | hcl
          · exact absurd rfl hxr
          · exact hcl
        exact shiftTask_toFacts he hstored hx hxr hcl_x hin hok
  have hv_ex := act_verdict_is_exact_proof parse path file s today a
  cases hv : (run parse path file (.act s today a)).verdict with
  | written _ => rfl
  | aborted why =>
    exfalso
    cases why with
    | notUtf8 =>
      have := hv_ex.1.1 hv; rw [hutf8] at this; cases this
    | notFound =>
      have := (hv_ex.2.1.1 hv).2 e he; exact this hstored.2.1
    | ambiguous =>
      have := (hv_ex.2.2.1.1 hv).2.2 e he; exact this hstored
    | unsafeEdit =>
      obtain ⟨_, e', he', hst', new', hnew', hbad⟩ := hv_ex.2.2.2.2.1 hv
      have he_eq : e' = e := isStoredTask_unique hstored he' hst'.2.1
      subst he_eq
      have hnew_eq : new' = new := by
        unfold outcomes accepted at hnew hnew'
        cases hact : actOn true true [e'.task] today e'.task.loc a <;>
          simp only [hact] at hnew hnew'
        · simp at hnew
        · simp only [List.mem_singleton] at hnew hnew'; rw [hnew', hnew]
      subst hnew_eq
      rcases hbad with hfl | hff
      · rw [hlok] at hfl; cases hfl
      · have := hff edits hedits; rw [hfaith] at this; cases this
  | refused why =>
    exfalso
    obtain ⟨_, e', he', hst', href⟩ := (hv_ex.2.2.2.1 why).1 hv
    have he_eq : e' = e := isStoredTask_unique hstored he' hst'.2.1
    subst he_eq
    unfold outcomes accepted at hnew
    rw [href] at hnew; simp at hnew

end AnthologyWriteback
