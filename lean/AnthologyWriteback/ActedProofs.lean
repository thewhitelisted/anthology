import AnthologyWriteback.ParserProofs

namespace AnthologyWriteback

open Anthology AnthologyAgenda
open AnthologyParse (Span)

theorem rule_count_pos_of_parseInterval {arg : Bytes} {iv : Interval}
    (h : parseInterval arg = some iv) : 0 < iv.count := by
  unfold parseInterval at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hne
    have hnot_emp : ¬ (arg.takeWhile isDigit).isEmpty = true := fun hemp => hne (Or.inl hemp)
    have hnot_48 : (arg.takeWhile isDigit).head? ≠ some 48 := fun h48 => hne (Or.inr (Or.inl h48))
    cases hpu : parseUnit (arg.drop (arg.takeWhile isDigit).length) with
    | none => rw [hpu] at h; cases h
    | some u =>
      rw [hpu] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      cases hd : arg.takeWhile isDigit with
      | nil => simp [hd] at hnot_emp
      | cons d ds =>
        have hd_mem : d ∈ arg.takeWhile isDigit := by rw [hd]; exact List.mem_cons_self
        have hd_dig : isDigit d = true := List.all_eq_true.1 List.all_takeWhile d hd_mem
        have hd_ne : d ≠ 48 := by intro heq; rw [hd, heq] at hnot_48; exact hnot_48 rfl
        have hd_gt : 48 < d.toNat := by
          simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd_dig
          have : d.toNat ≠ 48 := fun h0 => hd_ne (by
            cases d with
            | ofBitVec bv =>
              apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
              simpa [UInt8.toNat] using h0)
          have h1 : 48 ≤ d.toNat := hd_dig.1
          omega
        have hfold_pos : ∀ (bs : Bytes) (acc : Int), (∀ b ∈ bs, isDigit b = true) → 0 < acc →
            0 < bs.foldl (fun n b => n * 10 + ((b.toNat : Int) - 48)) acc := by
          intro bs
          induction bs with
          | nil => intro acc _ ha; exact ha
          | cons b bs' ih =>
            intro acc hall ha
            have hb := hall b List.mem_cons_self
            simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hb
            have h1 : 48 ≤ b.toNat := hb.1
            exact ih _ (fun x hx => hall x (List.mem_cons_of_mem _ hx)) (by dsimp only; omega)
        have hall_ds : ∀ b ∈ ds, isDigit b = true := fun b hb =>
          List.all_eq_true.1 List.all_takeWhile b (by rw [hd]; exact List.mem_cons_of_mem _ hb)
        unfold number
        dsimp only
        rw [List.foldl_cons]
        exact hfold_pos ds (0 * 10 + ((d.toNat : Int) - 48)) hall_ds (by omega)

theorem task_dates_inRange_and_rule_pos (path : Nat) (text : Bytes) (r : TaskSyntax) :
    (∀ d, (taskOf path text r).sched = some d → InRange d) ∧
    (∀ d, (taskOf path text r).due = some d → InRange d) ∧
    (∀ rule, (taskOf path text r).rule = some rule →
      match rule with | .every iv | .after iv => 0 < iv.count) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    simp only [taskOf, reflag] at hd
    cases h : (schedTokens text r).head? with
    | none => rw [h] at hd; cases hd
    | some p =>
      rw [h] at hd; cases hd
      have hmem := List.mem_of_head? h
      obtain ⟨t, _, ht⟩ := List.mem_filterMap.1 hmem
      cases hm : meaning text t with
      | none => rw [hm] at ht; cases ht
      | some m =>
        rw [hm] at ht
        cases m with
        | sched d' =>
          simp only [Option.some.injEq] at ht
          rcases ht with ⟨rfl, rfl⟩
          unfold meaning at hm
          dsimp only at hm
          split at hm
          · cases hp : parseDate (slice text t.arg) with
            | none => rw [hp] at hm; cases hm
            | some d0 => rw [hp] at hm; cases hm; exact (dates_round_trip_proof.2 _ _ hp).1
          · split at hm
            · cases hp : parseDate (slice text t.arg) <;> rw [hp] at hm <;> simp at hm
            · split at hm
              · cases hp : parseInterval (slice text t.arg) <;> rw [hp] at hm <;> simp at hm
              · split at hm
                · cases hp : parseInterval (slice text t.arg) <;> rw [hp] at hm <;> simp at hm
                · cases hm
        | due _ => cases ht
        | repeats _ => cases ht
        | invalid => cases ht
  · intro d hd
    simp only [taskOf, reflag] at hd
    cases h : (dueTokens text r).head? with
    | none => rw [h] at hd; cases hd
    | some p =>
      rw [h] at hd; cases hd
      have hmem := List.mem_of_head? h
      obtain ⟨t, _, ht⟩ := List.mem_filterMap.1 hmem
      cases hm : meaning text t with
      | none => rw [hm] at ht; cases ht
      | some m =>
        rw [hm] at ht
        cases m with
        | due d' =>
          simp only [Option.some.injEq] at ht
          rcases ht with ⟨rfl, rfl⟩
          unfold meaning at hm
          dsimp only at hm
          split at hm
          · cases hp : parseDate (slice text t.arg) <;> rw [hp] at hm <;> simp at hm
          · split at hm
            · cases hp : parseDate (slice text t.arg) with
              | none => rw [hp] at hm; cases hm
              | some d0 => rw [hp] at hm; cases hm; exact (dates_round_trip_proof.2 _ _ hp).1
            · split at hm
              · cases hp : parseInterval (slice text t.arg) <;> rw [hp] at hm <;> simp at hm
              · split at hm
                · cases hp : parseInterval (slice text t.arg) <;> rw [hp] at hm <;> simp at hm
                · cases hm
        | sched _ => cases ht
        | repeats _ => cases ht
        | invalid => cases ht
  · intro rule hr
    simp only [taskOf, reflag] at hr
    cases h : (repeatTokens text r).head? with
    | none => rw [h] at hr; cases hr
    | some p =>
      rw [h] at hr; cases hr
      have hmem := List.mem_of_head? h
      obtain ⟨t, _, ht⟩ := List.mem_filterMap.1 hmem
      cases hm : meaning text t with
      | none => rw [hm] at ht; cases ht
      | some m =>
        rw [hm] at ht
        cases m with
        | repeats r' =>
          simp only [Option.some.injEq] at ht
          rcases ht with ⟨rfl, rfl⟩
          unfold meaning at hm
          dsimp only at hm
          split at hm
          · cases hp : parseDate (slice text t.arg) <;> rw [hp] at hm <;> simp at hm
          · split at hm
            · cases hp : parseDate (slice text t.arg) <;> rw [hp] at hm <;> simp at hm
            · split at hm
              · cases hp : parseInterval (slice text t.arg) with
                | none => rw [hp] at hm; cases hm
                | some iv => rw [hp] at hm; cases hm; exact rule_count_pos_of_parseInterval hp
              · split at hm
                · cases hp : parseInterval (slice text t.arg) with
                  | none => rw [hp] at hm; cases hm
                  | some iv => rw [hp] at hm; cases hm; exact rule_count_pos_of_parseInterval hp
                · cases hm
        | sched _ => cases ht
        | due _ => cases ht
        | invalid => cases ht

theorem new_dates_inRange {path : Nat} {text : Bytes} {r : TaskSyntax} {today : Date}
    {a : Action} {new : Task}
    (htoday : InRange today) (hdefer : actionInRange a)
    (hnew : new ∈ outcomes (entryOf path text r) today a) :
    (∀ d, new.sched = some d → InRange d) ∧ (∀ d, new.due = some d → InRange d) := by
  have hact : applyAction true true today (taskOf path text r) a = .updated new := acted hnew
  obtain ⟨hs_old, hd_old, hr_pos⟩ := task_dates_inRange_and_rule_pos path text r
  cases a with
  | cancel => cases hact; exact ⟨hs_old, hd_old⟩
  | removeInvalid =>
    simp only [applyAction] at hact
    split at hact
    · cases hact
    · cases hact; exact ⟨hs_old, hd_old⟩
  | removeRepeat =>
    simp only [applyAction] at hact
    split at hact
    · cases hact; exact ⟨hs_old, hd_old⟩
    · cases hact
  | defer d =>
    cases hact
    exact ⟨fun d' h => by cases h; exact hdefer, hd_old⟩
  | setDue d =>
    cases hact
    exact ⟨hs_old, fun d' h => by cases h; exact hdefer⟩
  | setRepeat rule sched =>
    cases hact
    refine ⟨fun d' h => ?_, hd_old⟩
    cases sched with
    | none => exact hs_old d' h
    | some d => cases h; exact hdefer.2 _ rfl
  | deferDay =>
    simp only [applyAction] at hact
    split at hact
    · cases hact
    · rename_i hno
      cases hact
      have hbase_in : InRange (deferBase today (taskOf path text r)) := by
        unfold deferBase
        cases hs : (taskOf path text r).sched with
        | none => exact htoday
        | some s =>
          dsimp only
          split
          · exact htoday
          · exact hs_old s hs
      have hno' : overflows (some (nextDay (deferBase today (taskOf path text r)))) = false := by
        simpa using hno
      exact ⟨fun d' h => by cases h; exact nextDay_inRange hbase_in hno', hd_old⟩
  | done =>
    simp only [applyAction] at hact
    cases hr : (taskOf path text r).rule with
    | none => rw [hr] at hact; cases hact; exact ⟨hs_old, hd_old⟩
    | some rule =>
      rw [hr] at hact
      dsimp only at hact
      split at hact
      · cases hact
      · rename_i hno
        cases hact
        simp only [Bool.or_eq_true, Bool.true_and, not_or, Bool.not_eq_true] at hno
        exact advance_inRange htoday hs_old hd_old (hr_pos rule hr) hno.1 hno.2

theorem splice_lineStop_same_line {text : Bytes} {edits : List Splice} {offset : Nat}
    (hoff : offset ≤ text.length)
    (hlstart : lineStart text offset = offset)
    (hin : insideLine text offset edits = true)
    (hok : InOrderWithin text edits) :
    let next := splice text edits
    let add := (edits.map (·.put.length)).sum
    let rem := (edits.map (fun e => e.span.stop - e.span.start)).sum
    lineStart next offset = offset ∧
    lineStop next offset = lineStop text offset + add - rem := by
  dsimp only
  simp only [insideLine, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq] at hin
  obtain ⟨⟨hne, hall⟩, hpw⟩ := hin
  have hstop_le : lineStop text offset ≤ text.length := by
    unfold lineStop
    have htw := takeWhile_length_le (fun c => !isEol c) (text.drop offset)
    simp only [List.length_drop, List.length_take_of_le hoff] at htw ⊢; omega
  have htake_off : (splice text edits).take offset = text.take offset :=
    splice_take_before_all hoff (fun ed hed => ⟨by have := (hall ed hed).1.1.1; omega, hok.1 ed hed⟩)
  have hls : lineStart (splice text edits) offset = offset := by
    rw [lineStart_of_take_eq (Nat.le_refl _) htake_off, hlstart]
  have hdrop_stop := splice_drop_after_all hstop_le hok (fun ed hed => (hall ed hed).1.2)
  have hlen := splice_length_eq hok
  have hrem_le : (edits.map (fun e => e.span.stop - e.span.start)).sum ≤ lineStop text offset - offset := by
    have hsub : ∀ (ls : List Splice) (lo : Nat),
        (∀ x ∈ ls, lo ≤ x.span.start ∧ x.span.start ≤ x.span.stop ∧ x.span.stop ≤ lineStop text offset) →
        ls.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
        (ls.map (fun x => x.span.stop - x.span.start)).sum ≤ lineStop text offset - lo := by
      intro ls
      induction ls with
      | nil => intro _ _ _; simp
      | cons a as ihl =>
        intro lo ha hp
        rw [List.pairwise_cons] at hp
        have ha0 := ha a List.mem_cons_self
        have hr' := ihl a.span.stop (fun x hx => ⟨hp.1 x hx, (ha x (List.mem_cons_of_mem _ hx)).2⟩) hp.2
        simp only [List.map_cons, List.sum_cons]; omega
    exact hsub edits offset (fun x hx => ⟨by have := (hall x hx).1.1.1; omega, (hok.1 x hx).1, (hall x hx).1.2⟩) hok.2
  have hno_eol_mid : (slice (splice text edits)
      ⟨offset, lineStop text offset + (edits.map (·.put.length)).sum -
        (edits.map (fun e => e.span.stop - e.span.start)).sum⟩).all (fun c => !isEol c) = true := by
    have hline_t := (line_is_the_whole_line text offset).1 hoff
    have hclean_t : (slice text ⟨offset, lineStop text offset⟩).all (fun c => !isEol c) = true := by
      have := hline_t.1.2.2.1
      unfold lineAt at this; rw [hlstart] at this; exact this
    have haux : ∀ (ls : List Splice) (from_ : Nat),
        offset ≤ from_ → from_ ≤ lineStop text offset →
        (∀ x ∈ ls, from_ ≤ x.span.start ∧ x.span.start ≤ x.span.stop ∧ x.span.stop ≤ lineStop text offset ∧
          ∀ b ∈ x.put, isEol b = false) →
        ls.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
        ((spliceFrom text from_ ls).take
          (lineStop text offset - from_ + (ls.map (·.put.length)).sum -
            (ls.map (fun e => e.span.stop - e.span.start)).sum)).all (fun c => !isEol c) = true := by
      intro ls
      induction ls with
      | nil =>
        intro from_ hf1 hf2 _ _
        simp only [spliceFrom, List.map_nil, List.sum_nil, Nat.add_zero, Nat.sub_zero, List.all_eq_true]
        intro c hc
        have hsub : (text.drop from_).take (lineStop text offset - from_) =
            (slice text ⟨offset, lineStop text offset⟩).drop (from_ - offset) := by
          simp only [slice, List.drop_take, List.drop_drop,
            show offset + (from_ - offset) = from_ by omega,
            show lineStop text offset - offset - (from_ - offset) = lineStop text offset - from_ by omega]
        rw [hsub] at hc
        exact List.all_eq_true.1 hclean_t c (List.mem_of_mem_drop hc)
      | cons ed rest ih =>
        intro from_ hf1 hf2 ha hp
        rw [List.pairwise_cons] at hp
        obtain ⟨h1, h2, h3, h4⟩ := ha ed List.mem_cons_self
        have hih := ih ed.span.stop (by omega) h3
          (fun x hx => ⟨hp.1 x hx, (ha x (List.mem_cons_of_mem _ hx)).2⟩) hp.2
        have hsl : (slice text ⟨from_, ed.span.start⟩).length = ed.span.start - from_ :=
          slice_length text (by omega)
        have hsub_r : ∀ (xs : List Splice) (lo : Nat),
            (∀ x ∈ xs, lo ≤ x.span.start ∧ x.span.start ≤ x.span.stop ∧ x.span.stop ≤ lineStop text offset) →
            xs.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
            (xs.map (fun x => x.span.stop - x.span.start)).sum ≤ lineStop text offset - lo := by
          intro xs
          induction xs with
          | nil => intro _ _ _; simp
          | cons u us ihu =>
            intro lo hu hpu
            rw [List.pairwise_cons] at hpu
            have hu0 := hu u List.mem_cons_self
            have hr' := ihu u.span.stop (fun x hx => ⟨hpu.1 x hx, (hu x (List.mem_cons_of_mem _ hx)).2⟩) hpu.2
            simp only [List.map_cons, List.sum_cons]; omega
        have hrem_r := hsub_r rest ed.span.stop
          (fun x hx => ⟨hp.1 x hx, (ha x (List.mem_cons_of_mem _ hx)).2.1, (ha x (List.mem_cons_of_mem _ hx)).2.2.1⟩) hp.2
        have hlen_pre : (slice text ⟨from_, ed.span.start⟩ ++ ed.put).length = (ed.span.start - from_) + ed.put.length := by
          rw [List.length_append, hsl]
        simp only [spliceFrom, List.map_cons, List.sum_cons]
        rw [List.take_append, List.take_of_length_le (by rw [hlen_pre]; omega)]
        rw [List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [List.all_eq_true]
          intro c hc
          have hsub : slice text ⟨from_, ed.span.start⟩ =
              ((slice text ⟨offset, lineStop text offset⟩).drop (from_ - offset)).take (ed.span.start - from_) := by
            simp only [slice, List.drop_take, List.drop_drop, List.take_take,
              show offset + (from_ - offset) = from_ by omega,
              Nat.min_eq_left (by omega : ed.span.start - from_ ≤ lineStop text offset - offset - (from_ - offset))]
          rw [hsub] at hc
          exact List.all_eq_true.1 hclean_t c (List.mem_of_mem_drop (List.mem_of_mem_take hc))
        · rw [List.all_eq_true]; intro c hc; simp [h4 c hc]
        · have heq : lineStop text offset - from_ + (ed.put.length + (rest.map (·.put.length)).sum) -
              (ed.span.stop - ed.span.start + (rest.map (fun x => x.span.stop - x.span.start)).sum) -
              (slice text ⟨from_, ed.span.start⟩ ++ ed.put).length =
            lineStop text offset - ed.span.stop + (rest.map (·.put.length)).sum -
              (rest.map (fun x => x.span.stop - x.span.start)).sum := by
            rw [hlen_pre]; omega
          rw [heq]; exact hih
    have h1 := haux edits offset (Nat.le_refl _) (by unfold lineStop; rw [List.length_take_of_le hoff]; omega)
      (fun x hx => ⟨by have := (hall x hx).1.1.1; omega, (hok.1 x hx).1, (hall x hx).1.2, (hall x hx).2⟩) hok.2
    have hdrop_off : (splice text edits).drop offset = spliceFrom text offset edits := by
      cases edits with
      | nil => exact absurd rfl hne
      | cons ed rest =>
        have h1 := (hall ed List.mem_cons_self).1.1.1
        have h2 := (hok.1 ed List.mem_cons_self).1
        have h3 := (hok.1 ed List.mem_cons_self).2
        simp only [splice, spliceFrom]
        have hsl0 : (slice text ⟨0, ed.span.start⟩).length = ed.span.start := by
          simpa using slice_length text (a := 0) (b := ed.span.start) (by omega)
        have hdrop_sl : (slice text ⟨0, ed.span.start⟩).drop offset = slice text ⟨offset, ed.span.start⟩ := by
          simp only [slice, List.drop_zero, List.drop_take, Nat.sub_zero]
        rw [List.append_assoc, List.drop_append_of_le_length (by omega), hdrop_sl, List.append_assoc]
    have hle_st0 : offset ≤ lineStop text offset := by
      unfold lineStop; rw [List.length_take_of_le hoff]; omega
    simp only [slice, hdrop_off,
      show lineStop text offset + (edits.map (·.put.length)).sum -
        (edits.map (fun e => e.span.stop - e.span.start)).sum - offset =
      lineStop text offset - offset + (edits.map (·.put.length)).sum -
        (edits.map (fun e => e.span.stop - e.span.start)).sum by omega]
    exact h1
  have hline_n : IsLineAt (splice text edits) offset
      (slice (splice text edits) ⟨offset, lineStop text offset + (edits.map (·.put.length)).sum -
        (edits.map (fun e => e.span.stop - e.span.start)).sum⟩) := by
    have hline_t := (line_is_the_whole_line text offset).1 hoff
    have hnext_t := hline_t.1.2.2.2.1
    have hlen_t : (lineAt text offset).length = lineStop text offset - offset := by
      unfold lineAt; rw [hlstart]; exact slice_length text hstop_le
    have hle_st : offset ≤ lineStop text offset := by
      unfold lineStop; rw [List.length_take_of_le hoff]; omega
    have hlen_sl : (slice (splice text edits)
        ⟨offset, lineStop text offset + (edits.map (·.put.length)).sum -
          (edits.map (fun e => e.span.stop - e.span.start)).sum⟩).length =
        lineStop text offset + (edits.map (·.put.length)).sum -
          (edits.map (fun e => e.span.stop - e.span.start)).sum - offset :=
      slice_length _ (by omega)
    refine ⟨by omega, ?_, hno_eol_mid, ?_, ?_⟩
    · conv => lhs; rw [← List.take_append_drop offset (splice text edits)]
      rw [List.append_assoc]
      congr 1
      conv => lhs; rw [← List.take_append_drop (lineStop text offset + (edits.map (·.put.length)).sum -
        (edits.map (fun e => e.span.stop - e.span.start)).sum - offset) ((splice text edits).drop offset)]
      rw [List.drop_drop, hlen_sl,
        show offset + (lineStop text offset + (edits.map (·.put.length)).sum -
          (edits.map (fun e => e.span.stop - e.span.start)).sum - offset) =
          lineStop text offset + (edits.map (·.put.length)).sum -
          (edits.map (fun e => e.span.stop - e.span.start)).sum by omega]
      rfl
    · rw [hlen_sl,
        show offset + (lineStop text offset + (edits.map (·.put.length)).sum -
          (edits.map (fun e => e.span.stop - e.span.start)).sum - offset) =
          lineStop text offset + (edits.map (·.put.length)).sum -
          (edits.map (fun e => e.span.stop - e.span.start)).sum by omega,
        hdrop_stop]
      rw [hlstart, hlen_t, show offset + (lineStop text offset - offset) = lineStop text offset by omega] at hnext_t
      exact hnext_t
    · rw [htake_off]
      have := hline_t.1.2.2.2.2
      rwa [hlstart] at this
  have his := isLineAt_is_lineAt hline_n
  have hstop_eq : lineStop (splice text edits) offset =
      lineStop text offset + (edits.map (·.put.length)).sum -
        (edits.map (fun e => e.span.stop - e.span.start)).sum := by
    have hlen_l := congrArg List.length his.2
    unfold lineAt at hlen_l
    rw [hls] at hlen_l
    have hst_le_n : lineStop (splice text edits) offset ≤ (splice text edits).length := by
      unfold lineStop
      have htw := takeWhile_length_le (fun c => !isEol c) ((splice text edits).drop offset)
      simp only [List.length_drop, List.length_take_of_le (by omega : offset ≤ (splice text edits).length)] at htw ⊢
      omega
    have hle_n : offset ≤ lineStop (splice text edits) offset := by
      unfold lineStop; rw [List.length_take_of_le (by omega : offset ≤ (splice text edits).length)]; omega
    have hle_st0 : offset ≤ lineStop text offset := by
      unfold lineStop; rw [List.length_take_of_le hoff]; omega
    rw [slice_length _ hst_le_n, slice_length _ (by omega)] at hlen_l
    omega
  exact ⟨hls, hstop_eq⟩

theorem splice_lineStop_of_cb {text : Bytes} {r : TaskSyntax} {edits : List Splice}
    (hlok : lineOk text r = true)
    (hin : insideLine text (r.lineStart text) edits = true)
    (hok : InOrderWithin text edits)
    (hcb_le : ∀ ed ∈ edits, r.checkbox.start + 1 ≤ ed.span.start) :
    let next := splice text edits
    let add := (edits.map (·.put.length)).sum
    let rem := (edits.map (fun e => e.span.stop - e.span.start)).sum
    lineStart next r.checkbox.start = r.lineStart text ∧
    lineStop next r.checkbox.start = r.lineStop text + add - rem := by
  dsimp only
  have hcb := lineOk_checkbox_bytes hlok
  have hbox_in := box_inside hlok
  have hls_r := (line_is_the_whole_line text r.checkbox.start).1 (by omega)
  have hoff_start : lineStart text (lineStart text r.checkbox.start) = lineStart text r.checkbox.start :=
    (isLineAt_is_lineAt hls_r.1).1
  have hoff_stop : lineStop text (lineStart text r.checkbox.start) = lineStop text r.checkbox.start := by
    have h1 := (isLineAt_is_lineAt hls_r.1).2
    have hlen := congrArg List.length h1
    unfold lineAt at hlen
    rw [hoff_start] at hlen
    have hst_le : lineStop text (lineStart text r.checkbox.start) ≤ text.length := by
      unfold lineStop
      have htw := takeWhile_length_le (fun c => !isEol c) (text.drop (lineStart text r.checkbox.start))
      simp only [List.length_drop, List.length_take_of_le (by have := hls_r.2.1; omega : lineStart text r.checkbox.start ≤ text.length)] at htw ⊢; omega
    have hle1 : lineStart text r.checkbox.start ≤ lineStop text (lineStart text r.checkbox.start) := by
      unfold lineStop; rw [List.length_take_of_le (by have := hls_r.2.1; omega : lineStart text r.checkbox.start ≤ text.length)]; omega
    have hle2 : lineStart text r.checkbox.start ≤ lineStop text r.checkbox.start := by
      have := hls_r.2.1; change lineStart text r.checkbox.start ≤ r.checkbox.start at this
      have := hbox_in.1; change r.checkbox.stop ≤ lineStop text r.checkbox.start at this
      omega
    rw [slice_length text hst_le, slice_length text (show lineStop text r.checkbox.start ≤ text.length from hbox_in.2)] at hlen
    change lineStop text (lineStart text r.checkbox.start) = lineStop text r.checkbox.start
    omega
  have htake_cb : (splice text edits).take (r.checkbox.start + 1) = text.take (r.checkbox.start + 1) :=
    splice_take_before_all (by omega) (fun ed hed => ⟨hcb_le ed hed, hok.1 ed hed⟩)
  have hls_cb : lineStart (splice text edits) r.checkbox.start = r.lineStart text :=
    lineStart_of_take_eq (by omega) htake_cb
  have hcb_lt_n : r.checkbox.start + 1 ≤ (splice text edits).length := by
    have htake_len := congrArg List.length htake_cb
    simp only [List.length_take, Nat.min_eq_left (by omega : r.checkbox.start + 1 ≤ text.length)] at htake_len
    omega
  obtain ⟨hls_o, hst_o⟩ := splice_lineStop_same_line (by have := hls_r.2.1; omega) hoff_start hin hok
  rw [hoff_stop] at hst_o
  have hst_cb : lineStop (splice text edits) r.checkbox.start =
      r.lineStop text + (edits.map (·.put.length)).sum -
        (edits.map (fun e => e.span.stop - e.span.start)).sum := by
    have h1 := (line_is_the_whole_line (splice text edits) r.checkbox.start).1 (by omega)
    have hsame_line : lineAt (splice text edits) r.checkbox.start =
        lineAt (splice text edits) (lineStart text r.checkbox.start) := by
      have h2 := h1.1
      rw [hls_cb] at h2
      have h3 := (isLineAt_is_lineAt h2).2
      exact h3.symm
    have hlen := congrArg List.length hsame_line
    unfold lineAt at hlen
    change lineStart (splice text edits) r.checkbox.start = lineStart text r.checkbox.start at hls_cb
    rw [hls_cb, hls_o, hst_o] at hlen
    have hlen_n := splice_length_eq hok
    have hst_le1 : lineStop (splice text edits) r.checkbox.start ≤ (splice text edits).length := by
      unfold lineStop
      have htw := takeWhile_length_le (fun c => !isEol c) ((splice text edits).drop r.checkbox.start)
      simp only [List.length_drop, List.length_take_of_le (by omega : r.checkbox.start ≤ (splice text edits).length)] at htw ⊢
      omega
    have hst_le2 : lineStop text r.checkbox.start + (edits.map (·.put.length)).sum -
        (edits.map (fun e => e.span.stop - e.span.start)).sum ≤ (splice text edits).length := by
      have := hbox_in.2; change lineStop text r.checkbox.start ≤ text.length at this; omega
    have hle1 : lineStart text r.checkbox.start ≤ lineStop (splice text edits) r.checkbox.start := by
      have := h1.2.1; rw [hls_cb] at this
      have hcb_le_st : r.checkbox.start ≤ lineStop (splice text edits) r.checkbox.start := by
        unfold lineStop
        rw [List.length_take_of_le (by omega : r.checkbox.start ≤ (splice text edits).length)]; omega
      omega
    have hle2 : lineStart text r.checkbox.start ≤ lineStop text r.checkbox.start + (edits.map (·.put.length)).sum -
        (edits.map (fun e => e.span.stop - e.span.start)).sum := by
      rw [← hst_o]
      unfold lineStop
      have := hls_r.2.1
      rw [List.length_take_of_le (by omega : lineStart text r.checkbox.start ≤ (splice text edits).length)]; omega
    rw [slice_length _ hst_le1, slice_length _ hst_le2] at hlen
    change lineStop (splice text edits) r.checkbox.start =
      lineStop text r.checkbox.start + (edits.map (·.put.length)).sum -
        (edits.map (fun e => e.span.stop - e.span.start)).sum
    omega
  exact ⟨hls_cb, hst_cb⟩

theorem shiftSpan_eq_self_of_len_eq {edits : List Splice} {s : Span}
    (hlen : ∀ e ∈ edits, e.put.length = e.span.stop - e.span.start) :
    shiftSpan edits s = s := by
  have hsum : ∀ (ls : List Splice), (∀ e ∈ ls, e.put.length = e.span.stop - e.span.start) →
      (ls.map (·.put.length)).sum = (ls.map (fun e => e.span.stop - e.span.start)).sum := by
    intro ls h
    induction ls with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, h a List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
  have heq := hsum (edits.filter (fun e => decide (e.span.stop ≤ s.start)))
    (fun e he => hlen e (List.mem_filter.1 he).1)
  simp only [shiftSpan, heq, Nat.add_sub_cancel]

theorem acted_holds_clearOf {text : Bytes} {r : TaskSyntax} {old : Task} {a : Action}
    {edits : List Splice} {sp : Span}
    (hlok : lineOk text r = true)
    (hin : insideLine text (r.lineStart text) edits = true)
    (hok : InOrderWithin text edits)
    (hcb_le : ∀ ed ∈ edits, r.checkbox.start + 1 ≤ ed.span.start)
    (hge_cb : (∀ ed ∈ edits, r.checkbox.stop ≤ ed.span.start) ∨
      (∀ ed ∈ edits, ed.put.length = ed.span.stop - ed.span.start))
    (hclear : clearOf text edits sp = true) :
    (actedSyntax r old a edits).holds (splice text edits) (shiftSpan edits sp) = r.holds text sp := by
  have hcb := lineOk_checkbox_bytes hlok
  have hbox_in := box_inside hlok
  have hcb_sh : shiftSpan edits r.checkbox = r.checkbox :=
    shiftSpan_eq_self (fun ed hed => ⟨by have := hcb_le ed hed; omega, (hok.1 ed hed).1⟩)
  obtain ⟨_, hst_cb⟩ := splice_lineStop_of_cb hlok hin hok hcb_le
  simp only [TaskSyntax.holds, actedSyntax, shiftTask, hcb_sh]
  change (decide (r.checkbox.stop ≤ (shiftSpan edits sp).start) &&
      decide ((shiftSpan edits sp).stop ≤ lineStop (splice text edits) r.checkbox.start)) =
    (decide (r.checkbox.stop ≤ sp.start) && decide (sp.stop ≤ r.lineStop text))
  rw [hst_cb]
  simp only [clearOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hclear
  obtain ⟨⟨hsp1, hsp2⟩, hdisj⟩ := hclear
  simp only [insideLine, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq] at hin
  obtain ⟨⟨_, hall_ed⟩, _⟩ := hin
  have hstop_eq : lineStop text (r.lineStart text) = r.lineStop text := by
    have hls_r := (line_is_the_whole_line text r.checkbox.start).1 (by omega)
    have hoff_s : lineStart text (lineStart text r.checkbox.start) = lineStart text r.checkbox.start :=
      (isLineAt_is_lineAt hls_r.1).1
    have h1 := (isLineAt_is_lineAt hls_r.1).2
    have hlen := congrArg List.length h1
    unfold lineAt at hlen; rw [hoff_s] at hlen
    have hst_le : lineStop text (lineStart text r.checkbox.start) ≤ text.length := by
      unfold lineStop
      have htw := takeWhile_length_le (fun c => !isEol c) (text.drop (lineStart text r.checkbox.start))
      simp only [List.length_drop, List.length_take_of_le (by have := hls_r.2.1; omega : lineStart text r.checkbox.start ≤ text.length)] at htw ⊢; omega
    have hle1 : lineStart text r.checkbox.start ≤ lineStop text (lineStart text r.checkbox.start) := by
      unfold lineStop; rw [List.length_take_of_le (by have := hls_r.2.1; omega : lineStart text r.checkbox.start ≤ text.length)]; omega
    have hle2 : lineStart text r.checkbox.start ≤ lineStop text r.checkbox.start := by
      have := hls_r.2.1; have := hbox_in.1; change r.checkbox.stop ≤ lineStop text r.checkbox.start at this; omega
    rw [slice_length text hst_le, slice_length text (show lineStop text r.checkbox.start ≤ text.length from hbox_in.2)] at hlen
    change lineStop text (lineStart text r.checkbox.start) = lineStop text r.checkbox.start
    omega
  have hall_le_stop : ∀ ed ∈ edits, ed.span.stop ≤ r.lineStop text := fun ed hed => by
    have := (hall_ed ed hed).1.2; rwa [hstop_eq] at this
  rcases hge_cb with hge_cb | hlen_eq
  · have hrem_split : (edits.map (fun e => e.span.stop - e.span.start)).sum =
        ((edits.filter (fun e => decide (e.span.stop ≤ sp.start))).map (fun e => e.span.stop - e.span.start)).sum +
        ((edits.filter (fun e => !decide (e.span.stop ≤ sp.start))).map (fun e => e.span.stop - e.span.start)).sum := by
      have hsp_sum : ∀ (ls : List Splice) (p : Splice → Bool),
          (ls.map (fun x => x.span.stop - x.span.start)).sum =
          ((ls.filter p).map (fun x => x.span.stop - x.span.start)).sum +
          ((ls.filter (fun x => !p x)).map (fun x => x.span.stop - x.span.start)).sum := by
        intro ls p
        induction ls with
        | nil => simp
        | cons x xs ih => cases hpx : p x <;> simp [hpx] <;> omega
      exact hsp_sum edits _
    have hadd_split : (edits.map (·.put.length)).sum =
        ((edits.filter (fun e => decide (e.span.stop ≤ sp.start))).map (·.put.length)).sum +
        ((edits.filter (fun e => !decide (e.span.stop ≤ sp.start))).map (·.put.length)).sum := by
      have hsp_sum : ∀ (ls : List Splice) (p : Splice → Bool),
          (ls.map (·.put.length)).sum =
          ((ls.filter p).map (·.put.length)).sum +
          ((ls.filter (fun x => !p x)).map (·.put.length)).sum := by
        intro ls p
        induction ls with
        | nil => simp
        | cons x xs ih => cases hpx : p x <;> simp [hpx] <;> omega
      exact hsp_sum edits _
    have hsub_len : ∀ (ls : List Splice) (lo hi : Nat),
        (∀ x ∈ ls, lo ≤ x.span.start ∧ x.span.start ≤ x.span.stop ∧ x.span.stop ≤ hi) →
        ls.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
        (ls.map (fun x => x.span.stop - x.span.start)).sum ≤ hi - lo := by
      intro ls
      induction ls with
      | nil => intro _ _ _ _; simp
      | cons x xs ih =>
        intro lo hi ha hp
        rw [List.pairwise_cons] at hp
        have hx0 := ha x List.mem_cons_self
        have hr' := ih x.span.stop hi (fun y hy => ⟨hp.1 y hy, (ha y (List.mem_cons_of_mem _ hy)).2⟩) hp.2
        simp only [List.map_cons, List.sum_cons]; omega
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    by_cases h1 : r.checkbox.stop ≤ sp.start
    · have hrem_bef : ((edits.filter (fun e => decide (e.span.stop ≤ sp.start))).map
          (fun e => e.span.stop - e.span.start)).sum ≤ sp.start - r.checkbox.stop :=
        hsub_len _ r.checkbox.stop sp.start (fun x hx => by
          obtain ⟨hxm, hxd⟩ := List.mem_filter.1 hx
          exact ⟨hge_cb x hxm, (hok.1 x hxm).1, of_decide_eq_true hxd⟩) (hok.2.filter _)
      have hsh_ge : r.checkbox.stop ≤ (shiftSpan edits sp).start := by
        unfold shiftSpan; dsimp only; omega
      by_cases h2 : sp.stop ≤ r.lineStop text
      · have hrem_aft : ((edits.filter (fun e => !decide (e.span.stop ≤ sp.start))).map
            (fun e => e.span.stop - e.span.start)).sum ≤ r.lineStop text - sp.stop :=
          hsub_len _ sp.stop (r.lineStop text) (fun x hx => by
            obtain ⟨hxm, hxd⟩ := List.mem_filter.1 hx
            have hnot : ¬ x.span.stop ≤ sp.start := by simpa using hxd
            rcases hdisj x hxm with hle | ⟨_, hle⟩
            · exact absurd hle hnot
            · exact ⟨hle, (hok.1 x hxm).1, hall_le_stop x hxm⟩) (hok.2.filter _)
        have hsh_le : (shiftSpan edits sp).stop ≤ r.lineStop text +
            (edits.map (·.put.length)).sum - (edits.map (fun e => e.span.stop - e.span.start)).sum := by
          unfold shiftSpan; dsimp only; omega
        exact ⟨fun _ => ⟨h1, h2⟩, fun _ => ⟨hsh_ge, hsh_le⟩⟩
      · have hall_bef : edits.filter (fun e => decide (e.span.stop ≤ sp.start)) = edits := by
          rw [List.filter_eq_self]
          intro x hx
          rcases hdisj x hx with hle | ⟨_, hle⟩
          · exact decide_eq_true hle
          · have := hall_le_stop x hx; have := (hok.1 x hx).1; omega
        have hrem_all : (edits.map (fun e => e.span.stop - e.span.start)).sum ≤ r.lineStop text - r.checkbox.stop :=
          hsub_len edits r.checkbox.stop (r.lineStop text)
            (fun x hx => ⟨hge_cb x hx, (hok.1 x hx).1, hall_le_stop x hx⟩) hok.2
        have hsh_gt : ¬ (shiftSpan edits sp).stop ≤ r.lineStop text +
            (edits.map (·.put.length)).sum - (edits.map (fun e => e.span.stop - e.span.start)).sum := by
          unfold shiftSpan; rw [hall_bef]; dsimp only; omega
        exact ⟨fun ⟨_, h⟩ => absurd h hsh_gt, fun ⟨_, h⟩ => absurd h h2⟩
    · have hnil : edits.filter (fun e => decide (e.span.stop ≤ sp.start)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have := hge_cb x hx; have := (hok.1 x hx).1; simp; omega
      have hsh_lt : ¬ r.checkbox.stop ≤ (shiftSpan edits sp).start := by
        unfold shiftSpan; rw [hnil]; simp; omega
      exact ⟨fun ⟨h, _⟩ => absurd h hsh_lt, fun ⟨h, _⟩ => absurd h h1⟩
  · have hsh := shiftSpan_eq_self_of_len_eq (s := sp) hlen_eq
    have hsum : (edits.map (·.put.length)).sum = (edits.map (fun e => e.span.stop - e.span.start)).sum := by
      have haux : ∀ (ls : List Splice), (∀ e ∈ ls, e.put.length = e.span.stop - e.span.start) →
          (ls.map (·.put.length)).sum = (ls.map (fun e => e.span.stop - e.span.start)).sum := by
        intro ls h
        induction ls with
        | nil => rfl
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      exact haux edits hlen_eq
    rw [hsh, hsum, Nat.add_sub_cancel]

theorem meaning_sched_of_formatDate {text : Bytes} {t : Token} {d : Date}
    (hname : slice text t.name = schedName) (harg : slice text t.arg = formatDate d)
    (hd : InRange d) : meaning text t = some (.sched d) := by
  simp [meaning, hname, harg, dates_round_trip_proof.1 d hd]

theorem meaning_due_of_formatDate {text : Bytes} {t : Token} {d : Date}
    (hname : slice text t.name = dueName) (harg : slice text t.arg = formatDate d)
    (hd : InRange d) : meaning text t = some (.due d) := by
  have hne : dueName ≠ schedName := by decide
  simp [meaning, hname, hne, harg, dates_round_trip_proof.1 d hd]

theorem schedName_of_meaning_sched {text : Bytes} {t : Token} {d : Date}
    (ht : t.arg.stop ≤ text.length)
    (h : meaning text t = some (.sched d)) :
    slice text t.name = schedName ∧ parseDate (slice text t.arg) = some d ∧ t.arg.stop - t.arg.start = 10 := by
  unfold meaning at h
  dsimp only at h
  split at h
  · rename_i hname
    cases hp : parseDate (slice text t.arg) with
    | none => rw [hp] at h; cases h
    | some d' =>
      rw [hp] at h; cases h
      have hlen : (slice text t.arg).length = 10 := by
        unfold parseDate at hp; dsimp only at hp
        split at hp
        · rename_i hcond; exact hcond.1
        · cases hp
      exact ⟨hname, rfl, by rw [← hlen]; exact (slice_length text ht).symm⟩
  · split at h
    · cases hp : parseDate (slice text t.arg) <;> rw [hp] at h <;> simp at h
    · split at h
      · cases hp : parseInterval (slice text t.arg) <;> rw [hp] at h <;> simp at h
      · split at h
        · cases hp : parseInterval (slice text t.arg) <;> rw [hp] at h <;> simp at h
        · cases h

theorem dueName_of_meaning_due {text : Bytes} {t : Token} {d : Date}
    (ht : t.arg.stop ≤ text.length)
    (h : meaning text t = some (.due d)) :
    slice text t.name = dueName ∧ parseDate (slice text t.arg) = some d ∧ t.arg.stop - t.arg.start = 10 := by
  unfold meaning at h
  dsimp only at h
  split at h
  · cases hp : parseDate (slice text t.arg) <;> rw [hp] at h <;> simp at h
  · split at h
    · rename_i hname
      cases hp : parseDate (slice text t.arg) with
      | none => rw [hp] at h; cases h
      | some d' =>
        rw [hp] at h; cases h
        have hlen : (slice text t.arg).length = 10 := by
          unfold parseDate at hp; dsimp only at hp
          split at hp
          · rename_i hcond; exact hcond.1
          · cases hp
        exact ⟨hname, rfl, by rw [← hlen]; exact (slice_length text ht).symm⟩
    · split at h
      · cases hp : parseInterval (slice text t.arg) <;> rw [hp] at h <;> simp at h
      · split at h
        · cases hp : parseInterval (slice text t.arg) <;> rw [hp] at h <;> simp at h
        · cases h

theorem pairwise_mem_or_mem {α : Type} {R : α → α → Prop} {l : List α}
    (hp : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    R a b ∨ R b a := by
  induction hp with
  | nil => cases ha
  | cons h1 _ ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hne
    · exact Or.inl (h1 _ hb)
    · exact Or.inr (h1 _ ha)
    · exact ih ha hb

theorem acted_linePriorities {text : Bytes} {r : TaskSyntax} {old : Task} {a : Action}
    {edits : List Splice}
    (hlok : lineOk text r = true)
    (hin : insideLine text (r.lineStart text) edits = true)
    (hok : InOrderWithin text edits)
    (hcb_le : ∀ ed ∈ edits, r.checkbox.start + 1 ≤ ed.span.start)
    (hge_cb : (∀ ed ∈ edits, r.checkbox.stop ≤ ed.span.start) ∨
      (∀ ed ∈ edits, ed.put.length = ed.span.stop - ed.span.start))
    (hpri_cl : r.priorities.all (fun p => clearOf text edits p.1) = true) :
    (actedSyntax r old a edits).linePriorities (splice text edits) =
      (r.linePriorities text).map (fun p => (shiftSpan edits p.1, p.2)) := by
  have h1 : (actedSyntax r old a edits).priorities =
      r.priorities.map (fun p => (shiftSpan edits p.1, p.2)) := rfl
  simp only [TaskSyntax.linePriorities, h1, List.filter_map]
  congr 1
  exact List.filter_congr (fun p hp =>
    acted_holds_clearOf hlok hin hok hcb_le hge_cb (List.all_eq_true.1 hpri_cl p hp))

theorem reflag_eq_of_fields {t1 t2 : Task}
    (hloc : t1.loc = t2.loc) (hst : t1.status = t2.status) (hpr : t1.prio = t2.prio)
    (hsc : t1.sched = t2.sched) (hdu : t1.due = t2.due) (hru : t1.rule = t2.rule)
    (hin : t1.invalid = t2.invalid) (htx : t1.text = t2.text) :
    reflag t1 = reflag t2 := by
  cases t1; cases t2
  simp only at hloc hst hpr hsc hdu hru hin htx
  subst hloc; subst hst; subst hpr; subst hsc; subst hdu; subst hru; subst hin; subst htx
  simp [reflag, stepPastMax, Task.placement]

theorem acted_case_mark {path : Nat} {text : Bytes} {r : TaskSyntax} {old new : Task}
    {a : Action} {mark : UInt8}
    (htok : taskOk text r = true)
    (hin : insideLine text (r.lineStart text) [markAs r mark] = true)
    (hok : InOrderWithin text [markAs r mark])
    (hpri_cl : r.priorities.all (fun p => clearOf text [markAs r mark] p.1) = true)
    (htok_cl : r.tokens.all (fun t =>
      [markAs r mark].any (fun e => cuts e t || t.arg == e.span) ||
        (tokenSpans t).all (clearOf text [markAs r mark])) = true)
    (hloc : new.loc = ⟨path, r.lineStart text⟩)
    (hst : new.status = actedStatus old r.status a)
    (hpr : new.prio = (taskOf path text r).prio)
    (hsc : new.sched = (taskOf path text r).sched)
    (hdu : new.due = (taskOf path text r).due)
    (hru : new.rule = (taskOf path text r).rule)
    (hinv : new.invalid = (taskOf path text r).invalid)
    (htx : new.text = (taskOf path text r).text) :
    let edits := [markAs r mark]
    let next := splice text edits
    let r' := actedSyntax r old a edits
    r'.lineStart next = r.lineStart text ∧ taskOf path next r' = reflag new := by
  dsimp only
  let edits := [markAs r mark]
  have hlok : lineOk text r = true := by
    simp only [taskOk, Bool.and_eq_true] at htok; exact htok.1.1.1
  have htoks_ok : ∀ t ∈ r.tokens, tokenOk text t = true := by
    simp only [taskOk, Bool.and_eq_true] at htok
    exact fun t ht => List.all_eq_true.1 htok.1.1.2 t ht
  have hcb := lineOk_checkbox_bytes hlok
  have hcb_le : ∀ ed ∈ edits, r.checkbox.start + 1 ≤ ed.span.start := by
    intro ed hed; simp only [edits, List.mem_singleton] at hed; subst hed; simp [markAs]
  have hlen_eq : ∀ ed ∈ edits, ed.put.length = ed.span.stop - ed.span.start := by
    intro ed hed; simp only [edits, List.mem_singleton] at hed; subst hed; simp [markAs]
  obtain ⟨hls, hst_cb⟩ := splice_lineStop_of_cb hlok hin hok hcb_le
  have hcb_sh : shiftSpan edits r.checkbox = r.checkbox :=
    shiftSpan_eq_self_of_len_eq hlen_eq
  have hr'_ls : (actedSyntax r old a edits).lineStart (splice text edits) = r.lineStart text := by
    show lineStart (splice text edits) (shiftSpan edits r.checkbox).start = r.lineStart text
    rw [hcb_sh]; exact hls
  have htok_all_cl : ∀ t ∈ r.tokens, (tokenSpans t).all (clearOf text edits) = true := by
    intro t ht
    have h1 := List.all_eq_true.1 htok_cl t ht
    simp only [Bool.or_eq_true, List.any_cons, List.any_nil, Bool.or_false] at h1
    rcases h1 with hbad | hgood
    · rcases hbad with hcut | harg
      · simp [cuts, markAs] at hcut
      · have harg_eq : t.arg = (markAs r mark).span := by simpa using harg
        have htb := tokenOk_boundaries (htoks_ok t ht)
        have h40 : text[t.arg.start - 1]? = some 40 := htb.2.2.2.2.2.2.2.1
        rw [harg_eq] at h40
        simp only [markAs, Nat.add_sub_cancel] at h40
        rw [hcb.2.2.1] at h40; cases h40
    · exact hgood
  have hr'_toks : (actedSyntax r old a edits).tokens = r.tokens := by
    have hkept : r.tokens.filter (fun t => !edits.any (fun e => cuts e t)) = r.tokens := by
      rw [List.filter_eq_self]; intro t _; simp [edits, cuts, markAs]
    have hadd : edits.filterMap insertedToken = [] := by
      simp [edits, insertedToken, markAs]
    have hsh : r.tokens.map (shiftToken edits) = r.tokens :=
      List.map_id'' (fun t => by simp [shiftToken, shiftSpan_eq_self_of_len_eq hlen_eq]) r.tokens
    have hft : r.tokens.filter (fun _ => true) = r.tokens := List.filter_eq_self.2 (fun _ _ => rfl)
    have hff : r.tokens.filter (fun _ => false) = [] := List.filter_eq_nil_iff.2 (fun _ _ => by simp)
    simp only [actedSyntax, hkept, hadd, List.all_nil, hft, Bool.not_true, hff, List.map_nil, List.append_nil]
    exact hsh
  have hr'_lt : (actedSyntax r old a edits).lineTokens (splice text edits) = r.lineTokens text := by
    simp only [TaskSyntax.lineTokens, hr'_toks]
    refine List.filter_congr (fun t ht => ?_)
    have hsp_cl : clearOf text edits t.span = true :=
      List.all_eq_true.1 (htok_all_cl t ht) t.span (by simp [tokenSpans])
    have h := acted_holds_clearOf (old := old) (a := a) hlok hin hok hcb_le (Or.inr hlen_eq) hsp_cl
    rw [shiftSpan_eq_self_of_len_eq hlen_eq] at h
    exact h
  have hmean : ∀ t ∈ r.tokens, meaning (splice text edits) t = meaning text t := by
    intro t ht
    have hname_cl := List.all_eq_true.1 (htok_all_cl t ht) t.name (by simp [tokenSpans])
    have harg_cl := List.all_eq_true.1 (htok_all_cl t ht) t.arg (by simp [tokenSpans])
    have hn := slice_splice_shiftSpan hok hname_cl
    have ha := slice_splice_shiftSpan hok harg_cl
    rw [shiftSpan_eq_self_of_len_eq hlen_eq] at hn ha
    unfold meaning; dsimp only; rw [hn, ha]
  have hlp := acted_linePriorities (old := old) (a := a) hlok hin hok hcb_le (Or.inr hlen_eq) hpri_cl
  have hsched_eq : schedTokens (splice text edits) (actedSyntax r old a edits) = schedTokens text r := by
    simp only [schedTokens, hr'_lt]
    exact list_filterMap_congr (fun t ht => by rw [hmean t (List.mem_filter.1 ht).1])
  have hdue_eq : dueTokens (splice text edits) (actedSyntax r old a edits) = dueTokens text r := by
    simp only [dueTokens, hr'_lt]
    exact list_filterMap_congr (fun t ht => by rw [hmean t (List.mem_filter.1 ht).1])
  have hrep_eq : repeatTokens (splice text edits) (actedSyntax r old a edits) = repeatTokens text r := by
    simp only [repeatTokens, hr'_lt]
    exact list_filterMap_congr (fun t ht => by rw [hmean t (List.mem_filter.1 ht).1])
  have hinv_eq : invalidTokens (splice text edits) (actedSyntax r old a edits) = invalidTokens text r := by
    simp only [invalidTokens, hr'_lt]
    exact List.filter_congr (fun t ht => by rw [hmean t (List.mem_filter.1 ht).1])
  have htitle_eq : title (splice text edits) (actedSyntax r old a edits) = title text r := by
    unfold title
    have hbox_in := box_inside hlok
    have hline_cl : clearOf text edits ⟨r.checkbox.stop, r.lineStop text⟩ = true := by
      simp only [clearOf, edits, markAs, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
      refine ⟨⟨hbox_in.1, hbox_in.2⟩, Or.inl (by omega)⟩
    have hslice_eq : slice (splice text edits) ⟨(actedSyntax r old a edits).checkbox.stop,
        (actedSyntax r old a edits).lineStop (splice text edits)⟩ =
        slice text ⟨r.checkbox.stop, r.lineStop text⟩ := by
      have hcb_eq : (actedSyntax r old a edits).checkbox = r.checkbox := hcb_sh
      have hst_eq : (actedSyntax r old a edits).lineStop (splice text edits) = r.lineStop text := by
        show lineStop (splice text edits) (shiftSpan edits r.checkbox).start = r.lineStop text
        rw [hcb_sh, hst_cb]; simp [markAs]
      rw [hcb_eq, hst_eq]
      have h := slice_splice_shiftSpan hok hline_cl
      rw [shiftSpan_eq_self_of_len_eq hlen_eq] at h
      exact h
    have hhidden_eq :
        (((actedSyntax r old a edits).lineTokens (splice text edits)).filter
          (fun t => (meaning (splice text edits) t).isSome)).map (·.span) ++
          ((actedSyntax r old a edits).linePriorities (splice text edits)).map (·.1) =
        ((r.lineTokens text).filter (fun t => (meaning text t).isSome)).map (·.span) ++
          (r.linePriorities text).map (·.1) := by
      congr 1
      · rw [hr'_lt]
        congr 1
        exact List.filter_congr (fun t ht => by rw [hmean t (List.mem_filter.1 ht).1])
      · rw [hlp, List.map_map]
        exact List.map_congr_left (fun p _ => by
          dsimp only [Function.comp]
          exact shiftSpan_eq_self_of_len_eq hlen_eq)
    rw [hslice_eq, hhidden_eq]
    have hcb_eq : (actedSyntax r old a edits).checkbox.stop = r.checkbox.stop :=
      congrArg Span.stop hcb_sh
    rw [hcb_eq]
  refine ⟨hr'_ls, ?_⟩
  unfold taskOf
  apply reflag_eq_of_fields
  · dsimp only; rw [hr'_ls, hloc]
  · simp [actedSyntax, hst]
  · dsimp only; rw [hlp, hpr]; simp only [taskOf, reflag]
    cases r.linePriorities text <;> simp
  · dsimp only; rw [hsched_eq, hsc]; rfl
  · dsimp only; rw [hdue_eq, hdu]; rfl
  · dsimp only; rw [hrep_eq, hru]; rfl
  · dsimp only; rw [hinv_eq, hinv]; rfl
  · dsimp only; rw [htitle_eq, htx]; rfl

theorem acted_case_replace {path : Nat} {text : Bytes} {r : TaskSyntax} {old new : Task}
    {a : Action} {edits : List Splice}
    (htok : taskOk text r = true)
    (hin : insideLine text (r.lineStart text) edits = true)
    (hok : InOrderWithin text edits)
    (hpri_cl : r.priorities.all (fun p => clearOf text edits p.1) = true)
    (htok_cl : r.tokens.all (fun t =>
      edits.any (fun e => cuts e t || t.arg == e.span) ||
        (tokenSpans t).all (clearOf text edits)) = true)
    (hcb_le : ∀ ed ∈ edits, r.checkbox.stop ≤ ed.span.start)
    (hlen_eq : ∀ ed ∈ edits, ed.put.length = 10 ∧ ed.span.stop - ed.span.start = 10)
    (hed_in_tok : ∀ ed ∈ edits, ∃ t ∈ r.lineTokens text, ed.span = t.arg ∧ (meaning text t).isSome = true)
    (htarg_mean : ∀ t ∈ r.lineTokens text,
      (∀ ed ∈ edits, t.arg ≠ ed.span) ∨
      (∃ d, InRange d ∧ ⟨t.arg, formatDate d⟩ ∈ edits ∧
        ((∃ d0, meaning text t = some (.sched d0)) ∨ (∃ d0, meaning text t = some (.due d0)))))
    (hloc : new.loc = ⟨path, r.lineStart text⟩)
    (hst : new.status = actedStatus old r.status a)
    (hpr : new.prio = (taskOf path text r).prio)
    (hsc : new.sched =
      ((r.lineTokens text).filterMap (fun t =>
        match meaning (splice text edits) t with
        | some (.sched d) => some (t, d)
        | _ => none)).head?.map (·.2))
    (hdu : new.due =
      ((r.lineTokens text).filterMap (fun t =>
        match meaning (splice text edits) t with
        | some (.due d) => some (t, d)
        | _ => none)).head?.map (·.2))
    (hru : new.rule = (taskOf path text r).rule)
    (hinv : new.invalid = (taskOf path text r).invalid)
    (htx : new.text = (taskOf path text r).text) :
    let next := splice text edits
    let r' := actedSyntax r old a edits
    r'.lineStart next = r.lineStart text ∧ taskOf path next r' = reflag new := by
  dsimp only
  have hlok : lineOk text r = true := by
    simp only [taskOk, Bool.and_eq_true] at htok; exact htok.1.1.1
  have htoks_ok : ∀ t ∈ r.tokens, tokenOk text t = true := by
    simp only [taskOk, Bool.and_eq_true] at htok
    exact fun t ht => List.all_eq_true.1 htok.1.1.2 t ht
  have htoks_pw : r.tokens.Pairwise (fun a b => a.span.stop ≤ b.span.start) := by
    simp only [taskOk, Bool.and_eq_true, decide_eq_true_eq] at htok; exact htok.1.2
  have hcb := lineOk_checkbox_bytes hlok
  have hbox_in := box_inside hlok
  have hcb_le1 : ∀ ed ∈ edits, r.checkbox.start + 1 ≤ ed.span.start := fun ed hed => by
    have := hcb_le ed hed; omega
  have hlen_eq' : ∀ ed ∈ edits, ed.put.length = ed.span.stop - ed.span.start := fun ed hed => by
    have := hlen_eq ed hed; omega
  obtain ⟨hls, hst_cb⟩ := splice_lineStop_of_cb hlok hin hok hcb_le1
  have hcb_sh : shiftSpan edits r.checkbox = r.checkbox := shiftSpan_eq_self_of_len_eq hlen_eq'
  have hr'_ls : (actedSyntax r old a edits).lineStart (splice text edits) = r.lineStart text := by
    show lineStart (splice text edits) (shiftSpan edits r.checkbox).start = r.lineStart text
    rw [hcb_sh]; exact hls
  have hsum_eq : (edits.map (·.put.length)).sum = (edits.map (fun e => e.span.stop - e.span.start)).sum := by
    have haux : ∀ ls : List Splice, (∀ e ∈ ls, e.put.length = e.span.stop - e.span.start) →
        (ls.map (·.put.length)).sum = (ls.map (fun e => e.span.stop - e.span.start)).sum := by
      intro ls h
      induction ls with
      | nil => rfl
      | cons x xs ih => simp [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    exact haux edits hlen_eq'
  have hr'_stop : (actedSyntax r old a edits).lineStop (splice text edits) = r.lineStop text := by
    show lineStop (splice text edits) (shiftSpan edits r.checkbox).start = r.lineStop text
    rw [hcb_sh, hst_cb, hsum_eq, Nat.add_sub_cancel]
  have hno_cut : ∀ ed ∈ edits, ∀ t, cuts ed t = false := by
    intro ed hed t
    have h10 := (hlen_eq ed hed).1
    have hne : ed.put.isEmpty = false := by
      cases hp : ed.put with
      | nil => rw [hp] at h10; simp at h10
      | cons _ _ => rfl
    simp [cuts, hne]
  have hno_ins : edits.filterMap insertedToken = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro ed hed
    have h10 := (hlen_eq ed hed).2
    simp [insertedToken, show ed.span.start ≠ ed.span.stop by omega]
  have hr'_toks : (actedSyntax r old a edits).tokens = r.tokens := by
    have hkept : r.tokens.filter (fun t => !edits.any (fun e => cuts e t)) = r.tokens := by
      rw [List.filter_eq_self]
      intro t _
      simp only [Bool.not_eq_true', List.any_eq_false]
      intro ed hed; simp [hno_cut ed hed t]
    have hsh : r.tokens.map (shiftToken edits) = r.tokens :=
      List.map_id'' (fun t => by simp [shiftToken, shiftSpan_eq_self_of_len_eq hlen_eq']) r.tokens
    have hft : r.tokens.filter (fun _ => true) = r.tokens := List.filter_eq_self.2 (fun _ _ => rfl)
    have hff : r.tokens.filter (fun _ => false) = [] := List.filter_eq_nil_iff.2 (fun _ _ => by simp)
    simp only [actedSyntax, hkept, hno_ins, List.all_nil, hft, Bool.not_true, hff, List.map_nil, List.append_nil]
    exact hsh
  have hr'_lt : (actedSyntax r old a edits).lineTokens (splice text edits) = r.lineTokens text := by
    simp only [TaskSyntax.lineTokens, hr'_toks]
    refine List.filter_congr (fun t _ => ?_)
    simp only [TaskSyntax.holds, hr'_stop]
    have hcb_eq : (actedSyntax r old a edits).checkbox = r.checkbox := hcb_sh
    rw [hcb_eq]
  have hname_cl_of_tok : ∀ t ∈ r.lineTokens text, clearOf text edits t.name = true := by
    intro t ht
    have hmt := (List.mem_filter.1 ht).1
    have htb := tokenOk_boundaries (htoks_ok t hmt)
    have hht := (List.mem_filter.1 ht).2
    simp only [TaskSyntax.holds, Bool.and_eq_true, decide_eq_true_eq] at hht
    simp only [clearOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    refine ⟨⟨by omega, by omega⟩, fun ed' hed' => ?_⟩
    obtain ⟨t', ht', harg', _⟩ := hed_in_tok ed' hed'
    have hmt' := (List.mem_filter.1 ht').1
    have htb' := tokenOk_boundaries (htoks_ok t' hmt')
    by_cases heq : t' = t
    · subst heq; rw [harg']; exact Or.inr ⟨by omega, by omega⟩
    · rcases pairwise_mem_or_mem htoks_pw hmt' hmt heq with hlt | hlt
      · rw [harg']; exact Or.inl (by omega)
      · rw [harg']; exact Or.inr ⟨by omega, by omega⟩
  have hmean_not_arg : ∀ t ∈ r.tokens, (∀ ed ∈ edits, t.arg ≠ ed.span) →
      meaning (splice text edits) t = meaning text t := by
    intro t ht hne
    have hcl := List.all_eq_true.1 htok_cl t ht
    simp only [Bool.or_eq_true, List.any_eq_true] at hcl
    rcases hcl with ⟨ed, hed, hbad⟩ | hgood
    · simp only [beq_iff_eq] at hbad
      rcases hbad with hc | ha
      · rw [hno_cut ed hed t] at hc; cases hc
      · exact absurd ha (hne ed hed)
    · have hn := slice_splice_shiftSpan hok (List.all_eq_true.1 hgood t.name (by simp [tokenSpans]))
      have ha := slice_splice_shiftSpan hok (List.all_eq_true.1 hgood t.arg (by simp [tokenSpans]))
      rw [shiftSpan_eq_self_of_len_eq hlen_eq'] at hn ha
      simp [meaning, hn, ha]
  have hmean_upd : ∀ t ∈ r.lineTokens text,
      meaning (splice text edits) t = meaning text t ∨
      (∃ d d0, meaning text t = some (.sched d0) ∧ meaning (splice text edits) t = some (.sched d)) ∨
      (∃ d d0, meaning text t = some (.due d0) ∧ meaning (splice text edits) t = some (.due d)) := by
    intro t ht
    have hmt := (List.mem_filter.1 ht).1
    have htb := tokenOk_boundaries (htoks_ok t hmt)
    have hht := (List.mem_filter.1 ht).2
    simp only [TaskSyntax.holds, Bool.and_eq_true, decide_eq_true_eq] at hht
    rcases htarg_mean t ht with hne | ⟨d, hd, hed, hs | hd0⟩
    · exact Or.inl (hmean_not_arg t hmt hne)
    · obtain ⟨d0, h0⟩ := hs
      have hsn := schedName_of_meaning_sched (by omega) h0
      have hn : slice (splice text edits) t.name = schedName := by
        have h := slice_splice_shiftSpan hok (hname_cl_of_tok t ht)
        rw [shiftSpan_eq_self_of_len_eq hlen_eq'] at h; rw [h, hsn.1]
      have ha : slice (splice text edits) t.arg = formatDate d := by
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
          cases harg : t.arg; simp only [formatDate_len] at hsn ⊢; simp only [harg] at hsn htb; congr; omega
        rw [hsp_len] at h; exact h
      exact Or.inr (Or.inl ⟨d, d0, h0, meaning_sched_of_formatDate hn ha hd⟩)
    · obtain ⟨d0, h0⟩ := hd0
      have hdn := dueName_of_meaning_due (by omega) h0
      have hn : slice (splice text edits) t.name = dueName := by
        have h := slice_splice_shiftSpan hok (hname_cl_of_tok t ht)
        rw [shiftSpan_eq_self_of_len_eq hlen_eq'] at h; rw [h, hdn.1]
      have ha : slice (splice text edits) t.arg = formatDate d := by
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
          cases harg : t.arg; simp only [formatDate_len] at hdn ⊢; simp only [harg] at hdn htb; congr; omega
        rw [hsp_len] at h; exact h
      exact Or.inr (Or.inr ⟨d, d0, h0, meaning_due_of_formatDate hn ha hd⟩)
  have hmean_isSome : ∀ t ∈ r.lineTokens text,
      (meaning (splice text edits) t).isSome = (meaning text t).isSome := by
    intro t ht
    rcases hmean_upd t ht with heq | ⟨_, _, h0, h1⟩ | ⟨_, _, h0, h1⟩
    · rw [heq]
    · rw [h0, h1]; rfl
    · rw [h0, h1]; rfl
  have hlp := acted_linePriorities (old := old) (a := a) hlok hin hok hcb_le1 (Or.inr hlen_eq') hpri_cl
  have hrep_eq : repeatTokens (splice text edits) (actedSyntax r old a edits) = repeatTokens text r := by
    simp only [repeatTokens, hr'_lt]
    refine list_filterMap_congr (fun t ht => ?_)
    rcases hmean_upd t ht with heq | ⟨_, _, h0, h1⟩ | ⟨_, _, h0, h1⟩
    · rw [heq]
    · rw [h0, h1]
    · rw [h0, h1]
  have hinv_eq : invalidTokens (splice text edits) (actedSyntax r old a edits) = invalidTokens text r := by
    simp only [invalidTokens, hr'_lt]
    refine List.filter_congr (fun t ht => ?_)
    rcases hmean_upd t ht with heq | ⟨_, _, h0, h1⟩ | ⟨_, _, h0, h1⟩
    · rw [heq]
    · rw [h0, h1]; rfl
    · rw [h0, h1]; rfl
  have htitle_eq : title (splice text edits) (actedSyntax r old a edits) = title text r := by
    unfold title
    have hcb_eq : (actedSyntax r old a edits).checkbox.stop = r.checkbox.stop :=
      congrArg Span.stop hcb_sh
    have hhidden_eq :
        (((actedSyntax r old a edits).lineTokens (splice text edits)).filter
          (fun t => (meaning (splice text edits) t).isSome)).map (·.span) ++
          ((actedSyntax r old a edits).linePriorities (splice text edits)).map (·.1) =
        ((r.lineTokens text).filter (fun t => (meaning text t).isSome)).map (·.span) ++
          (r.linePriorities text).map (·.1) := by
      congr 1
      · rw [hr'_lt]
        congr 1
        exact List.filter_congr (fun t ht => hmean_isSome t ht)
      · rw [hlp, List.map_map]
        exact List.map_congr_left (fun p _ => by
          dsimp only [Function.comp]
          exact shiftSpan_eq_self_of_len_eq hlen_eq')
    rw [hhidden_eq, hcb_eq, hr'_stop]
    congr 1
    let hidden := ((r.lineTokens text).filter (fun t => (meaning text t).isSome)).map (·.span) ++
      (r.linePriorities text).map (·.1)
    have hlen_next : (slice (splice text edits) ⟨r.checkbox.stop, r.lineStop text⟩).length =
        r.lineStop text - r.checkbox.stop := by
      have hnl : (splice text edits).length = text.length := by
        have h := splice_length_eq hok; omega
      exact slice_length (splice text edits) (by rw [hnl]; exact hbox_in.2)
    have hlen_text : (slice text ⟨r.checkbox.stop, r.lineStop text⟩).length =
        r.lineStop text - r.checkbox.stop :=
      slice_length text hbox_in.2
    have hfilt_eq :
        (((slice (splice text edits) ⟨r.checkbox.stop, r.lineStop text⟩).zipIdx r.checkbox.stop).filter
          (fun x => !hidden.any (fun s => decide (s.start ≤ x.2 ∧ x.2 < s.stop)))) =
        (((slice text ⟨r.checkbox.stop, r.lineStop text⟩).zipIdx r.checkbox.stop).filter
          (fun x => !hidden.any (fun s => decide (s.start ≤ x.2 ∧ x.2 < s.stop)))) := by
      have hzip : ∀ (l1 l2 : Bytes) (base : Nat) (p : Nat → Bool),
          l1.length = l2.length →
          (∀ i, i < l1.length → p (base + i) = true → l1[i]? = l2[i]?) →
          (l1.zipIdx base).filter (fun x => p x.2) = (l2.zipIdx base).filter (fun x => p x.2) := by
        intro l1
        induction l1 with
        | nil =>
          intro l2 base p hl _
          cases l2 with
          | nil => rfl
          | cons _ _ => simp at hl
        | cons a1 t1 ih =>
          intro l2 base p hl heq
          cases l2 with
          | nil => simp at hl
          | cons a2 t2 =>
            simp only [List.zipIdx_cons, List.filter_cons]
            have hih := ih t2 (base + 1) p (by simp at hl; exact hl) (fun i hi hp => by
              have h := heq (i + 1) (by simp; omega) (by rw [show base + (i + 1) = base + 1 + i by omega]; exact hp)
              simpa using h)
            cases hpb : p base with
            | false => exact hih
            | true =>
              have ha := heq 0 (by simp) (by simpa using hpb)
              simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
              rw [ha, hih]
      apply hzip _ _ r.checkbox.stop (fun pos => !hidden.any (fun s => decide (s.start ≤ pos ∧ pos < s.stop)))
        (by rw [hlen_next, hlen_text])
      intro i hi hp
      have hpos_lt : r.checkbox.stop + i < r.lineStop text := by rw [hlen_next] at hi; omega
      have hnot_hid : ∀ s ∈ hidden, ¬ (s.start ≤ r.checkbox.stop + i ∧ r.checkbox.stop + i < s.stop) := by
        simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hp
        exact fun s hs => by simpa using hp s hs
      have hcl_byte : clearOf text edits ⟨r.checkbox.stop + i, r.checkbox.stop + i + 1⟩ = true := by
        simp only [clearOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
        refine ⟨⟨by omega, by omega⟩, fun ed hed => ?_⟩
        by_cases h1 : ed.span.stop ≤ r.checkbox.stop + i
        · exact Or.inl h1
        · by_cases h2 : r.checkbox.stop + i + 1 ≤ ed.span.start
          · exact Or.inr ⟨by omega, h2⟩
          · exfalso
            obtain ⟨t, ht, harg, hm⟩ := hed_in_tok ed hed
            have hmt := (List.mem_filter.1 ht).1
            have htb := tokenOk_boundaries (htoks_ok t hmt)
            have hmem_hid : t.span ∈ hidden := by
              apply List.mem_append_left
              exact List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, hm⟩, rfl⟩
            exact hnot_hid t.span hmem_hid ⟨by rw [harg] at h2; omega, by rw [harg] at h1; omega⟩
      have h1 := slice_splice_shiftSpan hok hcl_byte
      rw [shiftSpan_eq_self_of_len_eq hlen_eq'] at h1
      have hget1 : (slice (splice text edits) ⟨r.checkbox.stop, r.lineStop text⟩)[i]? =
          (splice text edits)[r.checkbox.stop + i]? := by
        simp only [slice, List.getElem?_take_of_lt (show i < r.lineStop text - r.checkbox.stop by omega),
          List.getElem?_drop]
      have hget2 : (slice text ⟨r.checkbox.stop, r.lineStop text⟩)[i]? =
          text[r.checkbox.stop + i]? := by
        simp only [slice, List.getElem?_take_of_lt (show i < r.lineStop text - r.checkbox.stop by omega),
          List.getElem?_drop]
      rw [hget1, hget2]
      have h1_0 := congrArg (fun l => l[0]?) h1
      simp only [slice, List.getElem?_take_of_lt (by omega : 0 < r.checkbox.stop + i + 1 - (r.checkbox.stop + i)),
        List.getElem?_drop, Nat.add_zero] at h1_0
      exact h1_0
    exact congrArg (fun l => tidy false false (l.map (·.1))) hfilt_eq
  refine ⟨hr'_ls, ?_⟩
  unfold taskOf
  apply reflag_eq_of_fields
  · dsimp only; rw [hr'_ls, hloc]
  · simp [actedSyntax, hst]
  · dsimp only; rw [hlp, hpr]; simp only [taskOf, reflag]
    cases r.linePriorities text <;> simp
  · dsimp only; simp only [schedTokens]; rw [hr'_lt, hsc]; rfl
  · dsimp only; simp only [dueTokens]; rw [hr'_lt, hdu]; rfl
  · dsimp only; rw [hrep_eq, hru]; rfl
  · dsimp only; rw [hinv_eq, hinv]; rfl
  · dsimp only; rw [htitle_eq, htx]; rfl

theorem slice_splice_insert_at {text : Bytes} {edits : List Splice} {p : Nat} {put : Bytes}
    (hok : InOrderWithin text edits)
    (hcnt : edits.count ⟨⟨p, p⟩, put⟩ = 1)
    (hothers : ∀ ed ∈ edits, ed ≠ ⟨⟨p, p⟩, put⟩ →
      ed.put.length = ed.span.stop - ed.span.start ∧ ed.span.start < ed.span.stop) :
    slice (splice text edits) ⟨p, p + put.length⟩ = put := by
  have haux : ∀ (l : List Splice) (from_ : Nat),
      l.count ⟨⟨p, p⟩, put⟩ = 1 →
      (∀ e ∈ l, from_ ≤ e.span.start ∧ e.span.start ≤ e.span.stop ∧ e.span.stop ≤ text.length) →
      l.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
      (∀ ed ∈ l, ed ≠ ⟨⟨p, p⟩, put⟩ →
        ed.put.length = ed.span.stop - ed.span.start ∧ ed.span.start < ed.span.stop) →
      slice (spliceFrom text from_ l) ⟨p - from_, p - from_ + put.length⟩ = put := by
    intro l
    induction l with
    | nil => intro _ hc; simp at hc
    | cons x xs ih =>
      intro from_ hc hbd hpw hoth
      have hx := hbd x List.mem_cons_self
      have hpw_x : ∀ y ∈ xs, x.span.stop ≤ y.span.start := (List.pairwise_cons.1 hpw).1
      have hpw_xs : xs.Pairwise (fun a b => a.span.stop ≤ b.span.start) := (List.pairwise_cons.1 hpw).2
      by_cases heq : x = ⟨⟨p, p⟩, put⟩
      · subst heq
        simp only at hx
        simp only [spliceFrom]
        have hlen1 : (slice text ⟨from_, p⟩).length = p - from_ := slice_length text (by omega)
        rw [show slice (slice text ⟨from_, p⟩ ++ put ++ spliceFrom text p xs) ⟨p - from_, p - from_ + put.length⟩ =
          ((slice text ⟨from_, p⟩ ++ put ++ spliceFrom text p xs).drop (p - from_)).take (p - from_ + put.length - (p - from_)) from rfl]
        rw [List.append_assoc, List.drop_append, hlen1, List.drop_of_length_le (by omega),
          List.nil_append, Nat.sub_self, List.drop_zero,
          show p - from_ + put.length - (p - from_) = put.length by omega, List.take_left]
      · have hne : x ≠ ⟨⟨p, p⟩, put⟩ := heq
        have hc_xs : xs.count ⟨⟨p, p⟩, put⟩ = 1 := by
          simp only [List.count_cons, beq_iff_eq, show ¬ (x = ⟨⟨p, p⟩, put⟩) from hne, ↓reduceIte,
            Nat.add_zero] at hc
          exact hc
        have hm' : ⟨⟨p, p⟩, put⟩ ∈ xs := List.count_pos_iff.1 (by omega)
        have hlen_x := hoth x List.mem_cons_self hne
        have hx_le_p : x.span.stop ≤ p := hpw_x ⟨⟨p, p⟩, put⟩ hm'
        have hih := ih x.span.stop hc_xs
          (fun y hy => ⟨hpw_x y hy, (hbd y (List.mem_cons_of_mem _ hy)).2⟩)
          hpw_xs (fun ed hed => hoth ed (List.mem_cons_of_mem _ hed))
        simp only [spliceFrom] at hih ⊢
        have hlen_pre : (slice text ⟨from_, x.span.start⟩ ++ x.put).length = x.span.stop - from_ := by
          rw [List.length_append, slice_length text (by omega), hlen_x.1]; omega
        rw [show slice (slice text ⟨from_, x.span.start⟩ ++ x.put ++ spliceFrom text x.span.stop xs) ⟨p - from_, p - from_ + put.length⟩ =
          ((slice text ⟨from_, x.span.start⟩ ++ x.put ++ spliceFrom text x.span.stop xs).drop (p - from_)).take (p - from_ + put.length - (p - from_)) from rfl]
        rw [List.drop_append, hlen_pre, List.drop_of_length_le (by omega), List.nil_append,
          show p - from_ - (x.span.stop - from_) = p - x.span.stop by omega,
          show p - from_ + put.length - (p - from_) = p - x.span.stop + put.length - (p - x.span.stop) by omega]
        exact hih
  have h := haux edits 0 hcnt (fun e he => ⟨Nat.zero_le _, hok.1 e he⟩) hok.2 hothers
  simpa [splice] using h

theorem pairwise_filter_partition {α : Type} {l : List α} {p : α → Bool}
    (hmono : l.Pairwise (fun a b => p b = true → p a = true)) :
    l.filter p ++ l.filter (fun x => !p x) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.1 hmono
    cases hpx : p x with
    | true =>
      simp [hpx, ih hxs]
    | false =>
      have hall_f : xs.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy hpy
        have := hx y hy hpy
        rw [hpx] at this; cases this
      have hall_t : xs.filter (fun z => !p z) = xs := by
        rw [List.filter_eq_self]
        intro y hy
        cases hpy : p y with
        | false => rfl
        | true => have := hx y hy hpy; rw [hpx] at this; cases this
      simp [hpx, hall_f, hall_t]

theorem count_filter_le {α : Type} [BEq α] (l : List α) (p : α → Bool) (x : α) :
    (l.filter p).count x ≤ l.count x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hpa : p a <;> simp [hpa, List.count_cons] <;> omega

theorem acted_case_insert {path : Nat} {text : Bytes} {r : TaskSyntax} {old new : Task}
    {a : Action} {edits : List Splice} {p : Nat} {d : Date}
    (htok : taskOk text r = true)
    (hin : insideLine text (r.lineStart text) edits = true)
    (hok : InOrderWithin text edits)
    (hpri_cl : r.priorities.all (fun pr => clearOf text edits pr.1) = true)
    (htok_cl : r.tokens.all (fun t =>
      edits.any (fun e => cuts e t || t.arg == e.span) ||
        (tokenSpans t).all (clearOf text edits)) = true)
    (hcb_le : ∀ ed ∈ edits, r.checkbox.stop ≤ ed.span.start)
    (hd_in : InRange d)
    (hp_in : r.checkbox.stop ≤ p ∧ p ≤ r.lineStop text)
    (hp_pos : p = r.checkbox.stop ∨ beforeTrailingBlanks text r p = true)
    (hins_nodup : edits.count ⟨⟨p, p⟩, schedText d⟩ = 1)
    (hothers : ∀ ed ∈ edits, ed ≠ ⟨⟨p, p⟩, schedText d⟩ →
      ed.put.length = 10 ∧ ed.span.stop - ed.span.start = 10 ∧
      ∃ t ∈ r.lineTokens text, ∃ d_due d0,
        ed = ⟨t.arg, formatDate d_due⟩ ∧ InRange d_due ∧ meaning text t = some (.due d0))
    (hno_sched : schedTokens text r = [])
    (hloc : new.loc = ⟨path, r.lineStart text⟩)
    (hst : new.status = actedStatus old r.status a)
    (hpr : new.prio = (taskOf path text r).prio)
    (hsc : new.sched = some d)
    (hdu : new.due =
      ((r.lineTokens text).filterMap (fun t =>
        match meaning (splice text edits) (shiftToken edits t) with
        | some (.due d') => some (shiftToken edits t, d')
        | _ => none)).head?.map (·.2))
    (hru : new.rule = (taskOf path text r).rule)
    (hinv : new.invalid = (taskOf path text r).invalid)
    (htx : new.text = (taskOf path text r).text) :
    let next := splice text edits
    let r' := actedSyntax r old a edits
    r'.lineStart next = r.lineStart text ∧ taskOf path next r' = reflag new := by
  dsimp only
  have hlok : lineOk text r = true := by
    simp only [taskOk, Bool.and_eq_true] at htok; exact htok.1.1.1
  have htoks_ok : ∀ t ∈ r.tokens, tokenOk text t = true := by
    simp only [taskOk, Bool.and_eq_true] at htok
    exact fun t ht => List.all_eq_true.1 htok.1.1.2 t ht
  have htoks_pw : r.tokens.Pairwise (fun a b => a.span.stop ≤ b.span.start) := by
    simp only [taskOk, Bool.and_eq_true, decide_eq_true_eq] at htok; exact htok.1.2
  have hcb := lineOk_checkbox_bytes hlok
  have hbox_in := box_inside hlok
  have hins_mem : ⟨⟨p, p⟩, schedText d⟩ ∈ edits := List.count_pos_iff.1 (by omega)
  have hcb_le1 : ∀ ed ∈ edits, r.checkbox.start + 1 ≤ ed.span.start := fun ed hed => by
    have := hcb_le ed hed; omega
  obtain ⟨hls, hst_cb⟩ := splice_lineStop_of_cb hlok hin hok hcb_le1
  have hcb_sh : shiftSpan edits r.checkbox = r.checkbox :=
    shiftSpan_eq_self (fun ed hed => ⟨by have := hcb_le ed hed; omega, (hok.1 ed hed).1⟩)
  have hr'_ls : (actedSyntax r old a edits).lineStart (splice text edits) = r.lineStart text := by
    show lineStart (splice text edits) (shiftSpan edits r.checkbox).start = r.lineStart text
    rw [hcb_sh]; exact hls
  have harg_ne_ins : ∀ t ∈ r.tokens, t.arg ≠ ⟨p, p⟩ := by
    intro t ht ha
    have htb := tokenOk_boundaries (htoks_ok t ht)
    have h40 : text[p - 1]? = some 40 := by
      have := htb.2.2.2.2.2.2.2.1; rw [ha] at this; exact this
    have h41 : text[p]? = some 41 := by
      have := htb.2.2.2.2.2.2.2.2.1; rw [ha] at this; exact this
    rcases hp_pos with rfl | hbtb
    · rw [show r.checkbox.stop - 1 = r.checkbox.start + 2 by omega, hcb.2.2.2.2] at h40; cases h40
    · by_cases hlt : p < r.lineStop text
      · simp only [beforeTrailingBlanks, Bool.and_eq_true, List.all_eq_true] at hbtb
        have h41_in : (slice text ⟨p, r.lineStop text⟩)[0]? = some 41 := by
          simp only [slice, List.getElem?_take_of_lt (show 0 < r.lineStop text - p by omega),
            List.getElem?_drop, Nat.add_zero]
          exact h41
        have hb41 := hbtb.1 41 (List.mem_of_getElem? h41_in)
        simp [isBlank] at hb41
      · have hpeq : p = r.lineStop text := by omega
        subst hpeq
        have hls_r := (line_is_the_whole_line text r.checkbox.start).1 (by omega)
        have h_end := hls_r.1.2.2.2.1
        have hpos_eq : lineStart text r.checkbox.start + (lineAt text r.checkbox.start).length =
            r.lineStop text := lineStop_eq text r.checkbox.start
        rw [hpos_eq, List.head?_drop, h41] at h_end
        simp [isEol] at h_end
  have hsum_diff : ∀ (l : List Splice),
      (∀ ed ∈ l, ed ≠ ⟨⟨p, p⟩, schedText d⟩ → ed.put.length = ed.span.stop - ed.span.start) →
      (l.map (·.put.length)).sum =
        (l.map (fun e => e.span.stop - e.span.start)).sum + 19 * l.count ⟨⟨p, p⟩, schedText d⟩ := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hoth
      have hih := ih (fun ed hed => hoth ed (List.mem_cons_of_mem _ hed))
      by_cases heq : x = ⟨⟨p, p⟩, schedText d⟩
      · subst heq
        have hlen_st : (schedText d).length = 19 := by simp [schedText, schedName, formatDate_len]
        simp only [List.map_cons, List.sum_cons, List.count_cons_self, hlen_st]
        omega
      · have hle := hoth x List.mem_cons_self heq
        simp only [List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq,
          show ¬ (x = ⟨⟨p, p⟩, schedText d⟩) from heq, ↓reduceIte, Nat.add_zero]
        omega
  have hsum_all := hsum_diff edits (fun ed hed hne => by have := hothers ed hed hne; omega)
  rw [hins_nodup, Nat.mul_one] at hsum_all
  have hr'_stop : (actedSyntax r old a edits).lineStop (splice text edits) = r.lineStop text + 19 := by
    show lineStop (splice text edits) (shiftSpan edits r.checkbox).start = r.lineStop text + 19
    rw [hcb_sh, hst_cb]; omega
  have hshift_le : ∀ pos, pos < p →
      pos + ((edits.filter (fun e => decide (e.span.stop ≤ pos))).map (·.put.length)).sum -
        ((edits.filter (fun e => decide (e.span.stop ≤ pos))).map (fun e => e.span.stop - e.span.start)).sum = pos := by
    intro pos hlt
    have hnot : ⟨⟨p, p⟩, schedText d⟩ ∉ edits.filter (fun e => decide (e.span.stop ≤ pos)) := by
      intro hm; have h := (List.mem_filter.1 hm).2; simp only [decide_eq_true_eq] at h; omega
    have hs := hsum_diff (edits.filter (fun e => decide (e.span.stop ≤ pos)))
      (fun ed hed hne => by have := hothers ed (List.mem_filter.1 hed).1 hne; omega)
    rw [List.count_eq_zero.2 hnot, Nat.mul_zero, Nat.add_zero] at hs
    omega
  have hshift_ge : ∀ pos, p ≤ pos →
      pos + ((edits.filter (fun e => decide (e.span.stop ≤ pos))).map (·.put.length)).sum -
        ((edits.filter (fun e => decide (e.span.stop ≤ pos))).map (fun e => e.span.stop - e.span.start)).sum = pos + 19 := by
    intro pos hge
    have hmem_f : ⟨⟨p, p⟩, schedText d⟩ ∈ edits.filter (fun e => decide (e.span.stop ≤ pos)) :=
      List.mem_filter.2 ⟨hins_mem, decide_eq_true hge⟩
    have hcnt : (edits.filter (fun e => decide (e.span.stop ≤ pos))).count ⟨⟨p, p⟩, schedText d⟩ = 1 := by
      have hle := count_filter_le edits (fun e => decide (e.span.stop ≤ pos)) ⟨⟨p, p⟩, schedText d⟩
      have hpos : 0 < (edits.filter (fun e => decide (e.span.stop ≤ pos))).count ⟨⟨p, p⟩, schedText d⟩ :=
        List.count_pos_iff.2 hmem_f
      omega
    have hs := hsum_diff (edits.filter (fun e => decide (e.span.stop ≤ pos)))
      (fun ed hed hne => by have := hothers ed (List.mem_filter.1 hed).1 hne; omega)
    rw [hcnt, Nat.mul_one] at hs
    omega
  have hshiftSpan_lt : ∀ s : Span, s.start < p → shiftSpan edits s = s := by
    intro s hlt
    have hs_eq : ((edits.filter (fun e => decide (e.span.stop ≤ s.start))).map (·.put.length)).sum =
        ((edits.filter (fun e => decide (e.span.stop ≤ s.start))).map (fun e => e.span.stop - e.span.start)).sum := by
      have hnot : ⟨⟨p, p⟩, schedText d⟩ ∉ edits.filter (fun e => decide (e.span.stop ≤ s.start)) := by
        intro hm; have h := (List.mem_filter.1 hm).2; simp only [decide_eq_true_eq] at h; omega
      have hs := hsum_diff (edits.filter (fun e => decide (e.span.stop ≤ s.start)))
        (fun ed hed hne => by have := hothers ed (List.mem_filter.1 hed).1 hne; omega)
      rw [List.count_eq_zero.2 hnot, Nat.mul_zero, Nat.add_zero] at hs; exact hs
    cases s; simp [shiftSpan, hs_eq]
  have hshiftSpan_ge : ∀ s : Span, p ≤ s.start → shiftSpan edits s = ⟨s.start + 19, s.stop + 19⟩ := by
    intro s hge
    have hmem_f : ⟨⟨p, p⟩, schedText d⟩ ∈ edits.filter (fun e => decide (e.span.stop ≤ s.start)) :=
      List.mem_filter.2 ⟨hins_mem, decide_eq_true hge⟩
    have hcnt : (edits.filter (fun e => decide (e.span.stop ≤ s.start))).count ⟨⟨p, p⟩, schedText d⟩ = 1 := by
      have hle := count_filter_le edits (fun e => decide (e.span.stop ≤ s.start)) ⟨⟨p, p⟩, schedText d⟩
      have hpos : 0 < (edits.filter (fun e => decide (e.span.stop ≤ s.start))).count ⟨⟨p, p⟩, schedText d⟩ :=
        List.count_pos_iff.2 hmem_f
      omega
    have hs := hsum_diff (edits.filter (fun e => decide (e.span.stop ≤ s.start)))
      (fun ed hed hne => by have := hothers ed (List.mem_filter.1 hed).1 hne; omega)
    rw [hcnt, Nat.mul_one] at hs
    cases s; simp only [shiftSpan]; dsimp only at hs ⊢; congr 1 <;> omega
  have hno_cut : ∀ ed ∈ edits, ∀ t, cuts ed t = false := by
    intro ed hed t
    have hne : ed.put.isEmpty = false := by
      by_cases heq : ed = ⟨⟨p, p⟩, schedText d⟩
      · subst heq; simp [schedText]
      · have h10 := (hothers ed hed heq).1
        cases hp' : ed.put with
        | nil => rw [hp'] at h10; simp at h10
        | cons _ _ => rfl
    simp [cuts, hne]
  let t_new : Token := ⟨⟨p + 1, p + 19⟩, ⟨p + 2, p + 7⟩, ⟨p + 8, p + 18⟩⟩
  have hadded : edits.filterMap insertedToken = [t_new] := by
    have haux : ∀ l : List Splice,
        l.count ⟨⟨p, p⟩, schedText d⟩ = 1 →
        (∀ ed ∈ l, ed ≠ ⟨⟨p, p⟩, schedText d⟩ → ed.span.start < ed.span.stop) →
        l.filterMap insertedToken = [t_new] := by
      intro l
      induction l with
      | nil => intro hc; simp at hc
      | cons x xs ih =>
        intro hc hlt
        by_cases heq : x = ⟨⟨p, p⟩, schedText d⟩
        · subst heq
          rw [List.count_cons_self] at hc
          have h0 : xs.count ⟨⟨p, p⟩, schedText d⟩ = 0 := by omega
          have hnil : xs.filterMap insertedToken = [] := by
            rw [List.filterMap_eq_nil_iff]
            intro ed hed
            have hne : ed ≠ ⟨⟨p, p⟩, schedText d⟩ := fun h => by
              subst h; have := List.count_pos_iff.2 hed; omega
            have := hlt ed (List.mem_cons_of_mem _ hed) hne
            simp [insertedToken, show ed.span.start ≠ ed.span.stop by omega]
          simp [insertedToken, hnil, t_new]
        · simp only [List.count_cons, beq_iff_eq, show ¬ (x = ⟨⟨p, p⟩, schedText d⟩) from heq,
            ↓reduceIte, Nat.add_zero] at hc
          have h1 := hlt x List.mem_cons_self heq
          simp only [List.filterMap_cons, insertedToken, show ¬ x.span.start = x.span.stop by omega,
            ↓reduceIte]
          exact ih hc (fun ed hed => hlt ed (List.mem_cons_of_mem _ hed))
    exact haux edits hins_nodup (fun ed hed hne => by have := (hothers ed hed hne).2.1; omega)
  have hslice_ins : slice (splice text edits) ⟨p, p + 19⟩ = schedText d := by
    have hlen_st : (schedText d).length = 19 := by simp [schedText, schedName, formatDate_len]
    have h := slice_splice_insert_at hok hins_nodup (fun ed hed hne => by
      have := hothers ed hed hne; exact ⟨by omega, by omega⟩)
    rw [hlen_st] at h; exact h
  have hmean_tnew : meaning (splice text edits) t_new = some (.sched d) := by
    have hn : slice (splice text edits) t_new.name = schedName := by
      have h1 : slice (slice (splice text edits) ⟨p, p + 19⟩) ⟨2, 7⟩ = schedName := by
        rw [hslice_ins]; simp [schedText, schedName, slice]
      rw [← h1]
      simp only [t_new, slice, List.drop_take, List.drop_drop, List.take_take]
      rw [show min (7 - 2) (p + 19 - p - 2) = p + 7 - (p + 2) by omega]
    have ha : slice (splice text edits) t_new.arg = formatDate d := by
      have h1 : slice (slice (splice text edits) ⟨p, p + 19⟩) ⟨8, 18⟩ = formatDate d := by
        rw [hslice_ins]
        simp only [schedText, schedName, slice]
        change (formatDate d ++ [41]).take 10 = formatDate d
        rw [List.take_left' (formatDate_len d)]
      rw [← h1]
      simp only [t_new, slice, List.drop_take, List.drop_drop, List.take_take]
      rw [show min (18 - 8) (p + 19 - p - 8) = 10 by omega,
        show p + 18 - (p + 8) = 10 by omega]
    exact meaning_sched_of_formatDate hn ha hd_in
  have hholds_tnew : (actedSyntax r old a edits).holds (splice text edits) t_new.span = true := by
    simp only [TaskSyntax.holds]
    have hcb_eq : (actedSyntax r old a edits).checkbox.stop = r.checkbox.stop :=
      congrArg Span.stop hcb_sh
    rw [hcb_eq, hr'_stop]
    simp only [t_new, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have hr'_lt : (actedSyntax r old a edits).lineTokens (splice text edits) =
      ((r.lineTokens text).filter (fun t => decide (t.span.stop < p + 1))).map (shiftToken edits) ++
      [t_new] ++
      ((r.lineTokens text).filter (fun t => !decide (t.span.stop < p + 1))).map (shiftToken edits) := by
    have hkept : r.tokens.filter (fun t => !edits.any (fun e => cuts e t)) = r.tokens := by
      rw [List.filter_eq_self]
      intro t _; simp only [Bool.not_eq_true', List.any_eq_false]
      intro ed hed; simp [hno_cut ed hed t]
    have hholds_shift : ∀ t ∈ r.tokens,
        (actedSyntax r old a edits).holds (splice text edits) (shiftToken edits t).span =
          r.holds text t.span := by
      intro t ht
      have htb := tokenOk_boundaries (htoks_ok t ht)
      have hcl := List.all_eq_true.1 htok_cl t ht
      simp only [Bool.or_eq_true, List.any_eq_true] at hcl
      rcases hcl with ⟨ed, hed, hbad⟩ | hgood
      · simp only [beq_iff_eq] at hbad
        rcases hbad with hc | ha
        · rw [hno_cut ed hed t] at hc; cases hc
        · have hne : ed ≠ ⟨⟨p, p⟩, schedText d⟩ := fun heq =>
            harg_ne_ins t ht (by rw [ha, congrArg Splice.span heq])
          obtain ⟨_, _, t', ht', _, _, hed_eq, _, _⟩ := hothers ed hed hne
          have hmt' := (List.mem_filter.1 ht').1
          have htb' := tokenOk_boundaries (htoks_ok t' hmt')
          have ht_eq : t = t' := by
            by_cases hne_t : t = t'
            · exact hne_t
            · exfalso
              rcases pairwise_mem_or_mem htoks_pw ht hmt' hne_t with h1 | h2
              · rw [hed_eq] at ha; simp only at ha; rw [ha] at htb; omega
              · rw [hed_eq] at ha; simp only at ha; rw [ha] at htb; omega
          subst ht_eq
          have hht := (List.mem_filter.1 ht').2
          simp only [TaskSyntax.holds, Bool.and_eq_true, decide_eq_true_eq] at hht
          rw [show r.holds text t.span = true from by simp [TaskSyntax.holds, hht]]
          simp only [TaskSyntax.holds]
          have hcb_eq : (actedSyntax r old a edits).checkbox.stop = r.checkbox.stop :=
            congrArg Span.stop hcb_sh
          rw [hcb_eq, hr'_stop]
          dsimp only [shiftToken]
          rw [Bool.and_eq_true]
          constructor
          · apply decide_eq_true
            by_cases hlt_p : t.span.start < p
            · rw [hshiftSpan_lt t.span hlt_p]; omega
            · rw [hshiftSpan_ge t.span (by omega)]; dsimp only; omega
          · apply decide_eq_true
            by_cases hlt_p : t.span.start < p
            · rw [hshiftSpan_lt t.span hlt_p]; omega
            · rw [hshiftSpan_ge t.span (by omega)]; dsimp only; omega
      · exact acted_holds_clearOf (old := old) (a := a) hlok hin hok hcb_le1 (Or.inl hcb_le)
          (List.all_eq_true.1 hgood t.span (by simp [tokenSpans]))
    have htoks_eq : (actedSyntax r old a edits).tokens =
        (r.tokens.filter (fun t => decide (t.span.stop < p + 1))).map (shiftToken edits) ++
        [t_new] ++
        (r.tokens.filter (fun t => !decide (t.span.stop < p + 1))).map (shiftToken edits) := by
      simp only [actedSyntax, hkept, hadded, List.all_cons, List.all_nil, Bool.and_true, t_new]
    rw [TaskSyntax.lineTokens, htoks_eq, List.filter_append, List.filter_append, List.filter_cons,
      List.filter_nil, hholds_tnew, List.filter_map, List.filter_map]
    congr 1
    · congr 1
      · simp only [TaskSyntax.lineTokens, List.filter_filter]
        congr 1
        refine List.filter_congr (fun t ht => ?_)
        dsimp only [Function.comp]
        rw [hholds_shift t ht, Bool.and_comm]
    · simp only [TaskSyntax.lineTokens, List.filter_filter]
      congr 1
      refine List.filter_congr (fun t ht => ?_)
      dsimp only [Function.comp]
      rw [hholds_shift t ht, Bool.and_comm]
  have hpart_lt :
      (r.lineTokens text).filter (fun t => decide (t.span.stop < p + 1)) ++
      (r.lineTokens text).filter (fun t => !decide (t.span.stop < p + 1)) =
      r.lineTokens text := by
    apply pairwise_filter_partition
    have hpw_lt : (r.lineTokens text).Pairwise (fun a b => a.span.stop ≤ b.span.start) :=
      htoks_pw.filter _
    refine hpw_lt.imp_of_mem (fun {a b} ha hb hab hpb => ?_)
    have htb := tokenOk_boundaries (htoks_ok b (List.mem_filter.1 hb).1)
    simp only [decide_eq_true_eq] at hpb ⊢; omega
  have hmean_orig : ∀ t ∈ r.lineTokens text,
      meaning (splice text edits) (shiftToken edits t) = meaning text t ∨
      (∃ d' d0, meaning text t = some (.due d0) ∧
        meaning (splice text edits) (shiftToken edits t) = some (.due d')) := by
    intro t ht
    have hmt := (List.mem_filter.1 ht).1
    have htb := tokenOk_boundaries (htoks_ok t hmt)
    have hht := (List.mem_filter.1 ht).2
    simp only [TaskSyntax.holds, Bool.and_eq_true, decide_eq_true_eq] at hht
    have hcl := List.all_eq_true.1 htok_cl t hmt
    simp only [Bool.or_eq_true, List.any_eq_true] at hcl
    rcases hcl with ⟨ed, hed, hbad⟩ | hgood
    · simp only [beq_iff_eq] at hbad
      rcases hbad with hc | ha
      · rw [hno_cut ed hed t] at hc; cases hc
      · have hne : ed ≠ ⟨⟨p, p⟩, schedText d⟩ := fun heq =>
          harg_ne_ins t hmt (by rw [ha, congrArg Splice.span heq])
        obtain ⟨_, _, t', ht', d_due, d0, hed_eq, hd_due, hmean_due⟩ := hothers ed hed hne
        have hmt' := (List.mem_filter.1 ht').1
        have htb' := tokenOk_boundaries (htoks_ok t' hmt')
        have ht_eq : t = t' := by
          by_cases hne_t : t = t'
          · exact hne_t
          · exfalso
            rcases pairwise_mem_or_mem htoks_pw hmt hmt' hne_t with h1 | h2
            · rw [hed_eq] at ha; simp only at ha; rw [ha] at htb; omega
            · rw [hed_eq] at ha; simp only at ha; rw [ha] at htb; omega
        subst ht_eq
        have hdn := dueName_of_meaning_due (by omega) hmean_due
        have hname_cl : clearOf text edits t.name = true := by
          simp only [clearOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
          refine ⟨⟨by omega, by omega⟩, fun ed' hed' => ?_⟩
          by_cases heq' : ed' = ed
          · subst heq'; rw [hed_eq]; dsimp only; exact Or.inr ⟨by omega, by omega⟩
          · rcases pairwise_mem_or_mem hok.2 hed' hed heq' with hlt | hlt
            · by_cases heq_ins : ed' = ⟨⟨p, p⟩, schedText d⟩
              · subst heq_ins
                rcases hp_pos with rfl | hbtb
                · dsimp only; exact Or.inl (by omega)
                · simp only [beforeTrailingBlanks, Bool.and_eq_true, List.all_eq_true] at hbtb
                  have h41 : text[t.arg.stop]? = some 41 := htb.2.2.2.2.2.2.2.2.1
                  have h41_in : (slice text ⟨p, r.lineStop text⟩)[t.arg.stop - p]? = some 41 := by
                    rw [hed_eq] at hlt; simp only at hlt
                    simp only [slice, List.getElem?_take_of_lt (show t.arg.stop - p < r.lineStop text - p by omega),
                      List.getElem?_drop, show p + (t.arg.stop - p) = t.arg.stop by omega]
                    exact h41
                  have h41_mem : (41 : UInt8) ∈ slice text ⟨p, r.lineStop text⟩ :=
                    List.mem_of_getElem? h41_in
                  have hb41 := hbtb.1 41 h41_mem
                  simp [isBlank] at hb41
              · obtain ⟨_, _, t'', ht'', _, _, hed_eq'', _, _⟩ := hothers ed' hed' heq_ins
                have hmt'' := (List.mem_filter.1 ht'').1
                have htb'' := tokenOk_boundaries (htoks_ok t'' hmt'')
                have hne'' : t'' ≠ t := fun h => by
                  subst h; rw [hed_eq, hed_eq''] at hlt; dsimp only at hlt; omega
                rcases pairwise_mem_or_mem htoks_pw hmt'' hmt hne'' with h1 | h2
                · rw [hed_eq'']; dsimp only; exact Or.inl (by omega)
                · rw [hed_eq, hed_eq''] at hlt; dsimp only at hlt; omega
            · rw [hed_eq] at hlt; dsimp only at hlt; exact Or.inr ⟨by omega, by omega⟩
        have hn : slice (splice text edits) (shiftSpan edits t.name) = dueName := by
          rw [slice_splice_shiftSpan hok hname_cl, hdn.1]
        have ha_put : slice (splice text edits) (shiftSpan edits t.arg) = formatDate d_due := by
          have hed_mem : ⟨t.arg, formatDate d_due⟩ ∈ edits := hed_eq ▸ hed
          have hput := slice_splice_put hok hed_mem (fun x hx hle =>
            List.contains_iff_mem.2 (List.mem_filter.2 ⟨hx, decide_eq_true hle⟩)) (by dsimp only; omega)
          dsimp only at hput
          have hsp_eq : shiftSpan edits t.arg =
              ⟨t.arg.start + ((edits.filter (fun e => decide (e.span.stop ≤ t.arg.start))).map (·.put.length)).sum -
                ((edits.filter (fun e => decide (e.span.stop ≤ t.arg.start))).map (fun e => e.span.stop - e.span.start)).sum,
               t.arg.start + ((edits.filter (fun e => decide (e.span.stop ≤ t.arg.start))).map (·.put.length)).sum -
                ((edits.filter (fun e => decide (e.span.stop ≤ t.arg.start))).map (fun e => e.span.stop - e.span.start)).sum +
                (formatDate d_due).length⟩ := by
            by_cases hlt_p : t.arg.start < p
            · rw [hshiftSpan_lt t.arg hlt_p, hshift_le t.arg.start hlt_p, formatDate_len]
              cases harg : t.arg with
              | mk a1 a2 => simp only [harg] at hdn htb; dsimp only; congr 1; omega
            · rw [hshiftSpan_ge t.arg (by omega), hshift_ge t.arg.start (by omega), formatDate_len]
              cases harg : t.arg with
              | mk a1 a2 => simp only [harg] at hdn htb; dsimp only; congr 1; omega
          rw [hsp_eq]; exact hput
        exact Or.inr ⟨d_due, d0, hmean_due, meaning_due_of_formatDate hn ha_put hd_due⟩
    · have hn := slice_splice_shiftSpan hok (List.all_eq_true.1 hgood t.name (by simp [tokenSpans]))
      have ha := slice_splice_shiftSpan hok (List.all_eq_true.1 hgood t.arg (by simp [tokenSpans]))
      exact Or.inl (by unfold meaning; dsimp only [shiftToken]; rw [hn, ha])
  have hsched_eq : schedTokens (splice text edits) (actedSyntax r old a edits) = [(t_new, d)] := by
    simp only [schedTokens, hr'_lt, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      hmean_tnew, List.filterMap_map]
    have hnone_of : ∀ l : List Token, (∀ t ∈ l, t ∈ r.lineTokens text) →
        l.filterMap (fun t => match meaning (splice text edits) (shiftToken edits t) with
          | some (.sched d') => some (shiftToken edits t, d')
          | _ => none) = [] := by
      intro l hl
      rw [List.filterMap_eq_nil_iff]
      intro t ht
      have hmt := hl t ht
      rcases hmean_orig t hmt with heq | ⟨_, _, _, h1⟩
      · rw [heq]
        cases hm : meaning text t with
        | none => rfl
        | some m =>
          cases m with
          | sched d0 =>
            exfalso
            have hmem : (t, d0) ∈ schedTokens text r := by
              unfold schedTokens; rw [List.mem_filterMap]; exact ⟨t, hmt, by rw [hm]⟩
            rw [hno_sched] at hmem; cases hmem
          | due _ => rfl
          | repeats _ => rfl
          | invalid => rfl
      · rw [h1]
    have h1 := hnone_of ((r.lineTokens text).filter (fun t => decide (t.span.stop < p + 1)))
      (fun t ht => (List.mem_filter.1 ht).1)
    have h2 := hnone_of ((r.lineTokens text).filter (fun t => !decide (t.span.stop < p + 1)))
      (fun t ht => (List.mem_filter.1 ht).1)
    change ((r.lineTokens text).filter (fun t => decide (t.span.stop < p + 1))).filterMap
        (fun t => match meaning (splice text edits) (shiftToken edits t) with
          | some (.sched d') => some (shiftToken edits t, d')
          | _ => none) ++ [(t_new, d)] ++
      ((r.lineTokens text).filter (fun t => !decide (t.span.stop < p + 1))).filterMap
        (fun t => match meaning (splice text edits) (shiftToken edits t) with
          | some (.sched d') => some (shiftToken edits t, d')
          | _ => none) = [(t_new, d)]
    rw [h1, h2]
    simp
  have hdue_eq : dueTokens (splice text edits) (actedSyntax r old a edits) =
      (r.lineTokens text).filterMap (fun t =>
        match meaning (splice text edits) (shiftToken edits t) with
        | some (.due d') => some (shiftToken edits t, d')
        | _ => none) := by
    simp only [dueTokens, hr'_lt, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      hmean_tnew, List.append_nil, List.filterMap_map]
    rw [← List.filterMap_append, hpart_lt]; rfl
  have hrep_eq : repeatTokens (splice text edits) (actedSyntax r old a edits) =
      (repeatTokens text r).map (fun x => (shiftToken edits x.1, x.2)) := by
    simp only [repeatTokens, hr'_lt, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      hmean_tnew, List.append_nil, List.filterMap_map]
    rw [← List.filterMap_append, hpart_lt]
    have haux : ∀ l : List Token, (∀ t ∈ l, t ∈ r.lineTokens text) →
        l.filterMap (fun t => match meaning (splice text edits) (shiftToken edits t) with
          | some (.repeats rule) => some (shiftToken edits t, rule)
          | _ => none) =
        (l.filterMap (fun t => match meaning text t with
          | some (.repeats rule) => some (t, rule)
          | _ => none)).map (fun x => (shiftToken edits x.1, x.2)) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro hl
        have hih := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
        simp only [List.filterMap_cons]
        rcases hmean_orig x (hl x List.mem_cons_self) with heq | ⟨_, _, h0, h1⟩
        · rw [heq]
          cases meaning text x with
          | none => exact hih
          | some m => cases m <;> simp [hih]
        · rw [h0, h1]; exact hih
    exact haux (r.lineTokens text) (fun _ h => h)
  have hinv_eq : (invalidTokens (splice text edits) (actedSyntax r old a edits)).length =
      (invalidTokens text r).length := by
    simp only [invalidTokens, hr'_lt, List.filter_append, List.filter_cons, List.filter_nil,
      hmean_tnew, List.filter_map]
    have hne : (some (Meaning.sched d) == some Meaning.invalid) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    have hlen_map : ∀ l : List Token, (∀ t ∈ l, t ∈ r.lineTokens text) →
        (l.filter (fun t => meaning (splice text edits) (shiftToken edits t) == some .invalid)).length =
        (l.filter (fun t => meaning text t == some .invalid)).length := by
      intro l hl
      congr 1
      refine List.filter_congr (fun t ht => ?_)
      rcases hmean_orig t (hl t ht) with heq | ⟨_, _, h0, h1⟩
      · rw [heq]
      · rw [h0, h1]; rfl
    rw [List.length_append, List.length_map, List.length_map]
    have hcomp : ∀ l : List Token,
        (l.filter ((fun t => meaning (splice text edits) t == some .invalid) ∘ shiftToken edits)) =
        (l.filter (fun t => meaning (splice text edits) (shiftToken edits t) == some .invalid)) :=
      fun _ => rfl
    rw [hcomp, hcomp, hlen_map _ (fun t ht => (List.mem_filter.1 ht).1),
      hlen_map _ (fun t ht => (List.mem_filter.1 ht).1),
      ← List.length_append, ← List.filter_append, hpart_lt]
  have hlp := acted_linePriorities (old := old) (a := a) hlok hin hok hcb_le1 (Or.inl hcb_le) hpri_cl
  have htitle_eq : title (splice text edits) (actedSyntax r old a edits) = title text r := by
    rw [title_shows_the_visible_words (splice text edits) (actedSyntax r old a edits),
      title_shows_the_visible_words text r]
    congr 1
    let r' := actedSyntax r old a edits
    let next := splice text edits
    have hcb_eq : r'.checkbox.stop = r.checkbox.stop := congrArg Span.stop hcb_sh
    have hst_eq : lineStop next r'.checkbox.start = r.lineStop text + 19 := hr'_stop
    change words (((List.range' r'.checkbox.stop (lineStop next r'.checkbox.start - r'.checkbox.stop)).filter
      (fun pos => !(r'.lineTokens next).any (fun t => (meaning next t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
        !(r'.linePriorities next).any (fun pr => decide (pr.1.start ≤ pos ∧ pos < pr.1.stop)))).filterMap (fun pos => next[pos]?)) =
      words (((List.range' r.checkbox.stop (lineStop text r.checkbox.start - r.checkbox.stop)).filter
        (fun pos => !(r.lineTokens text).any (fun t => (meaning text t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
          !(r.linePriorities text).any (fun pr => decide (pr.1.start ≤ pos ∧ pos < pr.1.stop)))).filterMap (fun pos => text[pos]?))
    rw [hcb_eq, hst_eq]
    have hsplit_next : List.range' r.checkbox.stop (r.lineStop text + 19 - r.checkbox.stop) =
        List.range' r.checkbox.stop (p - r.checkbox.stop) ++
        (p :: List.range' (p + 1) 18) ++
        List.range' (p + 19) (r.lineStop text - p) := by
      have h1 := List.range'_append (s := r.checkbox.stop) (m := p - r.checkbox.stop) (n := 19 + (r.lineStop text - p)) (step := 1)
      have h2 := List.range'_append (s := p) (m := 19) (n := r.lineStop text - p) (step := 1)
      simp only [Nat.one_mul] at h1 h2
      have h3 : r.checkbox.stop + (p - r.checkbox.stop) = p := by omega
      have h4 : r.lineStop text + 19 - r.checkbox.stop = (p - r.checkbox.stop) + (19 + (r.lineStop text - p)) := by omega
      rw [h4, ← h1, h3, ← h2, ← List.append_assoc]; rfl
    have hsplit_text : List.range' r.checkbox.stop (lineStop text r.checkbox.start - r.checkbox.stop) =
        List.range' r.checkbox.stop (p - r.checkbox.stop) ++
        List.range' p (r.lineStop text - p) := by
      have h1 := List.range'_append (s := r.checkbox.stop) (m := p - r.checkbox.stop) (n := r.lineStop text - p) (step := 1)
      simp only [Nat.one_mul] at h1
      have h3 : r.checkbox.stop + (p - r.checkbox.stop) = p := by omega
      have h4 : lineStop text r.checkbox.start - r.checkbox.stop = (p - r.checkbox.stop) + (r.lineStop text - p) := by
        change r.lineStop text - r.checkbox.stop = _; omega
      rw [h4, ← h1, h3]
    have hmean_isSome : ∀ t ∈ r.lineTokens text,
        (meaning next (shiftToken edits t)).isSome = (meaning text t).isSome := by
      intro t ht
      rcases hmean_orig t ht with heq | ⟨_, _, h0, h1⟩
      · rw [heq]
      · rw [h0, h1]; rfl
    have htok_shift_in : ∀ t ∈ r.lineTokens text, ∀ pos, pos < p →
        ((shiftSpan edits t.span).start ≤ pos ∧ pos < (shiftSpan edits t.span).stop ↔
          t.span.start ≤ pos ∧ pos < t.span.stop) := by
      intro t _ pos hlt
      by_cases htlt : t.span.start < p
      · rw [hshiftSpan_lt t.span htlt]
      · rw [hshiftSpan_ge t.span (by omega)]; dsimp only; constructor <;> (intro h; omega)
    have htok_shift_ge : ∀ t ∈ r.lineTokens text, ∀ pos, p ≤ pos →
        ((shiftSpan edits t.span).start ≤ pos + 19 ∧ pos + 19 < (shiftSpan edits t.span).stop ↔
          t.span.start ≤ pos ∧ pos < t.span.stop) := by
      intro t ht pos hge
      by_cases htlt : t.span.start < p
      · rw [hshiftSpan_lt t.span htlt]
        have htb := tokenOk_boundaries (htoks_ok t (List.mem_filter.1 ht).1)
        have hstop_le : t.span.stop ≤ p := by
          rcases hp_pos with rfl | hbtb
          · have hht := (List.mem_filter.1 ht).2
            simp only [TaskSyntax.holds, Bool.and_eq_true, decide_eq_true_eq] at hht; omega
          · by_cases hle : t.span.stop ≤ p
            · exact hle
            · exfalso
              simp only [beforeTrailingBlanks, Bool.and_eq_true, List.all_eq_true] at hbtb
              have hht := (List.mem_filter.1 ht).2
              simp only [TaskSyntax.holds, Bool.and_eq_true, decide_eq_true_eq] at hht
              have hspan_stop : t.span.stop = t.arg.stop + 1 := by
                have htok_t := htoks_ok t (List.mem_filter.1 ht).1
                simp only [tokenOk, Bool.and_eq_true, beq_iff_eq] at htok_t
                exact htok_t.1.1.1.1.1.1.1.2
              have h41 : text[t.arg.stop]? = some 41 := htb.2.2.2.2.2.2.2.2.1
              have h41_in : (slice text ⟨p, r.lineStop text⟩)[t.arg.stop - p]? = some 41 := by
                simp only [slice, List.getElem?_take_of_lt (show t.arg.stop - p < r.lineStop text - p by omega),
                  List.getElem?_drop, show p + (t.arg.stop - p) = t.arg.stop by omega]
                exact h41
              have hb41 := hbtb.1 41 (List.mem_of_getElem? h41_in)
              simp [isBlank] at hb41
        constructor <;> (intro h; omega)
      · rw [hshiftSpan_ge t.span (by omega)]; dsimp only; constructor <;> (intro h; omega)
    have hpri_shift_in : ∀ pr ∈ r.linePriorities text, ∀ pos, pos < p →
        ((shiftSpan edits pr.1).start ≤ pos ∧ pos < (shiftSpan edits pr.1).stop ↔
          pr.1.start ≤ pos ∧ pos < pr.1.stop) := by
      intro pr _ pos hlt
      by_cases hplt : pr.1.start < p
      · rw [hshiftSpan_lt pr.1 hplt]
      · rw [hshiftSpan_ge pr.1 (by omega)]; dsimp only; constructor <;> (intro h; omega)
    have hpri_shift_ge : ∀ pr ∈ r.linePriorities text, ∀ pos, p ≤ pos →
        ((shiftSpan edits pr.1).start ≤ pos + 19 ∧ pos + 19 < (shiftSpan edits pr.1).stop ↔
          pr.1.start ≤ pos ∧ pos < pr.1.stop) := by
      intro pr hpr' pos hge
      by_cases hplt : pr.1.start < p
      · rw [hshiftSpan_lt pr.1 hplt]
        have hcl := List.all_eq_true.1 hpri_cl pr (List.mem_filter.1 hpr').1
        simp only [clearOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hcl
        have hdisj := hcl.2 ⟨⟨p, p⟩, schedText d⟩ hins_mem
        dsimp only at hdisj
        rcases hdisj with h1 | ⟨_, h2⟩
        · omega
        · constructor <;> (intro h; omega)
      · rw [hshiftSpan_ge pr.1 (by omega)]; dsimp only; constructor <;> (intro h; omega)
    have hmid_nil :
        ((List.range' (p + 1) 18).filter
          (fun pos => !(r'.lineTokens next).any (fun t => (meaning next t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
            !(r'.linePriorities next).any (fun pr => decide (pr.1.start ≤ pos ∧ pos < pr.1.stop)))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro pos hpos
      obtain ⟨i, hi, hpos_eq⟩ := List.mem_range'.1 hpos
      have ht_in : t_new ∈ r'.lineTokens next := by rw [show r'.lineTokens next = _ from hr'_lt]; simp
      have hany : (r'.lineTokens next).any (fun t => (meaning next t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) = true := by
        rw [List.any_eq_true]
        refine ⟨t_new, ht_in, ?_⟩
        rw [show meaning next t_new = some (.sched d) from hmean_tnew]
        simp only [Option.isSome_some, Bool.true_and, decide_eq_true_eq, t_new]
        omega
      rw [hany]; simp
    have hbyte_vis : ∀ pos, r.checkbox.stop ≤ pos → pos < r.lineStop text →
        (!(r.lineTokens text).any (fun t => (meaning text t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop))) = true →
        next[if pos < p then pos else pos + 19]? = text[pos]? := by
      intro pos hge hlt hvis
      have hcl_byte : clearOf text edits ⟨pos, pos + 1⟩ = true := by
        simp only [clearOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
        refine ⟨⟨by omega, by omega⟩, fun ed hed => ?_⟩
        by_cases heq : ed = ⟨⟨p, p⟩, schedText d⟩
        · subst heq; dsimp only; by_cases h1 : pos < p
          · exact Or.inr ⟨by omega, by omega⟩
          · exact Or.inl (by omega)
        · obtain ⟨_, _, t, ht, _, _, hed_eq, _, hmean_t⟩ := hothers ed hed heq
          have hmt := (List.mem_filter.1 ht).1
          have htb := tokenOk_boundaries (htoks_ok t hmt)
          by_cases h1 : ed.span.stop ≤ pos
          · exact Or.inl h1
          · by_cases h2 : pos + 1 ≤ ed.span.start
            · exact Or.inr ⟨by omega, h2⟩
            · exfalso
              simp only [Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hvis
              have hnot := hvis t ht
              rw [hmean_t] at hnot
              rw [hed_eq] at h1 h2; dsimp only at h1 h2
              exact hnot ⟨by simp, by omega, by omega⟩
      have h1 := slice_splice_shiftSpan hok hcl_byte
      have h1_0 := congrArg (fun l => l[0]?) h1
      split
      · rename_i hlt_p
        rw [hshiftSpan_lt ⟨pos, pos + 1⟩ hlt_p] at h1_0
        simp only [slice, List.getElem?_take_of_lt (by omega : 0 < pos + 1 - pos),
          List.getElem?_drop, Nat.add_zero] at h1_0
        exact h1_0
      · rename_i hge_p
        rw [hshiftSpan_ge ⟨pos, pos + 1⟩ (by dsimp only; omega)] at h1_0
        simp only [slice, List.getElem?_take_of_lt (by omega : 0 < pos + 1 + 19 - (pos + 19)),
          List.getElem?_take_of_lt (by omega : 0 < pos + 1 - pos),
          List.getElem?_drop, Nat.add_zero] at h1_0
        exact h1_0
    have hpre_eq :
        ((List.range' r.checkbox.stop (p - r.checkbox.stop)).filter
          (fun pos => !(r'.lineTokens next).any (fun t => (meaning next t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
            !(r'.linePriorities next).any (fun pr => decide (pr.1.start ≤ pos ∧ pos < pr.1.stop)))).filterMap (fun pos => next[pos]?) =
        ((List.range' r.checkbox.stop (p - r.checkbox.stop)).filter
          (fun pos => !(r.lineTokens text).any (fun t => (meaning text t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
            !(r.linePriorities text).any (fun pr => decide (pr.1.start ≤ pos ∧ pos < pr.1.stop)))).filterMap (fun pos => text[pos]?) := by
      have hf : (List.range' r.checkbox.stop (p - r.checkbox.stop)).filter
          (fun pos => !(r'.lineTokens next).any (fun t => (meaning next t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
            !(r'.linePriorities next).any (fun pr => decide (pr.1.start ≤ pos ∧ pos < pr.1.stop))) =
        (List.range' r.checkbox.stop (p - r.checkbox.stop)).filter
          (fun pos => !(r.lineTokens text).any (fun t => (meaning text t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
            !(r.linePriorities text).any (fun pr => decide (pr.1.start ≤ pos ∧ pos < pr.1.stop))) := by
        refine List.filter_congr (fun pos hpos => ?_)
        rw [List.mem_range'] at hpos
        congr 1
        · congr 1
          rw [show r'.lineTokens next = _ from hr'_lt, List.any_append, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
          have htnew_f : ((meaning next t_new).isSome && decide (t_new.span.start ≤ pos ∧ pos < t_new.span.stop)) = false := by
            simp only [t_new, decide_eq_false (show ¬ (p + 1 ≤ pos ∧ pos < p + 19) by omega), Bool.and_false]
          rw [htnew_f, Bool.or_false, ← List.any_append, ← List.map_append, hpart_lt, List.any_map]
          exact list_any_congr (fun t ht => by
            dsimp only [Function.comp]
            rw [hmean_isSome t ht]
            congr 1
            exact decide_eq_decide.2 (htok_shift_in t ht pos (by omega)))
        · congr 1
          rw [show r'.linePriorities next = _ from hlp, List.any_map]
          exact list_any_congr (fun pr hpr' => by
            dsimp only [Function.comp]
            exact decide_eq_decide.2 (hpri_shift_in pr hpr' pos (by omega)))
      rw [hf]
      refine list_filterMap_congr (fun pos hpos => ?_)
      obtain ⟨hrng, hfilt⟩ := List.mem_filter.1 hpos
      rw [List.mem_range'] at hrng
      simp only [Bool.and_eq_true] at hfilt
      have hb := hbyte_vis pos (by omega) (by omega) hfilt.1
      simpa [show pos < p by omega] using hb
    have hsuf_eq :
        ((List.range' (p + 19) (r.lineStop text - p)).filter
          (fun pos => !(r'.lineTokens next).any (fun t => (meaning next t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
            !(r'.linePriorities next).any (fun pr => decide (pr.1.start ≤ pos ∧ pos < pr.1.stop)))).filterMap (fun pos => next[pos]?) =
        ((List.range' p (r.lineStop text - p)).filter
          (fun pos => !(r.lineTokens text).any (fun t => (meaning text t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
            !(r.linePriorities text).any (fun pr => decide (pr.1.start ≤ pos ∧ pos < pr.1.stop)))).filterMap (fun pos => text[pos]?) := by
      have hrng_map : List.range' (p + 19) (r.lineStop text - p) =
          (List.range' p (r.lineStop text - p)).map (· + 19) := by
        have hgen : ∀ n s, List.range' (s + 19) n = (List.range' s n).map (· + 19) := by
          intro n; induction n with
          | zero => intro _; rfl
          | succ n ih => intro s; simp only [List.range'_succ, List.map_cons, Nat.add_right_comm]; congr 1; exact ih (s + 1)
        exact hgen _ _
      rw [hrng_map, List.filter_map, List.filterMap_map]
      have hf : (List.range' p (r.lineStop text - p)).filter
          ((fun pos => !(r'.lineTokens next).any (fun t => (meaning next t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
            !(r'.linePriorities next).any (fun pr => decide (pr.1.start ≤ pos ∧ pos < pr.1.stop))) ∘ (· + 19)) =
        (List.range' p (r.lineStop text - p)).filter
          (fun pos => !(r.lineTokens text).any (fun t => (meaning text t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
            !(r.linePriorities text).any (fun pr => decide (pr.1.start ≤ pos ∧ pos < pr.1.stop))) := by
        refine List.filter_congr (fun pos hpos => ?_)
        rw [List.mem_range'] at hpos
        dsimp only [Function.comp]
        congr 1
        · congr 1
          rw [show r'.lineTokens next = _ from hr'_lt, List.any_append, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
          have htnew_f : ((meaning next t_new).isSome && decide (t_new.span.start ≤ pos + 19 ∧ pos + 19 < t_new.span.stop)) = false := by
            simp only [t_new, decide_eq_false (show ¬ (p + 1 ≤ pos + 19 ∧ pos + 19 < p + 19) by omega), Bool.and_false]
          rw [htnew_f, Bool.or_false, ← List.any_append, ← List.map_append, hpart_lt, List.any_map]
          exact list_any_congr (fun t ht => by
            dsimp only [Function.comp]
            rw [hmean_isSome t ht]
            congr 1
            exact decide_eq_decide.2 (htok_shift_ge t ht pos (by omega)))
        · congr 1
          rw [show r'.linePriorities next = _ from hlp, List.any_map]
          exact list_any_congr (fun pr hpr' => by
            dsimp only [Function.comp]
            exact decide_eq_decide.2 (hpri_shift_ge pr hpr' pos (by omega)))
      rw [hf]
      refine list_filterMap_congr (fun pos hpos => ?_)
      obtain ⟨hrng, hfilt⟩ := List.mem_filter.1 hpos
      rw [List.mem_range'] at hrng
      simp only [Bool.and_eq_true] at hfilt
      have hb := hbyte_vis pos (by omega) (by omega) hfilt.1
      simpa [show ¬ pos < p by omega] using hb
    have hp_byte : next[p]? = some 32 := by
      have h0 := congrArg (fun l => l[0]?) hslice_ins
      simp only [slice, List.getElem?_take_of_lt (by omega : 0 < p + 19 - p), List.getElem?_drop,
        Nat.add_zero, schedText, List.cons_append, List.getElem?_cons_zero] at h0
      exact h0
    rw [hsplit_next, hsplit_text, List.filter_append, List.filter_append, List.filter_cons,
      hmid_nil, List.filterMap_append, List.filterMap_append, hpre_eq, hsuf_eq,
      List.filter_append, List.filterMap_append]
    split
    · simp only [List.filterMap_cons, List.filterMap_nil, hp_byte, List.append_assoc]
      rcases hp_pos with rfl | hbtb
      · simp only [Nat.sub_self, List.range'_zero, List.filter_nil, List.filterMap_nil, List.nil_append]
        exact words_append_blank_left 32 (by decide) _
      · have hsuf_blanks : ∀ b ∈ ((List.range' p (r.lineStop text - p)).filter
            (fun pos => !(r.lineTokens text).any (fun t => (meaning text t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
              !(r.linePriorities text).any (fun pr => decide (pr.1.start ≤ pos ∧ pos < pr.1.stop)))).filterMap (fun pos => text[pos]?),
            isBlank b = true := by
          intro b hb
          obtain ⟨pos, hpos, hget⟩ := List.mem_filterMap.1 hb
          have hrng := (List.mem_filter.1 hpos).1
          rw [List.mem_range'] at hrng
          simp only [beforeTrailingBlanks, Bool.and_eq_true, List.all_eq_true] at hbtb
          have hin_sl : (slice text ⟨p, r.lineStop text⟩)[pos - p]? = some b := by
            simp only [slice, List.getElem?_take_of_lt (show pos - p < r.lineStop text - p by omega),
              List.getElem?_drop, show p + (pos - p) = pos by omega]
            exact hget
          exact hbtb.1 b (List.mem_of_getElem? hin_sl)
        have hws := words_insert_blank_end
          (((List.range' r.checkbox.stop (p - r.checkbox.stop)).filter
            (fun pos => !(r.lineTokens text).any (fun t => (meaning text t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
              !(r.linePriorities text).any (fun pr => decide (pr.1.start ≤ pos ∧ pos < pr.1.stop)))).filterMap (fun pos => text[pos]?))
          (((List.range' p (r.lineStop text - p)).filter
            (fun pos => !(r.lineTokens text).any (fun t => (meaning text t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
              !(r.linePriorities text).any (fun pr => decide (pr.1.start ≤ pos ∧ pos < pr.1.stop)))).filterMap (fun pos => text[pos]?))
          32 (by decide) hsuf_blanks
        simpa [List.append_assoc] using hws
    · simp only [List.filterMap_nil, List.append_nil]
  refine ⟨hr'_ls, ?_⟩
  unfold taskOf
  apply reflag_eq_of_fields
  · dsimp only; rw [hr'_ls, hloc]
  · simp [actedSyntax, hst]
  · dsimp only; rw [hlp, hpr]; simp only [taskOf, reflag]
    cases r.linePriorities text <;> simp
  · dsimp only; rw [hsched_eq, hsc]; rfl
  · dsimp only; rw [hdue_eq, hdu]
  · dsimp only; rw [hrep_eq, hru]; simp only [taskOf, reflag]
    cases repeatTokens text r <;> simp
  · dsimp only; rw [hinv_eq, hinv]; rfl
  · dsimp only; rw [htitle_eq, htx]; rfl

theorem cutEdit_props {text : Bytes} {t : Token} (htok : tokenOk text t = true) :
    let ed := cutEdit text t
    ed.put = [] ∧ ed.span.stop = t.span.stop ∧
    (ed.span.start = t.span.start ∨
      (ed.span.start = t.span.start - 1 ∧ 0 < t.span.start ∧
        (text[t.span.start - 1]?).any isBlank = true ∧
        (text[t.span.stop]?).all (fun b => isBlank b || isEol b) = true)) := by
  have htb := tokenOk_boundaries htok
  have hpos : 0 < t.span.start ∨ t.span.start = 0 := by omega
  unfold cutEdit
  cases hprev : text[t.span.start - 1]? with
  | none =>
    cases hnext : text[t.span.stop]? <;> simp
  | some prev =>
    cases hnext : text[t.span.stop]? with
    | none =>
      cases hbp : isBlank prev with
      | false => simp [hbp]
      | true =>
        refine ⟨by simp [hbp], by simp [hbp], Or.inr ⟨by simp [hbp], ?_, by simp [hbp], by simp⟩⟩
        by_cases hz : t.span.start = 0
        · rw [hz] at hprev; simp only [Nat.zero_sub] at hprev
          rw [hz] at htb; rw [htb.2.2.2.2.2.2.1] at hprev; cases hprev; simp [isBlank] at hbp
        · omega
    | some nxt =>
      cases hcond : (isBlank prev && (isBlank nxt || isEol nxt)) with
      | false => simp [hcond]
      | true =>
        have hcond_and : isBlank prev = true ∧ (isBlank nxt || isEol nxt) = true := by
          simpa [Bool.and_eq_true] using hcond
        have hbp : isBlank prev = true := hcond_and.1
        have hbn : (isBlank nxt || isEol nxt) = true := hcond_and.2
        refine ⟨by simp [hcond], by simp [hcond],
          Or.inr ⟨by simp [hcond], ?_, by simp [hbp], by simp [hbn]⟩⟩
        by_cases hz : t.span.start = 0
        · rw [hz] at hprev; simp only [Nat.zero_sub] at hprev
          rw [hz] at htb; rw [htb.2.2.2.2.2.2.1] at hprev; cases hprev
          simp [isBlank] at hbp
        · omega

theorem range'_filter_not_inEd (edits : List Splice) :
    ∀ (a b : Nat),
      (∀ e ∈ edits, a ≤ e.span.start ∧ e.span.start ≤ e.span.stop ∧ e.span.stop ≤ b ∧ e.put = []) →
      edits.Pairwise (fun x y => x.span.stop ≤ y.span.start) →
      ((List.range' a (b - a)).filter
        (fun pos => !edits.any (fun e => decide (e.span.start ≤ pos ∧ pos < e.span.stop)))).map
        (fun pos => pos - ((edits.filter (fun e => decide (e.span.stop ≤ pos))).map
          (fun e => e.span.stop - e.span.start)).sum) =
      List.range' a (b - a - (edits.map (fun e => e.span.stop - e.span.start)).sum) := by
  induction edits with
  | nil =>
    intro a b _ _
    simp
  | cons ed rest ih =>
    intro a b hbd hpw
    have hed := hbd ed List.mem_cons_self
    obtain ⟨hpw_ed, hpw_rest⟩ := List.pairwise_cons.1 hpw
    have hsplit : List.range' a (b - a) =
        List.range' a (ed.span.start - a) ++
        List.range' ed.span.start (ed.span.stop - ed.span.start) ++
        List.range' ed.span.stop (b - ed.span.stop) := by
      have h1 := List.range'_append (s := a) (m := ed.span.start - a) (n := (ed.span.stop - ed.span.start) + (b - ed.span.stop)) (step := 1)
      have h2 := List.range'_append (s := ed.span.start) (m := ed.span.stop - ed.span.start) (n := b - ed.span.stop) (step := 1)
      simp only [Nat.one_mul] at h1 h2
      have h3 : a + (ed.span.start - a) = ed.span.start := by omega
      have h4 : ed.span.start + (ed.span.stop - ed.span.start) = ed.span.stop := by omega
      have h5 : b - a = (ed.span.start - a) + ((ed.span.stop - ed.span.start) + (b - ed.span.stop)) := by omega
      rw [h5, ← h1, h3, ← h2, h4, ← List.append_assoc]
    have hpre_filt : (List.range' a (ed.span.start - a)).filter
        (fun pos => !(ed :: rest).any (fun e => decide (e.span.start ≤ pos ∧ pos < e.span.stop))) =
        List.range' a (ed.span.start - a) := by
      rw [List.filter_eq_self]
      intro pos hpos
      obtain ⟨i, hi, rfl⟩ := List.mem_range'.1 hpos
      simp only [Bool.not_eq_true', List.any_cons, Bool.or_eq_false_iff, decide_eq_false_iff_not,
        List.any_eq_false]
      refine ⟨by omega, fun x hx => ?_⟩
      have := hpw_ed x hx; have := (hbd x (List.mem_cons_of_mem _ hx)).2.1
      simp only [decide_eq_true_eq]; omega
    have hpre_map : (List.range' a (ed.span.start - a)).map
        (fun pos => pos - (((ed :: rest).filter (fun e => decide (e.span.stop ≤ pos))).map
          (fun e => e.span.stop - e.span.start)).sum) =
        List.range' a (ed.span.start - a) := by
      have h1 : ∀ pos ∈ List.range' a (ed.span.start - a),
          ((ed :: rest).filter (fun e => decide (e.span.stop ≤ pos))) = [] := by
        intro pos hpos
        obtain ⟨i, hi, rfl⟩ := List.mem_range'.1 hpos
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · simp; omega
        · have := hpw_ed x hx'; have := (hbd x (List.mem_cons_of_mem _ hx')).2.1; simp; omega
      have h2 : (List.range' a (ed.span.start - a)).map
          (fun pos => pos - (((ed :: rest).filter (fun e => decide (e.span.stop ≤ pos))).map
            (fun e => e.span.stop - e.span.start)).sum) =
          (List.range' a (ed.span.start - a)).map id :=
        List.map_congr_left (fun pos hpos => by rw [h1 pos hpos]; simp)
      rw [h2, List.map_id]
    have hmid_filt : (List.range' ed.span.start (ed.span.stop - ed.span.start)).filter
        (fun pos => !(ed :: rest).any (fun e => decide (e.span.start ≤ pos ∧ pos < e.span.stop))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro pos hpos h
      obtain ⟨i, hi, rfl⟩ := List.mem_range'.1 hpos
      simp only [Bool.not_eq_true', List.any_cons, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      exact h.1 ⟨by omega, by omega⟩
    have hsuf_filt : (List.range' ed.span.stop (b - ed.span.stop)).filter
        (fun pos => !(ed :: rest).any (fun e => decide (e.span.start ≤ pos ∧ pos < e.span.stop))) =
        (List.range' ed.span.stop (b - ed.span.stop)).filter
          (fun pos => !rest.any (fun e => decide (e.span.start ≤ pos ∧ pos < e.span.stop))) := by
      refine List.filter_congr (fun pos hpos => ?_)
      obtain ⟨i, hi, rfl⟩ := List.mem_range'.1 hpos
      simp only [List.any_cons, decide_eq_false (show ¬ (ed.span.start ≤ ed.span.stop + 1 * i ∧ ed.span.stop + 1 * i < ed.span.stop) by omega),
        Bool.false_or]
    have hih := ih ed.span.stop b (fun x hx => ⟨hpw_ed x hx, (hbd x (List.mem_cons_of_mem _ hx)).2⟩) hpw_rest
    have hsum_rest_le : (rest.map (fun e => e.span.stop - e.span.start)).sum ≤ b - ed.span.stop := by
      have hgen : ∀ (l : List Splice) (lo : Nat),
          (∀ e ∈ l, lo ≤ e.span.start ∧ e.span.start ≤ e.span.stop ∧ e.span.stop ≤ b) →
          l.Pairwise (fun x y => x.span.stop ≤ y.span.start) →
          (l.map (fun e => e.span.stop - e.span.start)).sum ≤ b - lo := by
        intro l
        induction l with
        | nil => intro _ _ _; simp
        | cons x xs ih' =>
          intro lo hbd' hpw'
          have hx := hbd' x List.mem_cons_self
          obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hpw'
          have hxs := ih' x.span.stop (fun y hy => ⟨h1 y hy, (hbd' y (List.mem_cons_of_mem _ hy)).2⟩) h2
          simp only [List.map_cons, List.sum_cons]; omega
      exact hgen rest ed.span.stop (fun x hx => ⟨hpw_ed x hx, (hbd x (List.mem_cons_of_mem _ hx)).2.1, (hbd x (List.mem_cons_of_mem _ hx)).2.2.1⟩) hpw_rest
    have hsuf_map :
        ((List.range' ed.span.stop (b - ed.span.stop)).filter
          (fun pos => !rest.any (fun e => decide (e.span.start ≤ pos ∧ pos < e.span.stop)))).map
          (fun pos => pos - (((ed :: rest).filter (fun e => decide (e.span.stop ≤ pos))).map
            (fun e => e.span.stop - e.span.start)).sum) =
        List.range' ed.span.start (b - ed.span.stop - (rest.map (fun e => e.span.stop - e.span.start)).sum) := by
      have hshift :
          ((List.range' ed.span.stop (b - ed.span.stop)).filter
            (fun pos => !rest.any (fun e => decide (e.span.start ≤ pos ∧ pos < e.span.stop)))).map
            (fun pos => pos - (((ed :: rest).filter (fun e => decide (e.span.stop ≤ pos))).map
              (fun e => e.span.stop - e.span.start)).sum) =
          (((List.range' ed.span.stop (b - ed.span.stop)).filter
            (fun pos => !rest.any (fun e => decide (e.span.start ≤ pos ∧ pos < e.span.stop)))).map
            (fun pos => pos - ((rest.filter (fun e => decide (e.span.stop ≤ pos))).map
              (fun e => e.span.stop - e.span.start)).sum)).map (· - (ed.span.stop - ed.span.start)) := by
        rw [List.map_map]
        refine List.map_congr_left (fun pos hpos => ?_)
        have hrng := (List.mem_filter.1 hpos).1
        obtain ⟨i, hi, rfl⟩ := List.mem_range'.1 hrng
        dsimp only [Function.comp]
        simp only [List.filter_cons, decide_eq_true (show ed.span.stop ≤ ed.span.stop + 1 * i by omega),
          ↓reduceIte, List.map_cons, List.sum_cons]
        omega
      rw [hshift, hih]
      have hmap_sub : ∀ (n s k : Nat), k ≤ s →
          (List.range' s n).map (· - k) = List.range' (s - k) n := by
        intro n; induction n with
        | zero => intro _ _ _; rfl
        | succ n ih' =>
          intro s k hks
          simp only [List.range'_succ, List.map_cons]
          congr 1; rw [ih' (s + 1) k (by omega), show s + 1 - k = s - k + 1 by omega]
      rw [hmap_sub _ ed.span.stop (ed.span.stop - ed.span.start) (by omega),
        show ed.span.stop - (ed.span.stop - ed.span.start) = ed.span.start by omega]
    rw [hsplit, List.filter_append, List.filter_append, hpre_filt, hmid_filt, List.append_nil,
      hsuf_filt, List.map_append, hpre_map, hsuf_map]
    have happ := List.range'_append (s := a) (m := ed.span.start - a)
      (n := b - ed.span.stop - (rest.map (fun e => e.span.stop - e.span.start)).sum) (step := 1)
    simp only [Nat.one_mul] at happ
    rw [show a + (ed.span.start - a) = ed.span.start by omega] at happ
    rw [happ]
    have hsum_cons : ((ed :: rest).map (fun e => e.span.stop - e.span.start)).sum =
        (ed.span.stop - ed.span.start) + (rest.map (fun e => e.span.stop - e.span.start)).sum := rfl
    rw [hsum_cons]
    congr 1
    omega

theorem words_filter_blanks_adj (l : List (UInt8 × Bool))
    (h : ∀ i b, l[i]? = some (b, false) →
      isBlank b = true ∧ (l[i + 1]?.all (fun p2 => isBlank p2.1) = true)) :
    words ((l.filter (·.2)).map (·.1)) = words (l.map (·.1)) := by
  apply words_filter_blanks l
  have haux : ∀ d i, (hi : i < l.length) → l.length - i = d → l[i].2 = false →
      isBlank l[i].1 = true ∧
      ((∀ j, (hj : j < l.length) → i < j → l[j].2 = false) ∨
       ∃ j, ∃ (hj : j < l.length), i < j ∧ l[j].2 = true ∧ isBlank l[j].1 = true ∧
         ∀ k, (hk : k < l.length) → i < k → k < j → l[k].2 = false) := by
    intro d
    induction d with
    | zero => intro i hi hd; omega
    | succ d ih =>
      intro i hi hd hf
      have hget : l[i]? = some (l[i].1, false) := by
        rw [List.getElem?_eq_getElem hi]; cases hli : l[i] with
        | mk a b => simp only [hli] at hf; subst hf; rfl
      obtain ⟨hb, hnxt⟩ := h i l[i].1 hget
      refine ⟨hb, ?_⟩
      by_cases hlt : i + 1 < l.length
      · rw [List.getElem?_eq_getElem hlt] at hnxt
        simp only [Option.all_some] at hnxt
        cases h2 : l[i + 1].2 with
        | true =>
          exact Or.inr ⟨i + 1, hlt, by omega, h2, hnxt, fun k _ hk1 hk2 => by omega⟩
        | false =>
          obtain ⟨_, hall | ⟨j, hj, hij, hjt, hjb, hjk⟩⟩ := ih (i + 1) hlt (by omega) h2
          · left; intro j hj hltj
            by_cases heq : j = i + 1
            · subst heq; exact h2
            · exact hall j hj (by omega)
          · right; refine ⟨j, hj, by omega, hjt, hjb, fun k hk hk1 hk2 => ?_⟩
            by_cases heq : k = i + 1
            · subst heq; exact h2
            · exact hjk k hk (by omega) hk2
      · left; intro j hj hltj; omega
  intro i hi hf
  exact haux (l.length - i) i hi rfl hf

theorem acted_case_cut {path : Nat} {text : Bytes} {r : TaskSyntax} {old new : Task}
    {a : Action} {cutList : List Token}
    (htok : taskOk text r = true)
    (hcut_sub : ∀ t ∈ cutList, t ∈ r.lineTokens text ∧ (meaning text t).isSome = true)
    (_hcut_pw : cutList.Pairwise (fun x y => x.span.stop ≤ y.span.start))
    (hin : insideLine text (r.lineStart text) (cutList.map (cutEdit text)) = true)
    (hok : InOrderWithin text (cutList.map (cutEdit text)))
    (hpri_cl : r.priorities.all (fun pr => clearOf text (cutList.map (cutEdit text)) pr.1) = true)
    (htok_cl : r.tokens.all (fun t =>
      (cutList.map (cutEdit text)).any (fun e => cuts e t || t.arg == e.span) ||
        (tokenSpans t).all (clearOf text (cutList.map (cutEdit text)))) = true)
    (hcb_le : ∀ ed ∈ cutList.map (cutEdit text), r.checkbox.stop ≤ ed.span.start)
    (hloc : new.loc = ⟨path, r.lineStart text⟩)
    (hst : new.status = actedStatus old r.status a)
    (hpr : new.prio = (taskOf path text r).prio)
    (hsc : new.sched =
      (((r.lineTokens text).filter (fun t => !cutList.contains t)).filterMap (fun t =>
        match meaning text t with
        | some (.sched d) => some (t, d)
        | _ => none)).head?.map (·.2))
    (hdu : new.due =
      (((r.lineTokens text).filter (fun t => !cutList.contains t)).filterMap (fun t =>
        match meaning text t with
        | some (.due d) => some (t, d)
        | _ => none)).head?.map (·.2))
    (hru : new.rule =
      (((r.lineTokens text).filter (fun t => !cutList.contains t)).filterMap (fun t =>
        match meaning text t with
        | some (.repeats rule) => some (t, rule)
        | _ => none)).head?.map (·.2))
    (hinv : new.invalid =
      (((r.lineTokens text).filter (fun t => !cutList.contains t)).filter
        (fun t => meaning text t == some .invalid)).length)
    (htx : new.text = (taskOf path text r).text) :
    let edits := cutList.map (cutEdit text)
    let next := splice text edits
    let r' := actedSyntax r old a edits
    r'.lineStart next = r.lineStart text ∧ taskOf path next r' = reflag new := by
  dsimp only
  let edits := cutList.map (cutEdit text)
  have hlok : lineOk text r = true := by
    simp only [taskOk, Bool.and_eq_true] at htok; exact htok.1.1.1
  have htoks_ok : ∀ t ∈ r.tokens, tokenOk text t = true := by
    simp only [taskOk, Bool.and_eq_true] at htok
    exact fun t ht => List.all_eq_true.1 htok.1.1.2 t ht
  have htoks_pw : r.tokens.Pairwise (fun a b => a.span.stop ≤ b.span.start) := by
    simp only [taskOk, Bool.and_eq_true, decide_eq_true_eq] at htok; exact htok.1.2
  have hpri_text : ∀ pr ∈ r.priorities, slice text pr.1 = priorityText pr.2 := by
    simp only [taskOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at htok
    exact htok.2
  have hcb := lineOk_checkbox_bytes hlok
  have hbox_in := box_inside hlok
  have hcb_le1 : ∀ ed ∈ edits, r.checkbox.start + 1 ≤ ed.span.start := fun ed hed => by
    have := hcb_le ed hed; omega
  obtain ⟨hls, hst_cb⟩ := splice_lineStop_of_cb hlok hin hok hcb_le1
  have hcb_sh : shiftSpan edits r.checkbox = r.checkbox :=
    shiftSpan_eq_self (fun ed hed => ⟨by have := hcb_le ed hed; omega, (hok.1 ed hed).1⟩)
  have hr'_ls : (actedSyntax r old a edits).lineStart (splice text edits) = r.lineStart text := by
    show lineStart (splice text edits) (shiftSpan edits r.checkbox).start = r.lineStart text
    rw [hcb_sh]; exact hls
  have hed_put : ∀ ed ∈ edits, ed.put = [] := by
    intro ed hed
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hed
    exact (cutEdit_props (htoks_ok t (List.mem_filter.1 (hcut_sub t ht).1).1)).1
  have hadd_zero : (edits.map (·.put.length)).sum = 0 := by
    have haux : ∀ l : List Splice, (∀ e ∈ l, e.put = []) → (l.map (·.put.length)).sum = 0 := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons x xs ih => intro h; simp [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    exact haux edits hed_put
  have hr'_stop : (actedSyntax r old a edits).lineStop (splice text edits) =
      r.lineStop text - (edits.map (fun e => e.span.stop - e.span.start)).sum := by
    show lineStop (splice text edits) (shiftSpan edits r.checkbox).start = _
    rw [hcb_sh, hst_cb, hadd_zero, Nat.add_zero]
  have hno_ins : edits.filterMap insertedToken = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro ed hed
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hed
    have htb := tokenOk_boundaries (htoks_ok t (List.mem_filter.1 (hcut_sub t ht).1).1)
    have hcp := cutEdit_props (htoks_ok t (List.mem_filter.1 (hcut_sub t ht).1).1)
    have hlt : (cutEdit text t).span.start < (cutEdit text t).span.stop := by
      rcases hcp.2.2 with h1 | ⟨h1, _, _, _⟩ <;> omega
    simp [insertedToken, show ¬ (cutEdit text t).span.start = (cutEdit text t).span.stop by omega]
  have hcuts_iff : ∀ t ∈ r.tokens, edits.any (fun e => cuts e t) = cutList.contains t := by
    intro t ht
    have htb := tokenOk_boundaries (htoks_ok t ht)
    cases hc : cutList.contains t with
    | true =>
      have hmem : t ∈ cutList := List.contains_iff_mem.1 hc
      rw [List.any_eq_true]
      refine ⟨cutEdit text t, List.mem_map.2 ⟨t, hmem, rfl⟩, ?_⟩
      have hcp := cutEdit_props (htoks_ok t ht)
      simp only [cuts, hcp.1, List.isEmpty_nil, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
      rcases hcp.2.2 with h1 | ⟨h1, _, _, _⟩ <;> omega
    | false =>
      have hnot : t ∉ cutList := fun h => by rw [List.contains_iff_mem.2 h] at hc; cases hc
      rw [List.any_eq_false]
      intro ed hed
      obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hed
      have hmt' := (List.mem_filter.1 (hcut_sub t' ht').1).1
      have htb' := tokenOk_boundaries (htoks_ok t' hmt')
      have hcp' := cutEdit_props (htoks_ok t' hmt')
      have hne : t ≠ t' := fun heq => hnot (heq ▸ ht')
      simp only [cuts, Bool.and_eq_true, decide_eq_true_eq, not_and]
      intro _ hle
      rcases pairwise_mem_or_mem htoks_pw ht hmt' hne with h1 | h2
      · rcases hcp'.2.2 with hs | ⟨hs, _, _, _⟩ <;> omega
      · omega
  have hkept_cl : ∀ t ∈ r.tokens, cutList.contains t = false → (tokenSpans t).all (clearOf text edits) = true := by
    intro t ht hnc
    have hcl := List.all_eq_true.1 htok_cl t ht
    simp only [Bool.or_eq_true, List.any_eq_true] at hcl
    rcases hcl with ⟨ed, hed, hbad⟩ | hgood
    · exfalso
      simp only [beq_iff_eq] at hbad
      rcases hbad with hct | harg
      · have hany : edits.any (fun e => cuts e t) = true := List.any_eq_true.2 ⟨ed, hed, hct⟩
        rw [hcuts_iff t ht, hnc] at hany; cases hany
      · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hed
        have hmt' := (List.mem_filter.1 (hcut_sub t' ht').1).1
        have htb := tokenOk_boundaries (htoks_ok t ht)
        have htb' := tokenOk_boundaries (htoks_ok t' hmt')
        have hcp' := cutEdit_props (htoks_ok t' hmt')
        have hne : t ≠ t' := fun heq => by
          have := List.contains_iff_mem.2 (heq ▸ ht'); rw [this] at hnc; cases hnc
        rcases pairwise_mem_or_mem htoks_pw ht hmt' hne with h1 | h2
        · rw [harg] at htb; omega
        · rw [harg] at htb; omega
    · exact hgood
  have hr'_toks : (actedSyntax r old a edits).tokens =
      (r.tokens.filter (fun t => !cutList.contains t)).map (shiftToken edits) := by
    have hkept : r.tokens.filter (fun t => !edits.any (fun e => cuts e t)) =
        r.tokens.filter (fun t => !cutList.contains t) :=
      List.filter_congr (fun t ht => by rw [hcuts_iff t ht])
    have hft : ∀ l : List Token, l.filter (fun _ => true) = l := fun l => List.filter_eq_self.2 (fun _ _ => rfl)
    have hff : ∀ l : List Token, l.filter (fun _ => false) = [] := fun l => List.filter_eq_nil_iff.2 (fun _ _ => by simp)
    simp only [actedSyntax, hkept, hno_ins, List.all_nil, hft, Bool.not_true, hff, List.map_nil, List.append_nil]
  have hr'_lt : (actedSyntax r old a edits).lineTokens (splice text edits) =
      ((r.lineTokens text).filter (fun t => !cutList.contains t)).map (shiftToken edits) := by
    rw [TaskSyntax.lineTokens, hr'_toks, List.filter_map]
    congr 1
    simp only [TaskSyntax.lineTokens, List.filter_filter]
    refine List.filter_congr (fun t ht => ?_)
    cases hc : cutList.contains t with
    | true => simp
    | false =>
      dsimp only [Function.comp]
      have hsp_cl := List.all_eq_true.1 (hkept_cl t ht hc) t.span (by simp [tokenSpans])
      have hh := acted_holds_clearOf (old := old) (a := a) hlok hin hok hcb_le1 (Or.inl hcb_le) hsp_cl
      simp only [Bool.not_false, Bool.true_and, Bool.and_true]
      exact hh
  have hmean_kept : ∀ t ∈ r.tokens, cutList.contains t = false →
      meaning (splice text edits) (shiftToken edits t) = meaning text t := by
    intro t ht hc
    have hcl := hkept_cl t ht hc
    have hn := slice_splice_shiftSpan hok (List.all_eq_true.1 hcl t.name (by simp [tokenSpans]))
    have ha := slice_splice_shiftSpan hok (List.all_eq_true.1 hcl t.arg (by simp [tokenSpans]))
    unfold meaning; dsimp only [shiftToken]; rw [hn, ha]
  have hlp := acted_linePriorities (old := old) (a := a) hlok hin hok hcb_le1 (Or.inl hcb_le) hpri_cl
  have hsched_eq : (schedTokens (splice text edits) (actedSyntax r old a edits)).head?.map (·.2) =
      (((r.lineTokens text).filter (fun t => !cutList.contains t)).filterMap (fun t =>
        match meaning text t with
        | some (.sched d) => some (t, d)
        | _ => none)).head?.map (·.2) := by
    simp only [schedTokens, hr'_lt, List.filterMap_map]
    have haux : ∀ l : List Token, (∀ t ∈ l, t ∈ r.tokens ∧ cutList.contains t = false) →
        l.filterMap (fun t => match meaning (splice text edits) (shiftToken edits t) with
          | some (.sched d) => some (shiftToken edits t, d)
          | _ => none) =
        (l.filterMap (fun t => match meaning text t with
          | some (.sched d) => some (t, d)
          | _ => none)).map (fun x => (shiftToken edits x.1, x.2)) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro hl
        have hx := hl x List.mem_cons_self
        have hih := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
        simp only [List.filterMap_cons, hmean_kept x hx.1 hx.2]
        cases meaning text x with
        | none => exact hih
        | some m => cases m <;> simp [hih]
    have h1 := haux ((r.lineTokens text).filter (fun t => !cutList.contains t)) (fun t ht => by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 ht
      exact ⟨(List.mem_filter.1 h1).1, by simpa using h2⟩)
    change Option.map (fun x => x.2) (List.filterMap (fun t => match meaning (splice text edits) (shiftToken edits t) with
      | some (.sched d) => some (shiftToken edits t, d)
      | _ => none) ((r.lineTokens text).filter (fun t => !cutList.contains t))).head? = _
    rw [h1]
    cases (((r.lineTokens text).filter (fun t => !cutList.contains t)).filterMap (fun t =>
        match meaning text t with
        | some (.sched d) => some (t, d)
        | _ => none)) <;> simp
  have hdue_eq : (dueTokens (splice text edits) (actedSyntax r old a edits)).head?.map (·.2) =
      (((r.lineTokens text).filter (fun t => !cutList.contains t)).filterMap (fun t =>
        match meaning text t with
        | some (.due d) => some (t, d)
        | _ => none)).head?.map (·.2) := by
    simp only [dueTokens, hr'_lt, List.filterMap_map]
    have haux : ∀ l : List Token, (∀ t ∈ l, t ∈ r.tokens ∧ cutList.contains t = false) →
        l.filterMap (fun t => match meaning (splice text edits) (shiftToken edits t) with
          | some (.due d) => some (shiftToken edits t, d)
          | _ => none) =
        (l.filterMap (fun t => match meaning text t with
          | some (.due d) => some (t, d)
          | _ => none)).map (fun x => (shiftToken edits x.1, x.2)) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro hl
        have hx := hl x List.mem_cons_self
        have hih := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
        simp only [List.filterMap_cons, hmean_kept x hx.1 hx.2]
        cases meaning text x with
        | none => exact hih
        | some m => cases m <;> simp [hih]
    have h1 := haux ((r.lineTokens text).filter (fun t => !cutList.contains t)) (fun t ht => by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 ht
      exact ⟨(List.mem_filter.1 h1).1, by simpa using h2⟩)
    change Option.map (fun x => x.2) (List.filterMap (fun t => match meaning (splice text edits) (shiftToken edits t) with
      | some (.due d) => some (shiftToken edits t, d)
      | _ => none) ((r.lineTokens text).filter (fun t => !cutList.contains t))).head? = _
    rw [h1]
    cases (((r.lineTokens text).filter (fun t => !cutList.contains t)).filterMap (fun t =>
        match meaning text t with
        | some (.due d) => some (t, d)
        | _ => none)) <;> simp
  have hrep_eq : (repeatTokens (splice text edits) (actedSyntax r old a edits)).head?.map (·.2) =
      (((r.lineTokens text).filter (fun t => !cutList.contains t)).filterMap (fun t =>
        match meaning text t with
        | some (.repeats rule) => some (t, rule)
        | _ => none)).head?.map (·.2) := by
    simp only [repeatTokens, hr'_lt, List.filterMap_map]
    have haux : ∀ l : List Token, (∀ t ∈ l, t ∈ r.tokens ∧ cutList.contains t = false) →
        l.filterMap (fun t => match meaning (splice text edits) (shiftToken edits t) with
          | some (.repeats rule) => some (shiftToken edits t, rule)
          | _ => none) =
        (l.filterMap (fun t => match meaning text t with
          | some (.repeats rule) => some (t, rule)
          | _ => none)).map (fun x => (shiftToken edits x.1, x.2)) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro hl
        have hx := hl x List.mem_cons_self
        have hih := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
        simp only [List.filterMap_cons, hmean_kept x hx.1 hx.2]
        cases meaning text x with
        | none => exact hih
        | some m => cases m <;> simp [hih]
    have h1 := haux ((r.lineTokens text).filter (fun t => !cutList.contains t)) (fun t ht => by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 ht
      exact ⟨(List.mem_filter.1 h1).1, by simpa using h2⟩)
    change Option.map (fun x => x.2) (List.filterMap (fun t => match meaning (splice text edits) (shiftToken edits t) with
      | some (.repeats rule) => some (shiftToken edits t, rule)
      | _ => none) ((r.lineTokens text).filter (fun t => !cutList.contains t))).head? = _
    rw [h1]
    cases (((r.lineTokens text).filter (fun t => !cutList.contains t)).filterMap (fun t =>
        match meaning text t with
        | some (.repeats rule) => some (t, rule)
        | _ => none)) <;> simp
  have hinv_eq : (invalidTokens (splice text edits) (actedSyntax r old a edits)).length =
      (((r.lineTokens text).filter (fun t => !cutList.contains t)).filter
        (fun t => meaning text t == some .invalid)).length := by
    simp only [invalidTokens, hr'_lt, List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr (fun t ht => ?_)
    obtain ⟨h1, h2⟩ := List.mem_filter.1 ht
    dsimp only [Function.comp]
    rw [hmean_kept t (List.mem_filter.1 h1).1 (by simpa using h2)]
  have htitle_eq : title (splice text edits) (actedSyntax r old a edits) = title text r := by
    rw [title_shows_the_visible_words (splice text edits) (actedSyntax r old a edits),
      title_shows_the_visible_words text r]
    congr 1
    let r' := actedSyntax r old a edits
    let next := splice text edits
    let rem : Nat → Nat := fun pos =>
      ((edits.filter (fun e => decide (e.span.stop ≤ pos))).map (fun e => e.span.stop - e.span.start)).sum
    let inEd : Nat → Bool := fun pos =>
      edits.any (fun e => decide (e.span.start ≤ pos ∧ pos < e.span.stop))
    have hcb_eq : r'.checkbox.stop = r.checkbox.stop := congrArg Span.stop hcb_sh
    have hst_eq : lineStop next r'.checkbox.start =
        r.lineStop text - (edits.map (fun e => e.span.stop - e.span.start)).sum := hr'_stop
    change words (((List.range' r'.checkbox.stop (lineStop next r'.checkbox.start - r'.checkbox.stop)).filter
      (fun pos => !(r'.lineTokens next).any (fun t => (meaning next t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
        !(r'.linePriorities next).any (fun pr => decide (pr.1.start ≤ pos ∧ pos < pr.1.stop)))).filterMap (fun pos => next[pos]?)) =
      words (((List.range' r.checkbox.stop (lineStop text r.checkbox.start - r.checkbox.stop)).filter
        (fun pos => !(r.lineTokens text).any (fun t => (meaning text t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
          !(r.linePriorities text).any (fun pr => decide (pr.1.start ≤ pos ∧ pos < pr.1.stop)))).filterMap (fun pos => text[pos]?))
    rw [hcb_eq, hst_eq]
    have hed_in_line : ∀ e ∈ edits, r.checkbox.stop ≤ e.span.start ∧ e.span.start ≤ e.span.stop ∧
        e.span.stop ≤ r.lineStop text ∧ e.put = [] := by
      intro e he
      have h1 := hcb_le e he
      have h2 := hok.1 e he
      have h3 := hed_put e he
      simp only [insideLine, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hin
      have h4 := hin.1.2 e he
      have hstop_eq : lineStop text (r.lineStart text) = r.lineStop text := by
        have hls_r := (line_is_the_whole_line text r.checkbox.start).1 (by omega)
        have h1' := (isLineAt_is_lineAt hls_r.1).1
        have h2' := (isLineAt_is_lineAt hls_r.1).2
        have hlen := congrArg List.length h2'
        unfold lineAt at hlen; rw [h1'] at hlen
        have hst_le : lineStop text (lineStart text r.checkbox.start) ≤ text.length := by
          unfold lineStop
          have htw := takeWhile_length_le (fun c => !isEol c) (text.drop (lineStart text r.checkbox.start))
          simp only [List.length_drop, List.length_take_of_le (by have := hls_r.2.1; omega : lineStart text r.checkbox.start ≤ text.length)] at htw ⊢; omega
        rw [slice_length text hst_le, slice_length text (show lineStop text r.checkbox.start ≤ text.length from hbox_in.2)] at hlen
        have hls_le : lineStart text r.checkbox.start ≤ r.checkbox.start := hls_r.2.1
        have hcb_le_st : r.checkbox.stop ≤ lineStop text r.checkbox.start := hbox_in.1
        have hle1 : lineStart text r.checkbox.start ≤ lineStop text (lineStart text r.checkbox.start) := by
          unfold lineStop; rw [List.length_take_of_le (by omega)]; omega
        show lineStop text (lineStart text r.checkbox.start) = lineStop text r.checkbox.start
        omega
      rw [hstop_eq] at h4
      exact ⟨h1, h2.1, h4.1.2, h3⟩
    have hrem_le : ∀ pos, rem pos ≤ pos := by
      intro pos
      have hgen : ∀ (l : List Splice),
          (∀ e ∈ l, e.span.start ≤ e.span.stop ∧ e.span.stop ≤ pos) →
          l.Pairwise (fun x y => x.span.stop ≤ y.span.start) →
          (l.map (fun e => e.span.stop - e.span.start)).sum ≤ pos := by
        intro l; induction l with
        | nil => intro _ _; simp
        | cons x xs ih =>
          intro hbd hpw
          have hx := hbd x List.mem_cons_self
          obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hpw
          have hgen2 : ∀ (l' : List Splice) (lo : Nat),
              (∀ e ∈ l', lo ≤ e.span.start ∧ e.span.start ≤ e.span.stop ∧ e.span.stop ≤ pos) →
              l'.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
              (l'.map (fun e => e.span.stop - e.span.start)).sum ≤ pos - lo := by
            intro l'; induction l' with
            | nil => intro _ _ _; simp
            | cons y ys ih' =>
              intro lo hbd' hpw'
              have hy := hbd' y List.mem_cons_self
              obtain ⟨ha, hb⟩ := List.pairwise_cons.1 hpw'
              have hys := ih' y.span.stop (fun z hz => ⟨ha z hz, (hbd' z (List.mem_cons_of_mem _ hz)).2⟩) hb
              simp only [List.map_cons, List.sum_cons]; omega
          have hxs := hgen2 xs x.span.stop (fun y hy => ⟨h1 y hy, hbd y (List.mem_cons_of_mem _ hy)⟩) h2
          simp only [List.map_cons, List.sum_cons]; omega
      exact hgen _ (fun e he => by
        obtain ⟨h1, h2⟩ := List.mem_filter.1 he
        exact ⟨(hok.1 e h1).1, of_decide_eq_true h2⟩) (hok.2.filter _)
    have hshift_span_cut : ∀ s : Span, shiftSpan edits s = ⟨s.start - rem s.start, s.stop - rem s.start⟩ := by
      intro s
      have hz : ((edits.filter (fun e => decide (e.span.stop ≤ s.start))).map (·.put.length)).sum = 0 := by
        have haux : ∀ l : List Splice, (∀ e ∈ l, e.put = []) → (l.map (·.put.length)).sum = 0 := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons x xs ih => intro h; simp [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
        exact haux _ (fun e he => hed_put e (List.mem_filter.1 he).1)
      simp [shiftSpan, rem, hz]
    have hclear_not_inEd : ∀ pos, pos < r.lineStop text → inEd pos = false →
        clearOf text edits ⟨pos, pos + 1⟩ = true := by
      intro pos hlt hni
      simp only [inEd, List.any_eq_false, decide_eq_true_eq] at hni
      simp only [clearOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
      have hst_len : r.lineStop text ≤ text.length := hbox_in.2
      refine ⟨⟨by omega, by omega⟩, fun e he => ?_⟩
      have hne := hni e he
      have := (hok.1 e he).1
      by_cases h1 : e.span.stop ≤ pos
      · exact Or.inl h1
      · exact Or.inr ⟨by omega, by omega⟩
    have hshift_in_clear : ∀ (s : Span) (pos : Nat),
        clearOf text edits s = true → inEd pos = false →
        ((shiftSpan edits s).start ≤ pos - rem pos ∧ pos - rem pos < (shiftSpan edits s).stop ↔
          s.start ≤ pos ∧ pos < s.stop) := by
      intro s pos hcl hni_orig
      rw [hshift_span_cut s]
      dsimp only
      simp only [clearOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hcl
      have hrem_s := hrem_le s.start
      have hrem_p := hrem_le pos
      have hrem_eq_in : ∀ p1, s.start ≤ p1 → p1 < s.stop → rem p1 = rem s.start := by
        intro p1 h1 h2
        show ((edits.filter (fun e => decide (e.span.stop ≤ p1))).map (fun e => e.span.stop - e.span.start)).sum =
          ((edits.filter (fun e => decide (e.span.stop ≤ s.start))).map (fun e => e.span.stop - e.span.start)).sum
        congr 2
        refine List.filter_congr (fun e he => ?_)
        rcases hcl.2 e he with hle | ⟨_, hge⟩
        · simp [show e.span.stop ≤ p1 by omega, show e.span.stop ≤ s.start by omega]
        · have := (hok.1 e he).1
          simp [show ¬ e.span.stop ≤ p1 by omega, show ¬ e.span.stop ≤ s.start by omega]
      have hrem_gt : ∀ p1, s.stop ≤ p1 → inEd p1 = false →
          rem p1 - rem s.start ≤ p1 - s.stop := by
        intro p1 hge _
        have hfilt_eq : edits.filter (fun e => decide (e.span.stop ≤ s.start)) =
            edits.filter (fun e => decide (e.span.stop ≤ s.stop)) := by
          refine List.filter_congr (fun e he => ?_)
          rcases hcl.2 e he with hle | ⟨_, hge'⟩
          · simp [show e.span.stop ≤ s.start by omega, show e.span.stop ≤ s.stop by omega]
          · have := (hok.1 e he).1
            by_cases h0 : e.span.start = e.span.stop
            · exfalso
              obtain ⟨t', ht', rfl⟩ := List.mem_map.1 he
              have htb' := tokenOk_boundaries (htoks_ok t' (List.mem_filter.1 (hcut_sub t' ht').1).1)
              have hcp' := cutEdit_props (htoks_ok t' (List.mem_filter.1 (hcut_sub t' ht').1).1)
              rcases hcp'.2.2 with hs | ⟨hs, _, _, _⟩ <;> omega
            · simp [show ¬ e.span.stop ≤ s.start by omega, show ¬ e.span.stop ≤ s.stop by omega]
        have hrem_stop : rem s.start = rem s.stop := by simp [rem, hfilt_eq]
        rw [hrem_stop]
        have hgen : ∀ (l : List Splice) (lo : Nat), lo ≤ p1 →
            (∀ e ∈ l, e.span.start ≤ e.span.stop ∧ (e.span.stop ≤ lo ∨ lo ≤ e.span.start)) →
            l.Pairwise (fun x y => x.span.stop ≤ y.span.start) →
            ((l.filter (fun e => decide (e.span.stop ≤ p1))).map (fun e => e.span.stop - e.span.start)).sum -
              ((l.filter (fun e => decide (e.span.stop ≤ lo))).map (fun e => e.span.stop - e.span.start)).sum ≤
              p1 - lo := by
          intro l; induction l with
          | nil => intro _ _ _ _; simp
          | cons x xs ih =>
            intro lo hlo_p hbd hpw
            have hx := hbd x List.mem_cons_self
            obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hpw
            by_cases hle : x.span.stop ≤ lo
            · have hle_p : x.span.stop ≤ p1 := by omega
              simp only [List.filter_cons, decide_eq_true hle, decide_eq_true hle_p, ↓reduceIte,
                List.map_cons, List.sum_cons]
              have hih := ih lo hlo_p (fun y hy => hbd y (List.mem_cons_of_mem _ hy)) h2
              omega
            · have hlo_x : lo ≤ x.span.start := by rcases hx.2 with h | h; exact absurd h hle; exact h
              have hnil_lo : xs.filter (fun e => decide (e.span.stop ≤ lo)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro y hy; have := h1 y hy; have := (hbd y (List.mem_cons_of_mem _ hy)).1; simp; omega
              by_cases hle_p : x.span.stop ≤ p1
              · simp only [List.filter_cons, decide_eq_false hle, decide_eq_true hle_p, ↓reduceIte,
                  hnil_lo, List.map_cons, List.sum_cons]
                have hxs_le : ((xs.filter (fun e => decide (e.span.stop ≤ p1))).map
                    (fun e => e.span.stop - e.span.start)).sum ≤ p1 - x.span.stop := by
                  have hxs_sub : ∀ (l' : List Splice) (lo' : Nat),
                      (∀ e ∈ l', lo' ≤ e.span.start ∧ e.span.start ≤ e.span.stop ∧ e.span.stop ≤ p1) →
                      l'.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
                      (l'.map (fun e => e.span.stop - e.span.start)).sum ≤ p1 - lo' := by
                    intro l'; induction l' with
                    | nil => intro _ _ _; simp
                    | cons z zs ihz =>
                      intro lo' hbdz hpwz
                      have hz := hbdz z List.mem_cons_self
                      obtain ⟨hz1, hz2⟩ := List.pairwise_cons.1 hpwz
                      have hzs := ihz z.span.stop (fun w hw => ⟨hz1 w hw, (hbdz w (List.mem_cons_of_mem _ hw)).2⟩) hz2
                      simp only [List.map_cons, List.sum_cons]; omega
                  exact hxs_sub _ x.span.stop (fun y hy => by
                    obtain ⟨hy1, hy2⟩ := List.mem_filter.1 hy
                    exact ⟨h1 y hy1, (hbd y (List.mem_cons_of_mem _ hy1)).1, of_decide_eq_true hy2⟩) (h2.filter _)
                simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil, Nat.sub_zero]; omega
              · simp only [List.filter_cons, decide_eq_false hle, decide_eq_false hle_p, hnil_lo]
                have hnil_p : xs.filter (fun e => decide (e.span.stop ≤ p1)) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro y hy; have := h1 y hy; have := (hbd y (List.mem_cons_of_mem _ hy)).1
                  simp only [decide_eq_true_eq]; omega
                rw [hnil_p]; simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil]; omega
        exact hgen edits s.stop hge (fun e he => ⟨(hok.1 e he).1, by
          rcases hcl.2 e he with h1 | ⟨_, h2⟩
          · exact Or.inl (by omega)
          · exact Or.inr h2⟩) hok.2
      have hrem_lt : ∀ p1, p1 < s.start → inEd p1 = false →
          rem s.start - rem p1 ≤ s.start - p1 - 1 := by
        intro p1 hlt hni1
        have hgen : ∀ (l : List Splice) (lo : Nat), lo < s.start →
            (∀ e ∈ l, e.span.start ≤ e.span.stop ∧ (e.span.stop ≤ lo ∨ lo + 1 ≤ e.span.start)) →
            l.Pairwise (fun x y => x.span.stop ≤ y.span.start) →
            ((l.filter (fun e => decide (e.span.stop ≤ s.start))).map (fun e => e.span.stop - e.span.start)).sum -
              ((l.filter (fun e => decide (e.span.stop ≤ lo))).map (fun e => e.span.stop - e.span.start)).sum ≤
              s.start - (lo + 1) := by
          intro l; induction l with
          | nil => intro _ _ _ _; simp
          | cons x xs ih =>
            intro lo hlo_lt hbd hpw
            have hx := hbd x List.mem_cons_self
            obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hpw
            by_cases hle : x.span.stop ≤ lo
            · have hle_s : x.span.stop ≤ s.start := by omega
              simp only [List.filter_cons, decide_eq_true hle, decide_eq_true hle_s, ↓reduceIte,
                List.map_cons, List.sum_cons]
              have hih := ih lo hlo_lt (fun y hy => hbd y (List.mem_cons_of_mem _ hy)) h2
              omega
            · have hlo_x : lo + 1 ≤ x.span.start := by rcases hx.2 with h | h; exact absurd h hle; exact h
              have hnil_lo : xs.filter (fun e => decide (e.span.stop ≤ lo)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro y hy; have := h1 y hy; have := (hbd y (List.mem_cons_of_mem _ hy)).1; simp; omega
              by_cases hle_s : x.span.stop ≤ s.start
              · simp only [List.filter_cons, decide_eq_false hle, decide_eq_true hle_s, ↓reduceIte,
                  hnil_lo, List.map_cons, List.sum_cons]
                have hxs_sub : ∀ (l' : List Splice) (lo' : Nat),
                    (∀ e ∈ l', lo' ≤ e.span.start ∧ e.span.start ≤ e.span.stop ∧ e.span.stop ≤ s.start) →
                    l'.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
                    (l'.map (fun e => e.span.stop - e.span.start)).sum ≤ s.start - lo' := by
                  intro l'; induction l' with
                  | nil => intro _ _ _; simp
                  | cons z zs ihz =>
                    intro lo' hbdz hpwz
                    have hz := hbdz z List.mem_cons_self
                    obtain ⟨hz1, hz2⟩ := List.pairwise_cons.1 hpwz
                    have hzs := ihz z.span.stop (fun w hw => ⟨hz1 w hw, (hbdz w (List.mem_cons_of_mem _ hw)).2⟩) hz2
                    simp only [List.map_cons, List.sum_cons]; omega
                have hxs_le := hxs_sub (xs.filter (fun e => decide (e.span.stop ≤ s.start))) x.span.stop
                  (fun y hy => by
                    obtain ⟨hy1, hy2⟩ := List.mem_filter.1 hy
                    exact ⟨h1 y hy1, (hbd y (List.mem_cons_of_mem _ hy1)).1, of_decide_eq_true hy2⟩) (h2.filter _)
                simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil, Nat.sub_zero]; omega
              · simp only [List.filter_cons, decide_eq_false hle, decide_eq_false hle_s, hnil_lo]
                have hnil_s : xs.filter (fun e => decide (e.span.stop ≤ s.start)) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro y hy; have := h1 y hy; have := (hbd y (List.mem_cons_of_mem _ hy)).1
                  simp only [decide_eq_true_eq]; omega
                rw [hnil_s]; simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil]; omega
        have hle1 := hgen edits p1 hlt (fun e he => ⟨(hok.1 e he).1, by
          simp only [inEd, List.any_eq_false, decide_eq_true_eq] at hni1
          have := hni1 e he; have := (hok.1 e he).1; omega⟩) hok.2
        omega
      constructor
      · intro ⟨h1, h2⟩
        by_cases hlt : pos < s.start
        · have := hrem_lt pos hlt hni_orig; omega
        · by_cases hge : s.stop ≤ pos
          · have := hrem_gt pos hge hni_orig; omega
          · omega
      · intro ⟨h1, h2⟩
        rw [hrem_eq_in pos h1 h2]; omega
    have hrange_eq := range'_filter_not_inEd edits r.checkbox.stop (r.lineStop text) hed_in_line hok.2
    have hlen_sub : r.lineStop text - (edits.map (fun e => e.span.stop - e.span.start)).sum - r.checkbox.stop =
        r.lineStop text - r.checkbox.stop - (edits.map (fun e => e.span.stop - e.span.start)).sum := by omega
    rw [hlen_sub, ← hrange_eq, List.filter_map, List.filterMap_map]
    have hvis_eq :
        (((List.range' r.checkbox.stop (r.lineStop text - r.checkbox.stop)).filter (fun pos => !inEd pos)).filter
          ((fun pos => !(r'.lineTokens next).any (fun t => (meaning next t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
            !(r'.linePriorities next).any (fun pr => decide (pr.1.start ≤ pos ∧ pos < pr.1.stop))) ∘ (fun pos => pos - rem pos))).filterMap
          ((fun pos => next[pos]?) ∘ (fun pos => pos - rem pos)) =
        (((List.range' r.checkbox.stop (lineStop text r.checkbox.start - r.checkbox.stop)).filter
          (fun pos => !(r.lineTokens text).any (fun t => (meaning text t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
            !(r.linePriorities text).any (fun pr => decide (pr.1.start ≤ pos ∧ pos < pr.1.stop)))).filter (fun pos => !inEd pos)).filterMap
          (fun pos => text[pos]?) := by
      have hf :
          ((List.range' r.checkbox.stop (r.lineStop text - r.checkbox.stop)).filter (fun pos => !inEd pos)).filter
            ((fun pos => !(r'.lineTokens next).any (fun t => (meaning next t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
              !(r'.linePriorities next).any (fun pr => decide (pr.1.start ≤ pos ∧ pos < pr.1.stop))) ∘ (fun pos => pos - rem pos)) =
          ((List.range' r.checkbox.stop (lineStop text r.checkbox.start - r.checkbox.stop)).filter
            (fun pos => !(r.lineTokens text).any (fun t => (meaning text t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
              !(r.linePriorities text).any (fun pr => decide (pr.1.start ≤ pos ∧ pos < pr.1.stop)))).filter (fun pos => !inEd pos) := by
        rw [List.filter_filter, List.filter_filter]
        refine List.filter_congr (fun pos hpos => ?_)
        cases hni : inEd pos with
        | true => simp
        | false =>
          dsimp only [Function.comp]
          simp only [Bool.not_false, Bool.true_and, Bool.and_true]
          congr 1
          · congr 1
            rw [show r'.lineTokens next = _ from hr'_lt, List.any_map]
            have hcut_out : ∀ t ∈ r.lineTokens text, cutList.contains t = true →
                decide (t.span.start ≤ pos ∧ pos < t.span.stop) = false := by
              intro t ht hct
              have hmem : t ∈ cutList := List.contains_iff_mem.1 hct
              have hcp := cutEdit_props (htoks_ok t (List.mem_filter.1 ht).1)
              simp only [inEd, List.any_eq_false, decide_eq_true_eq] at hni
              have hne := hni (cutEdit text t) (List.mem_map.2 ⟨t, hmem, rfl⟩)
              apply decide_eq_false
              intro ⟨h1, h2⟩
              rcases hcp.2.2 with hs | ⟨hs, _, _, _⟩ <;> exact hne ⟨by omega, by omega⟩
            have hfilt_any : ((r.lineTokens text).filter (fun t => !cutList.contains t)).any
                (fun t => (meaning text t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) =
              (r.lineTokens text).any
                (fun t => (meaning text t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) := by
              apply Bool.eq_iff_iff.2
              simp only [List.any_eq_true, List.mem_filter, Bool.not_eq_true']
              constructor
              · rintro ⟨t, ⟨ht, _⟩, hp⟩; exact ⟨t, ht, hp⟩
              · rintro ⟨t, ht, hp⟩
                refine ⟨t, ⟨ht, ?_⟩, hp⟩
                cases hc : cutList.contains t with
                | false => rfl
                | true => rw [hcut_out t ht hc, Bool.and_false] at hp; cases hp
            rw [← hfilt_any]
            exact list_any_congr (fun t ht => by
              obtain ⟨h1, h2⟩ := List.mem_filter.1 ht
              have hnc : cutList.contains t = false := by simpa using h2
              dsimp only [Function.comp]
              rw [hmean_kept t (List.mem_filter.1 h1).1 hnc]
              congr 1
              have hsp_cl := List.all_eq_true.1 (hkept_cl t (List.mem_filter.1 h1).1 hnc) t.span (by simp [tokenSpans])
              exact decide_eq_decide.2 (hshift_in_clear t.span pos hsp_cl hni))
          · congr 1
            rw [show r'.linePriorities next = _ from hlp, List.any_map]
            exact list_any_congr (fun pr hpr' => by
              dsimp only [Function.comp]
              have hcl := List.all_eq_true.1 hpri_cl pr (List.mem_filter.1 hpr').1
              exact decide_eq_decide.2 (hshift_in_clear pr.1 pos hcl hni))
      rw [hf]
      refine list_filterMap_congr (fun pos hpos => ?_)
      obtain ⟨h1, hni⟩ := List.mem_filter.1 hpos
      have hrng := (List.mem_filter.1 h1).1
      obtain ⟨i, hi, rfl⟩ := List.mem_range'.1 hrng
      have hni' : inEd (r.checkbox.stop + 1 * i) = false := by simpa using hni
      have hi' : i < r.lineStop text - r.checkbox.stop := hi
      have hcl := hclear_not_inEd (r.checkbox.stop + 1 * i) (by omega) hni'
      have hs := slice_splice_shiftSpan hok hcl
      rw [hshift_span_cut ⟨r.checkbox.stop + 1 * i, r.checkbox.stop + 1 * i + 1⟩] at hs
      have h0 := congrArg (fun l => l[0]?) hs
      have hrl := hrem_le (r.checkbox.stop + 1 * i)
      dsimp only [Function.comp, slice] at h0 ⊢
      simp only [List.getElem?_take_of_lt (by omega : 0 < r.checkbox.stop + 1 * i + 1 - rem (r.checkbox.stop + 1 * i) - (r.checkbox.stop + 1 * i - rem (r.checkbox.stop + 1 * i))),
        List.getElem?_take_of_lt (by omega : 0 < r.checkbox.stop + 1 * i + 1 - (r.checkbox.stop + 1 * i)),
        List.getElem?_drop, Nat.add_zero] at h0
      exact h0
    rw [hvis_eq]
    let visPos := (List.range' r.checkbox.stop (lineStop text r.checkbox.start - r.checkbox.stop)).filter
      (fun pos => !(r.lineTokens text).any (fun t => (meaning text t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
        !(r.linePriorities text).any (fun pr => decide (pr.1.start ≤ pos ∧ pos < pr.1.stop)))
    let pairs : List (UInt8 × Bool) := visPos.filterMap (fun pos => (text[pos]?).map (fun b => (b, !inEd pos)))
    have hpairs_all : pairs.map (·.1) = visPos.filterMap (fun pos => text[pos]?) := by
      have haux : ∀ l : List Nat,
          (l.filterMap (fun pos => (text[pos]?).map (fun b => (b, !inEd pos)))).map (·.1) =
          l.filterMap (fun pos => text[pos]?) := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filterMap_cons]
          cases text[x]? <;> simp [ih]
      exact haux visPos
    have hpairs_kept : (pairs.filter (·.2)).map (·.1) = (visPos.filter (fun pos => !inEd pos)).filterMap (fun pos => text[pos]?) := by
      have haux : ∀ l : List Nat,
          ((l.filterMap (fun pos => (text[pos]?).map (fun b => (b, !inEd pos)))).filter (·.2)).map (·.1) =
          (l.filter (fun pos => !inEd pos)).filterMap (fun pos => text[pos]?) := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filterMap_cons, List.filter_cons]
          cases hx : text[x]? with
          | none =>
            cases hi : inEd x <;> simp [hx, ih]
          | some b =>
            cases hi : inEd x <;> simp [hx, ih]
      exact haux visPos
    rw [← hpairs_all, ← hpairs_kept]
    apply words_filter_blanks_adj pairs
    have hvis_lt : ∀ pos ∈ visPos, pos < text.length := by
      intro pos hpos
      have hrng := (List.mem_filter.1 hpos).1
      obtain ⟨i, hi, rfl⟩ := List.mem_range'.1 hrng
      have hi' : i < r.lineStop text - r.checkbox.stop := hi
      have := hbox_in.2; omega
    intro i b hget
    have hget_vis : ∃ pos, visPos[i]? = some pos ∧ text[pos]? = some b ∧ inEd pos = true := by
      have haux : ∀ (l : List Nat) (j : Nat), (∀ p ∈ l, p < text.length) →
          (l.filterMap (fun pos => (text[pos]?).map (fun b' => (b', !inEd pos))))[j]? = some (b, false) →
          ∃ pos, l[j]? = some pos ∧ text[pos]? = some b ∧ inEd pos = true := by
        intro l; induction l with
        | nil => intro j _ h; simp at h
        | cons x xs ih =>
          intro j hl h
          have hlt := hl x List.mem_cons_self
          have hsome : text[x]? = some (text[x]'hlt) := List.getElem?_eq_getElem hlt
          simp only [List.filterMap_cons, hsome, Option.map_some] at h
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
            exact ⟨x, rfl, by rw [hsome, h.1], by simpa using h.2⟩
          | succ j' =>
            simp only [List.getElem?_cons_succ] at h ⊢
            exact ih j' (fun p hp => hl p (List.mem_cons_of_mem _ hp)) h
      exact haux visPos i hvis_lt hget
    obtain ⟨pos, hpos_i, htext_pos, hin_pos⟩ := hget_vis
    have hpos_mem : pos ∈ visPos := List.mem_of_getElem? hpos_i
    have hpos_vis := (List.mem_filter.1 hpos_mem).2
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true,
      decide_eq_true_eq] at hpos_vis
    simp only [inEd, List.any_eq_true, decide_eq_true_eq] at hin_pos
    obtain ⟨ed, hed, hpos_in_ed⟩ := hin_pos
    obtain ⟨t, ht_cut, rfl⟩ := List.mem_map.1 hed
    have ht_lt := (hcut_sub t ht_cut).1
    have ht_ms := (hcut_sub t ht_cut).2
    have hcp := cutEdit_props (htoks_ok t (List.mem_filter.1 ht_lt).1)
    have hnot_in_t : ¬ (t.span.start ≤ pos ∧ pos < t.span.stop) := fun hin_t =>
      hpos_vis.1 t ht_lt ⟨ht_ms, hin_t⟩
    have hpos_eq : pos = t.span.start - 1 ∧
        (text[t.span.start - 1]?).any isBlank = true ∧
        (text[t.span.stop]?).all (fun c => isBlank c || isEol c) = true := by
      rcases hcp.2.2 with hs | ⟨hs, _, h1, h2⟩
      · exact absurd ⟨by omega, by omega⟩ hnot_in_t
      · exact ⟨by omega, h1, h2⟩
    have hb_blank : isBlank b = true := by
      have h1 := hpos_eq.2.1; rw [← hpos_eq.1, htext_pos] at h1; simpa using h1
    refine ⟨hb_blank, ?_⟩
    cases hnext_p : pairs[i + 1]? with
    | none => simp
    | some p2 =>
      have hget_next : ∃ pos2, visPos[i + 1]? = some pos2 ∧ text[pos2]? = some p2.1 := by
        have haux : ∀ (l : List Nat) (j : Nat), (∀ p ∈ l, p < text.length) →
            (l.filterMap (fun pos => (text[pos]?).map (fun b' => (b', !inEd pos))))[j]? = some p2 →
            ∃ pos2, l[j]? = some pos2 ∧ text[pos2]? = some p2.1 := by
          intro l; induction l with
          | nil => intro j _ h; simp at h
          | cons x xs ih =>
            intro j hl h
            have hlt := hl x List.mem_cons_self
            have hsome : text[x]? = some (text[x]'hlt) := List.getElem?_eq_getElem hlt
            simp only [List.filterMap_cons, hsome, Option.map_some] at h
            cases j with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at h
              exact ⟨x, rfl, by rw [hsome, ← h]⟩
            | succ j' =>
              simp only [List.getElem?_cons_succ] at h ⊢
              exact ih j' (fun p hp => hl p (List.mem_cons_of_mem _ hp)) h
        exact haux visPos (i + 1) hvis_lt hnext_p
      obtain ⟨pos2, hpos2_i, htext_pos2⟩ := hget_next
      have hvis_strict : visPos.Pairwise (· < ·) := by
        have hrng_pw : (List.range' r.checkbox.stop (lineStop text r.checkbox.start - r.checkbox.stop)).Pairwise (· < ·) := by
          have hgen : ∀ n s, (List.range' s n).Pairwise (· < ·) := by
            intro n; induction n with
            | zero => intro _; exact List.Pairwise.nil
            | succ n ih =>
              intro s
              simp only [List.range'_succ, List.pairwise_cons]
              refine ⟨fun x hx => ?_, ih (s + 1)⟩
              obtain ⟨k, _, rfl⟩ := List.mem_range'.1 hx; omega
          exact hgen _ _
        exact hrng_pw.filter _
      have hpos_lt_pos2 : pos < pos2 := by
        have haux : ∀ (l : List Nat) (j : Nat) (a b : Nat), l.Pairwise (· < ·) →
            l[j]? = some a → l[j + 1]? = some b → a < b := by
          intro l; induction l with
          | nil => intro j _ _ _ h; simp at h
          | cons x xs ih =>
            intro j a b hpw ha hb
            obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hpw
            cases j with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
              simp only [List.getElem?_cons_succ] at hb
              subst ha; exact h1 b (List.mem_of_getElem? hb)
            | succ j' =>
              simp only [List.getElem?_cons_succ] at ha hb
              exact ih j' a b h2 ha hb
        exact haux visPos i pos pos2 hvis_strict hpos_i hpos2_i
      have hpos2_mem : pos2 ∈ visPos := List.mem_of_getElem? hpos2_i
      have hpos2_vis := (List.mem_filter.1 hpos2_mem).2
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true,
        decide_eq_true_eq] at hpos2_vis
      have hpos2_ge : t.span.stop ≤ pos2 := by
        by_cases hge : t.span.stop ≤ pos2
        · exact hge
        · exfalso
          exact hpos2_vis.1 t ht_lt ⟨ht_ms, by omega, by omega⟩
      have htstop_in : t.span.stop < lineStop text r.checkbox.start := by
        have hrng2 := (List.mem_filter.1 hpos2_mem).1
        obtain ⟨k, hk, rfl⟩ := List.mem_range'.1 hrng2
        omega
      have htstop_vis : t.span.stop ∈ visPos := by
        have hht_t := (List.mem_filter.1 ht_lt).2
        simp only [TaskSyntax.holds, Bool.and_eq_true, decide_eq_true_eq] at hht_t
        have htb_t := tokenOk_boundaries (htoks_ok t (List.mem_filter.1 ht_lt).1)
        apply List.mem_filter.2
        refine ⟨List.mem_range'.2 ⟨t.span.stop - r.checkbox.stop, by omega, by omega⟩, ?_⟩
        have hnot_eol : ∀ c, text[t.span.stop]? = some c → isBlank c = true := by
          intro c hc
          have h1 := hpos_eq.2.2; rw [hc] at h1
          simp only [Option.all_some, Bool.or_eq_true] at h1
          rcases h1 with hb | heol
          · exact hb
          · exfalso
            have hls_r := (line_is_the_whole_line text r.checkbox.start).1 (by omega)
            have hno_eol := hls_r.1.2.2.1
            have h_in_line : (lineAt text r.checkbox.start)[t.span.stop - lineStart text r.checkbox.start]? = some c := by
              have hls_le : lineStart text r.checkbox.start ≤ r.checkbox.stop := by
                have := hls_r.2.1; omega
              have ht_ge : r.checkbox.stop ≤ t.span.stop := by
                have := (List.mem_filter.1 ht_lt).2
                simp only [TaskSyntax.holds, Bool.and_eq_true, decide_eq_true_eq] at this
                have := tokenOk_boundaries (htoks_ok t (List.mem_filter.1 ht_lt).1); omega
              simp only [lineAt, slice, List.getElem?_take_of_lt (show t.span.stop - lineStart text r.checkbox.start < lineStop text r.checkbox.start - lineStart text r.checkbox.start by omega),
                List.getElem?_drop, show lineStart text r.checkbox.start + (t.span.stop - lineStart text r.checkbox.start) = t.span.stop by omega]
              exact hc
            have hmem_l : c ∈ lineAt text r.checkbox.start := List.mem_of_getElem? h_in_line
            have hne_eol := List.all_eq_true.1 hno_eol c hmem_l
            rw [heol] at hne_eol; cases hne_eol
        have htstop_lt_text : t.span.stop < text.length := by
          have : lineStop text r.checkbox.start ≤ text.length := hbox_in.2; omega
        have hc_blank : isBlank (text[t.span.stop]'htstop_lt_text) = true :=
          hnot_eol _ (List.getElem?_eq_getElem htstop_lt_text)
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true,
          decide_eq_true_eq]
        refine ⟨fun t2 ht2 ⟨_, h2a, h2b⟩ => ?_, fun pr hpr' ⟨h2a, h2b⟩ => ?_⟩
        · have hmt2 := (List.mem_filter.1 ht2).1
          have hmt := (List.mem_filter.1 ht_lt).1
          have hne2 : t2 ≠ t := fun heq => by subst heq; omega
          rcases pairwise_mem_or_mem htoks_pw hmt2 hmt hne2 with hlt2 | hgt2
          · omega
          · have hst2 : t2.span.start = t.span.stop := by omega
            have h64 : text[t.span.stop]? = some 64 := by
              rw [← hst2]; exact (tokenOk_boundaries (htoks_ok t2 hmt2)).2.2.2.2.2.2.1
            rw [List.getElem?_eq_getElem htstop_lt_text] at h64
            have h64' : text[t.span.stop]'htstop_lt_text = 64 := Option.some.inj h64
            rw [h64'] at hc_blank; simp [isBlank] at hc_blank
        · have hpr_eq := hpri_text pr (List.mem_filter.1 hpr').1
          have hpr_c : (slice text pr.1)[t.span.stop - pr.1.start]? = some (text[t.span.stop]'htstop_lt_text) := by
            simp only [slice, List.getElem?_take_of_lt (show t.span.stop - pr.1.start < pr.1.stop - pr.1.start by omega),
              List.getElem?_drop, show pr.1.start + (t.span.stop - pr.1.start) = t.span.stop by omega,
              List.getElem?_eq_getElem htstop_lt_text]
          rw [hpr_eq] at hpr_c
          have hmem_pr : (text[t.span.stop]'htstop_lt_text) ∈ priorityText pr.2 := List.mem_of_getElem? hpr_c
          cases hpr2 : pr.2 with
          | none_ => rw [hpr2] at hmem_pr; simp [priorityText] at hmem_pr
          | high => rw [hpr2] at hmem_pr; simp only [priorityText, List.mem_cons, List.not_mem_nil, or_false] at hmem_pr; rcases hmem_pr with h | h | h | h | h <;> rw [h] at hc_blank <;> simp [isBlank] at hc_blank
          | med => rw [hpr2] at hmem_pr; simp only [priorityText, List.mem_cons, List.not_mem_nil, or_false] at hmem_pr; rcases hmem_pr with h | h | h | h <;> rw [h] at hc_blank <;> simp [isBlank] at hc_blank
          | low => rw [hpr2] at hmem_pr; simp only [priorityText, List.mem_cons, List.not_mem_nil, or_false] at hmem_pr; rcases hmem_pr with h | h | h | h <;> rw [h] at hc_blank <;> simp [isBlank] at hc_blank
      have hpos2_eq : pos2 = t.span.stop := by
        have haux : ∀ (l : List Nat) (j : Nat) (a b c : Nat), l.Pairwise (· < ·) →
            l[j]? = some a → l[j + 1]? = some b → c ∈ l → a < c → b ≤ c := by
          intro l; induction l with
          | nil => intro j _ _ _ _ h; simp at h
          | cons x xs ih =>
            intro j a b c hpw ha hb hc hac
            obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hpw
            cases j with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
              simp only [List.getElem?_cons_succ] at hb
              subst ha
              simp only [List.mem_cons] at hc
              rcases hc with rfl | hc'
              · omega
              · cases xs with
                | nil => simp at hb
                | cons y ys =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
                  subst hb
                  simp only [List.mem_cons] at hc'
                  rcases hc' with rfl | hc''
                  · exact Nat.le_refl _
                  · exact Nat.le_of_lt ((List.pairwise_cons.1 h2).1 c hc'')
            | succ j' =>
              simp only [List.getElem?_cons_succ] at ha hb
              simp only [List.mem_cons] at hc
              rcases hc with rfl | hc'
              · have := h1 a (List.mem_of_getElem? ha); omega
              · exact ih j' a b c h2 ha hb hc' hac
        have hle := haux visPos i pos pos2 t.span.stop hvis_strict hpos_i hpos2_i htstop_vis (by
          have := tokenOk_boundaries (htoks_ok t (List.mem_filter.1 ht_lt).1); omega)
        omega
      subst hpos2_eq
      have h1 := hpos_eq.2.2; rw [htext_pos2] at h1
      simp only [Option.all_some, Bool.or_eq_true] at h1
      rcases h1 with hb | heol
      · simpa using hb
      · exfalso
        have hls_r := (line_is_the_whole_line text r.checkbox.start).1 (by omega)
        have hno_eol := hls_r.1.2.2.1
        have h_in_line : (lineAt text r.checkbox.start)[t.span.stop - lineStart text r.checkbox.start]? = some p2.1 := by
          have hls_le : lineStart text r.checkbox.start ≤ r.checkbox.stop := by have := hls_r.2.1; omega
          have ht_ge : r.checkbox.stop ≤ t.span.stop := by
            have := (List.mem_filter.1 ht_lt).2
            simp only [TaskSyntax.holds, Bool.and_eq_true, decide_eq_true_eq] at this
            have := tokenOk_boundaries (htoks_ok t (List.mem_filter.1 ht_lt).1); omega
          simp only [lineAt, slice, List.getElem?_take_of_lt (show t.span.stop - lineStart text r.checkbox.start < lineStop text r.checkbox.start - lineStart text r.checkbox.start by omega),
            List.getElem?_drop, show lineStart text r.checkbox.start + (t.span.stop - lineStart text r.checkbox.start) = t.span.stop by omega]
          exact htext_pos2
        have hne_eol := List.all_eq_true.1 hno_eol p2.1 (List.mem_of_getElem? h_in_line)
        rw [heol] at hne_eol; cases hne_eol
  refine ⟨hr'_ls, ?_⟩
  unfold taskOf
  apply reflag_eq_of_fields
  · dsimp only; rw [hr'_ls, hloc]
  · simp [actedSyntax, hst]
  · dsimp only; rw [hlp, hpr]; simp only [taskOf, reflag]
    cases r.linePriorities text <;> simp
  · dsimp only; rw [hsched_eq, hsc]
  · dsimp only; rw [hdue_eq, hdu]
  · dsimp only; rw [hrep_eq, hru]
  · dsimp only; rw [hinv_eq, hinv]
  · dsimp only; rw [htitle_eq, htx]; rfl

end AnthologyWriteback
