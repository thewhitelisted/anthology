import AnthologyWriteback.RunProofs

namespace AnthologyWriteback

open Anthology AnthologyAgenda
open AnthologyParse (Span)

theorem undo_verdict_is_exact_proof : UndoVerdictIsExact run := by
  intro parse path file rc
  have hrun := run_carries_out_the_request parse path file
  let text := bodyOf file
  let entries := entriesOf parse path text
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro hv
      cases hutf : isUtf8 file with
      | false => rfl
      | true =>
        have hundo := hrun.2.2 hutf rc
        cases hp : rc.place text with
        | none => rw [hundo.1 hp] at hv; cases hv
        | some at_ =>
          have hat := hundo.2 at_ hp
          cases hf : (entriesOf parse path (bodyOf file)).filter (fun e => e.offset == at_) with
          | nil => rw [hat.1 (by simp [hf])] at hv; cases hv
          | cons e rest =>
            cases rest with
            | cons e2 rest2 => rw [hat.1 (by simp [hf])] at hv; cases hv
            | nil =>
              have hw := hat.2 e hf
              let edits := rc.back.map (slide rc.offset at_)
              cases hs : insideLine text e.offset edits &&
                  faithful parse path text e { rc.task with loc := e.task.loc } edits with
              | false =>
                rw [hw.2 (fun z hz => by rw [List.mem_singleton.1 hz]; exact hs)] at hv; cases hv
              | true =>
                rw [hw.1 [] edits [] rfl (fun _ h => nomatch h) hs] at hv; cases hv
    · intro hutf
      rw [hrun.1 hutf (.undo rc)]
  · constructor
    · intro hv
      cases hutf : isUtf8 file with
      | false => rw [hrun.1 hutf _] at hv; cases hv
      | true =>
        refine ⟨rfl, ?_⟩
        have hundo := hrun.2.2 hutf rc
        cases hp : rc.place text with
        | none =>
          rw [(place_eq_none_iff_spots rc text).1 hp]
          intro _ h; cases h
        | some at_ =>
          rw [(place_eq_some_iff_spots rc text at_).1 hp]
          intro x hx
          rw [List.mem_singleton.1 hx]
          rw [List.countP_eq_length_filter]
          have hat := hundo.2 at_ hp
          cases hf : entries.filter (fun e => e.offset == at_) with
          | nil => simp
          | cons e rest =>
            cases rest with
            | cons e2 rest2 => simp
            | nil =>
              have hw := hat.2 e hf
              let edits := rc.back.map (slide rc.offset at_)
              cases hs : insideLine text e.offset edits &&
                  faithful parse path text e { rc.task with loc := e.task.loc } edits with
              | false =>
                rw [hw.2 (fun z hz => by rw [List.mem_singleton.1 hz]; exact hs)] at hv; cases hv
              | true =>
                rw [hw.1 [] edits [] rfl (fun _ h => nomatch h) hs] at hv; cases hv
    · rintro ⟨hutf, hall⟩
      have hundo := hrun.2.2 hutf rc
      cases hp : rc.place text with
      | none => rw [hundo.1 hp]
      | some at_ =>
        have hspots := (place_eq_some_iff_spots rc text at_).1 hp
        have hne := hall at_ (by rw [hspots]; simp)
        rw [List.countP_eq_length_filter] at hne
        rw [(hundo.2 at_ hp).1 hne]
  · intro hv
    cases hutf : isUtf8 file with
    | false => rw [hrun.1 hutf _] at hv; cases hv
    | true =>
      have hundo := hrun.2.2 hutf rc
      cases hp : rc.place text with
      | none => rw [hundo.1 hp] at hv; cases hv
      | some at_ =>
        have hat := hundo.2 at_ hp
        cases hf : (entriesOf parse path (bodyOf file)).filter (fun e => e.offset == at_) with
        | nil => rw [hat.1 (by simp [hf])] at hv; cases hv
        | cons e rest =>
          cases rest with
          | cons e2 rest2 => rw [hat.1 (by simp [hf])] at hv; cases hv
          | nil =>
            have hw := hat.2 e hf
            let edits := rc.back.map (slide rc.offset at_)
            cases hs : insideLine text e.offset edits &&
                faithful parse path text e { rc.task with loc := e.task.loc } edits with
            | false => rw [hw.2 (fun z hz => by rw [List.mem_singleton.1 hz]; exact hs)] at hv; cases hv
            | true => rw [hw.1 [] edits [] rfl (fun _ h => nomatch h) hs] at hv; cases hv
  · intro why hv
    cases hutf : isUtf8 file with
    | false => rw [hrun.1 hutf _] at hv; cases hv
    | true =>
      have hundo := hrun.2.2 hutf rc
      cases hp : rc.place text with
      | none => rw [hundo.1 hp] at hv; cases hv
      | some at_ =>
        have hat := hundo.2 at_ hp
        cases hf : (entriesOf parse path (bodyOf file)).filter (fun e => e.offset == at_) with
        | nil => rw [hat.1 (by simp [hf])] at hv; cases hv
        | cons e rest =>
          cases rest with
          | cons e2 rest2 => rw [hat.1 (by simp [hf])] at hv; cases hv
          | nil =>
            have hw := hat.2 e hf
            let edits := rc.back.map (slide rc.offset at_)
            cases hs : insideLine text e.offset edits &&
                faithful parse path text e { rc.task with loc := e.task.loc } edits with
            | false => rw [hw.2 (fun z hz => by rw [List.mem_singleton.1 hz]; exact hs)] at hv; cases hv
            | true => rw [hw.1 [] edits [] rfl (fun _ h => nomatch h) hs] at hv; cases hv
  · constructor
    · intro hv
      cases hutf : isUtf8 file with
      | false => rw [hrun.1 hutf _] at hv; cases hv
      | true =>
        refine ⟨rfl, ?_⟩
        have hundo := hrun.2.2 hutf rc
        cases hp : rc.place text with
        | none => rw [hundo.1 hp] at hv; cases hv
        | some at_ =>
          have hat := hundo.2 at_ hp
          cases hf : (entriesOf parse path (bodyOf file)).filter (fun e => e.offset == at_) with
          | nil => rw [hat.1 (by simp [hf])] at hv; cases hv
          | cons e rest =>
            cases rest with
            | cons e2 rest2 => rw [hat.1 (by simp [hf])] at hv; cases hv
            | nil =>
              have hmem : e ∈ (entriesOf parse path (bodyOf file)).filter (fun o => o.offset == at_) := by rw [hf]; simp
              obtain ⟨he, hoff_b⟩ := List.mem_filter.1 hmem
              have hoff : e.offset = at_ := beq_iff_eq.1 hoff_b
              subst hoff
              have hw := hat.2 e hf
              let edits := rc.back.map (slide rc.offset e.offset)
              cases hs : insideLine text e.offset edits &&
                  faithful parse path text e { rc.task with loc := e.task.loc } edits with
              | true =>
                rw [hw.1 [] edits [] rfl (fun _ h => nomatch h) hs] at hv; cases hv
              | false =>
                refine ⟨e, he, ?_, (place_eq_some_iff_spots rc text e.offset).1 hp, hs⟩
                simp only [AloneOnItsLine, List.countP_eq_length_filter]
                rw [hf]; rfl
    · rintro ⟨hutf, e, he, halone, hspots, hbad⟩
      have hp := (place_eq_some_iff_spots rc text e.offset).2 hspots
      have hlen : (entries.filter (fun o => o.offset == e.offset)).length = 1 := by
        rw [← List.countP_eq_length_filter]; exact halone
      have hmem : e ∈ entries.filter (fun o => o.offset == e.offset) :=
        List.mem_filter.2 ⟨he, beq_self_eq_true _⟩
      have hf : entries.filter (fun o => o.offset == e.offset) = [e] := by
        cases h : entries.filter (fun o => o.offset == e.offset) with
        | nil => simp [h] at hlen
        | cons x rest =>
          cases rest with
          | cons _ _ => simp [h] at hlen
          | nil =>
            rw [h, List.mem_singleton] at hmem
            rw [hmem]
      have hw := ((hrun.2.2 hutf rc).2 e.offset hp).2 e hf
      rw [hw.2 (fun z hz => by rw [List.mem_singleton.1 hz]; exact hbad)]

theorem slide_self (off : Nat) (s : Splice) : slide off off s = s := by
  cases s with
  | mk sp put =>
    cases sp with
    | mk a b => simp [slide]

theorem invert_inside_aux (text : Bytes) (offset stop : Nat) (edits : List Splice) :
    ∀ (lo added removed : Nat),
      offset + 1 + removed ≤ lo →
      (∀ e ∈ edits, lo ≤ e.span.start ∧ e.span.start ≤ e.span.stop ∧
        e.span.stop ≤ stop ∧ NoLineEnding e.put) →
      edits.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
      (∀ c ∈ slice text ⟨offset + 1, stop⟩, !isEol c = true) →
      stop ≤ text.length →
      let inv := invert text added removed edits
      (∀ e ∈ inv, offset < e.span.start ∧ e.span.start ≤ e.span.stop ∧
        e.span.stop ≤ stop + added + (edits.map (·.put.length)).sum -
          (removed + (edits.map (fun x => x.span.stop - x.span.start)).sum) ∧
        e.put.all (fun b => !isEol b) = true) ∧
      inv.Pairwise (fun a b => a.span.stop ≤ b.span.start) ∧
      (∀ e ∈ inv, lo + added - removed ≤ e.span.start) := by
  induction edits with
  | nil =>
    intro lo added removed _ _ _ _ _
    simp [invert]
  | cons s rest ih =>
    intro lo added removed hlo hwithin hpw hclean hstople
    rw [List.pairwise_cons] at hpw
    obtain ⟨hs1, hs2, hs3, hs4⟩ := hwithin s List.mem_cons_self
    have hrest_within : ∀ e ∈ rest, s.span.stop ≤ e.span.start ∧ e.span.start ≤ e.span.stop ∧
        e.span.stop ≤ stop ∧ NoLineEnding e.put :=
      fun e he => ⟨hpw.1 e he, (hwithin e (List.mem_cons_of_mem _ he)).2⟩
    have ih_res := ih s.span.stop (added + s.put.length) (removed + (s.span.stop - s.span.start))
      (by omega) hrest_within hpw.2 hclean hstople
    obtain ⟨hinv_in, hinv_pw, hinv_ge⟩ := ih_res
    have hsum_rem : (rest.map (fun x => x.span.stop - x.span.start)).sum ≤ stop - s.span.stop := by
      have : ∀ (l : List Splice) (lo' : Nat),
          (∀ e ∈ l, lo' ≤ e.span.start ∧ e.span.start ≤ e.span.stop ∧ e.span.stop ≤ stop) →
          l.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
          (l.map (fun x => x.span.stop - x.span.start)).sum ≤ stop - lo' := by
        intro l
        induction l with
        | nil => intro lo' _ _; simp
        | cons x xs ihx =>
          intro lo' hl hpl
          rw [List.pairwise_cons] at hpl
          have hx := hl x List.mem_cons_self
          have hxs := ihx x.span.stop (fun e he => ⟨hpl.1 e he, (hl e (List.mem_cons_of_mem _ he)).2⟩) hpl.2
          simp only [List.map_cons, List.sum_cons]
          omega
      exact this rest s.span.stop (fun e he => ⟨(hrest_within e he).1, (hrest_within e he).2.1, (hrest_within e he).2.2.1⟩) hpw.2
    have hs_clean : (slice text s.span).all (fun b => !isEol b) = true := by
      rw [List.all_eq_true]
      intro c hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have hstop_le : s.span.stop ≤ text.length := by omega
      rw [slice_length text hstop_le] at hi
      change i < s.span.stop - s.span.start at hi
      have hbyte := slice_reads_the_bytes_of_the_span text s.span i
      rw [ite_eq_left (by omega), List.getElem?_eq_getElem (by rw [slice_length text hstop_le]; exact hi)] at hbyte
      have hbyte2 := slice_reads_the_bytes_of_the_span text ⟨offset + 1, stop⟩ (s.span.start - (offset + 1) + i)
      simp only at hbyte2
      rw [ite_eq_left (by omega), show offset + 1 + (s.span.start - (offset + 1) + i) = s.span.start + i by omega] at hbyte2
      rw [← hbyte2] at hbyte
      exact hclean _ (List.mem_of_getElem? hbyte.symm)
    have hstop_s : s.span.start + added - removed + s.put.length ≤
        stop + added + ((s :: rest).map (·.put.length)).sum -
          (removed + ((s :: rest).map (fun x => x.span.stop - x.span.start)).sum) := by
      simp only [List.map_cons, List.sum_cons]
      omega
    have hnext_ge : ∀ e ∈ invert text (added + s.put.length) (removed + (s.span.stop - s.span.start)) rest,
        s.span.start + added - removed + s.put.length ≤ e.span.start := by
      intro e he
      have := hinv_ge e he
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      simp only [invert, List.mem_cons] at he
      rcases he with rfl | hrest
      · exact ⟨by show offset < s.span.start + added - removed; omega,
          by show s.span.start + added - removed ≤ s.span.start + added - removed + s.put.length; omega,
          hstop_s, hs_clean⟩
      · have h1 := hinv_in e hrest
        simp only [List.map_cons, List.sum_cons] at h1 ⊢
        refine ⟨h1.1, h1.2.1, ?_, h1.2.2.2⟩
        have h2 := h1.2.2.1
        omega
    · simp only [invert, List.pairwise_cons]
      exact ⟨hnext_ge, hinv_pw⟩
    · intro e he
      simp only [invert, List.mem_cons] at he
      rcases he with rfl | hrest
      · show lo + added - removed ≤ s.span.start + added - removed
        omega
      · have := hnext_ge e hrest
        omega

theorem invert_insideLine {text line : Bytes} {offset : Nat} {edits : List Splice}
    (hline : IsLineAt text offset line) (hin : insideLine text offset edits = true) :
    insideLine (splice text edits) offset (invert text 0 0 edits) = true := by
  obtain ⟨hne, hwithin, hpw⟩ := (insideLine_stays_inside_the_line text offset edits).1.1 hin
  have hstop_eq : lineStop text offset = offset + line.length := by
    have h1 := isLineAt_is_lineAt hline
    rw [← lineStop_eq text offset, h1.1, h1.2]
  have hends := isLineAt_end_le hline
  have hclean : ∀ c ∈ slice text ⟨offset + 1, lineStop text offset⟩, !isEol c = true := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    rw [slice_length text (by omega)] at hi
    have hbyte := slice_reads_the_bytes_of_the_span text ⟨offset + 1, lineStop text offset⟩ i
    simp only at hbyte
    rw [ite_eq_left (by omega), List.getElem?_eq_getElem (by rw [slice_length text (by omega)]; exact hi)] at hbyte
    have hline_byte : text[offset + 1 + i]? = line[1 + i]? := by
      conv => lhs; rw [hline.2.1]
      have hlen : (text.take offset).length = offset := by rw [List.length_take, Nat.min_eq_left hline.1]
      rw [List.append_assoc, List.getElem?_append_right (by omega), hlen,
        List.getElem?_append_left (by omega)]
      congr 1; omega
    rw [hline_byte] at hbyte
    exact List.all_eq_true.1 hline.2.2.1 _ (List.mem_of_getElem? hbyte.symm)
  have hinv := invert_inside_aux text offset (lineStop text offset) edits (offset + 1) 0 0 (by omega)
    (fun e he => by have := hwithin e he; exact ⟨by omega, this.2⟩) hpw hclean (by omega)
  have hnext_stop : lineStop (splice text edits) offset =
      lineStop text offset + (edits.map (·.put.length)).sum -
        (edits.map (fun x => x.span.stop - x.span.start)).sum := by
    obtain ⟨first, hfirst⟩ := Option.isSome_iff_exists.1 (List.isSome_head?.2 hne)
    obtain ⟨last, hlast⟩ : ∃ last, edits.getLast? = some last :=
      ⟨edits.getLast hne, List.getLast?_eq_some_getLast hne⟩
    have hfits : InOrderWithin text edits := ⟨fun z hz => by have := hwithin z hz; omega, hpw⟩
    obtain ⟨hstart, hold, between, hblen, hsp⟩ := hull_covers_every_edit text first last edits hfits hfirst hlast
    have htot := congrArg List.length hsp
    simp only [List.length_append, List.length_take, List.length_drop] at htot
    have hf_in := hwithin first (List.mem_of_mem_head? hfirst)
    have hl_in := hwithin last (List.mem_of_mem_getLast? hlast)
    have hmin : min first.span.start text.length = first.span.start := Nat.min_eq_left (by omega)
    rw [hmin] at htot
    obtain ⟨tail, hno_eol, hsp2⟩ := (insideLine_stays_inside_the_line text offset edits).2 hin
    have htot2 := congrArg List.length hsp2
    simp only [List.length_append, List.length_take, List.length_drop] at htot2
    have hmin2 : min (offset + 1) text.length = offset + 1 := Nat.min_eq_left (by omega)
    rw [hmin2] at htot2
    have hno_eol_tail : tail.all (fun b => !isEol b) = true := (noLineEnding_iff tail).2 hno_eol
    have hpos : 0 < line.length := by omega
    cases hlc : line with
    | nil => simp [hlc] at hpos
    | cons c0 lrest =>
      have hc0 : (!isEol c0) = true := by
        have h1 := hline.2.2.1; rw [hlc] at h1; simp only [List.all_cons, Bool.and_eq_true] at h1; exact h1.1
      have htake1 : text.take (offset + 1) = text.take offset ++ [c0] := by
        conv => lhs; rw [hline.2.1, hlc]
        have hlen : (text.take offset).length = offset := by rw [List.length_take, Nat.min_eq_left hline.1]
        rw [List.append_assoc, List.take_append, hlen, List.take_of_length_le (by omega),
          show offset + 1 - offset = 1 by omega]; simp
      have hsp3 : splice text edits = text.take offset ++ (c0 :: tail) ++ text.drop (lineStop text offset) := by
        rw [hsp2, htake1]; simp [List.append_assoc]
      have htw : ((c0 :: tail) ++ text.drop (lineStop text offset)).takeWhile (fun b => !isEol b) = c0 :: tail := by
        rw [List.takeWhile_append_of_pos (fun c hc => by
          rcases List.mem_cons.1 hc with rfl | hrest
          · exact hc0
          · exact List.all_eq_true.1 hno_eol_tail c hrest)]
        cases hd : text.drop (lineStop text offset) with
        | nil => simp
        | cons c rest =>
          have hnext := hline.2.2.2.1
          rw [← hstop_eq, hd] at hnext
          simp at hnext
          simp [hnext]
      have hdrop_sp : (splice text edits).drop offset = (c0 :: tail) ++ text.drop (lineStop text offset) := by
        rw [hsp3, List.append_assoc, List.drop_left' (by rw [List.length_take, Nat.min_eq_left hline.1])]
      have htake_sp : ((splice text edits).take offset).length = offset := by
        rw [List.length_take, Nat.min_eq_left (by omega)]
      have hls : lineStop (splice text edits) offset = offset + 1 + tail.length := by
        unfold lineStop
        rw [htake_sp, hdrop_sp, htw, List.length_cons]
        omega
      have hrem_sum : (edits.map (fun x => x.span.stop - x.span.start)).sum ≤ last.span.stop - first.span.start := by
        cases edits with
        | nil => exact absurd rfl hne
        | cons s0 rest0 =>
          cases hfirst
          obtain ⟨_, _, _, hle⟩ := spliceFrom_hull text rest0 first 0 hfits
          have hlast_eq : (rest0.getLast?).getD first = last := by
            rw [List.getLast?_cons] at hlast; exact Option.some.inj hlast
          rw [hlast_eq] at hle
          omega
      have hblen_eq : (hull edits).newLen = last.span.stop - first.span.start -
          (edits.map (fun x => x.span.stop - x.span.start)).sum + (edits.map (·.put.length)).sum := by
        cases edits with
        | nil => exact absurd rfl hne
        | cons s0 rest0 =>
          cases hfirst
          have hlast_eq : (rest0.getLast?).getD first = last := by
            rw [List.getLast?_cons] at hlast; exact Option.some.inj hlast
          simp [hull, hlast_eq]
      omega
  have hinv_ne : !(invert text 0 0 edits).isEmpty = true := by
    cases edits with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  simp only [insideLine, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨hinv_ne, List.all_eq_true.2 (fun e he => ?_)⟩, hinv.2.1⟩
  have h1 := hinv.1 e he
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨h1.1, h1.2.1⟩, ?_⟩, h1.2.2.2⟩
  rw [hnext_stop]
  have := h1.2.2.1
  omega

theorem undo_restores_the_file_proof : UndoRestoresTheFile run := by
  intro parse path file s today a x hw
  obtain ⟨hutf, _, e, he, _, edits, htarg, hin, hfaith, hfile, hx, _, new0, hnew0, rfl, _, _⟩ :=
    run_written_facts hw
  have hsurv := everything_else_survives_proof parse path file (.act s today a) x hw
  obtain ⟨e', he', htarg', hutf_wrote, hafter, hmarks_wrote, hlen_wrote, hzip_wrote⟩ := hsurv
  have he_eq : e' = e := stored_task_is_unique htarg' htarg
  subst e'
  simp only [faithful, Bool.and_eq_true, decide_eq_true_eq] at hfaith
  obtain ⟨⟨⟨⟨hutf_next, hbom⟩, htext_eq⟩, hmarks_eq⟩, hmap⟩ := hfaith
  have hbody_wrote : bodyOf (run parse path file (.act s today a)).file = splice (bodyOf file) edits := by
    rw [hfile]
    exact bodyOf_bom_append hbom
  have hrc : x.receipt = ⟨splice (bodyOf file) edits, e.offset, e.task, invert (bodyOf file) 0 0 edits⟩ := by
    rw [hx]
  have hline_e := entry_line he
  have hfits : InOrderWithin (bodyOf file) edits := by
    obtain ⟨_, hwithin, hpw⟩ := (insideLine_stays_inside_the_line (bodyOf file) e.offset edits).1.1 hin
    have hstop : lineStop (bodyOf file) e.offset = e.offset + e.line.length := by
      have h1 := isLineAt_is_lineAt hline_e
      rw [← lineStop_eq (bodyOf file) e.offset, h1.1, h1.2]
    have hends := isLineAt_end_le hline_e
    exact ⟨fun z hz => by have := hwithin z hz; omega, hpw⟩
  have hback_splice : splice (splice (bodyOf file) edits) (invert (bodyOf file) 0 0 edits) = bodyOf file :=
    (invert_puts_back (bodyOf file) edits hfits).1
  have hline_wrote : IsLineAt (splice (bodyOf file) edits) e.offset (lineAt (splice (bodyOf file) edits) e.offset) := by
    have honly := onlyLineChanges_of_insideLine hline_e hin
    obtain ⟨tail, hno_eol, hsp⟩ := (insideLine_stays_inside_the_line (bodyOf file) e.offset edits).2 hin
    obtain ⟨hne, hwithin, _⟩ := (insideLine_stays_inside_the_line (bodyOf file) e.offset edits).1.1 hin
    obtain ⟨ed0, hed0⟩ := List.exists_mem_of_ne_nil edits hne
    have hstop : lineStop (bodyOf file) e.offset = e.offset + e.line.length := by
      have h1 := isLineAt_is_lineAt hline_e
      rw [← lineStop_eq (bodyOf file) e.offset, h1.1, h1.2]
    have hpos : 0 < e.line.length := by have := hwithin ed0 hed0; omega
    cases hlc : e.line with
    | nil => simp [hlc] at hpos
    | cons c0 lrest =>
      have hc0 : (!isEol c0) = true := by
        have h1 := hline_e.2.2.1; rw [hlc] at h1; simp only [List.all_cons, Bool.and_eq_true] at h1; exact h1.1
      have htake1 : (bodyOf file).take (e.offset + 1) = (bodyOf file).take e.offset ++ [c0] := by
        conv => lhs; rw [hline_e.2.1, hlc]
        have hlen : ((bodyOf file).take e.offset).length = e.offset := by
          rw [List.length_take, Nat.min_eq_left hline_e.1]
        rw [List.append_assoc, List.take_append, hlen, List.take_of_length_le (by omega),
          show e.offset + 1 - e.offset = 1 by omega]; simp
      have hsp' : splice (bodyOf file) edits =
          (bodyOf file).take e.offset ++ (c0 :: tail) ++ (bodyOf file).drop (e.offset + (c0 :: lrest).length) := by
        rw [hsp, hstop, hlc, htake1]; simp [List.append_assoc]
      have hno_eol_all : (c0 :: tail).all (fun b => !isEol b) = true := by
        simp [hc0, (noLineEnding_iff tail).2 hno_eol]
      have hl_at : IsLineAt (splice (bodyOf file) edits) e.offset (c0 :: tail) := by
        have hlen_t : ((bodyOf file).take e.offset).length = e.offset := by
          rw [List.length_take, Nat.min_eq_left hline_e.1]
        have htake_sp : (splice (bodyOf file) edits).take e.offset = (bodyOf file).take e.offset := by
          rw [hsp', List.append_assoc, List.take_left' hlen_t]
        have hdrop_sp : (splice (bodyOf file) edits).drop (e.offset + (c0 :: tail).length) =
            (bodyOf file).drop (e.offset + (c0 :: lrest).length) := by
          rw [hsp', List.drop_left' (by simp [hlen_t])]
        refine ⟨by rw [hsp']; simp [hlen_t], by rw [htake_sp, hdrop_sp]; exact hsp',
          hno_eol_all, by rw [hdrop_sp, ← hlc]; exact hline_e.2.2.2.1, by rw [htake_sp]; exact hline_e.2.2.2.2⟩
      rw [(isLineAt_is_lineAt hl_at).2]
      exact hl_at
  have hplace : x.receipt.place (splice (bodyOf file) edits) = some e.offset := by
    rw [place_eq_some_iff_spots]
    refine filter_one List.nodup_range (List.mem_range.2 (by have := hline_wrote.1; omega)) (fun y _ => ?_)
    rw [decide_eq_true_iff]
    have hst : StillThere x.receipt (splice (bodyOf file) edits) e.offset := by
      rw [hrc]
      exact ⟨hline_wrote, rfl, Or.inl rfl⟩
    exact ⟨fun hy => stillThere_unique hy hst, fun hy => hy ▸ hst⟩
  have he_alone_before : (entriesOf parse path (bodyOf file)).countP (fun o => o.offset == e.offset) = 1 := by
    have hsub : ∀ o ∈ entriesOf parse path (bodyOf file),
        (o.offset == e.offset) = true → decide (Candidate file s o) = true := by
      intro o ho hbe
      have hoff : o.offset = e.offset := beq_iff_eq.1 hbe
      have hline_o : o.line = e.line := by
        have h1 := isLineAt_is_lineAt (entry_line ho)
        have h2 := isLineAt_is_lineAt hline_e
        rw [← h1.2, hoff, h2.2]
      exact decide_eq_true ⟨hline_o.trans htarg.2.1.1, fun hs => hoff.trans (htarg.2.1.2 hs)⟩
    have hle1 : (entriesOf parse path (bodyOf file)).countP (fun o => o.offset == e.offset) ≤
        (entriesOf parse path (bodyOf file)).countP (fun o => decide (Candidate file s o)) := by
      have : ∀ (l : List Entry) (p q : Entry → Bool), (∀ x ∈ l, p x = true → q x = true) →
          l.countP p ≤ l.countP q := by
        intro l p q hpq
        induction l with
        | nil => simp
        | cons a as ih =>
          have hih := ih (fun x hx => hpq x (List.mem_cons_of_mem _ hx))
          cases hpa : p a with
          | false =>
            simp only [List.countP_cons, hpa, Bool.false_eq_true, ite_false]
            cases q a <;> simp <;> omega
          | true =>
            have hqa := hpq a List.mem_cons_self hpa
            simp only [List.countP_cons, hpa, hqa, ite_true]
            omega
      exact this _ _ _ hsub
    have hge1 : 1 ≤ (entriesOf parse path (bodyOf file)).countP (fun o => o.offset == e.offset) := by
      have hmem : e ∈ (entriesOf parse path (bodyOf file)).filter (fun o => o.offset == e.offset) :=
        List.mem_filter.2 ⟨he, beq_self_eq_true _⟩
      rw [List.countP_eq_length_filter]
      exact List.length_pos_of_mem hmem
    have hcand1 := htarg.2.2.1
    omega
  have hnext_len_ge : (splice (bodyOf file) edits).length + e.line.length ≥ (bodyOf file).length := by
    obtain ⟨tail, _, hsp⟩ := (insideLine_stays_inside_the_line (bodyOf file) e.offset edits).2 hin
    have hstop : lineStop (bodyOf file) e.offset = e.offset + e.line.length := by
      have h1 := isLineAt_is_lineAt hline_e
      rw [← lineStop_eq (bodyOf file) e.offset, h1.1, h1.2]
    have hends := isLineAt_end_le hline_e
    have hlen := congrArg List.length hsp
    simp only [hstop, List.length_append, List.length_take, List.length_drop] at hlen
    omega
  have hfilter_after : ∃ y, (entriesOf parse path (splice (bodyOf file) edits)).filter (fun o => o.offset == e.offset) = [y] ∧
      y.toFacts = ⟨reflag new0, lineAt (splice (bodyOf file) edits) e.offset⟩ ∧ y.offset = e.offset := by
    have hmem_map : ⟨reflag new0, lineAt (splice (bodyOf file) edits) e.offset⟩ ∈
        (entriesOf parse path (splice (bodyOf file) edits)).map (·.toFacts) := by
      rw [hmap]
      exact List.mem_map.2 ⟨e, he, by simp⟩
    obtain ⟨y, hy, hyf⟩ := List.mem_map.1 hmem_map
    have hyoff : y.offset = e.offset := by
      have h1 := congrArg Facts.offset hyf
      have hloc := AnthologyAgenda.applyAction_keeps_loc (acted hnew0)
      simpa [Facts.offset, reflag, hloc] using h1
    have hcount_after : (entriesOf parse path (splice (bodyOf file) edits)).countP (fun o => o.offset == e.offset) = 1 := by
      have hc1 : (entriesOf parse path (splice (bodyOf file) edits)).countP (fun o => o.offset == e.offset) =
          ((entriesOf parse path (splice (bodyOf file) edits)).map (·.toFacts)).countP (fun f => f.offset == e.offset) := by
        rw [List.countP_map]; rfl
      rw [hc1, hmap, List.countP_map]
      have hcongr : ∀ z ∈ entriesOf parse path (bodyOf file),
          ((if z.offset = e.offset then { task := reflag new0, line := lineAt (splice (bodyOf file) edits) e.offset }
            else carried e.offset (bodyOf file).length (splice (bodyOf file) edits).length z.toFacts).offset == e.offset) =
          (z.offset == e.offset) := by
        intro z hz
        by_cases hze : z.offset = e.offset
        · rw [ite_eq_left hze]
          have hloc := AnthologyAgenda.applyAction_keeps_loc (acted hnew0)
          have hl : ({ task := reflag new0, line := lineAt (splice (bodyOf file) edits) e.offset } : Facts).offset = e.offset := by
            show new0.loc.offset = e.task.loc.offset; rw [hloc]
          rw [hl, hze, beq_self_eq_true]
        · rw [ite_eq_right hze]
          have hne_z : (z.offset == e.offset) = false := beq_false_of_ne hze
          rw [hne_z]
          unfold carried
          by_cases hlt : z.offset < e.offset
          · rw [ite_eq_left hlt]; exact hne_z
          · rw [ite_eq_right hlt]
            have hbey := next_line_starts_later hline_e (entry_line hz) (by omega)
            exact beq_false_of_ne (by show z.offset + (splice (bodyOf file) edits).length - (bodyOf file).length ≠ e.offset; omega)
      have hsame_p : ∀ (l : List Entry) (p q : Entry → Bool), (∀ z ∈ l, p z = q z) →
          l.countP p = l.countP q := by
        intro l p q hpq
        induction l with
        | nil => rfl
        | cons a as ih =>
          simp only [List.countP_cons, hpq a List.mem_cons_self, ih (fun z hz => hpq z (List.mem_cons_of_mem _ hz))]
      have hcomp := hsame_p (entriesOf parse path (bodyOf file))
        (fun x => ((if x.offset = e.offset then { task := reflag new0, line := lineAt (splice (bodyOf file) edits) e.offset }
          else carried e.offset (bodyOf file).length (splice (bodyOf file) edits).length x.toFacts).offset == e.offset))
        (fun o => o.offset == e.offset) hcongr
      exact hcomp.trans he_alone_before
    have hlen1 : ((entriesOf parse path (splice (bodyOf file) edits)).filter (fun o => o.offset == e.offset)).length = 1 := by
      rw [← List.countP_eq_length_filter]; exact hcount_after
    have hymem : y ∈ (entriesOf parse path (splice (bodyOf file) edits)).filter (fun o => o.offset == e.offset) :=
      List.mem_filter.2 ⟨hy, beq_iff_eq.2 hyoff⟩
    cases hf : (entriesOf parse path (splice (bodyOf file) edits)).filter (fun o => o.offset == e.offset) with
    | nil => simp [hf] at hlen1
    | cons y' rest =>
      cases rest with
      | cons _ _ => simp [hf] at hlen1
      | nil =>
        rw [hf, List.mem_singleton] at hymem
        subst hymem
        exact ⟨y, rfl, hyf, hyoff⟩
  obtain ⟨y, hy_filter, hy_facts, hy_off⟩ := hfilter_after
  have hin_back : insideLine (splice (bodyOf file) edits) e.offset (invert (bodyOf file) 0 0 edits) = true :=
    invert_insideLine hline_e hin
  have hslide_id : (invert (bodyOf file) 0 0 edits).map (slide e.offset e.offset) = invert (bodyOf file) 0 0 edits := by
    rw [List.map_congr_left (fun s _ => slide_self e.offset s), List.map_id']
  have hutf_body : isUtf8 (bodyOf file) = true := by
    by_cases hpre : bom.isPrefixOf file = true
    · obtain ⟨t, rfl⟩ := List.isPrefixOf_iff_prefix.1 hpre
      have hbd : bodyOf (bom ++ t) = t := by simp [bodyOf, bomOf, hpre]
      rw [hbd]
      obtain ⟨chars, hchars⟩ := (utf8_is_encoded_text _).1 hutf
      cases chars with
      | nil => simp [bom] at hchars
      | cons c rest =>
        simp only [List.flatMap_cons] at hchars
        have hc : String.utf8EncodeChar c = bom := by
          unfold String.utf8EncodeChar at hchars ⊢
          dsimp only at hchars ⊢
          have hv : c.val.toNat < 0x110000 := by
            rcases c.valid with h | ⟨_, h⟩
            · have : c.val.toNat < 0xd800 := h; omega
            · exact h
          by_cases h1 : c.val.toNat ≤ 0x7f
          · rw [ite_eq_left h1] at hchars
            simp only [bom, List.cons_append, List.nil_append, List.cons.injEq] at hchars
            have hb := congrArg UInt8.toNat hchars.1
            change 239 = c.val.toNat % 256 at hb; omega
          · rw [ite_eq_right h1] at hchars
            by_cases h2 : c.val.toNat ≤ 0x7ff
            · rw [ite_eq_left h2] at hchars
              simp only [bom, List.cons_append, List.nil_append, List.cons.injEq] at hchars
              have hb := congrArg UInt8.toNat hchars.1
              change 239 = (c.val.toNat / 64 % 32 + 192) % 256 at hb; omega
            · rw [ite_eq_right h2] at hchars
              by_cases h3 : c.val.toNat ≤ 0xffff
              · rw [ite_eq_left h3] at hchars
                rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
                simp only [bom, List.cons_append, List.nil_append, List.cons.injEq] at hchars ⊢
                exact ⟨hchars.1.symm, hchars.2.1.symm, hchars.2.2.1.symm, trivial⟩
              · rw [ite_eq_right h3] at hchars
                simp only [bom, List.cons_append, List.nil_append, List.cons.injEq] at hchars
                have hb := congrArg UInt8.toNat hchars.1
                change 239 = (c.val.toNat / 262144 % 8 + 240) % 256 at hb; omega
        rw [hc] at hchars
        exact (utf8_is_encoded_text t).2 ⟨rest, List.append_cancel_left hchars⟩
    · have hbd : bodyOf file = file := by simp [bodyOf, bomOf, hpre]
      rwa [hbd]
  have hyloc : y.task.loc = e.task.loc := by
    have h1 := congrArg (fun f : Facts => f.task.loc) hy_facts
    have hloc := AnthologyAgenda.applyAction_keeps_loc (acted hnew0)
    simpa [reflag, hloc] using h1
  have htask_eq : ({ x.receipt.task with loc := y.task.loc } : Task) = e.task := by
    rw [hrc, hyloc]
  have hfaith_back : faithful parse path (splice (bodyOf file) edits) y { x.receipt.task with loc := y.task.loc }
      (invert (bodyOf file) 0 0 edits) = true := by
    rw [htask_eq]
    simp only [faithful, hback_splice, hutf_body, hbom.symm, hmarks_eq.symm, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨trivial, ?_⟩, trivial⟩, ?_⟩
    · have h1 := congrArg (fun f : Facts => f.task.text) hy_facts
      simpa [htext_eq] using h1.symm
    · have hmap_inv : (entriesOf parse path (bodyOf file)).map (·.toFacts) =
          ((entriesOf parse path (splice (bodyOf file) edits)).map (·.toFacts)).map (fun f =>
            if f.offset = y.offset then ⟨e.task, lineAt (bodyOf file) y.offset⟩
            else carried y.offset (splice (bodyOf file) edits).length (bodyOf file).length f) := by
        rw [hmap, List.map_map, Function.comp_def]
        symm
        refine List.map_congr_left (fun z hz => ?_)
        by_cases hze : z.offset = e.offset
        · rw [ite_eq_left hze]
          have hloc := AnthologyAgenda.applyAction_keeps_loc (acted hnew0)
          have hcond : ({ task := reflag new0, line := lineAt (splice (bodyOf file) edits) e.offset } : Facts).offset =
              y.offset := by
            show new0.loc.offset = y.offset; rw [hloc, hy_off]; rfl
          rw [ite_eq_left hcond, hy_off]
          have hze_eq : z = e :=
            only_one he_alone_before hz (beq_iff_eq.2 hze) he (beq_self_eq_true _)
          subst hze_eq
          have hl := (isLineAt_is_lineAt hline_e).2
          rw [hl]
        · rw [ite_eq_right hze]
          unfold carried
          by_cases hlt : z.offset < e.offset
          · rw [ite_eq_left hlt]
            have hne_y : z.toFacts.offset ≠ y.offset := by rw [hy_off]; exact hze
            rw [ite_eq_right hne_y, ite_eq_left (by rw [hy_off]; exact hlt)]
          · rw [ite_eq_right hlt]
            have hbey := next_line_starts_later hline_e (entry_line hz) (by omega)
            have hgt : y.offset < z.offset + (splice (bodyOf file) edits).length - (bodyOf file).length := by
              rw [hy_off]; omega
            have hne_y : z.offset + (splice (bodyOf file) edits).length - (bodyOf file).length ≠ y.offset := by omega
            have hnot_lt : ¬ z.offset + (splice (bodyOf file) edits).length - (bodyOf file).length < y.offset := by omega
            have hcond1 : ({ z.toFacts with task := { z.task with
                loc := ⟨z.task.loc.path, z.offset + (splice (bodyOf file) edits).length - (bodyOf file).length⟩ } } : Facts).offset ≠ y.offset := hne_y
            have hcond2 : ¬ ({ z.toFacts with task := { z.task with
                loc := ⟨z.task.loc.path, z.offset + (splice (bodyOf file) edits).length - (bodyOf file).length⟩ } } : Facts).offset < y.offset := hnot_lt
            rw [ite_eq_right hcond1, ite_eq_right hcond2]
            have hback_off : z.offset + (splice (bodyOf file) edits).length - (bodyOf file).length +
                (bodyOf file).length - (splice (bodyOf file) edits).length = z.offset := by omega
            cases z with
            | mk zf zsrc =>
              cases zf with
              | mk zt zl =>
                cases zt with
                | mk zloc zst zpr zsc zd zr zi zp ztx =>
                  cases zloc with
                  | mk zpath zoff =>
                    simp only [Facts.offset] at hback_off ⊢
                    congr 3
      rw [hmap_inv, List.map_map]
      rfl
  have hrun_back := run_carries_out_the_request parse path (run parse path file (.act s today a)).file
  have hundo_res := ((hrun_back.2.2 hutf_wrote x.receipt).2 e.offset (by rwa [hbody_wrote])).2 y (by rwa [hbody_wrote])
  have hback_eq := hundo_res.1 [] (x.receipt.back.map (slide x.receipt.offset e.offset)) [] rfl
    (fun _ h => nomatch h) (by
      rw [hbody_wrote, hrc]
      simp only [hslide_id, hy_off, Bool.and_eq_true]
      exact ⟨hin_back, by rwa [hrc] at hfaith_back⟩)
  have hbom_wrote : bomOf (run parse path file (.act s today a)).file = bomOf file := by
    rw [hfile]
    by_cases hpre : bom.isPrefixOf file = true
    · have hbf : bomOf file = bom := by simp [bomOf, hpre]
      rw [hbf]
      have hpre' : bom.isPrefixOf (bom ++ splice (bodyOf file) edits) = true := by simp [bom, List.isPrefixOf]
      simp [bomOf, hpre']
    · have hbf : bomOf file = [] := by simp [bomOf, hpre]
      have hbd : bodyOf file = file := by simp [bodyOf, hbf]
      rw [hbf, List.nil_append, hbom, hbd, hbf]
  refine ⟨by rw [hback_eq]; rfl, ?_, by rw [hbody_wrote, hrc], e, he, htarg, by rw [hrc], by rw [hrc]⟩
  rw [hback_eq, hbom_wrote, hbody_wrote, hrc]
  simp only [hslide_id, hback_splice]
  exact bom_append_body file

theorem spliceFrom_slide_mid (pre1 pre2 mid post1 post2 : Bytes) (edits : List Splice) :
    ∀ (k : Nat),
      k ≤ mid.length →
      (∀ e ∈ edits, pre1.length + k ≤ e.span.start ∧ e.span.start ≤ e.span.stop ∧
        e.span.stop ≤ pre1.length + mid.length) →
      edits.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
      ∃ mid' : Bytes,
        spliceFrom (pre1 ++ mid ++ post1) (pre1.length + k) edits = mid' ++ post1 ∧
        spliceFrom (pre2 ++ mid ++ post2) (pre2.length + k)
          (edits.map (slide pre1.length pre2.length)) = mid' ++ post2 := by
  induction edits with
  | nil =>
    intro k hk _ _
    refine ⟨mid.drop k, ?_, ?_⟩
    · simp only [spliceFrom, List.append_assoc]
      rw [List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _), List.nil_append,
        Nat.add_sub_cancel_left, List.drop_append_of_le_length hk]
    · simp only [List.map_nil, spliceFrom, List.append_assoc]
      rw [List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _), List.nil_append,
        Nat.add_sub_cancel_left, List.drop_append_of_le_length hk]
  | cons s rest ih =>
    intro k hk hwithin hpw
    rw [List.pairwise_cons] at hpw
    have hs := hwithin s List.mem_cons_self
    have hk' : s.span.stop - pre1.length ≤ mid.length := by omega
    obtain ⟨tail, ht1, ht2⟩ := ih (s.span.stop - pre1.length) hk'
      (fun e he => ⟨by have := hpw.1 e he; omega, (hwithin e (List.mem_cons_of_mem _ he)).2⟩) hpw.2
    have hgap1 : slice (pre1 ++ mid ++ post1) ⟨pre1.length + k, s.span.start⟩ =
        slice mid ⟨k, s.span.start - pre1.length⟩ := by
      unfold slice
      simp only [List.append_assoc]
      rw [List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _), List.nil_append,
        Nat.add_sub_cancel_left, List.drop_append_of_le_length hk,
        List.take_append_of_le_length (by simp; omega)]
      congr 1; omega
    have hgap2 : slice (pre2 ++ mid ++ post2) ⟨pre2.length + k, s.span.start + pre2.length - pre1.length⟩ =
        slice mid ⟨k, s.span.start - pre1.length⟩ := by
      unfold slice
      simp only [List.append_assoc]
      rw [List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _), List.nil_append,
        Nat.add_sub_cancel_left, List.drop_append_of_le_length hk,
        List.take_append_of_le_length (by simp; omega)]
      congr 1; omega
    refine ⟨slice mid ⟨k, s.span.start - pre1.length⟩ ++ s.put ++ tail, ?_, ?_⟩
    · simp only [spliceFrom, hgap1]
      rw [show s.span.stop = pre1.length + (s.span.stop - pre1.length) by omega, ht1]
      simp [List.append_assoc]
    · simp only [List.map_cons, spliceFrom, slide, hgap2]
      rw [show s.span.stop + pre2.length - pre1.length = pre2.length + (s.span.stop - pre1.length) by omega, ht2]
      simp [List.append_assoc]

theorem undo_restores_only_its_own_line_proof : UndoRestoresOnlyItsOwnLine run := by
  intro parse parse' path path' file later s today a x hw hu
  cases hvu : (run parse' path' later (.undo x.receipt)).verdict with
  | aborted _ => rw [hvu] at hu; cases hu
  | refused _ => rw [hvu] at hu; cases hu
  | written y =>
    obtain ⟨_, _, e, he, _, edits, htarg, hin, hfaith, hfile, hx, _, _, _, _, _, _⟩ :=
      run_written_facts hw
    obtain ⟨_, _, e', he', _, uedits, _, _, _, hufile, _, hplace, _, _, huedits⟩ :=
      run_written_facts hvu
    simp only [faithful, Bool.and_eq_true, decide_eq_true_eq] at hfaith
    have hbody_wrote : bodyOf (run parse path file (.act s today a)).file = splice (bodyOf file) edits := by
      rw [hfile]
      exact bodyOf_bom_append hfaith.1.1.1.2
    have hrc : x.receipt = ⟨splice (bodyOf file) edits, e.offset, e.task, invert (bodyOf file) 0 0 edits⟩ := by
      rw [hx]
    have hst := (place_finds_where_the_line_stands x.receipt (bodyOf later)).1 e'.offset hplace
    rw [hrc] at hst
    have hline_e := entry_line he
    have hfits : InOrderWithin (bodyOf file) edits := by
      obtain ⟨_, hwithin, hpw⟩ := (insideLine_stays_inside_the_line (bodyOf file) e.offset edits).1.1 hin
      have hstop : lineStop (bodyOf file) e.offset = e.offset + e.line.length := by
        have h1 := isLineAt_is_lineAt hline_e
        rw [← lineStop_eq (bodyOf file) e.offset, h1.1, h1.2]
      have hends := isLineAt_end_le hline_e
      exact ⟨fun z hz => by have := hwithin z hz; omega, hpw⟩
    have hback_splice : splice (splice (bodyOf file) edits) (invert (bodyOf file) 0 0 edits) = bodyOf file :=
      (invert_puts_back (bodyOf file) edits hfits).1
    have hin_back : insideLine (splice (bodyOf file) edits) e.offset (invert (bodyOf file) 0 0 edits) = true :=
      invert_insideLine hline_e hin
    obtain ⟨_, hbw, hbpw⟩ := (insideLine_stays_inside_the_line (splice (bodyOf file) edits) e.offset
      (invert (bodyOf file) 0 0 edits)).1.1 hin_back
    have hline_wrote : IsLineAt (splice (bodyOf file) edits) e.offset
        (lineAt (splice (bodyOf file) edits) e.offset) := by
      have honly := onlyLineChanges_of_insideLine hline_e hin
      obtain ⟨tail, hno_eol, hsp⟩ := (insideLine_stays_inside_the_line (bodyOf file) e.offset edits).2 hin
      obtain ⟨hne, hwithin, _⟩ := (insideLine_stays_inside_the_line (bodyOf file) e.offset edits).1.1 hin
      obtain ⟨ed0, hed0⟩ := List.exists_mem_of_ne_nil edits hne
      have hstop : lineStop (bodyOf file) e.offset = e.offset + e.line.length := by
        have h1 := isLineAt_is_lineAt hline_e
        rw [← lineStop_eq (bodyOf file) e.offset, h1.1, h1.2]
      have hpos : 0 < e.line.length := by have := hwithin ed0 hed0; omega
      cases hlc : e.line with
      | nil => simp [hlc] at hpos
      | cons c0 lrest =>
        have hc0 : (!isEol c0) = true := by
          have h1 := hline_e.2.2.1; rw [hlc] at h1; simp only [List.all_cons, Bool.and_eq_true] at h1; exact h1.1
        have htake1 : (bodyOf file).take (e.offset + 1) = (bodyOf file).take e.offset ++ [c0] := by
          conv => lhs; rw [hline_e.2.1, hlc]
          have hlen : ((bodyOf file).take e.offset).length = e.offset := by
            rw [List.length_take, Nat.min_eq_left hline_e.1]
          rw [List.append_assoc, List.take_append, hlen, List.take_of_length_le (by omega),
            show e.offset + 1 - e.offset = 1 by omega]; simp
        have hsp' : splice (bodyOf file) edits =
            (bodyOf file).take e.offset ++ (c0 :: tail) ++ (bodyOf file).drop (e.offset + (c0 :: lrest).length) := by
          rw [hsp, hstop, hlc, htake1]; simp [List.append_assoc]
        have hno_eol_all : (c0 :: tail).all (fun b => !isEol b) = true := by
          simp [hc0, (noLineEnding_iff tail).2 hno_eol]
        have hl_at : IsLineAt (splice (bodyOf file) edits) e.offset (c0 :: tail) := by
          have hlen_t : ((bodyOf file).take e.offset).length = e.offset := by
            rw [List.length_take, Nat.min_eq_left hline_e.1]
          have htake_sp : (splice (bodyOf file) edits).take e.offset = (bodyOf file).take e.offset := by
            rw [hsp', List.append_assoc, List.take_left' hlen_t]
          have hdrop_sp : (splice (bodyOf file) edits).drop (e.offset + (c0 :: tail).length) =
              (bodyOf file).drop (e.offset + (c0 :: lrest).length) := by
            rw [hsp', List.drop_left' (by simp [hlen_t])]
          refine ⟨by rw [hsp']; simp [hlen_t], by rw [htake_sp, hdrop_sp]; exact hsp',
            hno_eol_all, by rw [hdrop_sp, ← hlc]; exact hline_e.2.2.2.1, by rw [htake_sp]; exact hline_e.2.2.2.2⟩
        rw [(isLineAt_is_lineAt hl_at).2]
        exact hl_at
    let mid := lineAt (splice (bodyOf file) edits) e.offset
    have hpre1_len : ((splice (bodyOf file) edits).take e.offset).length = e.offset := by
      rw [List.length_take, Nat.min_eq_left hline_wrote.1]
    have hpre2_len : ((bodyOf later).take e'.offset).length = e'.offset := by
      rw [List.length_take, Nat.min_eq_left hst.1.1]
    have hstop_w : lineStop (splice (bodyOf file) edits) e.offset = e.offset + mid.length := by
      have h1 := isLineAt_is_lineAt hline_wrote
      rw [← lineStop_eq (splice (bodyOf file) edits) e.offset, h1.1, h1.2]
    obtain ⟨mid', hmid1, hmid2⟩ := spliceFrom_slide_mid
      ((splice (bodyOf file) edits).take e.offset) ((bodyOf later).take e'.offset) mid
      ((splice (bodyOf file) edits).drop (e.offset + mid.length))
      ((bodyOf later).drop (e'.offset + mid.length))
      (invert (bodyOf file) 0 0 edits) 0 (Nat.zero_le _)
      (fun z hz => by have := hbw z hz; rw [hpre1_len, hstop_w] at *; omega) hbpw
    have hsp1 : splice (splice (bodyOf file) edits) (invert (bodyOf file) 0 0 edits) =
        (splice (bodyOf file) edits).take e.offset ++ mid' ++
          (splice (bodyOf file) edits).drop (e.offset + mid.length) := by
      rw [splice]
      conv => lhs; arg 1; rw [hline_wrote.2.1]
      rw [spliceFrom_later _ _ e.offset (fun z hz => by have := hbw z hz; omega)]
      have htake_eq : ((splice (bodyOf file) edits).take e.offset ++ mid ++
          (splice (bodyOf file) edits).drop (e.offset + mid.length)).take e.offset =
          (splice (bodyOf file) edits).take e.offset := by
        rw [List.append_assoc, List.take_left' hpre1_len]
      have h0 : ((splice (bodyOf file) edits).take e.offset).length + 0 = e.offset := by omega
      rw [h0] at hmid1
      rw [htake_eq, hmid1, List.append_assoc]
    have hsp2 : splice (bodyOf later) ((invert (bodyOf file) 0 0 edits).map (slide e.offset e'.offset)) =
        (bodyOf later).take e'.offset ++ mid' ++ (bodyOf later).drop (e'.offset + mid.length) := by
      rw [splice]
      conv => lhs; arg 1; rw [hst.1.2.1]
      rw [spliceFrom_later _ _ e'.offset (fun z hz => by
        obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hz
        have := hbw w hw'; simp [slide]; omega)]
      have htake_eq : ((bodyOf later).take e'.offset ++ mid ++
          (bodyOf later).drop (e'.offset + mid.length)).take e'.offset =
          (bodyOf later).take e'.offset := by
        rw [List.append_assoc, List.take_left' hpre2_len]
      have h0 : ((bodyOf later).take e'.offset).length + 0 = e'.offset := by omega
      rw [h0, hpre1_len, hpre2_len] at hmid2
      rw [htake_eq, hmid2, List.append_assoc]
    have htake_same : (splice (bodyOf file) edits).take e.offset = (bodyOf file).take e.offset := by
      obtain ⟨tail, _, hsp⟩ := (insideLine_stays_inside_the_line (bodyOf file) e.offset edits).2 hin
      rw [hsp, List.append_assoc, List.take_append_of_le_length (by rw [List.length_take]; have := hline_e.1; omega),
        List.take_take, Nat.min_eq_left (by omega)]
    have hdrop_same : (splice (bodyOf file) edits).drop (e.offset + mid.length) =
        (bodyOf file).drop (e.offset + e.line.length) := by
      have honly := onlyLineChanges_of_insideLine hline_e hin
      have hlen_w : (splice (bodyOf file) edits).take e.offset ++ mid ++
          (splice (bodyOf file) edits).drop (e.offset + mid.length) = splice (bodyOf file) edits :=
        hline_wrote.2.1.symm
      obtain ⟨tail, hno_eol, hsp⟩ := (insideLine_stays_inside_the_line (bodyOf file) e.offset edits).2 hin
      obtain ⟨hne, hwithin, _⟩ := (insideLine_stays_inside_the_line (bodyOf file) e.offset edits).1.1 hin
      obtain ⟨ed0, hed0⟩ := List.exists_mem_of_ne_nil edits hne
      have hstop : lineStop (bodyOf file) e.offset = e.offset + e.line.length := by
        have h1 := isLineAt_is_lineAt hline_e
        rw [← lineStop_eq (bodyOf file) e.offset, h1.1, h1.2]
      have hpos : 0 < e.line.length := by have := hwithin ed0 hed0; omega
      cases hlc : e.line with
      | nil => simp [hlc] at hpos
      | cons c0 lrest =>
        have hc0 : (!isEol c0) = true := by
          have h1 := hline_e.2.2.1; rw [hlc] at h1; simp only [List.all_cons, Bool.and_eq_true] at h1; exact h1.1
        have htake1 : (bodyOf file).take (e.offset + 1) = (bodyOf file).take e.offset ++ [c0] := by
          conv => lhs; rw [hline_e.2.1, hlc]
          have hlen : ((bodyOf file).take e.offset).length = e.offset := by
            rw [List.length_take, Nat.min_eq_left hline_e.1]
          rw [List.append_assoc, List.take_append, hlen, List.take_of_length_le (by omega),
            show e.offset + 1 - e.offset = 1 by omega]; simp
        have hsp' : splice (bodyOf file) edits =
            (bodyOf file).take e.offset ++ (c0 :: tail) ++ (bodyOf file).drop (e.offset + (c0 :: lrest).length) := by
          rw [hsp, hstop, hlc, htake1]; simp [List.append_assoc]
        have hno_eol_all : (c0 :: tail).all (fun b => !isEol b) = true := by
          simp [hc0, (noLineEnding_iff tail).2 hno_eol]
        have hlen_t : ((bodyOf file).take e.offset).length = e.offset := by
          rw [List.length_take, Nat.min_eq_left hline_e.1]
        have hmid_eq : mid = c0 :: tail := by
          have hl_at : IsLineAt (splice (bodyOf file) edits) e.offset (c0 :: tail) := by
            have htake_sp : (splice (bodyOf file) edits).take e.offset = (bodyOf file).take e.offset := by
              rw [hsp', List.append_assoc, List.take_left' hlen_t]
            have hdrop_sp : (splice (bodyOf file) edits).drop (e.offset + (c0 :: tail).length) =
                (bodyOf file).drop (e.offset + (c0 :: lrest).length) := by
              rw [hsp', List.drop_left' (by simp [hlen_t])]
            refine ⟨by rw [hsp']; simp [hlen_t], by rw [htake_sp, hdrop_sp]; exact hsp',
              hno_eol_all, by rw [hdrop_sp, ← hlc]; exact hline_e.2.2.2.1, by rw [htake_sp]; exact hline_e.2.2.2.2⟩
          exact (isLineAt_is_lineAt hl_at).2
        rw [hmid_eq, hsp', List.drop_left' (by simp [hlen_t])]
    have hmid'_eq : mid' = s.line := by
      rw [hback_splice, htake_same, hdrop_same] at hsp1
      have h1 : (bodyOf file).take e.offset ++ e.line ++ (bodyOf file).drop (e.offset + e.line.length) =
          (bodyOf file).take e.offset ++ mid' ++ (bodyOf file).drop (e.offset + e.line.length) :=
        hline_e.2.1.symm.trans hsp1
      have h2 := List.append_cancel_right h1
      have h3 := List.append_cancel_left h2
      rw [← h3, htarg.2.1.1]
    refine ⟨e, he, htarg, ?_, e'.offset, List.mem_range.2 (by have := hst.1.1; omega), ?_, ?_, ?_⟩
    · rw [hbody_wrote]; exact hst.2.1
    · rw [hbody_wrote]; exact hst.1
    · rw [hbody_wrote]; exact hst.2.2
    · rw [hufile, huedits, hrc]
      dsimp only
      dsimp only [mid] at hsp2
      rw [hsp2, hmid'_eq, ← hbody_wrote]
      simp [List.append_assoc]

theorem undo_gives_back_the_task_proof : UndoGivesBackTheTask run := by
  intro parse parse' path path' file later s today a x y hw hu
  obtain ⟨_, _, e, he, _, edits, htarg, _, _, _, hx, _, _, _, _, _, _⟩ := run_written_facts hw
  obtain ⟨_, _, e', he', _, uedits, htarg', _, hfaith', hufile', hy, _, _, rfl, _⟩ := run_written_facts hu
  have hrc : x.receipt = ⟨splice (bodyOf file) edits, e.offset, e.task, invert (bodyOf file) 0 0 edits⟩ := by
    rw [hx]
  simp only [faithful, Bool.and_eq_true, decide_eq_true_eq] at hfaith'
  have hmap := hfaith'.2
  have hafter : y.after = entriesOf parse' path' (splice (bodyOf later) uedits) := by rw [hy]
  have hlen : y.after.length = (entriesOf parse' path' (bodyOf later)).length := by
    have := congrArg List.length hmap
    simpa [hafter] using this
  have hmem_zip : ∃ y2, (e', y2) ∈ (entriesOf parse' path' (bodyOf later)).zip y.after := by
    obtain ⟨i, hi, he'_eq⟩ := List.getElem_of_mem he'
    refine ⟨y.after[i]'(by omega), ?_⟩
    have := List.getElem_mem (l := (entriesOf parse' path' (bodyOf later)).zip y.after) (n := i) (by simp [hlen, hi])
    simpa [List.getElem_zip, he'_eq] using this
  obtain ⟨y2, hy2_zip⟩ := hmem_zip
  have hzip_eq : ∀ {α β : Type} {l1 l2 : List α} {f1 f2 : α → β},
      l2.map f2 = l1.map f1 → ∀ p ∈ l1.zip l2, f2 p.2 = f1 p.1 := by
    intro α β l1
    induction l1 with
    | nil => intro l2 _ _ _ p hp; simp at hp
    | cons a as ih =>
      intro l2 f1 f2 hm p hp
      cases l2 with
      | nil => simp at hm
      | cons b bs =>
        simp only [List.map_cons, List.cons.injEq] at hm
        rcases List.mem_cons.1 hp with rfl | hrest
        · exact hm.1
        · exact ih hm.2 p hrest
  have hy2_facts := hzip_eq hmap (e', y2) (by rwa [← hafter])
  simp only [ite_true] at hy2_facts
  have hy2_task : y2.task = { e.task with loc := e'.task.loc } := by
    have h1 := congrArg Facts.task hy2_facts
    simpa [hrc] using h1
  have hy2_line : y2.line = s.line := by
    have h1 := congrArg Facts.line hy2_facts
    dsimp only at h1
    have hrest := undo_restores_only_its_own_line_proof parse parse' path path' file later s today a x hw
      (by rw [hu]; rfl)
    obtain ⟨e0, he0, htarg0, hcop0, at_, _, hline_at, hside, hufile2⟩ := hrest
    have he0_eq : e0 = e := stored_task_is_unique htarg0 htarg
    subst e0
    have hsp_eq : splice (bodyOf later) uedits =
        (bodyOf later).take at_ ++ s.line ++
          (bodyOf later).drop (at_ + (lineAt (bodyOf (run parse path file (.act s today a)).file) e.offset).length) := by
      have h2 := hufile'.symm.trans hufile2
      have h3 : bomOf later ++ splice (bodyOf later) uedits =
          bomOf later ++ ((bodyOf later).take at_ ++ s.line ++
            (bodyOf later).drop (at_ + (lineAt (bodyOf (run parse path file (.act s today a)).file) e.offset).length)) := by
        simpa [List.append_assoc] using h2
      exact List.append_cancel_left h3
    have hat_eq : at_ = e'.offset := by
      have hbody_w : bodyOf (run parse path file (.act s today a)).file = x.receipt.text :=
        (undo_restores_the_file_proof parse path file s today a x hw).2.2.1.symm
      have hst_at : StillThere x.receipt (bodyOf later) at_ := by
        rw [hbody_w] at hcop0 hline_at hside
        have hoff_rc : x.receipt.offset = e.offset := by rw [hrc]
        rw [← hoff_rc] at hcop0 hline_at hside
        exact ⟨hline_at, hcop0, hside⟩
      have hmem_e' : e'.offset ∈ spots x.receipt (bodyOf later) := by rw [htarg']; simp
      have hst_e' : StillThere x.receipt (bodyOf later) e'.offset :=
        of_decide_eq_true (List.mem_filter.1 hmem_e').2
      exact stillThere_unique hst_at hst_e'
    subst hat_eq
    have hclean_s : s.line.all (fun b => !isEol b) = true := by
      rw [← htarg.2.1.1]; exact (entry_line he).2.2.1
    have hlen_t : ((bodyOf later).take e'.offset).length = e'.offset := by
      rw [List.length_take, Nat.min_eq_left hline_at.1]
    have htake_sp : (splice (bodyOf later) uedits).take e'.offset = (bodyOf later).take e'.offset := by
      rw [hsp_eq, List.append_assoc, List.take_left' hlen_t]
    have hdrop_sp : (splice (bodyOf later) uedits).drop (e'.offset + s.line.length) =
        (bodyOf later).drop (e'.offset + (lineAt (bodyOf (run parse path file (.act s today a)).file) e.offset).length) := by
      rw [hsp_eq, List.drop_left' (by simp [hlen_t])]
    have hline_s : IsLineAt (splice (bodyOf later) uedits) e'.offset s.line :=
      ⟨by rw [hsp_eq]; simp [hlen_t], by rw [htake_sp, hdrop_sp]; exact hsp_eq,
        hclean_s, by rw [hdrop_sp]; exact hline_at.2.2.2.1, by rw [htake_sp]; exact hline_at.2.2.2.2⟩
    rw [h1, (isLineAt_is_lineAt hline_s).2]
  exact ⟨e, he, htarg, (e', y2), hy2_zip, htarg', hy2_line, hy2_task⟩

end AnthologyWriteback
