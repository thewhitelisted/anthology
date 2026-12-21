import AnthologyVim.DotRepeat
import AnthologyVim.ExtentProof
import AnthologyVim.SelectionProof

namespace AnthologyVim

private theorem pairwise_clusterOffsetsFrom {base : Nat} {ws : List Nat}
    (hpos : ws.all (· > 0) = true) : (clusterOffsetsFrom base ws).Pairwise (· < ·) := by
  induction ws generalizing base with
  | nil => exact List.Pairwise.nil
  | cons w rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hpos
    simp only [clusterOffsetsFrom, List.pairwise_cons]
    refine ⟨fun y hy => (mem_clusterOffsetsFrom_bounds hpos.2 hy).1, ih hpos.2⟩

private theorem pairwise_lineBoundariesFrom {base : Nat} {ls : List LineSpec}
    (hpos : ls.all (fun l => l.clusters.all (· > 0)) = true) :
    (lineBoundariesFrom base ls).Pairwise (· < ·) := by
  induction ls generalizing base with
  | nil => exact List.Pairwise.nil
  | cons l rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hpos
    simp only [lineBoundariesFrom]
    rw [List.pairwise_append]
    have hcs : (clusterOffsetsFrom base l.clusters).Pairwise (· < ·) :=
      pairwise_clusterOffsetsFrom hpos.1
    have hce : l.contentLen = l.clusters.foldl (· + ·) 0 := rfl
    refine ⟨?_, ih hpos.2, ?_⟩
    · split
      · rename_i hbrk
        rw [List.pairwise_append]
        refine ⟨hcs, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        have hab := (mem_clusterOffsetsFrom_bounds hpos.1 ha).2
        omega
      · exact hcs
    · intro a ha b hb
      have hbl := (mem_lineBoundariesFrom_bounds hpos.2 hb).1
      split at ha
      · rw [List.mem_append, List.mem_singleton] at ha
        rcases ha with hac | rfl
        · have hab := (mem_clusterOffsetsFrom_bounds hpos.1 hac).2
          omega
        · exact hbl
      · have hab := (mem_clusterOffsetsFrom_bounds hpos.1 ha).2
        omega

private theorem pairwise_boundaries {buf : BufferModel} (hwf : buf.wf = true) :
    buf.boundaries.Pairwise (· < ·) := by
  have hpos := linesAllPos_of_wf hwf
  simp only [BufferModel.boundaries, List.pairwise_cons]
  exact ⟨fun y hy => (mem_lineBoundariesFrom_bounds hpos hy).1, pairwise_lineBoundariesFrom hpos⟩

private theorem getLast?_max_of_pairwise {l : List Nat} {m : Nat}
    (hpw : l.Pairwise (· < ·)) (hlast : l.getLast? = some m) :
    m ∈ l ∧ ∀ x ∈ l, x ≤ m := by
  induction l with
  | nil => simp at hlast
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact ⟨List.mem_cons_self, fun x hx => by simp at hx; omega⟩
    | cons b rest' =>
      rw [List.pairwise_cons] at hpw
      simp only [List.getLast?_cons_cons] at hlast
      have ⟨hm, hmax⟩ := ih hpw.2 hlast
      refine ⟨List.mem_cons_of_mem a hm, fun x hx => ?_⟩
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · have := hpw.1 m hm; omega
      · exact hmax x hx'

private theorem getLast?_filter_of_pairwise {l : List Nat} (p : Nat → Bool) {x : Nat}
    (hpw : l.Pairwise (· < ·)) (hx : x ∈ l) (hpx : p x = true) :
    ∃ m, (l.filter p).getLast? = some m ∧ m ∈ l ∧ p m = true ∧ ∀ y ∈ l, p y = true → y ≤ m := by
  have hmem : x ∈ l.filter p := List.mem_filter.mpr ⟨hx, hpx⟩
  cases hlast : (l.filter p).getLast? with
  | none =>
    have hnil := List.getLast?_eq_none_iff.mp hlast
    rw [hnil] at hmem
    cases hmem
  | some m =>
    have hpwf : (l.filter p).Pairwise (· < ·) := hpw.filter p
    have ⟨hmf, hmax⟩ := getLast?_max_of_pairwise hpwf hlast
    have hm := List.mem_filter.mp hmf
    refine ⟨m, rfl, hm.1, hm.2, fun y hy hpy => hmax y (List.mem_filter.mpr ⟨hy, hpy⟩)⟩

private theorem prevGraphemeBoundary_spec {buf : BufferModel} {a t : Nat}
    (hwf : buf.wf = true) (ha : a ∈ buf.boundaries) (hat : a < t) :
    ∃ r, buf.prevGraphemeBoundary t = some r ∧ r ∈ buf.boundaries ∧ a ≤ r ∧ r < t ∧
      ∀ y ∈ buf.boundaries, y < t → y ≤ r := by
  obtain ⟨r, hlast, hrmem, hpr, hmax⟩ :=
    getLast?_filter_of_pairwise (fun y => decide (y < t)) (pairwise_boundaries hwf) ha
      (decide_eq_true hat)
  refine ⟨r, hlast, hrmem, hmax a ha (decide_eq_true hat), of_decide_eq_true hpr,
    fun y hy hyt => hmax y hy (decide_eq_true hyt)⟩

private theorem find?_gt_of_pairwise_gap {l : List Nat} {prev e : Nat}
    (hpw : l.Pairwise (· < ·)) (he : e ∈ l) (hlt : prev < e)
    (hgap : ∀ y ∈ l, y < e → y ≤ prev) :
    l.find? (fun b => decide (prev < b)) = some e := by
  induction l with
  | nil => cases he
  | cons a rest ih =>
    rw [List.pairwise_cons] at hpw
    simp only [List.find?_cons]
    by_cases hpa : prev < a
    · simp only [decide_eq_true hpa]
      have hae : a = e := by
        rcases List.mem_cons.mp he with rfl | her
        · rfl
        · have hlt_ae := hpw.1 e her
          have hle_ap := hgap a List.mem_cons_self hlt_ae
          omega
      rw [hae]
    · simp only [decide_eq_false hpa]
      have her : e ∈ rest := by
        rcases List.mem_cons.mp he with rfl | her
        · exact absurd hlt hpa
        · exact her
      exact ih hpw.2 her (fun y hy hye => hgap y (List.mem_cons_of_mem a hy) hye)

private theorem lineOfAux_lt_len {lbs : List LineBounds} (hne : lbs ≠ []) (idx o : Nat) :
    lineOfAux idx o lbs < idx + lbs.length := by
  induction lbs generalizing idx with
  | nil => exact absurd rfl hne
  | cons lb rest ih =>
    cases rest with
    | nil => simp [lineOfAux]
    | cons lb2 rest2 =>
      simp only [lineOfAux]
      split
      · simp only [List.length_cons]; omega
      · have h := ih (by simp) (idx + 1)
        simp only [List.length_cons] at h ⊢
        omega

private theorem lineBounds_nonempty_of_wf {buf : BufferModel} (hwf : buf.wf = true) :
    buf.lineBounds ≠ [] ∧ 0 < buf.lines.length := by
  cases hl : buf.lines with
  | nil => simp [BufferModel.wf, hl, linesWF] at hwf
  | cons l rest =>
    simp [BufferModel.lineBounds, hl, lineBoundsAux]

private theorem lineBounds_len_eq (buf : BufferModel) :
    buf.lineBounds.length = buf.lines.length := by
  simp only [BufferModel.lineBounds, lineBoundsAux_len_eq]

private theorem lineOf_lt_lines_len {buf : BufferModel} (hwf : buf.wf = true) (o : Nat) :
    buf.lineOf o < buf.lines.length := by
  have hne := (lineBounds_nonempty_of_wf hwf).1
  have h := lineOfAux_lt_len hne 0 o
  simp only [Nat.zero_add, lineBounds_len_eq] at h
  exact h

private theorem lineBoundsAux_start_mem {base : Nat} {ls : List LineSpec} {i : Nat}
    {lb : LineBounds} (h : (lineBoundsAux base ls)[i]? = some lb) :
    lb.start ∈ base :: lineBoundariesFrom base ls := by
  induction ls generalizing base i with
  | nil => simp [lineBoundsAux] at h
  | cons l rest ih =>
    cases i with
    | zero =>
      simp only [lineBoundsAux, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    | succ j =>
      simp only [lineBoundsAux, List.getElem?_cons_succ] at h
      have hrec := ih h
      rw [List.mem_cons] at hrec
      rcases hrec with heq | hmem
      · rw [heq]
        by_cases hbrk : l.breakLen > 0
        · apply List.mem_cons_of_mem
          simp only [lineBoundariesFrom, hbrk, ↓reduceIte, List.mem_append]
          exact Or.inl (Or.inr (List.mem_singleton.mpr rfl))
        · have hbrk0 : l.breakLen = 0 := by omega
          simp only [hbrk0, Nat.add_zero]
          have hc := clusterOffsetsFrom_end_mem base l.clusters
          rw [List.mem_cons] at hc
          rcases hc with h0 | hc'
          · exact List.mem_cons.mpr (Or.inl h0)
          · apply List.mem_cons_of_mem
            simp only [lineBoundariesFrom, hbrk, ↓reduceIte]
            exact List.mem_append_left _ hc'
      · exact List.mem_cons_of_mem base (List.mem_append_right _ hmem)

private theorem lineOfAux_at_lineStart {base idx k : Nat} {ls : List LineSpec} {lb : LineBounds}
    (hwf : linesWF ls = true) (h : (lineBoundsAux base ls)[k]? = some lb) :
    lineOfAux idx lb.start (lineBoundsAux base ls) = idx + k := by
  induction ls generalizing base idx k with
  | nil => simp [lineBoundsAux] at h
  | cons l rest ih =>
    cases rest with
    | nil =>
      cases k with
      | zero => simp [lineBoundsAux, lineOfAux]
      | succ k' => simp [lineBoundsAux] at h
    | cons l2 rest2 =>
      simp only [linesWF, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hwf
      have hbrk : 0 < l.breakLen := by rcases hwf.1.2 with h1 | h2 <;> omega
      let lb0 : LineBounds :=
        { start := base, contentEnd := base + l.contentLen, end_ := base + l.contentLen + l.breakLen }
      have hstep : lineBoundsAux base (l :: l2 :: rest2) =
          lb0 :: lineBoundsAux lb0.end_ (l2 :: rest2) := rfl
      have hne_tail : lineBoundsAux lb0.end_ (l2 :: rest2) ≠ [] := by simp [lineBoundsAux]
      rw [hstep] at h ⊢
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        cases ht : lineBoundsAux lb0.end_ (l2 :: rest2) with
        | nil => exact absurd ht hne_tail
        | cons _ _ =>
          simp only [lineOfAux]
          have hlt : lb0.start < lb0.end_ := by dsimp only [lb0]; omega
          simp [hlt]
      | succ k' =>
        simp only [List.getElem?_cons_succ] at h
        have hge := (lineBoundsAux_bounds h).1
        have hrec := ih (base := lb0.end_) (idx := idx + 1) hwf.2 h
        cases ht : lineBoundsAux lb0.end_ (l2 :: rest2) with
        | nil => exact absurd ht hne_tail
        | cons _ _ =>
          rw [ht] at hrec
          simp only [lineOfAux]
          have hnlt : ¬ lb.start < lb0.end_ := by omega
          simp only [hnlt, ↓reduceIte]
          omega

private theorem lineOfAux_ge (idx o : Nat) (lbs : List LineBounds) :
    idx ≤ lineOfAux idx o lbs := by
  induction lbs generalizing idx with
  | nil => simp [lineOfAux]
  | cons lb rest ih =>
    cases rest with
    | nil => simp [lineOfAux]
    | cons lb2 rest2 =>
      simp only [lineOfAux]
      split
      · exact Nat.le_refl _
      · have := ih (idx + 1); omega

private theorem lineOfAux_between {base idx o : Nat} {ls : List LineSpec}
    (hne : ls ≠ []) (hge : base ≤ o) :
    ∃ lb, (lineBoundsAux base ls)[lineOfAux idx o (lineBoundsAux base ls) - idx]? = some lb ∧
      lb.start ≤ o ∧
      (lineOfAux idx o (lineBoundsAux base ls) - idx + 1 < ls.length → o < lb.end_) := by
  induction ls generalizing base idx with
  | nil => exact absurd rfl hne
  | cons l rest ih =>
    cases rest with
    | nil =>
      simp only [lineBoundsAux, lineOfAux, Nat.sub_self, List.getElem?_cons_zero, List.length_singleton]
      exact ⟨{ start := base, contentEnd := base + l.contentLen, end_ := base + l.contentLen + l.breakLen },
        rfl, hge, by omega⟩
    | cons l2 rest2 =>
      let lb0 : LineBounds :=
        { start := base, contentEnd := base + l.contentLen, end_ := base + l.contentLen + l.breakLen }
      have hstep : lineBoundsAux base (l :: l2 :: rest2) =
          lb0 :: lineBoundsAux lb0.end_ (l2 :: rest2) := rfl
      have hne_tail : lineBoundsAux lb0.end_ (l2 :: rest2) ≠ [] := by simp [lineBoundsAux]
      rw [hstep]
      have hstep_of : lineOfAux idx o (lb0 :: lineBoundsAux lb0.end_ (l2 :: rest2)) =
          if o < lb0.end_ then idx else lineOfAux (idx + 1) o (lineBoundsAux lb0.end_ (l2 :: rest2)) := by
        cases ht : lineBoundsAux lb0.end_ (l2 :: rest2) with
        | nil => exact absurd ht hne_tail
        | cons _ _ => rfl
      rw [hstep_of]
      by_cases hlt : o < lb0.end_
      · simp only [hlt, ↓reduceIte, Nat.sub_self, List.getElem?_cons_zero]
        exact ⟨lb0, rfl, hge, fun _ => hlt⟩
      · simp only [hlt, ↓reduceIte]
        have hrec := ih (base := lb0.end_) (idx := idx + 1) (by simp) (by omega)
        obtain ⟨lb, hget, hstart, hend⟩ := hrec
        have hge_idx := lineOfAux_ge (idx + 1) o (lineBoundsAux lb0.end_ (l2 :: rest2))
        have hsub : lineOfAux (idx + 1) o (lineBoundsAux lb0.end_ (l2 :: rest2)) - idx =
            (lineOfAux (idx + 1) o (lineBoundsAux lb0.end_ (l2 :: rest2)) - (idx + 1)) + 1 := by
          omega
        refine ⟨lb, ?_, hstart, ?_⟩
        · rw [hsub, List.getElem?_cons_succ]
          exact hget
        · intro hltlen
          simp only [List.length_cons] at hltlen
          exact hend (by simp only [List.length_cons]; omega)

private theorem runReplace_units_net (start : BufferModel) (s : ReplaceSession) (ks : List ReplaceKey) :
    (runReplaceWith .correct start s ks).1.units.reverse.map (·.typed) =
      ks.foldl (fun acc k => match k with
        | .type w => acc ++ [w]
        | .backspace => acc.dropLast) (s.units.reverse.map (·.typed)) := by
  induction ks generalizing s with
  | nil => simp [runReplaceWith]
  | cons k rest ih =>
    simp only [runReplaceWith, List.foldl_cons]
    rw [ih]
    cases k with
    | type w =>
      simp only [stepReplaceWith]
      split <;> simp [List.reverse_cons, List.map_append]
    | backspace =>
      cases hu : s.units with
      | nil =>
        simp [stepReplaceWith, DotPolicy.correct, hu]
      | cons u us =>
        simp [stepReplaceWith, DotPolicy.correct, hu, List.reverse_cons, List.map_append]

theorem visual_char_records_extent : VisualCharRecordsExtent .correct := by
  intro buf sel op origin r _ _ hkind hsel
  cases origin <;>
    simp [recordVisualWith, SelectionOrigin.recordsWith, DotPolicy.correct, charExtentWith, hkind, hsel]

theorem visual_line_records_lines : VisualLineRecordsLines .correct := by
  intro buf sel op origin ha hh hkind
  have hwf := ha.1
  have h1 := lineOf_lt_lines_len hwf (min sel.anchor sel.head)
  have h2 := lineOf_lt_lines_len hwf (max sel.anchor sel.head)
  rw [← lineBounds_len_eq] at h1 h2
  have hr1 : buf.lineRange (buf.lineOf (min sel.anchor sel.head)) =
      some ⟨buf.lineBounds[buf.lineOf (min sel.anchor sel.head)].start,
            buf.lineBounds[buf.lineOf (min sel.anchor sel.head)].end_⟩ := by
    simp [BufferModel.lineRange, h1]
  have hr2 : buf.lineRange (buf.lineOf (max sel.anchor sel.head)) =
      some ⟨buf.lineBounds[buf.lineOf (max sel.anchor sel.head)].start,
            buf.lineBounds[buf.lineOf (max sel.anchor sel.head)].end_⟩ := by
    simp [BufferModel.lineRange, h2]
  have hsel : selectionRanges buf sel =
      some [{ start := buf.lineBounds[buf.lineOf (min sel.anchor sel.head)].start
              end_ := buf.lineBounds[buf.lineOf (max sel.anchor sel.head)].end_ }] := by
    simp [selectionRanges, selectionRangesWith, SelectionPolicy.correct, ha.2, hh.2, hkind, hr1, hr2]
  cases origin <;>
    simp [recordVisualWith, SelectionOrigin.recordsWith, DotPolicy.correct, hkind, hsel]

theorem visual_record_ignores_origin : VisualRecordIgnoresOrigin .correct := by
  intro buf sel op
  rfl

theorem visual_change_is_type_over : VisualChangeIsTypeOver .correct := by
  intro buf sel n origin r ha hh hkind hsel
  rw [visual_char_records_extent buf sel (.change n) origin r ha hh hkind hsel]
  simp [typeOverSelectionWith, ExtentPolicy.correct, VisualOp.typed]

theorem visual_char_repeats_extent : VisualCharRepeatsExtent .correct := by
  intro buf d caret hlw
  simp [repeatVisualWith, DotPolicy.correct, ExtentPolicy.correct, extentEnd, hlw]

theorem visual_char_repeat_is_keyboard_selection : VisualCharRepeatIsKeyboardSelection .correct := by
  intro buf d caret hwf_c hlw hlt
  have hwf := hwf_c.1
  have hcb := hwf_c.2
  have hcmem : caret ∈ buf.boundaries := by
    simpa [BufferModel.isGraphemeBoundary, List.contains_iff_mem] using hcb
  have he := extent_end_in_buffer buf d.extent caret hwf hcb
  have hemem : extentEnd buf d.extent caret ∈ buf.boundaries := by
    simpa [BufferModel.isGraphemeBoundary, List.contains_iff_mem, extentEnd] using he.2.2
  obtain ⟨prev, hprev, hpmem, hcp, hpe, hgap⟩ := prevGraphemeBoundary_spec hwf hcmem hlt
  have hpb : buf.isGraphemeBoundary prev = true := by
    simpa [BufferModel.isGraphemeBoundary, List.contains_iff_mem] using hpmem
  have hnext : buf.nextGraphemeBoundary prev = some (extentEnd buf d.extent caret) :=
    find?_gt_of_pairwise_gap (pairwise_boundaries hwf) hemem hpe hgap
  have hmin : min caret prev = caret := Nat.min_eq_left hcp
  have hmax : max caret prev = prev := Nat.max_eq_right hcp
  rw [hprev]
  simp [selectionRanges, selectionRangesWith, SelectionPolicy.correct, hcb, hpb,
    hmin, hmax, BufferModel.graphemeAfter, hnext, repeatVisualWith, DotPolicy.correct,
    ExtentPolicy.correct, extentEnd, hlw]

theorem visual_line_repeats_lines : VisualLineRepeatsLines .correct := by
  intro buf d caret hwf_c hlw
  have hwf := hwf_c.1
  have hcb := hwf_c.2
  constructor
  · simp [repeatVisualWith, DotPolicy.correct, hlw]
  · let first := buf.lineOf caret
    let last := min (first + d.extent.lines) (buf.lines.length - 1)
    have hpos_len : 0 < buf.lines.length := (lineBounds_nonempty_of_wf hwf).2
    have hfirst_lt : first < buf.lines.length := lineOf_lt_lines_len hwf caret
    have hlast_lt : last < buf.lines.length := by omega
    have hfl : first ≤ last := by omega
    have hfirst_lb_lt : first < buf.lineBounds.length := by rwa [lineBounds_len_eq]
    have hlast_lb_lt : last < buf.lineBounds.length := by rwa [lineBounds_len_eq]
    obtain ⟨lb1, hlb1⟩ : ∃ lb1, buf.lineBounds[first]? = some lb1 :=
      ⟨buf.lineBounds[first], by simp [hfirst_lb_lt]⟩
    obtain ⟨lb2, hlb2⟩ : ∃ lb2, buf.lineBounds[last]? = some lb2 :=
      ⟨buf.lineBounds[last], by simp [hlast_lb_lt]⟩
    have hls_ne : buf.lines ≠ [] := by
      intro h; simp [h] at hpos_len
    obtain ⟨lb_c, hlb_c, hlb_c_start, hlb_c_end⟩ :=
      lineOfAux_between (base := 0) (idx := 0) (o := caret) hls_ne (Nat.zero_le _)
    simp only [Nat.sub_zero] at hlb_c hlb_c_end
    have hlb_c_eq : lb_c = lb1 := by
      change buf.lineBounds[first]? = some lb_c at hlb_c
      rw [hlb1] at hlb_c
      exact (Option.some.inj hlb_c).symm
    rw [hlb_c_eq] at hlb_c_start hlb_c_end
    have hlb_c_end' : first + 1 < buf.lines.length → caret < lb1.end_ := hlb_c_end
    have hlineStart : buf.lineStart last = lb2.start := by
      simp [BufferModel.lineStart, hlb2]
    have hlb2_mem : lb2.start ∈ buf.boundaries :=
      lineBoundsAux_start_mem hlb2
    have hlb2_b : buf.isGraphemeBoundary lb2.start = true := by
      simpa [BufferModel.isGraphemeBoundary, List.contains_iff_mem] using hlb2_mem
    have hlineOf_lb2 : buf.lineOf lb2.start = last := by
      have h := lineOfAux_at_lineStart (base := 0) (idx := 0) hwf hlb2
      simpa [BufferModel.lineOf, BufferModel.lineBounds] using h
    have hlo_hi : buf.lineOf (min caret lb2.start) = first ∧
        buf.lineOf (max caret lb2.start) = last := by
      by_cases heq : first = last
      · have hlb_eq : lb2 = lb1 := by
          rw [← heq, hlb1] at hlb2
          exact (Option.some.inj hlb2).symm
        subst hlb_eq
        rw [Nat.min_eq_right hlb_c_start, Nat.max_eq_left hlb_c_start]
        exact ⟨by rw [hlineOf_lb2, heq], heq⟩
      · have hlt : first < last := by omega
        have hcaret_lt : caret < lb1.end_ := hlb_c_end' (by omega)
        have hmono : lb1.end_ ≤ lb2.start := lineBoundsAux_mono hlt hlb1 hlb2
        have hcle : caret ≤ lb2.start := by omega
        rw [Nat.min_eq_left hcle, Nat.max_eq_right hcle]
        exact ⟨rfl, hlineOf_lb2⟩
    simp [selectionRanges, selectionRangesWith, SelectionPolicy.correct, repeatVisualWith,
      DotPolicy.correct, hlw, first, last, hlineStart, hcb, hlb2_b, hlo_hi.1, hlo_hi.2,
      BufferModel.lineRange, BufferModel.lineSpan, hlb1, hlb2]

theorem replace_repeat_overwrites : ReplaceRepeatOverwrites .correct := by
  intro buf r caret
  unfold ReplaceRepeatCase
  simp [repeatReplaceWith, overwritePlanWith, overwriteEndWith, DotPolicy.correct,
    ExtentPolicy.correct, extentEnd]

theorem replace_repeat_stops_at_line_end : ReplaceRepeatStopsAtLineEnd .correct := by
  intro buf r caret lb l hwf_c hlb hl
  rw [replace_repeat_overwrites]
  have hcl := single_line_extent_is_clamped buf ⟨0, r.count * r.typed.length⟩ caret lb l
    hwf_c.1 hwf_c.2 rfl hlb hl
  simpa [extentEnd] using congrArg (fun e =>
    ({ op := .overwrite, linewise := false, range := ⟨caret, e⟩, inserted := r.count * r.typed.sum } : DotPlan)) hcl

theorem replace_backspace_stops_at_start : ReplaceBackspaceStopsAtStart .correct := by
  intro start s hu
  simp [stepReplaceWith, DotPolicy.correct, hu]

theorem replace_backspace_undoes_key : ReplaceBackspaceUndoesKey .correct := by
  intro start s w
  unfold BackspaceUndoesCase
  by_cases hlt : s.next < ((start.lineBounds[start.lineOf s.next]?).map (·.contentEnd)).getD s.next
  · simp [stepReplaceWith, DotPolicy.correct, hlt]
  · simp [stepReplaceWith, DotPolicy.correct, hlt]

theorem replace_records_net_text : ReplaceRecordsNetText .correct := by
  intro start caret ks _
  unfold ReplaceSession.netWith netOf
  simp only [DotPolicy.correct, ↓reduceIte]
  exact runReplace_units_net start (.begin caret) ks

theorem dot_count_repeats_replace : DotCountRepeatsReplace .correct := by
  intro buf r caret k _
  simp [dotWith, DotPolicy.correct, repeatReplace]

theorem dot_count_ignored_for_visual : DotCountIgnoredForVisual .correct := by
  intro buf d caret count
  unfold VisualCountCase
  cases count <;> simp [dotWith, DotPolicy.correct, repeatVisual]

theorem counted_replace_overwrites : CountedReplaceOverwrites .correct := by
  intro after s count prev hge
  unfold replaceExitWith overwritePlanWith overwriteEndWith
  by_cases hnet : s.netWith .correct = []
  · simp [hnet]
  · by_cases h1 : count = 1
    · subst h1; simp [hnet]
    · have hnz : count - 1 ≠ 0 := by omega
      simp [h1, hnz, DotPolicy.correct, ExtentPolicy.correct, extentEnd]

end AnthologyVim
