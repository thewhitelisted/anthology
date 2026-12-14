import AnthologyVim.Spec

namespace AnthologyVim

private theorem foldl_add_shift (ws : List Nat) (acc : Nat) :
    ws.foldl (· + ·) acc = acc + ws.foldl (· + ·) 0 := by
  induction ws generalizing acc with
  | nil => simp
  | cons w rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (acc + w), ih w]
    omega

private theorem foldl_totalLen_shift (ls : List LineSpec) (acc : Nat) :
    ls.foldl (fun a l => a + l.totalLen) acc =
      acc + ls.foldl (fun a l => a + l.totalLen) 0 := by
  induction ls generalizing acc with
  | nil => simp
  | cons l rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (acc + l.totalLen), ih l.totalLen]
    omega

private theorem mem_clusterOffsetsFrom_bounds {base x : Nat} {ws : List Nat}
    (hpos : ws.all (· > 0) = true) (hmem : x ∈ clusterOffsetsFrom base ws) :
    base < x ∧ x ≤ base + ws.foldl (· + ·) 0 := by
  induction ws generalizing base with
  | nil => simp [clusterOffsetsFrom] at hmem
  | cons w rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hpos
    simp only [clusterOffsetsFrom, List.mem_cons] at hmem
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift rest w]
    rcases hmem with rfl | hrest
    · omega
    · have h := ih hpos.2 hrest
      omega

private theorem clusterOffsetsFrom_end_mem (base : Nat) (ws : List Nat) :
    base + ws.foldl (· + ·) 0 ∈ base :: clusterOffsetsFrom base ws := by
  induction ws generalizing base with
  | nil => simp [clusterOffsetsFrom]
  | cons w rest ih =>
    simp only [List.foldl_cons, Nat.zero_add, clusterOffsetsFrom]
    rw [foldl_add_shift rest w, ← Nat.add_assoc]
    exact List.mem_cons_of_mem base (ih (base + w))

private theorem advanceClusters_bounds (base col : Nat) (ws : List Nat) :
    base ≤ advanceClusters base col ws ∧
      advanceClusters base col ws ≤ base + ws.foldl (· + ·) 0 := by
  induction col generalizing base ws with
  | zero =>
    simp only [advanceClusters]
    omega
  | succ n ih =>
    cases ws with
    | nil =>
      simp only [advanceClusters, List.foldl_nil]
      omega
    | cons w rest =>
      simp only [advanceClusters, List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift rest w]
      have h := ih (base + w) rest
      omega

private theorem advanceClusters_mem (base col : Nat) (ws : List Nat) :
    advanceClusters base col ws ∈ base :: clusterOffsetsFrom base ws := by
  induction col generalizing base ws with
  | zero => simp [advanceClusters]
  | succ n ih =>
    cases ws with
    | nil => simp [advanceClusters]
    | cons w rest =>
      simp only [advanceClusters, clusterOffsetsFrom]
      exact List.mem_cons_of_mem base (ih (base + w) rest)

private theorem linesAllPos_of_wf {ls : List LineSpec} (hwf : linesWF ls = true) :
    ls.all (fun l => l.clusters.all (· > 0)) = true := by
  induction ls with
  | nil => simp [linesWF] at hwf
  | cons l rest ih =>
    cases rest with
    | nil =>
      simp only [linesWF, Bool.and_eq_true] at hwf
      simp [hwf.1]
    | cons l2 rest2 =>
      simp only [linesWF, Bool.and_eq_true] at hwf
      simp [hwf.1.1, ih hwf.2]

private theorem mem_lineBoundariesFrom_bounds {base x : Nat} {ls : List LineSpec}
    (hpos : ls.all (fun l => l.clusters.all (· > 0)) = true)
    (hmem : x ∈ lineBoundariesFrom base ls) :
    base < x ∧ x ≤ base + ls.foldl (fun a l => a + l.totalLen) 0 := by
  induction ls generalizing base with
  | nil => simp [lineBoundariesFrom] at hmem
  | cons l rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hpos
    simp only [lineBoundariesFrom, List.mem_append] at hmem
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_totalLen_shift rest l.totalLen]
    have htot : l.totalLen = l.contentLen + l.breakLen := rfl
    rcases hmem with hfirst | hrest
    · split at hfirst
      · rename_i hbrk
        rw [List.mem_append, List.mem_singleton] at hfirst
        rcases hfirst with hc | rfl
        · have hb := mem_clusterOffsetsFrom_bounds hpos.1 hc
          simp only [LineSpec.contentLen] at htot
          omega
        · omega
      · have hb := mem_clusterOffsetsFrom_bounds hpos.1 hfirst
        simp only [LineSpec.contentLen] at htot
        omega
    · have hb := ih hpos.2 hrest
      omega

private theorem lineBoundariesFrom_end_mem (base : Nat) (ls : List LineSpec) :
    base + ls.foldl (fun a l => a + l.totalLen) 0 ∈ base :: lineBoundariesFrom base ls := by
  induction ls generalizing base with
  | nil => simp [lineBoundariesFrom]
  | cons l rest ih =>
    simp only [List.foldl_cons, Nat.zero_add, lineBoundariesFrom]
    rw [foldl_totalLen_shift rest l.totalLen]
    have htot : base + (l.totalLen + rest.foldl (fun a l => a + l.totalLen) 0) =
        (base + l.contentLen + l.breakLen) + rest.foldl (fun a l => a + l.totalLen) 0 := by
      simp [LineSpec.totalLen, Nat.add_assoc]
    rw [htot]
    have hrest := ih (base + l.contentLen + l.breakLen)
    rw [List.mem_cons] at hrest
    rcases hrest with heq | hmem
    · rw [heq]
      by_cases hbrk : l.breakLen > 0
      · simp only [hbrk, ↓reduceIte, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl (Or.inr (Or.inl trivial)))
      · have hbrk0 : l.breakLen = 0 := by omega
        simp only [hbrk0, Nat.add_zero]
        have hc := clusterOffsetsFrom_end_mem base l.clusters
        rw [List.mem_cons] at hc
        rcases hc with h0 | hc'
        · exact List.mem_cons.mpr (Or.inl h0)
        · exact List.mem_cons_of_mem base (List.mem_append_left _ hc')
    · exact List.mem_cons_of_mem base (List.mem_append_right _ hmem)

private theorem mem_boundaries_le_len {buf : BufferModel} {x : Nat}
    (hwf : buf.wf = true) (hmem : x ∈ buf.boundaries) : x ≤ buf.len := by
  simp only [BufferModel.boundaries, List.mem_cons] at hmem
  rcases hmem with rfl | hrest
  · exact Nat.zero_le _
  · have hpos := linesAllPos_of_wf hwf
    have hb := mem_lineBoundariesFrom_bounds hpos hrest
    simpa [BufferModel.len] using hb.2

private theorem lineBoundsAux_bounds {base : Nat} {ls : List LineSpec} {i : Nat} {lb : LineBounds}
    (h : (lineBoundsAux base ls)[i]? = some lb) :
    base ≤ lb.start ∧ lb.start ≤ lb.contentEnd ∧ lb.contentEnd ≤ lb.end_ ∧
      lb.end_ ≤ base + ls.foldl (fun a l => a + l.totalLen) 0 := by
  induction ls generalizing base i with
  | nil => simp [lineBoundsAux] at h
  | cons l rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_totalLen_shift rest l.totalLen]
    cases i with
    | zero =>
      simp only [lineBoundsAux, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [LineSpec.totalLen]
      omega
    | succ j =>
      simp only [lineBoundsAux, List.getElem?_cons_succ] at h
      have hb := ih h
      have hltot : l.totalLen = l.contentLen + l.breakLen := rfl
      omega

private theorem lineBoundsAux_mono {base : Nat} {ls : List LineSpec} {i j : Nat}
    {lb1 lb2 : LineBounds} (hij : i < j)
    (h1 : (lineBoundsAux base ls)[i]? = some lb1)
    (h2 : (lineBoundsAux base ls)[j]? = some lb2) :
    lb1.end_ ≤ lb2.start := by
  induction ls generalizing base i j with
  | nil => simp [lineBoundsAux] at h1
  | cons l rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [lineBoundsAux, List.getElem?_cons_zero, Option.some.injEq] at h1
        simp only [lineBoundsAux, List.getElem?_cons_succ] at h2
        subst h1
        exact (lineBoundsAux_bounds h2).1
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [lineBoundsAux, List.getElem?_cons_succ] at h1 h2
        exact ih (by omega) h1 h2

private theorem lineBoundsAux_start_end_mem {base : Nat} {ls : List LineSpec} {i : Nat}
    {lb : LineBounds} (h : (lineBoundsAux base ls)[i]? = some lb) :
    lb.start ∈ base :: lineBoundariesFrom base ls ∧
      lb.contentEnd ∈ base :: lineBoundariesFrom base ls ∧
      lb.end_ ∈ base :: lineBoundariesFrom base ls := by
  induction ls generalizing base i with
  | nil => simp [lineBoundsAux] at h
  | cons l rest ih =>
    cases i with
    | zero =>
      simp only [lineBoundsAux, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      refine ⟨List.mem_cons_self, ?_, ?_⟩
      · have hc := clusterOffsetsFrom_end_mem base l.clusters
        rw [List.mem_cons] at hc
        rcases hc with h0 | hc'
        · exact List.mem_cons.mpr (Or.inl h0)
        · apply List.mem_cons_of_mem
          simp only [lineBoundariesFrom]
          apply List.mem_append_left
          by_cases hbrk : l.breakLen > 0
          · simp only [hbrk, ↓reduceIte]
            exact List.mem_append_left _ hc'
          · simp only [hbrk, ↓reduceIte]
            exact hc'
      · by_cases hbrk : l.breakLen > 0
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
    | succ j =>
      simp only [lineBoundsAux, List.getElem?_cons_succ] at h
      have hrec := ih h
      have hlineEndMem : base + l.contentLen + l.breakLen ∈ base :: lineBoundariesFrom base (l :: rest) := by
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
      have lift : ∀ y, y ∈ (base + l.contentLen + l.breakLen) :: lineBoundariesFrom (base + l.contentLen + l.breakLen) rest →
          y ∈ base :: lineBoundariesFrom base (l :: rest) := by
        intro y hy
        rw [List.mem_cons] at hy
        rcases hy with rfl | hy'
        · exact hlineEndMem
        · exact List.mem_cons_of_mem base (List.mem_append_right _ hy')
      exact ⟨lift _ hrec.1, lift _ hrec.2.1, lift _ hrec.2.2⟩

private theorem advanceClusters_mem_lineBoundariesFrom {base : Nat} {ls : List LineSpec}
    {i col : Nat} {l : LineSpec} {lb : LineBounds}
    (hl : ls[i]? = some l) (hlb : (lineBoundsAux base ls)[i]? = some lb) :
    advanceClusters lb.start col l.clusters ∈ base :: lineBoundariesFrom base ls := by
  induction ls generalizing base i with
  | nil => simp at hl
  | cons hd rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hl
      simp only [lineBoundsAux, List.getElem?_cons_zero, Option.some.injEq] at hlb
      subst hl; subst hlb
      have ha := advanceClusters_mem base col hd.clusters
      rw [List.mem_cons] at ha
      rcases ha with h0 | ha'
      · exact List.mem_cons.mpr (Or.inl h0)
      · apply List.mem_cons_of_mem
        simp only [lineBoundariesFrom]
        apply List.mem_append_left
        by_cases hbrk : hd.breakLen > 0
        · simp only [hbrk, ↓reduceIte]
          exact List.mem_append_left _ ha'
        · simp only [hbrk, ↓reduceIte]
          exact ha'
    | succ j =>
      simp only [List.getElem?_cons_succ] at hl
      simp only [lineBoundsAux, List.getElem?_cons_succ] at hlb
      have hrec := ih hl hlb
      have hlineEndMem : base + hd.contentLen + hd.breakLen ∈ base :: lineBoundariesFrom base (hd :: rest) := by
        have h0 := lineBoundsAux_start_end_mem (base := base) (ls := hd :: rest) (i := 0)
          (lb := { start := base, contentEnd := base + hd.contentLen, end_ := base + hd.contentLen + hd.breakLen })
          (by simp [lineBoundsAux])
        exact h0.2.2
      rw [List.mem_cons] at hrec
      rcases hrec with heq | hmem
      · rw [heq]; exact hlineEndMem
      · exact List.mem_cons_of_mem base (List.mem_append_right _ hmem)

private theorem lineBoundsAux_len_eq (base : Nat) (ls : List LineSpec) :
    (lineBoundsAux base ls).length = ls.length := by
  induction ls generalizing base with
  | nil => rfl
  | cons l rest ih =>
    simp only [lineBoundsAux, List.length_cons, ih]

private theorem lineBoundsAux_contentLen_eq {base : Nat} {ls : List LineSpec} {i : Nat}
    {l : LineSpec} {lb : LineBounds}
    (hl : ls[i]? = some l) (hlb : (lineBoundsAux base ls)[i]? = some lb) :
    lb.contentEnd = lb.start + l.contentLen := by
  induction ls generalizing base i with
  | nil => simp at hl
  | cons hd rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hl
      simp only [lineBoundsAux, List.getElem?_cons_zero, Option.some.injEq] at hlb
      subst hl; subst hlb; rfl
    | succ j =>
      simp only [List.getElem?_cons_succ] at hl
      simp only [lineBoundsAux, List.getElem?_cons_succ] at hlb
      exact ih hl hlb

private theorem crlf_not_mem_lineBoundariesFrom {base : Nat} {ls : List LineSpec}
    {i : Nat} {l : LineSpec} {lb : LineBounds}
    (hpos : ls.all (fun x => x.clusters.all (· > 0)) = true)
    (hl : ls[i]? = some l) (hlb : (lineBoundsAux base ls)[i]? = some lb)
    (hbrk : l.breakLen = 2) :
    lb.contentEnd + 1 ∉ base :: lineBoundariesFrom base ls := by
  induction ls generalizing base i with
  | nil => simp at hl
  | cons hd rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hpos
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hl
      simp only [lineBoundsAux, List.getElem?_cons_zero, Option.some.injEq] at hlb
      subst hl; subst hlb
      intro hmem
      simp only [lineBoundariesFrom, hbrk, Nat.zero_lt_succ, ↓reduceIte,
        List.mem_cons, List.mem_append] at hmem
      have hce : hd.contentLen = hd.clusters.foldl (· + ·) 0 := rfl
      rcases hmem with h0 | (hc | he) | hrest
      · omega
      · have hb := mem_clusterOffsetsFrom_bounds hpos.1 hc
        omega
      · rcases he with he | he
        · omega
        · cases he
      · have hb := mem_lineBoundariesFrom_bounds hpos.2 hrest
        omega
    | succ j =>
      simp only [List.getElem?_cons_succ] at hl
      simp only [lineBoundsAux, List.getElem?_cons_succ] at hlb
      have hlb_ge := (lineBoundsAux_bounds hlb).1
      have hlb_ce := (lineBoundsAux_bounds hlb).2.1
      have hrec := ih hpos.2 hl hlb
      have hce : hd.contentLen = hd.clusters.foldl (· + ·) 0 := rfl
      intro hmem
      simp only [lineBoundariesFrom, List.mem_cons, List.mem_append] at hmem
      rcases hmem with h0 | hfirst | hrest
      · omega
      · split at hfirst
        · rw [List.mem_append, List.mem_singleton] at hfirst
          rcases hfirst with hc | he
          · have hb := mem_clusterOffsetsFrom_bounds hpos.1 hc
            omega
          · omega
        · have hb := mem_clusterOffsetsFrom_bounds hpos.1 hfirst
          omega
      · exact hrec (List.mem_cons_of_mem _ hrest)

private theorem lineOfAux_mono {lbs : List LineBounds} {idx a b : Nat} (hab : a ≤ b) :
    lineOfAux idx a lbs ≤ lineOfAux idx b lbs := by
  induction lbs generalizing idx with
  | nil => simp [lineOfAux]
  | cons lb rest ih =>
    cases rest with
    | nil => simp [lineOfAux]
    | cons lb2 rest2 =>
      simp only [lineOfAux]
      split
      · split
        · exact Nat.le_refl _
        · have hstep : ∀ k l x, k ≤ lineOfAux k x l := by
            intro k l x
            induction l generalizing k with
            | nil => simp [lineOfAux]
            | cons _ r ihr =>
              cases r with
              | nil => simp [lineOfAux]
              | cons _ _ =>
                simp only [lineOfAux]
                split
                · exact Nat.le_refl _
                · have := ihr (k + 1); omega
          have := hstep (idx + 1) (lb2 :: rest2) b
          omega
      · split
        · omega
        · exact ih

private theorem rangesSorted_filterMap {buf : BufferModel} {toLineEnd : Bool} {left right : Nat}
    {idxs : List Nat}
    (hinc : idxs.Pairwise (· < ·)) :
    let f := fun line =>
      match buf.offsetAtGraphemeColumn line left,
            buf.offsetAtGraphemeColumn line right,
            buf.lineContentRange line,
            buf.lineRange line with
      | some s, some rEnd, some cr, some _ =>
        let e := if toLineEnd then cr.end_ else rEnd
        if s < e then some { start := s, end_ := e } else none
      | _, _, _, _ => none
    rangesSortedNonOverlapping (idxs.filterMap f) = true := by
  intro f
  have hmem_lb : ∀ line r, f line = some r →
      ∃ lb, buf.lineBounds[line]? = some lb ∧ lb.start ≤ r.start ∧ r.end_ ≤ lb.contentEnd := by
    intro line r hf
    dsimp only [f] at hf
    simp only [BufferModel.offsetAtGraphemeColumn, BufferModel.lineContentRange,
      BufferModel.lineRange] at hf
    cases hlb : buf.lineBounds[line]? with
    | none => simp [hlb] at hf
    | some lb =>
      cases hl : buf.lines[line]? with
      | none => simp [hlb, hl] at hf
      | some l =>
        have hce := lineBoundsAux_contentLen_eq hl hlb
        have hce' : l.contentLen = l.clusters.foldl (· + ·) 0 := rfl
        have hs := advanceClusters_bounds lb.start left l.clusters
        have hr := advanceClusters_bounds lb.start right l.clusters
        cases toLineEnd with
        | true =>
          simp only [hlb, hl, Option.map_some, ↓reduceIte] at hf
          split at hf
          · injection hf with hf
            subst hf
            dsimp only
            exact ⟨lb, rfl, hs.1, Nat.le_refl _⟩
          · cases hf
        | false =>
          simp only [hlb, hl, Option.map_some, Bool.false_eq_true, ↓reduceIte] at hf
          split at hf
          · injection hf with hf
            subst hf
            dsimp only
            exact ⟨lb, rfl, hs.1, by omega⟩
          · cases hf
  have hpair : (idxs.filterMap f).Pairwise (fun r1 r2 => r1.end_ ≤ r2.start) := by
    induction idxs with
    | nil => simp
    | cons i rest ih =>
      rw [List.pairwise_cons] at hinc
      simp only [List.filterMap_cons]
      cases hfi : f i with
      | none => exact ih hinc.2
      | some r1 =>
        rw [List.pairwise_cons]
        refine ⟨?_, ih hinc.2⟩
        intro r2 hr2
        rw [List.mem_filterMap] at hr2
        rcases hr2 with ⟨j, hj, hfj⟩
        have hij := hinc.1 j hj
        rcases hmem_lb i r1 hfi with ⟨lb1, hlb1, _, h1e⟩
        rcases hmem_lb j r2 hfj with ⟨lb2, hlb2, h2s, _⟩
        have hle := lineBoundsAux_mono hij hlb1 hlb2
        have hce1 := (lineBoundsAux_bounds hlb1).2.2.1
        omega
  have to_sorted : ∀ rs : List ByteRange,
      rs.Pairwise (fun r1 r2 => r1.end_ ≤ r2.start) → rangesSortedNonOverlapping rs = true := by
    intro rs hp
    induction rs with
    | nil => rfl
    | cons r1 rest ih =>
      cases rest with
      | nil => rfl
      | cons r2 rest2 =>
        rw [List.pairwise_cons] at hp
        have h12 := hp.1 r2 List.mem_cons_self
        simp only [rangesSortedNonOverlapping, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h12, ih hp.2⟩
  exact to_sorted _ hpair

private theorem range_map_pairwise (start len : Nat) :
    ((List.range len).map (· + start)).Pairwise (· < ·) := by
  have h1 : (List.range len).Pairwise (· < ·) := List.pairwise_lt_range
  rw [List.pairwise_map]
  exact h1.imp (fun {a b} h => by omega)

theorem boundaries_include_endpoints_proof : BoundariesIncludeEndpoints := by
  intro buf _
  refine ⟨?_, ?_⟩
  · simp [BufferModel.isGraphemeBoundary, BufferModel.boundaries]
  · simp only [BufferModel.isGraphemeBoundary, List.contains_iff_mem, BufferModel.boundaries]
    simpa [BufferModel.len] using lineBoundariesFrom_end_mem 0 buf.lines

theorem crlf_never_split_proof : CrlfNeverSplit := by
  intro buf i l lb hwf hl hlb hbrk
  have hpos := linesAllPos_of_wf hwf
  have hnot := crlf_not_mem_lineBoundariesFrom hpos hl hlb hbrk
  simp only [BufferModel.isGraphemeBoundary, Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
  exact hnot

theorem snap_back_is_boundary_proof : SnapBackIsBoundary := by
  intro buf o _
  have h0mem : 0 ∈ buf.boundaries.filter (fun b => b ≤ min o buf.len) := by
    rw [List.mem_filter]
    exact ⟨by simp [BufferModel.boundaries], by simp⟩
  cases hlast : (buf.boundaries.filter (fun b => b ≤ min o buf.len)).getLast? with
  | none =>
    have hnil := List.getLast?_eq_none_iff.mp hlast
    rw [hnil] at h0mem
    cases h0mem
  | some b =>
    have hbmem := List.mem_of_getLast? hlast
    rw [List.mem_filter] at hbmem
    simp only [BufferModel.snapToGraphemeBoundary, hlast, Option.getD_some,
      BufferModel.isGraphemeBoundary, List.contains_iff_mem]
    exact ⟨hbmem.1, of_decide_eq_true hbmem.2⟩

theorem selection_char_includes_end_cluster_proof : SelectionCharIncludesEndCluster .correct := by
  intro buf anchor head hwf ha hh hlt
  have hlenMem : buf.len ∈ buf.boundaries := by
    have := (boundaries_include_endpoints_proof buf hwf).2
    simpa [BufferModel.isGraphemeBoundary, List.contains_iff_mem] using this
  cases hfind : buf.boundaries.find? (fun b => max anchor head < b) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind buf.len hlenMem
    simp [hlt] at hnone
  | some b' =>
    have hgt : max anchor head < b' :=
      of_decide_eq_true (List.find?_some (p := fun b => decide (max anchor head < b)) hfind)
    refine ⟨{ start := min anchor head, end_ := b' }, ?_, rfl, ?_, hgt⟩
    · simp [selectionRangesWith, SelectionPolicy.correct, ha, hh, BufferModel.graphemeAfter,
        BufferModel.nextGraphemeBoundary, hfind]
    · simp [BufferModel.graphemeAfter, BufferModel.nextGraphemeBoundary, hfind]

theorem selection_block_excludes_line_breaks_and_empty_proof :
    SelectionBlockExcludesLineBreaksAndEmpty .correct := by
  intro buf anchor head toLineEnd rs _ hres r hr
  simp only [selectionRangesWith, SelectionPolicy.correct, Bool.true_and] at hres
  split at hres
  · cases hres
  · injection hres with hres
    subst hres
    rw [List.mem_filterMap] at hr
    rcases hr with ⟨line, _, hline⟩
    simp only [BufferModel.offsetAtGraphemeColumn, BufferModel.lineContentRange,
      BufferModel.lineRange] at hline
    cases hlb : buf.lineBounds[line]? with
    | none => simp [hlb] at hline
    | some lb =>
      cases hl : buf.lines[line]? with
      | none => simp [hlb, hl] at hline
      | some l =>
        have hce := lineBoundsAux_contentLen_eq hl hlb
        have hce' : l.contentLen = l.clusters.foldl (· + ·) 0 := rfl
        have hs := advanceClusters_bounds lb.start (min (buf.graphemeColumn anchor) (buf.graphemeColumn head)) l.clusters
        have hrr := advanceClusters_bounds lb.start (max (buf.graphemeColumn anchor) (buf.graphemeColumn head) + 1) l.clusters
        cases toLineEnd with
        | true =>
          simp only [hlb, hl, Option.map_some, ↓reduceIte] at hline
          split at hline
          · rename_i hlt
            injection hline with hr_eq
            subst hr_eq
            exact ⟨hlt, lb, List.mem_of_getElem? hlb, hs.1, Nat.le_refl _⟩
          · cases hline
        | false =>
          simp only [hlb, hl, Option.map_some, Bool.false_eq_true, ↓reduceIte] at hline
          split at hline
          · rename_i hlt
            injection hline with hr_eq
            subst hr_eq
            dsimp only
            exact ⟨hlt, lb, List.mem_of_getElem? hlb, hs.1, by omega⟩
          · cases hline

theorem selection_ranges_well_formed_proof : SelectionRangesWellFormed .correct := by
  intro buf sel rs hwf hres
  simp only [selectionRangesWith, SelectionPolicy.correct, Bool.true_and] at hres
  split at hres
  · cases hres
  · rename_i hok
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hok
    have ha_mem : sel.anchor ∈ buf.boundaries := by
      simpa [BufferModel.isGraphemeBoundary, List.contains_iff_mem] using hok.1
    have hh_mem : sel.head ∈ buf.boundaries := by
      simpa [BufferModel.isGraphemeBoundary, List.contains_iff_mem] using hok.2
    have ha_le := mem_boundaries_le_len hwf ha_mem
    have hh_le := mem_boundaries_le_len hwf hh_mem
    have hlow_mem : min sel.anchor sel.head ∈ buf.boundaries := by
      by_cases h : sel.anchor ≤ sel.head
      · simp [Nat.min_eq_left h, ha_mem]
      · simp [Nat.min_eq_right (Nat.le_of_not_le h), hh_mem]
    have hhigh_mem : max sel.anchor sel.head ∈ buf.boundaries := by
      by_cases h : sel.anchor ≤ sel.head
      · simp [Nat.max_eq_right h, hh_mem]
      · simp [Nat.max_eq_left (Nat.le_of_not_le h), ha_mem]
    cases hk : sel.kind with
    | exclusive =>
      simp only [hk] at hres
      injection hres with hres
      subst hres
      refine ⟨fun r hr => ?_, rfl⟩
      simp only [List.mem_singleton] at hr
      subst hr
      dsimp only
      refine ⟨by omega, by omega, ?_, ?_⟩
      · simpa [BufferModel.isGraphemeBoundary, List.contains_iff_mem] using hlow_mem
      · simpa [BufferModel.isGraphemeBoundary, List.contains_iff_mem] using hhigh_mem
    | visual vk =>
      cases vk with
      | char =>
        simp only [hk, ↓reduceIte] at hres
        injection hres with hres
        subst hres
        refine ⟨fun r hr => ?_, rfl⟩
        simp only [List.mem_singleton] at hr
        subst hr
        dsimp only
        simp only [BufferModel.graphemeAfter, BufferModel.nextGraphemeBoundary]
        cases hfind : buf.boundaries.find? (fun b => max sel.anchor sel.head < b) with
        | none =>
          simp only [Option.getD_none]
          refine ⟨by omega, by omega, ?_, ?_⟩
          · simpa [BufferModel.isGraphemeBoundary, List.contains_iff_mem] using hlow_mem
          · simpa [BufferModel.isGraphemeBoundary, List.contains_iff_mem] using hhigh_mem
        | some b' =>
          simp only [Option.getD_some]
          have hb'_mem := List.mem_of_find?_eq_some hfind
          have hb'_gt : max sel.anchor sel.head < b' :=
            of_decide_eq_true (List.find?_some (p := fun b => decide (max sel.anchor sel.head < b)) hfind)
          have hb'_le := mem_boundaries_le_len hwf hb'_mem
          refine ⟨by omega, hb'_le, ?_, ?_⟩
          · simpa [BufferModel.isGraphemeBoundary, List.contains_iff_mem] using hlow_mem
          · simpa [BufferModel.isGraphemeBoundary, List.contains_iff_mem] using hb'_mem
      | line =>
        simp only [hk, BufferModel.lineRange] at hres
        cases hlb1 : buf.lineBounds[buf.lineOf (min sel.anchor sel.head)]? with
        | none => simp [hlb1] at hres
        | some lb1 =>
          cases hlb2 : buf.lineBounds[buf.lineOf (max sel.anchor sel.head)]? with
          | none => simp [hlb1, hlb2] at hres
          | some lb2 =>
            simp only [hlb1, hlb2, Option.map_some] at hres
            injection hres with hres
            subst hres
            refine ⟨fun r hr => ?_, rfl⟩
            simp only [List.mem_singleton] at hr
            subst hr
            dsimp only
            have hb1 := lineBoundsAux_bounds hlb1
            have hb2 := lineBoundsAux_bounds hlb2
            have hm1 := lineBoundsAux_start_end_mem hlb1
            have hm2 := lineBoundsAux_start_end_mem hlb2
            have hle_line : buf.lineOf (min sel.anchor sel.head) ≤ buf.lineOf (max sel.anchor sel.head) :=
              lineOfAux_mono (by omega)
            have hstart_le_end : lb1.start ≤ lb2.end_ := by
              by_cases heq : buf.lineOf (min sel.anchor sel.head) = buf.lineOf (max sel.anchor sel.head)
              · rw [heq] at hlb1
                rw [hlb1] at hlb2
                injection hlb2 with hlb_eq
                subst hlb_eq
                omega
              · have hlt_line : buf.lineOf (min sel.anchor sel.head) < buf.lineOf (max sel.anchor sel.head) :=
                  by omega
                have hmono := lineBoundsAux_mono hlt_line hlb1 hlb2
                omega
            refine ⟨hstart_le_end, by simpa [BufferModel.len] using hb2.2.2.2, ?_, ?_⟩
            · simpa [BufferModel.isGraphemeBoundary, List.contains_iff_mem, BufferModel.boundaries] using hm1.1
            · simpa [BufferModel.isGraphemeBoundary, List.contains_iff_mem, BufferModel.boundaries] using hm2.2.2
      | block toLineEnd =>
        simp only [hk, ↓reduceIte] at hres
        injection hres with hres
        subst hres
        constructor
        · intro r hr
          rw [List.mem_filterMap] at hr
          rcases hr with ⟨line, _, hline⟩
          simp only [BufferModel.offsetAtGraphemeColumn, BufferModel.lineContentRange,
            BufferModel.lineRange] at hline
          cases hlb : buf.lineBounds[line]? with
          | none => simp [hlb] at hline
          | some lb =>
            cases hl : buf.lines[line]? with
            | none => simp [hlb, hl] at hline
            | some l =>
              have hce := lineBoundsAux_contentLen_eq hl hlb
              have hce' : l.contentLen = l.clusters.foldl (· + ·) 0 := rfl
              have hb := lineBoundsAux_bounds hlb
              have hm := lineBoundsAux_start_end_mem hlb
              have hs_mem := advanceClusters_mem_lineBoundariesFrom (col := min (buf.graphemeColumn sel.anchor) (buf.graphemeColumn sel.head)) hl hlb
              have hr_mem := advanceClusters_mem_lineBoundariesFrom (col := max (buf.graphemeColumn sel.anchor) (buf.graphemeColumn sel.head) + 1) hl hlb
              have hrb := advanceClusters_bounds lb.start (max (buf.graphemeColumn sel.anchor) (buf.graphemeColumn sel.head) + 1) l.clusters
              have hlen_ge : lb.end_ ≤ buf.len := by simpa [BufferModel.len] using hb.2.2.2
              cases toLineEnd with
              | true =>
                simp only [hlb, hl, Option.map_some, ↓reduceIte] at hline
                split at hline
                · rename_i hlt
                  injection hline with hr_eq
                  subst hr_eq
                  dsimp only
                  refine ⟨by omega, by omega, ?_, ?_⟩
                  · simpa [BufferModel.isGraphemeBoundary, List.contains_iff_mem, BufferModel.boundaries] using hs_mem
                  · simpa [BufferModel.isGraphemeBoundary, List.contains_iff_mem, BufferModel.boundaries] using hm.2.1
                · cases hline
              | false =>
                simp only [hlb, hl, Option.map_some, Bool.false_eq_true, ↓reduceIte] at hline
                split at hline
                · rename_i hlt
                  injection hline with hr_eq
                  subst hr_eq
                  dsimp only
                  refine ⟨by omega, by omega, ?_, ?_⟩
                  · simpa [BufferModel.isGraphemeBoundary, List.contains_iff_mem, BufferModel.boundaries] using hs_mem
                  · simpa [BufferModel.isGraphemeBoundary, List.contains_iff_mem, BufferModel.boundaries] using hr_mem
                · cases hline
        · exact rangesSorted_filterMap (range_map_pairwise _ _)

end AnthologyVim
