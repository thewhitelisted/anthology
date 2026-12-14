import AnthologyVim.UnitTheorems

namespace AnthologyVim

private theorem wb_zero (ws : List Nat) : widthBefore ws 0 = 0 := by
  simp [widthBefore]

private theorem wb_nil (i : Nat) : widthBefore [] i = 0 := by
  simp [widthBefore]

private theorem wb_succ (w : Nat) (rest : List Nat) (i : Nat) :
    widthBefore (w :: rest) (i + 1) = w + widthBefore rest i := by
  simp only [widthBefore, List.take_succ_cons, List.foldl_cons, Nat.zero_add]
  exact foldl_add_shift _ w

private theorem wb_full (ws : List Nat) : widthBefore ws ws.length = ws.foldl (· + ·) 0 := by
  simp [widthBefore]

private theorem wb_le_mono : ∀ (ws : List Nat) (i j : Nat), i ≤ j → widthBefore ws i ≤ widthBefore ws j
  | [], i, j, _ => by simp [wb_nil]
  | w :: rest, 0, j, _ => by simp [wb_zero]
  | w :: rest, i + 1, 0, h => by omega
  | w :: rest, i + 1, j + 1, h => by
    rw [wb_succ, wb_succ]
    have := wb_le_mono rest i j (by omega)
    omega

private theorem wb_lt_mono : ∀ (ws : List Nat) (i j : Nat), ws.all (· > 0) = true →
    i < j → j ≤ ws.length → widthBefore ws i < widthBefore ws j
  | [], i, j, _, h, hj => by simp at hj; omega
  | w :: rest, 0, j + 1, hp, _, _ => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [wb_zero, wb_succ]
    omega
  | w :: rest, i + 1, j + 1, hp, h, hj => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    rw [wb_succ, wb_succ]
    have := wb_lt_mono rest i j hp.2 (by omega) (by simp at hj; omega)
    omega
  | _ :: _, _, 0, _, h, _ => by omega

private theorem advance_eq_wb : ∀ (base j : Nat) (ws : List Nat),
    advanceClusters base j ws = base + widthBefore ws j
  | base, 0, ws => by simp [advanceClusters, wb_zero]
  | base, j + 1, [] => by simp [advanceClusters, wb_nil]
  | base, j + 1, w :: rest => by
    simp only [advanceClusters]
    rw [advance_eq_wb (base + w) j rest, wb_succ]
    omega

private theorem count_wb : ∀ (base : Nat) (ws : List Nat) (i : Nat), ws.all (· > 0) = true →
    i ≤ ws.length → countClustersBefore base (base + widthBefore ws i) ws = i
  | base, [], i, _, hi => by simp at hi; subst hi; simp [countClustersBefore]
  | base, w :: rest, 0, hp, _ => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [countClustersBefore, wb_zero]
    split
    · omega
    · rfl
  | base, w :: rest, i + 1, hp, hi => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    simp only [countClustersBefore, wb_succ]
    have hle : base + w ≤ base + (w + widthBefore rest i) := by omega
    simp only [hle, ↓reduceIte]
    rw [show base + (w + widthBefore rest i) = base + w + widthBefore rest i by omega]
    rw [count_wb (base + w) rest i hp.2 (by simp at hi; omega)]
    omega

private theorem offsets_prefix : ∀ (base x : Nat) (ws : List Nat),
    x ∈ base :: clusterOffsetsFrom base ws → ∃ i, i ≤ ws.length ∧ x = base + widthBefore ws i
  | base, x, [], h => by
    simp [clusterOffsetsFrom] at h
    exact ⟨0, by simp, by simp [wb_zero, h]⟩
  | base, x, w :: rest, h => by
    simp only [clusterOffsetsFrom, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨0, by simp, by simp [wb_zero, h]⟩
    · obtain ⟨i, hi, hx⟩ := offsets_prefix (base + w) x rest (List.mem_cons.mpr h)
      refine ⟨i + 1, by simp; omega, ?_⟩
      rw [wb_succ, hx]
      omega

private theorem lineBoundsAux_end_eq {base : Nat} {ls : List LineSpec} {i : Nat}
    {l : LineSpec} {lb : LineBounds}
    (hl : ls[i]? = some l) (hlb : (lineBoundsAux base ls)[i]? = some lb) :
    lb.end_ = lb.contentEnd + l.breakLen := by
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

private theorem last_break_zero : ∀ (ls : List LineSpec) (k : Nat) (l : LineSpec),
    linesWF ls = true → k + 1 = ls.length → ls[k]? = some l → l.breakLen = 0
  | [], _, _, h, _, _ => by simp [linesWF] at h
  | [x], k, l, h, hk, hl => by
    simp at hk
    subst hk
    simp at hl
    subst hl
    simp only [linesWF, Bool.and_eq_true, beq_iff_eq] at h
    exact h.2
  | x :: y :: rest, 0, l, _, hk, _ => by simp at hk
  | x :: y :: rest, k + 1, l, h, hk, hl => by
    simp only [linesWF, Bool.and_eq_true] at h
    exact last_break_zero (y :: rest) k l h.2 (by simp at hk ⊢; omega) (by simpa using hl)

private theorem in_line_offsets : ∀ (ls : List LineSpec) (base k x : Nat) (l : LineSpec) (lb : LineBounds),
    ls.all (fun l => l.clusters.all (· > 0)) = true →
    (lineBoundsAux base ls)[k]? = some lb → ls[k]? = some l →
    x ∈ base :: lineBoundariesFrom base ls → lb.start ≤ x → x < lb.end_ →
    x ∈ lb.start :: clusterOffsetsFrom lb.start l.clusters
  | [], _, _, _, _, _, _, hlb, _, _, _, _ => by simp [lineBoundsAux] at hlb
  | hd :: rest, base, 0, x, l, lb, hp, hlb, hl, hx, hs, he => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    simp only [lineBoundsAux, List.getElem?_cons_zero, Option.some.injEq] at hlb
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hl
    subst hlb hl
    simp only at hs he ⊢
    simp only [lineBoundariesFrom, List.mem_cons, List.mem_append] at hx
    rcases hx with hx | hx | hx
    · exact List.mem_cons.mpr (Or.inl hx)
    · split at hx
      · rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · exact List.mem_cons_of_mem _ hx
        · omega
      · exact List.mem_cons_of_mem _ hx
    · have := (mem_lineBoundariesFrom_bounds hp.2 hx).1
      omega
  | hd :: rest, base, k + 1, x, l, lb, hp, hlb, hl, hx, hs, he => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    simp only [lineBoundsAux, List.getElem?_cons_succ] at hlb
    simp only [List.getElem?_cons_succ] at hl
    have hb := lineBoundsAux_bounds hlb
    simp only [lineBoundariesFrom, List.mem_cons, List.mem_append] at hx
    have hstart : x = lb.start → x ∈ lb.start :: clusterOffsetsFrom lb.start l.clusters :=
      fun h => List.mem_cons.mpr (Or.inl h)
    have hcontent : hd.contentLen = hd.clusters.foldl (· + ·) 0 := rfl
    rcases hx with hx | hx | hx
    · exact hstart (by omega)
    · split at hx
      · rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · have := (mem_clusterOffsetsFrom_bounds hp.1 hx).2
          exact hstart (by omega)
        · exact in_line_offsets rest _ k x l lb hp.2 hlb hl (List.mem_cons.mpr (Or.inl hx)) hs he
      · have := (mem_clusterOffsetsFrom_bounds hp.1 hx).2
        exact hstart (by omega)
    · exact in_line_offsets rest _ k x l lb hp.2 hlb hl (List.mem_cons_of_mem _ hx) hs he

theorem word_at_covers_click : WordAtCoversClick .correct := by
  intro b at_ hwf hbd
  have hmem : at_ ∈ b.toBuffer.boundaries := by
    simpa [BufferModel.isGraphemeBoundary] using hbd
  have hle := mem_boundaries_le_len hwf hmem
  have hne : b.toBuffer.lines ≠ [] := by
    intro h
    simp [BufferModel.wf, h, linesWF] at hwf
  have hpos := linesAllPos_of_wf hwf
  obtain ⟨k, lb, hk, hlb, hs, he⟩ :=
    lineOf_lands at_ b.toBuffer.lines 0 0 hne (Nat.zero_le _) (by simpa [BufferModel.len] using hle)
  have hof : b.toBuffer.lineOf at_ = k := by
    simp only [BufferModel.lineOf, BufferModel.lineBounds]
    rw [hk]
    omega
  have hklen : k < b.lines.length := by
    have := (List.getElem?_eq_some_iff.mp hlb).1
    rw [lineBoundsAux_len_eq] at this
    simpa [ClassedBuffer.toBuffer] using this
  obtain ⟨cl, hcl⟩ : ∃ cl, b.lines[k]? = some cl := ⟨b.lines[k], by simp [hklen]⟩
  let ws := cl.clusters.map (·.1)
  let spec : LineSpec := { clusters := ws, breakLen := cl.breakLen }
  have hspec : b.toBuffer.lines[k]? = some spec := by
    simp [ClassedBuffer.toBuffer, hcl, spec, ws]
  have hlbB : b.toBuffer.lineBounds[k]? = some lb := hlb
  have hwpos : ws.all (· > 0) = true := by
    have := List.all_eq_true.mp hpos spec (List.mem_of_getElem? hspec)
    simpa [spec] using this
  have hce : lb.contentEnd = lb.start + ws.foldl (· + ·) 0 :=
    lineBoundsAux_contentLen_eq hspec hlb
  have hend : lb.end_ = lb.contentEnd + cl.breakLen := lineBoundsAux_end_eq hspec hlb
  have hoff : at_ ∈ lb.start :: clusterOffsetsFrom lb.start ws := by
    rcases he with he | ⟨hk1, hat, _⟩
    · have hm : at_ ∈ 0 :: lineBoundariesFrom 0 b.toBuffer.lines := hmem
      exact in_line_offsets _ 0 k at_ spec lb hpos hlb hspec hm hs he
    · have hb0 : cl.breakLen = 0 := last_break_zero _ k spec hwf hk1 hspec
      have := clusterOffsetsFrom_end_mem lb.start ws
      rw [show at_ = lb.start + ws.foldl (· + ·) 0 by omega]
      exact this
  obtain ⟨i, hi, hat⟩ := offsets_prefix lb.start at_ ws hoff
  have hwslen : ws.length = cl.clusters.length := by simp [ws]
  have hbnd : ∀ j, b.toBuffer.isGraphemeBoundary (lb.start + widthBefore ws j) = true := by
    intro j
    have := advanceClusters_mem_lineBoundariesFrom (col := j) hspec hlb
    rw [advance_eq_wb] at this
    simpa [BufferModel.isGraphemeBoundary, BufferModel.boundaries] using this
  have hcount : countClustersBefore 0 (at_ - lb.start) ws = i := by
    rw [show at_ - lb.start = 0 + widthBefore ws i by omega]
    exact count_wb 0 ws i hwpos hi
  have hword : b.wordAtWith .correct at_ =
      some { start := lb.start + (lineWordWith .correct cl.clusters (at_ - lb.start)).start
             end_ := lb.start + (lineWordWith .correct cl.clusters (at_ - lb.start)).end_ } := by
    simp only [ClassedBuffer.wordAtWith, UnitPolicy.correct, hbd, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, hof, hlbB, hcl]
  refine ⟨_, lb, hword, List.mem_of_getElem? hlb, ?_⟩
  simp only [lineWordWith]
  rw [show cl.clusters.map (·.1) = ws from rfl, hcount]
  let cls := cl.clusters.map (·.2.wordClass)
  have hclslen : cls.length = ws.length := by simp [cls, ws]
  by_cases hn : ws.length = 0
  · have hi0 : i = 0 := by omega
    have hnone : cls[(if i < cls.length then i
        else if UnitPolicy.correct.lineEndTakesLastCluster then cls.length - 1 else i)]? = none := by
      apply List.getElem?_eq_none
      split <;> omega
    simp only [cls] at hnone
    rw [hnone]
    simp only
    have hsum : ws.foldl (· + ·) 0 = 0 := by
      have := wb_full ws
      rw [hn, wb_zero] at this
      omega
    have hb0 := hbnd 0
    rw [wb_zero, Nat.add_zero] at hb0
    have hrel : at_ - lb.start = 0 := by rw [hat, hi0, wb_zero]; omega
    rw [hrel, Nat.add_zero]
    refine ⟨by omega, by omega, by rw [hat, hi0, wb_zero]; omega, by omega, by omega, hb0, hb0⟩
  · let hit := if i < cls.length then i else cls.length - 1
    have hhit : hit < cls.length := by
      simp only [hit]
      split <;> omega
    have hhitle : hit ≤ i := by
      simp only [hit]
      split <;> omega
    obtain ⟨c, hc⟩ : ∃ c, cls[hit]? = some c := ⟨cls[hit], by simp [hhit]⟩
    have hsel : (if i < cls.length then i
        else if UnitPolicy.correct.lineEndTakesLastCluster then cls.length - 1 else i) = hit := by
      simp [hit, UnitPolicy.correct]
    simp only [cls] at hsel hc
    rw [hsel, hc]
    simp only
    obtain ⟨h1, h2, h3⟩ := word_run_contains_hit _ hit c hc
    have hlen' : (cl.clusters.map (·.2.wordClass)).length = ws.length := hclslen
    rw [hlen'] at h3
    have hie : i ≤ runEndWith .correct (cl.clusters.map (·.2.wordClass)) hit c := by
      have hv : hit = i ∨ hit + 1 = i := by
        simp only [hit]
        split <;> omega
      omega
    have hsum : ws.foldl (· + ·) 0 = widthBefore ws ws.length := (wb_full ws).symm
    have m1 := wb_le_mono ws _ _ (Nat.le_trans h1 hhitle)
    have m2 := wb_le_mono ws _ _ hie
    have m3 := wb_le_mono ws _ _ h3
    have m4 := wb_lt_mono ws _ _ hwpos (Nat.lt_of_le_of_lt h1 h2) h3
    refine ⟨by omega, by omega, by omega, by omega, by omega, hbnd _, hbnd _⟩

end AnthologyVim
