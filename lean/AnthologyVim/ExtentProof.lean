import AnthologyVim.Extent
import AnthologyVim.UnitWordProof

namespace AnthologyVim

private theorem wb_le_total (ws : List Nat) (m : Nat) : widthBefore ws m ≤ ws.foldl (· + ·) 0 := by
  have h1 := wb_le_mono ws m (m + ws.length) (by omega)
  have h2 : widthBefore ws (m + ws.length) = ws.foldl (· + ·) 0 := by
    simp [widthBefore, List.take_of_length_le (show ws.length ≤ m + ws.length by omega)]
  omega

private theorem boundary_in_line (buf : BufferModel) (o : Nat) (hwf : buf.wf = true)
    (hbd : buf.isGraphemeBoundary o = true) :
    ∃ k lb l i, buf.lineOf o = k ∧ buf.lineBounds[k]? = some lb ∧ buf.lines[k]? = some l ∧
      i ≤ l.clusters.length ∧ o = lb.start + widthBefore l.clusters i ∧
      buf.graphemeColumn o = i ∧
      (o < lb.end_ ∨ (k + 1 = buf.lines.length ∧ o = lb.end_)) := by
  have hmem : o ∈ buf.boundaries := by
    simpa [BufferModel.isGraphemeBoundary] using hbd
  have hle := mem_boundaries_le_len hwf hmem
  have hne : buf.lines ≠ [] := by
    intro h
    simp [BufferModel.wf, h, linesWF] at hwf
  have hpos := linesAllPos_of_wf hwf
  obtain ⟨k, lb, hk, hlb, hs, he⟩ :=
    lineOf_lands o buf.lines 0 0 hne (Nat.zero_le _) (by simpa [BufferModel.len] using hle)
  have hof : buf.lineOf o = k := by
    simp only [BufferModel.lineOf, BufferModel.lineBounds]
    rw [hk]
    omega
  have hklen : k < buf.lines.length := by
    have := (List.getElem?_eq_some_iff.mp hlb).1
    rwa [lineBoundsAux_len_eq] at this
  obtain ⟨l, hl⟩ : ∃ l, buf.lines[k]? = some l := ⟨buf.lines[k], by simp [hklen]⟩
  have hwpos : l.clusters.all (· > 0) = true := List.all_eq_true.mp hpos l (List.mem_of_getElem? hl)
  have hce : lb.contentEnd = lb.start + l.clusters.foldl (· + ·) 0 :=
    lineBoundsAux_contentLen_eq hl hlb
  have hend : lb.end_ = lb.contentEnd + l.breakLen := lineBoundsAux_end_eq hl hlb
  have hoff : o ∈ lb.start :: clusterOffsetsFrom lb.start l.clusters := by
    rcases he with he | ⟨hk1, hat, _⟩
    · have hm : o ∈ 0 :: lineBoundariesFrom 0 buf.lines := hmem
      exact in_line_offsets _ 0 k o l lb hpos hlb hl hm hs he
    · have hb0 : l.breakLen = 0 := last_break_zero _ k l hwf hk1 hl
      have := clusterOffsetsFrom_end_mem lb.start l.clusters
      rw [show o = lb.start + l.clusters.foldl (· + ·) 0 by omega]
      exact this
  obtain ⟨i, hi, hat⟩ := offsets_prefix lb.start o l.clusters hoff
  have hcol : buf.graphemeColumn o = i := by
    simp only [BufferModel.graphemeColumn, hof]
    have hlbB : buf.lineBounds[k]? = some lb := hlb
    rw [hlbB, hl]
    simp only
    rw [hat]
    exact count_wb lb.start l.clusters i hwpos hi
  refine ⟨k, lb, l, i, hof, hlb, hl, hi, hat, hcol, ?_⟩
  rcases he with he | ⟨hk1, hat', _⟩
  · exact Or.inl he
  · exact Or.inr ⟨hk1, hat'⟩

private theorem advanceOnLine_eq (buf : BufferModel) (k col : Nat) (lb : LineBounds) (l : LineSpec)
    (hlb : buf.lineBounds[k]? = some lb) (hl : buf.lines[k]? = some l) :
    buf.advanceOnLine k col = lb.start + widthBefore l.clusters col := by
  simp only [BufferModel.advanceOnLine, hlb, hl]
  exact advance_eq_wb lb.start col l.clusters

private theorem advance_is_boundary (buf : BufferModel) (k col : Nat) (lb : LineBounds) (l : LineSpec)
    (hlb : buf.lineBounds[k]? = some lb) (hl : buf.lines[k]? = some l) :
    buf.isGraphemeBoundary (lb.start + widthBefore l.clusters col) = true := by
  have := advanceClusters_mem_lineBoundariesFrom (col := col) hl hlb
  rw [advance_eq_wb] at this
  simpa [BufferModel.isGraphemeBoundary, BufferModel.boundaries] using this

private theorem line_end_le_len (buf : BufferModel) (k : Nat) (lb : LineBounds)
    (hlb : buf.lineBounds[k]? = some lb) : lb.end_ ≤ buf.len := by
  have := lineBoundsAux_bounds hlb
  simpa [BufferModel.len] using this.2.2.2

private theorem line_of_index (buf : BufferModel) (k : Nat) (hk : k < buf.lines.length) :
    ∃ lb l, buf.lineBounds[k]? = some lb ∧ buf.lines[k]? = some l := by
  have hlen : k < buf.lineBounds.length := by
    simp only [BufferModel.lineBounds]
    rw [lineBoundsAux_len_eq]
    exact hk
  exact ⟨buf.lineBounds[k], buf.lines[k], by simp [hlen], by simp [hk]⟩

theorem extent_round_trip : ExtentRoundTrip .correct := by
  intro buf a b hwf ha hb hab
  obtain ⟨ka, lba, la, i, hka, hlba, hla, hi, hai, hcola, hea⟩ := boundary_in_line buf a hwf ha
  obtain ⟨kb, lbb, lbl, j, hkb, hlbb, hlbl, hj, hbj, hcolb, heb⟩ := boundary_in_line buf b hwf hb
  have hmono : ka ≤ kb := by
    rw [← hka, ← hkb]
    exact lineOfAux_mono hab
  have hwpos : la.clusters.all (· > 0) = true :=
    List.all_eq_true.mp (linesAllPos_of_wf hwf) la (List.mem_of_getElem? hla)
  simp only [recordExtent, extentEndWith, ExtentPolicy.correct, hka, hkb, hcola, hcolb]
  by_cases hsame : kb = ka
  · subst hsame
    have hlbe : lbb = lba := by rw [hlba] at hlbb; exact (Option.some.inj hlbb).symm
    have hle : lbl = la := by rw [hla] at hlbl; exact (Option.some.inj hlbl).symm
    subst hlbe hle
    have hij : i ≤ j := by
      rcases Nat.lt_or_ge j i with hlt | hge
      · have := wb_lt_mono lbl.clusters j i hwpos hlt hi
        omega
      · exact hge
    simp only [Nat.sub_self, ↓reduceIte]
    rw [advanceOnLine_eq buf kb _ lbb lbl hlbb hlbl, show i + (j - i) = j by omega]
    exact hbj.symm
  · have hlt : ka < kb := by omega
    have hpos : kb - ka ≠ 0 := by omega
    have hkblen : kb < buf.lines.length := (List.getElem?_eq_some_iff.mp hlbl).1
    simp only [hsame, hpos, ↓reduceIte, show ka + (kb - ka) = kb by omega, hkblen]
    rw [advanceOnLine_eq buf kb _ lbb lbl hlbb hlbl]
    exact hbj.symm

theorem extent_end_in_buffer : ExtentEndInBuffer .correct := by
  intro buf ext caret hwf hc
  obtain ⟨k, lb, l, i, hk, hlb, hl, hi, hci, hcol, he⟩ := boundary_in_line buf caret hwf hc
  have hce : lb.contentEnd = lb.start + l.clusters.foldl (· + ·) 0 :=
    lineBoundsAux_contentLen_eq hl hlb
  have hend : lb.end_ = lb.contentEnd + l.breakLen := lineBoundsAux_end_eq hl hlb
  have hlen := line_end_le_len buf k lb hlb
  simp only [extentEndWith, ExtentPolicy.correct, hk, hcol, ↓reduceIte, Bool.not_true,
    Bool.false_and, Bool.false_eq_true]
  by_cases h0 : ext.lines = 0
  · simp only [h0, ↓reduceIte]
    rw [advanceOnLine_eq buf k _ lb l hlb hl]
    have m1 := wb_le_mono l.clusters i (i + ext.lastClusters) (by omega)
    have m2 := wb_le_total l.clusters (i + ext.lastClusters)
    exact ⟨by omega, by omega, advance_is_boundary buf k _ lb l hlb hl⟩
  · simp only [h0, ↓reduceIte]
    by_cases ht : k + ext.lines < buf.lines.length
    · simp only [ht, ↓reduceIte]
      obtain ⟨lbt, lt, hlbt, hlt⟩ := line_of_index buf (k + ext.lines) ht
      rw [advanceOnLine_eq buf _ _ lbt lt hlbt hlt]
      have hmono := lineBoundsAux_mono (show k < k + ext.lines by omega) hlb hlbt
      have hlent := line_end_le_len buf _ lbt hlbt
      have hcet : lbt.contentEnd = lbt.start + lt.clusters.foldl (· + ·) 0 :=
        lineBoundsAux_contentLen_eq hlt hlbt
      have hendt : lbt.end_ = lbt.contentEnd + lt.breakLen := lineBoundsAux_end_eq hlt hlbt
      have m1 := wb_le_total l.clusters i
      have m2 := wb_le_total lt.clusters ext.lastClusters
      exact ⟨by omega, by omega, advance_is_boundary buf _ _ lbt lt hlbt hlt⟩
    · simp only [ht, ↓reduceIte]
      have hmem : caret ∈ buf.boundaries := by
        simpa [BufferModel.isGraphemeBoundary] using hc
      exact ⟨mem_boundaries_le_len hwf hmem, Nat.le_refl _,
        (boundaries_include_endpoints_proof buf hwf).2⟩

private theorem wb_min (ws : List Nat) (m : Nat) :
    widthBefore ws m = widthBefore ws (min m ws.length) := by
  rcases Nat.le_total m ws.length with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h]
    simp [widthBefore, List.take_of_length_le h]

theorem single_line_extent_is_clamped : SingleLineExtentIsClamped .correct := by
  intro buf ext caret lb' l' hwf hc h0 hlb' hl'
  obtain ⟨k, lb, l, i, hk, hlb, hl, hi, hci, hcol, he⟩ := boundary_in_line buf caret hwf hc
  rw [hk, hlb] at hlb'
  rw [hk, hl] at hl'
  have hlbe : lb' = lb := (Option.some.inj hlb').symm
  have hle : l' = l := (Option.some.inj hl').symm
  subst hlbe hle
  simp only [extentEndWith, ExtentPolicy.correct, hk, hcol, h0, ↓reduceIte, Bool.not_true,
    Bool.false_and, Bool.false_eq_true]
  rw [advanceOnLine_eq buf k _ lb' l' hlb hl, wb_min]

theorem multi_line_extent_lands_on_target_line : MultiLineExtentLandsOnTargetLine .correct := by
  intro buf ext caret lb l hpos hlb hl
  have ht : buf.lineOf caret + ext.lines < buf.lines.length := (List.getElem?_eq_some_iff.mp hl).1
  simp only [extentEndWith, ExtentPolicy.correct, show ext.lines ≠ 0 by omega, ht, ↓reduceIte,
    Bool.not_true, Bool.false_and, Bool.false_eq_true]
  rw [advanceOnLine_eq buf _ _ lb l hlb hl, wb_min]

theorem extent_clamps_at_buffer_end : ExtentClampsAtBufferEnd .correct := by
  intro buf ext caret hpos hge
  simp only [extentEndWith, ExtentPolicy.correct, show ext.lines ≠ 0 by omega,
    show ¬ buf.lineOf caret + ext.lines < buf.lines.length by omega, ↓reduceIte]

theorem type_over_selection_is_insert : TypeOverSelectionIsInsert .correct := by
  intro buf r n
  simp [typeOverSelectionWith, ExtentPolicy.correct]

theorem type_over_selection_only_while_typing : TypeOverSelectionOnlyWhileTyping .correct := by
  intro buf mode r n hi hr
  cases mode <;> simp_all [typeOverSelectionWith, ExtentPolicy.correct]

theorem repeat_is_one_edit : RepeatIsOneEdit .correct := by
  intro buf ch caret
  simp [repeatExtentWith, ExtentPolicy.correct]

end AnthologyVim
