import AnthologyVim.Spec
import AnthologyVim.SelectionProof
import AnthologyVim.Theorems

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

private theorem snapToGraphemeBoundary_of_mem {buf : BufferModel} {b : Nat}
    (hwf : buf.wf = true) (hb : b ∈ buf.boundaries) :
    buf.snapToGraphemeBoundary b = b := by
  have hle : b ≤ buf.len := mem_boundaries_le_len hwf hb
  have hmin : min b buf.len = b := Nat.min_eq_left hle
  obtain ⟨m, hlast, _, hpm, hmax⟩ :=
    getLast?_filter_of_pairwise (fun y => decide (y ≤ b)) (pairwise_boundaries hwf) hb
      (decide_eq_true (Nat.le_refl b))
  have hbm : b ≤ m := hmax b hb (decide_eq_true (Nat.le_refl b))
  have hmb : m ≤ b := of_decide_eq_true hpm
  have heq : m = b := by omega
  subst heq
  simp [BufferModel.snapToGraphemeBoundary, hmin, hlast]

private theorem prevGraphemeBoundary_spec {buf : BufferModel} {a t : Nat}
    (hwf : buf.wf = true) (ha : a ∈ buf.boundaries) (hat : a < t) :
    ∃ r, buf.prevGraphemeBoundary t = some r ∧ r ∈ buf.boundaries ∧ a ≤ r ∧ r < t ∧
      ∀ y ∈ buf.boundaries, y < t → y ≤ r := by
  obtain ⟨r, hlast, hrmem, hpr, hmax⟩ :=
    getLast?_filter_of_pairwise (fun y => decide (y < t)) (pairwise_boundaries hwf) ha
      (decide_eq_true hat)
  refine ⟨r, hlast, hrmem, hmax a ha (decide_eq_true hat), of_decide_eq_true hpr,
    fun y hy hyt => hmax y hy (decide_eq_true hyt)⟩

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

private theorem lineOfAux_lt_end {lbs : List LineBounds} {idx o : Nat}
    (hlt : lineOfAux idx o lbs + 1 < idx + lbs.length) :
    ∃ lb, lbs[lineOfAux idx o lbs - idx]? = some lb ∧ o < lb.end_ := by
  induction lbs generalizing idx with
  | nil => simp [lineOfAux] at hlt; omega
  | cons lb rest ih =>
    cases rest with
    | nil => simp [lineOfAux] at hlt
    | cons lb2 rest2 =>
      simp only [lineOfAux] at hlt ⊢
      split at hlt
      · rename_i ho
        simp only [ho, ↓reduceIte, Nat.sub_self, List.getElem?_cons_zero]
        exact ⟨lb, rfl, ho⟩
      · rename_i ho
        simp only [ho, ↓reduceIte]
        have hge := lineOfAux_ge (idx + 1) o (lb2 :: rest2)
        have hlt' : lineOfAux (idx + 1) o (lb2 :: rest2) + 1 < (idx + 1) + (lb2 :: rest2).length := by
          simp only [List.length_cons] at hlt ⊢; omega
        obtain ⟨lb', hget, ho'⟩ := ih hlt'
        have hsub : lineOfAux (idx + 1) o (lb2 :: rest2) - idx =
            (lineOfAux (idx + 1) o (lb2 :: rest2) - (idx + 1)) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ]
        exact ⟨lb', hget, ho'⟩

private theorem lineOf_eq_of_between {buf : BufferModel} {t r : Nat} {lb : LineBounds}
    (hlb : buf.lineBounds[buf.lineOf t]? = some lb) (hlo : lb.start ≤ r) (hhi : r ≤ t) :
    buf.lineOf r = buf.lineOf t := by
  have hle : buf.lineOf r ≤ buf.lineOf t := lineOfAux_mono hhi
  by_cases heq : buf.lineOf r = buf.lineOf t
  · exact heq
  · have hlt : buf.lineOf r < buf.lineOf t := by omega
    have htlen : buf.lineOf t < buf.lineBounds.length := by
      cases h : buf.lineBounds[buf.lineOf t]? with
      | none => rw [h] at hlb; cases hlb
      | some _ => exact (List.getElem?_eq_some_iff.mp h).1
    have hlt' : lineOfAux 0 r buf.lineBounds + 1 < 0 + buf.lineBounds.length := by
      simp only [BufferModel.lineOf] at hlt htlen ⊢; omega
    obtain ⟨lbj, hlbj, hrend⟩ := lineOfAux_lt_end hlt'
    simp only [Nat.sub_zero] at hlbj
    have hmono := lineBoundsAux_mono hlt hlbj hlb
    omega

private theorem mem_lineBoundariesFrom_iff_line {base : Nat} {ls : List LineSpec}
    {i : Nat} {l : LineSpec} {lb : LineBounds} {x : Nat}
    (hpos : ls.all (fun y => y.clusters.all (· > 0)) = true)
    (hl : ls[i]? = some l) (hlb : (lineBoundsAux base ls)[i]? = some lb)
    (hlo : lb.start ≤ x) (hhi : x ≤ lb.contentEnd) :
    x ∈ base :: lineBoundariesFrom base ls ↔ x ∈ lb.start :: clusterOffsetsFrom lb.start l.clusters := by
  induction ls generalizing base i with
  | nil => simp at hl
  | cons hd rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hpos
    have hce : hd.contentLen = hd.clusters.foldl (· + ·) 0 := rfl
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hl
      simp only [lineBoundsAux, List.getElem?_cons_zero, Option.some.injEq] at hlb
      subst hl; subst hlb
      dsimp only at hlo hhi
      simp only [lineBoundariesFrom, List.mem_cons, List.mem_append]
      constructor
      · intro hx
        rcases hx with rfl | hfirst | hrest
        · exact Or.inl rfl
        · split at hfirst
          · rename_i hbrk
            rw [List.mem_append, List.mem_singleton] at hfirst
            rcases hfirst with hc | heq
            · exact Or.inr hc
            · omega
          · exact Or.inr hfirst
        · have hb := (mem_lineBoundariesFrom_bounds hpos.2 hrest).1
          omega
      · intro hx
        rcases hx with rfl | hc
        · exact Or.inl rfl
        · right; left
          split
          · exact List.mem_append_left _ hc
          · exact hc
    | succ j =>
      simp only [List.getElem?_cons_succ] at hl
      simp only [lineBoundsAux, List.getElem?_cons_succ] at hlb
      have hge := (lineBoundsAux_bounds hlb).1
      rw [← ih hpos.2 hl hlb]
      simp only [lineBoundariesFrom, List.mem_cons, List.mem_append]
      constructor
      · intro hx
        rcases hx with rfl | hfirst | hrest
        · left; omega
        · split at hfirst
          · rw [List.mem_append, List.mem_singleton] at hfirst
            rcases hfirst with hc | heq
            · have hb := (mem_clusterOffsetsFrom_bounds hpos.1 hc).2
              left; omega
            · exact Or.inl heq
          · have hb := (mem_clusterOffsetsFrom_bounds hpos.1 hfirst).2
            left; omega
        · exact Or.inr hrest
      · intro hx
        rcases hx with rfl | hrest
        · by_cases hbrk : hd.breakLen > 0
          · right; left
            simp only [hbrk, ↓reduceIte, List.mem_append, List.mem_singleton]
            exact Or.inr trivial
          · have hbrk0 : hd.breakLen = 0 := by omega
            have hc := clusterOffsetsFrom_end_mem base hd.clusters
            rw [List.mem_cons] at hc
            rcases hc with h0 | hc'
            · left; omega
            · right; left
              simp only [hbrk, ↓reduceIte]
              simpa [hbrk0, hce] using hc'
        · exact Or.inr (Or.inr hrest)

private theorem countClustersBefore_eq_filter_length {base o : Nat} {ws : List Nat}
    (hpos : ws.all (· > 0) = true) :
    countClustersBefore base o ws = ((clusterOffsetsFrom base ws).filter (· ≤ o)).length := by
  induction ws generalizing base with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hpos
    simp only [countClustersBefore, clusterOffsetsFrom, List.filter_cons]
    by_cases hle : base + w ≤ o
    · simp only [hle, ↓reduceIte, decide_true, List.length_cons, ih hpos.2]
      omega
    · simp only [hle, ↓reduceIte, decide_false]
      have hnil : (clusterOffsetsFrom (base + w) rest).filter (· ≤ o) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        have hgt := (mem_clusterOffsetsFrom_bounds hpos.2 hy).1
        simp only [decide_eq_true_eq]
        omega
      rw [hnil]
      rfl

private theorem filter_length_step_of_pairwise {cs : List Nat} {r t : Nat}
    (hpw : cs.Pairwise (· < ·)) (hrt : r < t) (hgap : ∀ y ∈ cs, y < t → y ≤ r) :
    (cs.filter (· ≤ r)).length + (if cs.contains t then 1 else 0) = (cs.filter (· ≤ t)).length := by
  induction cs with
  | nil => simp
  | cons a rest ih =>
    rw [List.pairwise_cons] at hpw
    have hgap' : ∀ y ∈ rest, y < t → y ≤ r := fun y hy => hgap y (List.mem_cons_of_mem a hy)
    by_cases hlt : a < t
    · have har : a ≤ r := hgap a List.mem_cons_self hlt
      have hat : a ≤ t := by omega
      have hcont : (a :: rest).contains t = rest.contains t := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.contains_iff_mem, List.mem_cons]
        constructor
        · rintro (rfl | hmem)
          · omega
          · exact hmem
        · exact Or.inr
      simp only [List.filter_cons, decide_eq_true har, decide_eq_true hat, ↓reduceIte,
        List.length_cons, hcont]
      have := ih hpw.2 hgap'
      omega
    · by_cases heq : a = t
      · subst heq
        have hnar : ¬ (a ≤ r) := by omega
        have hcont : (a :: rest).contains a = true := List.contains_iff_mem.mpr List.mem_cons_self
        have hnil_r : rest.filter (· ≤ r) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          have := hpw.1 y hy
          simp only [decide_eq_true_eq]; omega
        have hnil_a : rest.filter (· ≤ a) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          have := hpw.1 y hy
          simp only [decide_eq_true_eq]; omega
        simp [hnar, hnil_r, hnil_a]
      · have hgt : t < a := by omega
        have hnar : ¬ (a ≤ r) := by omega
        have hnat : ¬ (a ≤ t) := by omega
        have hnotmem : t ∉ rest := fun hmem => by have := hpw.1 t hmem; omega
        have hne : t ≠ a := by omega
        have hnil_r : rest.filter (· ≤ r) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          have := hpw.1 y hy
          simp only [decide_eq_true_eq]; omega
        have hnil_t : rest.filter (· ≤ t) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          have := hpw.1 y hy
          simp only [decide_eq_true_eq]; omega
        simp [hnar, hnat, hnil_r, hnil_t, hnotmem, hne]

theorem esc_stays_at_line_start : EscStaysAtLineStart .correct := by
  intro buf t lb hwf heq
  rcases hwf with ⟨_, hlb, _⟩
  have hls : buf.lineStartAt t = lb.start := by
    simp [BufferModel.lineStartAt, hlb]
  simp [escLandWith, EscCaretPolicy.correct, hls, ← heq]

theorem esc_lands_one_cluster_back : EscLandsOneClusterBack .correct := by
  intro buf t lb ⟨hwf, hlb, _⟩ hlt hle
  have hpos := linesAllPos_of_wf hwf
  have hidx : buf.lineOf t < buf.lines.length := by
    have h1 := (List.getElem?_eq_some_iff.mp hlb).1
    have h2 : buf.lineBounds.length = buf.lines.length := lineBoundsAux_len_eq 0 buf.lines
    omega
  obtain ⟨l, hl⟩ : ∃ l, buf.lines[buf.lineOf t]? = some l :=
    ⟨buf.lines[buf.lineOf t], List.getElem?_eq_getElem hidx⟩
  have hlpos : l.clusters.all (· > 0) = true :=
    List.all_eq_true.mp hpos l (List.mem_of_getElem? hl)
  have hlb_b := lineBoundsAux_bounds hlb
  have hstart_mem : lb.start ∈ buf.boundaries :=
    (mem_lineBoundariesFrom_iff_line hpos hl hlb (Nat.le_refl _) hlb_b.2.1).mpr List.mem_cons_self
  obtain ⟨r, hprev, hrmem, hsr, hrt, hmax⟩ := prevGraphemeBoundary_spec hwf hstart_mem hlt
  have hline : buf.lineOf r = buf.lineOf t := lineOf_eq_of_between hlb hsr (by omega)
  have hsnap : buf.snapToGraphemeBoundary r = r := snapToGraphemeBoundary_of_mem hwf hrmem
  have hls : buf.lineStartAt t = lb.start := by simp [BufferModel.lineStartAt, hlb]
  have hland : escLandWith .correct buf t = r := by
    have hnotle : ¬ (t ≤ lb.start) := by omega
    have hne : lb.start ≠ lb.contentEnd := by omega
    have hnotce : ¬ (lb.contentEnd ≤ r) := by omega
    simp [escLandWith, EscCaretPolicy.correct, hls, hnotle, hprev, BufferModel.normalCaret,
      hsnap, hline, hlb, hne, hnotce]
  dsimp only
  rw [hland]
  refine ⟨hprev, by simpa [BufferModel.isGraphemeBoundary, List.contains_iff_mem] using hrmem,
    hline, ?_⟩
  simp only [BufferModel.graphemeColumn, hline, hlb, hl]
  rw [countClustersBefore_eq_filter_length hlpos, countClustersBefore_eq_filter_length hlpos]
  have hgap : ∀ y ∈ clusterOffsetsFrom lb.start l.clusters, y < t → y ≤ r := by
    intro y hy hyt
    have hyb := mem_clusterOffsetsFrom_bounds hlpos hy
    have hce := lineBoundsAux_contentLen_eq hl hlb
    have hce' : l.contentLen = l.clusters.foldl (· + ·) 0 := rfl
    have hymem : y ∈ buf.boundaries :=
      (mem_lineBoundariesFrom_iff_line hpos hl hlb (by omega) (by omega)).mpr
        (List.mem_cons_of_mem _ hy)
    exact hmax y hymem hyt
  have hcont : buf.isGraphemeBoundary t = (clusterOffsetsFrom lb.start l.clusters).contains t := by
    apply Bool.eq_iff_iff.mpr
    simp only [BufferModel.isGraphemeBoundary, List.contains_iff_mem, BufferModel.boundaries]
    rw [mem_lineBoundariesFrom_iff_line hpos hl hlb (by omega) hle, List.mem_cons]
    constructor
    · rintro (heq | hmem)
      · omega
      · exact hmem
    · exact Or.inr
  rw [hcont]
  exact filter_length_step_of_pairwise (pairwise_clusterOffsetsFrom hlpos) hrt hgap

theorem esc_in_line_break_lands_on_last_cluster : EscInLineBreakLandsOnLastCluster .correct := by
  intro buf t lb ⟨hwf, hlb, _⟩ hgt
  have hpos := linesAllPos_of_wf hwf
  have hidx : buf.lineOf t < buf.lines.length := by
    have h1 := (List.getElem?_eq_some_iff.mp hlb).1
    have h2 : buf.lineBounds.length = buf.lines.length := lineBoundsAux_len_eq 0 buf.lines
    omega
  obtain ⟨l, hl⟩ : ∃ l, buf.lines[buf.lineOf t]? = some l :=
    ⟨buf.lines[buf.lineOf t], List.getElem?_eq_getElem hidx⟩
  have hlb_b := lineBoundsAux_bounds hlb
  have hce := lineBoundsAux_contentLen_eq hl hlb
  have hce' : l.contentLen = l.clusters.foldl (· + ·) 0 := rfl
  have hce_mem : lb.contentEnd ∈ buf.boundaries := by
    apply (mem_lineBoundariesFrom_iff_line hpos hl hlb hlb_b.2.1 (Nat.le_refl _)).mpr
    simpa [hce, hce'] using clusterOffsetsFrom_end_mem lb.start l.clusters
  obtain ⟨r, hprev, hrmem, hcer, hrt, _⟩ := prevGraphemeBoundary_spec hwf hce_mem hgt
  have hline : buf.lineOf r = buf.lineOf t := lineOf_eq_of_between hlb (by omega) (by omega)
  have hsnap : buf.snapToGraphemeBoundary r = r := snapToGraphemeBoundary_of_mem hwf hrmem
  have hls : buf.lineStartAt t = lb.start := by simp [BufferModel.lineStartAt, hlb]
  have hnotle : ¬ (t ≤ lb.start) := by omega
  simp [escLandWith, EscCaretPolicy.correct, hls, hnotle, hprev, BufferModel.normalCaret,
    hsnap, hline, hlb, hcer]

private theorem mode_not_replace_of_not_typing {m : Mode} (h : m.isTyping = false) :
    (m == .replace) = false := by
  cases m <;> first | exact absurd h (by decide) | rfl

private theorem confirm_false_of_typing {s : ModalState} (hwf : s.wf = true)
    (htyp : s.mode.isTyping = true) : s.confirmActive = false := by
  cases hm : s.mode with
  | insert | replace =>
    have hnc : (s.mode == .commandLine) = false := by rw [hm]; rfl
    simp [ModalState.wf, hnc] at hwf
    exact hwf
  | normal | visual _ | operatorPending | search | commandLine =>
    simp [hm, Mode.isTyping] at htyp

theorem esc_exit_repeats_count : EscExitRepeatsCount .correct := by
  intro cfg s k x hwf _ htyp hpend hk
  have hconf := confirm_false_of_typing hwf htyp
  cases hm : s.mode with
  | insert =>
    have hne : (Mode.insert != Mode.normal) = true := rfl
    have hstep : stepEsc cfg s k =
        { state := { s with mode := .normal, undoSessionOpen := false }
          effects := if s.undoSessionOpen then [.buffer .closeUndoSession] else []
          consumed := true } := by
      unfold stepEsc stepEscWith
      rw [hk]
      simp [EscPolicy.correct, hconf, hpend, hm, hne]
    dsimp only
    rw [escExitWith, hstep]
    have hnr : (Mode.insert == Mode.replace) = false := rfl
    have hnn : (Mode.normal == Mode.normal) = true := rfl
    simp [EscCaretPolicy.correct, hm, hnr, hnn, Mode.isTyping]
  | replace =>
    have hne : (Mode.replace != Mode.normal) = true := rfl
    have hstep : stepEsc cfg s k =
        { state := { s with mode := .normal, undoSessionOpen := false }
          effects := if s.undoSessionOpen then [.buffer .closeUndoSession] else []
          consumed := true } := by
      unfold stepEsc stepEscWith
      rw [hk]
      simp [EscPolicy.correct, hconf, hpend, hm, hne]
    dsimp only
    rw [escExitWith, hstep]
    have hrr : (Mode.replace == Mode.replace) = true := rfl
    have hnn : (Mode.normal == Mode.normal) = true := rfl
    simp [EscCaretPolicy.correct, hm, hrr, hnn]
  | normal | visual _ | operatorPending | search | commandLine =>
    simp [hm, Mode.isTyping] at htyp

theorem esc_exit_aliases_agree : EscExitAliasesAgree .correct := by
  intro cfg s x
  have halias := esc_aliases_equivalent cfg s
  constructor <;> simp [escExitWith, EscCaretPolicy.correct, stepEsc, halias.1, halias.2]

theorem esc_replace_exits_as_insert : EscReplaceExitsAsInsert .correct := by
  intro cfg s k x
  unfold ReplaceExitsAsInsertCase escExitWith
  have hrr : (Mode.replace == Mode.replace) = true := rfl
  have hir : (Mode.insert == Mode.replace) = false := rfl
  have hnn : (Mode.normal == Mode.normal) = true := rfl
  have hrn : (Mode.replace == Mode.normal) = false := rfl
  have hin : (Mode.insert == Mode.normal) = false := rfl
  have hrne : (Mode.replace != Mode.normal) = true := rfl
  have hine : (Mode.insert != Mode.normal) = true := rfl
  by_cases hk : isEscKey .correct k = true
  · by_cases hconf : s.confirmActive = true
    · have hsr : (stepEsc cfg { s with mode := .replace } k).state.mode = .normal := by
        unfold stepEsc stepEscWith; rw [hk]; simp [EscPolicy.correct, hconf]
      have hsi : (stepEsc cfg { s with mode := .insert } k).state.mode = .normal := by
        unfold stepEsc stepEscWith; rw [hk]; simp [EscPolicy.correct, hconf]
      simp only [EscCaretPolicy.correct, hrr, hir, Mode.isTyping, hsr, hsi, hnn,
        Bool.and_self, Bool.true_or, ↓reduceIte, Bool.and_true]
      split <;> simp
    · simp only [Bool.not_eq_true] at hconf
      by_cases hpend : s.pending.isActive = true
      · have hsr : (stepEsc cfg { s with mode := .replace } k).state.mode = .replace := by
          unfold stepEsc stepEscWith; rw [hk]; simp [EscPolicy.correct, hconf, hpend]
        have hsi : (stepEsc cfg { s with mode := .insert } k).state.mode = .insert := by
          unfold stepEsc stepEscWith; rw [hk]; simp [EscPolicy.correct, hconf, hpend]
        simp [EscCaretPolicy.correct, hrr, hir, Mode.isTyping, hsr, hsi, hrn, hin]
      · simp only [Bool.not_eq_true] at hpend
        have hsr : (stepEsc cfg { s with mode := .replace } k).state.mode = .normal := by
          unfold stepEsc stepEscWith; rw [hk]; simp [EscPolicy.correct, hconf, hpend, hrne]
        have hsi : (stepEsc cfg { s with mode := .insert } k).state.mode = .normal := by
          unfold stepEsc stepEscWith; rw [hk]; simp [EscPolicy.correct, hconf, hpend, hine]
        simp only [EscCaretPolicy.correct, hrr, hir, Mode.isTyping, hsr, hsi, hnn,
          Bool.and_self, Bool.true_or, ↓reduceIte, Bool.and_true]
        split <;> simp
  · simp only [Bool.not_eq_true] at hk
    have hsr : (stepEsc cfg { s with mode := .replace } k).state.mode = .replace := by
      unfold stepEsc stepEscWith; rw [hk]; rfl
    have hsi : (stepEsc cfg { s with mode := .insert } k).state.mode = .insert := by
      unfold stepEsc stepEscWith; rw [hk]; rfl
    simp [EscCaretPolicy.correct, hrr, hir, Mode.isTyping, hsr, hsi, hrn, hin]

theorem esc_no_exit_no_step : EscNoExitNoStep .correct := by
  intro cfg s k x hwf hdisj
  dsimp only
  rcases hdisj with hnt | hpend | hnk
  · have hnr := mode_not_replace_of_not_typing hnt
    simp [escExitWith, hnr, hnt]
  · by_cases htyp : s.mode.isTyping = true
    · have hconf := confirm_false_of_typing hwf htyp
      have hmode : (stepEsc cfg s k).state.mode = s.mode := by
        unfold stepEsc stepEscWith
        by_cases hk : isEscKey .correct k = true
        · rw [hk]
          cases hm : s.mode with
          | insert | replace => simp [EscPolicy.correct, hconf, hpend]
          | normal | visual _ | operatorPending | search | commandLine =>
            simp [hm, Mode.isTyping] at htyp
        · simp only [Bool.not_eq_true] at hk
          rw [hk]; rfl
      have hnn : (s.mode == .normal) = false := by
        cases hm : s.mode with
        | insert | replace => rfl
        | normal | visual _ | operatorPending | search | commandLine =>
          simp [hm, Mode.isTyping] at htyp
      simp [escExitWith, hmode, hnn]
    · simp only [Bool.not_eq_true] at htyp
      have hnr := mode_not_replace_of_not_typing htyp
      simp [escExitWith, hnr, htyp]
  · by_cases htyp : s.mode.isTyping = true
    · have hmode : (stepEsc cfg s k).state.mode = s.mode := by
        unfold stepEsc stepEscWith; rw [hnk]; rfl
      have hnn : (s.mode == .normal) = false := by
        cases hm : s.mode with
        | insert | replace => rfl
        | normal | visual _ | operatorPending | search | commandLine =>
          simp [hm, Mode.isTyping] at htyp
      simp [escExitWith, hmode, hnn]
    · simp only [Bool.not_eq_true] at htyp
      have hnr := mode_not_replace_of_not_typing htyp
      simp [escExitWith, hnr, htyp]

end AnthologyVim
