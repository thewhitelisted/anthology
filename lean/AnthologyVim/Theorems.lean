import AnthologyVim.Spec

namespace AnthologyVim

/-! ## Part A: Modal state machine & `Esc` priority stack -/

private theorem isEscKey_esc : isEscKey {} Key.esc = true := by decide
private theorem isEscKey_ctrlLB : isEscKey {} Key.ctrlLeftBracket = true := by decide
private theorem isEscKey_ctrlC : isEscKey {} Key.ctrlC = true := by decide

private theorem mode_bne_normal {m : Mode} (h : m ≠ .normal) : (m != .normal) = true := by
  cases m <;> first | exact absurd rfl h | rfl

private theorem mode_normal_bne_normal : (Mode.normal != Mode.normal) = false := rfl

theorem esc_confirm_priority : EscConfirmPriority .correct := by
  intro cfg s hconf
  simp [stepEscWith, EscPolicy.correct, isEscKey_esc, hconf]

theorem esc_pending_priority : EscPendingPriority .correct := by
  intro cfg s hconf hpend
  simp [stepEscWith, EscPolicy.correct, isEscKey_esc, hconf, hpend]
  rfl

theorem esc_exit_mode_priority : EscExitModePriority .correct := by
  intro cfg s hconf hpend hmode
  have hne := mode_bne_normal hmode
  simp [stepEscWith, EscPolicy.correct, isEscKey_esc, hconf, hpend, hne]

theorem esc_clear_search_priority : EscClearSearchPriority .correct := by
  intro cfg s hconf hpend hmode hcfg hsearch
  have heq : (s.mode != .normal) = false := by rw [hmode]; exact mode_normal_bne_normal
  simp [stepEscWith, EscPolicy.correct, isEscKey_esc, hconf, hpend, heq, hcfg, hsearch]

theorem esc_unconsumed_for_level7 : EscUnconsumedForLevel7 .correct := by
  intro cfg s hconf hpend hmode hidle
  have heq : (s.mode != .normal) = false := by rw [hmode]; exact mode_normal_bne_normal
  rcases hidle with hcfg | hsearch
  · simp [stepEscWith, EscPolicy.correct, isEscKey_esc, hconf, hpend, heq, hcfg]
  · simp [stepEscWith, EscPolicy.correct, isEscKey_esc, hconf, hpend, heq, hsearch]

theorem esc_aliases_equivalent : EscAliasesEquivalent .correct := by
  intro cfg s
  constructor <;>
    simp [stepEscWith, EscPolicy.correct, isEscKey_esc, isEscKey_ctrlLB, isEscKey_ctrlC]

theorem esc_strictly_decreases_rank : EscStrictlyDecreasesRank .correct := by
  intro cfg s hpos
  have hpendEmpty : PendingState.empty.isActive = false := by decide
  have hnorm : (Mode.normal != Mode.normal) = false := rfl
  by_cases hconf : s.confirmActive = true
  · simp only [stepEscWith, EscPolicy.correct, isEscKey_esc, escRank, hconf,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_self, hpendEmpty, hnorm, true_and]
    split <;> omega
  · simp only [Bool.not_eq_true] at hconf
    by_cases hpend : s.pending.isActive = true
    · have hrank : escRank cfg s = 3 := by simp [escRank, hconf, hpend]
      rw [hrank]
      simp only [stepEscWith, EscPolicy.correct, isEscKey_esc, escRank, hconf, hpend,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, hpendEmpty, true_and]
      repeat (first | omega | split)
    · simp only [Bool.not_eq_true] at hpend
      cases hm : s.mode with
      | normal =>
        have hcs : (cfg.clearSearchOnEsc && s.searchHighlightActive) = true := by
          simp only [escRank, hconf, hpend, hm, hnorm, Bool.false_eq_true, ↓reduceIte] at hpos
          split at hpos
          · assumption
          · omega
        simp only [Bool.and_eq_true] at hcs
        simp [stepEscWith, EscPolicy.correct, isEscKey_esc, escRank, hconf, hpend, hm,
          hnorm, hcs.1, hcs.2]
      | insert | visual _ | operatorPending | replace | search | commandLine =>
        have hne : (s.mode != .normal) = true := mode_bne_normal (by rw [hm]; intro h; cases h)
        simp only [stepEscWith, EscPolicy.correct, isEscKey_esc, escRank, hconf, hpend,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, hne, hnorm, true_and]
        split <;> omega

/-! ## Part B: UTF-8 / grapheme-safe cursor & selection ranges (Gate 0 C1/C2) -/

theorem selection_rejects_non_boundary : SelectionRejectsNonBoundary .correct := by
  intro buf sel hbad
  rcases hbad with ha | hh
  · simp [selectionRangesWith, SelectionPolicy.correct, ha]
  · simp [selectionRangesWith, SelectionPolicy.correct, hh]

theorem selection_empty_buffer : SelectionEmptyBuffer .correct := by
  refine ⟨by decide, by decide, by decide, fun b => ?_⟩
  cases b <;> decide

/-! Stage 1 statements for deeper list-induction C1/C2 properties (proved in Stage 3). -/

section Stage1PartB
set_option warn.sorry false

theorem boundaries_include_endpoints : BoundariesIncludeEndpoints := by
  sorry

theorem crlf_never_split : CrlfNeverSplit := by
  sorry

theorem selection_ranges_well_formed : SelectionRangesWellFormed .correct := by
  sorry

theorem selection_char_includes_end_cluster : SelectionCharIncludesEndCluster .correct := by
  sorry

theorem selection_block_excludes_line_breaks_and_empty :
    SelectionBlockExcludesLineBreaksAndEmpty .correct := by
  sorry

theorem snap_back_is_boundary : SnapBackIsBoundary := by
  sorry

end Stage1PartB

/-! ## Part C: Text-object span invariants (Gate 0 C4, `SPEC.md:307-308`) -/

private theorem mem_pickInnermost {l : List TextObject} {o : TextObject}
    (h : pickInnermost l = some o) : o ∈ l := by
  induction l generalizing o with
  | nil => simp [pickInnermost] at h
  | cons x xs ih =>
    simp only [pickInnermost] at h
    cases hxs : pickInnermost xs with
    | none =>
      rw [hxs] at h
      injection h with h
      subst h
      exact List.mem_cons_self
    | some best =>
      rw [hxs] at h
      simp only at h
      split at h
      · injection h with h; subst h; exact List.mem_cons_self
      · injection h with h; subst h; exact List.mem_cons_of_mem x (ih hxs)

private theorem mem_pickEarliest {l : List TextObject} {o : TextObject}
    (h : pickEarliest l = some o) : o ∈ l := by
  induction l generalizing o with
  | nil => simp [pickEarliest] at h
  | cons x xs ih =>
    simp only [pickEarliest] at h
    cases hxs : pickEarliest xs with
    | none =>
      rw [hxs] at h
      injection h with h
      subst h
      exact List.mem_cons_self
    | some best =>
      rw [hxs] at h
      simp only at h
      split at h
      · injection h with h; subst h; exact List.mem_cons_self
      · injection h with h; subst h; exact List.mem_cons_of_mem x (ih hxs)

private theorem mem_pickLatest {l : List TextObject} {o : TextObject}
    (h : pickLatest l = some o) : o ∈ l := by
  induction l generalizing o with
  | nil => simp [pickLatest] at h
  | cons x xs ih =>
    simp only [pickLatest] at h
    cases hxs : pickLatest xs with
    | none =>
      rw [hxs] at h
      injection h with h
      subst h
      exact List.mem_cons_self
    | some best =>
      rw [hxs] at h
      simp only at h
      split at h
      · injection h with h; subst h; exact List.mem_cons_self
      · injection h with h; subst h; exact List.mem_cons_of_mem x (ih hxs)

private theorem mem_sectionsOfAux_start {docLen : Nat} {hs : List HeadingInfo} {sec : TextObject}
    (h : sec ∈ sectionsOfAux docLen hs) : ∃ hd ∈ hs, sec.outer.start = hd.start := by
  induction hs with
  | nil => simp [sectionsOfAux] at h
  | cons hd rest ih =>
    simp only [sectionsOfAux, List.mem_cons] at h
    rcases h with rfl | hrest
    · exact ⟨hd, List.mem_cons_self, rfl⟩
    · rcases ih hrest with ⟨hd', hmem, hst⟩
      exact ⟨hd', List.mem_cons_of_mem hd hmem, hst⟩

theorem section_preamble_is_none : SectionPreambleIsNone .correct := by
  intro doc cursor scope _ hpre
  have hobj : doc.objectAt .section cursor = none := by
    simp only [DocModel.objectAt, DocModel.objectsOfKind]
    have hfilt : (doc.sections.filter (fun o => o.contains cursor)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro sec hmem
      rcases mem_sectionsOfAux_start hmem with ⟨hd, hhd, hst⟩
      have hlt := hpre hd hhd
      simp [TextObject.contains, hst]
      omega
    rw [hfilt]
    rfl
  simp [resolveSectionWith, hobj]

theorem section_inner_trims_trailing_blanks : SectionInnerTrimsTrailingBlanks .correct := by
  intro doc cursor sec _ hobj hallBlank
  have htrim : trimTrailingBlanks doc.lines sec.inner.start sec.inner.end_ = sec.inner.start := by
    simp only [trimTrailingBlanks]
    have hnb : ((doc.lines.filter (fun l => decide (sec.inner.start ≤ l.start ∧ l.end_ ≤ sec.inner.end_))).filter
        (fun l => !l.isBlank)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro l hl
      rw [List.mem_filter] at hl
      have hdec := of_decide_eq_true hl.2
      have hbl := hallBlank l hl.1 hdec.1 hdec.2
      simp [hbl]
    rw [hnb]
    rfl
  simp [resolveSectionWith, TextObjectPolicy.correct, hobj, htrim]

private theorem mem_sectionsOfAux_inner_bounds {docLen : Nat} {hs : List HeadingInfo} {sec : TextObject}
    (hsort : headingsSorted hs = true) (hmem : sec ∈ sectionsOfAux docLen hs) :
    sec.outer.start ≤ sec.inner.start ∧ sec.inner.end_ = sec.outer.end_ := by
  induction hs with
  | nil => simp [sectionsOfAux] at hmem
  | cons hd rest ih =>
    simp only [sectionsOfAux, List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · cases rest with
      | nil =>
        simp [headingsSorted] at hsort
        simp [sectionFor]
        omega
      | cons hd2 rest2 =>
        simp [headingsSorted] at hsort
        simp [sectionFor]
        omega
    · cases rest with
      | nil => simp [sectionsOfAux] at hrest
      | cons hd2 rest2 =>
        simp [headingsSorted] at hsort
        exact ih hsort.2 hrest

theorem section_inner_subset_around : SectionInnerSubsetAround .correct := by
  intro doc cursor ri hwf hinner
  simp only [resolveSectionWith, TextObjectPolicy.correct, ↓reduceIte] at hinner
  cases hobj : doc.objectAt .section cursor with
  | none => rw [hobj] at hinner; simp at hinner
  | some sec =>
    rw [hobj] at hinner
    simp only at hinner
    split at hinner
    · simp at hinner
    · rename_i hgt
      simp only [Option.some.injEq] at hinner
      subst hinner
      have hsecMem : sec ∈ doc.sections := by
        simp only [DocModel.objectAt, DocModel.objectsOfKind] at hobj
        have hmem := List.mem_of_getLast? hobj
        exact (List.mem_filter.mp hmem).1
      have hsort : headingsSorted doc.headings = true := by
        simp [DocModel.wf] at hwf
        exact hwf.1.1.2
      have hbounds := mem_sectionsOfAux_inner_bounds hsort hsecMem
      have hgt' : sec.inner.start < trimTrailingBlanks doc.lines sec.inner.start sec.inner.end_ := by
        simp only [Bool.true_and, decide_eq_true_eq] at hgt
        omega
      have htrimLe : trimTrailingBlanks doc.lines sec.inner.start sec.inner.end_ ≤ sec.inner.end_ := by
        dsimp only [trimTrailingBlanks]
        cases hlast : ((doc.lines.filter (fun l => decide (sec.inner.start ≤ l.start ∧ l.end_ ≤ sec.inner.end_))).filter
            (fun l => !l.isBlank)).getLast? with
        | none =>
          dsimp only [trimTrailingBlanks] at hgt'
          rw [hlast] at hgt'
          exact absurd hgt' (Nat.lt_irrefl _)
        | some lastNB =>
          have hmem := List.mem_of_getLast? hlast
          rw [List.mem_filter, List.mem_filter] at hmem
          exact (of_decide_eq_true hmem.1.2).2
      refine ⟨sec.outer, ?_, hbounds.1, hgt', ?_⟩
      · simp [resolveSectionWith, hobj]
      · dsimp only
        omega

theorem inline_seek_stays_on_current_line : InlineSeekStaysOnCurrentLine .correct := by
  intro doc kind scope cursor lineSpan r _ _ hnone hline hres
  simp only [resolveInlineWith, TextObjectPolicy.correct, hnone, hline, Option.map_some, ↓reduceIte] at hres
  cases hpick : pickEarliest ((doc.objectsOfKind kind).filter (fun o =>
      decide (cursor ≤ o.outer.start) && decide (o.outer.start < lineSpan.end_))) with
  | none => rw [hpick] at hres; simp at hres
  | some o =>
    rw [hpick] at hres
    simp only [Option.map_some, Option.some.injEq] at hres
    have hmem := mem_pickEarliest hpick
    rw [List.mem_filter, Bool.and_eq_true] at hmem
    refine ⟨o, hmem.1, of_decide_eq_true hmem.2.1, of_decide_eq_true hmem.2.2, hres.symm⟩

theorem fenced_code_inner_subset_outer : FencedCodeInnerSubsetOuter := by
  intro doc cursor hwf
  simp only [resolveFencedCode]
  cases hobj : doc.objectAt .fencedCode cursor with
  | none => trivial
  | some o =>
    have hmem : o ∈ doc.objects := by
      simp only [DocModel.objectAt, DocModel.objectsOfKind] at hobj
      have h1 := mem_pickInnermost hobj
      rw [List.mem_filter] at h1
      exact (List.mem_filter.mp h1.1).1
    simp only [DocModel.wf, Bool.and_eq_true, List.all_eq_true] at hwf
    have howf := hwf.1.1.1 o hmem
    simp only [TextObject.wf, decide_eq_true_eq] at howf
    exact ⟨howf.2.1, howf.2.2.1, howf.2.2.2.1⟩

theorem structural_jump_strictly_monotone : StructuralJumpStrictlyMonotone .correct := by
  intro doc kind cursor target
  constructor
  · intro h
    simp only [structuralJumpWith, TextObjectPolicy.correct, ↓reduceIte, DocModel.nextObject] at h
    cases hp : pickEarliest ((doc.objectsOfKind kind).filter (fun o => decide (cursor < o.outer.start))) with
    | none => rw [hp] at h; simp at h
    | some o =>
      rw [hp] at h; simp at h; subst h
      have hmem := mem_pickEarliest hp
      rw [List.mem_filter] at hmem
      exact of_decide_eq_true hmem.2
  · intro h
    simp only [structuralJumpWith, TextObjectPolicy.correct, ↓reduceIte, DocModel.prevObject] at h
    cases hp : pickLatest ((doc.objectsOfKind kind).filter (fun o => decide (o.outer.start < cursor))) with
    | none => rw [hp] at h; simp at h
    | some o =>
      rw [hp] at h; simp at h; subst h
      have hmem := mem_pickLatest hp
      rw [List.mem_filter] at hmem
      exact of_decide_eq_true hmem.2

/-! ## Part D: Semantic dot-repeat & undo-session soundness (Gate 0 C3/C6, `SPEC.md:265, 281-284`) -/

theorem read_only_emits_no_buffer_effects : ReadOnlyEmitsNoBufferEffects .correct := by
  intro eng act hmode hopen
  have hnotIns : (Mode.normal != Mode.insert) = true := by decide
  cases act <;> simp [stepEditWith, EditPolicy.correct, hmode, hopen, hnotIns]

private theorem append_cons_beq_false (xs : List Nat) (y : Nat) (ys : List Nat) :
    (xs ++ y :: ys == xs) = false := by
  have hne : xs ++ y :: ys ≠ xs := by
    intro h
    have hlen := congrArg List.length h
    simp at hlen
  exact beq_false_of_ne hne

theorem insert_session_single_undo_step : InsertSessionSingleUndoStep .correct := by
  intro buf eng bs ps hstart hmode hopen hne
  have hnorm : (Mode.normal != Mode.normal) = false := by decide
  have hins : (Mode.insert != Mode.insert) = false := by decide
  cases bs with
  | nil =>
    cases ps with
    | nil => exact absurd rfl hne
    | cons p ps' =>
      have hne_text := append_cons_beq_false buf.text p ps'
      refine ⟨?_, ?_, ?_, { text := buf.text ++ p :: ps', undoStack := buf.text :: buf.undoStack, redoStack := [], sessionStart := none }, ?_⟩
      · simp [runEditActionsWith, stepEditWith, EditPolicy.correct, hmode, hopen, hnorm, hins]
      · simp [runEditActionsWith, stepEditWith, EditPolicy.correct, hmode, hopen, hnorm, hins]
      · simp [runEditActionsWith, stepEditWith, EditPolicy.correct, hmode, hopen, hnorm, hins]
      · simp [runEditActionsWith, stepEditWith, EditPolicy.correct, hmode, hopen, hnorm, hins,
          applyEditEffsWith, applyEditEffWith, UndoBuffer.openSession, UndoBuffer.closeSessionWith,
          UndoBuffer.applyMutation, UndoBuffer.undo, hstart, hne_text]
  | cons b bs' =>
    cases ps with
    | nil =>
      have hne_text := append_cons_beq_false buf.text b bs'
      refine ⟨?_, ?_, ?_, { text := buf.text ++ b :: bs', undoStack := buf.text :: buf.undoStack, redoStack := [], sessionStart := none }, ?_⟩
      · simp [runEditActionsWith, stepEditWith, EditPolicy.correct, hmode, hopen, hnorm, hins]
      · simp [runEditActionsWith, stepEditWith, EditPolicy.correct, hmode, hopen, hnorm, hins]
      · simp [runEditActionsWith, stepEditWith, EditPolicy.correct, hmode, hopen, hnorm, hins]
      · simp [runEditActionsWith, stepEditWith, EditPolicy.correct, hmode, hopen, hnorm, hins,
          applyEditEffsWith, applyEditEffWith, UndoBuffer.openSession, UndoBuffer.closeSessionWith,
          UndoBuffer.applyMutation, UndoBuffer.undo, hstart, hne_text]
    | cons p ps' =>
      refine ⟨?_, ?_, ?_, { text := buf.text ++ b :: bs' ++ p :: ps', undoStack := buf.text :: buf.undoStack, redoStack := [], sessionStart := none }, ?_⟩
      · simp [runEditActionsWith, stepEditWith, EditPolicy.correct, hmode, hopen, hnorm, hins]
      · simp [runEditActionsWith, stepEditWith, EditPolicy.correct, hmode, hopen, hnorm, hins]
      · simp [runEditActionsWith, stepEditWith, EditPolicy.correct, hmode, hopen, hnorm, hins]
      · simp [runEditActionsWith, stepEditWith, EditPolicy.correct, hmode, hopen, hnorm, hins,
          applyEditEffsWith, applyEditEffWith, UndoBuffer.openSession, UndoBuffer.closeSessionWith,
          UndoBuffer.applyMutation, UndoBuffer.undo, hstart]

theorem empty_insert_session_preserves_redo : EmptyInsertSessionPreservesRedo .correct := by
  intro buf eng hstart hmode hopen
  have hnorm : (Mode.normal != Mode.normal) = false := by decide
  have hins : (Mode.insert != Mode.insert) = false := by decide
  cases buf with
  | mk text undoStack redoStack sessionStart =>
    simp at hstart
    subst hstart
    simp [runEditActionsWith, stepEditWith, EditPolicy.correct, hmode, hopen, hnorm, hins,
      applyEditEffsWith, applyEditEffWith, UndoBuffer.openSession, UndoBuffer.closeSessionWith]

theorem non_mutating_preserves_last_change : NonMutatingPreservesLastChange .correct := by
  intro readOnly eng op
  simp [stepEditWith, EditPolicy.correct]

theorem dot_repeat_atomic_and_repeatable : DotRepeatAtomicAndRepeatable .correct := by
  intro buf eng bs hstart hmode hopen hlast hne
  have hnorm : (Mode.normal != Mode.normal) = false := by decide
  cases bs with
  | nil => exact absurd rfl hne
  | cons b bs' =>
    have hne_text := append_cons_beq_false buf.text b bs'
    refine ⟨?_, ?_, ?_, { text := buf.text ++ b :: bs', undoStack := buf.text :: buf.undoStack, redoStack := [], sessionStart := none }, ?_⟩
    · simp [stepEditWith, EditPolicy.correct, hmode, hopen, hlast, hnorm]
    · simp [stepEditWith, EditPolicy.correct, hmode, hopen, hlast, hnorm]
    · simp [stepEditWith, EditPolicy.correct, hmode, hopen, hlast, hnorm]
    · simp [stepEditWith, EditPolicy.correct, hmode, hopen, hlast, hnorm,
        applyEditEffsWith, applyEditEffWith, UndoBuffer.openSession, UndoBuffer.closeSessionWith,
        UndoBuffer.applyMutation, UndoBuffer.undo, hstart, hne_text]

end AnthologyVim
