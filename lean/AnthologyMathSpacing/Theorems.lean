import AnthologyMathSpacing.Spec

namespace AnthologyMathSpacing

theorem spacing_matches_book : SpacingMatchesBook .correct := by
  intro l r ⟨size, cramped⟩
  cases l <;> cases r <;> cases size <;> cases cramped <;> decide +kernel

def everyCls : List Cls := [.ord, .op, .bin, .rel, .opening, .closing, .punct, .inner]

theorem mem_everyCls (c : Cls) : c ∈ everyCls := by cases c <;> decide

theorem mem_styles (s : Style) : s ∈ styles := by
  obtain ⟨size, cramped⟩ := s
  cases size <;> cases cramped <;> decide

theorem spacing_matches_program : SpacingMatchesProgram .correct := by
  have h : ∀ l ∈ everyCls, ∀ r ∈ everyCls, ∀ s ∈ styles, spacing .correct l r s = programMu l r s := by
    decide +kernel
  exact fun l r s => h l (mem_everyCls l) r (mem_everyCls r) s (mem_styles s)

theorem spacing_range : SpacingRange .correct := by
  intro l r ⟨size, cramped⟩
  cases l <;> cases r <;> cases size <;> cases cramped <;> decide +kernel

theorem script_keeps_only_operator_spaces : ScriptKeepsOnlyOperatorSpaces .correct := by
  intro l r size cramped h
  rcases h with rfl | rfl <;> cases l <;> cases r <;> cases cramped <;> decide +kernel

theorem blockedBefore_correct (o : Option Cls) : blockedBefore .correct o = ordAfter o := by
  rcases o with _ | c
  · rfl
  · cases c <;> rfl

theorem blockedAfter_correct (o : Option Cls) : blockedAfter .correct o = ordBefore o := by
  rcases o with _ | c
  · rfl
  · cases c <;> rfl

def resolved (previous : Option Cls) (c : Cls) (next : Option Cls) : Cls :=
  if c = .bin ∧ (ordAfter previous || ordBefore next) then .ord else c

theorem demoteFrom_nil (q : Option Cls) : demoteFrom .correct q [] = [] := rfl

theorem demoteFrom_cons (q : Option Cls) (c : Cls) (rest : List Cls) :
    demoteFrom .correct q (c :: rest) =
      resolved q c rest.head? :: demoteFrom .correct (some (resolved q c rest.head?)) rest := by
  simp only [demoteFrom, blockedBefore_correct, blockedAfter_correct, resolved]
  split <;> simp [Policy.correct]

theorem demoteFrom_length (q : Option Cls) (cs : List Cls) :
    (demoteFrom .correct q cs).length = cs.length := by
  induction cs generalizing q with
  | nil => rfl
  | cons c rest ih => simp [demoteFrom_cons, ih]

theorem demoteFrom_rule (cs : List Cls) (q : Option Cls) (i : Nat) :
    (demoteFrom .correct q cs)[i]? = cs[i]?.map fun c =>
      resolved (if i = 0 then q else (demoteFrom .correct q cs)[i - 1]?) c cs[i + 1]? := by
  induction cs generalizing q i with
  | nil => simp [demoteFrom_nil]
  | cons c rest ih =>
    rw [demoteFrom_cons]
    cases i with
    | zero => cases rest <;> simp
    | succ n =>
      simp only [List.getElem?_cons_succ, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
      rw [ih]
      cases n <;> simp

theorem demotion_rule : DemotionRule .correct := fun cs i => demoteFrom_rule cs none i

theorem resolved_ne_bin (q n : Option Cls) (c : Cls) (h : c ≠ .bin) : resolved q c n = c := by
  simp [resolved, h]

theorem demoteFrom_head (q : Option Cls) (cs : List Cls) :
    ordBefore (demoteFrom .correct q cs).head? = ordBefore cs.head? := by
  cases cs with
  | nil => rfl
  | cons c rest =>
    rw [demoteFrom_cons]
    simp only [List.head?_cons, resolved]
    split
    · next h => rw [h.1]; rfl
    · rfl

theorem demoteFrom_idempotent (cs : List Cls) (q : Option Cls) :
    demoteFrom .correct q (demoteFrom .correct q cs) = demoteFrom .correct q cs := by
  induction cs generalizing q with
  | nil => rfl
  | cons c rest ih =>
    have h : resolved q (resolved q c rest.head?)
        (demoteFrom .correct (some (resolved q c rest.head?)) rest).head? =
        resolved q c rest.head? := by
      generalize hd : resolved q c rest.head? = d
      simp only [resolved, demoteFrom_head] at hd ⊢
      split at hd <;> subst hd <;> simp_all
    rw [demoteFrom_cons, demoteFrom_cons, h, ih]

theorem demotion_idempotent : DemotionIdempotent .correct := fun cs => demoteFrom_idempotent cs none

theorem impossible_iff (l r : Cls) : bookCell l r = .impossible ↔
    (r = .bin ∧ ordAfter (some l)) ∨ (l = .bin ∧ ordBefore (some r)) := by
  cases l <;> cases r <;> decide +kernel

theorem resolved_bin (q n : Option Cls) (c : Cls) (h : resolved q c n = .bin) :
    ordAfter q = false ∧ ordBefore n = false := by
  by_cases hc : c = .bin
  · cases hq : ordAfter q <;> cases hn : ordBefore n <;> simp_all [resolved]
  · exact absurd ((resolved_ne_bin q n c hc).symm.trans h) hc

theorem ordBefore_resolved (q n : Option Cls) (c : Cls) :
    ordBefore (some (resolved q c n)) = ordBefore (some c) := by
  unfold resolved
  split
  · next h => rw [h.1]; rfl
  · rfl

theorem no_impossible_pair : NoImpossiblePair .correct := by
  intro cs i l r hl hr h
  have hl' := demoteFrom_rule cs none i
  have hr' := demoteFrom_rule cs none (i + 1)
  rw [demote] at hl hr
  simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false, hl] at hr'
  rw [hl] at hl'
  rw [hr] at hr'
  rcases hci : cs[i]? with _ | c
  · simp [hci] at hl'
  rcases hcr : cs[i + 1]? with _ | d
  · simp [hcr] at hr'
  rw [hci, hcr] at hl'
  rw [hcr] at hr'
  simp only [Option.map_some, Option.some.injEq] at hl' hr'
  rcases (impossible_iff l r).1 h with ⟨hbin, ha⟩ | ⟨hbin, hb⟩
  · have := (resolved_bin _ _ _ (hr'.symm.trans hbin)).1
    rw [ha] at this
    cases this
  · have := (resolved_bin _ _ _ (hl'.symm.trans hbin)).2
    rw [hr', ordBefore_resolved, this] at hb
    cases hb

def settleHead (done : List Cls) (next : Option Cls) : List Cls :=
  match done with
  | .bin :: more => if ordBefore next then .ord :: more else .bin :: more
  | done => done

theorem texStep_eq (done : List Cls) (c : Cls) :
    texStep done c =
      (if c = .bin ∧ ordAfter done.head? then .ord else c) :: settleHead done (some c) := by
  cases c <;> rcases done with _ | ⟨d, more⟩ <;> (try cases d) <;> rfl

theorem demoteFrom_any (cs : List Cls) (h : cs.head? ≠ some .bin) (q r : Option Cls) :
    demoteFrom .correct q cs = demoteFrom .correct r cs := by
  cases cs with
  | nil => rfl
  | cons c rest =>
    have hc : c ≠ .bin := by simpa using h
    rw [demoteFrom_cons, demoteFrom_cons, resolved_ne_bin _ _ _ hc, resolved_ne_bin _ _ _ hc]

theorem tex_fold (cs done : List Cls) :
    texFinish (cs.foldl texStep done) =
      (demoteFrom .correct done.head? cs).reverse ++ settleHead done cs.head? := by
  induction cs generalizing done with
  | nil => rcases done with _ | ⟨d, more⟩ <;> (try cases d) <;> rfl
  | cons c rest ih =>
    rw [List.foldl_cons, ih, texStep_eq, demoteFrom_cons]
    simp only [List.head?_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    by_cases hc : c = .bin
    · subst hc
      cases ha : ordAfter done.head? <;> cases hb : ordBefore rest.head? <;>
        simp [resolved, ha, hb, settleHead]
      apply demoteFrom_any
      intro h
      simp [h, ordBefore] at hb
    · rw [resolved_ne_bin _ _ _ hc]
      cases c <;> simp_all [settleHead]

theorem demotion_follows_tex : DemotionFollowsTex .correct := by
  intro cs
  simp [texDemote, tex_fold, settleHead, demote]

theorem styles_match_book : StylesMatchBook .correct := by
  intro part
  cases part <;> decide +kernel

theorem child_depth (part : Part) (s : Style) :
    s.size.depth ≤ (child .correct part s).size.depth ∧
    (shrinks part → min 3 (s.size.depth + 1) ≤ (child .correct part s).size.depth) := by
  obtain ⟨size, cramped⟩ := s
  cases part <;> cases size <;> cases cramped <;> decide +kernel

theorem styles_never_grow : StylesNeverGrow .correct := by
  intro parts
  induction parts with
  | nil => intro s; exact Nat.le_refl _
  | cons part rest ih => intro s; exact Nat.le_trans (child_depth part s).1 (ih _)

theorem descend_depth (parts : List Part) (s : Style) :
    min 3 (s.size.depth + parts.countP shrinks) ≤ (descend .correct parts s).size.depth := by
  induction parts generalizing s with
  | nil => simp [descend]; omega
  | cons part rest ih =>
    have h := ih (child .correct part s)
    have hc := child_depth part s
    simp only [descend, List.foldl_cons, List.countP_cons] at h ⊢
    cases hp : shrinks part
    · simp only [Bool.false_eq_true, ite_false]; omega
    · have := hc.2 hp
      simp only [ite_true]; omega

theorem root_index_starts_afresh : RootIndexStartsAfresh .correct := by
  intro outer inner s
  have h : ∀ t, child .correct .rootIndex t = SS := by
    intro t
    simp [child, childSize, Policy.correct, SS]
  simp only [descend, List.foldl_append, List.foldl_cons, h]

theorem styles_settle : StylesSettle .correct := by
  intro parts s h
  rcases h with h | h
  · have hd := descend_depth parts s
    generalize (descend .correct parts s).size = size at hd ⊢
    cases size <;> simp only [Size.depth] at hd ⊢ <;> omega
  · obtain ⟨outer, inner, rfl⟩ := List.append_of_mem h
    rw [root_index_starts_afresh]
    have hd := styles_never_grow inner SS
    generalize (descend .correct inner SS).size = size at hd ⊢
    cases size <;> simp only [Size.depth, SS] at hd ⊢ <;> omega

theorem child_cramped (part : Part) (s : Style) (h : .rootIndex ≠ part) :
    (child .correct part s).cramped = (s.cramped || cramps part) := by
  obtain ⟨size, cramped⟩ := s
  cases part <;> cases cramped <;> first | rfl | exact absurd rfl h

theorem cramped_stays : CrampedStays .correct := by
  intro parts
  induction parts with
  | nil => intro s _; simp [descend]
  | cons part rest ih =>
    intro s hn
    simp only [List.mem_cons, not_or] at hn
    have h := ih (child .correct part s) hn.2
    simp only [descend, List.foldl_cons] at h ⊢
    rw [h, child_cramped part s hn.1, List.any_cons, Bool.or_assoc]

theorem explicitWidth_cons (m : Metrics) (s : Style) (i : Item) (rest : List Item) :
    explicitWidth m s (i :: rest) =
      explicitAt m s (some i) + explicitWidth m (styleAfter s [i]) rest := by
  simp only [explicitWidth, List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
    List.map_map]
  rfl

theorem place_classes (m : Metrics) (base : Style) (items : List Item) :
    ∀ s q x cs, cs.length = (classes items).length →
      (place .correct m base s q x items cs).placed.map Placed.cls = cs := by
  induction items with
  | nil => intro s q x cs h; simpa [place, classes, eq_comm] using h
  | cons i rest ih =>
    intro s q x cs h
    cases i with
    | atom c w =>
      cases cs with
      | nil => simp [classes] at h
      | cons k ks =>
        have : ks.length = (classes rest).length := by simpa [classes] using h
        simp [place, ih _ _ _ _ this]
    | mu n => exact ih _ _ _ _ h
    | kern n => exact ih _ _ _ _ h
    | style n => exact ih _ _ _ _ h

theorem row_classes_resolved : RowClassesResolved .correct := by
  intro m s items
  have h : rowClasses .correct items = demote .correct (classes items) := rfl
  rw [row, h, ← demotion_follows_tex]
  exact place_classes _ _ _ _ _ _ _ (demoteFrom_length _ _)

theorem place_head_gap (m : Metrics) (base : Style) (items : List Item) :
    ∀ s q x cs a, (place .correct m base s q x items cs).placed[0]? = some a →
      a.gap = (match q with
        | none => 0
        | some (l, _) => spacing .correct l a.cls a.style) := by
  induction items with
  | nil => intro s q x cs a h; simp [place] at h
  | cons i rest ih =>
    intro s q x cs a h
    cases i with
    | atom c w =>
      simp only [place, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      cases q <;> rfl
    | mu n => exact ih _ _ _ _ _ h
    | kern n => exact ih _ _ _ _ _ h
    | style n => exact ih _ _ _ _ _ h

theorem place_gaps (m : Metrics) (base : Style) (items : List Item) :
    ∀ s q x cs i l r, (place .correct m base s q x items cs).placed[i]? = some l →
      (place .correct m base s q x items cs).placed[i + 1]? = some r →
      r.gap = spacing .correct l.cls r.cls r.style := by
  induction items with
  | nil => intro s q x cs i l r h; simp [place] at h
  | cons it rest ih =>
    intro s q x cs i l r hl hr
    cases it with
    | atom c w =>
      simp only [place, List.getElem?_cons_succ] at hl hr
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hl
        subst hl
        exact place_head_gap _ _ _ _ _ _ _ _ hr
      | succ n => exact ih _ _ _ _ _ _ _ hl hr
    | mu n => exact ih _ _ _ _ _ _ _ hl hr
    | kern n => exact ih _ _ _ _ _ _ _ hl hr
    | style n => exact ih _ _ _ _ _ _ _ hl hr

theorem gaps_follow_book : GapsFollowBook .correct := by
  intro m s items i l r hl hr
  rw [← spacing_matches_book]
  exact place_gaps _ _ _ _ _ _ _ _ _ _ hl hr

theorem place_width (m : Metrics) (base : Style) (items : List Item) :
    ∀ s q x cs, (place .correct m base s q x items cs).width =
      x + atomWidths items + explicitWidth m s items +
        gapWidths m (place .correct m base s q x items cs).placed := by
  induction items with
  | nil => intro s q x cs; simp [place, atomWidths, explicitWidth, gapWidths, Policy.correct]
  | cons i rest ih =>
    intro s q x cs
    rw [explicitWidth_cons]
    cases i <;> simp only [place, ih] <;>
      simp [atomWidths, atomWidth, explicitAt, gapWidths, styleAfter, Policy.correct] <;> omega

theorem width_is_sum : WidthIsSum .correct := by
  intro m s items
  have h := place_width m s items s none 0 (rowClasses .correct items)
  simpa [row] using h

theorem place_atom (m : Metrics) (base : Style) (c : Cls) (w : Int) (post pre : List Item) :
    ∀ s q x cs, ∃ a,
      (place .correct m base s q x (pre ++ .atom c w :: post) cs).placed[(classes pre).length]? =
        some a ∧ a.style = styleAfter s pre ∧ a.width = w ∧
      a.x = x + atomWidths pre + explicitWidth m s pre + gapWidths m
        ((place .correct m base s q x (pre ++ .atom c w :: post) cs).placed.take
          ((classes pre).length + 1)) := by
  induction pre with
  | nil =>
    intro s q x cs
    exact ⟨_, rfl, rfl, rfl, by
      simp [place, atomWidths, explicitWidth, gapWidths, classes, Policy.correct]⟩
  | cons i rest ih =>
    intro s q x cs
    rw [explicitWidth_cons]
    cases i with
    | atom d v =>
      obtain ⟨a, h1, h2, h3, h4⟩ := ih s (some (cs.headD d, s))
        (x + (gapAfter .correct q (cs.headD d) s : Int) * m.mu s.size + v) cs.tail
      refine ⟨a, h1, h2, h3, ?_⟩
      rw [h4]
      simp [place, atomWidths, atomWidth, explicitAt, gapWidths, classes, styleAfter,
        Policy.correct]
      omega
    | mu n =>
      obtain ⟨a, h1, h2, h3, h4⟩ := ih s q (x + n * m.mu s.size) cs
      refine ⟨a, h1, h2, h3, ?_⟩
      rw [h4]
      simp [place, atomWidths, atomWidth, explicitAt, classes, styleAfter, Policy.correct]
      omega
    | kern n =>
      obtain ⟨a, h1, h2, h3, h4⟩ := ih s q (x + n) cs
      refine ⟨a, h1, h2, h3, ?_⟩
      rw [h4]
      simp [place, atomWidths, atomWidth, explicitAt, classes, styleAfter, Policy.correct]
      omega
    | style n =>
      obtain ⟨a, h1, h2, h3, h4⟩ := ih ⟨n, false⟩ q x cs
      refine ⟨a, h1, h2, h3, ?_⟩
      rw [h4]
      simp [place, atomWidths, atomWidth, explicitAt, classes, styleAfter, Policy.correct]

theorem atoms_placed : AtomsPlaced .correct := by
  intro m s pre c w post
  have h := place_atom m s c w post pre s none 0 (rowClasses .correct (pre ++ .atom c w :: post))
  simpa [row] using h

theorem place_length (m : Metrics) (base : Style) (items : List Item) :
    ∀ s q x cs, (place .correct m base s q x items cs).placed.length = (classes items).length := by
  induction items with
  | nil => intros; rfl
  | cons i rest ih =>
    intro s q x cs
    cases i with
    | atom c w => simp [place, classes, ih]
    | mu n => exact ih _ _ _ _
    | kern n => exact ih _ _ _ _
    | style n => exact ih _ _ _ _

theorem explicitWidth_snoc_atom (m : Metrics) (c : Cls) (w : Int) (pre : List Item) :
    ∀ s, explicitWidth m s (pre ++ [.atom c w]) = explicitWidth m s pre := by
  induction pre with
  | nil => intro s; rfl
  | cons i rest ih => intro s; rw [List.cons_append, explicitWidth_cons, explicitWidth_cons, ih]

theorem no_outer_space : NoOuterSpace .correct := by
  refine ⟨?_, ?_, ?_⟩
  · intro m s items a h
    rw [List.head?_eq_getElem?] at h
    exact place_head_gap _ _ _ _ _ _ _ _ h
  · intro m s c w rest
    exact ⟨_, rfl, by simp [gapAfter, Policy.correct]⟩
  · intro m s pre c w
    obtain ⟨a, h1, _, _, h4⟩ := atoms_placed m s pre c w []
    have hl : (row .correct m s (pre ++ [.atom c w])).placed.length = (classes pre).length + 1 := by
      rw [row, place_length]; simp [classes]
    refine ⟨a, ?_, ?_⟩
    · rw [List.getLast?_eq_getElem?, hl]; exact h1
    · rw [width_is_sum, h4, explicitWidth_snoc_atom, List.take_of_length_le (Nat.le_of_eq hl)]
      simp [atomWidths, atomWidth]
      omega

theorem place_transparent (m : Metrics) (base : Style) (items : List Item) :
    ∀ s q x y cs,
      (place .correct m base s q x items cs).placed.map (fun a => (a.cls, a.style, a.gap)) =
        (place .correct m base s q y (items.filter fun i => !i.isSpace) cs).placed.map
          fun a => (a.cls, a.style, a.gap) := by
  induction items with
  | nil => intros; rfl
  | cons i rest ih =>
    intro s q x y cs
    cases i with
    | atom c w =>
      simp only [place, List.map_cons]
      exact congrArg _ (ih _ _ _ _ _)
    | mu n => exact ih _ _ _ _ _
    | kern n => exact ih _ _ _ _ _
    | style n => exact ih _ _ _ _ _

theorem classes_filter (items : List Item) :
    classes (items.filter fun i => !i.isSpace) = classes items := by
  induction items with
  | nil => rfl
  | cons i rest ih => cases i <;> simp_all [classes, Item.isSpace]

theorem explicit_space_is_transparent : ExplicitSpaceIsTransparent .correct := by
  intro m s items
  have h : rowClasses .correct (items.filter fun i => !i.isSpace) = rowClasses .correct items :=
    congrArg (demote .correct) (classes_filter items)
  rw [row, row, h]
  exact place_transparent _ _ _ _ _ _ _ _

theorem documented_examples : DocumentedExamples .correct := by
  unfold DocumentedExamples
  decide +kernel

end AnthologyMathSpacing
