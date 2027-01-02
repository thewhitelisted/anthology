import AnthologyWriteback.SetProofs

namespace AnthologyWriteback

open Anthology AnthologyAgenda
open AnthologyParse (Span)

def inSpans (spans : List Span) (i : Nat) : Bool := spans.any (fun s => decide (s.start ≤ i ∧ i < s.stop))

def outsideFrom (off : Nat) (l : Bytes) (spans : List Span) : Bytes :=
  ((l.zipIdx off).filter (fun x => !inSpans spans x.2)).map (·.1)

theorem outside_append (off : Nat) (a b : Bytes) (spans : List Span) :
    outsideFrom off (a ++ b) spans = outsideFrom off a spans ++ outsideFrom (off + a.length) b spans := by
  unfold outsideFrom
  rw [List.zipIdx_append, List.filter_append, List.map_append]

theorem outside_clear (l : Bytes) (spans : List Span) : ∀ off,
    (∀ i, off ≤ i → i < off + l.length → inSpans spans i = false) → outsideFrom off l spans = l := by
  induction l with
  | nil => intro off _; rfl
  | cons c l ih =>
    intro off h
    have rest := ih (off + 1) (fun i a b => h i (by omega) (by simp; omega))
    unfold outsideFrom at rest ⊢
    rw [List.zipIdx_cons, List.filter_cons, h off (Nat.le_refl _) (by simp)]
    simp only [Bool.not_false, ite_true, List.map_cons, rest]

theorem outside_covered (l : Bytes) (spans : List Span) : ∀ off,
    (∀ i, off ≤ i → i < off + l.length → inSpans spans i = true) → outsideFrom off l spans = [] := by
  induction l with
  | nil => intro off _; rfl
  | cons c l ih =>
    intro off h
    have rest := ih (off + 1) (fun i a b => h i (by omega) (by simp; omega))
    unfold outsideFrom at rest ⊢
    rw [List.zipIdx_cons, List.filter_cons, h off (Nat.le_refl _) (by simp)]
    simpa using rest

theorem outside_pieces (p u q v w : Bytes) (spans : List Span)
    (only : ∀ s ∈ spans, s = ⟨p.length, p.length + u.length⟩ ∨
      s = ⟨p.length + u.length + q.length, p.length + u.length + q.length + v.length⟩)
    (hu : u ≠ [] → (⟨p.length, p.length + u.length⟩ : Span) ∈ spans)
    (hv : v ≠ [] → (⟨p.length + u.length + q.length,
      p.length + u.length + q.length + v.length⟩ : Span) ∈ spans) :
    outside (p ++ u ++ q ++ v ++ w) spans = p ++ q ++ w := by
  have clear : ∀ i, (i < p.length ∨ p.length + u.length ≤ i) →
      (i < p.length + u.length + q.length ∨ p.length + u.length + q.length + v.length ≤ i) →
      inSpans spans i = false := by
    intro i a b
    refine List.any_eq_false.2 (fun s hs => ?_)
    rcases only s hs with rfl | rfl <;> simp only [decide_eq_true_eq] <;> omega
  have inside : ∀ s ∈ spans, ∀ i, s.start ≤ i → i < s.stop → inSpans spans i = true :=
    fun s hs i a b => List.any_eq_true.2 ⟨s, hs, decide_eq_true ⟨a, b⟩⟩
  have gone : ∀ off (l : Bytes), (l ≠ [] → (⟨off, off + l.length⟩ : Span) ∈ spans) →
      outsideFrom off l spans = [] := by
    intro off l h
    cases l with
    | nil => rfl
    | cons c l => exact outside_covered _ _ _ (fun i a b => inside _ (h (by simp)) i a b)
  show outsideFrom 0 _ spans = _
  rw [outside_append, outside_append, outside_append, outside_append]
  simp only [List.length_append, Nat.zero_add]
  rw [outside_clear p spans 0 (fun i a b => clear i (by omega) (by omega)),
    outside_clear q spans _ (fun i a b => clear i (by omega) (by omega)),
    outside_clear w spans _ (fun i a b => clear i (by omega) (by omega)),
    gone _ u hu, gone _ v hv]
  simp

variable {text : Bytes} {r : TaskSyntax} {x y xh yh : Splice} {m mx my : Meaning}

def firstOf (text : Bytes) (r : TaskSyntax) (m : Meaning) : Option Token := (validTokens text r m).head?

structure Hat (text : Bytes) (r : TaskSyntax) (x : Splice) (m : Meaning) (hat : Splice) : Prop where
  same : ∀ next : Bytes, (∀ t, firstOf text r m = some t → tokenOk next t = true ∧
    meaning next t = meaning text t) → splice next [x] = splice next [hat]
  put : hat.put = (if (firstOf text r m).isNone then [32] else []) ++ tokenText m
  old : (firstOf text r m = none ∧ (hat.span = ⟨lineEnd text r, lineEnd text r⟩ ∨
      hat.span = ⟨r.checkbox.stop, r.checkbox.stop⟩)) ∨
    ∃ t, firstOf text r m = some t ∧ t ∈ r.lineTokens text ∧ hat.span = t.span
  low : r.checkbox.stop ≤ hat.span.start
  high : hat.span.stop ≤ lineEnd text r
  order : hat.span.start ≤ hat.span.stop
  inner : hat.span.start ≤ x.span.start ∧ x.span.stop ≤ hat.span.stop
  proper : x = hat ∨ x.span.start < x.span.stop
  length : x.put.length + (hat.span.stop - hat.span.start) =
    hat.put.length + (x.span.stop - x.span.start)

theorem puts_hat (ok : lineOk text r = true) (puts : Puts text r x m) : ∃ hat, Hat text r x m hat := by
  have ends := line_end_bounds ok
  rcases puts with ⟨none_, p, hp, rfl⟩ | ⟨t, rest, list, h⟩
  · have first : firstOf text r m = none := by unfold firstOf; rw [none_]; rfl
    refine ⟨insertAt m p, fun _ _ => rfl, by rw [first]; rfl,
      Or.inl ⟨first, hp.imp (fun h => by rw [h]; rfl) (fun h => by rw [h]; rfl)⟩, ?_, ?_,
      Nat.le_refl _, ⟨Nat.le_refl _, Nat.le_refl _⟩, Or.inl rfl, rfl⟩
    · rcases hp with rfl | rfl <;> simp only [insertAt] <;> omega
    · rcases hp with rfl | rfl <;> simp only [insertAt] <;> omega
  · have first : firstOf text r m = some t := by unfold firstOf; rw [list]; rfl
    obtain ⟨on, k, read, same⟩ := valid_on_line (show t ∈ validTokens text r m by rw [list]; simp)
    obtain ⟨tok, low, high⟩ := line_token ok on
    have b := tokenOk_bounds tok
    rcases h with ⟨_, rfl⟩ | ⟨d, date, rfl⟩
    · exact ⟨⟨t.span, tokenText m⟩, fun _ _ => rfl, by rw [first]; rfl, Or.inr ⟨t, first, on, rfl⟩, low, high,
        by dsimp only; omega, ⟨Nat.le_refl _, Nat.le_refl _⟩, Or.inl rfl, rfl⟩
    · have lay : Lay text m ⟨t.arg, formatDate d⟩ [t] t.span.start ⟨t.span, tokenText m⟩ :=
        .date tok read same date
      have ten := (date_same tok read same date).1
      refine ⟨⟨t.span, tokenText m⟩, fun next h => ?_, by rw [first]; rfl, Or.inr ⟨t, first, on, rfl⟩,
        low, high, by dsimp only; omega, by dsimp only; omega, Or.inr (by dsimp only; omega), lay.length⟩
      have now := h t first
      exact (date_same now.1 (now.2.trans read) same date).2.2.2

theorem hats_order (ok : lineOk text r = true) (hx : Hat text r x mx xh) (hy : Hat text r y my yh)
    (kinds : ∀ k, sameKind mx k = true → sameKind my k = false)
    (order : x.span.stop ≤ y.span.start) : xh.span.stop ≤ yh.span.start := by
  have apart : xh.span.stop ≤ yh.span.start ∨ yh.span.stop ≤ xh.span.start := by
    have lx := hx.low
    have ly := hy.low
    have ux := hx.high
    have uy := hy.high
    rcases hx.old with ⟨_, h⟩ | ⟨t, ft, on, h⟩
    · rcases h with h | h <;> rw [h] at * <;> dsimp only at * <;> omega
    · rcases hy.old with ⟨_, h'⟩ | ⟨t', ft', on', h'⟩
      · rcases h' with h' | h' <;> rw [h'] at * <;> dsimp only at * <;> omega
      · rw [h, h']
        refine tokens_apart ok on on' ?_
        rintro rfl
        obtain ⟨_, k, read, same⟩ := valid_on_line (List.mem_of_head? ft)
        obtain ⟨_, k', read', same'⟩ := valid_on_line (List.mem_of_head? ft')
        rw [read] at read'
        cases read'
        rw [kinds k same] at same'
        cases same'
  have ox := hx.order
  have oy := hy.order
  have ix := hx.inner
  have iy := hy.inner
  rcases apart with h | h
  · exact h
  · rcases hx.proper with rfl | px
    · rcases hy.proper with rfl | py
      · exact order
      · omega
    · rcases hy.proper with rfl | py <;> omega

theorem slice_split {text : Bytes} {i j k : Nat} (h : i ≤ j) (h' : j ≤ k) :
    slice text ⟨i, k⟩ = slice text ⟨i, j⟩ ++ slice text ⟨j, k⟩ := by
  simp only [slice]
  rw [show k - i = (j - i) + (k - j) by omega, List.take_add, List.drop_drop,
    show i + (j - i) = j by omega]

theorem text_pieces {text : Bytes} {i j k l : Nat} (h1 : i ≤ j) (h2 : j ≤ k) (h3 : k ≤ l) :
    text = text.take i ++ slice text ⟨i, j⟩ ++ slice text ⟨j, k⟩ ++ slice text ⟨k, l⟩ ++ text.drop l := by
  have cut : ∀ {i j : Nat}, i ≤ j → text.drop i = slice text ⟨i, j⟩ ++ text.drop j := by
    intro i j h
    simp only [slice]
    rw [show text.drop j = (text.drop i).drop (j - i) by rw [List.drop_drop]; congr 1; omega,
      List.take_append_drop]
  rw [List.append_assoc, ← cut h3, List.append_assoc, ← cut h2, List.append_assoc, ← cut h1,
    List.take_append_drop]

def oldSpans (text : Bytes) (r : TaskSyntax) (ms : List Meaning) : List Span :=
  (ms.filterMap (firstOf text r)).map (·.span)

theorem Hat.spans (h : Hat text r x m xh) : (∀ t, firstOf text r m = some t → t.span = xh.span) ∧
    (xh.span.start < xh.span.stop → ∃ t, firstOf text r m = some t) := by
  rcases h.old with ⟨none_, eq | eq⟩ | ⟨t, some_, _, eq⟩
  · exact ⟨fun t h => (by rw [none_] at h; cases h), fun h => (by rw [eq] at h; simp at h)⟩
  · exact ⟨fun t h => (by rw [none_] at h; cases h), fun h => (by rw [eq] at h; simp at h)⟩
  · exact ⟨fun t' h => (by rw [some_] at h; cases h; exact eq.symm), fun _ => ⟨t, some_⟩⟩

theorem mem_old_spans {ms : List Meaning} {s : Span} : s ∈ oldSpans text r ms ↔
    ∃ m ∈ ms, ∃ t, firstOf text r m = some t ∧ t.span = s := by
  simp only [oldSpans, List.mem_map, List.mem_filterMap]
  constructor
  · rintro ⟨t, ⟨m, hm, h⟩, rfl⟩; exact ⟨m, hm, t, h, rfl⟩
  · rintro ⟨m, hm, t, h, rfl⟩; exact ⟨t, ⟨m, hm, h⟩, rfl⟩

theorem one_outside (fits : lineEnd text r ≤ text.length) (h : Hat text r x m xh) :
    let span : Span := ⟨xh.span.start, xh.span.start + xh.put.length⟩
    slice (splice text [xh]) span = xh.put ∧
      outside (splice text [xh]) [span] = outside text (oldSpans text r [m]) := by
  have order := h.order
  have high := h.high
  have len : (text.take xh.span.start).length = xh.span.start := by simp; omega
  have cut := slice_length text (a := xh.span.start) (b := xh.span.stop) (by omega)
  dsimp only
  rw [one_splice]
  refine ⟨slice_middle _ _ _ len.symm rfl, ?_⟩
  have new := outside_pieces (text.take xh.span.start) xh.put [] [] (text.drop xh.span.stop)
    [⟨xh.span.start, xh.span.start + xh.put.length⟩] (by rw [len]; simp) (by rw [len]; simp) (by simp)
  have old := outside_pieces (text.take xh.span.start) (slice text ⟨xh.span.start, xh.span.stop⟩) [] []
    (text.drop xh.span.stop) (oldSpans text r [m])
    (fun s hs => by
      obtain ⟨m', hm, t, first, rfl⟩ := mem_old_spans.1 hs
      cases List.mem_singleton.1 hm
      refine Or.inl ?_
      rw [h.spans.1 t first, len, cut, show xh.span.start + (xh.span.stop - xh.span.start) =
        xh.span.stop by omega])
    (fun ne => by
      have : xh.span.start < xh.span.stop := by
        have := List.length_pos_iff.2 ne
        omega
      obtain ⟨t, first⟩ := h.spans.2 this
      refine mem_old_spans.2 ⟨m, by simp, t, first, ?_⟩
      rw [h.spans.1 t first, len, cut, show xh.span.start + (xh.span.stop - xh.span.start) =
        xh.span.stop by omega])
    (by simp)
  simp only [List.append_nil] at new old
  rw [new]
  have whole := text_pieces (text := text) order (Nat.le_refl xh.span.stop) (Nat.le_refl xh.span.stop)
  have empty : slice text ⟨xh.span.stop, xh.span.stop⟩ = [] := by simp [slice]
  rw [empty, List.append_nil, List.append_nil] at whole
  exact old.symm.trans (congrArg (fun z => outside z (oldSpans text r [m])) whole.symm)

theorem two_outside (fits : lineEnd text r ≤ text.length) (hx : Hat text r x mx xh)
    (hy : Hat text r y my yh) (order : xh.span.stop ≤ yh.span.start) (spans : List Span)
    (ms : List Meaning) (hms : ∀ m, m ∈ ms ↔ m = mx ∨ m = my)
    (hs : ∀ s, s ∈ spans ↔ s = ⟨xh.span.start, xh.span.start + xh.put.length⟩ ∨
      s = ⟨yh.span.start + xh.put.length - (xh.span.stop - xh.span.start),
        yh.span.start + xh.put.length - (xh.span.stop - xh.span.start) + yh.put.length⟩) :
    let next := splice (splice text [yh]) [xh]
    slice next ⟨xh.span.start, xh.span.start + xh.put.length⟩ = xh.put ∧
      slice next ⟨yh.span.start + xh.put.length - (xh.span.stop - xh.span.start),
        yh.span.start + xh.put.length - (xh.span.stop - xh.span.start) + yh.put.length⟩ = yh.put ∧
      outside next spans = outside text (oldSpans text r ms) := by
  have ox := hx.order
  have oy := hy.order
  have high := hy.high
  have len : (text.take xh.span.start).length = xh.span.start := by simp; omega
  have cutx := slice_length text (a := xh.span.start) (b := xh.span.stop) (by omega)
  have cuty := slice_length text (a := yh.span.start) (b := yh.span.stop) (by omega)
  have cutm := slice_length text (a := xh.span.stop) (b := yh.span.start) (by omega)
  dsimp only
  have bytes : splice (splice text [yh]) [xh] = text.take xh.span.start ++ xh.put ++
      slice text ⟨xh.span.stop, yh.span.start⟩ ++ yh.put ++ text.drop yh.span.stop := by
    rw [← two_splices ox oy order (by omega)]
    simp [splice, spliceFrom, slice]
  rw [bytes]
  have starty : xh.span.start + xh.put.length + (yh.span.start - xh.span.stop) =
      yh.span.start + xh.put.length - (xh.span.stop - xh.span.start) := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [List.append_assoc, List.append_assoc]
    exact slice_middle _ _ _ len.symm rfl
  · exact slice_middle _ _ _ (by simp only [List.length_append, len, cutm]; omega) rfl
  have new := outside_pieces (text.take xh.span.start) xh.put (slice text ⟨xh.span.stop, yh.span.start⟩)
    yh.put (text.drop yh.span.stop) spans
    (fun s h => by rw [len, cutm, starty]; exact (hs s).1 h)
    (fun _ => by rw [len]; exact (hs _).2 (Or.inl rfl))
    (fun _ => by rw [len, cutm, starty]; exact (hs _).2 (Or.inr rfl))
  have spanx : (⟨xh.span.start, xh.span.start + (xh.span.stop - xh.span.start)⟩ : Span) = xh.span := by
    rw [show xh.span.start + (xh.span.stop - xh.span.start) = xh.span.stop by omega]
  have spany : (⟨xh.span.start + (xh.span.stop - xh.span.start) + (yh.span.start - xh.span.stop),
      xh.span.start + (xh.span.stop - xh.span.start) + (yh.span.start - xh.span.stop) +
        (yh.span.stop - yh.span.start)⟩ : Span) = yh.span := by
    rw [show xh.span.start + (xh.span.stop - xh.span.start) + (yh.span.start - xh.span.stop) =
      yh.span.start by omega, show yh.span.start + (yh.span.stop - yh.span.start) = yh.span.stop by omega]
  have old := outside_pieces (text.take xh.span.start) (slice text ⟨xh.span.start, xh.span.stop⟩)
    (slice text ⟨xh.span.stop, yh.span.start⟩) (slice text ⟨yh.span.start, yh.span.stop⟩)
    (text.drop yh.span.stop) (oldSpans text r ms)
    (fun s h => by
      rw [len, cutx, cutm, cuty, spanx, spany]
      obtain ⟨m, hm, t, first, rfl⟩ := mem_old_spans.1 h
      rcases (hms m).1 hm with rfl | rfl
      · exact Or.inl (hx.spans.1 t first)
      · exact Or.inr (hy.spans.1 t first))
    (fun ne => by
      rw [len, cutx, spanx]
      obtain ⟨t, first⟩ := hx.spans.2 (by have := List.length_pos_iff.2 ne; omega)
      exact mem_old_spans.2 ⟨mx, (hms _).2 (Or.inl rfl), t, first, hx.spans.1 t first⟩)
    (fun ne => by
      rw [len, cutx, cutm, cuty, spany]
      obtain ⟨t, first⟩ := hy.spans.2 (by have := List.length_pos_iff.2 ne; omega)
      exact mem_old_spans.2 ⟨my, (hms _).2 (Or.inr rfl), t, first, hy.spans.1 t first⟩)
  rw [new]
  exact old.symm.trans (congrArg (fun z => outside z (oldSpans text r ms))
    (text_pieces (text := text) ox order oy).symm)

theorem two_hats (ok : lineOk text r = true) (fits : lineEnd text r ≤ text.length)
    (hx : Hat text r x mx xh) (hy : Hat text r y my yh) (px : x.span.start ≤ x.span.stop)
    (py : y.span.start ≤ y.span.stop) (order : x.span.stop ≤ y.span.start)
    (le : xh.span.stop ≤ yh.span.start) :
    splice text [x, y] = splice (splice text [yh]) [xh] := by
  have iy := hy.inner
  have oy := hy.order
  have high := hy.high
  rw [two_splices px py order (by omega), hy.same text (fun t h =>
    ⟨(line_token ok (valid_on_line (List.mem_of_head? h)).1).1, rfl⟩)]
  refine hx.same _ (fun t h => ?_)
  have tok := (line_token ok (valid_on_line (List.mem_of_head? h)).1).1
  have b := tokenOk_boundaries tok
  have left : t.span.stop ≤ yh.span.start := by rw [hx.spans.1 t h]; exact le
  have stay : ∀ s : Span, s.start < yh.span.start → moved yh s = s := by
    intro s h; unfold moved; rw [ite_eq_right (by omega)]
  have same : movedToken yh t = t := by
    unfold movedToken
    rw [stay t.span (by omega), stay t.name (by omega), stay t.arg (by omega)]
  have now := token_ok_moved oy (by omega) tok (Or.inl left)
  rwa [same] at now

theorem bom_stays {file text : Bytes} (h : bomOf text = bomOf (bodyOf file)) :
    bomOf (bomOf file ++ text) = bomOf file := by
  by_cases hpre : bom.isPrefixOf file = true
  · have hbf : bomOf file = bom := by simp [bomOf, hpre]
    rw [hbf]
    simp [bomOf, bom, List.isPrefixOf]
  · have hbf : bomOf file = [] := by simp [bomOf, hpre]
    have hbd : bodyOf file = file := by simp [bodyOf, hbf]
    rw [hbd] at h
    rw [hbf, List.nil_append, h, hbf]

theorem only_the_tokens_change_proof : OnlyTheTokensChange run := by
  intro parse path file s today a b c h hset
  obtain ⟨new, edits, w, file_, body⟩ := wrote h
  have line := w.line
  have planned := w.planned
  have task : b.task = taskOf path (bodyOf file) b.source := congrArg (fun e : Entry => e.task) w.old
  rw [task] at planned
  have plan := set_cases line hset planned
  have inside := set_tokens_insideLine line hset planned
  have ends := line_end_bounds line
  have box := box_inside line
  have cb := checkbox_bounds line
  have offset : b.offset = b.source.lineStart (bodyOf file) :=
    congrArg (fun e : Entry => e.offset) w.old
  have start_le : b.source.lineStart (bodyOf file) ≤ b.source.checkbox.start := cb.1
  have order := set_edits_in_order plan
  have puts := set_edits_put plan
  have bounds : ∀ e ∈ edits, b.source.checkbox.stop ≤ e.span.start ∧ e.span.start ≤ e.span.stop ∧
      e.span.stop ≤ (bodyOf file).length := by
    intro e he
    obtain ⟨m, _, put⟩ := puts e he
    have := puts_bounds line put
    omega
  have moves := splice_lineStop_of_cb (edits := edits) line inside
    ⟨fun e he => (bounds e he).2, order.2⟩ (fun e he => by have := (bounds e he).1; omega)
  have width : b.offset + c.line.length = b.source.lineStop (bodyOf file) +
      (edits.map (·.put.length)).sum - (edits.map (fun e => e.span.stop - e.span.start)).sum := by
    have whole := isLineAt_is_lineAt
      (isLineAt_everywhere (splice (bodyOf file) edits) b.source.checkbox.start)
    have text_ : c.line = lineAt (splice (bodyOf file) edits) b.offset := congrArg Facts.line w.facts
    rw [text_, offset, ← moves.1, whole.2, lineStop_eq]
    exact moves.2
  have known : ∀ m t, firstOf (bodyOf file) b.source m = some t →
      tokenOk (bodyOf file) t = true ∧ meaning (bodyOf file) t = meaning (bodyOf file) t :=
    fun m t h => ⟨(line_token line (valid_on_line (List.mem_of_head? h)).1).1, rfl⟩
  dsimp only
  rw [body, file_]
  refine ⟨?_, ?_⟩
  · exact bom_stays w.same
  show ∃ spans : List Span, spans.map (slice (splice (bodyOf file) edits)) =
      (asked a).map (fun m => (if (firstOf (bodyOf file) b.source m).isNone then [32] else []) ++
        tokenText m) ∧
    (∀ x ∈ spans, b.offset < x.start ∧ x.stop ≤ b.offset + c.line.length) ∧
    outside (splice (bodyOf file) edits) spans = outside (bodyOf file)
      (oldSpans (bodyOf file) b.source (asked a))
  rw [width, offset]
  cases plan with
  | @one a m x only put =>
    obtain ⟨hat, hx⟩ := puts_hat line put
    have low := hx.low
    have high := hx.high
    have ordered := hx.order
    have len := hx.length
    have ix := hx.inner
    obtain ⟨one, two⟩ := one_outside (by omega) hx
    rw [hx.same _ (known m), only]
    refine ⟨[⟨hat.span.start, hat.span.start + hat.put.length⟩], ?_, ?_, two⟩
    · simp only [List.map_cons, List.map_nil, one]
      rw [hx.put]
    · intro z hz
      rw [List.mem_singleton] at hz
      subst hz
      have := bounds x (by simp)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
  | @ruleFirst rule d x y px py apart =>
    obtain ⟨xh, hx⟩ := puts_hat line px
    obtain ⟨yh, hy⟩ := puts_hat line py
    have lowx := hx.low
    have lowy := hy.low
    have highx := hx.high
    have highy := hy.high
    have ox := hx.order
    have oy := hy.order
    have lenx := hx.length
    have leny := hy.length
    have ix := hx.inner
    have iy := hy.inner
    have bx := bounds x (by simp)
    have by_ := bounds y (by simp)
    have le := hats_order line hx hy (rule_or_sched rule d) apart
    have pieces := two_outside (by omega) hx hy le
      [⟨xh.span.start, xh.span.start + xh.put.length⟩,
      ⟨yh.span.start + xh.put.length - (xh.span.stop - xh.span.start),
        yh.span.start + xh.put.length - (xh.span.stop - xh.span.start) + yh.put.length⟩]
      (asked (.setRepeat rule (some d))) (by simp [asked]) (by simp)
    dsimp only at pieces
    rw [two_hats line (by omega) hx hy (by omega) (by omega) apart le]
    refine ⟨_, ?_, ?_, pieces.2.2⟩
    · simp only [asked, Option.toList_some, List.map_cons, List.map_nil, pieces.1, pieces.2.1]
      rw [hx.put, hy.put]
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rcases hz with rfl | rfl <;> dsimp only <;> omega
  | @dateFirst rule d x y px py apart =>
    obtain ⟨xh, hx⟩ := puts_hat line px
    obtain ⟨yh, hy⟩ := puts_hat line py
    have lowx := hx.low
    have lowy := hy.low
    have highx := hx.high
    have highy := hy.high
    have ox := hx.order
    have oy := hy.order
    have lenx := hx.length
    have leny := hy.length
    have ix := hx.inner
    have iy := hy.inner
    have bx := bounds x (by simp)
    have by_ := bounds y (by simp)
    have le := hats_order line hy hx (fun k h => by
      cases k <;> first | rfl | cases h) apart
    have pieces := two_outside (by omega) hy hx le
      [⟨xh.span.start + yh.put.length - (yh.span.stop - yh.span.start),
        xh.span.start + yh.put.length - (yh.span.stop - yh.span.start) + xh.put.length⟩,
      ⟨yh.span.start, yh.span.start + yh.put.length⟩]
      (asked (.setRepeat rule (some d))) (by simp [asked, or_comm]) (by simp [or_comm])
    dsimp only at pieces
    rw [two_hats line (by omega) hy hx (by omega) (by omega) apart le]
    refine ⟨_, ?_, ?_, pieces.2.2⟩
    · simp only [asked, Option.toList_some, List.map_cons, List.map_nil, pieces.1, pieces.2.1]
      rw [hx.put, hy.put]
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rcases hz with rfl | rfl <;> dsimp only <;> omega

end AnthologyWriteback
