import AnthologyLinks.Rewrite

namespace AnthologyLinks

theorem slice_length {text : Bytes} {a b : Nat} (h : b ≤ text.length) :
    (slice text a b).length = b - a := by
  simp only [slice, List.length_take, List.length_drop]
  omega

theorem slice_drop (text : Bytes) {a b : Nat} (h : a ≤ b) :
    slice text a b ++ text.drop b = text.drop a := by
  have : text.drop b = (text.drop a).drop (b - a) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [slice, this, List.take_append_drop]

theorem slice_append (text : Bytes) {a b c : Nat} (h : a ≤ b) (h' : b ≤ c) :
    slice text a b ++ slice text b c = slice text a c := by
  have hb : text.drop b = (text.drop a).drop (b - a) := by
    rw [List.drop_drop]
    congr 1
    omega
  have hc : c - a = (b - a) + (c - b) := by omega
  rw [slice, slice, slice, hb, hc, List.take_add]

theorem slice_one {text : Bytes} {a : Nat} {x : UInt8} (h : text[a]? = some x) :
    slice text a (a + 1) = [x] := by
  obtain ⟨hl, hx⟩ := List.getElem?_eq_some_iff.1 h
  rw [slice, List.drop_eq_getElem_cons hl, hx]
  simp

theorem slice_middle {a b c : Bytes} {i j : Nat} (hi : i = a.length) (hj : j = i + b.length) :
    slice (a ++ (b ++ c)) i j = b := by
  subst hi hj
  simp [slice]

def spanFits (text : Bytes) (s : LinkSpan) : Prop :=
  s.start ≤ s.stop ∧ s.outerStop ≤ text.length ∧
    (s.angle = true → 1 ≤ s.start ∧ text[s.start - 1]? = some lt ∧ text[s.stop]? = some gt)

theorem spansOk_cons {text : Bytes} {pos : Nat} {s : LinkSpan} {rest : List LinkSpan} :
    spansOk text pos (s :: rest) = true ↔ pos ≤ s.outerStart ∧ spanFits text s ∧
      destOk (destAt text s) = true ∧ spansOk text s.outerStop rest = true := by
  simp only [spansOk, spanFits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.not_eq_true']
  cases s.angle <;> simp [and_assoc]

theorem outer_le {text : Bytes} {s : LinkSpan} (h : spanFits text s) :
    s.outerStart ≤ s.outerStop := by
  have := h.1
  unfold LinkSpan.outerStart LinkSpan.outerStop
  split <;> omega

theorem render_destAt {text : Bytes} {s : LinkSpan} (h : spanFits text s) :
    (destAt text s).render = slice text s.outerStart s.outerStop := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold Dest.render destAt LinkSpan.outerStart LinkSpan.outerStop
  cases ha : s.angle with
  | false => simp
  | true =>
    obtain ⟨h4, h5, h6⟩ := h3 ha
    have h5 := slice_one h5
    rw [show s.start - 1 + 1 = s.start by omega] at h5
    have h7 := slice_append text (a := s.start - 1) (b := s.start) (c := s.stop) (by omega) h1
    have h8 := slice_append text (a := s.start - 1) (b := s.stop) (c := s.stop + 1) (by omega)
      (by omega)
    rw [slice_one h6] at h8
    rw [h5] at h7
    simp only [ite_true]
    rw [← h8, ← h7]
    rfl

theorem rebuild_eq_weave (text : Bytes) (pos : Nat) (es : List (LinkSpan × Dest)) :
    rebuild text pos es =
      weave (outside text pos (es.map (·.1))) (es.map (fun e => e.2.render)) := by
  induction es generalizing pos with
  | nil => simp [rebuild, outside, weave]
  | cons e es ih => simp [rebuild, outside, weave, ih]

theorem rebuild_self {text : Bytes} {pos : Nat} {spans : List LinkSpan}
    (h : spansOk text pos spans = true) :
    rebuild text pos (spans.map (fun s => (s, destAt text s))) = text.drop pos := by
  induction spans generalizing pos with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨h1, h2, _, h4⟩ := spansOk_cons.1 h
    simp only [List.map_cons, rebuild]
    rw [ih h4, render_destAt h2, slice_append text h1 (outer_le h2),
      slice_drop text (Nat.le_trans h1 (outer_le h2))]

theorem spansOk_destOk {text : Bytes} {pos : Nat} {spans : List LinkSpan}
    (h : spansOk text pos spans = true) : ∀ s ∈ spans, destOk (destAt text s) = true := by
  induction spans generalizing pos with
  | nil => simp
  | cons s rest ih =>
    obtain ⟨_, _, h3, h4⟩ := spansOk_cons.1 h
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h3
    · exact ih h4 t ht

def placed (outer : Nat) (d : Dest) : LinkSpan :=
  ⟨if d.angle then outer + 1 else outer, (if d.angle then outer + 1 else outer) + d.raw.length,
    d.angle⟩

theorem respan_cons (pos out : Nat) (s : LinkSpan) (d : Dest) (rest : List (LinkSpan × Dest)) :
    respan pos out ((s, d) :: rest) = placed (out + (s.outerStart - pos)) d ::
      respan s.outerStop (out + (s.outerStart - pos) + d.render.length) rest := rfl

theorem placed_outerStart (outer : Nat) (d : Dest) : (placed outer d).outerStart = outer := by
  unfold placed LinkSpan.outerStart
  cases d.angle <;> simp

theorem placed_outerStop (outer : Nat) (d : Dest) :
    (placed outer d).outerStop = outer + d.render.length := by
  unfold placed LinkSpan.outerStop Dest.render
  cases d.angle
  · simp
  · simp
    omega

theorem placed_fits (before after : Bytes) (d : Dest) :
    destAt (before ++ (d.render ++ after)) (placed before.length d) = d ∧
      spanFits (before ++ (d.render ++ after)) (placed before.length d) := by
  obtain ⟨angle, raw⟩ := d
  cases angle with
  | false =>
    refine ⟨?_, by simp [placed], ?_, by simp [placed]⟩
    · simp only [destAt, placed, Dest.render, Bool.false_eq_true, ite_false]
      rw [slice_middle rfl rfl]
    · rw [placed_outerStop]
      simp only [List.length_append]
      omega
  | true =>
    have e : before ++ (Dest.render ⟨true, raw⟩ ++ after) =
        (before ++ [lt]) ++ (raw ++ (gt :: after)) := by simp [Dest.render]
    refine ⟨?_, by simp [placed], ?_, fun _ => ⟨by simp [placed], ?_, ?_⟩⟩
    · rw [e]
      simp only [destAt, placed, ite_true]
      rw [slice_middle (by simp) rfl]
    · rw [placed_outerStop]
      simp only [List.length_append]
      omega
    · simp [placed, Dest.render]
    · rw [e, ← List.append_assoc]
      simp only [placed, ite_true]
      have hi : before.length + 1 + raw.length = (before ++ [lt] ++ raw).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]
      rw [hi, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl

theorem respan_reads_back {text : Bytes} (es : List (LinkSpan × Dest)) (pos : Nat) (before : Bytes)
    (h : spansOk text pos (es.map (·.1)) = true) (hd : ∀ e ∈ es, destOk e.2 = true) :
    spansOk (before ++ rebuild text pos es) before.length (respan pos before.length es) = true ∧
    outside (before ++ rebuild text pos es) before.length (respan pos before.length es) =
      outside text pos (es.map (·.1)) ∧
    (respan pos before.length es).map (destAt (before ++ rebuild text pos es)) = es.map (·.2) := by
  induction es generalizing pos before with
  | nil => simp [spansOk, respan, outside, rebuild]
  | cons e es ih =>
    obtain ⟨s, d⟩ := e
    obtain ⟨h1, h2, _, h4⟩ := spansOk_cons.1 h
    have hlen : (slice text pos s.outerStart).length = s.outerStart - pos :=
      slice_length (Nat.le_trans (outer_le h2) h2.2.1)
    have ht : before ++ rebuild text pos ((s, d) :: es) =
        (before ++ slice text pos s.outerStart) ++ (d.render ++ rebuild text s.outerStop es) := by
      simp [rebuild]
    have ht' : before ++ rebuild text pos ((s, d) :: es) =
        (before ++ slice text pos s.outerStart ++ d.render) ++ rebuild text s.outerStop es := by
      simp [rebuild]
    have hb : before.length + (s.outerStart - pos) =
        (before ++ slice text pos s.outerStart).length := by simp [hlen]
    have hb' : (before ++ slice text pos s.outerStart).length + d.render.length =
        (before ++ slice text pos s.outerStart ++ d.render).length := by simp [Nat.add_assoc]
    obtain ⟨p1, p2⟩ := placed_fits (before ++ slice text pos s.outerStart)
      (rebuild text s.outerStop es) d
    obtain ⟨i1, i2, i3⟩ := ih s.outerStop (before ++ slice text pos s.outerStart ++ d.render) h4
      (fun e he => hd e (List.mem_cons_of_mem _ he))
    rw [← ht] at p1 p2
    rw [← ht'] at i1 i2 i3
    rw [respan_cons, hb, hb']
    refine ⟨spansOk_cons.2 ⟨?_, p2, ?_, ?_⟩, ?_, ?_⟩
    · rw [placed_outerStart]
      simp
    · rw [p1]
      exact hd _ List.mem_cons_self
    · rw [placed_outerStop, hb']
      exact i1
    · simp only [outside, List.map_cons]
      rw [placed_outerStart, placed_outerStop, hb', i2]
      congr 1
      rw [ht, List.append_assoc]
      exact slice_middle rfl (by simp)
    · rw [List.map_cons, List.map_cons, p1, i3]

theorem respan_unique {text text' : Bytes} (es : List (LinkSpan × Dest)) (pos pos' : Nat)
    (spans : List LinkSpan) (h : spansOk text pos (es.map (·.1)) = true)
    (h' : spansOk text' pos' spans = true)
    (ho : outside text' pos' spans = outside text pos (es.map (·.1)))
    (hd : spans.map (destAt text') = es.map (·.2)) : spans = respan pos pos' es := by
  induction es generalizing pos pos' spans with
  | nil =>
    have : spans = [] := by simpa using hd
    rw [this]
    rfl
  | cons e es ih =>
    obtain ⟨s, d⟩ := e
    cases spans with
    | nil => simp at hd
    | cons s' rest =>
      simp only [List.map_cons, List.cons.injEq] at hd
      obtain ⟨h1, h2, _, h4⟩ := spansOk_cons.1 h
      obtain ⟨h1', h2', _, h4'⟩ := spansOk_cons.1 h'
      simp only [outside, List.map_cons, List.cons.injEq] at ho
      have hl := congrArg List.length ho.1
      rw [slice_length (Nat.le_trans (outer_le h2') h2'.2.1),
        slice_length (Nat.le_trans (outer_le h2) h2.2.1)] at hl
      have hs : s' = placed (pos' + (s.outerStart - pos)) d := by
        rw [← hl, ← hd.1]
        have hle := h2'.1
        have ho' := h2'.2.1
        have ha := h2'.2.2
        obtain ⟨start, stop, angle⟩ := s'
        cases angle with
        | false =>
          simp only [placed, destAt, LinkSpan.outerStart, LinkSpan.outerStop, Bool.false_eq_true,
            ite_false, LinkSpan.mk.injEq, and_true] at h1' ho' hle ⊢
          rw [slice_length ho']
          omega
        | true =>
          have ha := (ha rfl).1
          simp only [placed, destAt, LinkSpan.outerStart, LinkSpan.outerStop, ite_true,
            LinkSpan.mk.injEq, and_true] at h1' ho' hle ha ⊢
          rw [slice_length (by omega)]
          omega
      rw [respan_cons, ← hs]
      have hstop : s'.outerStop = pos' + (s.outerStart - pos) + d.render.length := by
        rw [hs, placed_outerStop]
      rw [← hstop, ← ih s.outerStop s'.outerStop rest h4 h4' ho.2 hd.2]

theorem spanLe_total (s t : LinkSpan) : spanLe s t = true ∨ spanLe t s = true := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨a', b', c'⟩ := t
  simp only [spanLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  cases c <;> cases c' <;> simp <;> omega

theorem spanLe_trans {s t u : LinkSpan} (h : spanLe s t = true) (h' : spanLe t u = true) :
    spanLe s u = true := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨a', b', c'⟩ := t
  obtain ⟨a'', b'', c''⟩ := u
  simp only [spanLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h h' ⊢
  cases c <;> cases c' <;> cases c'' <;> simp at h h' ⊢ <;> omega

theorem spanLe_antisymm {s t : LinkSpan} (h : spanLe s t = true) (h' : spanLe t s = true) :
    s = t := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨a', b', c'⟩ := t
  simp only [spanLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h h'
  cases c <;> cases c' <;> simp at h h' ⊢ <;> omega

theorem insertSpan_perm (s : LinkSpan) (l : List LinkSpan) : (insertSpan s l).Perm (s :: l) := by
  induction l with
  | nil => exact .refl _
  | cons t l ih =>
    simp only [insertSpan]
    split
    · exact .refl _
    · exact (ih.cons t).trans (.swap s t l)

theorem sortSpans_perm (l : List LinkSpan) : (sortSpans l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons s l ih => exact (insertSpan_perm s _).trans (ih.cons s)

theorem insertSpan_sorted {s : LinkSpan} {l : List LinkSpan}
    (h : l.Pairwise (fun a b => spanLe a b = true)) :
    (insertSpan s l).Pairwise (fun a b => spanLe a b = true) := by
  induction l with
  | nil => simp [insertSpan]
  | cons t l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    simp only [insertSpan]
    split
    · rename_i hs
      refine List.pairwise_cons.2 ⟨fun u hu => ?_, h⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hs
      · exact spanLe_trans hs (h1 u hu)
    · rename_i hs
      refine List.pairwise_cons.2 ⟨fun u hu => ?_, ih h2⟩
      rcases List.mem_cons.1 ((insertSpan_perm s l).mem_iff.1 hu) with rfl | hu
      · exact (spanLe_total u t).resolve_left hs
      · exact h1 u hu

theorem sortSpans_sorted (l : List LinkSpan) :
    (sortSpans l).Pairwise (fun a b => spanLe a b = true) := by
  induction l with
  | nil => exact .nil
  | cons s l ih => exact insertSpan_sorted ih

theorem linksOf_perm {scan scan' : Scan} (h : ∀ t, (scan' t).Perm (scan t)) (text : Bytes) :
    linksOf scan' text = linksOf scan text := by
  refine List.Perm.eq_of_pairwise (fun a b _ _ => spanLe_antisymm) (sortSpans_sorted _)
    (sortSpans_sorted _) ?_
  exact (sortSpans_perm _).trans ((h text).trans (sortSpans_perm _).symm)

end AnthologyLinks
