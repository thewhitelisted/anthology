import AnthologyLinks.Plan
import AnthologyLinks.Utf8

namespace AnthologyLinks

theorem ascii_first {b : UInt8} (h : b < 128) : b.IsUTF8FirstByte := starts_char (isUtf8_ascii h)

theorem isUtf8_join {ss : List Bytes} (h : ∀ s ∈ ss, isUtf8 s = true) :
    isUtf8 (joinSegments ss) = true := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have hs := h s List.mem_cons_self
    cases ss with
    | nil => exact hs
    | cons t ss =>
      rw [joinSegments]
      · exact isUtf8_append hs (isUtf8_append (p := [slash]) (by decide +kernel)
          (ih (fun x hx => h x (List.mem_cons_of_mem _ hx))))
      · simp

theorem isUtf8_writeTarget (src : Path) (l : Location) : isUtf8 (writeTarget src l) = true := by
  obtain ⟨_, k, down, _, _, hw, _⟩ := writeTarget_form src l
  have joined : isUtf8 (joinSegments (List.replicate k [dot, dot] ++ down.map encodeName)) = true := by
    refine isUtf8_join (fun s hs => ?_)
    rcases List.mem_append.1 hs with hs | hs
    · rw [(List.mem_replicate.1 hs).2]
      decide +kernel
    · obtain ⟨n, _, rfl⟩ := List.mem_map.1 hs
      exact isUtf8_encodeName n
  rw [hw, asPath]
  split
  · exact isUtf8_append (p := [dot, slash]) (by decide +kernel) joined
  · exact joined

theorem isUtf8_closeFragment {p frag : Bytes} (h : isUtf8 (p ++ frag) = true) :
    isUtf8 (p ++ closeFragment frag) = true := by
  induction frag using escape_induction generalizing p with
  | nil => exact h
  | plain b t hb ih =>
    by_cases ha : b = lt ∨ b = gt
    · have ascii : b < 128 := by rcases ha with rfl | rfl <;> decide
      have parts := isUtf8_split (ascii_first ascii) h
      have rest := ih (p := []) (isUtf8_after (p := [b]) (isUtf8_ascii ascii) parts.2)
      rw [close_angle ha]
      exact isUtf8_append parts.1 (isUtf8_append (p := [backslash]) (by decide +kernel)
        (isUtf8_append (p := [b]) (isUtf8_ascii ascii) rest))
    · rw [not_or] at ha
      rw [close_cons hb ha.1 ha.2]
      simpa using ih (p := p ++ [b]) (by simpa using h)
  | pair c t hc ih =>
    rw [close_pair hc]
    simpa using ih (p := p ++ [backslash, c]) (by simpa using h)
  | lone t ht ih =>
    by_cases hn : t = []
    · subst hn
      have parts := isUtf8_split (ascii_first (by decide)) h
      exact isUtf8_append parts.1 (by decide +kernel)
    · rw [close_lone ht hn]
      simpa using ih (p := p ++ [backslash]) (by simpa using h)

theorem isUtf8_fragment {raw : Bytes} (h : isUtf8 raw = true) :
    isUtf8 (splitFragment raw).2 = true := by
  rw [← split_append raw] at h
  generalize hf : (splitFragment raw).2 = frag at h ⊢
  have ok : fragmentOk frag = true := hf ▸ fragmentOk_split raw
  rcases fragmentOk_iff.1 ok with rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rfl
  · exact (isUtf8_split (ascii_first (by decide)) h).2
  · exact (isUtf8_split (ascii_first (by decide)) h).2

theorem isUtf8_rewriteDest (v : Volume) (c : Change) (src : Path) {d : Dest}
    (h : isUtf8 d.raw = true) : isUtf8 (rewriteDest v c src d).raw = true := by
  rcases rewrite_cases v c src d with same | ⟨l, new⟩
  · rw [same]
    exact h
  · rw [new]
    exact isUtf8_append (isUtf8_writeTarget _ _) (isUtf8_closeFragment (p := []) (isUtf8_fragment h))

theorem isUtf8_render {d : Dest} (h : isUtf8 d.raw = true) : isUtf8 d.render = true := by
  unfold Dest.render
  split
  · exact isUtf8_append (p := [lt]) (by decide +kernel) (isUtf8_append h (by decide +kernel))
  · exact h

theorem rewrite_nothing (v : Volume) (c : Change) (src : Path) {d : Dest} (h : d.render = []) :
    rewriteDest v c src d = d := by
  obtain ⟨angle, raw⟩ := d
  cases angle with
  | true => simp [Dest.render] at h
  | false =>
    obtain rfl : raw = [] := h
    exact rewrite_unlocated rfl

theorem isUtf8_rebuild {text : Bytes} (new : Dest → Dest)
    (valid : ∀ d, isUtf8 d.raw = true → isUtf8 (new d).raw = true)
    (nothing : ∀ d, d.render = [] → new d = d) {spans : List LinkSpan}
    (links : ∀ s ∈ spans, isUtf8 (destAt text s).raw = true) {p : Bytes} {pos : Nat}
    (h : isUtf8 (p ++ rebuild text pos (spans.map (fun s => (s, destAt text s)))) = true) :
    isUtf8 (p ++ rebuild text pos (spans.map (fun s => (s, new (destAt text s))))) = true := by
  induction spans generalizing p pos with
  | nil => exact h
  | cons s rest ih =>
    have ih := @ih (fun t ht => links t (List.mem_cons_of_mem _ ht))
    have old := links s List.mem_cons_self
    simp only [List.map_cons, rebuild] at h ⊢
    cases hd : (destAt text s).render with
    | nil =>
      rw [hd, List.append_nil, ← List.append_assoc] at h
      rw [nothing _ hd, hd, List.append_nil, ← List.append_assoc]
      exact ih h
    | cons b t =>
      have rendered := hd ▸ isUtf8_render old
      rw [hd, List.append_assoc, ← List.append_assoc, List.cons_append] at h
      have parts := isUtf8_split (starts_char rendered) h
      rw [← List.cons_append] at parts
      have rest := ih (p := []) (isUtf8_after rendered parts.2)
      rw [List.append_assoc, ← List.append_assoc]
      exact isUtf8_append parts.1 (isUtf8_append (isUtf8_render (valid _ old)) rest)

theorem text_stays_utf8 : RewrittenTextIsUtf8 plan := by
  intro scan v c n text valid links h
  obtain ⟨rfl, fits, _⟩ := rewritten_reads_back h
  refine isUtf8_rebuild (p := []) (rewriteDest v c n.path) (fun _ h => isUtf8_rewriteDest v c n.path h)
    (fun _ h => rewrite_nothing v c n.path h) links ?_
  rw [rebuild_self fits]
  exact valid

end AnthologyLinks
