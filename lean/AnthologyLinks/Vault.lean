import AnthologyLinks.Moves

namespace AnthologyLinks

theorem inUndoRecord_iff {c : Change} {n : Note} : inUndoRecord c n = true ↔ InUndoRecord c n := by
  simp [inUndoRecord, InUndoRecord, Option.isSome_iff_ne_none]

theorem inRenameScope_iff {c : Change} {n : Note} :
    inRenameScope c n = true ↔ InRenameScope c n := by
  simp [inRenameScope, inUndoRecord, InRenameScope, Option.isSome_iff_ne_none, and_left_comm]

theorem plan_rewritten {scan : Scan} {v : Volume} {c : Change} {n : Note} {text : Bytes}
    (h : plan scan v c n = .rewritten text) :
    InRenameScope c n ∧ needsEdit scan v c n = true ∧ n.onlineOnly = false ∧
      n.indexed = some n.text ∧ linksSurvive scan v c n = true ∧ text = newText scan v c n := by
  unfold plan at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      split at h
      · cases h
      · rename_i h3
        split at h
        · rename_i h4
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at h1
          exact ⟨inRenameScope_iff.1 h1.1, h1.2, by simpa using h2, by simpa using h3, h4,
            by cases h; rfl⟩
        · cases h

theorem settle_eq_renamedNote (scan : Scan) (v : Volume) (c : Change) (n : Note) :
    n.settle c (plan scan v c n) = renamedNote scan v c n := by
  unfold renamedNote Note.settle
  cases plan scan v c n <;> rfl

theorem renamedNote_path (scan : Scan) (v : Volume) (c : Change) (n : Note) :
    (renamedNote scan v c n).path = c.move n.path := by
  unfold renamedNote
  split <;> rfl

theorem renamedNote_rewritten {scan : Scan} {v : Volume} {c : Change} {n : Note} {text : Bytes}
    (h : plan scan v c n = .rewritten text) :
    renamedNote scan v c n =
      { n with path := c.move n.path, text := text, indexed := some text } := by
  simp [renamedNote, h]

theorem renamedNote_other {scan : Scan} {v : Volume} {c : Change} {n : Note}
    (h : ∀ text, plan scan v c n ≠ .rewritten text) :
    renamedNote scan v c n = { n with path := c.move n.path } := by
  unfold renamedNote
  split
  · rename_i text ht
    exact absurd ht (h text)
  · rfl

theorem rewriteVault_notes (scan : Scan) (v : Volume) (c : Change) (notes : List Note) :
    (rewriteVault scan v c notes).notes = notes.map (renamedNote scan v c) := by
  simp [rewriteVault, settle_eq_renamedNote]

theorem mem_edits {scan : Scan} {v : Volume} {c : Change} {notes : List Note} {e : Edit} :
    e ∈ (rewriteVault scan v c notes).edits ↔ ∃ n ∈ notes, ∃ text,
      plan scan v c n = .rewritten text ∧ e = ⟨n.path, c.move n.path, n.text, text⟩ := by
  simp only [rewriteVault, List.mem_filterMap]
  constructor
  · rintro ⟨n, hn, he⟩
    cases h : plan scan v c n <;> simp only [h, editOf, reduceCtorEq, Option.some.injEq] at he
    exact ⟨n, hn, _, h, he.symm⟩
  · rintro ⟨n, hn, text, h, rfl⟩
    exact ⟨n, hn, by simp [h, editOf]⟩

theorem mem_skipped {scan : Scan} {v : Volume} {c : Change} {notes : List Note} {n : Note}
    {why : Skip} (hn : n ∈ notes) (h : plan scan v c n = .skipped why) :
    (c.move n.path, why) ∈ (rewriteVault scan v c notes).skipped := by
  simp only [rewriteVault, List.mem_filterMap]
  exact ⟨n, hn, by simp [h, skipOf]⟩

theorem vault_after_rename : WholeVaultAfterRename rewriteVault := by
  intro scan v c notes
  refine ⟨.of_eq (rewriteVault_notes scan v c notes), .of_eq ?_, .of_eq ?_⟩
  · simp only [rewriteVault]
    congr 1
  · simp only [rewriteVault]
    congr 1

theorem count_strays (scan : Scan) (v : Volume) (c : Change) (files : List Path) (n : Note)
    (files' : List Path) (n' : Note) (s : Stray) :
    (strays scan v c files n files' n').count s = losses scan v c files n files' n' s := by
  unfold strays losses
  rw [List.count_filterMap, ← List.countP_eq_length_filter, List.range_eq_range',
    ← List.zipIdx_map_snd, List.countP_map]
  refine List.countP_congr fun e he => ?_
  have hl : (linksOf scan n.text)[e.2]? = some e.1 := List.mem_zipIdx_iff_getElem?.1 he
  have ht : linkText scan n e.2 = some (destAt n.text e.1).raw := by simp [linkText, hl]
  simp only [Function.comp_apply, losesFile, ht]
  cases linkTarget scan v files n e.2 with
  | none => simp
  | some dst =>
    by_cases hd : linkTarget scan v files' n' e.2 = some (undoPath v c dst)
    · simp [hd]
    · cases s
      simp [hd, and_assoc]
      exact fun _ _ => eq_comm

theorem mem_strays {scan : Scan} {v : Volume} {c : Change} {files : List Path} {n : Note}
    {files' : List Path} {n' : Note} {s : Stray} :
    s ∈ strays scan v c files n files' n' ↔ ∃ i, losesFile scan v c files n files' n' i = true ∧
      s.note = n.path ∧ linkText scan n i = some s.target ∧
      linkTarget scan v files' n' i = s.withoutRename := by
  rw [← List.count_pos_iff, count_strays, losses, List.length_pos_iff, ne_eq,
    List.filter_eq_nil_iff]
  simp only [List.mem_range, Bool.and_eq_true, beq_iff_eq, Classical.not_forall, Classical.not_not]
  constructor
  · rintro ⟨i, _, ⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨i, h1, h2, h3, h4⟩
  · rintro ⟨i, h1, h2, h3, h4⟩
    refine ⟨i, ?_, ⟨⟨h1, h2⟩, h3⟩, h4⟩
    simp only [linkText, Option.map_eq_some_iff] at h3
    obtain ⟨s', hs', _⟩ := h3
    exact (List.getElem?_eq_some_iff.1 hs').1

theorem redirected_links_recorded : RecordsRedirectedLinks rewriteVault := by
  intro scan v c notes s
  simp only [rewriteVault, List.count_flatMap]
  have hf : notes.filter (inUndoRecord c) = notes.filter (fun n => InUndoRecord c n) := by
    refine List.filter_congr fun n _ => ?_
    rw [Bool.eq_iff_iff, decide_eq_true_iff, inUndoRecord_iff]
  rw [hf]
  congr 1
  refine List.map_congr_left fun n _ => ?_
  rw [Function.comp_apply, count_strays, settle_eq_renamedNote]

theorem notes_distinct : NotesStayDistinct rewriteVault := by
  intro scan v c notes hnew hpaths hscope
  rw [rewriteVault_notes, List.map_map]
  have hpath : (fun n : Note => n.path) ∘ renamedNote scan v c = c.move ∘ (fun n : Note => n.path) :=
    funext fun n => renamedNote_path scan v c n
  refine ⟨?_, fun n hn => ?_⟩
  · rw [hpath, ← List.map_map]
    refine nodup_map_of_inj hpaths fun p hp q hq h => ?_
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hp
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hq
    have fn := follow_eq_some.1 (follow_ne_none (hscope n hn).2)
    have fm := follow_eq_some.1 (follow_ne_none (hscope m hm).2)
    rcases moveAll_cases c.moves n.path with ⟨x, hx, hxo, hxn⟩ | ⟨hno, hnp⟩ <;>
      rcases moveAll_cases c.moves m.path with ⟨y, hy, hyo, hyn⟩ | ⟨hmo, hmp⟩
    · have : x = y := inj_of_nodup_map hnew hx hy (hxn.symm.trans (h.trans hyn))
      rw [← hxo, ← hyo, this]
    · exact absurd (hxn.symm.trans (h.trans hmp)) (fm.2.2 hmo x hx)
    · exact absurd (hyn.symm.trans (h.symm.trans hnp)) (fn.2.2 hno y hy)
    · exact hnp.symm.trans (h.trans hmp)
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hn
    rw [renamedNote_path]
    exact follow_mem (follow_ne_none (hscope m hm).2)

theorem backlinks_between_notes : BacklinksAreLinksBetweenNotes backlinks := by
  intro scan v visible notes dst
  unfold backlinks
  have hany : notes.any (fun n => n.path == dst) = true ↔ dst ∈ notes.map (·.path) := by
    simp
  by_cases hd : dst ∈ notes.map (·.path)
  · rw [ite_eq_left (hany.2 hd)]
    refine ⟨fun src i => ?_, fun hn => ?_⟩
    · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq,
        Prod.mk.injEq]
      constructor
      · rintro ⟨n, hn, j, ⟨_, hj⟩, rfl, rfl⟩
        exact ⟨List.mem_map.1 hd, n, hn, rfl, hj⟩
      · rintro ⟨_, n, hn, rfl, hi⟩
        refine ⟨n, hn, i, ⟨?_, hi⟩, rfl, rfl⟩
        simp only [linkTarget, Option.bind_eq_some_iff] at hi
        obtain ⟨s, hs, _⟩ := hi
        exact (List.getElem?_eq_some_iff.1 hs).1
    · clear hany hd
      induction notes with
      | nil => simp
      | cons n ns ih =>
        simp only [List.map_cons, List.nodup_cons] at hn
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih hn.2, ?_⟩
        · refine nodup_map_of_inj (List.nodup_range.filter _) fun i _ j _ h => ?_
          exact (Prod.mk.inj h).2
        · intro a ha b hb hab
          obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
          obtain ⟨m, hm, hb⟩ := List.mem_flatMap.1 hb
          obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
          exact hn.1 (List.mem_map.2 ⟨m, hm, (Prod.mk.inj hab).1.symm⟩)
  · rw [ite_eq_right (fun h => hd (hany.1 h))]
    simp [hd]

end AnthologyLinks
