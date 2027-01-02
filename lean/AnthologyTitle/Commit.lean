import AnthologyTitle.Theorems
import AnthologyLinks.Vault

namespace AnthologyTitle

open AnthologyLinks (Bytes Name Path Volume Scan Note Edit Result Change Move renames rewriteVault
  undoNote undoPath renamedNote rewriteVault_notes mem_edits plan_rewritten renamedNote_path
  renamedNote_rewritten renamedNote_other moveAll)

theorem decide_cases (v : Volume) (clean : Bytes → Name) (s : Situation) :
    (Unchanged clean s ∧ decideWith .correct v clean s = .keep) ∨
    (¬ Unchanged clean s ∧ ∃ why, Blocks v s (clean s.typed) why ∧
      decideWith .correct v clean s = .refuse why) ∨
    (¬ Unchanged clean s ∧ (∀ why, ¬ Blocks v s (clean s.typed) why) ∧
      decideWith .correct v clean s = .rename (clean s.typed)) := by
  have hu : ((s.typed == s.before || s.typed == s.current) || clean s.typed == s.current) = true ↔
      Unchanged clean s := by simp [Unchanged, or_assoc]
  by_cases h : Unchanged clean s
  · exact .inl ⟨h, by simp only [decideWith, Policy.correct, ↓reduceIte, Bool.true_and, hu.2 h]⟩
  · right
    have hu' := Bool.eq_false_iff.2 (mt hu.1 h)
    have ht : takenWith .correct v s.folder s.current (clean s.typed) = true ↔
        Blocks v s (clean s.typed) .taken := by
      simp [takenWith, Policy.correct, Blocks, Taken]
    have hh : headingRefuses .correct v s.text s.current (clean s.typed) = true ↔
        Blocks v s (clean s.typed) .heading := by
      simp only [headingRefuses, Blocks, HeadingCannotHold, titleHeading, editHeading]
      cases titleHeadingWith .correct v s.text s.current <;> simp
    have ha : onlyAccentForm v s.current (clean s.typed) = true ↔
        Blocks v s (clean s.typed) .accentForm := by simp [onlyAccentForm, Blocks]
    have he : (clean s.typed).isEmpty = true ↔ Blocks v s (clean s.typed) .empty := by simp [Blocks]
    have hw : (!s.writable) = true ↔ Blocks v s (clean s.typed) .readOnly := by simp [Blocks]
    have hi : (!s.indexReady) = true ↔ Blocks v s (clean s.typed) .indexing := by simp [Blocks]
    have hm : (!s.movesAreSafe) = true ↔ Blocks v s (clean s.typed) .unsafeVolume := by simp [Blocks]
    unfold Policy.correct at ht hh
    simp only [decideWith, Policy.correct, ↓reduceIte, Bool.true_and, hu', Bool.false_eq_true]
    repeat' split
    · exact .inl ⟨h, _, he.1 ‹_›, rfl⟩
    · exact .inl ⟨h, _, hw.1 ‹_›, rfl⟩
    · exact .inl ⟨h, _, hi.1 ‹_›, rfl⟩
    · exact .inl ⟨h, _, hm.1 ‹_›, rfl⟩
    · exact .inl ⟨h, _, ha.1 ‹_›, rfl⟩
    · exact .inl ⟨h, _, ht.1 ‹_›, rfl⟩
    · by_cases hq : headingRefuses {} v s.text s.current (clean s.typed) = true
      · exact .inl ⟨h, _, hh.1 hq, ite_eq_left hq⟩
      · refine .inr ⟨h, ?_, ite_eq_right hq⟩
        intro why
        cases why
        · exact fun c => absurd (he.2 c) ‹_›
        · exact fun c => absurd (hw.2 c) ‹_›
        · exact fun c => absurd (hi.2 c) ‹_›
        · exact fun c => absurd (hm.2 c) ‹_›
        · exact fun c => absurd (ha.2 c) ‹_›
        · exact fun c => absurd (ht.2 c) ‹_›
        · exact fun c => absurd (hh.2 c) hq

theorem keeps_exactly_when_unchanged : KeepsExactlyWhenUnchanged .correct := by
  intro v clean s
  rcases decide_cases v clean s with ⟨h, e⟩ | ⟨h, why, _, e⟩ | ⟨h, _, e⟩ <;> simp [e, h]

theorem renames_exactly_when_nothing_blocks : RenamesExactlyWhenNothingBlocks .correct := by
  intro v clean s stem
  rcases decide_cases v clean s with ⟨h, e⟩ | ⟨h, why, hb, e⟩ | ⟨h, hn, e⟩
  · simp [e, h]
  · simp only [e, reduceCtorEq, false_iff, not_and]
    rintro _ rfl hn
    exact hn why hb
  · simp only [e, Decision.rename.injEq]
    constructor
    · rintro rfl; exact ⟨h, rfl, hn⟩
    · exact fun hh => hh.2.1.symm

theorem refusals_are_true : RefusalsAreTrue .correct := by
  intro v clean s why hr
  rcases decide_cases v clean s with ⟨h, e⟩ | ⟨h, why', hb, e⟩ | ⟨h, hn, e⟩ <;> rw [e] at hr
  · cases hr
  · cases hr; exact ⟨h, hb⟩
  · cases hr

theorem refusal_keeps_typed_text : RefusalKeepsTypedText .correct := by
  intro v clean s why h
  rw [h]; rfl

theorem leaving_restores_and_says_why : LeavingRestoresAndSaysWhy .correct := by
  intro v clean s why h
  rw [h]; rfl

theorem message_means_nothing_written : MessageMeansNothingWritten .correct := by
  intro scan v clean t s files notes folder h
  unfold commitWith at h ⊢
  simp only at h ⊢
  cases hd : decideWith .correct v clean s with
  | keep => rfl
  | refuse why => rfl
  | rename stem =>
    rw [hd] at h
    cases hw : retitleWith .correct scan v files notes folder s.current stem with
    | none => simp [hw]
    | some r => simp [hw, fieldAfterWith] at h

theorem retext_path (at_ : Path) (t : Bytes) (n : Note) : (retext at_ t n).path = n.path := by
  unfold retext; split <;> rfl

theorem filter_retext (at_ : Path) (t : Bytes) (notes : List Note) :
    (notes.map (retext at_ t)).filter (fun n => n.path != at_) =
      notes.filter (fun n => n.path != at_) := by
  induction notes with
  | nil => rfl
  | cons n notes ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons, ih, retext_path]
    split
    · rename_i h
      rw [retext, ite_eq_right (by simpa using h)]
    · rfl

theorem retitle_cases {scan : Scan} {v : Volume} {files : List Path} {notes : List Note}
    {folder : Path} {old stem : Name} {r : Result}
    (h : retitleWith .correct scan v files notes folder old stem = some r) :
    r = rewriteVault scan v (titleChange files folder old stem) notes ∨
    ∃ was now k text, notes.find? (fun n => n.path == notePath folder old) = some was ∧
      (rewriteVault scan v (titleChange files folder old stem) notes).notes.find?
        (fun n => n.path == notePath folder stem) = some now ∧
      titleHeadingWith .correct v now.text old = some k ∧ now.onlineOnly = false ∧
      r = { rewriteVault scan v (titleChange files folder old stem) notes with
        notes := (rewriteVault scan v (titleChange files folder old stem) notes).notes.map
          (retext (notePath folder stem) text)
        edits := (rewriteVault scan v (titleChange files folder old stem) notes).edits.filter
          (fun e => e.new != notePath folder stem) ++
            [⟨notePath folder old, notePath folder stem, was.text, text⟩] } := by
  unfold retitleWith at h
  simp only [plainRename, recordWith, show Policy.correct.rewritesLinks = true from rfl,
    show Policy.correct.recordsOriginal = true from rfl, ↓reduceIte] at h
  split at h
  · rename_i was now h1 h2
    split at h
    · exact .inl (Option.some.inj h).symm
    · rename_i k hk
      split at h
      · cases h
      · rename_i ho
        obtain ⟨text, _, rfl⟩ := Option.map_eq_some_iff.1 h
        exact .inr ⟨was, now, k, text, h1, h2, hk, by simpa using ho, rfl⟩
  · exact .inl (Option.some.inj h).symm

theorem same_as_plain_rename : SameAsPlainRename .correct := by
  intro scan v files notes folder old stem r h
  rcases retitle_cases h with rfl | ⟨was, now, k, text, _, h2, hk, _, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · refine ⟨rfl, rfl, ?_, filter_retext _ _ _, ?_, ?_⟩
    · simp [retext_path]
    · simp [List.filter_append, List.filter_filter]
    · intro hn
      have := hn now (List.mem_of_find?_eq_some h2) (by simpa using List.find?_some h2)
      rw [titleHeading, hk] at this
      cases this

theorem titleChange_move {files : List Path} {folder : Path} {old stem : Name} (p : Path) :
    (titleChange files folder old stem).move p =
      if p = notePath folder old then notePath folder stem else p := by
  simp only [titleChange, renames, Change.move, moveAll, List.find?_cons, List.find?_nil]
  by_cases h : p = notePath folder old
  · simp [h]
  · have : (notePath folder old == p) = false := by simpa using Ne.symm h
    simp [this, h]

theorem undoPath_target {v : Volume} {files : List Path} {folder : Path} {old stem : Name} :
    undoPath v (titleChange files folder old stem) (notePath folder stem) = notePath folder old := by
  simp [undoPath, titleChange, renames]

theorem unique_note {notes : List Note} (hd : (notes.map (·.path)).Nodup) {a b : Note}
    (ha : a ∈ notes) (hb : b ∈ notes) (h : a.path = b.path) : a = b := by
  induction notes with
  | nil => cases ha
  | cons n notes ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hd
    rcases List.mem_cons.1 ha with ha | ha
    · rcases List.mem_cons.1 hb with hb | hb
      · rw [ha, hb]
      · exact absurd (by rw [← h, ha]) (hd.1 b hb)
    · rcases List.mem_cons.1 hb with hb | hb
      · exact absurd (by rw [h, hb]) (hd.1 a ha)
      · exact ih hd.2 ha hb

theorem one_undo_restores_the_note : OneUndoRestoresTheNote .correct := by
  intro scan v files notes folder old stem r k n hd hfree hr hk hn
  have hmem : n ∈ notes := List.mem_of_getElem? hk
  let c := titleChange files folder old stem
  have hmove : c.move n.path = notePath folder stem := by simp [c, titleChange_move, hn]
  have huniq : ∀ a ∈ notes, c.move a.path = notePath folder stem → a = n := by
    intro a ha hm
    apply unique_note hd ha hmem
    rw [titleChange_move] at hm
    split at hm
    · rename_i h; rw [h, hn]
    · exact absurd (List.mem_map.2 ⟨a, ha, hm⟩) hfree
  have hplain : (rewriteVault scan v c notes).notes[k]? = some (renamedNote scan v c n) := by
    rw [rewriteVault_notes, List.getElem?_map, hk]; rfl
  have hpath : (renamedNote scan v c n).path = notePath folder stem := by
    rw [renamedNote_path]; exact hmove
  have honline : (renamedNote scan v c n).onlineOnly = n.onlineOnly := by
    unfold renamedNote; split <;> rfl
  rcases retitle_cases hr with rfl | ⟨was, now, h, text, h1, h2, _, ho, rfl⟩
  · refine ⟨_, hplain, hpath, ?_, ?_⟩
    · unfold undoNote
      split <;> simp only [hpath, undoPath_target, hn]
    · unfold undoNote
      split
      · rename_i e he
        have hi := List.find?_some he
        simp only [Edit.intact, Bool.and_eq_true, beq_iff_eq] at hi
        obtain ⟨a, ha, t, _, rfl⟩ := mem_edits.1 (List.mem_of_find?_eq_some he)
        rw [huniq a ha (hi.1.1.trans hpath)]
      · rename_i he
        by_cases hw : ∃ t, AnthologyLinks.plan scan v c n = .rewritten t
        · obtain ⟨t, ht⟩ := hw
          have := List.find?_eq_none.1 he _ (mem_edits.2 ⟨n, hmem, t, ht, rfl⟩)
          rw [show titleChange files folder old stem = c from rfl, renamedNote_rewritten ht] at this
          simp [Edit.intact, (plan_rewritten ht).2.2.1] at this
        · rw [show titleChange files folder old stem = c from rfl,
            renamedNote_other (fun t ht => hw ⟨t, ht⟩)]
  · have hwas : was = n := unique_note hd (List.mem_of_find?_eq_some h1) hmem
      (by rw [hn]; simpa using List.find?_some h1)
    have hnow : now.onlineOnly = n.onlineOnly := by
      have hm := List.mem_of_find?_eq_some h2
      rw [rewriteVault_notes] at hm
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
      have hp := List.find?_some h2
      simp only [beq_iff_eq, renamedNote_path] at hp
      rw [huniq a ha hp]; exact honline
    have hoff : n.onlineOnly = false := by rw [← hnow]; exact ho
    refine ⟨retext (notePath folder stem) text (renamedNote scan v c n), ?_, ?_, ?_, ?_⟩
    · simp only [List.getElem?_map]
      rw [show titleChange files folder old stem = c from rfl, hplain]; rfl
    · rw [retext_path, hpath]
    · unfold undoNote
      split <;> simp only [retext_path, hpath, undoPath_target, hn]
    · have hfind : List.find? (fun e => e.intact (retext (notePath folder stem) text
          (renamedNote scan v c n)))
          ((rewriteVault scan v c notes).edits.filter (fun e => e.new != notePath folder stem) ++
            [⟨notePath folder old, notePath folder stem, was.text, text⟩]) =
          some ⟨notePath folder old, notePath folder stem, was.text, text⟩ := by
        rw [List.find?_append, List.find?_eq_none.2]
        · simp [Edit.intact, retext, hpath, honline, hoff]
        · intro e he
          have := (List.mem_filter.1 he).2
          simp only [bne_iff_ne, ne_eq] at this
          simp [Edit.intact, retext_path, hpath, this]
      unfold undoNote
      simp only
      rw [show titleChange files folder old stem = c from rfl, hfind, hwas]

end AnthologyTitle
