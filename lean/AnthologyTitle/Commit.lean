import AnthologyTitle.Theorems
import AnthologyLinks.Vault

namespace AnthologyTitle

open AnthologyLinks (Bytes Name Path Volume Scan Note Edit Result Change Move renames rewriteVault
  undoNote undoPath undoSkip undo Skip renamedNote rewriteVault_notes mem_edits plan_rewritten renamedNote_path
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
        · exact id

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

theorem leaving_field (s : Situation) (why : Reason) :
    fieldAfterWith .correct .leave s (.refuse why) =
      ⟨if why = .indexing then s.typed else s.current, false, some why⟩ := by
  cases why <;> rfl

theorem leaving_says_why : LeavingSaysWhy .correct := by
  intro v clean s why h
  rw [h]; exact leaving_field s why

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

theorem edit_some {v : Volume} {text after : Bytes} {h : Heading} {stem : Name} :
    editHeadingWith .correct v text h stem = some after ↔
      after = text.take h.start ++ stem ++ text.drop h.stop ∧
        ∃ k, titleHeadingWith .correct v after stem = some k ∧ k.name after = stem := by
  simp only [editHeadingWith, replaceHeading, Policy.correct, ↓reduceIte, Bool.not_true,
    Bool.false_and, Bool.false_eq_true, Bool.true_and]
  split
  · rename_i hc
    simp only [bne_iff_ne, ne_eq, Option.map_eq_some_iff] at hc
    simp only [reduceCtorEq, false_iff, not_and]
    rintro rfl
    exact hc
  · rename_i hc
    simp only [bne_iff_ne, ne_eq, Decidable.not_not, Option.map_eq_some_iff] at hc
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨rfl, hc⟩
    · exact fun h => h.1.symm

theorem renameChange_move {files : List Path} {source target : Path} (p : Path) :
    (renameChange files source target).move p = if p = source then target else p := by
  simp only [renameChange, renames, Change.move, moveAll, List.find?_cons, List.find?_nil]
  by_cases h : p = source
  · simp [h]
  · have : (source == p) = false := by simpa using Ne.symm h
    simp [this, h]

theorem undoPath_target {v : Volume} {files : List Path} {source target : Path} :
    undoPath v (renameChange files source target) target = source := by
  simp [undoPath, renameChange, renames]

theorem plain_has_target {scan : Scan} {v : Volume} {files : List Path} {notes : List Note}
    {source target : Path} {was : Note} (h : notes.find? (fun n => n.path == source) = some was) :
    ∃ now, (rewriteVault scan v (renameChange files source target) notes).notes.find?
      (fun n => n.path == target) = some now := by
  rw [← Option.isSome_iff_exists, List.find?_isSome]
  refine ⟨renamedNote scan v (renameChange files source target) was, ?_, ?_⟩
  · rw [rewriteVault_notes]
    exact List.mem_map.2 ⟨was, List.mem_of_find?_eq_some h, rfl⟩
  · have : was.path = source := by simpa using List.find?_some h
    rw [renamedNote_path, renameChange_move, this]; simp

theorem retitle_steps (scan : Scan) (v : Volume) (files : List Path) (notes : List Note)
    (source target : Path) (old stem : Name) :
    let plain := rewriteVault scan v (renameChange files source target) notes
    (source ∉ notes.map (·.path) ∧
      retitleWith .correct scan v files notes source target old stem = none) ∨
    ∃ was now, notes.find? (fun n => n.path == source) = some was ∧
      plain.notes.find? (fun n => n.path == target) = some now ∧
      match if now.onlineOnly then none else titleHeadingWith .correct v now.text old with
      | none => retitleWith .correct scan v files notes source target old stem = some plain
      | some h => retitleWith .correct scan v files notes source target old stem =
          (editHeadingWith .correct v now.text h stem).map (fun text =>
            { plain with
              notes := plain.notes.map (retext target text)
              edits := plain.edits.filter (fun e => e.new != target) ++
                [⟨source, target, was.text, text⟩] }) := by
  intro plain
  cases h1 : notes.find? (fun n => n.path == source) with
  | none =>
    refine .inl ⟨?_, by simp [retitleWith, h1]⟩
    intro hm
    obtain ⟨n, hn, hp⟩ := List.mem_map.1 hm
    exact List.find?_eq_none.1 h1 n hn (by simpa using hp)
  | some was =>
    obtain ⟨now, h2⟩ := plain_has_target (scan := scan) (v := v) (files := files) (target := target) h1
    refine .inr ⟨was, now, rfl, h2, ?_⟩
    simp only [retitleWith, plainRename, recordWith, show Policy.correct.rewritesLinks = true from rfl,
      show Policy.correct.recordsOriginal = true from rfl,
      show Policy.correct.editsHeading = true from rfl,
      show Policy.correct.keepsNoteText = true from rfl, ↓reduceIte, h1, h2, Bool.not_true,
      Bool.or_false]
    by_cases ho : now.onlineOnly = true
    · simp [ho, plain]
    · simp only [ho, Bool.false_eq_true, ↓reduceIte]
      cases titleHeadingWith .correct v now.text old <;> rfl

theorem retitle_cases {scan : Scan} {v : Volume} {files : List Path} {notes : List Note}
    {source target : Path} {old stem : Name} {r : Result}
    (h : retitleWith .correct scan v files notes source target old stem = some r) :
    r = rewriteVault scan v (renameChange files source target) notes ∨
    ∃ was now k text, notes.find? (fun n => n.path == source) = some was ∧
      (rewriteVault scan v (renameChange files source target) notes).notes.find?
        (fun n => n.path == target) = some now ∧
      titleHeadingWith .correct v now.text old = some k ∧ now.onlineOnly = false ∧
      editHeadingWith .correct v now.text k stem = some text ∧
      r = { rewriteVault scan v (renameChange files source target) notes with
        notes := (rewriteVault scan v (renameChange files source target) notes).notes.map
          (retext target text)
        edits := (rewriteVault scan v (renameChange files source target) notes).edits.filter
          (fun e => e.new != target) ++ [⟨source, target, was.text, text⟩] } := by
  rcases retitle_steps scan v files notes source target old stem with
    ⟨_, h1⟩ | ⟨was, now, h1, h2, h3⟩
  · rw [h1] at h; cases h
  · split at h3
    · rw [h3] at h; exact .inl (Option.some.inj h).symm
    · rename_i k hk
      rw [h3] at h
      obtain ⟨text, ht, rfl⟩ := Option.map_eq_some_iff.1 h
      by_cases ho : now.onlineOnly = true
      · simp [ho] at hk
      · simp only [ho, Bool.false_eq_true, ↓reduceIte] at hk
        exact .inr ⟨was, now, k, text, h1, h2, hk, by simpa using ho, ht, rfl⟩

theorem same_as_plain_rename : SameAsPlainRename .correct := by
  intro scan v files notes source target old stem r h
  rcases retitle_cases h with rfl | ⟨was, now, k, text, _, h2, hk, _, _, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · refine ⟨rfl, rfl, ?_, filter_retext _ _ _, ?_, ?_⟩
    · simp [retext_path]
    · simp [List.filter_append, List.filter_filter]
    · intro hn
      have := hn now (List.mem_of_find?_eq_some h2) (by simpa using List.find?_some h2)
      rw [titleHeading, hk] at this
      cases this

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

structure Moved (scan : Scan) (v : Volume) (files : List Path) (notes : List Note)
    (source target : Path) (k : Nat) (n : Note) : Prop where
  mem : n ∈ notes
  only : ∀ a ∈ notes, (renameChange files source target).move a.path = target → a = n
  at_ : (rewriteVault scan v (renameChange files source target) notes).notes[k]? =
    some (renamedNote scan v (renameChange files source target) n)
  path : (renamedNote scan v (renameChange files source target) n).path = target
  online : (renamedNote scan v (renameChange files source target) n).onlineOnly = n.onlineOnly

theorem moved_note (scan : Scan) (v : Volume) (files : List Path) {notes : List Note}
    {source target : Path} {k : Nat} {n : Note} (hd : (notes.map (·.path)).Nodup)
    (hfree : target ∉ notes.map (·.path)) (hk : notes[k]? = some n) (hn : n.path = source) :
    Moved scan v files notes source target k n := by
  have hmem : n ∈ notes := List.mem_of_getElem? hk
  refine ⟨hmem, ?_, ?_, ?_, ?_⟩
  · intro a ha hm
    apply unique_note hd ha hmem
    rw [renameChange_move] at hm
    split at hm
    · rename_i h; rw [h, hn]
    · exact absurd (List.mem_map.2 ⟨a, ha, hm⟩) hfree
  · rw [rewriteVault_notes, List.getElem?_map, hk]; rfl
  · rw [renamedNote_path, renameChange_move, hn]; simp
  · unfold renamedNote; split <;> rfl

theorem found_moved {scan : Scan} {v : Volume} {files : List Path} {notes : List Note}
    {source target : Path} {k : Nat} {n now : Note} (m : Moved scan v files notes source target k n)
    (h : (rewriteVault scan v (renameChange files source target) notes).notes.find?
      (fun n => n.path == target) = some now) :
    now = renamedNote scan v (renameChange files source target) n := by
  have hm := List.mem_of_find?_eq_some h
  rw [rewriteVault_notes] at hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
  have hp := List.find?_some h
  simp only [beq_iff_eq, renamedNote_path] at hp
  rw [m.only a ha hp]

theorem heading_follows_the_name : HeadingFollowsTheName .correct := by
  intro scan v files notes source target old stem k n now plain renamed hd hfree hk hn hnow
  have m := moved_note scan v files hd hfree hk hn
  have e : now = renamedNote scan v (renameChange files source target) n :=
    Option.some.inj (hnow.symm.trans m.at_)
  refine ⟨by rw [e]; exact m.path, ?_⟩
  rcases retitle_steps scan v files notes source target old stem with
    ⟨h1, _⟩ | ⟨was, now', h1, h2, h3⟩
  · exact absurd (List.mem_map.2 ⟨n, m.mem, hn⟩) h1
  · have e' : now' = now := by rw [e]; exact found_moved m h2
    subst e'
    have ho : now'.onlineOnly = n.onlineOnly := by rw [e]; exact m.online
    rw [ho] at h3
    change match (if n.onlineOnly then none else titleHeadingWith .correct v now'.text old) with
      | none => _
      | some h => _
    split
    · rename_i hh
      rw [hh] at h3
      simp only [renamed, h3, Option.map_some]
      exact congrArg some hnow
    · rename_i h hh
      rw [hh] at h3
      simp only [renamed, h3, Option.map_map]
      change _ = Option.map _ (editHeadingWith .correct v now'.text h stem)
      congr 1
      funext text
      simp only [Function.comp, List.getElem?_map]
      rw [show (rewriteVault scan v (renameChange files source target) notes).notes[k]? = some now'
        from hnow]
      have hp : now'.path = target := by rw [e]; exact m.path
      simp [retext, hp]

theorem undo_target_path {v : Volume} {files : List Path} {source target : Path} {old stem : Name}
    {edits : List Edit} {n : Note} (h : n.path = target) :
    (undoNoteWith .correct v (renameChange files source target) source target old stem edits n).path =
      source := by
  have : (undoNote v (renameChange files source target) edits n).path = source := by
    unfold undoNote
    split <;> simp only [h, undoPath_target]
  unfold undoNoteWith
  simp only
  split <;> exact this

theorem undo_intact {v : Volume} {files : List Path} {source target : Path} {old stem : Name}
    {edits : List Edit} {n : Note} {was : Bytes} (hi : ∃ e ∈ edits, e.intact n = true)
    (h : ∀ e ∈ edits, e.intact n = true → e.was = was) :
    (undoNoteWith .correct v (renameChange files source target) source target old stem edits n).text =
      was := by
  have h0 : undoHeadingWith .correct v source target old stem edits n = none := by
    unfold undoHeadingWith
    rw [ite_eq_left]
    simp only [Bool.or_eq_true, List.any_eq_true]
    exact .inr hi
  unfold undoNoteWith
  simp only [h0]
  unfold undoNote
  split
  · rename_i e he
    have hs := List.find?_some (p := fun e : Edit => e.intact n) he
    exact h e (List.mem_of_find?_eq_some he) hs
  · rename_i he
    obtain ⟨e, h1, h2⟩ := hi
    exact absurd h2 (by simpa using List.find?_eq_none.1 he e h1)

structure Recorded (scan : Scan) (v : Volume) (files : List Path) (source target : Path)
    (n m : Note) (edits : List Edit) : Prop where
  path : m.path = target
  same : ∀ e ∈ edits, e.new = target → e.old = source ∧ e.was = n.text ∧ e.wrote = m.text
  kept : (∀ e ∈ edits, e.new ≠ target) → m.text = n.text
  offline : m.onlineOnly = true → ∀ e ∈ edits, e.new ≠ target

theorem renamed_record {scan : Scan} {v : Volume} {files : List Path} {notes : List Note}
    {source target : Path} {old stem : Name} {r : Result} {k : Nat} {n : Note}
    (hd : (notes.map (·.path)).Nodup) (hfree : target ∉ notes.map (·.path))
    (hr : retitleWith .correct scan v files notes source target old stem = some r)
    (hk : notes[k]? = some n) (hn : n.path = source) :
    ∃ m, r.notes[k]? = some m ∧ Recorded scan v files source target n m r.edits := by
  have mv := moved_note scan v files hd hfree hk hn
  rcases retitle_cases hr with rfl | ⟨was, now, h, text, h1, h2, _, ho, _, rfl⟩
  · refine ⟨_, mv.at_, mv.path, ?_, ?_, ?_⟩
    · intro e he ht
      obtain ⟨a, ha, t, hp, rfl⟩ := mem_edits.1 he
      have := mv.only a ha ht
      subst this
      exact ⟨hn, rfl, by rw [renamedNote_rewritten hp]⟩
    · intro hno
      rw [renamedNote_other]
      intro t ht
      exact hno _ (mem_edits.2 ⟨n, mv.mem, t, ht, rfl⟩)
        (by rw [renameChange_move, hn]; simp)
    · intro ho e he ht
      obtain ⟨a, ha, t, hp, rfl⟩ := mem_edits.1 he
      have := mv.only a ha ht
      subst this
      rw [mv.online, (plan_rewritten hp).2.2.1] at ho
      cases ho
  · have hwas : was = n := unique_note hd (List.mem_of_find?_eq_some h1) mv.mem
      (by rw [hn]; simpa using List.find?_some h1)
    refine ⟨retext target text (renamedNote scan v (renameChange files source target) n), ?_, ?_, ?_,
      ?_, ?_⟩
    · simp only [List.getElem?_map, mv.at_]; rfl
    · rw [retext_path]; exact mv.path
    · intro e he ht
      rcases List.mem_append.1 he with he | he
      · have := (List.mem_filter.1 he).2
        simp [ht] at this
      · simp only [List.mem_singleton] at he
        subst he
        exact ⟨rfl, by rw [hwas], by simp [retext, mv.path]⟩
    · intro hno
      exact absurd rfl (hno ⟨source, target, was.text, text⟩ (by simp))
    · intro hm
      have hnow := found_moved mv h2
      have : (retext target text (renamedNote scan v (renameChange files source target) n)).onlineOnly
          = now.onlineOnly := by rw [hnow]; unfold retext; split <;> rfl
      rw [this, ho] at hm
      cases hm

theorem one_undo_restores_the_note : OneUndoRestoresTheNote .correct := by
  intro scan v files notes source target old stem r k n hd hfree hr hk hn
  obtain ⟨m, hm, rec⟩ := renamed_record hd hfree hr hk hn
  refine ⟨m, hm, rec.path, by rw [hn]; exact undo_target_path rec.path, ?_⟩
  by_cases hi : ∃ e ∈ r.edits, e.intact m = true
  · refine undo_intact hi ?_
    intro e he h
    simp only [Edit.intact, Bool.and_eq_true, beq_iff_eq] at h
    exact (rec.same e he (h.1.1.trans rec.path)).2.1
  · have hno : ∀ e ∈ r.edits, e.new ≠ target := by
      intro e he ht
      cases ho : m.onlineOnly with
      | true => exact rec.offline ho e he ht
      | false =>
        exact hi ⟨e, he, by simp [Edit.intact, ht, rec.path, (rec.same e he ht).2.2, ho]⟩
    have hf : r.edits.find? (fun e => e.old == source && e.new == target) = none := by
      rw [List.find?_eq_none]
      intro e he
      simp [hno e he]
    have h0 : undoHeadingWith .correct v source target old stem r.edits m = none := by
      unfold undoHeadingWith
      rw [hf]
      simp
    unfold undoNoteWith
    simp only [h0]
    unfold undoNote
    split
    · rename_i e he
      have hs := List.find?_some (p := fun e : Edit => e.intact m) he
      exact absurd ⟨e, List.mem_of_find?_eq_some he, hs⟩ hi
    · exact rec.kept hno

theorem heading_bounds {text : Bytes} {h : Heading} (hf : firstHeadingWith .correct text = some h) :
    h.start ≤ text.length ∧ h.stop ≤ h.lineStop := by
  have := hidden_line_is_only_the_title ⟨true, id, id⟩ text (h.name text) h
    (titleHeading_iff.2 ⟨hf, rfl⟩)
  exact ⟨by omega, this.2.2.1⟩

theorem restored_name (v : Volume) {text before : Bytes} {now was : Heading}
    (hnow : firstHeadingWith .correct text = some now)
    (hwas : firstHeadingWith .correct before = some was) :
    let out := restoreNameWith .correct v text now (was.name before)
      (slice before was.stop was.lineStop)
    (firstHeadingWith .correct out).map (fun h => h.name out) = some (was.name before) ∧
    out.take now.start = text.take now.start ∧ text.drop now.lineStop <:+ out ∧
    (PlainName (was.name before) →
      out = text.take now.start ++ was.name before ++ text.drop now.stop) := by
  intro out
  have hb := heading_bounds hnow
  have hlen : (text.take now.start).length = now.start := by simp [hb.1]
  cases he : editHeadingWith .correct v text now (was.name before) with
  | some after =>
    have ho : out = after := by simp [out, restoreNameWith, he]
    obtain ⟨ha, j, hj, hjn⟩ := edit_some.1 he
    rw [ho]
    refine ⟨by rw [(titleHeading_iff.1 hj).1]; exact congrArg some hjn, ?_, ?_, fun _ => ha⟩
    · rw [ha, List.append_assoc, List.take_left' hlen]
    · rw [ha, (closing_of_slice hnow).2.2.2.2.2]
      exact ⟨text.take now.start ++ was.name before ++ slice text now.stop now.lineStop, by simp⟩
  | none =>
    have ho : out = text.take now.start ++ (was.name before ++ slice before was.stop was.lineStop) ++
        text.drop now.lineStop := by simp [out, restoreNameWith, he]
    obtain ⟨p1, p2, p3, p4, p5, _⟩ := closing_of_slice hwas
    obtain ⟨j, hj, _, _, _, hjn⟩ := edited_line hnow p1 p2 p3 p4 p5
    rw [ho]
    refine ⟨by rw [hj]; exact congrArg some hjn, ?_, ⟨_, rfl⟩, ?_⟩
    · rw [List.append_assoc, List.take_left' hlen]
    · intro hp
      have := plain_names_always_fit v text (now.name text) _ now (titleHeading_iff.2 ⟨hnow, rfl⟩) hp
      rw [he] at this
      cases this

theorem undo_restores_the_heading : UndoRestoresTheHeading .correct := by
  intro scan v files notes source target old stem r k n renamed typed was now hd hfree hr hk hn hm
    hwas hmatch hdiff hp ho hnow u
  obtain ⟨m, hm', rec⟩ := renamed_record hd hfree hr hk hn
  obtain rfl : m = renamed := Option.some.inj (hm'.symm.trans hm)
  have hex : ∃ e ∈ r.edits, e.new = target := by
    refine Classical.byContradiction fun h => hdiff (rec.kept ?_)
    exact fun e he ht => h ⟨e, he, ht⟩
  obtain ⟨e0, he0, ht0⟩ := hex
  refine ⟨undo_target_path hp, ?_⟩
  by_cases hsame : typed.text = m.text
  · have hu : u.text = n.text := by
      apply undo_intact
      · exact ⟨e0, he0, by simp [Edit.intact, ht0, hp, (rec.same e0 he0 ht0).2.2, hsame, ho]⟩
      · intro e he hi
        simp only [Edit.intact, Bool.and_eq_true, beq_iff_eq] at hi
        exact (rec.same e he (hi.1.1.trans hp)).2.1
    rw [hu]
    refine ⟨?_, fun h => absurd hsame h⟩
    rw [firstHeading, (titleHeading_iff.1 hwas).1]; rfl
  · have hint : r.edits.any (fun e => e.intact typed) = false := by
      rw [List.any_eq_false]
      intro e he hi
      simp only [Edit.intact, Bool.and_eq_true, beq_iff_eq] at hi
      exact hsame (hi.1.2.symm.trans (rec.same e he (hi.1.1.trans hp)).2.2)
    have hfind : ∃ e, r.edits.find? (fun e => e.old == source && e.new == target) = some e := by
      rw [← Option.isSome_iff_exists, List.find?_isSome]
      exact ⟨e0, he0, by simp [ht0, (rec.same e0 he0 ht0).1]⟩
    obtain ⟨e, hfe⟩ := hfind
    have hs := List.find?_some hfe
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    have hew := (rec.same e (List.mem_of_find?_eq_some hfe) hs.2).2.1
    have hun : undoHeadingWith .correct v source target old stem r.edits typed =
        some (restoreNameWith .correct v typed.text now (was.name n.text)
          (slice n.text was.stop was.lineStop)) := by
      change titleHeadingWith .correct v n.text old = some was at hwas
      change titleHeadingWith .correct v typed.text stem = some now at hnow
      unfold undoHeadingWith
      rw [hfe, hint]
      simp [hp, ho, hew, hwas, hnow, show Policy.correct.undoesHeading = true from rfl,
        show Policy.correct.undoKeepsTyping = true from rfl]
    have hu : u.text = restoreNameWith .correct v typed.text now (was.name n.text)
        (slice n.text was.stop was.lineStop) := by
      simp only [u, undoNoteWith, hun]
    have key := restored_name v (titleHeading_iff.1 hnow).1 (titleHeading_iff.1 hwas).1
    rw [hu]
    exact ⟨key.1, fun _ => key.2⟩

theorem undo_note_other {v : Volume} {c : Change} {source target : Path} {old stem : Name}
    {edits : List Edit} {n : Note} (h : n.path ≠ target ∨ titleHeading v n.text stem = none) :
    undoNoteWith .correct v c source target old stem edits n = undoNote v c edits n := by
  have h0 : undoHeadingWith .correct v source target old stem edits n = none := by
    rcases h with h | h
    · simp [undoHeadingWith, h, show Policy.correct.undoesOnlyItsNote = true from rfl]
    · change titleHeadingWith .correct v n.text stem = none at h
      unfold undoHeadingWith
      rw [h]
      split
      · rfl
      · simp
  simp only [undoNoteWith, h0]

theorem undoSkip_old {notes : List Note} {e : Edit} {s : Path × Skip} (h : undoSkip notes e = some s) :
    s.1 = e.old := by
  unfold undoSkip at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

theorem same_as_plain_undo : SameAsPlainUndo .correct := by
  intro scan v files source target old stem edits recorded here visible visible' notes
  cases hu : undo scan v (renameChange files source target) edits recorded here visible visible'
      notes with
  | none => simp [undoRetitleWith, hu]
  | some plain =>
    have hp := hu
    unfold undo at hp
    split at hp
    · cases hp
    · simp only [Option.some.injEq] at hp
      subst hp
      simp only [undoRetitleWith, hu, Option.map_some]
      refine ⟨trivial, trivial, ?_, ?_, ?_, ?_⟩
      · simp only [List.map_map]
        apply List.map_congr_left
        intro n _
        simp only [Function.comp, undoNoteWith]
        split <;> rfl
      · intro k n hk h
        simp only [List.getElem?_map, hk, Option.map_some]
        rw [undo_note_other h]
      · intro s hs
        obtain ⟨e, he, h⟩ := List.mem_filterMap.1 hs
        refine List.mem_filterMap.2 ⟨e, he, ?_⟩
        unfold undoSkipWith at h
        split at h
        · cases h
        · exact h
      · rw [List.filter_filterMap, List.filter_filterMap]
        refine congrArg (fun f => List.filterMap f edits) (funext fun e => ?_)
        unfold undoSkipWith
        split
        · rename_i h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          cases hs : undoSkip notes e with
          | none => rfl
          | some s =>
            have : (s.1 != source) = false := by simp [undoSkip_old hs, h.1.1]
            exact (Option.filter_some_neg (by simp [this])).symm
        · rfl

theorem textAt_found {notes : List Note} {at_ : Path} {n : Note}
    (h : notes.find? (fun n => n.path == at_) = some n) (ho : n.onlineOnly = false) :
    textAt notes at_ = n.text := by
  simp [textAt, h, ho]

theorem commit_rename {scan : Scan} {v : Volume} {clean : Bytes → Name} {t : Trigger} {disk : Disk}
    {q : Request} {files : List Path} {notes : List Note} {folder : Path} {stem : Name}
    (h : decideWith .correct v clean (situationWith .correct v files notes folder q) = .rename stem) :
    let s := situationWith .correct v files notes folder q
    let source := notePath folder q.current
    let write := retitleWith .correct scan v files notes source (notePath folder stem) q.current stem
    commitWith .correct scan v clean t disk q files notes folder =
      if disk = .stopped then ⟨none, fieldAfterWith .correct t s (.refuse .failed)⟩
      else match write with
        | some r => ⟨some r, ⟨stem, false, none⟩⟩
        | none => ⟨none, fieldAfterWith .correct t s
            (.refuse (if notes.any (fun n => n.path == source) then .heading else .failed))⟩ := by
  intro s source write
  unfold commitWith
  simp only [h]
  cases disk with
  | stopped => rfl
  | moved =>
    simp only [show (Disk.moved == Disk.stopped) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      reduceCtorEq]
    cases hw : retitleWith .correct scan v files notes (notePath folder q.current)
        (notePath folder stem) q.current stem <;> simp only [write, source, hw] <;> rfl

theorem refused_field (s : Situation) (t : Trigger) (why : Reason) :
    fieldAfterWith .correct t s (.refuse why) =
      match t with
      | .confirm => ⟨s.typed, true, some why⟩
      | .leave => ⟨if why = .indexing then s.typed else s.current, false, some why⟩ := by
  cases t
  · rfl
  · exact leaving_field s why

theorem commit_writes_exactly_the_rename : CommitWritesExactlyTheRename .correct := by
  intro scan v clean t disk q files notes folder r
  cases hd : decideWith .correct v clean (situationWith .correct v files notes folder q) with
  | keep => simp [commitWith, hd, show Policy.correct.keepWritesNothing = true from rfl]
  | refuse why => simp [commitWith, hd, show Policy.correct.stopsOnRefusal = true from rfl]
  | rename stem =>
    rw [commit_rename hd]
    cases disk with
    | stopped => simp
    | moved =>
      simp only [reduceCtorEq, ↓reduceIte, Decision.rename.injEq, exists_eq_left', true_and]
      split <;> simp_all

theorem commit_shows_what_happened : CommitShowsWhatHappened .correct := by
  intro scan v clean t disk q files notes folder c unchanged
  rcases decide_cases v clean (situationWith .correct v files notes folder q) with
    ⟨h, e⟩ | ⟨h, why, _, e⟩ | ⟨h, _, e⟩
  · have hc : c = ⟨none, ⟨q.current, false, none⟩⟩ := by
      simp only [c, commitWith, e]; rfl
    rw [hc]
    exact ⟨by simp, fun _ => ⟨rfl, rfl⟩, fun h' => absurd h h'⟩
  · have hc : c = ⟨none, fieldAfterWith .correct t
        (situationWith .correct v files notes folder q) (.refuse why)⟩ := by
      simp only [c, commitWith, e]; rfl
    rw [hc]
    exact ⟨by simp, fun h' => absurd h' h, fun _ _ => ⟨why, (refused_field _ t why).trans (by cases t <;> rfl)⟩⟩
  · have hc := commit_rename (scan := scan) (t := t) (disk := disk) e
    simp only at hc
    change c = _ at hc
    rw [hc]
    split
    · exact ⟨by simp, fun h' => absurd h' h, fun _ _ => ⟨.failed, (refused_field _ t .failed).trans (by cases t <;> rfl)⟩⟩
    · split
      · exact ⟨fun _ => ⟨h, rfl⟩, fun h' => absurd h' h, by simp⟩
      · exact ⟨by simp, fun h' => absurd h' h, fun _ _ => ⟨_, (refused_field _ t _).trans (by cases t <;> rfl)⟩⟩

theorem refused_message {s : Situation} {t : Trigger} {why : Reason} :
    (fieldAfterWith .correct t s (.refuse why)).message = some why := by
  cases t <;> rfl

theorem commit_messages_are_true : CommitMessagesAreTrue .correct := by
  intro scan v clean t disk q files notes folder why c source target hmsg
  rcases decide_cases v clean (situationWith .correct v files notes folder q) with
    ⟨h, e⟩ | ⟨h, why', hb, e⟩ | ⟨h, _, e⟩
  · have hc : c = ⟨none, ⟨q.current, false, none⟩⟩ := by
      simp only [c, commitWith, e]; rfl
    rw [hc] at hmsg
    cases hmsg
  · have hc : c = ⟨none, fieldAfterWith .correct t
        (situationWith .correct v files notes folder q) (.refuse why')⟩ := by
      simp only [c, commitWith, e]; rfl
    rw [hc] at hmsg ⊢
    rw [refused_message] at hmsg
    obtain rfl := Option.some.inj hmsg
    refine ⟨rfl, ?_⟩
    cases why'
    case heading => exact ⟨_, .inl rfl, hb⟩
    case failed => exact hb.elim
    all_goals exact hb
  · have hc := commit_rename (scan := scan) (t := t) (disk := disk) e
    simp only at hc
    change c = _ at hc
    rw [hc] at hmsg ⊢
    split at hmsg
    · rename_i hs
      rw [refused_message] at hmsg
      obtain rfl := Option.some.inj hmsg
      rw [ite_eq_left hs]
      exact ⟨rfl, .inl hs⟩
    · rename_i hs
      rw [ite_eq_right hs]
      split at hmsg
      · cases hmsg
      · rename_i hw
        rw [refused_message] at hmsg
        obtain rfl := Option.some.inj hmsg
        refine ⟨rfl, ?_⟩
        rcases retitle_steps scan v files notes source target q.current (clean q.typed) with
          ⟨h1, _⟩ | ⟨was, now, h1, h2, h3⟩
        · have : notes.any (fun n => n.path == source) = false := by
            rw [List.any_eq_false]
            intro n hn hp
            exact h1 (List.mem_map.2 ⟨n, hn, by simpa using hp⟩)
          simp only [source] at this
          rw [this]
          exact .inr h1
        · have : notes.any (fun n => n.path == source) = true := by
            rw [List.any_eq_true]
            exact ⟨was, List.mem_of_find?_eq_some h1,
              List.find?_some (p := fun n : Note => n.path == source) h1⟩
          simp only [source] at this
          rw [this]
          change retitleWith .correct scan v files notes source target q.current (clean q.typed) =
            none at hw
          split at h3
          · rw [hw] at h3; cases h3
          · rename_i k hk
            rw [hw] at h3
            by_cases ho : now.onlineOnly = true
            · simp [ho] at hk
            · simp only [ho, Bool.false_eq_true, ↓reduceIte] at hk
              refine ⟨_, .inr rfl, k, ?_, ?_⟩
              · rw [textAt_found h2 (by simpa using ho)]; exact hk
              · rw [textAt_found h2 (by simpa using ho)]
                exact Option.map_eq_none_iff.1 h3.symm

theorem key_append (v : Volume) (a b : Path) : v.key (a ++ b) = v.key a ++ v.key b := by
  simp [Volume.key]

theorem taken_of_same_key {v : Volume} {files : List Path} {notes : List Note} {folder : Path}
    {q : Request} {stem : Name} {p : Path} (hp : p ∈ files)
    (hk : v.key p = v.key (notePath folder stem))
    (hn : v.key p ≠ v.key (notePath folder q.current)) :
    Taken v (situationWith .correct v files notes folder q) stem := by
  have hlen : p.length = folder.length + 1 := by
    have := congrArg List.length hk
    simpa [Volume.key, notePath] using this
  rw [notePath, key_append] at hk hn
  have hkl : (v.key folder).length = folder.length := by simp [Volume.key]
  have hsplit : p = p.take folder.length ++ [p[folder.length]] := by
    rw [← List.take_succ_eq_append_getElem, ← hlen, List.take_length]
  have hkp : v.key p = v.key (p.take folder.length) ++ v.key [p[folder.length]] := by
    conv => lhs; rw [hsplit, key_append]
  have hkt : (v.key (p.take folder.length)).length = folder.length := by
    simp [Volume.key, hlen]
  rw [hkp] at hk hn
  obtain ⟨h1, h2⟩ := List.append_inj hk (by rw [hkt, hkl])
  refine ⟨p[folder.length], ?_, ?_, h2⟩
  · simp only [situationWith, show Policy.correct.looksInFolder = true from rfl, ↓reduceIte]
    refine List.mem_filterMap.2 ⟨p, hp, ?_⟩
    have : (v.key p).take folder.length = v.key folder := by
      rw [hkp, List.take_left' hkt, h1]
    simp [this, hlen]
  · intro he
    apply hn
    rw [h1, he]
    rfl

theorem commit_keeps_paths_apart : CommitKeepsPathsApart .correct := by
  intro scan v clean t disk q files notes folder r hin hd hw
  obtain ⟨_, stem, hs, hr⟩ := (commit_writes_exactly_the_rename scan v clean t disk q files notes
    folder r).1 hw
  have hfree := ((renames_exactly_when_nothing_blocks v clean _ stem).1 hs).2.2 .taken
  have hpaths := (same_as_plain_rename scan v files notes _ _ _ _ r hr).2.2.1
  have hkeys : r.notes.map (fun n => v.key n.path) =
      notes.map (fun n => v.key ((renameChange files (notePath folder q.current)
        (notePath folder stem)).move n.path)) := by
    have := congrArg (List.map v.key) hpaths
    simpa [rewriteVault_notes, renamedNote_path, Function.comp_def] using this
  rw [hkeys]
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hd ⊢
  refine hd.imp_of_mem ?_
  intro a b ha hb hab
  simp only [renameChange_move]
  split
  · rename_i h1
    split
    · rename_i h2
      exact absurd (by rw [h1, h2]) hab
    · intro h
      exact hfree (taken_of_same_key (hin b hb) h.symm (by rw [← h1]; exact Ne.symm hab))
  · split
    · rename_i h2
      intro h
      exact hfree (taken_of_same_key (hin a ha) h (by rw [← h2]; exact hab))
    · exact hab

end AnthologyTitle
