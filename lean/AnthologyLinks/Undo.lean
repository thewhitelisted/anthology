import AnthologyLinks.Vault

namespace AnthologyLinks

theorem undoPath_of_moved {v : Volume} {c : Change} (hn : (c.moves.map (·.new)).Nodup) {m : Move}
    (hm : m ∈ c.moves) : undoPath v c m.new = m.old := by
  simp [undoPath, find_of_nodup (f := Move.new) hn hm rfl]

theorem undoPath_of_kept {v : Volume} {c : Change} {p : Path} (h : ∀ m ∈ c.moves, m.new ≠ p) :
    undoPath v c p = if Settled c p then p else (carry v c.reverse (here p)).path := by
  have hf : c.moves.find? (fun m => m.new == p) = none := by simpa using h
  by_cases hs : p ∈ c.before ∧ c.follow p = some p <;> simp [undoPath, hf, Settled, hs]

theorem files_return : EveryFileReturns undoPath := by
  intro v c p hn
  refine ⟨fun m hm hp => hp ▸ undoPath_of_moved hn hm, fun h => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · rw [undoPath_of_kept h, ite_eq_left hs]
  · rw [undoPath_of_kept h, ite_eq_right hs]
    exact (eq_here (carry_above_eq v c.reverse (here p))).symm

theorem returns_iff {v : Volume} {c : Change} {p : Path} :
    returns v c p = true ↔ Returns v c p := by
  simp [returns, Returns]

theorem blocks_iff {v : Volume} {c : Change} {p q : Path} :
    blocks v c p q = true ↔ p ≠ q ∧ (undoPath v c p ≠ p ∨ undoPath v c q ≠ q) ∧
      ¬ (Returns v c p ∧ Returns v c q) ∧ under v (undoPath v c p) (undoPath v c q) = true := by
  rw [← returns_iff, ← returns_iff]
  simp only [blocks, under, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true',
    ← Bool.not_eq_true, and_assoc]

theorem undo_eq_none {scan : Scan} {v : Volume} {c : Change} {edits : List Edit}
    {recorded : List Stray} {files visible visible' : List Path} {notes : List Note} :
    undo scan v c edits recorded files visible visible' notes = none ↔
      ∃ p ∈ files, ∃ q ∈ files, blocks v c p q = true := by
  simp [undo]

theorem undo_eq_some {scan : Scan} {v : Volume} {c : Change} {edits : List Edit}
    {recorded : List Stray} {files visible visible' : List Path} {notes : List Note} {after : Undone}
    (h : undo scan v c edits recorded files visible visible' notes = some after) :
    after = ⟨files.map (undoPath v c), notes.map (undoNote v c edits),
      edits.filterMap (undoSkip notes),
      (notes.filter (breaksLinks scan v c edits recorded visible visible')).map (fun n =>
        undoPath v c n.path)⟩ := by
  unfold undo at h
  split at h
  · cases h
  · exact (Option.some.inj h).symm

theorem never_overwrites : UndoNeverOverwrites undo := by
  intro scan v c edits recorded files visible visible' notes
  refine ⟨?_, fun after h => ?_⟩
  · rw [undo_eq_none]
    simp only [blocks_iff]
  · have hb : ∀ p ∈ files, ∀ q ∈ files, ¬ blocks v c p q = true := by
      intro p hp q hq hpq
      have := undo_eq_none (scan := scan) (edits := edits) (recorded := recorded)
        (visible := visible) (visible' := visible') (notes := notes) |>.2 ⟨p, hp, q, hq, hpq⟩
      rw [h] at this
      cases this
    rw [undo_eq_some h]
    refine ⟨.refl _, fun hn => nodup_map_of_inj hn fun p hp q hq hpq => Classical.byContradiction
      fun hne => hb p hp q hq (blocks_iff.2 ⟨hne, ?_, ?_, ?_⟩)⟩
    · refine Classical.byContradiction fun hc => hne ?_
      simp only [not_or, ne_eq, Classical.not_not] at hc
      rw [← hc.1, ← hc.2, hpq]
    · rintro ⟨h1, h2⟩
      have := h1.2
      rw [hpq, h2.2] at this
      exact hne (Option.some.inj this).symm
    · rw [hpq]
      simpa using under_self_append v (undoPath v c q) []

theorem intact_iff {e : Edit} {n : Note} :
    e.intact n = true ↔ e.new = n.path ∧ e.wrote = n.text ∧ n.onlineOnly = false := by
  simp [Edit.intact, and_assoc]

theorem undoNote_path (v : Volume) (c : Change) (edits : List Edit) (n : Note) :
    (undoNote v c edits n).path = undoPath v c n.path := by
  unfold undoNote
  split <;> rfl

theorem undoNote_of_intact {v : Volume} {c : Change} {edits : List Edit} {n : Note} {e : Edit}
    (hn : ∀ e' ∈ edits, e'.new = e.new → e' = e) (he : e ∈ edits) (hi : e.intact n = true) :
    undoNote v c edits n =
      { n with
        path := undoPath v c n.path, text := e.was, indexed := n.indexed.map (fun _ => e.was) } := by
  unfold undoNote
  split
  · rename_i e' h
    have h1 := intact_iff.1 (List.find?_some (p := fun e : Edit => e.intact n) h)
    rw [hn e' (List.mem_of_find?_eq_some h) (h1.1.trans (intact_iff.1 hi).1.symm)]
  · rename_i h
    exact absurd hi (List.find?_eq_none.1 h e he)

theorem undoNote_of_not_intact {v : Volume} {c : Change} {edits : List Edit} {n : Note}
    (h : ∀ e ∈ edits, ¬ e.intact n = true) :
    undoNote v c edits n = { n with path := undoPath v c n.path } := by
  simp [undoNote, List.find?_eq_none.2 h]

theorem undoSkip_eq (notes : List Note) (e : Edit) :
    undoSkip notes e =
      if notes.all (fun n => !(e.new == n.path && e.wrote == n.text && !n.onlineOnly)) then
        some (e.old, if ∃ n ∈ notes, n.path = e.new ∧ n.onlineOnly = true then .onlineOnly
          else if e.new ∈ notes.map (·.path) then .contentChanged else .noteMissing)
      else none := by
  have h1 : notes.all (fun n => !(e.new == n.path && e.wrote == n.text && !n.onlineOnly)) =
      !notes.any e.intact := by
    rw [List.not_any_eq_all_not]
    rfl
  have h2 : (∃ n ∈ notes, n.path = e.new ∧ n.onlineOnly = true) ↔
      notes.any (fun n => n.path == e.new && n.onlineOnly) = true := by simp
  have h3 : e.new ∈ notes.map (·.path) ↔ notes.any (fun n => n.path == e.new) = true := by simp
  unfold undoSkip
  rw [h1]
  simp only [h2, h3]
  cases notes.any e.intact <;> simp
  split
  · rfl
  · split <;> rfl

theorem inverts_only_own_edits : UndoInvertsOnlyOwnEdits undo := by
  intro scan v c edits recorded files visible visible' notes after h hn
  rw [undo_eq_some h]
  refine ⟨by simp, fun k n hk => ⟨fun e he h1 h2 h3 => ?_, fun he => ?_⟩, .of_eq ?_⟩
  · simp only [List.getElem?_map, hk, Option.map_some, Option.some.injEq]
    exact undoNote_of_intact (fun e' he' => inj_of_nodup_map hn he' he) he
      (intact_iff.2 ⟨h1, h2, h3⟩)
  · simp only [List.getElem?_map, hk, Option.map_some, Option.some.injEq]
    exact undoNote_of_not_intact fun e he' hi => he e he' (intact_iff.1 hi)
  · simp only
    clear h hn
    induction edits with
    | nil => rfl
    | cons e es ih =>
      rw [List.filterMap_cons, List.filter_cons, undoSkip_eq]
      split <;> rename_i h1
      · split at h1
        · cases h1
        · rename_i h2
          rw [ite_eq_right h2, ih]
      · split at h1
        · rename_i h2
          rw [ite_eq_left h2, List.map_cons, ih, ← Option.some.inj h1]
        · cases h1

theorem newlyStray_iff {recorded lost : List Stray} :
    newlyStray recorded lost = true ↔ ∃ s, recorded.count s < lost.count s := by
  simp only [newlyStray, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨s, _, h⟩
    exact ⟨s, h⟩
  · rintro ⟨s, h⟩
    exact ⟨s, List.count_pos_iff.1 (by omega), h⟩

theorem map_eq_self {α : Type} {f : α → α} {l : List α} (h : ∀ x ∈ l, f x = x) : l.map f = l :=
  (List.map_congr_left (g := id) h).trans (List.map_id l)

theorem zip_map_self {α β : Type} (f : α → β) (l : List α) :
    l.zip (l.map f) = l.map (fun a => (a, f a)) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [ih]

theorem reports_broken_notes : UndoReportsBrokenNotes undo := by
  intro scan v c edits recorded files visible visible' notes after h
  rw [undo_eq_some h]
  refine ⟨fun p => ?_, fun hn => ?_⟩
  · simp only [zip_map_self, List.mem_map, List.mem_filter, breaksLinks, Bool.and_eq_true,
      List.contains_iff_mem, newlyStray_iff, count_strays, Option.isSome_iff_ne_none]
    constructor
    · rintro ⟨n, ⟨hn, ⟨h1, h2⟩, h3⟩, rfl⟩
      exact ⟨_, ⟨n, hn, rfl⟩, undoNote_path v c edits n, h1, h2, h3⟩
    · rintro ⟨_, ⟨n, hn, rfl⟩, rfl, h1, h2, h3⟩
      exact ⟨n, ⟨hn, ⟨h1, h2⟩, h3⟩, (undoNote_path v c edits n).symm⟩
  · simp only [List.map_map] at hn ⊢
    have : (fun n : Note => n.path) ∘ undoNote v c edits = fun n => undoPath v c n.path :=
      funext fun n => undoNote_path v c edits n
    rw [this] at hn
    exact hn.sublist (List.filter_sublist.map _)

theorem no_silent_break_by_undo : NoLinkSilentlyBrokenByUndo undo := by
  intro scan v c notes files visible visible' later after n i dst h hn hx hv ht
  rw [undo_eq_some h]
  generalize hb : undoNote v c (rewriteVault scan v c notes).edits n = n'
  have hp : n'.path = undoPath v c n.path := hb ▸ undoNote_path v c _ n
  have hm : n' ∈ later.map (undoNote v c (rewriteVault scan v c notes).edits) :=
    hb ▸ List.mem_map_of_mem hn
  by_cases hk : breaksLinks scan v c (rewriteVault scan v c notes).edits
      (rewriteVault scan v c notes).strays visible visible' n = true
  · exact Or.inl (List.mem_map.2 ⟨n, List.mem_filter.2 ⟨hn, hk⟩, rfl⟩)
  refine Or.inr ⟨n', hm, hp, ?_⟩
  by_cases hl : linkTarget scan v visible' n' i = some (undoPath v c dst)
  · exact Or.inl hl
  right
  have hls : losesFile scan v c visible n visible' n' i = true := by simp [losesFile, ht, hl]
  obtain ⟨raw, hraw⟩ : ∃ raw, linkText scan n i = some raw := by
    simp only [linkTarget, Option.bind_eq_some_iff] at ht
    obtain ⟨s, hs, _⟩ := ht
    exact ⟨(destAt n.text s).raw, by simp [linkText, hs]⟩
  have hs : ⟨n.path, raw, linkTarget scan v visible' n' i⟩ ∈
      strays scan v c visible n visible' n' := mem_strays.2 ⟨i, hls, rfl, hraw, rfl⟩
  have hr : ⟨n.path, raw, linkTarget scan v visible' n' i⟩ ∈
      (rewriteVault scan v c notes).strays := by
    refine Classical.byContradiction fun hr => hk ?_
    simp only [breaksLinks, Bool.and_eq_true, List.contains_iff_mem, Option.isSome_iff_ne_none, hb]
    refine ⟨⟨hx, hv⟩, newlyStray_iff.2
      ⟨⟨n.path, raw, linkTarget scan v visible' n' i⟩, ?_⟩⟩
    rw [List.count_eq_zero.2 hr]
    exact List.count_pos_iff.2 hs
  simp only [rewriteVault, List.mem_flatMap, List.mem_filter, settle_eq_renamedNote] at hr
  obtain ⟨m, ⟨hm, hu⟩, hr⟩ := hr
  obtain ⟨j, h1, h2, h3, h4⟩ := mem_strays.1 hr
  rw [renamedNote_path] at h2
  exact ⟨m, hm, j, inUndoRecord_iff.1 hu, h2.symm, h3.trans hraw.symm, h1, h4.symm⟩

section

variable {v : Volume} {c : Change} {files files' : List Path}

theorem DiskRenameOk.undoPath_move (ok : DiskRenameOk v c files files') {p : Path}
    (hp : p ∈ files) : undoPath v c (c.move p) = p := by
  rcases ok.disk.moved_or_kept hp with ⟨m, hm, ho, hn⟩ | ⟨h1, _, h3⟩
  · have hm' : m ∈ c.moves := hm
    have hn' : m.new = c.move p := hn
    have hf : c.moves.find? (fun x => x.new == c.move p) = some m := by
      cases h : c.moves.find? (fun x => x.new == c.move p) with
      | none => exact absurd hn' (by simpa using List.find?_eq_none.1 h m hm')
      | some x =>
        have hx : x.new = c.move p := by simpa using List.find?_some h
        rw [ok.disk.news_inj (List.mem_of_find?_eq_some h) hm (hx.trans hn.symm)]
    simp [undoPath, hf, ho]
  · have h1' : c.move p = p := h1
    have h3' : ∀ m ∈ c.moves, m.new ≠ p := h3
    rw [h1', undoPath_of_kept h3']
    split
    · rfl
    · rw [carry_of_not_under]
      · rfl
      · intro g hg
        refine ok.disk.foldersFresh _ (mem_reverse_folders.1 hg) p hp ?_
        rw [ok.disk.follow_eq hp]
        exact congrArg some h1

theorem DiskRenameOk.follow_of_visible (ok : DiskRenameOk v c files files') {p : Path}
    (hp : p ∈ files) (ha : c.move p ∈ c.after) : c.follow p = some (c.move p) := by
  refine follow_eq_some.2 ⟨rfl, ha, fun h => ?_⟩
  rcases ok.disk.moved_or_kept hp with ⟨m, hm, ho, _⟩ | ⟨_, _, h3⟩
  · exact absurd ho (h m hm)
  · exact h3

theorem DiskRenameOk.not_blocked (ok : DiskRenameOk v c files files') {p q : Path}
    (hp : p ∈ files') (hq : q ∈ files') : ¬ blocks v c p q = true := by
  obtain ⟨p', hp', rfl⟩ := ok.disk.of_mem_after hp
  obtain ⟨q', hq', rfl⟩ := ok.disk.of_mem_after hq
  change ¬ blocks v c (c.move p') (c.move q') = true
  rw [blocks_iff]
  unfold Returns
  rw [ok.undoPath_move hp', ok.undoPath_move hq']
  rintro ⟨h1, h2, h3, h4⟩
  have ⟨sp, sq⟩ := ok.sharedKeysVisible p' hp' q' hq'
    ⟨fun h => h1 (congrArg _ h), h2.imp (fun h => h.symm) (fun h => h.symm), h4⟩
  exact h3 ⟨⟨sp.1, ok.follow_of_visible hp' sp.2⟩, sq.1, ok.follow_of_visible hq' sq.2⟩

end

theorem undo_restores_notes {scan : Scan} {v : Volume} {c : Change} {files files' : List Path}
    {notes : List Note} (ok : DiskRenameOk v c files files') (hd : (notes.map (·.path)).Nodup)
    (hf : ∀ n ∈ notes, n.path ∈ files) {n : Note} (hn : n ∈ notes) :
    undoNote v c (rewriteVault scan v c notes).edits (renamedNote scan v c n) = n := by
  have same : ∀ m ∈ notes, c.move m.path = c.move n.path → m = n := fun m hm h =>
    inj_of_nodup_map hd hm hn (ok.disk.move_inj (hf m hm) (hf n hn) h)
  have back := ok.undoPath_move (hf n hn)
  by_cases hr : ∃ text, plan scan v c n = .rewritten text
  · obtain ⟨text, hr⟩ := hr
    have ⟨_, _, honl, hidx, _, _⟩ := plan_rewritten hr
    have he : ⟨n.path, c.move n.path, n.text, text⟩ ∈ (rewriteVault scan v c notes).edits :=
      mem_edits.2 ⟨n, hn, text, hr, rfl⟩
    rw [renamedNote_rewritten hr]
    refine (undoNote_of_intact (e := ⟨n.path, c.move n.path, n.text, text⟩)
      (n := { n with path := c.move n.path, text := text, indexed := some text }) ?_ he
      (intact_iff.2 ⟨rfl, rfl, honl⟩)).trans ?_
    · intro e' he' h
      obtain ⟨m, hm, t, ht, rfl⟩ := mem_edits.1 he'
      obtain rfl := same m hm h
      rw [hr] at ht
      cases ht
      rfl
    · have : (⟨undoPath v c (c.move n.path), n.text, some n.text, n.onlineOnly⟩ : Note) = n := by
        rw [back, ← hidx]
      exact this
  · rw [not_exists] at hr
    rw [renamedNote_other hr, undoNote_of_not_intact]
    · exact congrArg (fun p => { n with path := p }) back
    · intro e he hi
      obtain ⟨m, hm, t, ht, rfl⟩ := mem_edits.1 he
      obtain rfl := same m hm (intact_iff.1 hi).1
      exact hr t ht

theorem renamedNote_indexed {scan : Scan} {v : Volume} {c : Change} {n : Note}
    (h : (renamedNote scan v c n).indexed ≠ none) : n.indexed ≠ none := by
  by_cases hr : ∃ text, plan scan v c n = .rewritten text
  · obtain ⟨text, hr⟩ := hr
    exact (plan_rewritten hr).1.1
  · rw [not_exists] at hr
    rwa [renamedNote_other hr] at h

theorem undo_restores : UndoRestoresTheVault undo := by
  intro scan v c files files' notes ok hd hf
  have back : ∀ n ∈ notes, undoNote v c (rewriteVault scan v c notes).edits
      (renamedNote scan v c n) = n := fun n hn => undo_restores_notes ok hd hf hn
  cases hu : undo scan v c (rewriteVault scan v c notes).edits (rewriteVault scan v c notes).strays
      files' c.after c.before (rewriteVault scan v c notes).notes with
  | none =>
    obtain ⟨p, hp, q, hq, h⟩ := undo_eq_none.1 hu
    exact absurd h (ok.not_blocked hp hq)
  | some after =>
    refine ⟨after, rfl, ?_⟩
    rw [undo_eq_some hu]
    refine ⟨?_, .of_eq ?_, ?_, ?_⟩
    · refine (ok.disk.afterIsMoved.map (undoPath v c)).trans (.of_eq ?_)
      rw [List.map_map]
      exact map_eq_self (fun p hp => ok.undoPath_move hp)
    · rw [rewriteVault_notes, List.map_map]
      exact map_eq_self (fun n hn => back n hn)
    · refine List.filterMap_eq_nil_iff.2 fun e he => ?_
      obtain ⟨n, hn, text, hr, rfl⟩ := mem_edits.1 he
      have : (rewriteVault scan v c notes).notes.any
          (Edit.intact ⟨n.path, c.move n.path, n.text, text⟩) = true := by
        rw [List.any_eq_true, rewriteVault_notes]
        refine ⟨_, List.mem_map_of_mem hn, ?_⟩
        rw [renamedNote_rewritten hr]
        exact intact_iff.2 ⟨rfl, rfl, (plan_rewritten hr).2.2.1⟩
      simp [undoSkip, this]
    · refine List.map_eq_nil_iff.2 (List.filter_eq_nil_iff.2 fun n' hn' hb => ?_)
      rw [rewriteVault_notes] at hn'
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hn'
      simp only [breaksLinks, Bool.and_eq_true, List.contains_iff_mem, Option.isSome_iff_ne_none,
        newlyStray_iff, back n hn] at hb
      obtain ⟨⟨h1, h2⟩, s, hs⟩ := hb
      rw [renamedNote_path] at h2
      have hi : n ∈ notes.filter (inUndoRecord c) := by
        refine List.mem_filter.2 ⟨hn, inUndoRecord_iff.2 ⟨renamedNote_indexed h1, ?_⟩⟩
        rw [ok.follow_of_visible (hf n hn) h2]
        exact Option.some_ne_none _
      have hsub : (strays scan v c c.after (renamedNote scan v c n) c.before n).Sublist
          (rewriteVault scan v c notes).strays := by
        simp only [rewriteVault, settle_eq_renamedNote, List.flatMap]
        exact List.sublist_flatten_of_mem (List.mem_map.2 ⟨n, hi, rfl⟩)
      have := hsub.count_le s
      omega

end AnthologyLinks
