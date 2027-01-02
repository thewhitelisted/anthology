import AnthologyTitle.Examples

namespace AnthologyTitle

open AnthologyLinks (Path Result)
open AnthologyLinks.Examples (b path insensitive sensitive scan)
open Examples (clean request situation notes files source target)

theorem wrong_any_level_hides_a_subheading :
    ¬ HiddenLineIsOnlyTheTitle { onlyLevelOne := false } := by
  intro h
  have := h insensitive (b "## T") (b "T") ⟨0, 3, 4, 4⟩ (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_any_name_hides_another_heading :
    ¬ HiddenLineIsOnlyTheTitle { comparesNames := false } := by
  intro h
  have := h insensitive (b "# U") (b "T") ⟨0, 2, 3, 3⟩ (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_any_block_hides_a_later_heading :
    ¬ OnlyBlankLinesAboveTheTitle { onlyFirstBlock := false } := by
  intro h
  have := h insensitive (b "x\n# T") (b "T") ⟨2, 4, 5, 5⟩ (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_reading_frontmatter_misses_the_heading :
    ¬ OwnHeadingsAreFound { skipsFrontmatter := false } := by
  intro h
  have := h insensitive (b "---\n---\n") (b "T") (b "T") [] (.inr (by decide +kernel))
    (by unfold PlainName; decide +kernel) rfl
  revert this
  decide +kernel

theorem wrong_comparing_bytes_misses_the_heading :
    ¬ OwnHeadingsAreFound { comparesByKey := false } := by
  intro h
  have := h insensitive [] (b "t") (b "T") [] (.inl rfl)
    (by unfold PlainName; decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_rewriting_the_line_changes_other_bytes :
    ¬ TitleEditKeepsOtherBytes { keepsMarkers := false } := by
  intro h
  have := h insensitive (b "#  T ##") (b "# U") (b "T") (b "U") ⟨0, 3, 4, 7⟩
    (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_not_reading_back_loses_the_match :
    ¬ TitleEditMatchesAgain { readsBack := false } := by
  intro h
  obtain ⟨k, hk, hn⟩ := h insensitive (b "# T") (b "# C #") (b "T") (b "C #") ⟨0, 2, 3, 3⟩
    (by decide +kernel) (by decide +kernel)
  have none : titleHeadingWith { readsBack := false } insensitive (b "# C #") (b "C #") = none := by
    decide +kernel
  rw [none] at hk
  cases hk

theorem wrong_fussy_edit_refuses_a_closing_hash :
    ¬ PlainNamesAlwaysFit { takesClosedNames := false } := by
  intro h
  have := h insensitive (b "# T") (b "T") (b "C#") ⟨0, 2, 3, 3⟩ (by decide +kernel)
    (by unfold PlainName; decide +kernel)
  revert this
  decide +kernel

theorem wrong_comparing_the_old_name_ignores_an_edit :
    ¬ KeepsExactlyWhenUnchanged { seesOutsideRename := false } := by
  intro h
  have := (h insensitive clean
    { situation with typed := b "Old.", current := b "Moved" }).1 (by decide +kernel)
  revert this
  unfold Unchanged
  decide +kernel

theorem wrong_untouched_title_renames_back :
    ¬ KeepsExactlyWhenUnchanged { leavesUntouched := false } := by
  intro h
  have := (h insensitive clean
    { situation with typed := b "Old", current := b "Moved" }).2 (.inl rfl)
  revert this
  decide +kernel

theorem wrong_when {p : Policy} {v : AnthologyLinks.Volume} {s : Situation} {stem} (why : Reason)
    (h1 : decideWith p v clean s = .rename stem) (h2 : Blocks v s stem why) :
    ¬ RenamesExactlyWhenNothingBlocks p :=
  fun h => ((h v clean s stem).1 h1).2.2 why h2

theorem wrong_accepting_empty : ¬ RenamesExactlyWhenNothingBlocks { refusesEmpty := false } :=
  wrong_when (v := insensitive) (s := { situation with typed := [], text := [] }) (stem := [])
    .empty (by decide +kernel) rfl

theorem wrong_renaming_read_only :
    ¬ RenamesExactlyWhenNothingBlocks { refusesReadOnly := false } :=
  wrong_when (v := insensitive) (s := { situation with writable := false }) (stem := b "New")
    .readOnly (by decide +kernel) rfl

theorem wrong_renaming_while_indexing :
    ¬ RenamesExactlyWhenNothingBlocks { refusesWhileIndexing := false } :=
  wrong_when (v := insensitive) (s := { situation with indexReady := false }) (stem := b "New")
    .indexing (by decide +kernel) rfl

theorem wrong_renaming_on_an_unsafe_volume :
    ¬ RenamesExactlyWhenNothingBlocks { refusesUnsafeVolume := false } :=
  wrong_when (v := insensitive) (s := { situation with movesAreSafe := false }) (stem := b "New")
    .unsafeVolume (by decide +kernel) rfl

def accentOnly : Situation :=
  { situation with before := b "é", current := b "é", typed := [101, 204, 129], folder := [b "é.md"] }

theorem wrong_changing_only_the_accent_form :
    ¬ RenamesExactlyWhenNothingBlocks { refusesAccentForm := false } :=
  wrong_when (v := sensitive) (s := accentOnly) (stem := [101, 204, 129]) .accentForm
    (by decide +kernel) ⟨rfl, by decide +kernel⟩

theorem wrong_taking_a_taken_name :
    ¬ RenamesExactlyWhenNothingBlocks { refusesTaken := false } :=
  wrong_when (v := insensitive) (s := { situation with typed := b "taken" }) (stem := b "taken")
    .taken (by decide +kernel) ⟨b "Taken.md", by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem wrong_counting_itself_as_taken : ¬ RefusalsAreTrue { skipsItself := false } := by
  intro h
  obtain ⟨file, h1, h2, h3⟩ := (h insensitive clean { situation with typed := b "OLD" } .taken
    (by decide +kernel)).2
  have only : ∀ f ∈ situation.folder, f ≠ fileName situation.current →
      insensitive.key [f] ≠ insensitive.key [fileName (clean (b "OLD"))] := by decide +kernel
  exact only file h1 h2 h3

theorem wrong_dropping_the_typed_text : ¬ RefusalKeepsTypedText { keepsTypedText := false } := by
  intro h
  have := h insensitive clean { situation with typed := b "Taken" } .taken (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_leaving_silently : ¬ LeavingSaysWhy { saysWhyOnLeave := false } := by
  intro h
  have := h insensitive clean { situation with typed := b "Taken" } .taken (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_dropping_the_name_while_indexing :
    ¬ LeavingSaysWhy { keepsTypedWhileIndexing := false } := by
  intro h
  have := h insensitive clean { situation with indexReady := false } .indexing (by decide +kernel)
  revert this
  decide +kernel

def writes (p : Policy) (disk : Disk) (q : Request) : Bool :=
  (commitWith p scan insensitive clean .confirm disk q files notes (path "a")).written.isSome

def decides (p : Policy) (q : Request) : Decision :=
  decideWith p insensitive clean (situationWith p insensitive files notes (path "a") q)

theorem wrong_write {p : Policy} {q : Request} (h1 : writes p .moved q = true)
    (h2 : ∀ stem, decides p q ≠ .rename stem) : ¬ CommitWritesExactlyTheRename p := by
  intro h
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨_, stem, hs, _⟩ := (h scan insensitive clean .confirm .moved q files notes (path "a") r).1 hr
  exact h2 stem hs

theorem wrong_writing_after_a_refusal :
    ¬ CommitWritesExactlyTheRename { stopsOnRefusal := false } := by
  refine wrong_write (q := { request with writable := false })
    (by decide +kernel) ?_
  rw [show decides { stopsOnRefusal := false }
    { request with writable := false } = .refuse .readOnly by decide +kernel]
  simp

theorem wrong_writing_an_unchanged_title :
    ¬ CommitWritesExactlyTheRename { keepWritesNothing := false } := by
  refine wrong_write (q := { request with before := b "Junk", typed := b "Junk" })
    (by decide +kernel) ?_
  rw [show decides { keepWritesNothing := false }
    { request with before := b "Junk", typed := b "Junk" } = .keep by decide +kernel]
  simp

theorem wrong_never_writing : ¬ CommitWritesExactlyTheRename { writesRename := false } := by
  intro h
  have hs : (retitleWith { writesRename := false } scan insensitive files notes source target
      (b "Old") (b "New")).isSome := by decide +kernel
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hs
  have hw := (h scan insensitive clean .confirm .moved request files notes (path "a") r).2
    ⟨rfl, b "New", by decide +kernel, hr⟩
  have : writes { writesRename := false } .moved request = false := by decide +kernel
  simp [writes, hw] at this

theorem wrong_showing_the_new_name_without_writing :
    ¬ CommitShowsWhatHappened { writesRename := false } := by
  intro h
  obtain ⟨why, hw⟩ := (h scan insensitive clean .confirm .moved request files notes (path "a")).2.2
    (by unfold Unchanged; decide +kernel) (by decide +kernel)
  have := congrArg Field.message hw
  revert this
  cases why <;> decide +kernel

theorem wrong_hiding_a_failure : ¬ CommitShowsWhatHappened { reportsFailure := false } := by
  intro h
  obtain ⟨why, hw⟩ := (h scan insensitive clean .confirm .stopped request files notes (path "a")).2.2
    (by unfold Unchanged; decide +kernel) (by decide +kernel)
  have := congrArg Field.message hw
  revert this
  cases why <;> decide +kernel

theorem wrong_calling_its_own_name_taken : ¬ CommitMessagesAreTrue { skipsItself := false } := by
  intro h
  obtain ⟨_, file, h1, h2, h3⟩ := h scan insensitive clean .confirm .moved
    { request with typed := b "OLD" } files notes (path "a") .taken (by decide +kernel)
  have only : ∀ f ∈ (situationOf insensitive files notes (path "a") request).folder,
      f ≠ fileName (b "Old") → insensitive.key [f] ≠ insensitive.key [fileName (clean (b "OLD"))] := by
    decide +kernel
  exact only file h1 h2 h3

def crowded : List AnthologyLinks.Note := Examples.note "a/New.md" "" :: notes

def crowdedFiles : List Path := path "a/New.md" :: files

def unseen : Option Result :=
  (commitWith { looksInFolder := false } scan insensitive clean .confirm .moved request crowdedFiles
    crowded (path "a")).written

theorem wrong_not_looking_in_the_folder : ¬ CommitKeepsPathsApart { looksInFolder := false } := by
  intro h
  have shared : unseen.map (fun r => decide (r.notes.map (fun n => insensitive.key n.path)).Nodup) =
      some false := by decide +kernel
  cases hr : unseen with
  | none => simp [hr] at shared
  | some r =>
    have inFiles : ∀ n ∈ crowded, n.path ∈ crowdedFiles := by decide +kernel
    have distinct : (crowded.map (fun n => insensitive.key n.path)).Nodup := by decide +kernel
    have apart := h scan insensitive clean .confirm .moved request crowdedFiles crowded (path "a") r
      inFiles distinct hr
    rw [hr, Option.map_some, Option.some.injEq, decide_eq_false_iff_not] at shared
    exact shared apart

theorem wrong_moving_without_links : ¬ SameAsPlainRename { rewritesLinks := false } := by
  intro h
  have hs : (retitleWith { rewritesLinks := false } scan insensitive files notes source target
      (b "Old") (b "New")).isSome := by decide +kernel
  have := (h scan insensitive files notes source target (b "Old") (b "New") _
    (Option.some_get hs).symm).2.2.2.1
  revert hs this
  decide +kernel

theorem wrong_follow {p : Policy}
    (h : (retitleWith p scan insensitive files notes source target (b "Old") (b "New")).map
      (fun r => r.notes[0]?.map (·.text)) ≠ some (some (b "# New\n[me](<New.md>)"))) :
    ¬ HeadingFollowsTheName p := by
  intro hp
  let now := Examples.note "a/New.md" "# Old\n[me](<New.md>)"
  have := (hp scan insensitive files notes source target (b "Old") (b "New") 0
    (Examples.note "a/Old.md" "# Old\n[me](<Old.md>)") now (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)).2
  rw [show (if (Examples.note "a/Old.md" "# Old\n[me](<Old.md>)").onlineOnly then none
    else titleHeading insensitive now.text (b "Old")) = some ⟨0, 2, 5, 5⟩ by decide +kernel] at this
  have edited : editHeading insensitive now.text ⟨0, 2, 5, 5⟩ (b "New") =
      some (b "# New\n[me](<New.md>)") := by decide +kernel
  simp only [edited, Option.map_some] at this
  apply h
  have := congrArg (Option.map (Option.map (·.text))) this
  simpa [Option.map_map, Function.comp_def] using this

theorem wrong_wiping_the_note : ¬ HeadingFollowsTheName { keepsNoteText := false } :=
  wrong_follow (by decide +kernel)

theorem wrong_never_editing_the_heading : ¬ HeadingFollowsTheName { editsHeading := false } :=
  wrong_follow (by decide +kernel)

theorem wrong_recording_the_linked_text : ¬ OneUndoRestoresTheNote { recordsOriginal := false } := by
  intro h
  have hs : (retitleWith { recordsOriginal := false } scan insensitive files notes source target
      (b "Old") (b "New")).isSome := by decide +kernel
  have h0 : ((retitleWith { recordsOriginal := false } scan insensitive files notes source target
      (b "Old") (b "New")).get hs).notes[0]? =
      some (Examples.note "a/New.md" "# New\n[me](<New.md>)") := by revert hs; decide +kernel
  obtain ⟨m, hm, _, _, ht⟩ := h scan insensitive files notes source target (b "Old") (b "New") _ 0
    (Examples.note "a/Old.md" "# Old\n[me](<Old.md>)") (by decide +kernel) (by decide +kernel)
    (Option.some_get hs).symm rfl (by decide +kernel)
  have hn : m = Examples.note "a/New.md" "# New\n[me](<New.md>)" :=
    Option.some.inj (hm.symm.trans h0)
  subst hn
  clear hm h0
  revert hs ht
  decide +kernel

theorem wrong_undo {p : Policy}
    (hs : (retitleWith p scan insensitive files notes source target (b "Old") (b "New")).isSome)
    (hm : ((retitleWith p scan insensitive files notes source target (b "Old") (b "New")).get
      hs).notes[0]? = some (Examples.note "a/New.md" "# New\n[me](<New.md>)"))
    (ht : (undoNoteWith p insensitive (renameChange files source target) source target (b "Old")
      (b "New") ((retitleWith p scan insensitive files notes source target (b "Old") (b "New")).get
        hs).edits (Examples.note "a/New.md" "# New\n[me](<New.md>) x")).text ≠
      b "# Old\n[me](<New.md>) x") :
    ¬ UndoRestoresTheHeading p := by
  intro h
  have := (h scan insensitive files notes source target (b "Old") (b "New") _ 0
    (Examples.note "a/Old.md" "# Old\n[me](<Old.md>)")
    (Examples.note "a/New.md" "# New\n[me](<New.md>)")
    (Examples.note "a/New.md" "# New\n[me](<New.md>) x") ⟨0, 2, 5, 5⟩ ⟨0, 2, 5, 5⟩
    (by decide +kernel) (by decide +kernel) (Option.some_get hs).symm rfl (by decide +kernel) hm
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)).2.2
    (by decide +kernel)
  refine ht ((this.2.2 (by unfold PlainName; decide +kernel)).trans ?_)
  decide +kernel

theorem wrong_undo_gives_up_after_typing : ¬ UndoRestoresTheHeading { undoesHeading := false } :=
  wrong_undo (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem wrong_undo_drops_what_was_typed : ¬ UndoRestoresTheHeading { undoKeepsTyping := false } :=
  wrong_undo (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem wrong_undo_edits_another_note : ¬ SameAsPlainUndo { undoesOnlyItsNote := false } := by
  intro h
  let edits : List AnthologyLinks.Edit := [⟨source, target, b "# Old", b "# New"⟩]
  let now := [Examples.note "a/New.md" "# New", Examples.note "b.md" "# New"]
  let paths := now.map (·.path)
  have same := h scan insensitive files source target (b "Old") (b "New") edits [] paths paths files now
  have differs : (undoRetitleWith { undoesOnlyItsNote := false } scan insensitive files source target
      (b "Old") (b "New") edits [] paths paths files now).bind (·.notes[1]?) ≠
      (AnthologyLinks.undo scan insensitive (renameChange files source target) edits [] paths paths
        files now).bind (·.notes[1]?) := by decide +kernel
  split at same
  · rename_i h1 h2
    rw [h1, h2] at differs
    exact differs rfl
  · rename_i h1 h2
    rw [h1, h2] at differs
    exact differs (same.2.2.2.1 1 (Examples.note "b.md" "# New") rfl (.inl (by decide +kernel)))
  · exact same

theorem cuts_take : Cuts (List.take longestStem) :=
  fun t => ⟨List.take_prefix _ _, by simp; omega⟩

theorem wrong_keeping_a_backslash : ¬ CleanNamesAreFileNames { stripsBackslash := false } := by
  intro h
  have := (h _ (b "a\\b") cuts_take).1 92 (by decide +kernel)
  exact this.2.1 rfl

theorem wrong_naming_a_blank_title : ¬ BlankTitlesStayEmpty { leavesBlankEmpty := false } := by
  intro h
  have := h _ (b " ") cuts_take (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_stripping_an_ordinary_byte : ¬ GoodNamesStay { keepsOtherBytes := false } := by
  intro h
  have := h id (b "C#") rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_dropping_the_bom : ¬ FilesKeepTheirBom { keepsBom := false } := by
  intro h
  have := (h bom []).1
  revert this
  decide +kernel

end AnthologyTitle
