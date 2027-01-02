import AnthologyTitle.Examples

namespace AnthologyTitle

open AnthologyLinks.Examples (b path insensitive sensitive scan)
open Examples (clean situation notes files)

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

theorem wrong_fussy_edit_refuses_a_plain_name :
    ¬ PlainNamesAlwaysFit { takesPlainNames := false } := by
  intro h
  have := h insensitive (b "# T") (b "T") (b "U V") ⟨0, 2, 3, 3⟩ (by decide +kernel)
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

theorem wrong_leaving_silently : ¬ LeavingRestoresAndSaysWhy { saysWhyOnLeave := false } := by
  intro h
  have := h insensitive clean { situation with typed := b "Taken" } .taken (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_writing_after_a_refusal :
    ¬ MessageMeansNothingWritten { stopsOnRefusal := false } := by
  intro h
  have := h scan insensitive clean .confirm { situation with typed := b "Taken" } files notes
    (path "a") (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_moving_without_links : ¬ SameAsPlainRename { rewritesLinks := false } := by
  intro h
  have hs : (retitleWith { rewritesLinks := false } scan insensitive files notes (path "a")
      (b "Old") (b "New")).isSome := by decide +kernel
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hs
  have := (h scan insensitive files notes (path "a") (b "Old") (b "New") r hr).2.2.2.1
  have differs : (retitleWith { rewritesLinks := false } scan insensitive files notes (path "a")
      (b "Old") (b "New")).map (fun r => r.notes.filter (fun n =>
        n.path != notePath (path "a") (b "New"))) ≠
      some ((AnthologyLinks.rewriteVault scan insensitive
        (titleChange files (path "a") (b "Old") (b "New")) notes).notes.filter (fun n =>
          n.path != notePath (path "a") (b "New"))) := by decide +kernel
  rw [hr] at differs
  exact differs (congrArg some this)

theorem wrong_recording_the_linked_text : ¬ OneUndoRestoresTheNote { recordsOriginal := false } := by
  intro h
  have hs : (retitleWith { recordsOriginal := false } scan insensitive files notes (path "a")
      (b "Old") (b "New")).isSome := by decide +kernel
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨m, hm, _, _, ht⟩ := h scan insensitive files notes (path "a") (b "Old") (b "New") r 0
    (Examples.note "a/Old.md" "# Old\n[me](<Old.md>)") (by decide +kernel) (by decide +kernel) hr rfl
    (by decide +kernel)
  have differs : (retitleWith { recordsOriginal := false } scan insensitive files notes (path "a")
      (b "Old") (b "New")).bind (fun r => r.notes[0]?.map (fun m =>
        (AnthologyLinks.undoNote insensitive (titleChange files (path "a") (b "Old") (b "New"))
          r.edits m).text)) ≠ some (b "# Old\n[me](<Old.md>)") := by decide +kernel
  rw [hr] at differs
  simp only [Option.bind_some, hm, Option.map_some, ht] at differs
  exact differs rfl

end AnthologyTitle
