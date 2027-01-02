import AnthologyTitle.Examples

namespace AnthologyTitle

open AnthologyLinks (rewriteVault)
open AnthologyLinks.Examples (b path insensitive sensitive scan)
open Examples (clean request situation notes files source target)

theorem sat_title_heading_below_frontmatter :
    titleHeading insensitive (b "---\na: b\n---\n\n #  Old ##\n") (b "OLD") =
      some ⟨14, 18, 21, 24⟩ := by decide +kernel

theorem sat_plain_name : PlainName (b "New plan") := by unfold PlainName; decide +kernel

theorem sat_plain_name_ending_in_a_hash : PlainName (b "C#") := by unfold PlainName; decide +kernel

theorem sat_whole_frontmatter : WholeFrontmatter (b "---\na: b\n---\n") :=
  .inr (by decide +kernel)

theorem sat_same_name_in_other_bytes :
    insensitive.key [b "old"] = insensitive.key [b "OLD"] ∧ b "old" ≠ b "OLD" := by decide +kernel

theorem sat_title_edit :
    titleHeading insensitive (b "#  Old ##\n") (b "Old") = some ⟨0, 3, 6, 9⟩ ∧
      editHeading insensitive (b "#  Old ##\n") ⟨0, 3, 6, 9⟩ (b "New plan") =
        some (b "#  New plan ##\n") := by decide +kernel

theorem sat_keep_after_an_outside_rename :
    decideTitle insensitive clean { situation with typed := b "Old", current := b "Moved" } =
      .keep := by decide +kernel

theorem sat_rename : decideTitle insensitive clean situation = .rename (b "New") := by
  decide +kernel

theorem sat_every_refusal : ∀ why : Reason, why ≠ .failed → ∃ v s, decideTitle v clean s = .refuse why := by
  intro why hw
  cases why
  · exact ⟨insensitive, { situation with typed := [] }, by decide +kernel⟩
  · exact ⟨insensitive, { situation with writable := false }, by decide +kernel⟩
  · exact ⟨insensitive, { situation with indexReady := false }, by decide +kernel⟩
  · exact ⟨insensitive, { situation with movesAreSafe := false }, by decide +kernel⟩
  · exact ⟨sensitive, { situation with
      before := b "é", current := b "é", typed := [101, 204, 129], folder := [b "é.md"] },
      by decide +kernel⟩
  · exact ⟨insensitive, { situation with typed := b "taken" }, by decide +kernel⟩
  · exact ⟨insensitive, { situation with typed := b "C #" }, by decide +kernel⟩
  · exact absurd rfl hw

theorem sat_commit_writes :
    (commit scan insensitive clean .confirm .moved request files notes (path "a")).written.isSome := by
  decide +kernel

theorem sat_commit_unchanged :
    Unchanged clean (situationOf insensitive files notes (path "a") { request with typed := b "Old" }) :=
  .inl rfl

theorem sat_commit_messages :
    (commit scan insensitive clean .leave .stopped request files notes (path "a")).field.message =
      some .failed ∧
    (commit scan insensitive clean .confirm .moved
      { request with before := b "No", current := b "No" } files notes (path "a")).field.message =
      some .failed ∧
    (commit scan insensitive clean .confirm .moved { request with typed := b "C #" } files notes
      (path "a")).field.message = some .heading ∧
    (commit scan insensitive clean .confirm .moved { request with typed := b "New." }
      (path "a/new.md" :: files) notes (path "a")).field.message = some .taken := by decide +kernel

theorem sat_distinct_paths :
    (∀ n ∈ notes, n.path ∈ files) ∧ (notes.map (fun n => insensitive.key n.path)).Nodup := by
  decide +kernel

theorem sat_retitle_changes_heading_and_links :
    (notes.map (·.path)).Nodup ∧ target ∉ notes.map (·.path) ∧
    (notes[0]?.map (·.path)) = some source ∧
    (retitle scan insensitive files notes source target (b "Old") (b "New")).map
        (fun r => r.notes.map (·.text)) =
      some [b "# New\n[me](<New.md>)", b "[x](<a/New.md>)"] := by decide +kernel

theorem sat_retitle_without_a_title_heading :
    let plainNotes := [Examples.note "a/Old.md" "# Other\n", Examples.note "b.md" "[x](<a/Old.md>)"]
    let change := renameChange files source target
    (∀ n ∈ (rewriteVault scan insensitive change plainNotes).notes,
      n.path = target → titleHeading insensitive n.text (b "Old") = none) ∧
    (retitle scan insensitive files plainNotes source target (b "Old") (b "New")).isSome := by
  decide +kernel

theorem sat_rename_of_an_online_only_note :
    let away := [{ Examples.note "a/Old.md" "# Old" with onlineOnly := true }]
    (retitle scan insensitive [source] away source target (b "Old") (b "New")).map (·.notes) =
      some [{ Examples.note "a/New.md" "# Old" with onlineOnly := true }] := by decide +kernel

theorem sat_undo_after_typing :
    let was := Examples.note "a/Old.md" "# Old\n[me](<Old.md>)"
    let renamed := Examples.note "a/New.md" "# New\n[me](<New.md>)"
    let typed := Examples.note "a/New.md" "\n# new #\nmore"
    notes[0]? = some was ∧
    (retitle scan insensitive files notes source target (b "Old") (b "New")).bind (·.notes[0]?) =
      some renamed ∧
    (titleHeading insensitive was.text (b "Old")).isSome ∧
    (titleHeading insensitive renamed.text (b "New")).isSome ∧ renamed.text ≠ was.text ∧
    typed.path = target ∧ typed.onlineOnly = false ∧ typed.text ≠ renamed.text ∧
    (titleHeading insensitive typed.text (b "New")).isSome := by decide +kernel

theorem sat_undo_of_a_name_that_needs_its_closing_hashes :
    let was := Examples.note "a/C #.md" "# C # ##"
    let typed := Examples.note "a/New.md" "# New\nmore"
    (retitle scan insensitive [was.path] [was] was.path target (b "C #") (b "New")).map (fun r =>
      (undoTitledNote insensitive (renameChange [was.path] was.path target) was.path target
        (b "C #") (b "New") r.edits typed).text) = some (b "# C # ##\nmore") := by decide +kernel

theorem sat_plain_undo :
    (AnthologyLinks.undo scan insensitive (renameChange files source target) [] [] [target] [target]
      files [Examples.note "a/New.md" "text"]).isSome ∧
    AnthologyLinks.undo scan insensitive (renameChange files source target) [] []
      [target, source] [target] files [Examples.note "a/New.md" "text"] = none := by decide +kernel

theorem sat_cuts : Cuts (List.take longestStem) :=
  fun t => ⟨List.take_prefix _ _, by simp; omega⟩

theorem sat_good_name :
    let typed := b "C# é"
    typed.take longestStem = typed ∧ dropControls typed = typed ∧
    (∀ b ∈ typed, b ≠ 47 ∧ b ≠ 92 ∧ b ≠ 58) ∧ withoutMd typed = typed ∧
    typed.head?.map isEdge = some false ∧ typed.getLast?.map isEdge = some false := by decide +kernel

theorem sat_blank_title :
    (∀ c ∈ b " /\\:.\t", c = 47 ∨ c = 92 ∨ c = 58 ∨ c = 127 ∨ c < 32 ∨ isEdge c = true) := by
  decide +kernel

theorem sat_bom : afterBom (bom ++ b "# Old") = b "# Old" := by decide +kernel

end AnthologyTitle
