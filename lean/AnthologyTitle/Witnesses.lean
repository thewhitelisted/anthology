import AnthologyTitle.Examples

namespace AnthologyTitle

open AnthologyLinks (rewriteVault)
open AnthologyLinks.Examples (b path insensitive sensitive scan)
open Examples (clean situation notes files)

theorem sat_title_heading_below_frontmatter :
    titleHeading insensitive (b "---\na: b\n---\n\n #  Old ##\n") (b "OLD") =
      some ⟨14, 18, 21, 24⟩ := by decide +kernel

theorem sat_plain_name : PlainName (b "New plan") := by unfold PlainName; decide +kernel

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

theorem sat_every_refusal : ∀ why : Reason, ∃ v s, decideTitle v clean s = .refuse why := by
  intro why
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

theorem sat_message_on_both_triggers : ∀ t : Trigger,
    (commit scan insensitive clean t { situation with typed := b "Taken" } files notes
      (path "a")).field.message.isSome := by
  intro t
  cases t <;> decide +kernel

theorem sat_commit_writes :
    (commit scan insensitive clean .confirm situation files notes (path "a")).written.isSome := by
  decide +kernel

theorem sat_retitle_changes_heading_and_links :
    (notes.map (·.path)).Nodup ∧ notePath (path "a") (b "New") ∉ notes.map (·.path) ∧
    (notes[0]?.map (·.path)) = some (notePath (path "a") (b "Old")) ∧
    (retitle scan insensitive files notes (path "a") (b "Old") (b "New")).map
        (fun r => r.notes.map (·.text)) =
      some [b "# New\n[me](<New.md>)", b "[x](<a/New.md>)"] := by decide +kernel

theorem sat_retitle_without_a_title_heading :
    let plainNotes := [Examples.note "a/Old.md" "# Other\n", Examples.note "b.md" "[x](<a/Old.md>)"]
    let change := titleChange files (path "a") (b "Old") (b "New")
    (∀ n ∈ (rewriteVault scan insensitive change plainNotes).notes,
      n.path = notePath (path "a") (b "New") → titleHeading insensitive n.text (b "Old") = none) ∧
    (retitle scan insensitive files plainNotes (path "a") (b "Old") (b "New")).isSome := by
  decide +kernel

end AnthologyTitle
