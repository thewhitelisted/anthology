import StrataLinks.Examples

namespace StrataLinks.Examples

def spelledNote : Spelling :=
  [(77, .plain), (121, .plain), (32, .upperHex), (62, .escaped), (35, .lowerHex), (195, .lowerHex),
    (169, .plain)]

def plainly (s : String) : Spelling := (b s).map (fun x => (x, .plain))

theorem sat_any_spelling_names_the_file :
    fragmentOk (b "#Plan") = true ∧ spelledNote.okBefore (b "#Plan") = true ∧
    spelledNote.bytes = b "My%20\\>%23%c3" ++ [169] ∧ spelledNote.name = b "My >#é" ∧
    (plainly "100% done.md").okBefore (b "#Plan") = true ∧
    (plainly "a\\b.md").okBefore [] = true ∧ (plainly "10:30.md").okBefore [] = true ∧
    (plainly "100%41.md").okBefore [] = false ∧ (plainly "a\\#b.md").okBefore [] = false := by
  decide +kernel

theorem sat_dot_segments :
    relativeTarget (b "../x/a.md#h") = true ∧
    spelledNote.okBefore (slash :: b "../x/a.md#h") = true ∧
    (plainly "50% off").okBefore (slash :: b "a.md") = true := by
  decide +kernel

theorem sat_outside_targets_are_named :
    path "d/a.md" ≠ [] ∧ fragmentOk [] = true ∧ (plainly "x.png").okBefore [] = true ∧
    locate (path "d/a.md") (b "../../x.png") = some ⟨1, path "x.png"⟩ := by
  decide +kernel

theorem sat_never_leaves_vault :
    path "d/a.md" ≠ [] ∧ (path "d/a.md").length ≤ 2 ∧
    resolve insensitive (files ["b.md"]) (path "d/a.md") (climb 1 ++ b "b.md") =
      some (path "b.md") ∧
    climb 2 ++ b "Vault/b.md" = b "../../Vault/b.md" := by
  decide +kernel

theorem sat_non_files_never_resolve :
    NotAFile [] ∧ NotAFile (b "#Plan") ∧ NotAFile (b "/b.md") ∧ NotAFile (b "https://x.org/b.md") ∧
    NotAFile (b "mailto:b.md") ∧ NotAFile (b "dir/") :=
  ⟨.empty, .fragment (b "Plan"), .absolute (b "b.md"),
    .url 104 (b "ttps") (b "//x.org/b.md") (by decide) (by decide +kernel),
    .url 109 (b "ailto") (b "b.md") (by decide) (by decide +kernel),
    .folder (b "dir") (by decide +kernel)⟩

def sharedKey : List Path := files ["straße.md", "strasse.md"]

theorem sat_resolves_to_best_match :
    resolve insensitive sharedKey (path "a.md") (b "STRASSE.md") = some (path "strasse.md") ∧
    locate (path "a.md") (b "STRASSE.md") = some (here (path "STRASSE.md")) ∧
    Best insensitive sharedKey (path "STRASSE.md") (path "strasse.md") ∧
    Best insensitive sharedKey (path "straße.md") (path "straße.md") := by
  decide +kernel

theorem sat_discovery_order_irrelevant :
    (∀ p, p ∈ sharedKey ↔ p ∈ sharedKey.reverse) ∧ sharedKey ≠ sharedKey.reverse ∧
    (resolve insensitive sharedKey (path "a.md") (b "STRASSE.md")).isSome = true :=
  ⟨fun _ => List.mem_reverse.symm, by decide +kernel, by decide +kernel⟩

theorem sat_narrower_set_agrees :
    (∀ p ∈ files ["strasse.md"], p ∈ sharedKey) ∧
    resolve insensitive sharedKey (path "a.md") (b "STRASSE.md") = some (path "strasse.md") ∧
    path "strasse.md" ∈ files ["strasse.md"] := by
  decide +kernel

def awkward : String := "x/C# 100%41 `$5` <a>: \\.md"

theorem sat_written_target_names_location :
    locationOk ⟨1, path awkward⟩ = true ∧ fragmentOk (b "#Plan") = true ∧
    writeTarget (path "d/a.md") ⟨1, path awkward⟩ =
      b "../../x/C%23 100%2541 %60%245%60 %3Ca%3E%3A %5C.md" := by
  decide +kernel

theorem sat_written_target_resolves :
    pathOk (path awkward) = true ∧ path awkward ∈ files ["d/a.md", awkward] ∧
    fragmentOk (b "#Plan") = true := by
  decide +kernel

theorem sat_written_target_reads_back :
    angleSafe (b "#a\\>b") = true ∧ angleSafe (b "#a>b") = false ∧ angleSafe [] = true := by
  decide +kernel

def chain : List Move := [move "a.md" "b.md", move "b.md" "c.md"]

def swap : List Move := [move "a.md" "b.md", move "b.md" "a.md"]

theorem sat_moves_apply_as_a_set :
    (chain.map (·.old)).Nodup ∧ (swap.map (·.old)).Nodup ∧
    (∀ x ∈ chain, x.old ≠ path "c.md") := by
  decide +kernel

def replaced : Change :=
  ⟨files ["p/a.md", "b.md", "p/n.md"], files ["p/a.md", "n.md"],
    [move "b.md" "p/a.md", move "p/n.md" "n.md"], []⟩

theorem sat_follows_the_file :
    (replaced.moves.map (·.old)).Nodup ∧ path "p/a.md" ∈ replaced.before ∧
    path "p/a.md" ∈ replaced.after ∧ (∀ x ∈ replaced.moves, x.old ≠ path "p/a.md") ∧
    replaced.follow (path "b.md") = some (path "p/a.md") := by
  decide +kernel

def nested : Change :=
  renames (files ["p/a.md", "p/sub/b.md"]) [move "p/a.md" "q/a.md", move "p/sub/b.md" "r/b.md"]
    [move "p" "q", move "p/sub" "r"]

theorem sat_carried_by_deepest_renamed_folder :
    (nested.folders.map (·.old)).Nodup ∧ move "p/sub" "r" ∈ nested.folders ∧
    pick insensitive nested.knownFolders ((path "P/Sub/x.md").take 2) = some (path "p/sub") ∧
    pick insensitive nested.knownFolders ((path "P/Sub/x.md").take 3) = none ∧
    carry insensitive nested (here (path "P/Sub/x.md")) = here (path "r/x.md") ∧
    carry insensitive nested (here (path "p/x.md")) = here (path "q/x.md") ∧
    carry insensitive nested (here (path "other/x.md")) = here (path "other/x.md") := by
  decide +kernel

theorem sat_folder_rename_moves_every_file :
    FolderRenameOk insensitive folderFiles (path "Old") (path "New") ∧
    FolderRenameOk insensitive folderFiles (path "Old") (path "old") ∧
    (renameFolder folderFiles (path "Old") (path "New")).moves.length = 2 := by
  decide +kernel

def basic : Change := change ["a.md", "d/n.md", "d/m.md"] [("a.md", "x/b c.md")]

def swapped : Change := renames (files ["a.md", "b.md", "n.md"]) swap []

theorem sat_rename_keeps_target_into :
    WellFormed basic ∧
    resolve insensitive basic.before (path "d/n.md") (b "../A.md#h") = some (path "a.md") ∧
    basic.follow (path "a.md") = some (path "x/b c.md") ∧
    resolve insensitive basic.after (path "d/n.md") (b "../A.md#h") = none := by
  decide +kernel

theorem sat_rename_keeps_target_out_of :
    resolve insensitive basic.before (path "a.md") (b "d/n.md") = some (path "d/n.md") ∧
    basic.follow (path "d/n.md") = some (path "d/n.md") ∧ basic.move (path "a.md") ≠ path "a.md" ∧
    resolve insensitive basic.after (basic.move (path "a.md")) (b "d/n.md") = none := by
  decide +kernel

theorem sat_rename_keeps_target_self :
    resolve insensitive basic.before (path "a.md") (b "a.md#h") = some (path "a.md") ∧
    basic.follow (path "a.md") = some (path "x/b c.md") ∧
    rewriteDest insensitive basic (path "a.md") (angle "a.md#h") = angle "b c.md#h" := by
  decide +kernel

theorem sat_rename_keeps_target_moved_together :
    WellFormed swapped ∧
    resolve insensitive swapped.before (path "a.md") (b "b.md") = some (path "b.md") ∧
    swapped.move (path "a.md") = path "b.md" ∧
    swapped.follow (path "b.md") = some (path "a.md") := by
  decide +kernel

def relocated : Change := change ["p/a.md", "p/y.md", "q/x.md"] [("p/a.md", "q/a.md")]

theorem sat_moved_note_keeps_vacant_location :
    WellFormed relocated ∧ relocated.move (path "p/a.md") ≠ path "p/a.md" ∧
    vacant insensitive relocated (path "p/a.md") (b "x.md") = some (here (path "p/x.md")) ∧
    resolve insensitive relocated.after (path "q/a.md") (b "x.md") = some (path "q/x.md") ∧
    rewriteDest insensitive relocated (path "p/a.md") (angle "x.md") = angle "../p/x.md" := by
  decide +kernel

def lost : Change := ⟨files ["p/n.md", "p/a.md", "a.md"], files ["n.md", "a.md"], [move "p/n.md" "n.md"], []⟩

theorem sat_moved_note_keeps_location_of_deleted_file :
    WellFormed lost ∧ lost.move (path "p/n.md") ≠ path "p/n.md" ∧
    vacant insensitive lost (path "p/n.md") (b "a.md") = some (here (path "p/a.md")) ∧
    resolve insensitive lost.before (path "p/n.md") (b "a.md") = some (path "p/a.md") ∧
    rewriteDest insensitive lost (path "p/n.md") (angle "a.md") = angle "p/a.md" := by
  decide +kernel

theorem sat_unmoved_note_leaves_vacant_links :
    basic.move (path "d/n.md") = path "d/n.md" ∧
    followed insensitive basic (path "d/n.md") (b "../x/b c.md") = none ∧
    resolve insensitive basic.after (path "d/n.md") (b "../x/b c.md") =
      some (path "x/b c.md") := by
  decide +kernel

theorem sat_non_files_untouched :
    NotAFile (angle "#h").raw ∧ basic.move (path "a.md") ≠ path "a.md" :=
  ⟨.fragment (b "h"), by decide +kernel⟩

theorem sat_dangling_captured_only_by_arrival :
    WellFormed arrivesTogether ∧
    (∀ g ∈ arrivesTogether.folders, ∀ p ∈ arrivesTogether.before,
      arrivesTogether.follow p = some p → under insensitive g.new p = false) ∧
    resolve insensitive arrivesTogether.before (path "p/a.md") (b "x.md") = none ∧
    resolve insensitive arrivesTogether.after (arrivesTogether.move (path "p/a.md"))
      (rewriteDest insensitive arrivesTogether (path "p/a.md") (angle "x.md")).raw =
      some (path "q/x.md") := by
  decide +kernel

theorem sat_edited_only_when_needed :
    WellFormed basic ∧ destOk (angle "../a.md#h") = true ∧ destOk (bare "../a.md") = true ∧
    canonical (path "d/n.md") (here (path "a.md")) (angle "../a.md#h") = true ∧
    canonical (path "d/n.md") (here (path "a.md")) (bare "../a.md") = false ∧
    rewriteDest insensitive basic (path "d/n.md") (angle "../a.md#h") = angle "../x/b c.md#h" ∧
    rewriteDest insensitive basic (path "d/n.md") (bare "../a.md") = angle "../x/b c.md" ∧
    rewriteDest insensitive basic (path "d/n.md") (bare "../d/m.md") = bare "../d/m.md" := by
  decide +kernel

theorem sat_edited_link_is_canonical :
    destOk (bare "../a.md") = true ∧
    Aim insensitive basic (path "d/n.md") (bare "../a.md").raw (here (path "a.md"))
      (here (path "x/b c.md")) false ∧
    rewriteDest insensitive basic (path "d/n.md") (bare "../a.md") ≠ bare "../a.md" := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  have h := Aim.file (v := insensitive) (c := basic) (src := path "d/n.md")
    (raw := (bare "../a.md").raw) (path "a.md") (path "x/b c.md") (by decide +kernel)
    (by decide +kernel)
  have e : (resolve insensitive basic.after (basic.move (path "d/n.md")) (bare "../a.md").raw ==
      some (path "x/b c.md")) = false := by decide +kernel
  rwa [e] at h

theorem sat_fragment_kept :
    destOk (angle "../a.md#x\\>y") = true ∧
    angleSafe (splitFragment (b "../a.md#x\\>y")).2 = true ∧
    destOk (bare "../a.md#x>y") = true ∧ angleSafe (splitFragment (b "../a.md#x>y")).2 = false ∧
    rewriteDest insensitive basic (path "d/n.md") (angle "../a.md#x\\>y") =
      angle "../x/b c.md#x\\>y" ∧
    rewriteDest insensitive basic (path "d/n.md") (bare "../a.md#x>y") =
      angle "../x/b c.md#x\\>y" := by
  decide +kernel

theorem sat_rewritten_destination_reads_back :
    destOk (bare "../a.md#x>y") = true ∧
    rewriteDest insensitive basic (path "d/n.md") (bare "../a.md#x>y") ≠ bare "../a.md#x>y" := by
  decide +kernel

theorem sat_unaffected_untouched :
    destOk (bare "m.md") = true ∧ basic.move (path "d/n.md") = path "d/n.md" ∧
    locate (path "d/n.md") (bare "m.md").raw = some (here (path "d/m.md")) ∧
    (∀ p, p ∈ basic.before ∨ p ∈ basic.after →
      insensitive.key p = insensitive.key (path "d/m.md") → Settled basic p) ∧
    resolve insensitive basic.before (path "d/n.md") (bare "m.md").raw = some (path "d/m.md") ∧
    basic.moves ≠ [] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel,
    by decide +kernel⟩
  intro p hp
  have hall : ∀ p ∈ basic.before ++ basic.after,
      insensitive.key p = insensitive.key (path "d/m.md") → Settled basic p := by
    decide +kernel
  exact hall p (List.mem_append.mpr hp)

def inbound : Note :=
  note "d/n.md" "see [a.md](<../a.md#h> \"a.md\"), [b](../a.md) ![c](<m.md>) [u](https://a.md) a.md"

def inboundAfter : Bytes :=
  b ("see [a.md](<../x/b c.md#h> \"a.md\"), [b](<../x/b c.md>) ![c](<m.md>) " ++
    "[u](https://a.md) a.md")

theorem sat_only_destinations_change :
    plan scan insensitive basic inbound = .rewritten inboundAfter ∧
    (linksOf scan inbound.text).length = 4 := by
  decide +kernel

def linkedImage : Note := note "d/n.md" "[![alt](<../a.md>)](<m.md>)"

theorem sat_rewritten_links_read_back :
    plan scan insensitive basic linkedImage = .rewritten (b "[![alt](<../x/b c.md>)](<m.md>)") ∧
    scan linkedImage.text ≠ linksOf scan linkedImage.text ∧
    spansOk linkedImage.text 0 (scan linkedImage.text) = false ∧
    spansOk linkedImage.text 0 (linksOf scan linkedImage.text) = true := by
  decide +kernel

def declared : Note := note "d/n.md" "note <!IMPORTANT see [a](../a.md) now"

def retyped : Note := edited "d/m.md" "[a](<../a.md>)" "new [a](<../a.md>)"

theorem sat_outcome_is_justified :
    plan scan insensitive basic inbound = .rewritten inboundAfter ∧
    plan scan insensitive basic (note "d/m.md" "[n](<n.md>)") = .unchanged ∧
    plan scan insensitive basic retyped = .skipped .contentChanged ∧
    plan scan insensitive basic declared = .skipped .linksWouldChange ∧
    (linksOf scan declared.text).length = 1 ∧
    (linksOf scan (newText scan insensitive basic declared)).length = 0 := by
  decide +kernel

theorem sat_skipped_notes_kept_and_reported :
    [declared, retyped][0]? = some declared ∧
    plan scan insensitive basic declared = .skipped .linksWouldChange ∧
    rewriteVault scan insensitive basic [declared, retyped] =
      ⟨[declared, retyped],
        [(path "d/n.md", .linksWouldChange), (path "d/m.md", .contentChanged)]⟩ := by
  decide +kernel

theorem sat_no_link_silently_broken :
    WellFormed basic ∧ [inbound, declared][0]? = some inbound ∧
    linkTarget scan insensitive basic.before inbound 1 = some (path "a.md") ∧
    basic.follow (path "a.md") = some (path "x/b c.md") ∧
    linkTarget scan insensitive basic.after inbound 1 = none ∧
    linkTarget scan insensitive basic.before declared 0 = some (path "a.md") := by
  decide +kernel

def chained : Change := renames (files ["a.md", "b.md", "n.md"]) chain []

theorem sat_move_order_irrelevant :
    (nested.moves.map (·.old)).Nodup ∧ (nested.folders.map (·.old)).Nodup ∧
    nested.moves.reverse.Perm nested.moves ∧ nested.folders.reverse.Perm nested.folders ∧
    nested.folders.reverse ≠ nested.folders ∧ chain.reverse.Perm chained.moves ∧
    plan scan insensitive nested (note "p/a.md" "[x](<sub/x.md>)") =
      .rewritten (b "[x](<../r/x.md>)") :=
  ⟨by decide +kernel, by decide +kernel, List.reverse_perm _, List.reverse_perm _,
    by decide +kernel, List.reverse_perm chain, by decide +kernel⟩

def destinationOrder : Scan := fun text => linksOf scan text

theorem insert_span_perm (s : LinkSpan) (l : List LinkSpan) : (insertSpan s l).Perm (s :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons t rest ih =>
    simp only [insertSpan]
    split
    · exact List.Perm.refl _
    · exact (ih.cons t).trans (List.Perm.swap s t rest)

theorem sort_spans_perm (l : List LinkSpan) : (sortSpans l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons s rest ih => exact (insert_span_perm s (sortSpans rest)).trans (ih.cons s)

theorem sat_scan_order_irrelevant :
    (∀ t, (destinationOrder t).Perm (scan t)) ∧
    destinationOrder linkedImage.text ≠ scan linkedImage.text :=
  ⟨fun t => sort_spans_perm (scan t), by decide +kernel⟩

def outAndBack : Change := change ["b/x.md", "b/y.md", "a/gone.md"] [("b/x.md", "a/x.md")]

def settledNote : Note :=
  note "b/x.md" "[y](<y.md#h>) [me](<x.md>) [gone](<gone.md>) [u](https://x) [o](<../../o.png>)"

theorem sat_reverse_rename_restores_bytes :
    RenameOk insensitive outAndBack ∧ settledNote.path ∈ outAndBack.before ∧
    (∀ s ∈ linksOf scan settledNote.text,
      restorable insensitive outAndBack settledNote.path (destAt settledNote.text s) = true) ∧
    plan scan insensitive outAndBack settledNote =
      .rewritten (b ("[y](<../b/y.md#h>) [me](<x.md>) [gone](<../b/gone.md>) [u](https://x) " ++
        "[o](<../../o.png>)")) := by
  decide +kernel

theorem sat_reverse_rename_restores_bytes_batch :
    RenameOk insensitive nested ∧ path "p/a.md" ∈ nested.before ∧
    restorable insensitive nested (path "p/a.md") (angle "sub/x.md") = true ∧
    plan scan insensitive nested (note "p/a.md" "[x](<sub/x.md>)") =
      .rewritten (b "[x](<../r/x.md>)") := by
  decide +kernel

theorem sat_reverse_rename_restores_bytes_swap :
    RenameOk insensitive swapped ∧
    restorable insensitive swapped (path "a.md") (angle "b.md") = true ∧
    plan scan insensitive swapped (note "a.md" "[b](<b.md>)") = .rewritten (b "[b](<a.md>)") := by
  decide +kernel

theorem sat_reverse_file_rename_restores_bytes :
    outAndBack = renameFile outAndBack.before (path "b/x.md") (path "a/x.md") ∧
    outAndBack.before.Nodup ∧ (∀ p ∈ outAndBack.before, pathOk p = true) ∧
    pathOk (path "a/x.md") = true ∧ path "b/x.md" ∈ outAndBack.before ∧
    path "a/x.md" ∉ outAndBack.before ∧ settledNote.path ∈ outAndBack.before ∧
    (∀ s ∈ linksOf scan settledNote.text,
      canonicalLink insensitive outAndBack.before settledNote.path (destAt settledNote.text s) =
        true ∧
      danglingAt insensitive outAndBack.before settledNote.path (destAt settledNote.text s)
        (fun w => insensitive.key w == insensitive.key (path "a/x.md")) = false) ∧
    isSkip (plan scan insensitive outAndBack settledNote) = false := by
  decide +kernel

def inFolder : List Path := files ["p/a.md", "p/sub/b.md", "r/c.md"]

def folderNote : Note :=
  note "p/a.md" "[x](<x.md>) [c](<../r/c.md>) [z](<../r/z.md>) [s](<sub/s.md>) [f](<../p>)"

theorem sat_reverse_folder_rename_restores_bytes :
    FolderRenameOk insensitive inFolder (path "p") (path "t/q") ∧ folderNote.path ∈ inFolder ∧
    (∀ s ∈ linksOf scan folderNote.text,
      canonicalLink insensitive inFolder folderNote.path (destAt folderNote.text s) = true ∧
      danglingAt insensitive inFolder folderNote.path (destAt folderNote.text s)
        (fun w => under insensitive (path "t/q") w && !(path "p").isPrefixOf w) = false) ∧
    plan scan insensitive (renameFolder inFolder (path "p") (path "t/q")) folderNote =
      .rewritten (b ("[x](<x.md>) [c](<../../r/c.md>) [z](<../../r/z.md>) [s](<sub/s.md>) " ++
        "[f](<../q>)")) := by
  decide +kernel

def looseNote : Note := note "b/x.md" "[y](../b/y.md) [z](<./y.md>) [w](Y.md)"

theorem sat_reverse_rename_keeps_targets :
    RenameOk insensitive outAndBack ∧ looseNote.path ∈ outAndBack.before ∧
    isSkip (plan scan insensitive outAndBack looseNote) = false ∧
    isSkip (plan scan insensitive outAndBack.reverse
      (renamed plan scan insensitive outAndBack looseNote)) = false ∧
    linkTarget scan insensitive outAndBack.before looseNote 2 = some (path "b/y.md") ∧
    (thereAndBack plan scan insensitive outAndBack looseNote).text ≠ looseNote.text := by
  decide +kernel

theorem sat_skipped_unmoved_note_restored :
    RenameOk insensitive basic ∧ declared.path ∈ basic.before ∧
    basic.move declared.path = declared.path ∧
    isSkip (plan scan insensitive basic declared) = true ∧
    (∀ s ∈ linksOf scan declared.text, destOk (destAt declared.text s) = true ∧
      undisturbed insensitive basic declared.path (destAt declared.text s).raw = true) := by
  decide +kernel

def visibleFiles : List Path := files ["straße.md", "strasse.md", "a.md", "pic.png"]

def indexedNotes : List Note :=
  [note "strasse.md" "[me](<strasse.md>) ![p](<pic.png>)",
    note "a.md" "[x](<straße.md>) [y](<strasse.md>) [z](<STRASSE.md>)"]

theorem sat_backlinks_are_links_between_notes :
    (indexedNotes.map (·.path)).Nodup ∧
    backlinks scan insensitive visibleFiles indexedNotes (path "strasse.md") =
      [(path "strasse.md", 0), (path "a.md", 1), (path "a.md", 2)] ∧
    linkTarget scan insensitive visibleFiles indexedNotes[0] 1 = some (path "pic.png") ∧
    backlinks scan insensitive visibleFiles indexedNotes (path "pic.png") = [] := by
  decide +kernel

end StrataLinks.Examples
