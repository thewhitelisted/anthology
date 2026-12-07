import StrataLinks.Examples

namespace StrataLinks.Examples

def spelledNote : Spelling :=
  [(77, .plain), (121, .plain), (32, .upperHex), (62, .escaped), (35, .lowerHex), (195, .lowerHex),
    (169, .plain)]

theorem sat_any_spelling_names_the_file :
    spelledNote.ok = true ∧ fragmentOk (b "#Plan") = true ∧
    spelledNote.bytes = b "My%20\\>%23%c3" ++ [169] ∧ spelledNote.name = b "My >#é" := by
  decide +kernel

theorem sat_dot_segments :
    spelledNote.ok = true ∧ relativeTarget (b "../x/a.md#h") = true ∧
    relativeTarget (b "https://x") = false := by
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
    locate (path "a.md") (b "STRASSE.md") = some (path "STRASSE.md") ∧
    Best insensitive sharedKey (path "STRASSE.md") (path "strasse.md") ∧
    Best insensitive sharedKey (path "straße.md") (path "straße.md") := by
  decide +kernel

theorem sat_discovery_order_irrelevant :
    (∀ p, p ∈ sharedKey ↔ p ∈ sharedKey.reverse) ∧ sharedKey ≠ sharedKey.reverse ∧
    (resolve insensitive sharedKey (path "a.md") (b "STRASSE.md")).isSome = true :=
  ⟨fun _ => List.mem_reverse.symm, by decide +kernel, by decide +kernel⟩

def awkward : String := "x/C# 100%41 `$5` <a>: \\.md"

theorem sat_written_target_resolves :
    pathOk (path awkward) = true ∧ path awkward ∈ files ["d/a.md", awkward] ∧
    fragmentOk (b "#Plan") = true ∧
    writeTarget (path "d/a.md") (path awkward) =
      b "../x/C%23 100%2541 %60%245%60 %3Ca%3E%3A %5C.md" := by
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

theorem sat_folder_rename_moves_every_file :
    folderFiles.Nodup ∧ (∀ p ∈ folderFiles, pathOk p = true) ∧ pathOk (path "New") = true ∧
    (∀ p ∈ folderFiles, (path "New").isPrefixOf p = true → inside (path "Old") p = true) ∧
    (folderMoves folderFiles (path "Old") (path "New")).length = 2 := by
  decide +kernel

def basic : Change := renames (files ["a.md", "d/n.md", "d/m.md"]) [move "a.md" "x/b c.md"]

def swapped : Change := renames (files ["a.md", "b.md", "n.md"]) swap

theorem sat_rename_keeps_target_into :
    (∀ p ∈ basic.after, pathOk p = true) ∧
    resolve insensitive basic.before (path "d/n.md") (b "../A.md#h") = some (path "a.md") ∧
    basic.move (path "a.md") ∈ basic.after ∧ basic.move (path "a.md") ≠ path "a.md" ∧
    resolve insensitive basic.after (path "d/n.md") (b "../A.md#h") = none := by
  decide +kernel

theorem sat_rename_keeps_target_out_of :
    resolve insensitive basic.before (path "a.md") (b "d/n.md") = some (path "d/n.md") ∧
    basic.move (path "d/n.md") ∈ basic.after ∧ basic.move (path "a.md") ≠ path "a.md" ∧
    resolve insensitive basic.after (basic.move (path "a.md")) (b "d/n.md") = none := by
  decide +kernel

theorem sat_rename_keeps_target_self :
    resolve insensitive basic.before (path "a.md") (b "a.md#h") = some (path "a.md") ∧
    basic.move (path "a.md") ∈ basic.after ∧
    rewriteDest insensitive basic (path "a.md") (angle "a.md#h") = angle "b c.md#h" := by
  decide +kernel

theorem sat_rename_keeps_target_moved_together :
    (∀ p ∈ swapped.after, pathOk p = true) ∧
    resolve insensitive swapped.before (path "a.md") (b "b.md") = some (path "b.md") ∧
    swapped.move (path "a.md") = path "b.md" ∧ swapped.move (path "b.md") = path "a.md" ∧
    swapped.move (path "b.md") ∈ swapped.after := by
  decide +kernel

theorem sat_edited_only_when_needed :
    destOk (angle "../a.md#h") = true ∧ destOk (bare "../a.md") = true ∧
    canonical (path "d/n.md") (path "a.md") (angle "../a.md#h") = true ∧
    canonical (path "d/n.md") (path "a.md") (bare "../a.md") = false ∧
    rewriteDest insensitive basic (path "d/n.md") (angle "../a.md#h") = angle "../x/b c.md#h" ∧
    rewriteDest insensitive basic (path "d/n.md") (bare "../a.md") = angle "../x/b c.md" ∧
    rewriteDest insensitive basic (path "d/n.md") (bare "../d/m.md") = bare "../d/m.md" := by
  decide +kernel

theorem sat_edited_link_is_canonical :
    (∀ p ∈ basic.after, pathOk p = true) ∧ destOk (bare "../a.md") = true ∧
    resolve insensitive basic.before (path "d/n.md") (bare "../a.md").raw = some (path "a.md") ∧
    basic.move (path "a.md") ∈ basic.after ∧
    rewriteDest insensitive basic (path "d/n.md") (bare "../a.md") ≠ bare "../a.md" := by
  decide +kernel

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

theorem sat_dangling_untouched :
    resolve insensitive basic.before (path "d/n.md") (b "../x/b c.md") = none ∧
    resolve insensitive basic.after (path "d/n.md") (b "../x/b c.md") =
      some (path "x/b c.md") := by
  decide +kernel

def lost : Change := ⟨files ["p/n.md", "p/a.md"], files ["n.md"], [move "p/n.md" "n.md"]⟩

theorem sat_lost_target_untouched :
    resolve insensitive lost.before (path "p/n.md") (b "a.md") = some (path "p/a.md") ∧
    lost.move (path "p/a.md") ∉ lost.after := by
  decide +kernel

theorem sat_dangling_captured_only_by_arrival :
    basic.move (path "d/n.md") = path "d/n.md" ∧
    resolve insensitive basic.before (path "d/n.md") (b "../x/b c.md") = none ∧
    resolve insensitive basic.after (path "d/n.md")
      (rewriteDest insensitive basic (path "d/n.md") (angle "../x/b c.md")).raw =
      some (path "x/b c.md") := by
  decide +kernel

theorem sat_unaffected_untouched :
    destOk (bare "m.md") = true ∧ basic.move (path "d/n.md") = path "d/n.md" ∧
    locate (path "d/n.md") (bare "m.md").raw = some (path "d/m.md") ∧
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

def inbound : File :=
  file "d/n.md" "see [a.md](<../a.md#h> \"a.md\"), [b](../a.md) ![c](<m.md>) [u](https://a.md) a.md"

theorem sat_only_destinations_change :
    spansOk inbound.text 0 (scan inbound.text) = true ∧ (scan inbound.text).length = 4 ∧
    (rewriteFile scan insensitive basic inbound).text =
      b ("see [a.md](<../x/b c.md#h> \"a.md\"), [b](<../x/b c.md>) ![c](<m.md>) " ++
        "[u](https://a.md) a.md") := by
  decide +kernel

theorem sat_file_rename_keeps_targets :
    (∀ p ∈ basic.after, pathOk p = true) ∧ spansOk inbound.text 0 (scan inbound.text) = true ∧
    Rescans scan insensitive basic inbound ∧
    linkTarget scan insensitive basic.before inbound 1 = some (path "a.md") ∧
    basic.move (path "a.md") ∈ basic.after ∧
    linkTarget scan insensitive basic.after inbound 1 = none := by
  decide +kernel

def chained : Change := renames (files ["a.md", "b.md", "n.md"]) chain

theorem sat_move_order_irrelevant :
    (chained.moves.map (·.old)).Nodup ∧ chain.reverse.Perm chained.moves ∧
    chain.reverse ≠ chained.moves ∧
    (rewriteFile scan insensitive chained (file "n.md" "[a](<a.md>) [b](<b.md>)")).text =
      b "[a](<b.md>) [b](<c.md>)" :=
  ⟨by decide +kernel, List.reverse_perm chain, by decide +kernel, by decide +kernel⟩

def outAndBack : Change := renames (files ["b/x.md", "b/y.md"]) [move "b/x.md" "a/x.md"]

def settledNote : File :=
  file "b/x.md" "[y](<y.md#h>) [me](<x.md>) [gone](<gone.md>) [u](https://x)"

theorem sat_reverse_rename_restores_bytes :
    RenameOk outAndBack ∧ settledNote.path ∈ outAndBack.before ∧
    spansOk settledNote.text 0 (scan settledNote.text) = true ∧
    Rescans scan insensitive outAndBack settledNote ∧
    (∀ s ∈ scan settledNote.text,
      returns insensitive outAndBack settledNote.path (destAt settledNote.text s) = true) ∧
    (rewriteFile scan insensitive outAndBack settledNote).text ≠ settledNote.text := by
  decide +kernel

theorem sat_reverse_rename_restores_bytes_swap :
    RenameOk swapped ∧ Rescans scan insensitive swapped (file "a.md" "[b](<b.md>)") ∧
    returns insensitive swapped (path "a.md") (angle "b.md") = true ∧
    (rewriteFile scan insensitive swapped (file "a.md" "[b](<b.md>)")).text = b "[b](<a.md>)" := by
  decide +kernel

def looseNote : File := file "b/x.md" "[y](../b/y.md) [z](<./y.md>) [w](Y.md)"

theorem sat_reverse_rename_keeps_targets :
    RenameOk outAndBack ∧ looseNote.path ∈ outAndBack.before ∧
    spansOk looseNote.text 0 (scan looseNote.text) = true ∧
    Rescans scan insensitive outAndBack looseNote ∧
    Rescans scan insensitive outAndBack.reverse (rewriteFile scan insensitive outAndBack looseNote) ∧
    linkTarget scan insensitive outAndBack.before looseNote 2 = some (path "b/y.md") ∧
    twice insensitive outAndBack looseNote ≠ looseNote := by
  decide +kernel

def sharedVault : List File :=
  [file "straße.md" "", file "strasse.md" "[me](<strasse.md>)",
    file "a.md" "[x](<straße.md>) [y](<strasse.md>) [z](<STRASSE.md>)"]

theorem sat_backlinks_are_links_to_file :
    (sharedVault.map (·.path)).Nodup ∧
    backlinks scan insensitive sharedVault (path "strasse.md") =
      [(path "strasse.md", 0), (path "a.md", 1), (path "a.md", 2)] ∧
    backlinks scan insensitive sharedVault (path "straße.md") = [(path "a.md", 0)] := by
  decide +kernel

end StrataLinks.Examples
