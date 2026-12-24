import AnthologyLinks.Examples

namespace AnthologyLinks.Examples

def spelledNote : Spelling :=
  [(77, .plain), (121, .plain), (32, .upperHex), (62, .escaped), (35, .lowerHex), (195, .lowerHex),
    (169, .plain)]

def plainly (s : String) : Spelling := (b s).map (fun x => (x, .plain))

theorem sat_any_spelling_names_the_file :
    fragmentOk (b "#Plan") = true ∧ spelledNote.names (b "#Plan") = true ∧
    relativeTarget (spelledNote.bytes ++ b "#Plan") = true ∧
    spelledNote.bytes = b "My%20\\>%23%c3" ++ [169] ∧ spelledNote.name = b "My >#é" ∧
    (plainly "100% done.md").names (b "#Plan") = true ∧
    (plainly "a\\b.md").names [] = true ∧ (plainly "10:30.md").names [] = true ∧
    (plainly "100%41.md").names [] = false ∧ (plainly "a\\#b.md").names [] = false ∧
    (plainly "www.b.md").names [] = true ∧ relativeTarget (b "www.b.md") = false ∧
    (plainly "mailto:b.md").names [] = true ∧ relativeTarget (b "mailto:b.md") = false := by
  decide +kernel

def encodedParent : Spelling := [(dot, .upperHex), (dot, .escaped)]

theorem sat_folders_are_walked :
    relativeTarget (b "../x/a.md#h") = true ∧
    spelledNote.names (slash :: b "../x/a.md#h") = true ∧
    relativeTarget (spelledNote.bytes ++ slash :: b "../x/a.md#h") = true ∧
    Spelling.readsAsName [(dot, .lowerHex)] (slash :: b "a.md") = true ∧
    encodedParent.readsAsName (slash :: b "a.md") = true ∧ encodedParent.name = [dot, dot] ∧
    encodedParent.bytes = b "%2E\\." ∧
    (plainly "50% off").names (slash :: b "www.a.md") = true := by
  decide +kernel

theorem sat_outside_targets_are_named :
    0 < (path "d").length + 1 ∧ climb 2 ++ b "x/../y/z.png" = b "../../x/../y/z.png" ∧
    locate (path "d/a.md") (b "../../x/../y/z.png") = some ⟨1, path "y/z.png"⟩ := by
  decide +kernel

theorem sat_escapes_are_transparent :
    unescape (b "a\\/b\\%20c\\.md\\#h") = unescape (b "a/b%20c.md#h") ∧
    locate (path "n.md") (b "a/b%20c.md#h") = some (here (path "a/b c.md")) := by
  decide +kernel

theorem sat_every_other_target_is_a_path :
    (locate (path "a.md") (b "dir/")).isNone = true ∧ (locate (path "a.md") (b "dir")).isSome = true ∧
    (locate (path "a.md") (b "TODO")).isSome = true ∧
    (locate (path "a.md") (b "./www.x.md")).isSome = true ∧
    (locate (path "a.md") (b "www.x.md")).isNone = true := by
  decide +kernel

theorem sat_never_leaves_vault :
    path "d/a.md" ≠ [] ∧ (path "d/a.md").length ≤ 2 ∧
    resolve insensitive (files ["b.md"]) (path "d/a.md") (climb 1 ++ b "b.md") =
      some (path "b.md") ∧
    climb 2 ++ b "Vault/b.md" = b "../../Vault/b.md" := by
  decide +kernel

theorem no_fragment : startsFragment [] := Or.inl rfl

theorem has_fragment (rest : Bytes) : startsFragment (hash :: rest) := Or.inr rfl

theorem sat_non_files_never_resolve :
    NotAFile [] ∧ NotAFile (b "#Plan") ∧ NotAFile (b "/b.md") ∧ NotAFile (b "https://x.org/b.md") ∧
    NotAFile (b "mailto:b.md") ∧ NotAFile (b "www.x.org") ∧ NotAFile (b "WwW.x.org/#b") ∧
    NotAFile (b "dir/") ∧ NotAFile (b "dir/#h") ∧ NotAFile (b ".") ∧ NotAFile (b "..") ∧
    NotAFile (b "dir/%2E%2E#h") ∧ NotAFile (b "dir%2Fb.md") ∧
    NotAFile (unescape (b "\\#x")) ∧ NotAFile (unescape (b "mailto\\:b.md")) :=
  ⟨.empty, .fragment (b "Plan"), .absolute (b "b.md"),
    .url 104 (b "ttps") (b "//x.org/b.md") (by decide) (by decide +kernel),
    .url 109 (b "ailto") (b "b.md") (by decide) (by decide +kernel),
    .web 119 119 119 (b "x.org") (by decide), .web 87 119 87 (b "x.org/#b") (by decide),
    .folder (b "dir") [] (by decide +kernel) no_fragment,
    .folder (b "dir") (b "#h") (by decide +kernel) (has_fragment (b "h")),
    .dots [] (b ".") [] (by decide +kernel) (.inl rfl) (.inl (by decide +kernel)) no_fragment,
    .dots [] (b "..") [] (by decide +kernel) (.inl rfl) (.inr (by decide +kernel)) no_fragment,
    .dots (b "dir/") (b "%2E%2E") (b "#h") (by decide +kernel) (.inr (by decide +kernel))
      (.inr (by decide +kernel)) (has_fragment (b "h")),
    .encodedSlash (b "dir") (b "b.md") 70 (by decide +kernel) (.inl rfl),
    .fragment (b "x"), .url 109 (b "ailto") (b "b.md") (by decide) (by decide +kernel)⟩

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

theorem sat_written_target_is_shortest :
    path "a/x.md" ≠ [] ∧ (path "b").head? ≠ (path "a/x.md").head? ∧ (path "b").length = 1 ∧
    path "s/b/n.md" = path "s" ++ path "b" ++ [b "n.md"] ∧
    writeTarget (path "s/b/n.md") (here (path "s/a/x.md")) = b "../a/x.md" ∧
    writeTarget (path "s/b/n.md") (here (path "s/b")) = b "../b" ∧
    writeTarget (path "s/n.md") (here (path "s/www.x.md")) = b "./www.x.md" ∧
    writeTarget (path "s/n.md") ⟨1, path "www.x.md"⟩ = b "../../www.x.md" := by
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
    FolderRenameOk insensitive folderFiles (path "Old") (path "Old/in/side") ∧
    FolderRenameOk insensitive (files ["a/b/b/r.md", "n.md"]) (path "a/b") (path "a") ∧
    under insensitive (path "Old") (path "Older/c.md") = false ∧
    (renameFolder folderFiles (path "Old") (path "New")).moves.length = 2 := by
  decide +kernel

def basic : Change := change ["a.md", "d/n.md", "d/m.md"] [("a.md", "x/b c.md")]

def movesN : Change := change ["a.md", "d/n.md", "d/m.md"] [("d/n.md", "x/n.md")]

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
    WellFormed relocated ∧ pathOk (path "p/a.md") = true ∧ relocated.move (path "p/a.md") ≠ path "p/a.md" ∧
    vacant insensitive relocated (path "p/a.md") (b "x.md") = some (here (path "p/x.md")) ∧
    resolve insensitive relocated.after (path "q/a.md") (b "x.md") = some (path "q/x.md") ∧
    rewriteDest insensitive relocated (path "p/a.md") (angle "x.md") = angle "../p/x.md" := by
  decide +kernel

def lost : Change := ⟨files ["p/n.md", "p/a.md", "a.md"], files ["n.md", "a.md"], [move "p/n.md" "n.md"], []⟩

theorem sat_moved_note_keeps_location_of_deleted_file :
    WellFormed lost ∧ pathOk (path "p/n.md") = true ∧ lost.move (path "p/n.md") ≠ path "p/n.md" ∧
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
    NotAFile (unescape (angle "#h").raw) ∧ NotAFile (unescape (bare "www.x.org").raw) ∧
    NotAFile (unescape (angle "d/#h").raw) ∧ basic.move (path "a.md") ≠ path "a.md" :=
  ⟨.fragment (b "h"), .web 119 119 119 (b "x.org") (by decide),
    .folder (b "d") (b "#h") (by decide +kernel) (has_fragment (b "h")), by decide +kernel⟩

theorem sat_dangling_captured_only_by_arrival :
    WellFormed arrivesTogether ∧ pathOk (path "p/a.md") = true ∧
    (∀ g ∈ arrivesTogether.folders, ∀ p ∈ arrivesTogether.before,
      arrivesTogether.follow p = some p → under insensitive g.new p = false) ∧
    resolve insensitive arrivesTogether.before (path "p/a.md") (b "x.md") = none ∧
    resolve insensitive arrivesTogether.after (arrivesTogether.move (path "p/a.md"))
      (rewriteDest insensitive arrivesTogether (path "p/a.md") (angle "x.md")).raw =
      some (path "q/x.md") := by
  decide +kernel

theorem sat_edited_only_when_needed :
    WellFormed basic ∧ pathOk (path "d/n.md") = true ∧ destOk (angle "../a.md#h") = true ∧ destOk (bare "../a.md") = true ∧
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

def notText : Note :=
  note "d/n.md" "café [a](<../a.md>) [p](<caf%E9.pdf>) [q](%FF.md#hé>) [r](<%C3/%C3%A9%C3.md>) []() [m](m.md)"

def notTextAfter : Bytes :=
  b ("café [a](<../a.md>) [p](<../d/caf%E9.pdf>) [q](<../d/%FF.md#hé\\>>) " ++
    "[r](<../d/%C3/é%C3.md>) []() [m](<../d/m.md>)")

theorem sat_rewritten_text_is_utf8 :
    isUtf8 notText.text = true ∧
    (∀ s ∈ linksOf scan notText.text, isUtf8 (destAt notText.text s).raw = true) ∧
    (linksOf scan notText.text).length = 6 ∧
    plan scan insensitive movesN notText = .rewritten notTextAfter ∧
    locate (path "d/n.md") (b "caf%E9.pdf") = some (here [b "d", [99, 97, 102, 233, 46, 112, 100, 102]]) ∧
    locate (path "x/n.md") (b "../d/caf%E9.pdf") = locate (path "d/n.md") (b "caf%E9.pdf") ∧
    isUtf8 [99, 97, 102, 233, 46, 112, 100, 102] = false := by
  decide +kernel

def cutsCharacter : Scan := fun text =>
  if text == b "éa.md" then [⟨1, 6, false⟩] else [⟨2, text.length - 1, true⟩]

theorem cut_character_would_break_the_text :
    isUtf8 (b "éa.md") = true ∧
    plan cutsCharacter insensitive movesN (note "d/n.md" "éa.md") =
      .rewritten (195 :: b "<../d/%A9a.md>") ∧
    isUtf8 (195 :: b "<../d/%A9a.md>") = false := by
  decide +kernel

def declared : Note := note "d/n.md" "note <!IMPORTANT see [a](../a.md) now"

def retyped : Note := edited "d/m.md" "[a](<../a.md>)" "new [a](<../a.md>)"

def unindexed : Note := unlisted "d/n.md" "[a](<../a.md>)"

def cloudNote : Note := evicted "d/m.md" "[a](<../a.md>) [n](<n.md>)"

theorem sat_outcome_is_justified :
    plan scan insensitive basic inbound = .rewritten inboundAfter ∧
    plan scan insensitive basic (note "d/m.md" "[n](<n.md>)") = .unchanged ∧
    plan scan insensitive basic unindexed = .unchanged ∧ ¬ InRenameScope basic unindexed ∧
    plan scan insensitive basic retyped = .skipped .contentChanged ∧
    plan scan insensitive basic declared = .skipped .linksWouldChange ∧
    plan scan insensitive basic cloudNote = .skipped .onlineOnly ∧
    plan scan insensitive basic (evicted "d/m.md" "[n](<n.md>)") = .unchanged ∧
    InRenameScope basic declared ∧ LinksReadBack scan insensitive basic inbound ∧
    ¬ LinksReadBack scan insensitive basic declared ∧
    (linksOf scan declared.text).length = 1 ∧
    (linksOf scan (newText scan insensitive basic declared)).length = 0 := by
  decide +kernel

theorem sat_outcome_is_justified_revealed :
    plan scan insensitive archivesN.reverse (note ".archive/n.md" "[a](<a.md>)") = .unchanged ∧
    InUndoRecord archivesN.reverse (note ".archive/n.md" "[a](<a.md>)") ∧
    ¬ InRenameScope archivesN.reverse (note ".archive/n.md" "[a](<a.md>)") ∧
    needsEdit scan insensitive archivesN.reverse (note ".archive/n.md" "[a](<a.md>)") = true := by
  decide +kernel

def basicNotes : List Note :=
  [declared, note "d/m.md" "no links", note "a.md" "[a](<a.md>) [m](d/m.md)"]

theorem sat_whole_vault_after_rename :
    rewriteVault scan insensitive basic basicNotes =
      ⟨[declared, note "d/m.md" "no links", note "x/b c.md" "[a](<b c.md>) [m](<../d/m.md>)"],
        [(path "d/n.md", .linksWouldChange)],
        [⟨path "a.md", path "x/b c.md", b "[a](<a.md>) [m](d/m.md)",
          b "[a](<b c.md>) [m](<../d/m.md>)"⟩], []⟩ := by
  decide +kernel

def recapturing : List Note :=
  [edited "n.md" "" "[a](<a.md>) [again](<a.md>)", note "m.md" "[a](a.md)",
    unlisted "a.md" "[b](<b.md>)"]

theorem sat_records_redirected_links :
    (recapturing.filter (fun n => InUndoRecord swapFiles n)).length = 2 ∧
    (rewriteVault scan insensitive swapFiles recapturing).strays =
      [⟨path "n.md", b "a.md", some (path "a.md")⟩, ⟨path "n.md", b "a.md", some (path "a.md")⟩] ∧
    losses scan insensitive swapFiles swapFiles.after
      (renamedNote scan insensitive swapFiles recapturing[0]) swapFiles.before recapturing[0]
      ⟨path "n.md", b "a.md", some (path "a.md")⟩ = 2 := by
  decide +kernel

theorem sat_notes_stay_distinct :
    (basic.moves.map (·.new)).Nodup ∧ (basicNotes.map (·.path)).Nodup ∧
    (∀ n ∈ basicNotes, n.path ∈ basic.before ∧ basic.follow n.path ≠ none) := by
  decide +kernel

theorem sat_no_link_silently_broken :
    WellFormed basic ∧ inbound ∈ [inbound, retyped] ∧ InRenameScope basic inbound ∧
    linkTarget scan insensitive basic.before inbound 1 = some (path "a.md") ∧
    basic.follow (path "a.md") = some (path "x/b c.md") ∧
    linkTarget scan insensitive basic.after inbound 1 = none ∧
    linkTarget scan insensitive basic.before declared 0 = some (path "a.md") := by
  decide +kernel

theorem sat_no_link_silently_broken_online_only :
    WellFormed basic ∧ InRenameScope basic cloudNote ∧ cloudNote.onlineOnly = true ∧
    linkTarget scan insensitive basic.before cloudNote 0 = some (path "a.md") ∧
    basic.follow (path "a.md") = some (path "x/b c.md") ∧
    (rewriteVault scan insensitive basic [cloudNote]).skipped = [(path "d/m.md", .onlineOnly)] ∧
    (rewriteVault scan insensitive basic [evicted "d/m.md" "[n](<n.md>)"]).skipped = [] ∧
    linkTarget scan insensitive basic.after (evicted "d/m.md" "[n](<n.md>)") 0 =
      some (path "d/n.md") := by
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

theorem sat_hidden_note_returns_untouched :
    archivesNote.move (path "p/s/n.md") ∉ archivesNote.after ∧
    archivesNote.move (path "p/s/n.md") ∉ archivesNote.reverse.before ∧
    archivesNote.reverse.move (archivesNote.move (path "p/s/n.md")) = path "p/s/n.md" ∧
    path "p/s/n.md" ∈ archivesNote.before ∧ path "p/s/n.md" ∈ archivesNote.reverse.after ∧
    needsEdit scan insensitive archivesNote (note "p/s/n.md" "[r](<../r.md>)") = true ∧
    needsEdit scan insensitive archivesNote.reverse (note ".archive/n.md" "[r](<../r.md>)") = true := by
  decide +kernel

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
        (fun w => under insensitive (path "t/q") w &&
          insensitive.key (path "p") != insensitive.key (path "t/q")) = false) ∧
    plan scan insensitive (renameFolder inFolder (path "p") (path "t/q")) folderNote =
      .rewritten (b ("[x](<x.md>) [c](<../../r/c.md>) [z](<../../r/z.md>) [s](<sub/s.md>) " ++
        "[f](<../q>)")) := by
  decide +kernel

def nestedNote : Note := note "p/a.md" "[x](<x.md>) [c](<../r/c.md>) [s](<sub/s.md>)"

theorem sat_reverse_folder_rename_restores_bytes_nested :
    FolderRenameOk insensitive inFolder (path "p") (path "p/q") ∧ nestedNote.path ∈ inFolder ∧
    (∀ s ∈ linksOf scan nestedNote.text,
      canonicalLink insensitive inFolder nestedNote.path (destAt nestedNote.text s) = true ∧
      danglingAt insensitive inFolder nestedNote.path (destAt nestedNote.text s)
        (fun w => under insensitive (path "p/q") w &&
          insensitive.key (path "p") != insensitive.key (path "p/q")) = false) ∧
    plan scan insensitive (renameFolder inFolder (path "p") (path "p/q")) nestedNote =
      .rewritten (b "[x](<x.md>) [c](<../../r/c.md>) [s](<sub/s.md>)") := by
  decide +kernel

def recasedNote : Note := note "r/c.md" "[x](<../p/x.md>) [a](<../p/a.md>)"

theorem sat_reverse_folder_rename_restores_bytes_case_only :
    FolderRenameOk insensitive inFolder (path "p") (path "P") ∧ recasedNote.path ∈ inFolder ∧
    (∀ s ∈ linksOf scan recasedNote.text,
      canonicalLink insensitive inFolder recasedNote.path (destAt recasedNote.text s) = true ∧
      danglingAt insensitive inFolder recasedNote.path (destAt recasedNote.text s)
        (fun w => under insensitive (path "P") w &&
          insensitive.key (path "p") != insensitive.key (path "P")) = false) ∧
    danglingAt insensitive inFolder recasedNote.path (angle "../p/x.md")
      (fun w => under insensitive (path "P") w) = true ∧
    plan scan insensitive (renameFolder inFolder (path "p") (path "P")) recasedNote =
      .rewritten (b "[x](<../p/x.md>) [a](<../P/a.md>)") := by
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

def folderChange : Change :=
  renameFolder (files ["p/a.md", "p/sub/b.md", "n.md"]) (path "p") (path "q")

theorem sat_every_file_returns :
    (folderChange.moves.map (·.new)).Nodup ∧ move "p/a.md" "q/a.md" ∈ folderChange.moves ∧
    (∀ m ∈ folderChange.moves, m.new ≠ path "n.md") ∧ Settled folderChange (path "n.md") ∧
    (∀ m ∈ folderChange.moves, m.new ≠ path "q/sub/new.md") ∧
    ¬ Settled folderChange (path "q/sub/new.md") ∧
    undoPath insensitive folderChange (path "q/sub/new.md") = path "p/sub/new.md" := by
  decide +kernel

theorem sat_undo_never_overwrites :
    undo scan insensitive renameA [] [] (files ["b.md", "n.md", "A.md"]) (files ["b.md"]) []
      [] = none ∧
    undoPath insensitive renameA (path "b.md") ≠ path "b.md" ∧
    Returns insensitive renameA (path "b.md") ∧ ¬ Returns insensitive renameA (path "A.md") ∧
    under insensitive (undoPath insensitive renameA (path "b.md"))
      (undoPath insensitive renameA (path "A.md")) = true ∧
    (files ["b.md", "n.md"]).Nodup ∧
    (undo scan insensitive renameA [] [] (files ["b.md", "n.md"]) (files ["b.md"]) []
      []).isSome = true := by
  decide +kernel

def fourNotes : List Note :=
  [note "n.md" "[a](<a.md>)", note "m.md" "[a](a.md)", note "k.md" "[a](<a.md>)",
    note "o.md" "[a](<a.md>)", note "a.md" ""]

def renameAmongFour : Change :=
  change ["a.md", "n.md", "m.md", "k.md", "o.md"] [("a.md", "b.md")]

def fourEdits : List Edit := (rewriteVault scan insensitive renameAmongFour fourNotes).edits

def laterNotes : List Note :=
  [note "n.md" "[a](<b.md>)", note "m.md" "more", evicted "o.md" "[a](<b.md>)", note "b.md" ""]

def laterFiles : List Path := files ["b.md", "n.md", "m.md", "o.md"]

def laterUndone : Undone :=
  ⟨files ["a.md", "n.md", "m.md", "o.md"],
    [note "n.md" "[a](<a.md>)", note "m.md" "more", evicted "o.md" "[a](<b.md>)", note "a.md" ""],
    [(path "m.md", .contentChanged), (path "k.md", .noteMissing), (path "o.md", .onlineOnly)],
    [path "o.md"]⟩

theorem sat_undo_inverts_only_own_edits :
    fourEdits.length = 4 ∧ (fourEdits.map (·.new)).Nodup ∧
    undo scan insensitive renameAmongFour fourEdits [] laterFiles laterFiles laterUndone.files
      laterNotes = some laterUndone := by
  decide +kernel

def onDisk : List Path := files ["b.md", "m.md", "k.md", ".c.md", "attic"]

def seen : List Path := files ["b.md", "m.md", "k.md"]

def seen' : List Path := files ["a.md", "m.md"]

def captured : List Stray := [⟨path "m.md", b "b.md", none⟩]

theorem sat_undo_reports_broken_notes :
    undo scan insensitive renameBesideM [] captured onDisk seen seen'
      [note "m.md" "[b](<b.md>)", note "k.md" "[k](<k.md>) [b](<b.md>)", unlisted "b.md" "[b](<b.md>)",
        note ".c.md" "[b](<b.md>)"] =
      some ⟨files ["a.md", "m.md", "k.md", ".c.md", "attic"],
        [note "m.md" "[b](<b.md>)", note "k.md" "[k](<k.md>) [b](<b.md>)",
          unlisted "a.md" "[b](<b.md>)", note ".c.md" "[b](<b.md>)"], [], [path "k.md"]⟩ ∧
    path "k.md" ∈ seen ∧ path "k.md" ∉ seen' ∧ undoPath insensitive renameBesideM (path "k.md") =
      path "k.md" ∧
    captured.count ⟨path "k.md", b "k.md", none⟩ <
      losses scan insensitive renameBesideM seen (note "k.md" "[k](<k.md>) [b](<b.md>)") seen'
        (note "k.md" "[k](<k.md>) [b](<b.md>)") ⟨path "k.md", b "k.md", none⟩ ∧
    losses scan insensitive renameBesideM seen (note "m.md" "[b](<b.md>)") seen'
      (note "m.md" "[b](<b.md>)") ⟨path "m.md", b "b.md", none⟩ = 1 := by
  decide +kernel

theorem sat_no_link_silently_broken_by_undo :
    (rewriteVault scan insensitive renameBesideM [note "m.md" "[b](<b.md>)"]).strays = captured ∧
    InUndoRecord renameBesideM (note "m.md" "[b](<b.md>)") ∧ path "m.md" ∈ seen ∧
    linkTarget scan insensitive seen (note "m.md" "[b](<b.md>) [k](<k.md>)") 0 = some (path "b.md") ∧
    undoAfter renameBesideM [note "m.md" "[b](<b.md>)"] seen
      (fun _ => [note "m.md" "[b](<b.md>) [k](<k.md>)", note "k.md" "[b](<b.md>)"]) =
      some ⟨files ["a.md", "m.md", "k.md"],
        [note "m.md" "[b](<b.md>) [k](<k.md>)", note "k.md" "[b](<b.md>)"], [], [path "k.md"]⟩ ∧
    losesFile scan insensitive renameBesideM renameBesideM.after (note "m.md" "[b](<b.md>)")
      renameBesideM.before (note "m.md" "[b](<b.md>)") 0 = true := by
  decide +kernel

theorem sat_no_link_silently_broken_by_undo_turned_hidden_again :
    path "q/n.md" ∈ draftsTurnVisible.after ∧
    linkTarget scan insensitive draftsTurnVisible.after (note "q/n.md" "[d](<drafts/d.md>)") 0 =
      some (path "q/drafts/d.md") ∧
    undoPath insensitive draftsTurnVisible (path "q/drafts/d.md") = path "p/drafts/d.md" ∧
    path "p/drafts/d.md" ∉ draftsTurnVisible.before := by
  decide +kernel

theorem sat_no_link_silently_broken_by_undo_revealed :
    InUndoRecord archivesNote.reverse (note ".archive/n.md" "[r](<../r.md>)") ∧
    ¬ InRenameScope archivesNote.reverse (note ".archive/n.md" "[r](<../r.md>)") ∧
    linkTarget scan insensitive archivesNote.before (note "p/s/n.md" "[r](<../r.md>)") 0 =
      some (path "p/r.md") ∧
    linkTarget scan insensitive archivesNote.after (note ".archive/n.md" "[r](<../r.md>)") 0 =
      some (path "r.md") ∧
    losesFile scan insensitive archivesNote.reverse archivesNote.before
      (note "p/s/n.md" "[r](<../r.md>)") archivesNote.after (note ".archive/n.md" "[r](<../r.md>)") 0 =
      true := by
  decide +kernel

theorem sat_undo_restores_the_vault :
    DiskRenameOk insensitive swapFiles swapFiles.before swapFiles.after ∧ (swapWithSkip.map (·.path)).Nodup ∧
    (∀ n ∈ swapWithSkip, n.path ∈ swapFiles.before) ∧
    (rewriteVault scan insensitive swapFiles swapWithSkip).skipped ≠ [] ∧
    (rewriteVault scan insensitive swapFiles swapWithSkip).strays ≠ [] ∧
    (rewriteVault scan insensitive swapFiles swapWithSkip).edits.length = 2 := by
  decide +kernel

def mixedFiles : List Path :=
  files ["a.md", "b.md", "n.md", "m.md", "k.md", ".h.md", ".archive/c.md"]

def mixedFiles' : List Path :=
  files [".archive/a.md", "a.md", "n.md", "m.md", "k.md", ".h.md", "c.md"]

def mixed : Change :=
  ⟨files ["a.md", "b.md", "n.md", "m.md", "k.md"], files ["a.md", "n.md", "m.md", "k.md", "c.md"],
    [move "a.md" ".archive/a.md", move "b.md" "a.md", move ".archive/c.md" "c.md"], []⟩

def mixedNotes : List Note :=
  [note "a.md" "[n](<../n.md>)", note "n.md" "[a](<a.md>) [c](<c.md>)", note "m.md" "[b](b.md)",
    edited "k.md" "" "[b](<b.md>)", unlisted ".archive/c.md" "[a](<../a.md>)",
    unlisted ".h.md" "[b](<b.md>)"]

theorem sat_undo_restores_the_vault_hidden :
    DiskRenameOk insensitive mixed mixedFiles mixedFiles' ∧ (mixedNotes.map (·.path)).Nodup ∧
    (∀ n ∈ mixedNotes, n.path ∈ mixedFiles) ∧
    rewriteVault scan insensitive mixed mixedNotes =
      ⟨[note ".archive/a.md" "[n](<../n.md>)", note "n.md" "[a](<a.md>) [c](<c.md>)",
          note "m.md" "[b](<a.md>)", edited "k.md" "" "[b](<b.md>)", unlisted "c.md" "[a](<../a.md>)",
          unlisted ".h.md" "[b](<b.md>)"],
        [(path "k.md", .contentChanged)], [⟨path "m.md", path "m.md", b "[b](b.md)", b "[b](<a.md>)"⟩],
        [⟨path "n.md", b "a.md", some (path "a.md")⟩, ⟨path "n.md", b "c.md", none⟩]⟩ ∧
    undoSeeing mixed mixedNotes mixedFiles' mixed.after mixed.before id =
      some ⟨mixedFiles, mixedNotes, [], []⟩ := by
  decide +kernel

theorem sat_undo_restores_the_vault_revealed :
    DiskRenameOk insensitive archivesN.reverse (files ["a.md", ".archive/n.md"]) archivesN.before ∧
    path ".archive/n.md" ∈ files ["a.md", ".archive/n.md"] ∧
    path ".archive/n.md" ∉ archivesN.reverse.before ∧ path "n.md" ∈ archivesN.reverse.after ∧
    (rewriteVault scan insensitive archivesN.reverse [note ".archive/n.md" "[a](<a.md>)"]).strays ≠
      [] := by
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

end AnthologyLinks.Examples
