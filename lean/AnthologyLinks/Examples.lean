import AnthologyLinks.Spec

namespace AnthologyLinks.Examples

def b (s : String) : Bytes := s.toList.flatMap String.utf8EncodeChar

def path (s : String) : Path := segments (b s)

def composeAcute : Bytes → Bytes
  | 101 :: 204 :: 129 :: rest => 195 :: 169 :: composeAcute rest
  | 69 :: 204 :: 129 :: rest => 195 :: 137 :: composeAcute rest
  | x :: rest => x :: composeAcute rest
  | [] => []

def foldCase : Bytes → Bytes
  | 195 :: 137 :: rest => 195 :: 169 :: foldCase rest
  | 195 :: 159 :: rest => 115 :: 115 :: foldCase rest
  | x :: rest => (if 65 ≤ x && x ≤ 90 then x + 32 else x) :: foldCase rest
  | [] => []

def insensitive : Volume := ⟨false, composeAcute, fun n => foldCase (composeAcute n)⟩

def sensitive : Volume := ⟨true, composeAcute, fun n => foldCase (composeAcute n)⟩

def bareLength : Bytes → Nat
  | [] => 0
  | x :: rest => if x == 41 || x ≤ 32 then 0 else bareLength rest + 1

def afterGt : Bytes → Option (Nat × Bytes)
  | [] => none
  | x :: rest => if x == gt then some (1, rest) else (afterGt rest).map (fun r => (r.1 + 1, r.2))

def insertOpener (s : Nat × LinkSpan) : List (Nat × LinkSpan) → List (Nat × LinkSpan)
  | [] => [s]
  | t :: rest => if s.1 ≤ t.1 then s :: t :: rest else t :: insertOpener s rest

def scanFrom (pos : Nat) (openers : List Nat) : Nat → Bytes → List (Nat × LinkSpan)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, 91 :: rest => scanFrom (pos + 1) (pos :: openers) fuel rest
  | fuel + 1, 93 :: 40 :: 60 :: rest =>
    match angleEnd rest with
    | some n => insertOpener (openers.headD pos, ⟨pos + 3, pos + 3 + n, true⟩)
        (scanFrom (pos + 4 + n) openers.tail fuel (rest.drop (n + 1)))
    | none => scanFrom (pos + 3) openers.tail fuel rest
  | fuel + 1, 93 :: 40 :: rest =>
    insertOpener (openers.headD pos, ⟨pos + 2, pos + 2 + bareLength rest, false⟩)
      (scanFrom (pos + 2 + bareLength rest) openers.tail fuel (rest.drop (bareLength rest)))
  | fuel + 1, 60 :: 33 :: x :: rest =>
    match if isAlpha x then afterGt rest else none with
    | some (n, rest') => scanFrom (pos + 3 + n) openers fuel rest'
    | none => scanFrom (pos + 1) openers fuel (33 :: x :: rest)
  | fuel + 1, _ :: rest => scanFrom (pos + 1) openers fuel rest

def scan : Scan := fun text => (scanFrom 0 [] text.length text).map (·.2)

def note (p text : String) : Note := ⟨path p, b text, some (b text), false⟩

def edited (p indexed text : String) : Note := ⟨path p, b text, some (b indexed), false⟩

def unlisted (p text : String) : Note := ⟨path p, b text, none, false⟩

def evicted (p lastKnown : String) : Note := ⟨path p, b lastKnown, some (b lastKnown), true⟩

def neverRead (p : String) : Note := evicted p ""

def move (old new : String) : Move := ⟨path old, path new⟩

def files (ps : List String) : List Path := ps.map path

def angle (raw : String) : Dest := ⟨true, b raw⟩

def bare (raw : String) : Dest := ⟨false, b raw⟩

def change (before : List String) (moves : List (String × String)) : Change :=
  renames (files before) (moves.map (fun m => move m.1 m.2)) []

theorem example_resolve_parent :
    resolve insensitive (files ["Projects/My Note.md", "Daily/Today.md"]) (path "Daily/Today.md")
      (b "../Projects/My Note.md#Plan") = some (path "Projects/My Note.md") := by
  decide +kernel

theorem example_resolve_percent :
    resolve insensitive (files ["My Note.md", "é.md"]) (path "a.md") (b "my%20note.md") =
      some (path "My Note.md") ∧
    resolve insensitive (files ["My Note.md", "é.md"]) (path "a.md") (b "%C3%A9.md") =
      some (path "é.md") ∧
    resolve insensitive (files ["100% done.md"]) (path "a.md") (b "100% done.md") =
      some (path "100% done.md") ∧
    resolve insensitive (files ["a\\b.md"]) (path "a.md") (b "a\\b.md") =
      some (path "a\\b.md") := by
  decide +kernel

theorem example_case_sensitivity :
    resolve insensitive (files ["B.md"]) (path "a.md") (b "b.md") = some (path "B.md") ∧
    resolve sensitive (files ["B.md"]) (path "a.md") (b "b.md") = none := by
  decide +kernel

theorem example_shared_key :
    resolve insensitive (files ["strasse.md", "straße.md"]) (path "a.md") (b "straße.md") =
      some (path "straße.md") ∧
    resolve insensitive (files ["straße.md", "strasse.md"]) (path "a.md") (b "STRASSE.md") =
      some (path "strasse.md") := by
  decide +kernel

theorem example_indexed_set_can_resolve_differently :
    resolve insensitive (files ["straße.md", "strasse.md"]) (path "a.md") (b "straße.md") =
      some (path "straße.md") ∧
    resolve insensitive (files ["strasse.md"]) (path "a.md") (b "straße.md") =
      some (path "strasse.md") := by
  decide +kernel

theorem example_written_targets :
    writeTarget (path "Daily/Today.md") (here (path "Projects/My Note.md")) =
      b "../Projects/My Note.md" ∧
    writeTarget (path "a.md") (here (path "x>y.md")) = b "x%3Ey.md" ∧
    writeTarget (path "a.md") (here (path "C# notes.md")) = b "C%23 notes.md" ∧
    writeTarget (path "a.md") (here (path "Plan: 50%.md")) = b "Plan%3A 50%25.md" ∧
    writeTarget (path "d/a.md") ⟨1, path "Photos/x.png"⟩ = b "../../Photos/x.png" := by
  decide +kernel

theorem example_rename_text :
    plan scan insensitive (change ["a.md", "n.md"] [("a.md", "dir/b c.md")])
      (note "n.md" "see [a.md](<a.md#h> \"a.md\"), [x](a.md), [y](<b.md>) a.md") =
    .rewritten (b "see [a.md](<dir/b c.md#h> \"a.md\"), [x](<dir/b c.md>), [y](<b.md>) a.md") := by
  decide +kernel

theorem example_swap :
    let c := change ["a.md", "b.md", "n.md"] [("a.md", "b.md"), ("b.md", "a.md")]
    plan scan insensitive c (note "n.md" "[a](<a.md>) [b](<b.md>)") =
      .rewritten (b "[a](<b.md>) [b](<a.md>)") ∧
    plan scan insensitive c (note "a.md" "[me](<a.md>) [b](<b.md>)") =
      .rewritten (b "[me](<b.md>) [b](<a.md>)") := by
  decide +kernel

def folderFiles : List Path := files ["Old/a.md", "Old/sub/b.md", "Older/c.md", "n.md"]

theorem example_folder_rename :
    let c := renameFolder folderFiles (path "Old") (path "New")
    c.after = files ["New/a.md", "New/sub/b.md", "Older/c.md", "n.md"] ∧
    c.folders = [move "Old" "New", move "Old/sub" "New/sub"] ∧
    plan scan insensitive c
      (note "Old/a.md" "[b](<sub/b.md>) [c](<../Older/c.md>) [up](<../Old/sub/b.md>)") =
      .rewritten (b "[b](<sub/b.md>) [c](<../Older/c.md>) [up](<sub/b.md>)") ∧
    plan scan insensitive c (note "n.md" "[a](<Old/a.md>) [c](<Older/c.md>)") =
      .rewritten (b "[a](<New/a.md>) [c](<Older/c.md>)") := by
  decide +kernel

theorem example_dangling_link_of_moved_note_keeps_location :
    plan scan insensitive (change ["p/a.md", "q/x.md"] [("p/a.md", "q/a.md")])
      (note "p/a.md" "[x](<x.md>)") = .rewritten (b "[x](<../p/x.md>)") := by
  decide +kernel

theorem example_dangling_link_moves_with_folder :
    plan scan insensitive (renameFolder (files ["p/a.md", "r/n.md"]) (path "p") (path "q"))
      (note "p/a.md" "[x](<x.md>) [y](<../P/sub/y.md>) [n](<../r/z.md>)") =
      .rewritten (b "[x](<x.md>) [y](<sub/y.md>) [n](<../r/z.md>)") := by
  decide +kernel

theorem example_dangling_link_of_unmoved_note_left_alone :
    plan scan insensitive (renameFolder (files ["p/a.md", "n.md"]) (path "p") (path "q"))
      (note "n.md" "[x](<p/x.md>)") = .unchanged := by
  decide +kernel

theorem example_link_outside_vault_keeps_location :
    plan scan insensitive (change ["p/a.md", "x.md"] [("p/a.md", "p/q/a.md")])
      (note "p/a.md" "[x](<../../x.md>)") = .rewritten (b "[x](<../../../x.md>)") := by
  decide +kernel

theorem example_web_address_is_not_a_path :
    plan scan insensitive (change ["p/a.md"] [("p/a.md", "a.md")])
      (note "p/a.md" "[x](www.example.com) [y](WWW.example.com/a#b) [t](TODO)") =
      .rewritten (b "[x](www.example.com) [y](WWW.example.com/a#b) [t](<p/TODO>)") := by
  decide +kernel

theorem example_file_named_like_a_web_address :
    let c := change ["a.md", "n.md", "d/m.md"] [("a.md", "www.site.md")]
    resolve insensitive (files ["www.site.md"]) (path "n.md") (b "www.site.md") = none ∧
    plan scan insensitive c (note "n.md" "[a](<a.md>)") = .rewritten (b "[a](<./www.site.md>)") ∧
    plan scan insensitive c (note "d/m.md" "[a](<../a.md>)") =
      .rewritten (b "[a](<../www.site.md>)") := by
  decide +kernel

theorem example_folder_links_are_never_edited :
    plan scan insensitive (renameFolder (files ["p/a.md", "n.md"]) (path "p") (path "q"))
      (note "p/a.md" ("[f](<../p/>) [g](<../p/#h>) [d](<.>) [u](<..>) [e](\\#x) " ++
        "[s](<..%2Fn.md>) [p](<../p>)")) =
      .rewritten (b ("[f](<../p/>) [g](<../p/#h>) [d](<.>) [u](<..>) [e](\\#x) " ++
        "[s](<..%2Fn.md>) [p](<../q>)")) := by
  decide +kernel

theorem example_notes_outside_the_index_are_left_alone :
    let c := change ["a.md", "p/n.md"] [("a.md", "b.md"), ("p/n.md", ".trash/n.md")]
    let hidden : Change := { c with after := files ["b.md"] }
    rewriteVault scan insensitive c [unlisted "unlisted.md" "[a](<a.md>) [b](<b.md>)"] =
      ⟨[unlisted "unlisted.md" "[a](<a.md>) [b](<b.md>)"], [], [], []⟩ ∧
    rewriteVault scan insensitive hidden [note "p/n.md" "[a](<../a.md>)"] =
      ⟨[note ".trash/n.md" "[a](<../a.md>)"], [], [], []⟩ := by
  decide +kernel

theorem example_attachments :
    let c := change ["d/n.md", "img/a.png", "b.pdf"] [("img/a.png", "img/z.png"), ("d/n.md", "n.md")]
    plan scan insensitive c (note "d/n.md" "![a](<../img/a.png>) [b](<../b.pdf>)") =
      .rewritten (b "![a](<img/z.png>) [b](<b.pdf>)") := by
  decide +kernel

theorem example_linked_image :
    scan (b "[![alt](<img.png>)](<note.md>)") = [⟨21, 28, true⟩, ⟨9, 16, true⟩] ∧
    plan scan insensitive
      (change ["img.png", "note.md", "n.md"] [("img.png", "pic one.png"), ("note.md", "m.md")])
      (note "n.md" "[![alt](<img.png>)](<note.md>)") =
      .rewritten (b "[![alt](<pic one.png>)](<m.md>)") := by
  decide +kernel

theorem example_links_would_change :
    plan scan insensitive (change ["a.md", "n.md"] [("a.md", "b.md")])
      (note "n.md" "note <!IMPORTANT see [a](a.md) now") = .skipped .linksWouldChange := by
  decide +kernel

theorem example_content_changed :
    plan scan insensitive (change ["p/q/a.md", "p/x.md", "p/q/x.md"] [("p/q/a.md", "p/a.md")])
      (edited "p/q/a.md" "[x](<../x.md>)" "[x](<x.md>)") = .skipped .contentChanged := by
  decide +kernel

theorem example_online_only_note_is_skipped :
    let c := change ["a.md", "n.md", "m.md", "k.md", "i.md"] [("a.md", "b.md")]
    rewriteVault scan insensitive c [evicted "n.md" "[a](<a.md>)", evicted "m.md" "[k](<k.md>)",
        neverRead "k.md", { evicted "i.md" "[a](<a.md>)" with indexed := none }] =
      ⟨[evicted "n.md" "[a](<a.md>)", evicted "m.md" "[k](<k.md>)", neverRead "k.md",
          { evicted "i.md" "[a](<a.md>)" with indexed := none }],
        [(path "n.md", .onlineOnly)], [], []⟩ := by
  decide +kernel

theorem example_online_only_note_that_moves :
    rewriteVault scan insensitive (change ["p/a.md", "p/x.md", "q/x.md"] [("p/a.md", "q/a.md")])
      [evicted "p/a.md" "[x](<x.md>)"] =
      ⟨[evicted "q/a.md" "[x](<x.md>)"], [(path "q/a.md", .onlineOnly)], [],
        [⟨path "q/a.md", b "x.md", some (path "p/x.md")⟩]⟩ ∧
    rewriteVault scan insensitive (change ["p/a.md", "p/x.md", "q/x.md"] [("p/a.md", "q/a.md")])
      [neverRead "p/a.md"] = ⟨[neverRead "q/a.md"], [], [], []⟩ := by
  decide +kernel

theorem example_online_only_note_is_reported_although_its_link_still_works :
    let c := renameFolder (files ["p/a.md", "n.md"]) (path "p") (path "P")
    (rewriteVault scan insensitive c [evicted "n.md" "[a](<p/a.md>)"]).skipped =
      [(path "n.md", .onlineOnly)] ∧
    linkTarget scan insensitive c.after (evicted "n.md" "[a](<p/a.md>)") 0 = some (path "P/a.md") := by
  decide +kernel

theorem example_replaced_target_keeps_location :
    let c : Change := ⟨files ["p/a.md", "b.md", "p/n.md"], files ["p/a.md", "n.md"],
      [move "b.md" "p/a.md", move "p/n.md" "n.md"], []⟩
    c.follow (path "p/a.md") = none ∧
    plan scan insensitive c (note "p/n.md" "[a](<a.md>)") = .rewritten (b "[a](<p/a.md>)") := by
  decide +kernel

theorem dangling_capture_is_not_restored :
    (thereAndBack plan scan insensitive (change ["a.md", "n.md"] [("a.md", "b.md")])
      (note "n.md" "[b](<b.md>)")).text = b "[b](<a.md>)" := by
  decide +kernel

theorem non_minimal_path_is_not_restored :
    (thereAndBack plan scan insensitive (change ["dir/a.md", "dir/n.md"] [("dir/a.md", "dir/b.md")])
      (note "dir/n.md" "[a](<../dir/a.md>)")).text = b "[a](<a.md>)" := by
  decide +kernel

theorem dangling_link_into_destination_folder_is_not_restored :
    (thereAndBack plan scan insensitive
      (renameFolder (files ["z/a.md"]) (path "z") (path "q"))
      (note "z/a.md" "[x](<../q/x.md>)")).text = b "[x](<x.md>)" := by
  decide +kernel

def arrivesTogether : Change :=
  renames (files ["p/a.md", "z.md"]) [move "p/a.md" "q/a.md", move "z.md" "q/x.md"] [move "p" "q"]

theorem arrival_at_carried_location_is_not_restored :
    RenameOk insensitive arrivesTogether ∧
    canonicalLink insensitive arrivesTogether.before (path "p/a.md") (angle "x.md") = true ∧
    (thereAndBack plan scan insensitive arrivesTogether (note "p/a.md" "[x](<x.md>)")).text =
      b "[x](<../z.md>)" := by
  decide +kernel

def arrivesAround : Change :=
  renames (files ["p/a.md", "z/b.md"]) [move "p/a.md" "q/a.md", move "z/b.md" "q/sub/b.md"]
    [move "p" "q", move "z" "q/sub"]

theorem folder_arrival_around_carried_location_is_not_restored :
    RenameOk insensitive arrivesAround ∧
    canonicalLink insensitive arrivesAround.before (path "p/a.md") (angle "sub/x.md") = true ∧
    (thereAndBack plan scan insensitive arrivesAround (note "p/a.md" "[x](<sub/x.md>)")).text =
      b "[x](<../z/x.md>)" := by
  decide +kernel

def nestedRename : Change := renameFolder (files ["p/x.md", "n.md"]) (path "p") (path "p/q")

theorem dangling_link_into_nested_destination_is_not_restored :
    plan scan insensitive nestedRename (note "n.md" "[x](<p/q/x.md>)") = .unchanged ∧
    (thereAndBack plan scan insensitive nestedRename (note "n.md" "[x](<p/q/x.md>)")).text =
      b "[x](<p/x.md>)" := by
  decide +kernel

def liftedRename : Change := renameFolder (files ["a/b/b/r.md", "n.md"]) (path "a/b") (path "a")

theorem dangling_link_into_enclosing_destination_is_not_restored :
    plan scan insensitive liftedRename (note "n.md" "[r](<a/b/r.md>)") = .unchanged ∧
    (thereAndBack plan scan insensitive liftedRename (note "n.md" "[r](<a/b/r.md>)")).text =
      b "[r](<a/b/b/r.md>)" := by
  decide +kernel

def emptyNameMove : Change := ⟨[], [], [⟨[[], b "a.md"], path "x/b.md"⟩], []⟩

theorem empty_folder_name_would_lose_the_location :
    rewriteDest insensitive emptyNameMove [[], b "a.md"] (angle "x.md") = angle "..//x.md" ∧
    locate (path "x/b.md") (b "..//x.md") = some (here (path "x.md")) ∧
    pathOk [[], b "a.md"] = false ∧ ¬ WellFormed emptyNameMove := by
  decide +kernel

def undoSeeing (c : Change) (notes : List Note) (files visible visible' : List Path)
    (later : List Note → List Note) : Option Undone :=
  undo scan insensitive c (rewriteVault scan insensitive c notes).edits
    (rewriteVault scan insensitive c notes).strays files visible visible'
    (later (rewriteVault scan insensitive c notes).notes)

def undoAfter (c : Change) (notes : List Note) (files : List Path) (later : List Note → List Note) :
    Option Undone :=
  undoSeeing c notes files files (files.map (undoPath insensitive c)) later

def swapWithSkip : List Note :=
  [edited "n.md" "" "[a](<a.md>)", note "m.md" "[a](a.md) [b](<./b.md>)", note "a.md" "[me](<a.md>)",
    note "b.md" ""]

def swapFiles : Change :=
  change ["a.md", "b.md", "n.md", "m.md"] [("a.md", "b.md"), ("b.md", "a.md")]

theorem example_finder_swap_back_retargets_skipped_note :
    (rewriteVault scan insensitive swapFiles swapWithSkip).skipped = [(path "n.md", .contentChanged)] ∧
    plan scan insensitive swapFiles.reverse (note "n.md" "[a](<a.md>)") =
      .rewritten (b "[a](<b.md>)") := by
  decide +kernel

theorem example_undo_swap_leaves_skipped_note :
    (rewriteVault scan insensitive swapFiles swapWithSkip).strays =
      [⟨path "n.md", b "a.md", some (path "a.md")⟩] ∧
    undoAfter swapFiles swapWithSkip swapFiles.after id =
      some ⟨swapFiles.before, swapWithSkip, [], []⟩ := by
  decide +kernel

theorem example_undo_restores_dangling_capture :
    (rewriteVault scan insensitive (change ["a.md", "n.md"] [("a.md", "b.md")])
      [note "n.md" "[b](<b.md>) [a](a.md)"]).strays = [⟨path "n.md", b "b.md", none⟩] ∧
    undoAfter (change ["a.md", "n.md"] [("a.md", "b.md")]) [note "n.md" "[b](<b.md>) [a](a.md)"]
      (files ["b.md", "n.md"]) id =
      some ⟨files ["a.md", "n.md"], [note "n.md" "[b](<b.md>) [a](a.md)"], [], []⟩ := by
  decide +kernel

def renameA : Change := change ["a.md", "n.md"] [("a.md", "b.md")]

theorem example_undo_after_note_edited :
    undoAfter renameA [note "n.md" "[a](<a.md>)"] renameA.after
      (fun _ => [note "n.md" "[a](<b.md>) more"]) =
      some ⟨renameA.before, [note "n.md" "[a](<b.md>) more"], [(path "n.md", .contentChanged)],
        [path "n.md"]⟩ ∧
    undoAfter renameA [note "n.md" "[a](<a.md>)"] renameA.after (fun _ => [note "n.md" "rewritten"]) =
      some ⟨renameA.before, [note "n.md" "rewritten"], [(path "n.md", .contentChanged)], []⟩ := by
  decide +kernel

theorem example_undo_after_note_deleted :
    undoAfter renameA [note "n.md" "[a](<a.md>)"] (files ["b.md"]) (fun _ => []) =
      some ⟨files ["a.md"], [], [(path "n.md", .noteMissing)], []⟩ := by
  decide +kernel

theorem example_undo_after_note_created :
    undoAfter renameA [note "n.md" "[a](<a.md>)"] (files ["b.md", "n.md", "new.md"])
      (fun ns => ns ++ [note "new.md" "[b](<b.md>)"]) =
      some ⟨files ["a.md", "n.md", "new.md"],
        [note "n.md" "[a](<a.md>)", note "new.md" "[b](<b.md>)"], [], [path "new.md"]⟩ := by
  decide +kernel

theorem example_undo_after_note_evicted :
    undoAfter renameA [note "n.md" "[a](<a.md>)"] renameA.after
      (fun _ => [evicted "n.md" "[a](<b.md>)"]) =
      some ⟨renameA.before, [evicted "n.md" "[a](<b.md>)"], [(path "n.md", .onlineOnly)],
        [path "n.md"]⟩ := by
  decide +kernel

theorem example_undo_redirects_link_added_to_moved_note :
    undoAfter (change ["p/n.md", "p/x.md", "q/x.md"] [("p/n.md", "q/n.md")]) [note "p/n.md" "hello"]
      (files ["q/n.md", "p/x.md", "q/x.md"]) (fun _ => [note "q/n.md" "hello [x](<x.md>)"]) =
      some ⟨files ["p/n.md", "p/x.md", "q/x.md"], [note "p/n.md" "hello [x](<x.md>)"], [],
        [path "p/n.md"]⟩ := by
  decide +kernel

theorem example_undo_redirects_link_of_note_created_in_renamed_folder :
    undoAfter (renameFolder (files ["p/a.md", "t/n.md", "n.md"]) (path "p") (path "t/q")) []
      (files ["t/q/a.md", "t/n.md", "n.md", "t/q/new.md"])
      (fun _ => [note "t/q/new.md" "[n](<../n.md>)"]) =
      some ⟨files ["p/a.md", "t/n.md", "n.md", "p/new.md"], [note "p/new.md" "[n](<../n.md>)"], [],
        [path "p/new.md"]⟩ := by
  decide +kernel

def renameBesideM : Change := change ["a.md", "m.md"] [("a.md", "b.md")]

theorem example_undo_breaks_link_added_to_untouched_note :
    undoAfter renameBesideM [note "m.md" ""] renameBesideM.after
      (fun _ => [note "m.md" "[b](<b.md>)"]) =
      some ⟨renameBesideM.before, [note "m.md" "[b](<b.md>)"], [], [path "m.md"]⟩ ∧
    undoAfter renameBesideM [note "m.md" ""] renameBesideM.after
      (fun _ => [unlisted "m.md" "[b](<b.md>)"]) =
      some ⟨renameBesideM.before, [unlisted "m.md" "[b](<b.md>)"], [], []⟩ := by
  decide +kernel

theorem example_undo_counts_copies_of_a_captured_link :
    undoAfter renameBesideM [note "m.md" "[b](<b.md>)"] renameBesideM.after
      (fun _ => [note "m.md" "[b](<b.md>) more"]) =
      some ⟨renameBesideM.before, [note "m.md" "[b](<b.md>) more"], [], []⟩ ∧
    undoAfter renameBesideM [note "m.md" "[b](<b.md>)"] renameBesideM.after
      (fun _ => [note "m.md" "[b](<b.md>) [again](<b.md>)"]) =
      some ⟨renameBesideM.before, [note "m.md" "[b](<b.md>) [again](<b.md>)"], [],
        [path "m.md"]⟩ ∧
    undoAfter renameBesideM [note "m.md" "[b](<b.md>)"] renameBesideM.after
      (fun _ => [note "m.md" "[again](<b.md>)"]) =
      some ⟨renameBesideM.before, [note "m.md" "[again](<b.md>)"], [], []⟩ := by
  decide +kernel

theorem example_undo_takes_away_file_created_for_a_dangling_link :
    undoAfter (renameFolder (files ["p/a.md", "n.md"]) (path "p") (path "q"))
      [note "n.md" "[x](<q/x.md>)"] (files ["q/a.md", "n.md", "q/x.md"]) id =
      some ⟨files ["p/a.md", "n.md", "p/x.md"], [note "n.md" "[x](<q/x.md>)"], [],
        [path "n.md"]⟩ := by
  decide +kernel

theorem example_undo_after_captured_note_is_downloaded :
    undoAfter renameBesideM [evicted "m.md" "[b](<b.md>)"] renameBesideM.after
      (fun _ => [note "m.md" "[b](<b.md>)"]) =
      some ⟨renameBesideM.before, [note "m.md" "[b](<b.md>)"], [], []⟩ ∧
    undoAfter renameBesideM [neverRead "m.md"] renameBesideM.after
      (fun _ => [note "m.md" "[b](<b.md>)"]) =
      some ⟨renameBesideM.before, [note "m.md" "[b](<b.md>)"], [], [path "m.md"]⟩ := by
  decide +kernel

def draftFiles : List Path := files ["p/n.md", "p/drafts/d.md"]

def draftsTurnVisible : Change :=
  { renameFolder draftFiles (path "p") (path "q") with before := files ["p/n.md"] }

theorem example_undo_breaks_link_to_file_that_turns_hidden_again :
    draftsTurnVisible.after = files ["q/n.md", "q/drafts/d.md"] ∧
    undoSeeing draftsTurnVisible [note "p/n.md" "hi"] draftsTurnVisible.after draftsTurnVisible.after
      draftsTurnVisible.before (fun _ => [note "q/n.md" "hi [d](<drafts/d.md>)"]) =
      some ⟨draftFiles, [note "p/n.md" "hi [d](<drafts/d.md>)"], [], [path "p/n.md"]⟩ := by
  decide +kernel

def archivedFiles : List Path := files [".archive/a.md", "a.md", "n.md"]

def archivesA : Change :=
  { change ["a.md", "b.md", "n.md"] [("a.md", ".archive/a.md"), ("b.md", "a.md")] with
    after := files ["a.md", "n.md"] }

theorem example_undo_brings_back_hidden_file_without_a_report :
    (rewriteVault scan insensitive archivesA [note "n.md" "[a](<a.md>)"]).strays =
      [⟨path "n.md", b "a.md", some (path "a.md")⟩] ∧
    undoSeeing archivesA [note "n.md" "[a](<a.md>)"] archivedFiles archivesA.after archivesA.before
      id = some ⟨archivesA.before, [note "n.md" "[a](<a.md>)"], [], []⟩ := by
  decide +kernel

def archivesNote : Change :=
  { change ["p/s/n.md", "p/r.md", "r.md"] [("p/s/n.md", ".archive/n.md")] with
    after := files ["p/r.md", "r.md"] }

theorem example_undo_says_nothing_about_note_that_was_hidden :
    linkTarget scan insensitive archivesNote.after (note ".archive/n.md" "[r](<../r.md>)") 0 =
      some (path "r.md") ∧
    undoSeeing archivesNote [note "p/s/n.md" "[r](<../r.md>)"]
      (files [".archive/n.md", "p/r.md", "r.md"]) archivesNote.after archivesNote.before id =
      some ⟨archivesNote.before, [note "p/s/n.md" "[r](<../r.md>)"], [], []⟩ := by
  decide +kernel

def archivesN : Change :=
  { change ["a.md", "n.md"] [("n.md", ".archive/n.md")] with after := files ["a.md"] }

theorem example_note_back_from_hidden_folder_is_unchanged :
    rewriteVault scan insensitive archivesN [note "n.md" "[a](<a.md>)"] =
      ⟨[note ".archive/n.md" "[a](<a.md>)"], [], [], []⟩ ∧
    rewriteVault scan insensitive archivesN.reverse [note ".archive/n.md" "[a](<a.md>)"] =
      ⟨[note "n.md" "[a](<a.md>)"], [], [], [⟨path "n.md", b "a.md", none⟩]⟩ ∧
    rewriteVault scan insensitive archivesN.reverse [evicted ".archive/n.md" "[a](<a.md>)"] =
      ⟨[evicted "n.md" "[a](<a.md>)"], [], [], [⟨path "n.md", b "a.md", none⟩]⟩ := by
  decide +kernel

theorem example_note_back_from_hidden_folder_reaches_the_same_file :
    rewriteVault scan insensitive archivesNote [note "p/s/n.md" "[r](<../r.md>)"] =
      ⟨[note ".archive/n.md" "[r](<../r.md>)"], [], [], []⟩ ∧
    rewriteVault scan insensitive archivesNote.reverse [note ".archive/n.md" "[r](<../r.md>)"] =
      ⟨[note "p/s/n.md" "[r](<../r.md>)"], [], [],
        [⟨path "p/s/n.md", b "../r.md", some (path "r.md")⟩]⟩ ∧
    linkTarget scan insensitive archivesNote.before (note "p/s/n.md" "[r](<../r.md>)") 0 =
      some (path "p/r.md") := by
  decide +kernel

theorem example_undo_of_rename_that_reveals_a_note :
    undoSeeing archivesN.reverse [note ".archive/n.md" "[a](<a.md>)"] archivesN.before archivesN.before
      archivesN.after id =
      some ⟨files ["a.md", ".archive/n.md"], [note ".archive/n.md" "[a](<a.md>)"], [], []⟩ ∧
    undoSeeing archivesNote.reverse [note ".archive/n.md" "[r](<../r.md>)"] archivesNote.before
      archivesNote.before archivesNote.after id =
      some ⟨files [".archive/n.md", "p/r.md", "r.md"], [note ".archive/n.md" "[r](<../r.md>)"], [],
        []⟩ := by
  decide +kernel

theorem example_undo_takes_new_files_along_with_folder :
    undoAfter (renameFolder (files ["p/a.md", "n.md"]) (path "p") (path "q")) []
      (files ["q/a.md", "n.md", "q/new.md"]) id =
      some ⟨files ["p/a.md", "n.md", "p/new.md"], [], [], []⟩ := by
  decide +kernel

theorem example_undo_refused_when_old_path_is_taken :
    undoAfter renameA [note "n.md" "[a](<a.md>)"] (files ["b.md", "n.md", "A.md"]) id = none ∧
    undoAfter (change ["x/a.md"] [("x/a.md", "a.md")]) [] (files ["a.md", "x"]) id = none := by
  decide +kernel

theorem example_undo_refused_when_hidden_file_shares_a_key :
    let c := change ["strasse.md", "straße.md"] [("strasse.md", ".archive/strasse.md")]
    let hidden : Change := { c with after := files ["straße.md"] }
    undoSeeing c [] c.after c.after c.before id = some ⟨c.before, [], [], []⟩ ∧
    undoSeeing hidden [] c.after hidden.after c.before id = none := by
  decide +kernel

theorem bare_fragment_gains_escape :
    plan scan insensitive (change ["a.md", "n.md"] [("a.md", "b.md")])
      (note "n.md" "[a](a.md#x>y)") = .rewritten (b "[a](<b.md#x\\>y>)") := by
  decide +kernel

end AnthologyLinks.Examples
