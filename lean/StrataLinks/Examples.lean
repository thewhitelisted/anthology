import StrataLinks.Spec

namespace StrataLinks.Examples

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

def note (p text : String) : Note := ⟨path p, b text, some (b text)⟩

def edited (p indexed text : String) : Note := ⟨path p, b text, some (b indexed)⟩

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

theorem example_scheme_less_url_is_moved_like_a_path :
    plan scan insensitive (change ["p/a.md"] [("p/a.md", "a.md")])
      (note "p/a.md" "[x](www.example.com) [t](TODO)") =
      .rewritten (b "[x](<p/www.example.com>) [t](<p/TODO>)") := by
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

def skippedMove : Change := change ["p/a.md", "p/x.md", "q/x.md"] [("p/a.md", "q/a.md")]

def skippedNote : Note := edited "p/a.md" "" "[x](<x.md>)"

theorem skipped_moved_note_is_not_restored :
    plan scan insensitive skippedMove skippedNote = .skipped .contentChanged ∧
    plan scan insensitive skippedMove.reverse ⟨path "q/a.md", b "[x](<x.md>)", some (b "[x](<x.md>)")⟩ =
      .rewritten (b "[x](<../q/x.md>)") := by
  decide +kernel

theorem bare_fragment_gains_escape :
    plan scan insensitive (change ["a.md", "n.md"] [("a.md", "b.md")])
      (note "n.md" "[a](a.md#x>y)") = .rewritten (b "[a](<b.md#x\\>y>)") := by
  decide +kernel

end StrataLinks.Examples
