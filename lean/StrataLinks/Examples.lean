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

def scanFrom (pos : Nat) : Nat → Bytes → List LinkSpan
  | 0, _ => []
  | fuel + 1, 93 :: 40 :: 60 :: rest =>
    match angleEnd rest with
    | some n => ⟨pos + 3, pos + 3 + n, true⟩ :: scanFrom (pos + 4 + n) fuel (rest.drop (n + 1))
    | none => scanFrom (pos + 3) fuel rest
  | fuel + 1, 93 :: 40 :: rest =>
    ⟨pos + 2, pos + 2 + bareLength rest, false⟩ ::
      scanFrom (pos + 2 + bareLength rest) fuel (rest.drop (bareLength rest))
  | fuel + 1, _ :: rest => scanFrom (pos + 1) fuel rest
  | _ + 1, [] => []

def scan : Scan := fun text => scanFrom 0 text.length text

def file (p text : String) : File := ⟨path p, b text⟩

def move (old new : String) : Move := ⟨path old, path new⟩

def files (ps : List String) : List Path := ps.map path

def angle (raw : String) : Dest := ⟨true, b raw⟩

def bare (raw : String) : Dest := ⟨false, b raw⟩

def twice (v : Volume) (c : Change) (f : File) : File :=
  rewriteFile scan v c.reverse (rewriteFile scan v c f)

theorem example_resolve_parent :
    resolve insensitive (files ["Projects/My Note.md", "Daily/Today.md"]) (path "Daily/Today.md")
      (b "../Projects/My Note.md#Plan") = some (path "Projects/My Note.md") := by
  decide +kernel

theorem example_resolve_percent :
    resolve insensitive (files ["My Note.md", "é.md"]) (path "a.md") (b "my%20note.md") =
      some (path "My Note.md") ∧
    resolve insensitive (files ["My Note.md", "é.md"]) (path "a.md") (b "%C3%A9.md") =
      some (path "é.md") := by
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

theorem example_written_targets :
    writeTarget (path "Daily/Today.md") (path "Projects/My Note.md") = b "../Projects/My Note.md" ∧
    writeTarget (path "a.md") (path "x>y.md") = b "x%3Ey.md" ∧
    writeTarget (path "a.md") (path "C# notes.md") = b "C%23 notes.md" ∧
    writeTarget (path "a.md") (path "Plan: 50%.md") = b "Plan%3A 50%25.md" := by
  decide +kernel

theorem example_rename_text :
    rewriteFile scan insensitive (renames (files ["a.md", "n.md"]) [move "a.md" "dir/b c.md"])
      (file "n.md" "see [a.md](<a.md#h> \"a.md\"), [x](a.md), [y](<b.md>) a.md") =
    file "n.md" "see [a.md](<dir/b c.md#h> \"a.md\"), [x](<dir/b c.md>), [y](<b.md>) a.md" := by
  decide +kernel

theorem example_swap :
    let c := renames (files ["a.md", "b.md", "n.md"]) [move "a.md" "b.md", move "b.md" "a.md"]
    rewriteFile scan insensitive c (file "n.md" "[a](<a.md>) [b](<b.md>)") =
      file "n.md" "[a](<b.md>) [b](<a.md>)" ∧
    rewriteFile scan insensitive c (file "a.md" "[me](<a.md>) [b](<b.md>)") =
      file "b.md" "[me](<b.md>) [b](<a.md>)" := by
  decide +kernel

def folderFiles : List Path :=
  files ["Old/a.md", "Old/sub/b.md", "Older/c.md", "n.md"]

theorem example_folder_rename :
    let c := renames folderFiles (folderMoves folderFiles (path "Old") (path "New"))
    c.after = files ["New/a.md", "New/sub/b.md", "Older/c.md", "n.md"] ∧
    rewriteFile scan insensitive c
      (file "Old/a.md" "[b](<sub/b.md>) [c](<../Older/c.md>) [up](<../Old/sub/b.md>)") =
      file "New/a.md" "[b](<sub/b.md>) [c](<../Older/c.md>) [up](<sub/b.md>)" ∧
    rewriteFile scan insensitive c (file "n.md" "[a](<Old/a.md>) [c](<Older/c.md>)") =
      file "n.md" "[a](<New/a.md>) [c](<Older/c.md>)" := by
  decide +kernel

theorem example_out_and_back_is_identity :
    let c := renames (files ["b/x.md", "b/y.md", "a/z.md"]) [move "b/x.md" "a/x.md"]
    rewriteFile scan insensitive c (file "b/x.md" "[y](<y.md>)") =
      file "a/x.md" "[y](<../b/y.md>)" ∧
    twice insensitive c (file "b/x.md" "[y](<y.md>)") = file "b/x.md" "[y](<y.md>)" := by
  decide +kernel

theorem dangling_capture_is_not_restored :
    twice insensitive (renames (files ["a.md", "n.md"]) [move "a.md" "b.md"])
      (file "n.md" "[b](<b.md>)") = file "n.md" "[b](<a.md>)" := by
  decide +kernel

theorem dangling_link_of_moved_note_is_not_restored :
    twice insensitive (renames (files ["p/a.md", "q/x.md"]) [move "p/a.md" "q/a.md"])
      (file "p/a.md" "[x](<x.md>)") = file "p/a.md" "[x](<../q/x.md>)" := by
  decide +kernel

theorem non_minimal_path_is_not_restored :
    twice insensitive (renames (files ["dir/a.md", "dir/n.md"]) [move "dir/a.md" "dir/b.md"])
      (file "dir/n.md" "[a](<../dir/a.md>)") = file "dir/n.md" "[a](<a.md>)" := by
  decide +kernel

theorem bare_fragment_gains_escape :
    rewriteFile scan insensitive (renames (files ["a.md", "n.md"]) [move "a.md" "b.md"])
      (file "n.md" "[a](a.md#x>y)") = file "n.md" "[a](<b.md#x\\>y>)" := by
  decide +kernel

end StrataLinks.Examples
