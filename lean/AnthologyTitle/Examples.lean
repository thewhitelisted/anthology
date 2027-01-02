import AnthologyTitle.Spec
import AnthologyLinks.Examples

namespace AnthologyTitle.Examples

open AnthologyLinks (Bytes Name Path Volume Note rewriteVault undoNote)
open AnthologyLinks.Examples (b path insensitive sensitive scan)
open AnthologyParse.Model (buildText Tree Tag)

def trimmed (test : UInt8 → Bool) (t : Bytes) : Bytes :=
  ((t.dropWhile test).reverse.dropWhile test).reverse

def clean (typed : Bytes) : Name :=
  trimmed (fun c => c == 32 || c == 46) (typed.filter (fun c => c != 47 && c != 58 && 32 ≤ c))

def situation : Situation where
  before := b "Old"
  typed := b "New"
  current := b "Old"
  folder := [b "Old.md", b "Taken.md"]
  writable := true
  indexReady := true
  movesAreSafe := true
  text := b "# Old\ntext"

def hidden (text name : String) : Option Bytes :=
  (titleHeading insensitive (b text) (b name)).map (fun h => h.name (b text))

def edited (text name stem : String) : Option Bytes :=
  (titleHeading insensitive (b text) (b name)).bind
    (fun h => editHeading insensitive (b text) h (b stem))

#guard hidden "# Itô\ntext" "itô" = some (b "Itô")
#guard hidden "---\ntags: a\n---\n\n  #  Old  ##\ntext" "old" = some (b "Old")
#guard hidden "---\n# Old\n---\n" "Old" = none
#guard hidden "---\n# Old\n" "Old" = none
#guard hidden "# Old plan\n" "Old" = none
#guard hidden "## Old\n" "Old" = none
#guard hidden "text\n# Old\n" "Old" = none
#guard hidden "    # Old\n" "Old" = none
#guard hidden "- # Old\n" "Old" = none
#guard hidden "> # Old\n" "Old" = none
#guard hidden "Old\n===\n" "Old" = none
#guard hidden "#Old\n" "Old" = none
#guard hidden "# **Old**\n" "Old" = none
#guard hidden "# A/B\n" "AB" = none
#guard hidden "#\n" "" = none
#guard hidden "# Old\r\ntext" "Old" = some (b "Old")
#guard hidden "# C#\n" "C#" = some (b "C#")

#guard edited "#  Old ##\r\n# Old\n" "old" "New plan" = some (b "#  New plan ##\r\n# Old\n")
#guard edited "# Old" "Old" "C#" = some (b "# C#")
#guard edited "# Old" "Old" "C #" = none
#guard edited "# Old" "Old" "#" = none
#guard edited "# Old" "Old" "- a" = some (b "# - a")

def outcome (s : Situation) : Decision := decideTitle insensitive clean s

#guard outcome situation = .rename (b "New")
#guard outcome { situation with typed := b "Old" } = .keep
#guard outcome { situation with typed := b "Old", current := b "Moved" } = .keep
#guard outcome { situation with typed := b "Moved", current := b "Moved" } = .keep
#guard outcome { situation with typed := b " Old." } = .keep
#guard outcome { situation with typed := b "a/b" } = .rename (b "ab")
#guard outcome { situation with typed := b "OLD" } = .rename (b "OLD")
#guard outcome { situation with typed := b " / " } = .refuse .empty
#guard outcome { situation with typed := b "taken" } = .refuse .taken
#guard outcome { situation with writable := false } = .refuse .readOnly
#guard outcome { situation with writable := false, typed := b "Old" } = .keep
#guard outcome { situation with indexReady := false } = .refuse .indexing
#guard outcome { situation with movesAreSafe := false } = .refuse .unsafeVolume
#guard outcome { situation with typed := b "C #" } = .refuse .heading
#guard outcome { situation with typed := b "C #", text := b "text" } = .rename (b "C #")

def note (p text : String) : Note := ⟨path p, b text, some (b text), false⟩

def notes : List Note :=
  [note "a/Old.md" "# Old\n[me](<Old.md>)", note "b.md" "[x](<a/Old.md>)"]

def files : List Path := notes.map (·.path)

def texts (ns : List Note) : List (Path × Bytes) := ns.map (fun n => (n.path, n.text))

def renamedTexts : Option (List (Path × Bytes)) :=
  (retitle scan insensitive files notes (path "a") (b "Old") (b "New")).map (fun r => texts r.notes)

def undoneTexts : Option (List (Path × Bytes)) :=
  (retitle scan insensitive files notes (path "a") (b "Old") (b "New")).map (fun r =>
    texts (r.notes.map (undoNote insensitive (titleChange files (path "a") (b "Old") (b "New"))
      r.edits)))

#guard renamedTexts = some
  [(path "a/New.md", b "# New\n[me](<New.md>)"), (path "b.md", b "[x](<a/New.md>)")]
#guard undoneTexts = some (texts notes)

def words (alphabet : List Char) : Nat → List (List Char)
  | 0 => [[]]
  | n + 1 => (words alphabet n).flatMap (fun w => w :: alphabet.map (· :: w))

def parserHeading (text : List Char) : Option Nat :=
  match buildText text with
  | .mk (.heading 1) start _ _ _ :: _ => 
    let gap := ((text.drop start).takeWhile (· == ' ')).length
    if text[start + gap]? == some '#' then some (start + gap) else none
  | _ => none

def readsLikeParser (text : List Char) : Bool :=
  let bytes : Bytes := text.map (fun c => UInt8.ofNat c.toNat)
  match firstHeading bytes, parserHeading text with
  | some h, some start => h.line ≤ start && start < h.start
  | none, none => true
  | none, some start =>
    ((text.drop start).takeWhile (· != '\n')).all (fun c => c == '#' || c == ' ' || c == '\t')
  | some _, none => false

#guard (words ['#', ' ', 'a', '\n', '\t', '>'] 6).all readsLikeParser
#guard ["# a #", "   # a", "    # a", "\t# a", "- # a", "1. # a", "a\n=", "a\n\n# b", "\n \n# b",
  "# a\n=", "```\n# a", "<div>\n# a", "$$\n# a", "---\n# a", "***\n# a", "#\u00a0a"].all
    (fun s => readsLikeParser s.toList)

end AnthologyTitle.Examples
