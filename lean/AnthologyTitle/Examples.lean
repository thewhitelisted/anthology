import AnthologyTitle.Spec
import AnthologyLinks.Examples

namespace AnthologyTitle.Examples

open AnthologyLinks (Bytes Name Path Volume Note Result)
open AnthologyLinks.Examples (b path insensitive sensitive scan)
open AnthologyParse.Model (buildText Tree Tag)

def clean (typed : Bytes) : Name := cleanTitle (List.take longestStem) typed

def cleaned (typed : String) : String :=
  String.ofList ((clean (b typed)).map (fun c => Char.ofNat c.toNat))

#guard ["New plan", " .Old. ", "a/b\\c:d", "Plan.MD", "Plan .md", ".md", "a.md.md", "C#", "\tA\nB"].map
    cleaned = ["New plan", "Old", "abcd", "Plan", "Plan", "md", "a.md", "C#", "AB"]
#guard ["", "  ", " / ", "..", "\\:", ". .md ."].map cleaned = ["", "", "", "", "", "md"]
#guard clean (b "é") = b "é"
#guard (clean (List.replicate 300 97)).length = 252

def request : Request where
  before := b "Old"
  typed := b "New"
  current := b "Old"
  writable := true
  indexReady := true
  movesAreSafe := true

def situation : Situation :=
  { request with folder := [b "Old.md", b "Taken.md"], text := b "# Old\ntext" }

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
#guard titleHeading insensitive (bom ++ b "# Old") (b "Old") = none
#guard (titleHeading insensitive (afterBom (bom ++ b "# Old")) (b "Old")).isSome
#guard fileBytes (bom ++ b "# Old") (b "# New") = bom ++ b "# New"

#guard edited "#  Old ##\r\n# Old\n" "old" "New plan" = some (b "#  New plan ##\r\n# Old\n")
#guard edited "# Old" "Old" "C#" = some (b "# C#")
#guard edited "# Old" "Old" "C #" = none
#guard edited "# Old" "Old" "#" = none
#guard edited "# Old" "Old" "##" = none
#guard edited "# Old ##" "Old" "C #" = some (b "# C # ##")
#guard edited "# Old" "Old" "- a" = some (b "# - a")

def outcome (s : Situation) : Decision := decideTitle insensitive clean s

#guard outcome situation = .rename (b "New")
#guard outcome { situation with typed := b "Old" } = .keep
#guard outcome { situation with typed := b "Old", current := b "Moved" } = .keep
#guard outcome { situation with typed := b "Moved", current := b "Moved" } = .keep
#guard outcome { situation with typed := b " Old." } = .keep
#guard outcome { situation with typed := b "a/b" } = .rename (b "ab")
#guard outcome { situation with typed := b "OLD" } = .rename (b "OLD")
#guard outcome { situation with typed := b "a\\b" } = .rename (b "ab")
#guard outcome { situation with typed := b "C#" } = .rename (b "C#")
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

def source : Path := path "a/Old.md"
def target : Path := path "a/New.md"

def renamed : Option Result := retitle scan insensitive files notes source target (b "Old") (b "New")

def renamedTexts : Option (List (Path × Bytes)) := renamed.map (fun r => texts r.notes)

def undone (change : Note → Note) : Option (List (Path × Bytes) × List Path) :=
  renamed.bind (fun r =>
    let after := r.notes.map change
    let now := after.map (·.path)
    (undoRetitle scan insensitive files source target (b "Old") (b "New") r.edits r.strays now now
      files after).map (fun u => (texts u.notes, u.skipped.map (·.1))))

def typing (more : String) (n : Note) : Note :=
  if n.path == target then { n with text := n.text ++ b more, indexed := some (n.text ++ b more) }
  else n

def saying (text : String) (n : Note) : Note :=
  if n.path == target then { n with text := b text, indexed := some (b text) } else n

#guard renamedTexts = some
  [(target, b "# New\n[me](<New.md>)"), (path "b.md", b "[x](<a/New.md>)")]
#guard undone id = some (texts notes, [])
#guard undone (typing " x") = some
  ([(source, b "# Old\n[me](<New.md>) x"), (path "b.md", b "[x](<a/Old.md>)")], [source])
#guard undone (saying "\n #  new ##\nx") = some
  ([(source, b "\n #  Old ##\nx"), (path "b.md", b "[x](<a/Old.md>)")], [source])
#guard undone (saying "# Newer\nx") = some
  ([(source, b "# Newer\nx"), (path "b.md", b "[x](<a/Old.md>)")], [source])

def plainNotes : List Note := [note "a/Old.md" "# Old\ntext"]

#guard ((retitle scan insensitive [source] plainNotes source target (b "Old") (b "New")).bind (fun r =>
    let after := r.notes.map (typing " x")
    (undoRetitle scan insensitive [source] source target (b "Old") (b "New") r.edits r.strays
      [target] [target] [source] after).map (fun u => (texts u.notes, u.skipped)))) =
  some ([(source, b "# Old\ntext x")], [])

#guard (retitle scan insensitive files notes source (path "New.md") (b "Old") (b "New")).map
    (fun r => texts r.notes) =
  some [(path "New.md", b "# New\n[me](<New.md>)"), (path "b.md", b "[x](<New.md>)")]

def committed (t : Trigger) (disk : Disk) (q : Request) : Option (List (Path × Bytes)) × Field :=
  let c := commit scan insensitive clean t disk q files notes (path "a")
  (c.written.map (fun r => texts r.notes), c.field)

#guard committed .confirm .moved request = (renamedTexts, ⟨b "New", false, none⟩)
#guard committed .confirm .stopped request = (none, ⟨b "New", true, some .failed⟩)
#guard committed .leave .stopped request = (none, ⟨b "Old", false, some .failed⟩)
#guard committed .leave .moved { request with indexReady := false } =
  (none, ⟨b "New", false, some .indexing⟩)
#guard committed .leave .moved { request with typed := b "Old" } = (none, ⟨b "Old", false, none⟩)
#guard committed .confirm .moved { request with before := b "No", current := b "No" } =
  (none, ⟨b "New", true, some .failed⟩)
#guard (commit scan insensitive clean .confirm .moved request (path "a/new.md" :: files)
  (note "a/new.md" "" :: notes) (path "a")).field.message = some .taken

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
