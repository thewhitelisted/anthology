namespace AnthologyVim

/-- Visual selection flavors matching `anthology_text::VisualKind` (Gate 0 C2). -/
inductive VisualKind where
  | char
  | line
  | block (toLineEnd : Bool)
  deriving Repr, DecidableEq, BEq

/-- Selection kinds matching `anthology_text::SelectionKind` (Gate 0 C2). -/
inductive SelectionKind where
  | exclusive
  | visual (kind : VisualKind)
  deriving Repr, DecidableEq, BEq

/-- Cursor / selection state matching `anthology_text::Selection` (Gate 0 C2). -/
structure Selection where
  anchor : Nat
  head : Nat
  kind : SelectionKind
  deriving Repr, DecidableEq, BEq

def Selection.caret (at_ : Nat) : Selection :=
  { anchor := at_, head := at_, kind := .exclusive }

/-- Half-open byte range `[start, end_)`. -/
structure ByteRange where
  start : Nat
  end_ : Nat
  deriving Repr, DecidableEq, BEq

/-- Vim modes matching `anthology_vim::Mode` (Gate 0 C6). -/
inductive Mode where
  | normal
  | insert
  | visual (kind : VisualKind)
  | operatorPending
  | replace
  | search
  | commandLine
  deriving Repr, DecidableEq, BEq

/-- Keymap table namespaces matching `anthology_vim::MapMode` (Gate 0 C6). -/
inductive MapMode where
  | normal
  | insert
  | visual
  | operatorPending
  deriving Repr, DecidableEq, BEq

/-- Mode-to-keymap table mapping (`crates/anthology-vim/src/mode.rs`). -/
def Mode.mapMode : Mode → Option MapMode
  | .normal => some .normal
  | .insert => some .insert
  | .replace => some .insert
  | .visual _ => some .visual
  | .operatorPending => some .operatorPending
  | .search => none
  | .commandLine => none

/-- Key codes (subset relevant to modal state & Esc aliases; Gate 0 C6). -/
inductive KeyCode where
  | char (c : Char)
  | esc
  | enter
  | tab
  | backspace
  deriving Repr, DecidableEq, BEq

/-- Key modifiers (no Cmd modifier; macOS Cmd chords never reach Vim, Gate 0 C6). -/
structure Modifiers where
  ctrl : Bool := false
  alt : Bool := false
  shift : Bool := false
  deriving Repr, DecidableEq, BEq

structure Key where
  code : KeyCode
  modifiers : Modifiers := {}
  deriving Repr, DecidableEq, BEq

def Key.esc : Key := { code := .esc }
def Key.ctrlLeftBracket : Key := { code := .char '[', modifiers := { ctrl := true } }
def Key.ctrlC : Key := { code := .char 'c', modifiers := { ctrl := true } }

/-- Buffer-level effects emitted by Vim matching `anthology_vim::BufferEffect` (Gate 0 C6). -/
inductive BufferEffect where
  | replace (edits : List (ByteRange × Nat))
  | openUndoSession
  | closeUndoSession
  | undo
  | redo
  deriving Repr, DecidableEq, BEq

/-- Top-level effects emitted by Vim (Gate 0 C6). -/
inductive Effect where
  | buffer (eff : BufferEffect)
  | select (sel : Selection)
  | statusNotice
  deriving Repr, DecidableEq, BEq

def Effect.isBuffer : Effect → Bool
  | .buffer _ => true
  | _ => false

/-- Vim configuration options relevant to the Stage 1 invariants (`SPEC.md:339`). -/
structure VimConfig where
  clearSearchOnEsc : Bool := false
  deriving Repr, DecidableEq, BEq

/-- Syntax text-object kinds matching `anthology_parse::ObjectKind` (Gate 0 C4). -/
inductive ObjectKind where
  | math
  | link
  | fencedCode
  | section
  | openTask
  deriving Repr, DecidableEq, BEq

/-- Whether a text-object request is inner (`i…`) or around (`a…`). -/
inductive ObjectScope where
  | inner
  | around
  deriving Repr, DecidableEq, BEq

/-- A parsed text object matching `anthology_parse::TextObject` (Gate 0 C4). -/
structure TextObject where
  kind : ObjectKind
  outer : ByteRange
  inner : ByteRange
  deriving Repr, DecidableEq, BEq

def TextObject.contains (obj : TextObject) (offset : Nat) : Bool :=
  decide (obj.outer.start ≤ offset ∧ offset < obj.outer.end_)

def TextObject.outerLen (obj : TextObject) : Nat :=
  obj.outer.end_ - obj.outer.start

end AnthologyVim
