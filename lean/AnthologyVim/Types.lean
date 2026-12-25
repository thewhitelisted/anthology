namespace AnthologyVim

inductive VisualKind where
  | char
  | line
  | block (toLineEnd : Bool)
  deriving Repr, DecidableEq, BEq

inductive SelectionKind where
  | exclusive
  | visual (kind : VisualKind)
  deriving Repr, DecidableEq, BEq

structure Selection where
  anchor : Nat
  head : Nat
  kind : SelectionKind
  deriving Repr, DecidableEq, BEq

def Selection.caret (at_ : Nat) : Selection :=
  { anchor := at_, head := at_, kind := .exclusive }

structure ByteRange where
  start : Nat
  end_ : Nat
  deriving Repr, DecidableEq, BEq

inductive Mode where
  | normal
  | insert
  | visual (kind : VisualKind)
  | operatorPending
  | replace
  | search
  | commandLine
  deriving Repr, DecidableEq, BEq

inductive MapMode where
  | normal
  | insert
  | visual
  | operatorPending
  deriving Repr, DecidableEq, BEq

def Mode.mapMode : Mode → Option MapMode
  | .normal => some .normal
  | .insert => some .insert
  | .replace => some .insert
  | .visual _ => some .visual
  | .operatorPending => some .operatorPending
  | .search => none
  | .commandLine => none

inductive KeyCode where
  | char (c : Char)
  | esc
  | enter
  | tab
  | backspace
  deriving Repr, DecidableEq, BEq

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

inductive BufferEffect where
  | replace (edits : List (ByteRange × Nat))
  | openUndoSession
  | closeUndoSession
  | undo
  | redo
  deriving Repr, DecidableEq, BEq

inductive Effect where
  | buffer (eff : BufferEffect)
  | select (sel : Selection)
  | statusNotice
  deriving Repr, DecidableEq, BEq

def Effect.isBuffer : Effect → Bool
  | .buffer _ => true
  | _ => false

structure VimConfig where
  clearSearchOnEsc : Bool := false
  deriving Repr, DecidableEq, BEq

inductive ObjectKind where
  | math
  | link
  | fencedCode
  | section
  | openTask
  deriving Repr, DecidableEq, BEq

inductive ObjectScope where
  | inner
  | around
  deriving Repr, DecidableEq, BEq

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
