import AnthologyVim.Types

namespace AnthologyVim

inductive SessionError where
  | alreadyOpen
  | notOpen
  deriving Repr, DecidableEq, BEq

structure UndoBuffer where
  text : List Nat
  undoStack : List (List Nat) := []
  redoStack : List (List Nat) := []
  sessionStart : Option (List Nat) := none
  deriving Repr, DecidableEq, BEq

def UndoBuffer.isSessionOpen (b : UndoBuffer) : Bool :=
  b.sessionStart.isSome

structure EditPolicy where
  enforceReadOnly : Bool := true
  openSessionOnEnter : Bool := true
  closeSessionOnExit : Bool := true
  yankPreservesLastChange : Bool := true
  dotPreservesLastChange : Bool := true
  dotClosesSession : Bool := true
  emptySessionPreservesRedo : Bool := true
  deriving Repr, DecidableEq, BEq

def EditPolicy.correct : EditPolicy := {}

def UndoBuffer.openSession (b : UndoBuffer) : Except SessionError UndoBuffer :=
  if b.sessionStart.isSome then
    .error .alreadyOpen
  else
    .ok { b with sessionStart := some b.text }

def UndoBuffer.closeSessionWith (p : EditPolicy) (b : UndoBuffer) : Except SessionError UndoBuffer :=
  match b.sessionStart with
  | none => .error .notOpen
  | some orig =>
    if p.emptySessionPreservesRedo && b.text == orig then
      .ok { b with sessionStart := none }
    else
      .ok { b with
        undoStack := orig :: b.undoStack
        redoStack := []
        sessionStart := none }

def UndoBuffer.closeSession (b : UndoBuffer) : Except SessionError UndoBuffer :=
  b.closeSessionWith .correct

def UndoBuffer.applyMutation (b : UndoBuffer) (newText : List Nat) : UndoBuffer :=
  if b.sessionStart.isSome then
    { b with text := newText }
  else if newText == b.text then
    b
  else
    { b with
      text := newText
      undoStack := b.text :: b.undoStack
      redoStack := [] }

def UndoBuffer.undo (b : UndoBuffer) : UndoBuffer :=
  match b.sessionStart with
  | none =>
    match b.undoStack with
    | [] => b
    | prev :: rest =>
      { b with
        text := prev
        undoStack := rest
        redoStack := b.text :: b.redoStack }
  | some orig =>
    let committed :=
      if b.text == orig then
        { b with sessionStart := none }
      else
        { b with
          undoStack := orig :: b.undoStack
          redoStack := []
          sessionStart := none }
    match committed.undoStack with
    | [] => { committed with sessionStart := some committed.text }
    | prev :: rest =>
      { text := prev
        undoStack := rest
        redoStack := committed.text :: committed.redoStack
        sessionStart := some prev }

inductive RecordedChange where
  | insertText (bytes : List Nat)
  | deleteCount (n : Nat)
  | taskToggle
  deriving Repr, DecidableEq, BEq

inductive NonMutatingOp where
  | yank
  | motion
  | search
  | navigate
  deriving Repr, DecidableEq, BEq

inductive EditBufferEff where
  | openSession
  | closeSession
  | appendBytes (bytes : List Nat)
  | dropBytes (n : Nat)
  | toggleTaskByte
  deriving Repr, DecidableEq, BEq

def applyEditEffWith (p : EditPolicy) (b : UndoBuffer) :
    EditBufferEff → Except SessionError UndoBuffer
  | .openSession => b.openSession
  | .closeSession => b.closeSessionWith p
  | .appendBytes bs => .ok (b.applyMutation (b.text ++ bs))
  | .dropBytes n => .ok (b.applyMutation (b.text.take (b.text.length - n)))
  | .toggleTaskByte => .ok (b.applyMutation (b.text ++ [120]))

def applyEditEffsWith (p : EditPolicy) (b : UndoBuffer) :
    List EditBufferEff → Except SessionError UndoBuffer
  | [] => .ok b
  | e :: rest =>
    match applyEditEffWith p b e with
    | .error err => .error err
    | .ok b' => applyEditEffsWith p b' rest

inductive EditAction where
  | enterInsert
  | typeBytes (bytes : List Nat)
  | commitPickerBytes (bytes : List Nat)
  | exitInsert
  | deleteOp (n : Nat)
  | taskToggleOp
  | nonMutating (op : NonMutatingOp)
  | dotRepeat
  deriving Repr, DecidableEq, BEq

structure EditEngine where
  mode : Mode := .normal
  undoSessionOpen : Bool := false
  insertBuffer : List Nat := []
  insertMutated : Bool := false
  lastChange : Option RecordedChange := none
  deriving Repr, DecidableEq, BEq

structure EditStepResult where
  engine : EditEngine
  effects : List EditBufferEff
  deriving Repr, DecidableEq, BEq

def stepEditWith (p : EditPolicy) (readOnly : Bool) (eng : EditEngine) (act : EditAction) :
    EditStepResult :=
  match act with
  | .nonMutating _ =>
    let nextLast := if p.yankPreservesLastChange then eng.lastChange else none
    { engine := { eng with lastChange := nextLast }, effects := [] }
  | .enterInsert =>
    if p.enforceReadOnly && readOnly then
      { engine := eng, effects := [] }
    else if eng.mode != .normal then
      { engine := eng, effects := [] }
    else if eng.undoSessionOpen then
      { engine := { eng with mode := .insert, insertBuffer := [], insertMutated := false }
        effects := [] }
    else if p.openSessionOnEnter then
      { engine := { eng with
          mode := .insert
          undoSessionOpen := true
          insertBuffer := []
          insertMutated := false }
        effects := [.openSession] }
    else
      { engine := { eng with
          mode := .insert
          undoSessionOpen := false
          insertBuffer := []
          insertMutated := false }
        effects := [] }
  | .typeBytes bs | .commitPickerBytes bs =>
    if p.enforceReadOnly && readOnly then
      { engine := eng, effects := [] }
    else if eng.mode != .insert then
      { engine := eng, effects := [] }
    else if bs.isEmpty then
      { engine := eng, effects := [] }
    else
      { engine := { eng with
          insertBuffer := eng.insertBuffer ++ bs
          insertMutated := true }
        effects := [.appendBytes bs] }
  | .exitInsert =>
    if eng.mode != .insert then
      { engine := eng, effects := [] }
    else
      let nextLast :=
        if eng.insertMutated then some (.insertText eng.insertBuffer) else eng.lastChange
      if p.closeSessionOnExit && eng.undoSessionOpen then
        { engine := { eng with
            mode := .normal
            undoSessionOpen := false
            insertBuffer := []
            insertMutated := false
            lastChange := nextLast }
          effects := [.closeSession] }
      else
        { engine := { eng with
            mode := .normal
            insertBuffer := []
            insertMutated := false
            lastChange := nextLast }
          effects := [] }
  | .deleteOp n =>
    if p.enforceReadOnly && readOnly then
      { engine := eng, effects := [] }
    else if eng.mode != .normal then
      { engine := eng, effects := [] }
    else
      { engine := { eng with lastChange := some (.deleteCount n) }
        effects := [.dropBytes n] }
  | .taskToggleOp =>
    if p.enforceReadOnly && readOnly then
      { engine := eng, effects := [] }
    else if eng.mode != .normal then
      { engine := eng, effects := [] }
    else
      { engine := { eng with lastChange := some .taskToggle }
        effects := [.toggleTaskByte] }
  | .dotRepeat =>
    if p.enforceReadOnly && readOnly then
      { engine := eng, effects := [] }
    else if eng.mode != .normal then
      { engine := eng, effects := [] }
    else
      match eng.lastChange with
      | none => { engine := eng, effects := [] }
      | some ch =>
        let effs :=
          match ch with
          | .insertText bs =>
            if p.dotClosesSession then
              [.openSession, .appendBytes bs, .closeSession]
            else
              [.openSession, .appendBytes bs]
          | .deleteCount n => [.dropBytes n]
          | .taskToggle => [.toggleTaskByte]
        let nextOpen := if !p.dotClosesSession && match ch with | .insertText _ => true | _ => false
          then true else eng.undoSessionOpen
        let nextLast := if p.dotPreservesLastChange then eng.lastChange else none
        { engine := { eng with undoSessionOpen := nextOpen, lastChange := nextLast }
          effects := effs }

def stepEdit (readOnly : Bool) (eng : EditEngine) (act : EditAction) : EditStepResult :=
  stepEditWith .correct readOnly eng act

def runEditActionsWith (p : EditPolicy) (readOnly : Bool) (eng : EditEngine) :
    List EditAction → EditStepResult
  | [] => { engine := eng, effects := [] }
  | act :: rest =>
    let r1 := stepEditWith p readOnly eng act
    let r2 := runEditActionsWith p readOnly r1.engine rest
    { engine := r2.engine, effects := r1.effects ++ r2.effects }

end AnthologyVim
