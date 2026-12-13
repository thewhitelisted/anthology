import AnthologyVim.Types

namespace AnthologyVim

structure PendingState where
  count : Option Nat := none
  hasOperator : Bool := false
  prefixKeys : List Key := []
  whichKeyOpen : Bool := false
  deriving Repr, DecidableEq, BEq

def PendingState.isActive (p : PendingState) : Bool :=
  p.count.isSome || p.hasOperator || !p.prefixKeys.isEmpty || p.whichKeyOpen

def PendingState.empty : PendingState := {}

structure ModalState where
  mode : Mode := .normal
  confirmActive : Bool := false
  pending : PendingState := {}
  searchHighlightActive : Bool := false
  undoSessionOpen : Bool := false
  deriving Repr, DecidableEq, BEq

structure EscResult where
  state : ModalState
  effects : List Effect
  consumed : Bool
  deriving Repr, DecidableEq, BEq

structure EscPolicy where
  confirmBeforePending : Bool := true
  pendingKeepsMode : Bool := true
  exitModeClosesSession : Bool := true
  exitModePreservesSearch : Bool := true
  respectClearSearchFlag : Bool := true
  unconsumedWhenIdle : Bool := true
  aliasesMatchEsc : Bool := true
  deriving Repr, DecidableEq, BEq

def EscPolicy.correct : EscPolicy := {}

def isEscKey (p : EscPolicy) (k : Key) : Bool :=
  if k == Key.esc then true
  else if p.aliasesMatchEsc then
    k == Key.ctrlLeftBracket || k == Key.ctrlC
  else
    false

def escRank (cfg : VimConfig) (s : ModalState) : Nat :=
  if s.confirmActive then 4
  else if s.pending.isActive then 3
  else if s.mode != .normal then 2
  else if cfg.clearSearchOnEsc && s.searchHighlightActive then 1
  else 0

def stepEscWith (p : EscPolicy) (cfg : VimConfig) (s : ModalState) (k : Key) : EscResult :=
  if !isEscKey p k then
    { state := s, effects := [], consumed := false }
  else
    let runConfirm : EscResult :=
      let effects := if s.undoSessionOpen then [.buffer .closeUndoSession] else []
      { state := { s with
          mode := .normal
          confirmActive := false
          pending := .empty
          undoSessionOpen := false }
        effects := effects
        consumed := true }
    let runPending : EscResult :=
      let nextMode :=
        if !p.pendingKeepsMode then .normal
        else match s.mode with
          | .operatorPending => .normal
          | m => m
      { state := { s with mode := nextMode, pending := .empty }
        effects := []
        consumed := true }
    if p.confirmBeforePending && s.confirmActive then
      runConfirm
    else if s.pending.isActive then
      runPending
    else if s.confirmActive then
      runConfirm
    else if s.mode != .normal then
      let closeEff :=
        if p.exitModeClosesSession && s.undoSessionOpen then [.buffer .closeUndoSession] else []
      let nextSearch :=
        if p.exitModePreservesSearch then s.searchHighlightActive else false
      let nextSession :=
        if p.exitModeClosesSession then false else s.undoSessionOpen
      { state := { s with
          mode := .normal
          searchHighlightActive := nextSearch
          undoSessionOpen := nextSession }
        effects := closeEff
        consumed := true }
    else if (if p.respectClearSearchFlag then cfg.clearSearchOnEsc else true) && s.searchHighlightActive then
      { state := { s with searchHighlightActive := false }
        effects := []
        consumed := true }
    else
      { state := s
        effects := []
        consumed := !p.unconsumedWhenIdle }

def stepEsc (cfg : VimConfig) (s : ModalState) (k : Key) : EscResult :=
  stepEscWith .correct cfg s k

end AnthologyVim
