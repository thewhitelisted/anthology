import AnthologyVim.Types

namespace AnthologyVim

/-- Pending multi-key state (count, operator, key prefix, which-key strip). -/
structure PendingState where
  count : Option Nat := none
  hasOperator : Bool := false
  prefixKeys : List Key := []
  whichKeyOpen : Bool := false
  deriving Repr, DecidableEq, BEq

def PendingState.isActive (p : PendingState) : Bool :=
  p.count.isSome || p.hasOperator || !p.prefixKeys.isEmpty || p.whichKeyOpen

def PendingState.empty : PendingState := {}

/-- Modal state relevant to the Vim-owned `Esc` priority stack (`SPEC.md:290`, Gate 0 C6). -/
structure ModalState where
  mode : Mode := .normal
  confirmActive : Bool := false
  pending : PendingState := {}
  searchHighlightActive : Bool := false
  undoSessionOpen : Bool := false
  deriving Repr, DecidableEq, BEq

/-- Result of handling an `Esc` key (or alias) inside `anthology-vim`.
    `consumed = false` signals to the app that no Vim-owned level applied,
    allowing the app to run level 7 (**Back to current** in previous-version preview). -/
structure EscResult where
  state : ModalState
  effects : List Effect
  consumed : Bool
  deriving Repr, DecidableEq, BEq

/-- Policy switches for constructing wrong models that violate individual `Esc` laws. -/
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

/-- `Esc`, `Ctrl-[`, and `Ctrl-C` act as `Esc` aliases (`SPEC.md:289`). -/
def isEscKey (p : EscPolicy) (k : Key) : Bool :=
  if k == Key.esc then true
  else if p.aliasesMatchEsc then
    k == Key.ctrlLeftBracket || k == Key.ctrlC
  else
    false

/-- Priority level of a `ModalState` on `Esc` (strictly decreasing on each consumed `Esc`). -/
def escRank (cfg : VimConfig) (s : ModalState) : Nat :=
  if s.confirmActive then 4
  else if s.pending.isActive then 3
  else if s.mode != .normal then 2
  else if cfg.clearSearchOnEsc && s.searchHighlightActive then 1
  else 0

/-- Vim-owned `Esc` priority stack (`SPEC.md:290`, Gate 0 C6):
    - Level 1: Exit active `:s/.../c` confirm prompt (`q`, keeping accepted replacements).
    - (Levels 2 IME and 3 inline popovers are owned by the app before reaching Vim.)
    - Level 4: Cancel pending count/operator/prefix and close which-key strip, staying in the
      mode the keys were typed in (except `OperatorPending` returns to `Normal`).
    - Level 5: Exit Insert / Visual / Replace / Search / Command-line to Normal.
    - Level 6: If `clear_search_on_esc = true`, clear active search highlights in Normal mode.
    - Level 7: Return `consumed = false` so the app can leave a previous-version preview. -/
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
