import AnthologyVim.Modal

namespace AnthologyVim

def Mode.isVisual : Mode → Bool
  | .visual _ => true
  | _ => false

structure VisualEntryPolicy where
  acceptsOperatorPending : Bool := true
  refusesInsert : Bool := true
  refusesConfirm : Bool := true
  cancelsPending : Bool := true
  setsChosenKind : Bool := true
  keepsSelectionEnds : Bool := true
  leaveRefusesNormal : Bool := true
  leaveClearsPending : Bool := true
  leavePutsCaretAtClick : Bool := true
  deriving Repr, DecidableEq, BEq

def VisualEntryPolicy.correct : VisualEntryPolicy := {}

def VisualEntryPolicy.entryMode (p : VisualEntryPolicy) : Mode → Bool
  | .normal => true
  | .visual _ => true
  | .operatorPending => p.acceptsOperatorPending
  | .insert => !p.refusesInsert
  | .replace => false
  | .search => false
  | .commandLine => false

def enterVisualWith (p : VisualEntryPolicy) (s : ModalState) (kind : VisualKind) (sel : Selection) :
    Option (ModalState × Selection) :=
  if p.entryMode s.mode && (!p.refusesConfirm || !s.confirmActive) then
    let k :=
      if p.setsChosenKind then kind
      else match s.mode with
        | .visual old => old
        | _ => kind
    some
      ({ s with mode := .visual k, pending := if p.cancelsPending then .empty else s.pending },
       { anchor := sel.anchor
         head := if p.keepsSelectionEnds then sel.head else sel.anchor
         kind := .visual k })
  else
    none

def enterVisual (s : ModalState) (kind : VisualKind) (sel : Selection) :
    Option (ModalState × Selection) :=
  enterVisualWith .correct s kind sel

def leaveVisualWith (p : VisualEntryPolicy) (s : ModalState) (at_ : Nat) :
    Option (ModalState × Selection) :=
  let accepts := s.mode.isVisual || (!p.leaveRefusesNormal && s.mode == .normal)
  if accepts && !s.confirmActive then
    some
      ({ s with mode := .normal, pending := if p.leaveClearsPending then .empty else s.pending },
       Selection.caret (if p.leavePutsCaretAtClick then at_ else 0))
  else
    none

def leaveVisual (s : ModalState) (at_ : Nat) : Option (ModalState × Selection) :=
  leaveVisualWith .correct s at_

end AnthologyVim
