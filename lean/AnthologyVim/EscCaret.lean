import AnthologyVim.Modal
import AnthologyVim.Selection

namespace AnthologyVim

structure InsertExit where
  caret : Nat
  typed : Nat
  count : Nat
  deriving Repr, DecidableEq, BEq

structure InsertRepeat where
  at_ : Nat
  bytes : Nat
  copies : Nat
  overwrite : Bool := false
  deriving Repr, DecidableEq, BEq

structure EscExit where
  modal : EscResult
  again : Option InsertRepeat
  target : Option Nat
  deriving Repr, DecidableEq, BEq

structure EscCaretPolicy where
  stepsBack : Bool := true
  stepsByCluster : Bool := true
  staysOnLine : Bool := true
  aliasesRepeat : Bool := true
  replaceStepsBack : Bool := true
  replaceOverwrites : Bool := true
  landsAfterRepeat : Bool := true
  deriving Repr, DecidableEq, BEq

def EscCaretPolicy.correct : EscCaretPolicy := {}

def Mode.isTyping : Mode → Bool
  | .insert => true
  | .replace => true
  | _ => false

def escExitWith (p : EscCaretPolicy) (cfg : VimConfig) (s : ModalState) (k : Key)
    (x : InsertExit) : EscExit :=
  let modal := stepEsc cfg s k
  let steps := if s.mode == .replace then p.replaceStepsBack else s.mode.isTyping
  if steps && modal.state.mode == .normal then
    let copies := if p.aliasesRepeat || k == Key.esc then x.count - 1 else 0
    let inserted := copies * x.typed
    { modal := modal
      again :=
        if inserted = 0 then none
        else some
          { at_ := x.caret
            bytes := x.typed
            copies := copies
            overwrite := s.mode == .replace && p.replaceOverwrites }
      target := some (if p.landsAfterRepeat then x.caret + inserted else x.caret) }
  else
    { modal := modal, again := none, target := none }

def escExit (cfg : VimConfig) (s : ModalState) (k : Key) (x : InsertExit) : EscExit :=
  escExitWith .correct cfg s k x

def BufferModel.lineStartAt (buf : BufferModel) (o : Nat) : Nat :=
  ((buf.lineBounds[buf.lineOf o]?).map (·.start)).getD 0

def BufferModel.normalCaret (buf : BufferModel) (o : Nat) : Nat :=
  let o := buf.snapToGraphemeBoundary o
  match buf.lineBounds[buf.lineOf o]? with
  | some lb =>
    if lb.start = lb.contentEnd then lb.start
    else if lb.contentEnd ≤ o then (buf.prevGraphemeBoundary lb.contentEnd).getD lb.start
    else o
  | none => o

def escLandWith (p : EscCaretPolicy) (buf : BufferModel) (t : Nat) : Nat :=
  if p.staysOnLine && t ≤ buf.lineStartAt t then t
  else if !p.stepsBack then buf.normalCaret t
  else if p.stepsByCluster then buf.normalCaret ((buf.prevGraphemeBoundary t).getD t)
  else t - 1

def escLand (buf : BufferModel) (t : Nat) : Nat :=
  escLandWith .correct buf t

def escCaretWith (p : EscCaretPolicy) (cfg : VimConfig) (s : ModalState) (k : Key)
    (x : InsertExit) (after : BufferModel) : Option Nat :=
  (escExitWith p cfg s k x).target.map (escLandWith p after)

def escCaret (cfg : VimConfig) (s : ModalState) (k : Key) (x : InsertExit)
    (after : BufferModel) : Option Nat :=
  escCaretWith .correct cfg s k x after

def ModalState.wf (s : ModalState) : Bool :=
  !s.confirmActive || s.mode == .commandLine

def InsertExit.wf (x : InsertExit) : Bool :=
  decide (1 ≤ x.count)

abbrev LandWF (buf : BufferModel) (t : Nat) (lb : LineBounds) : Prop :=
  buf.wf = true ∧ buf.lineBounds[buf.lineOf t]? = some lb ∧ t ≤ buf.len

end AnthologyVim
