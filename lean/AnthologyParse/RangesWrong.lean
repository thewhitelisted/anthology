import AnthologyParse.Ranges

namespace AnthologyParse.Model

theorem events_in_line_witness :
    (advance ⟨[], .none⟩ "#  ".toList).2 = [.atx 0 1 3 3] ∧ EventOK "#  ".toList.length (.atx 0 1 3 3) := by
  refine ⟨by decide +kernel, ?_⟩
  simp only [EventOK]
  decide +kernel

def trimEndWrong (b : List Char) (start : Nat) : Nat → Nat
  | 0 => 0
  | e + 1 =>
    if start ≤ e + 1 && (match b[e]? with | some c => isSpace c | none => false) then trimEndWrong b start e
    else e + 1

def atxWrong (b : List Char) (at_ : Nat) : Option (Nat × Nat × Nat) :=
  let h := runOf (b.drop at_) '#'
  if !(1 ≤ h && h ≤ 6) || (match b[at_ + h]? with | some c => !isSpace c | none => false) then none
  else
    let start := skipSpaces b (at_ + h)
    let e := trimEndWrong b start b.length
    let closing := hashEnd b start e
    let e := if closing < e && (closing == start || (match b[closing - 1]? with
      | some c => isSpace c
      | none => false)) then closing else e
    some (h, start, trimEndWrong b start e)

def wrongAtxEvent (b : List Char) : Event → Event
  | .atx a lv s e =>
    match atxWrong b a with
    | some (lv', s', e') => .atx a lv' s' e'
    | none => .atx a lv s e
  | e => e

def wrongAdvance (st : State) (b : List Char) : State × List Event :=
  ((advance st b).1, (advance st b).2.map (wrongAtxEvent b))

theorem events_in_line_wrong_model_fails :
    ¬ ∀ (st : State) (b : List Char), ∀ e ∈ (wrongAdvance st b).2, EventOK b.length e := by
  intro h
  have hm : Event.atx 0 1 3 2 ∈ (wrongAdvance ⟨[], .none⟩ "#  ".toList).2 := by decide +kernel
  have := h _ _ _ hm
  simp only [EventOK] at this
  omega

end AnthologyParse.Model
