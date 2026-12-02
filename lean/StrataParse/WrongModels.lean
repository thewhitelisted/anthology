import StrataParse.Document
import StrataParse.Fold
import StrataParse.Splice

namespace StrataParse

noncomputable instance (a b : Nat) (l : List Span) : Decidable (Covers a b l) := by
  induction l generalizing a with
  | nil => exact inferInstanceAs (Decidable (a = b))
  | cons s rest ih =>
    have := ih s.stop
    exact inferInstanceAs (Decidable (_ ∧ _ ∧ _))

noncomputable instance (len pos : Nat) (l : List Span) : Decidable (Ordered len pos l) := by
  induction l generalizing pos with
  | nil => exact inferInstanceAs (Decidable (pos ≤ len))
  | cons s rest ih =>
    have := ih s.stop
    exact inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def tilesEmptyGaps (len : Nat) : Nat → List Span → List Span
  | pos, [] => if pos ≤ len then [⟨pos, len⟩] else []
  | pos, b :: bs => (if pos ≤ b.start then [⟨pos, b.start⟩] else []) ++ b :: tilesEmptyGaps len b.stop bs

def tilesNoTail (len : Nat) : Nat → List Span → List Span
  | _, [] => []
  | pos, b :: bs => (if pos < b.start then [⟨pos, b.start⟩] else []) ++ b :: tilesNoTail len b.stop bs

def tilesFromStart (len : Nat) : Nat → List Span → List Span
  | pos, [] => if pos < len then [⟨pos, len⟩] else []
  | pos, b :: bs => (if pos < b.start then [⟨pos, b.start⟩] else []) ++ b :: tilesFromStart len b.start bs

theorem wrong_empty_gaps_fail_partition :
    ¬ ∀ len blocks, Ordered len 0 blocks → Covers 0 len (tilesEmptyGaps len 0 blocks) := by
  intro h
  have := h 1 [⟨0, 1⟩] (by decide)
  revert this
  decide

theorem wrong_missing_tail_fails_partition :
    ¬ ∀ len blocks, Ordered len 0 blocks → Covers 0 len (tilesNoTail len 0 blocks) := by
  intro h
  have := h 2 [⟨0, 1⟩] (by decide)
  revert this
  decide

theorem wrong_gap_from_block_start_fails_partition :
    ¬ ∀ len blocks, Ordered len 0 blocks → Covers 0 len (tilesFromStart len 0 blocks) := by
  intro h
  have := h 3 [⟨0, 1⟩, ⟨2, 3⟩] (by decide)
  revert this
  decide

def toy (s : Bool) (l : Bool) : Bool × List Bool :=
  let s' := if l then !s else s
  (s', [s'])

def always (_ : Nat) (_ : Bool) : Bool := true

def resumeNoStateCheck (e : LineEdit Bool) (oldTrace : List (List Bool)) :
    Nat → Bool → List Bool → List (List Bool)
  | _, _, [] => []
  | j, s, l :: ls =>
    if e.endLine ≤ j then oldTrace.drop (e.toOld j)
    else (toy s l).2 :: resumeNoStateCheck e oldTrace (j + 1) (toy s l).1 ls

def resumeInsideEdit (e : LineEdit Bool) (oldStates : List Bool) (oldTrace : List (List Bool)) :
    Nat → Bool → List Bool → List (List Bool)
  | _, _, [] => []
  | j, s, l :: ls =>
    if oldStates[e.toOld j]? = some s then oldTrace.drop (e.toOld j)
    else (toy s l).2 :: resumeInsideEdit e oldStates oldTrace (j + 1) (toy s l).1 ls

def resumeUnshifted (e : LineEdit Bool) (oldStates : List Bool) (oldTrace : List (List Bool)) :
    Nat → Bool → List Bool → List (List Bool)
  | _, _, [] => []
  | j, s, l :: ls =>
    if e.endLine ≤ j ∧ oldStates[j]? = some s then oldTrace.drop j
    else (toy s l).2 :: resumeUnshifted e oldStates oldTrace (j + 1) (toy s l).1 ls

def flip : LineEdit Bool := ⟨[], [false], [true], [false]⟩

def grow : LineEdit Bool := ⟨[], [], [false], [true, false]⟩

theorem wrong_stop_without_state_check_fails :
    resumeNoStateCheck flip (trace toy false flip.old) 0 false flip.new ≠ trace toy false flip.new := by
  decide

theorem wrong_stop_inside_the_edit_fails :
    resumeInsideEdit flip (states toy false flip.old) (trace toy false flip.old) 0 false flip.new ≠
      trace toy false flip.new := by
  decide

theorem wrong_unshifted_state_comparison_fails :
    resumeUnshifted grow (states toy false grow.old) (trace toy false grow.old) 0 false grow.new ≠
      trace toy false grow.new := by
  decide

theorem wrong_restart_after_the_edit_start_fails :
    reparseTrace toy false flip always 1 ≠ trace toy false flip.new := by
  decide

theorem faithful_model_on_the_same_edits :
    reparseTrace toy false flip always 0 = trace toy false flip.new ∧
      reparseTrace toy false grow always 0 = trace toy false grow.new :=
  ⟨reparse_eq_parse toy false flip always 0 (by decide),
    reparse_eq_parse toy false grow always 0 (by decide)⟩

def toyRel (_ : Unit) (l : Nat) : Unit × List Rel := ((), [⟨0, l⟩])

def unitStop (_ : Nat) (_ : Unit) : Bool := true

def spliceBytesNoShift (e : LineEdit Nat) (r : Nat) : List Blk :=
  match (states toyRel () e.old)[r]? with
  | some s =>
    let fresh := resume toyRel e (states toyRel () e.old) unitStop r s (e.new.drop r)
    place ((offsets id 0 e.old).take r) ((trace toyRel () e.old).take r) ++
      place ((offsets id 0 e.new).drop r) fresh.1 ++
      (match fresh.2 with
        | some j => place ((offsets id 0 e.old).drop (e.toOld j))
            ((trace toyRel () e.old).drop (e.toOld j))
        | none => [])
  | none => place (offsets id 0 e.new) (trace toyRel () e.new)

def longer : LineEdit Nat := ⟨[], [1], [2], [1]⟩

theorem wrong_unshifted_suffix_bytes_fail :
    spliceBytesNoShift longer 0 ≠ place (offsets id 0 longer.new) (trace toyRel () longer.new) := by
  decide

theorem faithful_byte_splice_on_the_same_edit :
    spliceBytes id toyRel () longer unitStop 0 = place (offsets id 0 longer.new) (trace toyRel () longer.new) :=
  splice_eq_parse id toyRel () longer unitStop 0 (by decide)

end StrataParse
