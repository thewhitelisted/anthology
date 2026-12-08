import SharedDefinitions.Check
import SharedDefinitions.Toy
import SharedDefinitions.ToyArguments
import SharedDefinitions.ToyCovers
import SharedDefinitions.ToySettings
import SharedDefinitions.ToyTypes

namespace SharedDefinitions.Refusals

open Toy

def IsASpaceOrATab (f : Nat → Bool) : Prop := ∀ c, f c = true ↔ c = 32 ∨ c = 9

theorem blank_is_a_space_or_a_tab : IsASpaceOrATab isBlank := by simp [IsASpaceOrATab, isBlank, tab]

theorem only_spaces_fails : ¬ IsASpaceOrATab (· == 32) := fun h => absurd ((h 9).2 (.inr rfl)) (by decide)

def IsALineEnd (f : Nat → Bool) : Prop := ∀ c, f c = true ↔ c = 10

theorem end_is_a_line_end : IsALineEnd isEnd := by simp [IsALineEnd, isEnd]

theorem nothing_ends_fails : ¬ IsALineEnd (fun _ => false) := fun h => absurd ((h 10).2 rfl) (by decide)

theorem says_itself : ∀ c, isBlank c = isBlank c := fun _ => rfl

def IsItself (f : Nat → Bool) : Prop := ∀ c, f c = f c

theorem blank_is_itself : IsItself isBlank := fun _ => rfl

def IsItselfOrTrue (f : Nat → Bool) : Prop := ∀ c, f c = f c ∨ True

theorem blank_is_itself_or_true : IsItselfOrTrue isBlank := fun _ => .inl rfl

def IsBlankWhenNeverAsked (f : Nat → Bool) : Prop := ∀ c, c < 32 ∧ 32 < c → f c = true

theorem blank_when_never_asked : IsBlankWhenNeverAsked isBlank := by
  intro c h
  omega

theorem space_if_impossible (_ : 1 = 2) : IsASpaceOrATab isBlank := blank_is_a_space_or_a_tab

theorem fails_if_impossible (h : 1 = 2) : ¬ IsASpaceOrATab (fun _ => true) := absurd h (by decide)

def IsTheSameAsIsBlank (f : Nat → Bool) : Prop := ∀ c, f c = isBlank c

theorem blank_is_the_same_as_isBlank : IsTheSameAsIsBlank isBlank := fun _ => rfl

theorem nothing_is_not_the_same : ¬ IsTheSameAsIsBlank (fun _ => false) := fun h =>
  absurd (h 32) (by decide)

def Answers (answer : Bool) (f : Nat → Bool) : Prop := ∀ c, f c = answer ∨ True ∧ answer = true

theorem blank_answers : Answers true isBlank := fun _ => .inr ⟨trivial, rfl⟩

theorem blank_does_not_answer : ¬ Answers false isBlank := fun h => absurd (h 32) (by decide)

def TellsThemApart (f g : Nat → Bool) : Prop := IsASpaceOrATab f ∧ ∀ c, g c = g c

theorem blank_and_end_apart : TellsThemApart isBlank isEnd :=
  ⟨blank_is_a_space_or_a_tab, fun _ => rfl⟩

theorem only_spaces_fails_apart : ¬ TellsThemApart (· == 32) isEnd := fun h => only_spaces_fails h.1

theorem both_wrong_fails_apart : ¬ TellsThemApart (· == 32) (fun _ => true) := fun h =>
  only_spaces_fails h.1

def AnswersLike (f g : Nat → Bool) : Prop := ∀ c, f c = g c

theorem blank_answers_like_itself : AnswersLike isBlank isBlank := fun _ => rfl

theorem nothing_does_not_answer_like_blank : ¬ AnswersLike (fun _ => false) isBlank := fun h =>
  absurd (h 32) (by decide)

theorem blank_of_a_blank : IsASpaceOrATab (fun c => isBlank (if isBlank c then c else c)) := by
  simp [IsASpaceOrATab, isBlank, tab]

def toy : Suite := { theorems := `SharedDefinitions.Toy }

def blank : Row := ⟨[``isBlank], ``blank_is_a_space_or_a_tab, [``only_spaces_fails], [``tab]⟩

def lineEnd : Row := ⟨[``isEnd], ``end_is_a_line_end, [``nothing_ends_fails], []⟩

run_cmd check toy [blank, lineEnd]

run_cmd
  let refusesBlank (description refutation : Lean.Name) (problem : String) :=
    refuses toy [⟨[``isBlank], description, [refutation], [``tab]⟩, lineEnd] problem
  refusesBlank ``says_itself ``only_spaces_fails
    "SharedDefinitions.Refusals.says_itself must say `Property definition`, without conditions"
  refusesBlank ``space_if_impossible ``only_spaces_fails
    "SharedDefinitions.Refusals.space_if_impossible must say `Property definition`, without conditions"
  for (description, property) in [(``blank_is_itself, ``IsItself),
      (``blank_is_itself_or_true, ``IsItselfOrTrue),
      (``blank_when_never_asked, ``IsBlankWhenNeverAsked)] do
    refusesBlank description ``only_spaces_fails
      s!"SharedDefinitions.Refusals.only_spaces_fails must say `¬ {property} wrongVersion`, without conditions"
    refuses toy [⟨[``isBlank], description, [], [``tab]⟩, lineEnd]
      s!"no theorem shows that {property} is false for a wrong version of SharedDefinitions.Toy.isBlank"
  refusesBlank ``blank_is_a_space_or_a_tab ``fails_if_impossible
    "SharedDefinitions.Refusals.fails_if_impossible must say `¬ SharedDefinitions.Refusals.IsASpaceOrATab wrongVersion`, without conditions"
  refusesBlank ``blank_is_the_same_as_isBlank ``nothing_is_not_the_same
    "SharedDefinitions.Refusals.blank_is_the_same_as_isBlank describes SharedDefinitions.Toy.isBlank with itself"
  refusesBlank ``blank_answers_like_itself ``nothing_does_not_answer_like_blank
    "SharedDefinitions.Refusals.blank_answers_like_itself describes SharedDefinitions.Toy.isBlank with itself"
  refusesBlank ``blank_of_a_blank ``only_spaces_fails
    "SharedDefinitions.Refusals.blank_of_a_blank describes [SharedDefinitions.Toy.isBlank] with itself"
  refusesBlank ``blank_answers ``blank_does_not_answer
    "SharedDefinitions.Refusals.blank_does_not_answer must change only one of [SharedDefinitions.Toy.isBlank]"
  refusesBlank ``end_is_a_line_end ``nothing_ends_fails
    "SharedDefinitions.Refusals.end_is_a_line_end does not describe SharedDefinitions.Toy.isBlank"
  let together := refuses toy
    [⟨[``isBlank, ``isEnd], ``blank_and_end_apart, [``only_spaces_fails_apart, ``both_wrong_fails_apart], [``tab]⟩]
  together "SharedDefinitions.Refusals.both_wrong_fails_apart must change only one of [SharedDefinitions.Toy.isBlank,\n SharedDefinitions.Toy.isEnd]"
  together "no theorem shows that SharedDefinitions.Refusals.TellsThemApart is false for a wrong version of SharedDefinitions.Toy.isEnd"
  refuses toy [blank]
    "SharedDefinitions.Toy.isEnd is shared by the statements and the model, but has no entry"
  refuses toy [blank, blank, lineEnd] "SharedDefinitions.Toy.isBlank has two entries"

run_cmd
  for problem in [
      "SharedDefinitions.ToyTypes.Digit is shared by the statements and the model, but is a type with a condition inside, which no entry can describe",
      "SharedDefinitions.ToyTypes.Narrow is shared by the statements and the model, but is a type with a condition inside, which no entry can describe",
      "SharedDefinitions.ToyTypes.IsEven is shared by the statements and the model, but has no entry",
      "SharedDefinitions.ToyTypes.hidden is shared by the statements and the model, but is private, so it cannot have an entry",
      "SharedDefinitions.ToyTypes.eq_1 is shared by the statements and the model, but has no entry",
      "SharedDefinitions.ToyTypes.match_5 is shared by the statements and the model, but has no entry",
      "SharedDefinitions.ToyTypes._x is shared by the statements and the model, but has no entry"] do
    refuses { theorems := `SharedDefinitions.ToyTypes } [] problem
  let found ← Lean.Elab.Command.liftTermElabM (problems { theorems := `SharedDefinitions.ToyTypes } [])
  unless found.size = 7 do throwError "expected 7 problems, found {found}"

def IsOneOrTwo (f : Nat → Bool) : Prop := ∀ n, f n = true ↔ n = 1 ∨ n = 2

theorem small_is_one_or_two : IsOneOrTwo ToyCovers.isSmall := by
  simp [IsOneOrTwo, ToyCovers.isSmall, ToyCovers.isOne]

theorem nothing_is_small_fails : ¬ IsOneOrTwo (fun _ => false) := fun h => absurd ((h 1).2 (.inl rfl)) (by decide)

run_cmd
  refuses { theorems := `SharedDefinitions.ToyCovers }
    [⟨[``ToyCovers.isSmall], ``small_is_one_or_two, [``nothing_is_small_fails], [``ToyCovers.isOne]⟩]
    "SharedDefinitions.ToyCovers.isOne is also used without [SharedDefinitions.ToyCovers.isSmall], so SharedDefinitions.Refusals.small_is_one_or_two cannot cover it"
  refuses { theorems := `SharedDefinitions.ToyArguments } []
    "SharedDefinitions.ToyArguments.isEven is shared by the statements and the model, but has no entry"

run_cmd
  let settings : Suite := { theorems := `SharedDefinitions.ToySettings }
  let notListed := "the statements use SharedDefinitions.ToySettings.step, which takes settings, so it belongs in the list of the model's functions"
  refuses settings []
    "SharedDefinitions.ToySettings.right_steps_once is about SharedDefinitions.ToySettings.right, which is not a function, so the check needs the names of the model's functions"
  refuses settings [] notListed
  refuses { settings with model := [``ToySettings.unused] } [] notListed
  refuses { settings with model := [``ToySettings.step] } []
    "SharedDefinitions.ToySettings.helper is shared by the statements and the model, but has no entry"

end SharedDefinitions.Refusals
