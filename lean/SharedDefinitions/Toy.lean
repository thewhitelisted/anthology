namespace SharedDefinitions.Toy

def tab : Nat := 9

def isBlank (c : Nat) : Bool := c == 32 || c == tab

def isEnd (c : Nat) : Bool := c == 10

def words (text : List Nat) : List Nat := text.filter (fun c => !isBlank c && !isEnd c)

def KeepsTheWords (f : List Nat → List Nat) : Prop :=
  ∀ text c, c ∈ f text ↔ c ∈ text ∧ isBlank c = false ∧ isEnd c = false

theorem words_keeps_the_words : KeepsTheWords words := by simp [KeepsTheWords, words]

end SharedDefinitions.Toy
