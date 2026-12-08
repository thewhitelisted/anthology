namespace SharedDefinitions.ToyArguments

def isEven (n : Nat) : Bool := n % 2 == 0

def keep (l : List Nat) : List Nat := l.filter isEven

def Keeps (which : Nat → Bool) (f : List Nat → List Nat) : Prop :=
  ∀ l n, n ∈ f l ↔ n ∈ l ∧ which n = true

theorem keep_keeps_even : Keeps isEven keep := by simp [Keeps, keep]

end SharedDefinitions.ToyArguments
