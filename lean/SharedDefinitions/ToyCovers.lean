namespace SharedDefinitions.ToyCovers

def isOne (n : Nat) : Bool := n == 1

def isSmall (n : Nat) : Bool := isOne n || n == 2

def keep (l : List Nat) : List Nat := l.filter isSmall

def KeepsOnlySmall (f : List Nat → List Nat) : Prop := ∀ l n, n ∈ f l → isSmall n = true

theorem keep_keeps_only_small : KeepsOnlySmall keep := by simp [KeepsOnlySmall, keep]

def KeepsEveryOne (f : List Nat → List Nat) : Prop := ∀ l n, n ∈ l → isOne n = true → n ∈ f l

theorem keep_keeps_every_one : KeepsEveryOne keep := by
  intro l n here one
  simp [keep, isSmall, here, one]

end SharedDefinitions.ToyCovers
