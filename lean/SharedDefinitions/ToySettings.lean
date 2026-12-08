namespace SharedDefinitions.ToySettings

structure Settings where
  twice : Bool := false

def right : Settings := {}

def helper (n : Nat) : Nat := n + 1

def step (s : Settings) (n : Nat) : Nat := if s.twice then helper (helper n) else helper n

def StepsOnce (s : Settings) : Prop := ∀ n, step s n = helper n

theorem right_steps_once : StepsOnce right := fun _ => rfl

end SharedDefinitions.ToySettings
