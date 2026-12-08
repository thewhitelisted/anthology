namespace SharedDefinitions.ToySettings

structure Config where
  twice : Bool := false

def right : Config := {}

def helper (n : Nat) : Nat := n + 1

def step (c : Config) (n : Nat) : Nat := if c.twice then helper (helper n) else helper n

def unused (_ : Config) (n : Nat) : Nat := n

def StepsOnce (c : Config) : Prop := ∀ n, step c n = helper n

theorem right_steps_once : StepsOnce right := fun _ => rfl

end SharedDefinitions.ToySettings
