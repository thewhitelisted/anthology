namespace SharedDefinitions.ToyTypes

structure Digit where
  value : Nat
  small : value < 10

abbrev Narrow := { n : Nat // n < 3 }

abbrev Plain := List Nat × Nat

inductive IsEven : Nat → Prop where
  | zero : IsEven 0
  | next {n : Nat} : IsEven n → IsEven (n + 2)

private def hidden (n : Nat) : Bool := n == 3

def eq_1 (n : Nat) : Bool := n == 4

def match_5 (n : Nat) : Bool := n == 5

def _x (n : Nat) : Bool := n == 6

def keep (d : Digit) (w : Narrow) (p : Plain) (n : Nat) : Prop :=
  IsEven n ∧ (hidden n || eq_1 n || match_5 n || _x n) = true ∧ n < d.value + w.val + p.2

def KeepsSome (f : Digit → Narrow → Plain → Nat → Prop) : Prop :=
  ∀ (d : Digit) (w : Narrow) (p : Plain) (n : Nat), f d w p n →
    IsEven n ∧ (hidden n || eq_1 n || match_5 n || _x n) = true

theorem keep_keeps_some : KeepsSome keep := fun _ _ _ _ h => ⟨h.1, h.2.1⟩

end SharedDefinitions.ToyTypes
