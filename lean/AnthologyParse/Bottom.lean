import AnthologyParse.Life

namespace AnthologyParse.Model

theorem absOf_nil_iff (st : State) : absOf st = [] ↔ topOf st = .none := by
  obtain ⟨cs, lf⟩ := st
  cases cs with
  | nil => cases lf <;> simp [absOf, leafAbs, topOf]
  | cons c cs => cases c <;> simp [absOf, topOf]

theorem prefix_corr (lines : List (List Char)) (n : Nat) :
    stackAbs (buildFrom State.init ⟨[], []⟩ 0 (lines.take n)) = absOf (stateBefore lines n) :=
  build_stack_corr (lines.take n)

theorem prefix_stack_nil_iff (lines : List (List Char)) (n : Nat) :
    (buildFrom State.init ⟨[], []⟩ 0 (lines.take n)).stack = [] ↔ topOf (stateBefore lines n) = .none := by
  rw [← absOf_nil_iff, ← prefix_corr]
  simp [stackAbs]

theorem bottom_abs (lines : List (List Char)) (n : Nat) :
    (buildFrom State.init ⟨[], []⟩ 0 (lines.take n)).stack.getLast?.map nodeAbs =
      (absOf (stateBefore lines n)).getLast? := by
  rw [← prefix_corr]
  simp [stackAbs, List.getLast?_map]

theorem absOf_getLast_containers (cs : List Container) (c : Container) (lf : Leaf) :
    (absOf ⟨c :: cs, lf⟩).getLast? = some (cAbs c) := by
  simp [absOf, List.getLast?_append, List.getLast?_reverse]

theorem absOf_getLast_leaf (lf : Leaf) : (absOf ⟨[], lf⟩).getLast? = (leafAbs lf).getLast? := by
  simp [absOf]

end AnthologyParse.Model
