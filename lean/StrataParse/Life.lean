import StrataParse.Cover

namespace StrataParse.Model

def stepAll (st : State) (lines : List (List Char)) : State := lines.foldl (fun s l => step s (lineText l)) st

theorem buildFrom_append : ∀ (xs ys : List (List Char)) (st : State) (bl : Bld) (pos : Nat),
    buildFrom st bl pos (xs ++ ys) =
      buildFrom (stepAll st xs) (buildFrom st bl pos xs) (pos + (xs.map List.length).sum) ys
  | [], _, _, _, _ => by simp [buildFrom, stepAll]
  | x :: xs, ys, st, bl, pos => by
    simp only [List.cons_append, buildFrom, stepAll, List.foldl_cons, List.map_cons, List.sum_cons]
    rw [buildFrom_append xs ys]
    simp only [stepAll, step, stepWith, advance, Nat.add_assoc]

theorem stateBefore_eq (lines : List (List Char)) (j : Nat) : stateBefore lines j = stepAll State.init (lines.take j) :=
  rfl

theorem stateAfter_eq_stateBefore (lines : List (List Char)) (j : Nat) :
    stateAfter lines j = stateBefore lines (j + 1) := rfl

theorem take_succ_of_lt (l : List (List Char)) (j : Nat) (h : j < l.length) :
    l.take (j + 1) = l.take j ++ [l.getD j []] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp [List.getD, List.getElem?_eq_getElem h]

theorem stateAfter_step (lines : List (List Char)) (j : Nat) (h : j < lines.length) :
    stateAfter lines j = step (stateBefore lines j) (textOf lines j) := by
  simp only [stateAfter, stateBefore, textOf]
  rw [take_succ_of_lt lines j h, List.foldl_append]
  rfl

theorem lineStart_succ (lines : List (List Char)) (j : Nat) (h : j < lines.length) :
    lineStart lines (j + 1) = lineStart lines j + (lines.getD j []).length := by
  simp only [lineStart]
  rw [take_succ_of_lt lines j h]
  simp

theorem lineEnd_eq (lines : List (List Char)) (j : Nat) (h : j < lines.length) :
    lineEnd lines j = lineStart lines j + (lines.getD j []).length := lineStart_succ lines j h

theorem lineStart_mono (lines : List (List Char)) {i j : Nat} (h : i ≤ j) : lineStart lines i ≤ lineStart lines j := by
  simp only [lineStart]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, List.map_append, List.sum_append]
  omega

theorem buildFrom_prefix (lines : List (List Char)) (n : Nat) :
    buildFrom State.init ⟨[], []⟩ 0 lines =
      buildFrom (stateBefore lines n) (buildFrom State.init ⟨[], []⟩ 0 (lines.take n)) (lineStart lines n)
        (lines.drop n) := by
  conv => lhs; rw [← List.take_append_drop n lines]
  rw [buildFrom_append]
  simp [stateBefore, stepAll, lineStart]

theorem buildFrom_line (st : State) (bl : Bld) (pos : Nat) (line : List Char) :
    buildFrom st bl pos [line] =
      (bl.applyAll ⟨pos, pos + line.length, lineText line⟩ (advance st (lineText line)).2).endLine (pos + line.length) := by
  simp [buildFrom]

end StrataParse.Model
