namespace AnthologyParse.Model

def breakLine : List Char → List Char × List Char
  | [] => ([], [])
  | '\n' :: r => (['\n'], r)
  | '\r' :: '\n' :: r => (['\r', '\n'], r)
  | '\r' :: r => (['\r'], r)
  | c :: r => (c :: (breakLine r).1, (breakLine r).2)

theorem breakLine_append : ∀ s : List Char, (breakLine s).1 ++ (breakLine s).2 = s
  | [] => rfl
  | '\n' :: r => rfl
  | '\r' :: '\n' :: r => rfl
  | '\r' :: [] => rfl
  | '\r' :: c :: r => by
    by_cases h : c = '\n'
    · subst h; rfl
    · simp [breakLine, h]
  | c :: r => by
    have ih := breakLine_append r
    unfold breakLine
    split <;> simp_all

theorem breakLine_shorter (s : List Char) (h : s ≠ []) : (breakLine s).2.length < s.length := by
  have e := congrArg List.length (breakLine_append s)
  have : (breakLine s).1 ≠ [] := by
    unfold breakLine
    split <;> simp_all
  simp only [List.length_append] at e
  have := List.length_pos_iff.mpr this
  omega

def toLines (s : List Char) : List (List Char) :=
  if _h : s = [] then [] else (breakLine s).1 :: toLines (breakLine s).2
termination_by s.length
decreasing_by exact breakLine_shorter s _h

end AnthologyParse.Model
