import AnthologyParse.LineIndex

namespace AnthologyParse.Model

instance (e : ByteEdit) (o : List Char) : Decidable (e.Valid o) := inferInstanceAs (Decidable (_ ∧ _))

def toLinesTerminated (s : List Char) : List (List Char) :=
  (toLines s).filter fun l => l.getLast?.map isEol = some true

theorem flatten_witness : toLines "a\r\nb\rc\n\nd".toList =
    ["a\r\n".toList, "b\r".toList, "c\n".toList, "\n".toList, "d".toList] := by decide +kernel

theorem flatten_wrong_model_fails : ¬ ∀ s : List Char, (toLinesTerminated s).flatten = s := by
  intro h
  have := h "a".toList
  revert this
  decide +kernel

def StableIgnoringCrlf (A B : List Char) : Prop :=
  A = [] ∨ B = [] ∨ A.getLast? = some '\n' ∨ A.getLast? = some '\r'

theorem append_witness : Stable "a\r".toList "b".toList ∧ Stable "a\n".toList "\n".toList := by decide

theorem append_wrong_model_fails :
    ¬ ∀ A B : List Char, StableIgnoringCrlf A B → toLines (A ++ B) = toLines A ++ toLines B := by
  intro h
  have := h "\r".toList "\n".toList (Or.inr (Or.inr (Or.inr rfl)))
  revert this
  decide +kernel

def crlfEdit : ByteEdit := ⟨2, 3, []⟩

theorem crlf_edit_witness :
    crlfEdit.Valid "a\r\nb\n".toList ∧ crlfEdit.apply "a\r\nb\n".toList = "a\rb\n".toList ∧
      (edit "a\r\nb\n".toList crlfEdit).keep.length = 0 ∧
      toLines (crlfEdit.apply "a\r\nb\n".toList) = ["a\r".toList, "b\n".toList] := by
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

def keepEdit : ByteEdit := ⟨4, 5, "x\n".toList⟩

theorem keep_witness :
    keepEdit.Valid "a\nb\ncd\ne\n".toList ∧ (edit "a\nb\ncd\ne\n".toList keepEdit).keep.length = 2 ∧
      (edit "a\nb\ncd\ne\n".toList keepEdit).tail.length = 1 := by
  refine ⟨by decide, by decide +kernel, by decide +kernel⟩

def editUnshifted (o : List Char) (e : ByteEdit) : LineEdit (List Char) :=
  let k := keepCut o (e.apply o) e.start
  let t := tailCut o (e.apply o) e e.oldEnd
  { lineEdit o e k t with newMid := toLines (((e.apply o).take t).drop k) }

theorem endLine_wrong_model_fails :
    ¬ ∀ (o : List Char) (e : ByteEdit), e.Valid o → (editUnshifted o e).new = toLines (e.apply o) := by
  intro h
  have := h "a\nb\ncd\ne\n".toList keepEdit (by decide)
  revert this
  decide +kernel

theorem lineSpans_witness : lineSpans "a\r\nb\rc".toList 0 = [(0, 3), (3, 5), (5, 6)] := by decide +kernel

end AnthologyParse.Model
