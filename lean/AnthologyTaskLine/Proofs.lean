import AnthologyTaskLine.Theorems

namespace AnthologyTaskLine

theorem continue_unparsed_marker : ContinueUnparsedMarker .correct := by
  intro l c hb hq hk hi
  simp only [continueWith, Policy.correct, hb, hq, Nat.not_lt_zero, decide_false, Bool.false_and,
    Bool.and_false]
  cases hs : classify l.content <;> simp_all [Shape.kind?]

theorem continue_quoted_unparsed_marker : ContinueQuotedUnparsedMarker .correct := by
  intro l c hb hq hk hi hc
  simp only [continueWith, Policy.correct, hb, quotedTextSplit]
  cases hs : classify l.content <;> simp_all [Shape.kind?, Shape.isBlank, Nat.not_lt.2 hc]

theorem expandTabs_length (col : Nat) (bs : Bytes) :
    (expandTabs col bs).length + col = columnsFrom .correct col bs := by
  induction bs generalizing col with
  | nil => simp [expandTabs, columnsFrom]
  | cons b rest ih =>
    have h4 : Policy.correct.tabStop = 4 := rfl
    by_cases hb : b = tab
    · simp only [expandTabs, columnsFrom, hb, beq_self_eq_true, ite_true, List.length_append,
        List.length_replicate, h4]
      have := ih (col + (4 - col % 4))
      omega
    · have hb' : (b == tab) = false := by simpa using hb
      simp only [expandTabs, columnsFrom, hb', Bool.false_eq_true, ite_false, List.length_cons]
      have := ih (col + 1)
      omega

theorem columnsFrom_append (p : Policy) (col : Nat) (a b : Bytes) :
    columnsFrom p col (a ++ b) = columnsFrom p (columnsFrom p col a) b := by
  induction a generalizing col with
  | nil => rfl
  | cons x rest ih => simp only [List.cons_append, columnsFrom, ih]

theorem width_quote_append (q x : Bytes) :
    width (q ++ x) = columnsFrom .correct (columnsFrom .correct 0 q) x := by
  have := expandTabs_length 0 (q ++ x)
  simp only [Nat.add_zero] at this
  rw [width, this, columnsFrom_append]

theorem well_formed_parent : WellFormedParent .correct := by
  intro l parent hp
  simp only [wellFormedWith, hp, parentLeft, Policy.correct, ite_true, width_quote_append]

end AnthologyTaskLine

namespace AnthologyTaskLine

theorem isUtf8_iff (bs : Bytes) : isUtf8 bs = true ↔ bs.toByteArray.IsValidUTF8 :=
  ByteArray.validateUTF8_eq_true_iff

theorem isUtf8_nil : isUtf8 [] = true := by
  rw [isUtf8_iff]
  exact ByteArray.isValidUTF8_empty

theorem isUtf8_append {a b : Bytes} (ha : isUtf8 a = true) (hb : isUtf8 b = true) :
    isUtf8 (a ++ b) = true := by
  rw [isUtf8_iff] at *
  rw [List.toByteArray_append]
  exact ha.append hb

theorem isUtf8_char_cons (c : Char) (hc : c.utf8Size = 1) (r : Bytes) :
    isUtf8 (c.toUInt8 :: r) = isUtf8 r := by
  have h : (c.toUInt8 :: r).toByteArray = [c].utf8Encode ++ r.toByteArray := by
    rw [List.utf8Encode_singleton, String.utf8EncodeChar_eq_singleton hc, ← List.toByteArray_append]
    rfl
  apply Bool.eq_iff_iff.2
  rw [isUtf8_iff, isUtf8_iff, h]
  exact ByteArray.isValidUTF8_utf8Encode_singleton_append_iff

def asciiPiece (x : UInt8) : Bool :=
  x == 32 || x == 9 || x == 45 || x == 42 || x == 43 || x == 91 || x == 93

theorem isUtf8_ascii_cons {x : UInt8} (hx : asciiPiece x = true) (r : Bytes) :
    isUtf8 (x :: r) = isUtf8 r := by
  simp only [asciiPiece, Bool.or_eq_true, beq_iff_eq] at hx
  rcases hx with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
  · exact isUtf8_char_cons ' ' (by decide) r
  · exact isUtf8_char_cons '\t' (by decide) r
  · exact isUtf8_char_cons '-' (by decide) r
  · exact isUtf8_char_cons '*' (by decide) r
  · exact isUtf8_char_cons '+' (by decide) r
  · exact isUtf8_char_cons '[' (by decide) r
  · exact isUtf8_char_cons ']' (by decide) r

theorem isUtf8_of_ascii {bs : Bytes} (h : ∀ x ∈ bs, asciiPiece x = true) : isUtf8 bs = true := by
  induction bs with
  | nil => exact isUtf8_nil
  | cons x rest ih =>
    rw [isUtf8_ascii_cons (h x (by simp))]
    exact ih fun y hy => h y (by simp [hy])

theorem isUtf8_dropWhile_ws {bs : Bytes} (h : isUtf8 bs = true) : isUtf8 (bs.dropWhile isWs) = true := by
  induction bs with
  | nil => exact isUtf8_nil
  | cons x rest ih =>
    by_cases hx : isWs x = true
    · have ha : asciiPiece x = true := by
        simp only [isWs, space, tab, Bool.or_eq_true, beq_iff_eq] at hx
        rcases hx with rfl | rfl <;> decide
      rw [List.dropWhile_cons_of_pos hx]
      exact ih (by rwa [isUtf8_ascii_cons ha] at h)
    · rw [List.dropWhile_cons_of_neg hx]
      exact h

theorem ws_ascii {x : UInt8} (hx : isWs x = true) : asciiPiece x = true := by
  simp only [isWs, space, tab, Bool.or_eq_true, beq_iff_eq] at hx
  rcases hx with rfl | rfl <;> decide

theorem classify_indent (t : Bytes) : (classify t).indent = t.takeWhile isWs := by
  unfold classify
  generalize t.dropWhile isWs = r
  cases r with
  | nil => rfl
  | cons m am =>
    simp only [classifyRest]
    split
    · split <;> rfl
    · split <;> rfl

theorem mem_takeWhile_ws {t : Bytes} {x : UInt8} (hx : x ∈ t.takeWhile isWs) : isWs x = true := by
  induction t with
  | nil => simp at hx
  | cons y rest ih =>
    by_cases hy : isWs y = true
    · rw [List.takeWhile_cons_of_pos hy] at hx
      rcases List.mem_cons.1 hx with rfl | h
      · exact hy
      · exact ih h
    · rw [List.takeWhile_cons_of_neg hy] at hx
      simp at hx

theorem drop_takeWhile_length (t : Bytes) : t.drop (t.takeWhile isWs).length = t.dropWhile isWs := by
  have h := List.takeWhile_append_dropWhile (p := isWs) (l := t)
  calc t.drop (t.takeWhile isWs).length
      = (t.takeWhile isWs ++ t.dropWhile isWs).drop (t.takeWhile isWs).length := by rw [h]
    _ = t.dropWhile isWs := List.drop_left

theorem isUtf8_indent (t : Bytes) : isUtf8 (classify t).indent = true := by
  rw [classify_indent]
  exact isUtf8_of_ascii fun x hx => ws_ascii (mem_takeWhile_ws hx)

theorem isUtf8_drop_indent {t : Bytes} (h : isUtf8 t = true) :
    isUtf8 (t.drop (classify t).indent.length) = true := by
  rw [classify_indent, drop_takeWhile_length]
  exact isUtf8_dropWhile_ws h

end AnthologyTaskLine

namespace AnthologyTaskLine

theorem classifyRest_marker (i : Bytes) (r : Bytes) (m : UInt8) :
    (classifyRest i r).marker? = some m → asciiPiece m = true := by
  cases r with
  | nil => simp [classifyRest, Shape.marker?]
  | cons x am =>
    simp only [classifyRest]
    split
    · rename_i h
      have hx : isMarker x = true := (Bool.and_eq_true _ _ ▸ h).1
      split <;> simp only [Shape.marker?, Option.some.injEq] <;> intro e <;> subst e <;>
        simp only [isMarker, Bool.or_eq_true, beq_iff_eq] at hx <;>
        rcases hx with (rfl | rfl) | rfl <;> decide
    · split <;> simp [Shape.marker?]

theorem classify_marker {t : Bytes} {m : UInt8} (h : (classify t).marker? = some m) :
    asciiPiece m = true :=
  classifyRest_marker _ _ _ h

theorem isUtf8_openBox : isUtf8 openBox = true := isUtf8_of_ascii (by decide)

theorem isUtf8_singleton_space : isUtf8 [space] = true := isUtf8_of_ascii (by decide)

theorem continue_utf8 : ContinueUtf8 .correct := by
  intro l c hb ha hq hc ho hp
  have ht : isUtf8 l.text = true := by
    have := isUtf8_append hq hc
    rwa [Line.quote, Line.content, List.take_append_drop] at this
  have hm := isUtf8_dropWhile_ws ha
  have hi := isUtf8_indent l.content
  have hdi := isUtf8_drop_indent hc
  have hmk : ∀ m, (classify l.content).marker? = some m → isUtf8 [m, space] = true := by
    intro m h
    have := classify_marker h
    apply isUtf8_of_ascii
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact this
    · decide
  intro x hx
  by_cases hA : c < l.quoteLen
  · simp only [continueWith, Policy.correct, hA, decide_true, Bool.true_and, ite_true] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · split <;> first | exact isUtf8_nil | assumption
    · exact ht
  have hA' : (decide (c < l.quoteLen)) = false := by simpa using hA
  by_cases hB : l.block ≠ .prose
  · have hB' : (l.block != Block.prose) = true := by simpa using hB
    simp only [continueWith, Policy.correct, hA', Bool.and_false, Bool.false_eq_true, ite_false,
      hB', ite_true, Bool.true_and] at hx
    split at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      rcases hx with rfl | rfl <;> first | assumption | exact isUtf8_append hq ha
  have hB' : (l.block != Block.prose) = false := by simpa using hB
  by_cases hC : 0 < l.quoteLen ∧ (classify l.content).isBlank = true
  · simp only [continueWith, Policy.correct, hA', Bool.and_false, Bool.false_eq_true, ite_false,
      hB', hC, decide_true, Bool.true_and, ite_true] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact ho
  have hC' : (decide (0 < l.quoteLen) && (classify l.content).isBlank) = false := by
    simpa using hC
  simp only [continueWith, Policy.correct, hA', Bool.and_false, Bool.false_eq_true, ite_false,
    hB', hC', Bool.true_and, Bool.not_true, Bool.false_or] at hx
  generalize hs : classify l.content = s at hx hi hdi hmk
  cases s <;>
    simp only [Shape.indent, Shape.marker?, Shape.body, Shape.isBlank, endMarkerOnly, ite_true,
      Bool.false_and, Bool.or_false, Option.some.injEq, forall_eq'] at hi hdi hmk hx <;>
    (repeat' split at hx) <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with rfl | rfl <;>
    (repeat' apply isUtf8_append) <;>
    first
      | assumption
      | exact isUtf8_nil
      | exact isUtf8_openBox
      | exact isUtf8_singleton_space
      | exact hp _ (by assumption)

end AnthologyTaskLine

namespace AnthologyTaskLine

def work (P : Parser) (k : Kind) (lo hi : Nat) (doc : List Bytes) (m : Nat) : List Bytes :=
  (List.range m).foldl (setStep .correct P k lo hi doc) doc

theorem work_zero (P : Parser) (k : Kind) (lo hi : Nat) (doc : List Bytes) :
    work P k lo hi doc 0 = doc := rfl

theorem work_succ (P : Parser) (k : Kind) (lo hi : Nat) (doc : List Bytes) (m : Nat) :
    work P k lo hi doc (m + 1) = setStep .correct P k lo hi doc (work P k lo hi doc m) m := by
  simp [work, List.range_succ, List.foldl_append]

theorem work_length (P : Parser) (k : Kind) (lo hi : Nat) (doc : List Bytes) (m : Nat) :
    (work P k lo hi doc m).length = doc.length :=
  foldl_setStep_length _ _ _ _ _ _ _ _

theorem setLines_eq_work (P : Parser) (k : Kind) (lo hi : Nat) (doc : List Bytes) :
    setLines .correct P k lo hi doc = work P k lo hi doc doc.length := rfl

theorem setStep_eq (P : Parser) (k : Kind) (lo hi : Nat) (doc W : List Bytes) (m : Nat) :
    setStep .correct P k lo hi doc W m =
      if inSpan .correct lo hi m then
        match convertAt .correct P k W m with
        | some c => W.set m c
        | none => W
      else W := rfl

theorem setStep_get_ne {P : Parser} {k : Kind} {lo hi : Nat} {doc W : List Bytes} {m j : Nat}
    (h : m ≠ j) : (setStep .correct P k lo hi doc W m)[j]? = W[j]? := by
  rw [setStep_eq]
  split
  · split
    · rw [List.getElem?_set_ne h]
    · rfl
  · rfl

theorem work_get_ge {P : Parser} {k : Kind} {lo hi : Nat} {doc : List Bytes} {m j : Nat}
    (h : m ≤ j) : (work P k lo hi doc m)[j]? = doc[j]? := by
  induction m with
  | zero => rfl
  | succ m ih => rw [work_succ, setStep_get_ne (by omega), ih (by omega)]

theorem work_get_lt {P : Parser} {k : Kind} {lo hi : Nat} {doc : List Bytes} {m j : Nat}
    (h : j < m) : (work P k lo hi doc m)[j]? = (work P k lo hi doc (j + 1))[j]? := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hj : j = m
    · subst hj; rfl
    · rw [work_succ, setStep_get_ne (Ne.symm hj), ih (by omega)]

theorem turnDoc_getElem? (done rest : List Bytes) (i j : Nat) (hd : i ≤ done.length) :
    (turnDoc done rest i)[j]? = if j < i then done[j]? else rest[j]? := by
  unfold turnDoc
  split
  · rename_i hj
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hj]
  · rename_i hj
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
    simp only [List.length_take, Nat.min_eq_left hd]
    congr 1
    omega

theorem turnDoc_length (done rest : List Bytes) (i : Nat) (hd : i ≤ done.length)
    (hl : done.length = rest.length) : (turnDoc done rest i).length = rest.length := by
  simp [turnDoc]
  omega

theorem work_turn {P : Parser} {k : Kind} {lo hi : Nat} {doc : List Bytes} {m : Nat}
    (hm : m ≤ doc.length) :
    work P k lo hi doc m = turnDoc (work P k lo hi doc doc.length) doc m := by
  apply List.ext_getElem?
  intro j
  rw [turnDoc_getElem? _ _ _ _ (by rw [work_length]; exact hm)]
  split
  · rename_i hj
    rw [work_get_lt hj]
    by_cases hjl : j < doc.length
    · rw [work_get_lt hjl]
    · omega
  · exact work_get_ge (by omega)

theorem setLines_get {P : Parser} {k : Kind} {lo hi : Nat} {doc : List Bytes} {i : Nat}
    (h : i < doc.length) :
    let r := setLines .correct P k lo hi doc
    r[i]? = some (if inSpan .correct lo hi i then
      (convertAt .correct P k (turnDoc r doc i) i).getD doc[i] else doc[i]) := by
  intro r
  have hr : r = work P k lo hi doc doc.length := rfl
  rw [hr, work_get_lt h, work_succ, ← work_turn (Nat.le_of_lt h), setStep_eq]
  have hw : (work P k lo hi doc i)[i]? = some doc[i] := by
    rw [work_get_ge (Nat.le_refl i), List.getElem?_eq_getElem h]
  split
  · split
    · rename_i c hc
      rw [List.getElem?_set_self (by rw [work_length]; exact h), hc]
      rfl
    · rename_i hc
      rw [hw, hc]
      rfl
  · exact hw

end AnthologyTaskLine

namespace AnthologyTaskLine

theorem toggle_texts (P : Parser) (k : Kind) (doc : List Bytes) (lo hi : Nat) (caret : Nat × Nat) :
    (toggleWith .correct P k doc lo hi caret).texts =
      if spannedLacking .correct P k lo hi doc then setLines .correct P k lo hi doc
      else doc.mapIdx fun i t => if inSpan .correct lo hi i then stripAt .correct P k doc i else t :=
  rfl

theorem inSpan_iff (lo hi i : Nat) : inSpan .correct lo hi i = true ↔ lo ≤ i ∧ i ≤ hi := by
  have hz : Policy.correct.extraLines = 0 := rfl
  simp [inSpan, hz]

theorem texts_get {P : Parser} {k : Kind} {doc : List Bytes} {lo hi : Nat} {caret : Nat × Nat}
    {i : Nat} (h : i < doc.length) :
    let r := (toggleWith .correct P k doc lo hi caret).texts
    r[i]? = some (if spannedLacking .correct P k lo hi doc then
        (if inSpan .correct lo hi i then (convertAt .correct P k (turnDoc r doc i) i).getD doc[i]
          else doc[i])
      else (if inSpan .correct lo hi i then stripAt .correct P k doc i else doc[i])) := by
  intro r
  have hr : r = _ := toggle_texts P k doc lo hi caret
  split
  · rename_i hs
    simp only [hs, ite_true] at hr
    rw [hr]
    exact setLines_get h
  · rename_i hs
    simp only [hs, Bool.false_eq_true, ite_false] at hr
    rw [hr, List.getElem?_mapIdx, List.getElem?_eq_getElem h]
    rfl

theorem texts_length (P : Parser) (k : Kind) (doc : List Bytes) (lo hi : Nat) (caret : Nat × Nat) :
    (toggleWith .correct P k doc lo hi caret).texts.length = doc.length := by
  rw [toggle_texts]
  split
  · exact work_length _ _ _ _ _ _
  · simp

theorem spannedLacking_iff (P : Parser) (k : Kind) (doc : List Bytes) (lo hi : Nat) :
    spannedLacking .correct P k lo hi doc = true ↔ SpannedLacking P k doc lo hi := by
  simp only [spannedLacking, SpannedLacking, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    inSpan_iff]
  constructor
  · rintro ⟨i, hi, ⟨h1, h2⟩, h3⟩
    exact ⟨i, hi, h1, h2, h3⟩
  · rintro ⟨i, hi, h1, h2, h3⟩
    exact ⟨i, hi, ⟨h1, h2⟩, h3⟩

theorem effectiveShape_some {l : Line} {s : Shape} (h : effectiveShape .correct l = some s) :
    l.block = .prose ∧ unparsedMarker l = false ∧ s = classify l.content ∧ s.isEligible = true := by
  unfold effectiveShape at h
  simp only [Policy.correct, Bool.true_and, contentWith, ite_true] at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i h1 h2 h3
  have hb : l.block = .prose := by
    cases hl : l.block <;> simp_all
  refine ⟨hb, by simpa using h3, ?_⟩
  cases hc : classify l.content <;> simp only [hc, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> simp [Shape.isEligible]

theorem effectiveShape_of {l : Line} (hb : l.block = .prose) (hu : unparsedMarker l = false)
    (he : (classify l.content).isEligible = true) :
    effectiveShape .correct l = some (classify l.content) := by
  unfold effectiveShape
  simp only [Policy.correct, Bool.true_and, contentWith, ite_true, hb, hu]
  cases hs : classify l.content <;> simp_all [Shape.isEligible]

end AnthologyTaskLine

namespace AnthologyTaskLine

theorem lineAt_text (P : Parser) (d : List Bytes) (i : Nat) : (lineAt P d i).text = d.getD i [] := rfl

theorem quoteWith_correct (l : Line) : quoteWith .correct l = l.quote := rfl

theorem contentWith_correct (l : Line) : contentWith .correct l = l.content := rfl

theorem stripWith_kind {s : Shape} {k : Kind} (hk : s.kind? = some k) (t : Bytes) :
    stripWith .correct t s = stripped s := by
  cases s <;> simp_all [Shape.kind?, stripWith, stripped, keptIndent, Policy.correct, Shape.indent,
    Shape.body]

theorem hasKindAt_true {P : Parser} {k : Kind} {d : List Bytes} {i : Nat}
    (h : hasKindAt P k d i = true) :
    ∃ s, effectiveShape .correct (lineAt P d i) = some s ∧ s.kind? = some k := by
  unfold hasKindAt at h
  split at h
  · rename_i s hs
    refine ⟨s, hs, ?_⟩
    simpa [lacks] using h
  · simp at h

theorem stripAt_of_hasKind {P : Parser} {k : Kind} {d : List Bytes} {i : Nat}
    (h : hasKindAt P k d i = true) : stripAt .correct P k d i = strippedLine (lineAt P d i) := by
  obtain ⟨s, hs, hk⟩ := hasKindAt_true h
  obtain ⟨_, _, rfl, _⟩ := effectiveShape_some hs
  have hl : lacks k (classify (lineAt P d i).content) = false := by simp [lacks, hk]
  dsimp only [stripAt]
  rw [hs]
  simp only [hl, Bool.false_eq_true, ite_false, quoteWith_correct, contentWith_correct,
    stripWith_kind hk, strippedLine]

theorem stripAt_of_not_hasKind {P : Parser} {k : Kind} {d : List Bytes} {i : Nat}
    (h : hasKindAt P k d i = false) : stripAt .correct P k d i = d.getD i [] := by
  dsimp only [stripAt]
  unfold hasKindAt at h
  split
  · rename_i s hs
    rw [hs] at h
    simp only [Bool.not_eq_false'] at h
    simp [h, lineAt_text]
  · rfl

theorem accepts_correct (before after : Line) :
    accepts .correct before after =
      (after.parsedItem && (after.block == .prose && after.quoteLen == before.quoteLen)) := by
  simp [accepts, Policy.correct]

theorem convertAt_some {P : Parser} {k : Kind} {d : List Bytes} {i : Nat} {c : Bytes}
    (h : convertAt .correct P k d i = some c) :
    ∃ s, effectiveShape .correct (lineAt P d i) = some s ∧ lacks k s = true ∧
      c = (lineAt P d i).quote ++ setKindWith .correct k (lineAt P d i).content s ∧
      (lineAt P (d.set i c) i).parsedItem = true ∧ (lineAt P (d.set i c) i).block = .prose ∧
      (lineAt P (d.set i c) i).quoteLen = (lineAt P d i).quoteLen := by
  dsimp only [convertAt] at h
  split at h
  · rename_i s hs
    split at h
    · rename_i hl
      split at h
      · rename_i ha
        simp only [Option.some.injEq] at h
        subst h
        simp only [quoteWith_correct, contentWith_correct] at ha ⊢
        rw [accepts_correct] at ha
        simp only [Bool.and_eq_true, beq_iff_eq] at ha
        exact ⟨s, hs, hl, rfl, ha.1, ha.2.1, ha.2.2⟩
      · simp at h
    · simp at h
  · simp at h

theorem convertAt_none_of_not_eligible {P : Parser} {k : Kind} {d : List Bytes} {i : Nat}
    (h : eligibleAt P k d i = false) : convertAt .correct P k d i = none ∧ hasKindAt P k d i = false := by
  simp only [eligibleAt, Bool.or_eq_false_iff, Option.isSome_eq_false_iff] at h
  exact ⟨by simpa using h.1, h.2⟩

theorem ineligible_untouched : IneligibleUntouched .correct := by
  intro P k doc lo hi i h
  simp only
  intro he
  rw [texts_get h]
  split
  · rename_i hs
    simp only [hs, ite_true] at he
    have := (convertAt_none_of_not_eligible he).1
    split
    · rw [this]; rfl
    · rfl
  · rename_i hs
    simp only [hs, Bool.false_eq_true, ite_false] at he
    have := (convertAt_none_of_not_eligible he).2
    split
    · rw [stripAt_of_not_hasKind this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
      rfl
    · rfl

theorem selection_alignment : SelectionAlignment .correct := by
  intro P k doc lo hi
  simp only
  refine ⟨fun hs i h hlo hhi => ?_, fun hs i h hlo hhi hk => ?_⟩
  · rw [texts_get h, (spannedLacking_iff P k doc lo hi).2 hs]
    simp only [ite_true, (inSpan_iff lo hi i).2 ⟨hlo, hhi⟩]
  · have hs' : spannedLacking .correct P k lo hi doc = false := by
      cases hc : spannedLacking .correct P k lo hi doc
      · rfl
      · exact absurd ((spannedLacking_iff P k doc lo hi).1 hc) hs
    rw [texts_get h, hs']
    simp only [Bool.false_eq_true, ite_false, (inSpan_iff lo hi i).2 ⟨hlo, hhi⟩, ite_true,
      stripAt_of_hasKind hk]

end AnthologyTaskLine

namespace AnthologyTaskLine

theorem setKind_suffix (k : Kind) (t : Bytes) :
    ∃ X, setKindWith .correct k t (classify t) = X ++ (classify t).body := by
  have hsuf := classify_body_suffix t
  cases hs : classify t with
  | plain i b =>
    cases k
    · exact ⟨keptIndent .correct i ++ [dash, space] ++ openBox ++ boxGap .correct b,
        by simp [setKindWith, Shape.body]⟩
    · exact ⟨keptIndent .correct i ++ [dash, space], by simp [setKindWith, Shape.body]⟩
  | bullet i m sep b =>
    cases k
    · exact ⟨keptIndent .correct i ++ [keptMarker .correct m] ++ keptSep .correct sep ++ openBox ++
        boxGap .correct b, by simp [setKindWith, Shape.body]⟩
    · rw [hs] at hsuf
      obtain ⟨X, hX⟩ := hsuf
      exact ⟨X, by simp only [setKindWith, Shape.body] at hX ⊢; exact hX.symm⟩
  | task i m sep box gap b =>
    cases k
    · rw [hs] at hsuf
      obtain ⟨X, hX⟩ := hsuf
      exact ⟨X, by simp only [setKindWith, Shape.body] at hX ⊢; exact hX.symm⟩
    · exact ⟨keptIndent .correct i ++ [keptMarker .correct m] ++ keptSep .correct sep,
        by simp [setKindWith, Shape.body]⟩
  | _ =>
    rw [hs] at hsuf
    obtain ⟨X, hX⟩ := hsuf
    exact ⟨X, by simp only [setKindWith] at hX ⊢; exact hX.symm⟩

theorem caretAfter_same (l : Line) (col : Nat) : caretAfter .correct l l.text col = col := by
  simp [caretAfter]

theorem toggle_caret_texts {P : Parser} {k : Kind} {doc : List Bytes} {lo hi line col : Nat}
    (h : line < doc.length) :
    let r := toggleWith .correct P k doc lo hi (line, col)
    let l := lineAt P (if spannedLacking .correct P k lo hi doc then turnDoc r.texts doc line else doc) line
    ∃ t, r.texts[line]? = some t ∧
      (t = l.text ∨ ∃ X, t = X ++ (classify l.content).body) := by
  intro r l
  have hlen : line ≤ r.texts.length := by
    rw [texts_length]; exact Nat.le_of_lt h
  have hlt : l.text = doc[line] := by
    simp only [l, lineAt_text, List.getD_eq_getElem?_getD]
    split
    · rw [turnDoc_getElem? _ _ _ _ hlen, ite_eq_right_iff.2 (fun h => absurd h (Nat.lt_irrefl _)), List.getElem?_eq_getElem h]
      rfl
    · rw [List.getElem?_eq_getElem h]
      rfl
  refine ⟨_, texts_get h, ?_⟩
  split
  · rename_i hs
    have hl : l = lineAt P (turnDoc r.texts doc line) line := by simp [l, hs]
    split
    · cases hc : convertAt .correct P k (turnDoc r.texts doc line) line with
      | none => left; simp [hlt]
      | some c =>
        right
        obtain ⟨s, hsh, _, hcs, _⟩ := convertAt_some hc
        obtain ⟨_, _, rfl, _⟩ := effectiveShape_some hsh
        obtain ⟨X, hX⟩ := setKind_suffix k (lineAt P (turnDoc r.texts doc line) line).content
        refine ⟨(lineAt P (turnDoc r.texts doc line) line).quote ++ X, ?_⟩
        simp only [Option.getD_some, hcs, hX, hl, List.append_assoc]
    · left; exact hlt.symm
  · rename_i hs
    have hl : l = lineAt P doc line := by simp [l, hs]
    split
    · cases hk : hasKindAt P k doc line
      · left
        rw [stripAt_of_not_hasKind hk, hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
        rfl
      · right
        refine ⟨l.quote ++ (classify l.content).indent, ?_⟩
        rw [stripAt_of_hasKind hk, hl, strippedLine, stripped, List.append_assoc]
    · left; exact hlt.symm

theorem toggle_caret : ToggleCaret .correct := by
  intro P k doc lo hi line col t0 h0
  have h : line < doc.length := by
    rcases (List.getElem?_eq_some_iff.1 h0) with ⟨hl, _⟩
    exact hl
  obtain ⟨t, ht, hform⟩ := toggle_caret_texts (P := P) (k := k) (lo := lo) (hi := hi) (col := col) h
  simp only
  generalize hL : lineAt P (if spannedLacking .correct P k lo hi doc then
    turnDoc (toggleWith .correct P k doc lo hi (line, col)).texts doc line else doc) line = l at hform
  have hcaret : (toggleWith .correct P k doc lo hi (line, col)).caret.2 = caretAfter .correct l t col := by
    have : (toggleWith .correct P k doc lo hi (line, col)).caret.2 =
        (match doc[line]?, (toggleWith .correct P k doc lo hi (line, col)).texts[line]? with
          | some _, some t => caretAfter .correct (lineAt P (if Policy.correct.caretOnTurn &&
              Policy.correct.alignSelection && spannedLacking .correct P k lo hi doc &&
              Policy.correct.sequential then
              (toggleWith .correct P k doc lo hi (line, col)).texts.take line ++ doc.drop line
              else doc) line) t col
          | _, _ => col) := rfl
    rw [this, h0, ht]
    simp only [Policy.correct, Bool.true_and, Bool.and_true]
    rw [← hL]
    rfl
  have htexts : (toggleWith .correct P k doc lo hi (line, col)).texts.getD line [] = t := by
    simp [List.getD_eq_getElem?_getD, ht]
  rw [htexts, hcaret]
  obtain ⟨Y, hY⟩ := body_suffix_text l
  have hYl : l.text.length - (classify l.content).body.length = Y.length := by
    rw [← hY, List.length_append]; omega
  rw [hYl]
  refine ⟨rfl, fun he => by rw [he, caretAfter_same], ?_, ?_, ?_⟩ <;> intro hne <;>
    rcases hform with hform | ⟨X, rfl⟩
  · exact absurd hform hne
  · intro hs hc
    rw [caretAfter_correct l X Y col hY hne]
    simp only [hs, ↓reduceIte]
    have hlen : l.text.length = Y.length + (classify l.content).body.length := by
      rw [← hY, List.length_append]
    refine ⟨by simp only [List.length_append]; omega, ?_⟩
    rw [← hY, List.drop_append, List.drop_append,
      List.drop_eq_nil_of_le (by omega : X.length ≤ col - Y.length + X.length),
      List.drop_eq_nil_of_le hs]
    congr 2
    omega
  · exact absurd hform hne
  · intro hs
    have hn : ¬Y.length ≤ col := by omega
    rw [caretAfter_correct l X Y col hY hne]
    simp [hn]
  · exact absurd hform hne
  · intro hs
    rw [caretAfter_correct l X Y col hY hne]
    have hlen : l.text.length = Y.length + (classify l.content).body.length := by
      rw [← hY, List.length_append]
    have hp : Y.length ≤ col := by omega
    simp only [hp, ↓reduceIte, List.length_append]
    omega

end AnthologyTaskLine

namespace AnthologyTaskLine

def AllWs (i : Bytes) : Prop := ∀ x ∈ i, isWs x = true

def NoLeadWs (b : Bytes) : Prop := ∀ x ∈ b.head?, isWs x = false

theorem noLeadWs_dropWhile (b : Bytes) : NoLeadWs (b.dropWhile isWs) := by
  induction b with
  | nil => simp [NoLeadWs]
  | cons x rest ih =>
    by_cases hx : isWs x = true
    · rw [List.dropWhile_cons_of_pos hx]; exact ih
    · rw [List.dropWhile_cons_of_neg hx]
      simpa [NoLeadWs] using hx

theorem allWs_takeWhile (b : Bytes) : AllWs (b.takeWhile isWs) := fun _ hx => mem_takeWhile_ws hx

theorem takeWhile_noLead {b : Bytes} (h : NoLeadWs b) : b.takeWhile isWs = [] := by
  cases b with
  | nil => rfl
  | cons x rest =>
    have : isWs x = false := h x (by simp)
    simp [List.takeWhile_cons_of_neg, this]

theorem dropWhile_noLead {b : Bytes} (h : NoLeadWs b) : b.dropWhile isWs = b := by
  cases b with
  | nil => rfl
  | cons x rest =>
    have : isWs x = false := h x (by simp)
    simp [List.dropWhile_cons_of_neg, this]

theorem takeWhile_allWs_append {i r : Bytes} (hi : AllWs i) (hr : NoLeadWs r) :
    (i ++ r).takeWhile isWs = i ∧ (i ++ r).dropWhile isWs = r := by
  induction i with
  | nil => exact ⟨takeWhile_noLead hr, dropWhile_noLead hr⟩
  | cons x rest ih =>
    have hx : isWs x = true := hi x (by simp)
    have := ih (fun y hy => hi y (by simp [hy]))
    simp [List.takeWhile_cons_of_pos hx, List.dropWhile_cons_of_pos hx, this.1, this.2]

theorem classify_append {i r : Bytes} (hi : AllWs i) (hr : NoLeadWs r) :
    classify (i ++ r) = classifyRest i r := by
  have := takeWhile_allWs_append hi hr
  simp [classify, this.1, this.2]

theorem isWs_marker {m : UInt8} (h : isMarker m = true) : isWs m = false := by
  simp only [isMarker, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl <;> decide

theorem classify_task_form {i b : Bytes} {m : UInt8} (hi : AllWs i) (hm : isMarker m = true)
    (hb : NoLeadWs b) :
    classify (i ++ m :: space :: (openBox ++ space :: b)) = .task i m [space] openBox [space] b := by
  rw [classify_append hi (by simpa [NoLeadWs] using isWs_marker hm)]
  have hat : atBreak (space :: (openBox ++ space :: b)) = true := by simp [atBreak, isWs]
  have hsep : (openBox ++ space :: b).takeWhile isWs = [] := by
    simp [openBox, List.takeWhile_cons_of_neg, isWs, space, tab]
  have hdrop : (openBox ++ space :: b).dropWhile isWs = openBox ++ space :: b := by
    simp [openBox, List.dropWhile_cons_of_neg, isWs, space, tab]
  have hws : isWs space = true := by decide
  simp only [classifyRest, hm, hat, Bool.and_self, ite_true, List.takeWhile_cons_of_pos hws,
    List.dropWhile_cons_of_pos hws, hsep, hdrop]
  have h3 : (openBox ++ space :: b).take 3 = openBox := by simp [openBox]
  have h3' : (openBox ++ space :: b).drop 3 = space :: b := by simp [openBox]
  rw [h3, h3']
  simp [isBox, openBox, atBreak, isWs, space, tab, takeWhile_noLead hb, dropWhile_noLead hb]

theorem classify_bullet_form {i b : Bytes} {m : UInt8} (hi : AllWs i) (hm : isMarker m = true)
    (hb : NoLeadWs b) (hbox : startsWithBox b = false) :
    classify (i ++ m :: space :: b) = .bullet i m [space] b := by
  rw [classify_append hi (by simpa [NoLeadWs] using isWs_marker hm)]
  have hat : atBreak (space :: b) = true := by simp [atBreak, isWs]
  have hws : isWs space = true := by decide
  simp only [classifyRest, hm, hat, Bool.and_self, ite_true, List.takeWhile_cons_of_pos hws,
    List.dropWhile_cons_of_pos hws, takeWhile_noLead hb, dropWhile_noLead hb]
  simp only [startsWithBox] at hbox
  simp [hbox]

end AnthologyTaskLine

namespace AnthologyTaskLine

def ShapeSpec (t : Bytes) : Shape → Prop
  | .plain i b => t = i ++ b ∧ NoLeadWs b ∧ b ≠ []
  | .bullet i m sep b => t = i ++ m :: (sep ++ b) ∧ isMarker m = true ∧ NoLeadWs b
  | .task i m sep box gap b =>
    t = i ++ m :: (sep ++ (box ++ (gap ++ b))) ∧ isMarker m = true ∧ NoLeadWs b ∧ sep ≠ [] ∧
      box.length = 3
  | _ => True

theorem classify_spec (t : Bytes) : ShapeSpec t (classify t) := by
  have ht := List.takeWhile_append_dropWhile (p := isWs) (l := t)
  have hnl := noLeadWs_dropWhile t
  unfold classify
  generalize t.takeWhile isWs = i at ht
  generalize t.dropWhile isWs = r at ht hnl
  subst ht
  cases r with
  | nil => simp [classifyRest, ShapeSpec]
  | cons m am =>
    simp only [classifyRest]
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      have hsep := List.takeWhile_append_dropWhile (p := isWs) (l := am)
      split
      · rename_i hbox
        simp only [Bool.and_eq_true] at hbox
        refine ⟨?_, hc.1, noLeadWs_dropWhile _, ?_, ?_⟩
        · congr 2
          conv => lhs; rw [← hsep]
          congr 1
          conv => lhs; rw [← List.take_append_drop 3 (am.dropWhile isWs)]
          congr 1
          exact (List.takeWhile_append_dropWhile).symm
        · intro he
          cases am with
          | nil => simp [isBox] at hbox
          | cons y ys =>
            have hy : isWs y = true := by simpa [atBreak] using hc.2
            simp [List.takeWhile_cons_of_pos hy] at he
        · have h := hbox.1
          simp only [isBox, Bool.or_eq_true, beq_iff_eq] at h
          rcases h with ((h | h) | h) | h <;> rw [h] <;> rfl
      · refine ⟨?_, hc.1, noLeadWs_dropWhile _⟩
        congr 2
        exact hsep.symm
    · split
      · trivial
      · exact ⟨rfl, hnl, by simp⟩

theorem classify_noLead_body (t : Bytes) : NoLeadWs (classify t).body := by
  have := classify_spec t
  cases hs : classify t <;> rw [hs] at this <;> simp only [ShapeSpec] at this <;>
    simp only [Shape.body]
  · simp [NoLeadWs]
  · have := noLeadWs_dropWhile t
    unfold classify at hs
    revert hs
    generalize t.dropWhile isWs = r at this
    cases r with
    | nil => simp [classifyRest]
    | cons m am =>
      simp only [classifyRest]
      intro hs
      split at hs
      · split at hs <;> simp at hs
      · split at hs
        · simp only [Shape.numbered.injEq] at hs
          rw [← hs.2]
          exact this
        · simp at hs
  · exact this.2.1
  · exact this.2.2
  · exact this.2.2.1

theorem classify_allWs_indent (t : Bytes) : AllWs (classify t).indent := by
  rw [classify_indent]
  exact allWs_takeWhile t

end AnthologyTaskLine

namespace AnthologyTaskLine

theorem setKind_plain_task (t i b : Bytes) :
    setKindWith .correct .task t (.plain i b) = i ++ dash :: space :: (openBox ++ space :: b) := by
  simp [setKindWith, keptIndent, boxGap, Policy.correct]

theorem setKind_plain_bullet (t i b : Bytes) :
    setKindWith .correct .bullet t (.plain i b) = i ++ dash :: space :: b := by
  simp [setKindWith, keptIndent, Policy.correct]

theorem setKind_bullet_task (t i : Bytes) (m : UInt8) (sep b : Bytes) :
    setKindWith .correct .task t (.bullet i m sep b) = i ++ m :: space :: (openBox ++ space :: b) := by
  simp [setKindWith, keptIndent, keptMarker, keptSep, boxGap, Policy.correct]

theorem setKind_task_bullet (t i : Bytes) (m : UInt8) (sep box gap b : Bytes) :
    setKindWith .correct .bullet t (.task i m sep box gap b) = i ++ m :: space :: b := by
  simp [setKindWith, keptIndent, keptMarker, keptSep, Policy.correct]

theorem isMarker_dash : isMarker dash = true := by decide

theorem setKind_ne {k : Kind} {t : Bytes} (he : (classify t).isEligible = true)
    (hl : lacks k (classify t) = true) : setKindWith .correct k t (classify t) ≠ t := by
  have hspec := classify_spec t
  have hi := classify_allWs_indent t
  have hb := classify_noLead_body t
  intro heq
  cases hs : classify t with
  | plain i b =>
    rw [hs] at hspec heq
    obtain ⟨ht, _, _⟩ := hspec
    cases k
    · rw [setKind_plain_task] at heq
      have := congrArg List.length heq
      rw [ht] at this
      simp at this
      omega
    · rw [setKind_plain_bullet] at heq
      have := congrArg List.length heq
      rw [ht] at this
      simp at this
      omega
  | bullet i m sep b =>
    rw [hs] at hspec heq hi hb
    simp only [Shape.indent, Shape.body] at hi hb
    cases k
    · rw [setKind_bullet_task] at heq
      have := classify_task_form (m := m) hi hspec.2.1 hb
      rw [heq, hs] at this
      simp at this
    · rw [hs] at hl
      simp [lacks, Shape.kind?] at hl
  | task i m sep box gap b =>
    rw [hs] at hspec heq
    cases k
    · rw [hs] at hl
      simp [lacks, Shape.kind?] at hl
    · rw [setKind_task_bullet] at heq
      obtain ⟨ht, _, _, hsep, hbox⟩ := hspec
      have := congrArg List.length heq
      rw [ht] at this
      have : sep.length ≠ 0 := by simpa using hsep
      simp at *
      omega
  | _ => rw [hs] at he; simp [Shape.isEligible] at he

end AnthologyTaskLine

namespace AnthologyTaskLine

theorem toggle_single (P : Parser) (k : Kind) (t : Bytes) (caret : Nat × Nat) :
    (toggleWith .correct P k [t] 0 0 caret).texts =
      [if (convertAt .correct P k [t] 0).isSome then (convertAt .correct P k [t] 0).getD t
        else stripAt .correct P k [t] 0] := by
  have hlen := texts_length P k [t] 0 0 caret
  have hget := texts_get (P := P) (k := k) (doc := [t]) (lo := 0) (hi := 0) (caret := caret)
    (i := 0) (by simp)
  have hsl : spannedLacking .correct P k 0 0 [t] = (convertAt .correct P k [t] 0).isSome := by
    simp [spannedLacking, inSpan, Policy.correct]
  have hspan : inSpan .correct 0 0 0 = true := by decide
  have hturn : turnDoc (toggleWith .correct P k [t] 0 0 caret).texts [t] 0 = [t] := by
    simp [turnDoc]
  simp only [hsl, hspan, ite_true, hturn] at hget
  match h : (toggleWith .correct P k [t] 0 0 caret).texts, hlen with
  | [x], _ =>
    rw [h] at hget
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    rw [hget]
    rfl

theorem lineAt_static_self (l : Line) : lineAt (staticParser [l]) [l.text] 0 = l := by
  cases l
  simp [lineAt, staticParser]

theorem lineAt_static_other {l : Line} {c : Bytes} (hc : c ≠ l.text) :
    lineAt (staticParser [l]) [c] 0 = { l with text := c, parsedItem := l.convertsToItem } := by
  simp [lineAt, staticParser, hc]

theorem looksListed_unparsed (t : Bytes) : unparsedMarker (prose t) = false := by
  simp [unparsedMarker, prose, looksListed, Line.content]

theorem convertAt_eq {P : Parser} {k : Kind} {d : List Bytes} {i : Nat} {l : Line} {s : Shape}
    (hl : lineAt P d i = l) (hs : effectiveShape .correct l = some s) (hk : lacks k s = true)
    (ha : accepts .correct l (lineAt P (d.set i (l.quote ++ setKindWith .correct k l.content s)) i) = true) :
    convertAt .correct P k d i = some (l.quote ++ setKindWith .correct k l.content s) := by
  dsimp only [convertAt]
  rw [hl, hs]
  simp only [hk, ite_true, quoteWith_correct, contentWith_correct, ha]

theorem convert_prose {k : Kind} {t : Bytes} (he : (classify t).isEligible = true)
    (hl : lacks k (classify t) = true) :
    convertAt .correct (staticParser [prose t]) k [t] 0 = some (setKindWith .correct k t (classify t)) := by
  have hself : lineAt (staticParser [prose t]) [t] 0 = prose t := lineAt_static_self (prose t)
  have hcontent : (prose t).content = t := by simp [prose, Line.content]
  have hquote : (prose t).quote = [] := by simp [prose, Line.quote]
  have heff : effectiveShape .correct (prose t) = some (classify t) := by
    have := effectiveShape_of (l := prose t) rfl (looksListed_unparsed t) (by rw [hcontent]; exact he)
    rwa [hcontent] at this
  have hne' : setKindWith .correct k t (classify t) ≠ (prose t).text := setKind_ne he hl
  have := convertAt_eq (k := k) hself heff hl
  rw [hcontent, hquote, List.nil_append] at this
  apply this
  rw [List.set_cons_zero, lineAt_static_other hne', accepts_correct]
  simp [prose]

theorem press_once_set {k : Kind} {t : Bytes} (he : (classify t).isEligible = true)
    (hl : lacks k (classify t) = true) :
    pressOnceWith .correct k t = setKindWith .correct k t (classify t) := by
  simp only [pressOnceWith, pressLineWith, toggleLinesWith, List.map_cons, List.map_nil]
  have : (prose t).text = t := rfl
  rw [this, toggle_single, convert_prose he hl]
  rfl

theorem quote_prefix_kept : QuotePrefixKept .correct := by
  intro k l he
  simp only [eligible, eligibleAt, Bool.or_eq_true] at he
  simp only [pressLineWith, toggleLinesWith, List.map_cons, List.map_nil, toggle_single]
  have hself := lineAt_static_self l
  cases hc : convertAt .correct (staticParser [l]) k [l.text] 0 with
  | some c =>
    obtain ⟨s, hs, hl, hcs, _⟩ := convertAt_some hc
    rw [hself] at hs hcs
    obtain ⟨_, _, rfl, he'⟩ := effectiveShape_some hs
    simp only [Option.isSome_some, ite_true, Option.getD_some, List.headD_cons]
    rw [hcs, press_once_set he' hl]
  | none =>
    rw [hc] at he
    simp only [Option.isSome_none, Bool.false_eq_true, false_or] at he
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, List.headD_cons]
    rw [stripAt_of_hasKind he, hself]
    obtain ⟨s, hs, hk⟩ := hasKindAt_true he
    rw [hself] at hs
    obtain ⟨_, _, rfl, _⟩ := effectiveShape_some hs
    rw [strip_exact k l.content hk, strippedLine]

end AnthologyTaskLine

namespace AnthologyTaskLine

def setShape : Kind → Shape → Shape
  | .task, s => .task s.indent (s.marker?.getD dash) [space] openBox [space] s.body
  | .bullet, s => .bullet s.indent (s.marker?.getD dash) [space] s.body

theorem classify_setKind {k : Kind} {t : Bytes} (he : (classify t).isEligible = true)
    (hl : lacks k (classify t) = true) (hb : boxSafe k (classify t)) :
    classify (setKindWith .correct k t (classify t)) = setShape k (classify t) := by
  have hspec := classify_spec t
  have hi := classify_allWs_indent t
  have hnb := classify_noLead_body t
  cases hs : classify t with
  | plain i b =>
    rw [hs] at hi hnb
    simp only [Shape.indent, Shape.body] at hi hnb
    cases k
    · rw [setKind_plain_task, classify_task_form hi isMarker_dash hnb]
      rfl
    · rw [setKind_plain_bullet, classify_bullet_form hi isMarker_dash hnb]
      · rfl
      · rw [hs] at hb
        exact hb rfl
  | bullet i m sep b =>
    rw [hs] at hi hnb hspec
    simp only [Shape.indent, Shape.body] at hi hnb
    cases k
    · rw [setKind_bullet_task, classify_task_form hi hspec.2.1 hnb]
      rfl
    · rw [hs] at hl; simp [lacks, Shape.kind?] at hl
  | task i m sep box gap b =>
    rw [hs] at hi hnb hspec
    simp only [Shape.indent, Shape.body] at hi hnb
    cases k
    · rw [hs] at hl; simp [lacks, Shape.kind?] at hl
    · rw [setKind_task_bullet, classify_bullet_form hi hspec.2.1 hnb]
      · rfl
      · rw [hs] at hb
        exact hb rfl
  | _ => rw [hs] at he; simp [Shape.isEligible] at he

theorem set_kind_shape : SetKindShape .correct := by
  intro k t he hl hb
  simp only
  rw [press_once_set he hl, classify_setKind he hl hb]
  cases k
  · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, fun h => absurd h (by decide)⟩

theorem plain_text {t i b : Bytes} (h : classify t = .plain i b) : t = i ++ b := by
  have := classify_spec t
  rw [h] at this
  exact this.1

theorem stripped_twice {k : Kind} {t : Bytes} (he : (classify t).isEligible = true)
    (hl : lacks k (classify t) = true) (hb : boxSafe k (classify t)) :
    pressOnceWith .correct k (pressOnceWith .correct k t) = stripped (classify t) := by
  rw [press_once_set he hl]
  have hc := classify_setKind he hl hb
  have hk : (classify (setKindWith .correct k t (classify t))).kind? = some k := by
    rw [hc]; cases k <;> rfl
  rw [strip_exact k _ hk, stripped, hc]
  cases k <;> simp [setShape, stripped, Shape.indent, Shape.body]

theorem toggle_twice_strips : ToggleTwiceStrips .correct := by
  intro k t he hl hb
  exact stripped_twice he hl hb

theorem plain_round_trip : PlainRoundTrip .correct := by
  intro k t i b hp hb
  have he : (classify t).isEligible = true := by rw [hp]; rfl
  have hl : lacks k (classify t) = true := by rw [hp]; cases k <;> rfl
  rw [stripped_twice he hl hb, hp, stripped, Shape.indent, Shape.body, ← plain_text hp]

end AnthologyTaskLine

namespace AnthologyTaskLine

theorem quote_content (l : Line) : l.quote ++ l.content = l.text := List.take_append_drop _ _

theorem convert_changes {P : Parser} {k : Kind} {d : List Bytes} {i : Nat} {c : Bytes}
    (h : convertAt .correct P k d i = some c) : c ≠ (lineAt P d i).text := by
  obtain ⟨s, hs, hl, hc, _⟩ := convertAt_some h
  obtain ⟨_, _, rfl, he⟩ := effectiveShape_some hs
  intro heq
  rw [hc, ← quote_content (lineAt P d i)] at heq
  exact setKind_ne he hl (List.append_cancel_left heq)

theorem strip_changes {l : Line} {k : Kind} {s : Shape} (hs : effectiveShape .correct l = some s)
    (hk : s.kind? = some k) : strippedLine l ≠ l.text := by
  obtain ⟨_, _, rfl, _⟩ := effectiveShape_some hs
  have hspec := classify_spec l.content
  intro heq
  have hlen := congrArg List.length heq
  rw [← quote_content l, strippedLine] at hlen
  cases hc : classify l.content with
  | bullet i m sep b =>
    rw [hc] at hspec hlen
    rw [hspec.1] at hlen
    simp [stripped, Shape.indent, Shape.body] at hlen
    omega
  | task i m sep box gap b =>
    rw [hc] at hspec hlen
    rw [hspec.1] at hlen
    simp [stripped, Shape.indent, Shape.body] at hlen
    omega
  | _ => rw [hc] at hk; simp [Shape.kind?] at hk

theorem work_unchanged_or_converts {P : Parser} {k : Kind} {lo hi : Nat} {doc : List Bytes} (m : Nat) :
    work P k lo hi doc m = doc ∨ ∃ j c, j < m ∧ inSpan .correct lo hi j = true ∧
      convertAt .correct P k (work P k lo hi doc j) j = some c := by
  induction m with
  | zero => left; rfl
  | succ m ih =>
    rcases ih with h | ⟨j, c, hj, hs, hc⟩
    · by_cases hsp : inSpan .correct lo hi m = true
      · cases hc : convertAt .correct P k (work P k lo hi doc m) m with
        | none =>
          left
          rw [work_succ, setStep_eq]
          simp only [hsp, ite_true, hc]
          exact h
        | some c => right; exact ⟨m, c, by omega, hsp, hc⟩
      · left
        rw [work_succ, setStep_eq]
        simp [hsp, h]
    · right; exact ⟨j, c, by omega, hs, hc⟩

theorem no_op_iff_nothing_eligible : NoOpIffNothingEligible .correct := by
  intro P k doc lo hi
  constructor
  · intro hr i hil hlo hhi
    have hsp : inSpan .correct lo hi i = true := (inSpan_iff lo hi i).2 ⟨hlo, hhi⟩
    cases hsl : spannedLacking .correct P k lo hi doc
    · have hci : convertAt .correct P k doc i = none := by
        cases hc : convertAt .correct P k doc i with
        | none => rfl
        | some c =>
          have := (spannedLacking_iff P k doc lo hi).2 ⟨i, hil, hlo, hhi, by simp [hc]⟩
          rw [hsl] at this; simp at this
      cases hk : hasKindAt P k doc i
      · simp [eligibleAt, hci, hk]
      · exfalso
        have hg := texts_get (P := P) (k := k) (lo := lo) (hi := hi) (caret := (0, 0)) hil
        simp only [hsl, hsp, Bool.false_eq_true, ite_false, ite_true, stripAt_of_hasKind hk] at hg
        rw [hr, List.getElem?_eq_getElem hil, Option.some.injEq] at hg
        obtain ⟨s, hs, hks⟩ := hasKindAt_true hk
        apply strip_changes hs hks
        rw [← hg, lineAt_text, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil]
        rfl
    · exfalso
      obtain ⟨i0, hi0, hlo0, hhi0, hc0⟩ := (spannedLacking_iff P k doc lo hi).1 hsl
      have hconv : ∃ j c, j < doc.length ∧ inSpan .correct lo hi j = true ∧
          convertAt .correct P k (work P k lo hi doc j) j = some c := by
        rcases work_unchanged_or_converts (P := P) (k := k) (lo := lo) (hi := hi) (doc := doc) i0 with
          h | ⟨j, c, hj, hs, hc⟩
        · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hc0
          exact ⟨i0, c, hi0, (inSpan_iff lo hi i0).2 ⟨hlo0, hhi0⟩, by rw [h]; exact hc⟩
        · exact ⟨j, c, by omega, hs, hc⟩
      obtain ⟨j, c, hj, hs, hc⟩ := hconv
      have hg := texts_get (P := P) (k := k) (lo := lo) (hi := hi) (caret := (0, 0)) hj
      have hturn : turnDoc (toggleWith .correct P k doc lo hi (0, 0)).texts doc j =
          work P k lo hi doc j := by
        rw [work_turn (Nat.le_of_lt hj)]
        congr 1
        rw [toggle_texts, hsl]
        rfl
      simp only [hsl, hs, ite_true, hturn, hc, Option.getD_some] at hg
      rw [hr, List.getElem?_eq_getElem hj, Option.some.injEq] at hg
      apply convert_changes hc
      rw [← hg, lineAt_text, List.getD_eq_getElem?_getD, work_get_ge (Nat.le_refl j),
        List.getElem?_eq_getElem hj]
      rfl
  · intro hn
    have hsl : spannedLacking .correct P k lo hi doc = false := by
      cases hc : spannedLacking .correct P k lo hi doc
      · rfl
      · obtain ⟨i, hil, hlo, hhi, hci⟩ := (spannedLacking_iff P k doc lo hi).1 hc
        have := hn i hil hlo hhi
        simp [eligibleAt, hci] at this
    apply List.ext_getElem?
    intro i
    by_cases hil : i < doc.length
    · rw [texts_get hil, hsl, List.getElem?_eq_getElem hil]
      simp only [Bool.false_eq_true, ite_false]
      split
      · rename_i hsp
        obtain ⟨hlo, hhi⟩ := (inSpan_iff lo hi i).1 hsp
        have := (convertAt_none_of_not_eligible (hn i hil hlo hhi)).2
        rw [stripAt_of_not_hasKind this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil]
        rfl
      · rfl
    · rw [List.getElem?_eq_none (by rw [texts_length]; omega), List.getElem?_eq_none (by omega)]

end AnthologyTaskLine

namespace AnthologyTaskLine

theorem work_keeps_above {P : Parser} (hP : AcceptedConversionKeepsAbove P) {k : Kind}
    {lo hi : Nat} {doc : List Bytes} {i : Nat} :
    ∀ m, i < m → lineAt P (work P k lo hi doc m) i = lineAt P (work P k lo hi doc (i + 1)) i := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases he : i + 1 = m + 1
    · rw [he]
    · rw [← ih (by omega), work_succ, setStep_eq]
      split
      · split
        · rename_i c hc
          exact hP k _ m c hc i (by omega)
        · rfl
      · rfl

theorem set_mode_texts {P : Parser} {k : Kind} {doc : List Bytes} {lo hi : Nat} {caret : Nat × Nat}
    (hs : SpannedLacking P k doc lo hi) :
    (toggleWith .correct P k doc lo hi caret).texts = work P k lo hi doc doc.length := by
  rw [toggle_texts, (spannedLacking_iff P k doc lo hi).2 hs]
  rfl

theorem converted_reading {P : Parser} (hP : AcceptedConversionKeepsAbove P) {k : Kind}
    {doc : List Bytes} {lo hi : Nat} {caret : Nat × Nat} (hs : SpannedLacking P k doc lo hi) {i : Nat}
    (h : i < doc.length)
    (hne : (toggleWith .correct P k doc lo hi caret).texts[i]? ≠ some doc[i]) :
    ∃ c, inSpan .correct lo hi i = true ∧
      convertAt .correct P k (turnDoc (toggleWith .correct P k doc lo hi caret).texts doc i) i = some c ∧
      (toggleWith .correct P k doc lo hi caret).texts[i]? = some c ∧
      lineAt P (toggleWith .correct P k doc lo hi caret).texts i =
        lineAt P ((turnDoc (toggleWith .correct P k doc lo hi caret).texts doc i).set i c) i := by
  have hr := set_mode_texts (caret := caret) hs
  have hg := texts_get (P := P) (k := k) (lo := lo) (hi := hi) (caret := caret) h
  rw [(spannedLacking_iff P k doc lo hi).2 hs] at hg
  simp only [ite_true] at hg
  generalize (toggleWith .correct P k doc lo hi caret).texts = r at hr hg hne ⊢
  subst hr
  rw [← work_turn (Nat.le_of_lt h)] at hg ⊢
  split at hg
  · rename_i hsp
    cases hc : convertAt .correct P k (work P k lo hi doc i) i with
    | none => rw [hc] at hg; exact absurd hg hne
    | some c =>
      rw [hc] at hg
      refine ⟨c, hsp, rfl, hg, ?_⟩
      have hw : work P k lo hi doc (i + 1) = (work P k lo hi doc i).set i c := by
        rw [work_succ, setStep_eq]
        simp only [hsp, ite_true, hc]
      rw [work_keeps_above hP doc.length h, hw]
  · exact absurd hg hne

theorem converted_lines_are_prose_items : ConvertedLinesAreProseItems .correct := by
  intro P hP k doc lo hi hs
  simp only
  intro i h hne
  obtain ⟨c, _, hc, _, hl⟩ := converted_reading hP hs h hne
  obtain ⟨_, _, _, _, hitem, hblock, hquote⟩ := convertAt_some hc
  rw [hl]
  refine ⟨hitem, ?_⟩
  simp [KeepsReading, keepsReading, hblock, hquote]

end AnthologyTaskLine

namespace AnthologyTaskLine

theorem content_ne_nil_of_shape {l : Line} {s : Shape} (hs : effectiveShape .correct l = some s) :
    l.quoteLen < l.text.length := by
  obtain ⟨_, _, rfl, he⟩ := effectiveShape_some hs
  apply Nat.lt_of_not_le
  intro h
  have : l.content = [] := List.drop_eq_nil_of_le h
  rw [this] at he
  simp [classify, classifyRest, Shape.isEligible] at he

theorem index_lt_of_convert {P : Parser} {k : Kind} {W : List Bytes} {i : Nat} {c : Bytes}
    (hc : convertAt .correct P k W i = some c) : i < W.length := by
  obtain ⟨s, hs, _⟩ := convertAt_some hc
  have := content_ne_nil_of_shape hs
  rw [lineAt_text] at this
  apply Nat.lt_of_not_le
  intro h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h] at this
  simp at this

theorem reading_after_set {P : Parser} {k : Kind} {W D : List Bytes} {i : Nat} {c : Bytes}
    (hc : convertAt .correct P k W i = some c) (hb : boxSafe k (classify (lineAt P W i).content))
    (hD : lineAt P D i = lineAt P (W.set i c) i) :
    convertAt .correct P k D i = none ∧ hasKindAt P k D i = true ∧
      stripAt .correct P k D i = strippedLine (lineAt P W i) := by
  have hi := index_lt_of_convert hc
  obtain ⟨s, hs, hl, hcs, hitem, hblock, hquote⟩ := convertAt_some hc
  have hq := content_ne_nil_of_shape hs
  obtain ⟨_, _, rfl, he⟩ := effectiveShape_some hs
  generalize hB : lineAt P W i = b at *
  generalize hA : lineAt P (W.set i c) i = a at *
  have hat : a.text = c := by
    rw [← hA, lineAt_text, List.getD_eq_getElem?_getD, List.getElem?_set_self hi]
    rfl
  have hbq : b.quote.length = b.quoteLen := by simp [Line.quote]; omega
  have hac : a.content = setKindWith .correct k b.content (classify b.content) := by
    show a.text.drop a.quoteLen = _
    rw [hat, hcs, hquote, ← hbq, List.drop_left]
  have haq : a.quote = b.quote := by
    show a.text.take a.quoteLen = b.quote
    rw [hat, hcs, hquote, ← hbq, List.take_left]
  have hcl := classify_setKind he hl hb
  have hkind : (classify a.content).kind? = some k := by rw [hac, hcl]; cases k <;> rfl
  have heff : effectiveShape .correct a = some (classify a.content) := by
    apply effectiveShape_of hblock
    · simp [unparsedMarker, hitem]
    · rw [hac, hcl]; cases k <;> rfl
  have hhas : hasKindAt P k D i = true := by
    unfold hasKindAt
    rw [hD, heff]
    simp [lacks, hkind]
  refine ⟨?_, hhas, ?_⟩
  · dsimp only [convertAt]
    rw [hD, heff]
    simp [lacks, hkind]
  · rw [stripAt_of_hasKind hhas, hD, strippedLine, strippedLine, haq, hac, hcl]
    cases k <;> rfl

theorem second_press_strips : SecondPressStrips .correct := by
  intro P _ hK hS k doc lo hi hs
  simp only
  intro hbox hskip
  have hold := setext_skip_free_keeps_old_premise hS hs hskip
  simp only at hold
  have hr := set_mode_texts (caret := (0, 0)) hs
  have hlen : (toggle P k doc lo hi).texts.length = doc.length := texts_length P k doc lo hi (0, 0)
  have hline : ∀ i (h : i < doc.length), lo ≤ i → i ≤ hi →
      convertAt .correct P k (toggle P k doc lo hi).texts i = none ∧
      stripAt .correct P k (toggle P k doc lo hi).texts i =
        (if (toggle P k doc lo hi).texts[i]? = some doc[i] then
          stripAt .correct P k (toggle P k doc lo hi).texts i
        else strippedLine (lineAt P (turnDoc (toggle P k doc lo hi).texts doc i) i)) := by
    intro i h hlo hhi
    by_cases hsame : (toggle P k doc lo hi).texts[i]? = some doc[i]
    · simp only [hsame, ite_true, and_true]
      rw [hold i h hlo hhi hsame]
      have hg := texts_get (P := P) (k := k) (lo := lo) (hi := hi) (caret := (0, 0)) h
      rw [(spannedLacking_iff P k doc lo hi).2 hs] at hg
      simp only [ite_true, (inSpan_iff lo hi i).2 ⟨hlo, hhi⟩] at hg
      have hg' : (toggle P k doc lo hi).texts[i]? = some ((convertAt .correct P k
          (turnDoc (toggle P k doc lo hi).texts doc i) i).getD doc[i]) := hg
      cases hc : convertAt .correct P k (turnDoc (toggle P k doc lo hi).texts doc i) i with
      | none => rfl
      | some c =>
        exfalso
        rw [hc, hsame, Option.getD_some, Option.some.injEq] at hg'
        apply convert_changes hc
        rw [← hg', lineAt_text, List.getD_eq_getElem?_getD,
          turnDoc_getElem? _ _ _ _ (by rw [hlen]; exact Nat.le_of_lt h)]
        simp [List.getElem?_eq_getElem h]
    · simp only [hsame, ite_false]
      obtain ⟨c, _, hc, _, hl⟩ := converted_reading (caret := (0, 0)) hK hs h hsame
      have := reading_after_set hc (hbox i h hlo hhi) hl
      exact ⟨this.1, this.2.2⟩
  have hns : ¬ SpannedLacking P k (toggle P k doc lo hi).texts lo hi := by
    rintro ⟨i, hi', hlo, hhi, hc⟩
    rw [hlen] at hi'
    rw [(hline i hi' hlo hhi).1] at hc
    simp at hc
  refine ⟨hns, fun i h => ?_⟩
  have hns' : spannedLacking .correct P k lo hi (toggle P k doc lo hi).texts = false := by
    cases hc : spannedLacking .correct P k lo hi (toggle P k doc lo hi).texts
    · rfl
    · exact absurd ((spannedLacking_iff _ _ _ _ _).1 hc) hns
  have hg := texts_get (P := P) (k := k) (doc := (toggle P k doc lo hi).texts) (lo := lo) (hi := hi)
    (caret := (0, 0)) (by rw [hlen]; exact h)
  rw [hns'] at hg
  simp only [Bool.false_eq_true, ite_false] at hg
  have htog : toggleWith .correct P k doc lo hi = toggle P k doc lo hi := rfl
  rw [htog]
  refine hg.trans ?_
  split
  · rename_i hsp
    obtain ⟨hlo, hhi⟩ := (inSpan_iff lo hi i).1 hsp
    rw [(hline i h hlo hhi).2]
    by_cases hc : (toggle P k doc lo hi).texts[i]? = some doc[i] <;> simp [hlo, hhi, hc]
  · rename_i hsp
    have hn : ¬ (lo ≤ i ∧ i ≤ hi) := fun hh => hsp ((inSpan_iff lo hi i).2 hh)
    simp only [hn, ite_false]
    have := (only_spanned_change P k doc lo hi).2 i h (by omega)
    simp only [toggle] at this ⊢
    rw [List.getElem?_eq_getElem (by rw [texts_length]; exact h)] at this
    simpa using this

end AnthologyTaskLine

namespace AnthologyTaskLine

theorem turnDoc_set {done rest : List Bytes} {i : Nat} (hl : done.length = rest.length)
    (h : i < done.length) :
    (turnDoc done rest i).set i done[i] = turnDoc done rest (i + 1) := by
  apply List.ext_getElem?
  intro j
  rw [turnDoc_getElem? _ _ _ _ (by omega), List.getElem?_set]
  simp only [turnDoc_length _ _ _ (Nat.le_of_lt h) hl]
  split
  · rename_i hj
    subst hj
    simp [h, hl ▸ h]
  · rename_i hj
    rw [turnDoc_getElem? _ _ _ _ (by omega)]
    by_cases hji : j < i
    · simp [hji, Nat.lt_succ_of_lt hji]
    · have : ¬ j < i + 1 := by omega
      simp [hji, this]

theorem turnDoc_congr {A B rest : List Bytes} {i : Nat} (hA : i ≤ A.length) (hB : i ≤ B.length)
    (h : ∀ j, j < i → A[j]? = B[j]?) : turnDoc A rest i = turnDoc B rest i := by
  apply List.ext_getElem?
  intro j
  rw [turnDoc_getElem? _ _ _ _ hA, turnDoc_getElem? _ _ _ _ hB]
  split
  · exact h j ‹_›
  · rfl

theorem take_turnDoc {done rest : List Bytes} {i : Nat} (hl : done.length = rest.length)
    (h : i < done.length) : (turnDoc done rest (i + 1)).take (i + 1) = done.take (i + 1) := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take, List.getElem?_take]
  split
  · rename_i hj
    rw [turnDoc_getElem? _ _ _ _ (by omega)]
    simp [hj]
  · rfl

theorem parsedItem_of_hasKind {P : Parser} {k : Kind} {d : List Bytes} {i : Nat}
    (h : hasKindAt P k d i = true) :
    (lineAt P d i).parsedItem = true ∧ (lineAt P d i).block = .prose := by
  obtain ⟨s, hs, hk⟩ := hasKindAt_true h
  obtain ⟨hb, hu, rfl, _⟩ := effectiveShape_some hs
  refine ⟨?_, hb⟩
  simp only [unparsedMarker, hk, Option.isSome_some, Bool.true_and, Bool.not_eq_false'] at hu
  exact hu

theorem exists_least {Q : Nat → Prop} (n : Nat) (h : ∃ i, i < n ∧ Q i) :
    ∃ i, Q i ∧ ∀ j, j < i → ¬ Q j := by
  induction n with
  | zero => obtain ⟨i, hi, _⟩ := h; omega
  | succ n ih =>
    by_cases hn : ∃ i, i < n ∧ Q i
    · exact ih hn
    · obtain ⟨i, hi, hq⟩ := h
      refine ⟨i, hq, fun j hj hqj => hn ⟨j, by omega, hqj⟩⟩

theorem strip_then_set_restores : StripThenSetRestores .correct := by
  intro P hL k doc lo hi hns
  simp only
  intro hpre
  generalize hS : (toggle P k doc lo hi).texts = S at hpre
  have hSl : S.length = doc.length := by rw [← hS]; exact texts_length P k doc lo hi (0, 0)
  have hsl : spannedLacking .correct P k lo hi doc = false := by
    cases hc : spannedLacking .correct P k lo hi doc
    · rfl
    · exact absurd ((spannedLacking_iff P k doc lo hi).1 hc) hns
  have hSi : ∀ i (h : i < doc.length), S[i]? = some (if inSpan .correct lo hi i then
      stripAt .correct P k doc i else doc[i]) := by
    intro i h
    rw [← hS]
    show (toggleWith .correct P k doc lo hi (0, 0)).texts[i]? = _
    have := texts_get (P := P) (k := k) (lo := lo) (hi := hi) (caret := (0, 0)) h
    rw [hsl] at this
    simpa using this
  have hplain : ∀ i (h : i < doc.length), (inSpan .correct lo hi i = false ∨ hasKindAt P k doc i = false) →
      S[i]? = some doc[i] := by
    intro i h hc
    rw [hSi i h]
    rcases hc with hc | hc
    · simp [hc]
    · split
      · rw [stripAt_of_not_hasKind hc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
      · rfl
  have hconv : ∀ i (h : i < doc.length), lo ≤ i → i ≤ hi →
      convertAt .correct P k (turnDoc doc S i) i =
        if hasKindAt P k doc i then some doc[i] else none := by
    intro i h hlo hhi
    have hp := hpre i h hlo hhi
    split
    · rename_i hk
      simp only [hk, ite_true] at hp
      obtain ⟨⟨hrb, hrq, hrp, hro⟩, hkeep⟩ := hp
      have hpk := parsedItem_of_hasKind hk
      generalize hO : lineAt P doc i = o at *
      generalize hT : lineAt P (turnDoc doc S i) i = t at *
      have heff : effectiveShape .correct t = some (classify t.content) := by
        apply effectiveShape_of hrb
        · cases hc : classify t.content <;> simp_all [unparsedMarker, Shape.kind?, Shape.isPlain]
        · cases hc : classify t.content <;> simp_all [Shape.isPlain, Shape.isEligible]
      have hlk : lacks k (classify t.content) = true := by
        cases hc : classify t.content <;> simp_all [Shape.isPlain, lacks, Shape.kind?]
      obtain ⟨s, hs, _⟩ := hasKindAt_true hk
      rw [hO] at hs
      have hq := content_ne_nil_of_shape hs
      have htt : t.text = strippedLine o := by
        have hsp := (inSpan_iff lo hi i).2 ⟨hlo, hhi⟩
        rw [← hT, lineAt_text, List.getD_eq_getElem?_getD, turnDoc_getElem? _ _ _ _ (by omega)]
        simp only [Nat.lt_irrefl, ↓reduceIte, hSi i h, hsp, Option.getD_some]
        rw [stripAt_of_hasKind hk, hO]
      have htq : t.quote = o.quote := by
        show t.text.take t.quoteLen = o.quote
        rw [htt, strippedLine, hrq]
        have : o.quote.length = o.quoteLen := by simp [Line.quote]; omega
        rw [← this, List.take_left]
      have hdoc : doc[i] = o.text := by
        rw [← hO, lineAt_text, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
      have hc := convertAt_eq (k := k) hT heff hlk
      rw [htq, ← hro, ← hdoc] at hc
      apply hc
      rw [turnDoc_set (by omega) (by omega), accepts_correct]
      have hkr : keepsReading t (lineAt P (turnDoc doc S (i + 1)) i) = true := hkeep
      simp only [keepsReading, Bool.and_eq_true, beq_iff_eq] at hkr
      have hitem := hL (turnDoc doc S (i + 1)) doc i (take_turnDoc (by omega) (by omega)) hkr.1
        (by rw [hO]; exact hpk.2)
      rw [hO] at hitem
      simp [hkr.1, hkr.2, hrq, hitem, hpk.1]
    · rename_i hk
      simpa [hk] using hp
  have hsecond : (toggleWith .correct P k (toggleWith .correct P k doc lo hi).texts lo hi).texts =
      (toggleWith .correct P k S lo hi (0, 0)).texts := by
    show (toggleWith .correct P k (toggle P k doc lo hi).texts lo hi (0, 0)).texts = _
    rw [hS]
  rw [hsecond]
  by_cases hany : ∃ i, i < doc.length ∧ (lo ≤ i ∧ i ≤ hi ∧ hasKindAt P k doc i = true)
  · obtain ⟨i0, hq0, hmin⟩ := exists_least
      (Q := fun i => i < doc.length ∧ (lo ≤ i ∧ i ≤ hi ∧ hasKindAt P k doc i = true)) doc.length
      (by obtain ⟨i, hi', hq⟩ := hany; exact ⟨i, hi', hi', hq⟩)
    have hi0 := hq0.1
    have hlo0 := hq0.2.1
    have hhi0 := hq0.2.2.1
    have hk0 := hq0.2.2.2
    have hturn0 : turnDoc doc S i0 = S := by
      apply List.ext_getElem?
      intro j
      rw [turnDoc_getElem? _ _ _ _ (by omega)]
      split
      · rename_i hj
        have hjl : j < doc.length := by omega
        rw [hplain j hjl ?_, List.getElem?_eq_getElem hjl]
        by_cases hsp : inSpan .correct lo hi j = true
        · right
          obtain ⟨hlo, hhi⟩ := (inSpan_iff lo hi j).1 hsp
          cases hk : hasKindAt P k doc j
          · rfl
          · exact absurd ⟨hjl, hlo, hhi, hk⟩ (hmin j hj)
        · left; simpa using hsp
      · rfl
    have hlack : SpannedLacking P k S lo hi := by
      refine ⟨i0, by omega, hlo0, hhi0, ?_⟩
      rw [← hturn0, hconv i0 hi0 hlo0 hhi0, hk0]
      rfl
    have hall : ∀ n, n ≤ doc.length → ∀ j, j < n →
        (toggleWith .correct P k S lo hi (0, 0)).texts[j]? = doc[j]? := by
      intro n
      induction n with
      | zero => intro _ j hj; omega
      | succ n ih =>
        intro hn j hj
        by_cases hjn : j < n
        · exact ih (by omega) j hjn
        · have hjeq : j = n := by omega
          subst hjeq
          have hjl : j < doc.length := by omega
          have hg := texts_get (P := P) (k := k) (doc := S) (lo := lo) (hi := hi) (caret := (0, 0))
            (by omega : j < S.length)
          rw [(spannedLacking_iff P k S lo hi).2 hlack] at hg
          simp only [ite_true] at hg
          rw [hg, List.getElem?_eq_getElem hjl]
          have hcongr : turnDoc (toggleWith .correct P k S lo hi (0, 0)).texts S j = turnDoc doc S j :=
            turnDoc_congr (by rw [texts_length]; omega) (by omega) (fun m hm => ih (by omega) m hm)
          have hSj := hplain j hjl
          split
          · rename_i hsp
            obtain ⟨hlo, hhi⟩ := (inSpan_iff lo hi j).1 hsp
            rw [hcongr, hconv j hjl hlo hhi]
            cases hk : hasKindAt P k doc j
            · have := hSj (Or.inr hk)
              simp only [Bool.false_eq_true, ite_false, Option.getD_none]
              rw [List.getElem?_eq_getElem (by omega)] at this
              simpa using this
            · rfl
          · rename_i hsp
            have := hSj (Or.inl (by simpa using hsp))
            rw [List.getElem?_eq_getElem (by omega)] at this
            simpa using this
    apply List.ext_getElem?
    intro j
    by_cases hj : j < doc.length
    · exact hall doc.length (Nat.le_refl _) j hj
    · rw [List.getElem?_eq_none (by rw [texts_length]; omega), List.getElem?_eq_none (by omega)]
  · have hSd : S = doc := by
      apply List.ext_getElem?
      intro j
      by_cases hj : j < doc.length
      · rw [List.getElem?_eq_getElem hj]
        apply hplain j hj
        by_cases hsp : inSpan .correct lo hi j = true
        · right
          obtain ⟨hlo, hhi⟩ := (inSpan_iff lo hi j).1 hsp
          cases hk : hasKindAt P k doc j
          · rfl
          · exact absurd ⟨j, hj, hlo, hhi, hk⟩ hany
        · left; simpa using hsp
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rw [hSd]
    show (toggle P k doc lo hi).texts = doc
    rw [hS, hSd]

end AnthologyTaskLine
