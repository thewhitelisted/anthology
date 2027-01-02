import AnthologyWriteback.ActedProofs

namespace AnthologyWriteback

open Anthology AnthologyAgenda
open AnthologyParse (Span)

def meaningInRange : Meaning → Prop
  | .sched d => InRange d
  | .due d => InRange d
  | .repeats rule => intervalInRange (ruleInterval rule)
  | .invalid => False

def tokenAt (start : Nat) (m : Meaning) : Token :=
  ⟨⟨start, start + (tokenText m).length⟩, ⟨start + 1, start + 1 + (nameOf m).length⟩,
    ⟨start + 2 + (nameOf m).length, start + 2 + (nameOf m).length + (argOf m).length⟩⟩

theorem token_length {m : Meaning} (valid : m ≠ .invalid) :
    (tokenText m).length = (nameOf m).length + (argOf m).length + 3 := by
  rw [token_text valid]
  simp
  omega

theorem in_range_valid {m : Meaning} (h : meaningInRange m) : m ≠ .invalid := by
  rintro rfl
  exact h

theorem slice_middle (a b c : Bytes) {i j : Nat} (hi : i = a.length) (hj : j = i + b.length) :
    slice (a ++ b ++ c) ⟨i, j⟩ = b := by
  subst hi hj
  simp [slice]

theorem byte_middle (a c : Bytes) (b : UInt8) {i : Nat} (hi : i = a.length) :
    (a ++ b :: c)[i]? = some b := by
  subst hi
  simp

theorem reads_back {m : Meaning} (h : meaningInRange m) {text : Bytes} {t : Token}
    (name : slice text t.name = nameOf m) (arg : slice text t.arg = argOf m) :
    meaning text t = some m := by
  have intervals := intervals_round_trip_proof.1
  have dates := dates_round_trip_proof.1
  unfold meaning
  rcases m with d | d | (i | i) | _
  · simp [name, arg, nameOf, argOf, dates d h]
  · simp [name, arg, nameOf, argOf, dates d h, dueName, schedName]
  · simp [name, arg, nameOf, argOf, intervals i h, dueName, schedName, everyName]
  · simp [name, arg, nameOf, argOf, intervals i h, dueName, schedName, everyName, afterName]
  · exact h.elim

theorem token_at_reads {m : Meaning} (h : meaningInRange m) (pre post : Bytes) :
    tokenOk (pre ++ tokenText m ++ post) (tokenAt pre.length m) = true ∧
      meaning (pre ++ tokenText m ++ post) (tokenAt pre.length m) = some m := by
  have valid := in_range_valid h
  have len := token_length valid
  have name : slice (pre ++ tokenText m ++ post) (tokenAt pre.length m).name = nameOf m := by
    rw [show pre ++ tokenText m ++ post = (pre ++ [64]) ++ nameOf m ++ (40 :: argOf m ++ [41] ++ post) by
      rw [token_text valid]; simp]
    exact slice_middle _ _ _ (by simp) (by simp)
  have arg : slice (pre ++ tokenText m ++ post) (tokenAt pre.length m).arg = argOf m := by
    rw [show pre ++ tokenText m ++ post = (pre ++ 64 :: nameOf m ++ [40]) ++ argOf m ++ ([41] ++ post) by
      rw [token_text valid]; simp]
    exact slice_middle _ _ _ (by simp; omega) (by simp)
  have ne : 0 < (nameOf m).length := by
    rcases m with _ | _ | (_ | _) | _ <;> first | (simp [nameOf, schedName, dueName, everyName, afterName]; done) | exact h.elim
  refine ⟨?_, reads_back h name arg⟩
  have first : (pre ++ tokenText m ++ post)[pre.length]? = some 64 := by
    rw [token_text valid, show pre ++ (64 :: nameOf m ++ 40 :: argOf m ++ [41]) ++ post =
      pre ++ 64 :: (nameOf m ++ 40 :: argOf m ++ [41] ++ post) by simp]
    exact byte_middle _ _ _ rfl
  have openAt : (pre ++ tokenText m ++ post)[pre.length + 1 + (nameOf m).length]? = some 40 := by
    rw [token_text valid, show pre ++ (64 :: nameOf m ++ 40 :: argOf m ++ [41]) ++ post =
      (pre ++ 64 :: nameOf m) ++ 40 :: (argOf m ++ [41] ++ post) by simp]
    exact byte_middle _ _ _ (by simp; omega)
  have closeAt : (pre ++ tokenText m ++ post)[pre.length + 2 + (nameOf m).length + (argOf m).length]? =
      some 41 := by
    rw [token_text valid, show pre ++ (64 :: nameOf m ++ 40 :: argOf m ++ [41]) ++ post =
      (pre ++ 64 :: nameOf m ++ 40 :: argOf m) ++ 41 :: post by simp]
    exact byte_middle _ _ _ (by simp; omega)
  have plain : (argOf m).all (fun b => !isEol b && b != 41) = true :=
    all_weaken (arg_plain m) (fun b hb => by
      simp only [plainByte, Bool.and_eq_true] at hb ⊢
      exact hb.1.1)
  simp only [tokenOk, name, arg, (name_plain m).1, plain, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  simp only [tokenAt, first, openAt, closeAt, and_true, true_and]
  omega

theorem token_bytes {text : Bytes} {t : Token} (ok : tokenOk text t = true) :
    text = text.take t.span.start ++ (64 :: slice text t.name ++ 40 :: slice text t.arg ++ [41]) ++
      text.drop t.span.stop := by
  have b := tokenOk_boundaries ok
  have c := tokenOk_bounds ok
  have cut : ∀ {i j : Nat}, i ≤ j → text.drop i = slice text ⟨i, j⟩ ++ text.drop j := by
    intro i j h
    simp only [slice]
    rw [show text.drop j = (text.drop i).drop (j - i) by rw [List.drop_drop]; congr 1; omega,
      List.take_append_drop]
  have byte : ∀ {i : Nat} {c : UInt8}, text[i]? = some c → text.drop i = c :: text.drop (i + 1) := by
    intro i c h
    obtain ⟨lt, h⟩ := List.getElem?_eq_some_iff.1 h
    rw [List.drop_eq_getElem_cons lt, h]
  conv => lhs; rw [← List.take_append_drop t.span.start text]
  rw [byte b.2.2.2.2.2.2.1, show t.span.start + 1 = t.name.start by omega, cut (j := t.name.stop) b.2.1,
    byte (show text[t.name.stop]? = some 40 by
      have := b.2.2.2.2.2.2.2.1
      rwa [show t.arg.start - 1 = t.name.stop by omega] at this),
    show t.name.stop + 1 = t.arg.start by omega, cut (j := t.arg.stop) b.2.2.2.1,
    byte b.2.2.2.2.2.2.2.2.1, show t.arg.stop + 1 = t.span.stop by omega]
  simp

theorem kind_name {text : Bytes} {t : Token} {m k : Meaning} {d : Date} (date : dateOf m = some d)
    (read : meaning text t = some k) (same : sameKind m k = true) (fits : t.arg.stop ≤ text.length) :
    slice text t.name = nameOf m ∧ t.arg.stop - t.arg.start = 10 := by
  cases m <;> cases date <;> cases k <;> first | cases same | skip
  · have := schedName_of_meaning_sched fits read
    exact ⟨this.1, this.2.2⟩
  · have := dueName_of_meaning_due fits read
    exact ⟨this.1, this.2.2⟩

theorem one_splice {text : Bytes} {x : Splice} :
    splice text [x] = text.take x.span.start ++ x.put ++ text.drop x.span.stop := by
  simp [splice, spliceFrom, slice]

def moved (x : Splice) (s : Span) : Span :=
  if x.span.stop ≤ s.start then
    ⟨s.start + x.put.length - (x.span.stop - x.span.start),
      s.stop + x.put.length - (x.span.stop - x.span.start)⟩
  else s

theorem shift_one (x : Splice) (s : Span) : shiftSpan [x] s = moved x s := by
  unfold shiftSpan moved
  by_cases h : x.span.stop ≤ s.start <;> simp [h]

theorem shift_two {x y : Splice} (s : Span) (hx : x.span.start ≤ x.span.stop)
    (hy : y.span.start ≤ y.span.stop) (order : x.span.stop ≤ y.span.start)
    (proper : s.start ≤ s.stop) : shiftSpan [x, y] s = moved x (moved y s) := by
  unfold shiftSpan moved
  by_cases h : y.span.stop ≤ s.start
  · have h' : x.span.stop ≤ s.start := by omega
    have h'' : x.span.stop ≤ s.start + y.put.length - (y.span.stop - y.span.start) := by omega
    simp [h, h', h'']
    omega
  · by_cases h' : x.span.stop ≤ s.start <;> simp [h, h']

def movedToken (x : Splice) (t : Token) : Token :=
  ⟨moved x t.span, moved x t.name, moved x t.arg⟩

def Apart (x : Splice) (s : Span) : Prop :=
  (s.start < x.span.start ∧ s.stop ≤ x.span.start) ∨ x.span.stop ≤ s.start

theorem slice_moved {text : Bytes} {x : Splice} {s : Span}
    (hx : x.span.start ≤ x.span.stop) (fits : x.span.stop ≤ text.length) (proper : s.start ≤ s.stop)
    (inside : s.stop ≤ text.length) (apart : Apart x s) :
    slice (splice text [x]) (moved x s) = slice text s := by
  rw [← shift_one]
  refine slice_splice_shiftSpan ⟨by simp; omega, by simp⟩ ?_
  simp only [clearOf, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]
  exact ⟨⟨proper, inside⟩, apart.symm⟩

theorem byte_before {text : Bytes} {x : Splice} {i : Nat} (hx : x.span.start ≤ x.span.stop)
    (fits : x.span.stop ≤ text.length) (h : i < x.span.start) :
    (splice text [x])[i]? = text[i]? := by
  rw [one_splice, List.append_assoc, List.getElem?_append_left (by simp; omega),
    List.getElem?_take_of_lt h]

theorem byte_after {text : Bytes} {x : Splice} {i : Nat} (hx : x.span.start ≤ x.span.stop)
    (fits : x.span.stop ≤ text.length) (h : x.span.stop ≤ i) :
    (splice text [x])[i + x.put.length - (x.span.stop - x.span.start)]? = text[i]? := by
  rw [one_splice, List.getElem?_append_right (by simp; omega), List.getElem?_drop]
  congr 1
  simp
  omega

theorem token_ok_moved {text : Bytes} {x : Splice} {t : Token} (hx : x.span.start ≤ x.span.stop)
    (fits : x.span.stop ≤ text.length) (ok : tokenOk text t = true)
    (apart : t.span.stop ≤ x.span.start ∨ x.span.stop ≤ t.span.start) :
    tokenOk (splice text [x]) (movedToken x t) = true ∧
      meaning (splice text [x]) (movedToken x t) = meaning text t := by
  have b := tokenOk_boundaries ok
  have c := tokenOk_bounds ok
  have name := slice_moved (s := t.name) hx fits b.2.1 (by omega) (by unfold Apart; omega)
  have arg := slice_moved (s := t.arg) hx fits b.2.2.2.1 (by omega) (by unfold Apart; omega)
  refine ⟨?_, by unfold meaning; simp only [movedToken, name, arg]⟩
  have old := ok
  simp only [tokenOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok ⊢
  simp only [movedToken, name, arg]
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := ok
  rcases apart with left | right
  · have same : ∀ s : Span, s.start < x.span.start → moved x s = s := by
      intro s h; unfold moved; rw [ite_eq_right (by omega)]
    rw [same t.span (by omega), same t.name (by omega), same t.arg (by omega),
      byte_before hx fits (by omega), byte_before hx fits (by omega), byte_before hx fits (by omega)]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  · have same : ∀ s : Span, x.span.stop ≤ s.start → moved x s =
        ⟨s.start + x.put.length - (x.span.stop - x.span.start),
          s.stop + x.put.length - (x.span.stop - x.span.start)⟩ := by
      intro s h; unfold moved; rw [ite_eq_left h]
    rw [same t.span (by omega), same t.name (by omega), same t.arg (by omega)]
    dsimp only
    rw [byte_after hx fits (by omega), byte_after hx fits (by omega), byte_after hx fits (by omega)]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩

def shownAt (text : Bytes) (r : TaskSyntax) (pos : Nat) : Bool :=
  !(r.lineTokens text).any (fun t =>
    (meaning text t).isSome && decide (t.span.start ≤ pos ∧ pos < t.span.stop)) &&
    !(r.linePriorities text).any (fun p => decide (p.1.start ≤ pos ∧ pos < p.1.stop))

def BlankFrom (text : Bytes) (r : TaskSyntax) (p : Nat) : Prop :=
  ∀ i c, p ≤ i → i < r.lineStop text → shownAt text r i = true → text[i]? = some c → isBlank c = true

inductive Spot (text : Bytes) (r : TaskSyntax) (m : Meaning) : Splice → List Token → Nat → Prop where
  | insert {p : Nat} (low : r.checkbox.stop ≤ p) (high : p ≤ r.lineStop text)
      (edge : p = r.checkbox.stop ∨ BlankFrom text r p) : Spot text r m (insertAt m p) [] (p + 1)
  | replace {t : Token} {k : Meaning} (on : r.holds text t.span = true)
      (read : meaning text t = some k) (same : sameKind m k = true) :
      Spot text r m ⟨t.span, tokenText m⟩ [t] t.span.start

structure Aim (text : Bytes) (r : TaskSyntax) (x : Splice) (m : Meaning)
    (before mid after : List Token) (at_ : Nat) : Prop where
  ok : taskOk text r = true
  range : meaningInRange m
  spot : Spot text r m x mid at_
  tokens : r.tokens = before ++ mid ++ after
  left : ∀ t ∈ before, t.span.stop ≤ x.span.start
  right : ∀ t ∈ after, x.span.stop ≤ t.span.start
  prios : ∀ p ∈ r.priorities, p.1.start ≤ p.1.stop ∧ p.1.stop ≤ text.length ∧
    (Apart x p.1 ∨ p.1.start = p.1.stop ∧ x.put.length = x.span.stop - x.span.start)

def stepped (r : TaskSyntax) (x : Splice) (m : Meaning) (before after : List Token) (at_ : Nat) :
    TaskSyntax :=
  { r with
    tokens := before ++ tokenAt at_ m :: after.map (movedToken x)
    priorities := r.priorities.map (fun p => (moved x p.1, p.2)) }

structure Edges (text : Bytes) (r : TaskSyntax) (x : Splice) (m : Meaning) (at_ : Nat) : Prop where
  line : lineOk text r = true
  box : r.checkbox.stop = r.checkbox.start + 3
  low : r.checkbox.stop ≤ x.span.start
  order : x.span.start ≤ x.span.stop
  high : x.span.stop ≤ r.lineStop text
  fits : r.lineStop text ≤ text.length
  from_ : x.span.start ≤ at_
  put : at_ + (tokenText m).length = x.span.start + x.put.length

variable {text : Bytes} {r : TaskSyntax} {x : Splice} {m : Meaning} {before mid after : List Token}
  {at_ : Nat}

theorem Aim.edges (aim : Aim text r x m before mid after at_) : Edges text r x m at_ := by
  have ok := aim.ok
  simp only [taskOk, Bool.and_eq_true] at ok
  have line := ok.1.1.1
  have inside := box_inside line
  have box := (checkbox_bounds line).2
  have spot := aim.spot
  cases spot with
  | insert low high _ =>
    exact ⟨line, box, low, Nat.le_refl _, high, inside.2, by simp [insertAt], by simp [insertAt]; omega⟩
  | @replace t k on _ _ =>
    simp only [TaskSyntax.holds, Bool.and_eq_true, decide_eq_true_eq] at on
    have tok := tokenOk_boundaries (List.all_eq_true.1 ok.1.1.2 t (by rw [aim.tokens]; simp))
    exact ⟨line, box, on.1, by dsimp only; omega, on.2, inside.2, Nat.le_refl _, rfl⟩

theorem Aim.token_ok (aim : Aim text r x m before mid after at_) {t : Token} (h : t ∈ r.tokens) :
    tokenOk text t = true := by
  have ok := aim.ok
  simp only [taskOk, Bool.and_eq_true] at ok
  exact List.all_eq_true.1 ok.1.1.2 t h

theorem put_line {m : Meaning} {mid : List Token} {x : Splice} {at_ : Nat}
    (h : Spot text r m x mid at_) : x.put.all (fun b => !isEol b) = true := by
  have text_ : (tokenText m).all (fun b => !isEol b) = true :=
    all_weaken (token_text_line m) (fun b hb => by
      simp only [lineByte, Bool.and_eq_true] at hb
      exact hb.1)
  cases h with
  | insert _ _ _ =>
    have blank : (!isEol 32) = true := by decide
    simp only [insertAt, List.all_cons, blank, text_, Bool.and_self]
  | replace _ _ _ => exact text_

theorem Aim.line_moves (aim : Aim text r x m before mid after at_) :
    lineStart (splice text [x]) r.checkbox.start = r.lineStart text ∧
      lineStop (splice text [x]) r.checkbox.start =
        r.lineStop text + x.put.length - (x.span.stop - x.span.start) := by
  have e := aim.edges
  have starts := (checkbox_bounds e.line).1
  have hstop_eq : lineStop text (r.lineStart text) = r.lineStop text := by
    show lineStop text (lineStart text r.checkbox.start) = lineStop text r.checkbox.start
    have h1 := isLineAt_everywhere text r.checkbox.start
    have h2 := isLineAt_is_lineAt h1
    rw [← lineStop_eq text (lineStart text r.checkbox.start), ← lineStop_eq text r.checkbox.start,
      h2.1, h2.2]
  have low := e.low
  have order := e.order
  have high := e.high
  have fits := e.fits
  have box := e.box
  have inside : insideLine text (r.lineStart text) [x] = true := by
    simp only [insideLine, List.isEmpty_cons, Bool.not_false, List.all_cons, List.all_nil,
      Bool.and_true, List.pairwise_singleton, decide_true, Bool.true_and, Bool.and_eq_true,
      decide_eq_true_eq, put_line aim.spot]
    omega
  have moves := splice_lineStop_of_cb (edits := [x]) e.line inside ⟨by simp; omega, by simp⟩
    (by simp; omega)
  simpa using moves

theorem Aim.next_line (aim : Aim text r x m before mid after at_) :
    (stepped r x m before after at_).lineStop (splice text [x]) =
        r.lineStop text + x.put.length - (x.span.stop - x.span.start) ∧
      (stepped r x m before after at_).lineStart (splice text [x]) = r.lineStart text :=
  ⟨aim.line_moves.2, aim.line_moves.1⟩

theorem Aim.around (aim : Aim text r x m before mid after at_) :
    ∃ pre post, splice text [x] = pre ++ tokenText m ++ post ∧ pre.length = at_ := by
  have e := aim.edges
  have low := e.low
  have order := e.order
  have high := e.high
  have fits := e.fits
  have spot := aim.spot
  cases spot with
  | @insert p _ _ _ =>
    refine ⟨text.take p ++ [32], text.drop p, ?_, ?_⟩
    · rw [one_splice]; simp [insertAt]
    · simp [insertAt] at high ⊢; omega
  | @replace t k _ _ _ =>
    refine ⟨text.take t.span.start, text.drop t.span.stop, ?_, ?_⟩
    · rw [one_splice]
    · dsimp only at order high
      simp
      omega

theorem Aim.new_token (aim : Aim text r x m before mid after at_) :
    tokenOk (splice text [x]) (tokenAt at_ m) = true ∧
      meaning (splice text [x]) (tokenAt at_ m) = some m := by
  obtain ⟨pre, post, split, len⟩ := aim.around
  rw [split, ← len]
  exact token_at_reads aim.range pre post

theorem Aim.left_same (aim : Aim text r x m before mid after at_) {t : Token} (h : t ∈ before) :
    movedToken x t = t ∧ tokenOk (splice text [x]) t = true ∧
      meaning (splice text [x]) t = meaning text t ∧
      (stepped r x m before after at_).holds (splice text [x]) t.span = r.holds text t.span := by
  have e := aim.edges
  have low := e.low
  have order := e.order
  have high := e.high
  have fits := e.fits
  have left := aim.left t h
  have ok := aim.token_ok (t := t) (by rw [aim.tokens]; simp [h])
  have b := tokenOk_boundaries ok
  have stay : ∀ s : Span, s.start < x.span.start → moved x s = s := by
    intro s h; unfold moved; rw [ite_eq_right (by omega)]
  have same : movedToken x t = t := by
    unfold movedToken
    rw [stay t.span (by omega), stay t.name (by omega), stay t.arg (by omega)]
  have moved_ := token_ok_moved order (by omega) ok (Or.inl left)
  rw [same] at moved_
  refine ⟨same, moved_.1, moved_.2, ?_⟩
  unfold TaskSyntax.holds
  rw [aim.next_line.1, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  show r.checkbox.stop ≤ _ ∧ _ ↔ _
  omega

theorem Aim.right_same (aim : Aim text r x m before mid after at_) {t : Token} (h : t ∈ after) :
    tokenOk (splice text [x]) (movedToken x t) = true ∧
      meaning (splice text [x]) (movedToken x t) = meaning text t ∧
      (stepped r x m before after at_).holds (splice text [x]) (movedToken x t).span =
        r.holds text t.span ∧
      (movedToken x t).span = ⟨t.span.start + x.put.length - (x.span.stop - x.span.start),
        t.span.stop + x.put.length - (x.span.stop - x.span.start)⟩ := by
  have e := aim.edges
  have low := e.low
  have order := e.order
  have high := e.high
  have fits := e.fits
  have right := aim.right t h
  have ok := aim.token_ok (t := t) (by rw [aim.tokens]; simp [h])
  have b := tokenOk_boundaries ok
  have moved_ := token_ok_moved order (by omega) ok (Or.inr right)
  have span : (movedToken x t).span = ⟨t.span.start + x.put.length - (x.span.stop - x.span.start),
      t.span.stop + x.put.length - (x.span.stop - x.span.start)⟩ := by
    show moved x t.span = _
    unfold moved
    rw [ite_eq_left right]
  refine ⟨moved_.1, moved_.2, ?_, span⟩
  rw [span]
  unfold TaskSyntax.holds
  rw [aim.next_line.1, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  show r.checkbox.stop ≤ _ ∧ _ ↔ _
  omega

theorem Aim.new_holds (aim : Aim text r x m before mid after at_) :
    (stepped r x m before after at_).holds (splice text [x]) (tokenAt at_ m).span = true := by
  have e := aim.edges
  have low := e.low
  have order := e.order
  have high := e.high
  have from_ := e.from_
  have put := e.put
  unfold TaskSyntax.holds
  rw [aim.next_line.1]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  show r.checkbox.stop ≤ at_ ∧ at_ + (tokenText m).length ≤ _
  omega

theorem Aim.prio_same (aim : Aim text r x m before mid after at_) {p : Span × Priority}
    (h : p ∈ r.priorities) :
    (stepped r x m before after at_).holds (splice text [x]) (moved x p.1) = r.holds text p.1 ∧
      slice (splice text [x]) (moved x p.1) = slice text p.1 := by
  have e := aim.edges
  have low := e.low
  have order := e.order
  have high := e.high
  have fits := e.fits
  obtain ⟨proper, inside, apart⟩ := aim.prios p h
  refine ⟨?_, ?_⟩
  rotate_left
  · rcases apart with apart | ⟨empty, same⟩
    · exact slice_moved order (by omega) proper inside apart
    · have none_ : ∀ (l : Bytes) (s : Span), s.start = s.stop → slice l s = [] := by
        intro l s h; simp [slice, h]
      rw [none_ _ _ empty, none_]
      unfold moved
      split <;> first | (dsimp only; omega) | omega
  unfold TaskSyntax.holds
  rw [aim.next_line.1, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  show r.checkbox.stop ≤ _ ∧ _ ↔ _
  unfold Apart at apart
  unfold moved
  by_cases h : x.span.stop ≤ p.1.start
  · rw [ite_eq_left h]; dsimp only; omega
  · rw [ite_eq_right h]; omega

theorem Aim.next_prios (aim : Aim text r x m before mid after at_) :
    (stepped r x m before after at_).linePriorities (splice text [x]) =
      (r.linePriorities text).map (fun p => (moved x p.1, p.2)) := by
  unfold TaskSyntax.linePriorities
  show (r.priorities.map _).filter _ = _
  rw [List.filter_map]
  congr 1
  exact List.filter_congr (fun p hp => (aim.prio_same hp).1)

theorem Aim.next_ok (aim : Aim text r x m before mid after at_) :
    taskOk (splice text [x]) (stepped r x m before after at_) = true := by
  have e := aim.edges
  have low := e.low
  have order := e.order
  have high := e.high
  have fits := e.fits
  have box := e.box
  have ok := aim.ok
  simp only [taskOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_, _⟩, pairs⟩, prios⟩ := ok
  have tokens : ∀ t ∈ (stepped r x m before after at_).tokens, tokenOk (splice text [x]) t = true := by
    intro t ht
    rcases List.mem_append.1 ht with h | h
    · exact (aim.left_same h).2.1
    · rcases List.mem_cons.1 h with rfl | h
      · exact aim.new_token.1
      · obtain ⟨t', h', rfl⟩ := List.mem_map.1 h
        exact (aim.right_same h').1
  have ordered : (stepped r x m before after at_).tokens.Pairwise
      (fun a b => a.span.stop ≤ b.span.start) := by
    rw [aim.tokens, List.append_assoc] at pairs
    obtain ⟨p1, p2, p3⟩ := List.pairwise_append.1 pairs
    obtain ⟨_, p4, _⟩ := List.pairwise_append.1 p2
    have from_ := e.from_
    have put := e.put
    have moves : ∀ t ∈ after.map (movedToken x), at_ + (tokenText m).length ≤ t.span.start := by
      intro t ht
      obtain ⟨t', h', rfl⟩ := List.mem_map.1 ht
      have := aim.right t' h'
      rw [(aim.right_same h').2.2.2]
      dsimp only
      omega
    refine List.pairwise_append.2 ⟨p1, List.pairwise_cons.2 ⟨moves, ?_⟩, ?_⟩
    · refine List.pairwise_map.2 (p4.imp_of_mem (fun {a b} ha hb le => ?_))
      have := aim.right a ha
      have := tokenOk_boundaries (aim.token_ok (t := a) (by rw [aim.tokens]; simp [ha]))
      rw [(aim.right_same ha).2.2.2, (aim.right_same hb).2.2.2]
      dsimp only
      omega
    · intro a ha b hb
      have := aim.left a ha
      rcases List.mem_cons.1 hb with rfl | h
      · show _ ≤ at_; omega
      · have := moves b h; omega
  simp only [taskOk, lineOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨box, ?_⟩, ?_⟩, ordered.filter _⟩, List.all_eq_true.2 tokens⟩, ordered⟩, ?_⟩
  · have line := e.line
    simp only [lineOk, Bool.and_eq_true, beq_iff_eq] at line
    have same := slice_moved (text := text) (x := x) (s := r.checkbox) order (by omega) (by omega) (by omega)
      (by unfold Apart; omega)
    rw [show moved x r.checkbox = r.checkbox by unfold moved; rw [ite_eq_right (by omega)]] at same
    exact same.trans line.1.1.2
  · exact List.all_eq_true.2 (fun t ht => tokens t (List.mem_filter.1 ht).1)
  · refine List.all_eq_true.2 (fun p hp => ?_)
    obtain ⟨p, h, rfl⟩ := List.mem_map.1 hp
    dsimp only
    rw [(aim.prio_same h).2]
    exact List.all_eq_true.1 prios p h

def shownFrom (text : Bytes) (r : TaskSyntax) (a n : Nat) : Bytes :=
  ((List.range' a n).filter (shownAt text r)).filterMap (fun pos => text[pos]?)

theorem title_shown (text : Bytes) (r : TaskSyntax) : title text r =
    [32].intercalate (words (shownFrom text r r.checkbox.stop (r.lineStop text - r.checkbox.stop))) :=
  title_shows_the_visible_words text r

theorem shown_split (text : Bytes) (r : TaskSyntax) (a n k : Nat) :
    shownFrom text r a (n + k) = shownFrom text r a n ++ shownFrom text r (a + n) k := by
  unfold shownFrom
  rw [← List.range'_append_1, List.filter_append, List.filterMap_append]

theorem shown_same {text next : Bytes} {r r' : TaskSyntax} (n : Nat) : ∀ a b : Nat,
    (∀ i < n, shownAt text r (a + i) = shownAt next r' (b + i) ∧ text[a + i]? = next[b + i]?) →
    shownFrom text r a n = shownFrom next r' b n := by
  induction n with
  | zero => intro a b _; rfl
  | succ n ih =>
    intro a b h
    have first := h 0 (by omega)
    have rest := ih (a + 1) (b + 1) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show a + (i + 1) = a + 1 + i by omega, show b + (i + 1) = b + 1 + i by omega] at this)
    simp only [Nat.add_zero] at first
    simp only [shownFrom] at rest ⊢
    rw [List.range'_succ, List.range'_succ, List.filter_cons, List.filter_cons, first.1]
    cases shownAt next r' b with
    | false => simpa using rest
    | true => simp only [ite_true, List.filterMap_cons, first.2, rest]

theorem shown_mem {text : Bytes} {r : TaskSyntax} {a n : Nat} {c : UInt8}
    (h : c ∈ shownFrom text r a n) : ∃ i, a ≤ i ∧ i < a + n ∧ shownAt text r i = true ∧
      text[i]? = some c := by
  obtain ⟨i, hi, byte⟩ := List.mem_filterMap.1 h
  obtain ⟨mem, keep⟩ := List.mem_filter.1 hi
  have := List.mem_range'_1.1 mem
  exact ⟨i, this.1, this.2, keep, byte⟩

def hidesAt (text : Bytes) (r : TaskSyntax) (pos : Nat) (t : Token) : Bool :=
  r.holds text t.span && (meaning text t).isSome &&
    decide (t.span.start ≤ pos ∧ pos < t.span.stop)

theorem shown_at (text : Bytes) (r : TaskSyntax) (pos : Nat) : shownAt text r pos =
    (!r.tokens.any (hidesAt text r pos) &&
      !(r.linePriorities text).any (fun p => decide (p.1.start ≤ pos ∧ pos < p.1.stop))) := by
  unfold shownAt TaskSyntax.lineTokens hidesAt
  rw [List.any_filter]
  simp only [Bool.and_assoc]

theorem words_drop_blanks {a b : Bytes} (blank : ∀ c ∈ b, isBlank c = true) (c : Bytes)
    (edge : b = [] ∨ a = [] ∨ ∀ x ∈ c, isBlank x = true) : words (a ++ b ++ c) = words (a ++ c) := by
  induction b with
  | nil => simp
  | cons x b ih =>
    have rest := ih (fun c h => blank c (List.mem_cons_of_mem _ h)) (by
      rcases edge with h | h | h
      · cases h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h))
    rw [← rest]
    rcases edge with h | rfl | h
    · cases h
    · simpa using words_append_blank_left x (blank x (by simp)) (b ++ c)
    · rw [List.append_assoc, List.append_assoc, List.cons_append]
      exact words_insert_blank_end a (b ++ c) x (blank x (by simp)) (fun y hy => by
        rcases List.mem_append.1 hy with h' | h'
        · exact blank y (List.mem_cons_of_mem _ h')
        · exact h y h')

theorem Aim.shown_before (aim : Aim text r x m before mid after at_) {pos : Nat}
    (h : pos < x.span.start) :
    shownAt (splice text [x]) (stepped r x m before after at_) pos = shownAt text r pos := by
  have e := aim.edges
  have order := e.order
  have from_ := e.from_
  rw [shown_at, shown_at, aim.next_prios, aim.tokens]
  show (!(before ++ tokenAt at_ m :: after.map (movedToken x)).any _ && _) = _
  rw [List.any_append, List.any_append, List.any_append, List.any_cons, List.any_map, List.any_map]
  have one : before.any (hidesAt (splice text [x]) (stepped r x m before after at_) pos) =
      before.any (hidesAt text r pos) := list_any_congr (fun t ht => by
    have same := aim.left_same ht
    unfold hidesAt
    rw [same.2.2.1, same.2.2.2])
  have two : after.any (hidesAt (splice text [x]) (stepped r x m before after at_) pos ∘ movedToken x) =
      after.any (hidesAt text r pos) := list_any_congr (fun t ht => by
    have same := aim.right_same ht
    have right := aim.right t ht
    have far : ¬ (t.span.start + x.put.length - (x.span.stop - x.span.start) ≤ pos ∧
      pos < t.span.stop + x.put.length - (x.span.stop - x.span.start)) := by omega
    have far' : ¬ (t.span.start ≤ pos ∧ pos < t.span.stop) := by omega
    simp only [Function.comp_apply, hidesAt, same.2.2.2, far, far', decide_false, Bool.and_false])
  have three : hidesAt (splice text [x]) (stepped r x m before after at_) pos (tokenAt at_ m) =
      mid.any (hidesAt text r pos) := by
    have put := e.put
    have spot := aim.spot
    unfold hidesAt
    rw [aim.new_holds, aim.new_token.2]
    cases spot with
    | @insert p _ _ _ =>
      have : ¬ (p + 1 ≤ pos ∧ pos < (tokenAt (p + 1) m).span.stop) := by
        simp [insertAt] at h; omega
      simp only [List.any_nil, tokenAt] at this ⊢
      simp only [this, decide_false, Bool.and_false]
    | @replace t k on read _ =>
      dsimp only at h order put
      have : ¬ (t.span.start ≤ pos) := by omega
      simp [tokenAt, this]
  have four : ((r.linePriorities text).any
      ((fun p => decide (p.1.start ≤ pos ∧ pos < p.1.stop)) ∘ fun p => (moved x p.1, p.2))) =
      (r.linePriorities text).any (fun p => decide (p.1.start ≤ pos ∧ pos < p.1.stop)) :=
    list_any_congr (fun p hp => by
      have apart := (aim.prios p (List.mem_filter.1 hp).1).2.2
      unfold Apart at apart
      simp only [Function.comp_apply, moved]
      by_cases h' : x.span.stop ≤ p.1.start
      · rw [ite_eq_left h', Bool.eq_iff_iff]
        simp only [decide_eq_true_eq]
        omega
      · rw [ite_eq_right h'])
  rw [one, two, three, four, Bool.or_assoc]

theorem Aim.shown_after (aim : Aim text r x m before mid after at_) {pos : Nat}
    (h : x.span.stop ≤ pos) :
    shownAt (splice text [x]) (stepped r x m before after at_)
      (pos + x.put.length - (x.span.stop - x.span.start)) = shownAt text r pos := by
  have e := aim.edges
  have order := e.order
  have from_ := e.from_
  rw [shown_at, shown_at, aim.next_prios, aim.tokens]
  show (!(before ++ tokenAt at_ m :: after.map (movedToken x)).any _ && _) = _
  rw [List.any_append, List.any_append, List.any_append, List.any_cons, List.any_map, List.any_map]
  have one : before.any (hidesAt (splice text [x]) (stepped r x m before after at_)
      (pos + x.put.length - (x.span.stop - x.span.start))) =
      before.any (hidesAt text r pos) := list_any_congr (fun t ht => by
    have left := aim.left t ht
    have far : ¬ (pos + x.put.length - (x.span.stop - x.span.start) < t.span.stop) := by omega
    have far' : ¬ (pos < t.span.stop) := by omega
    simp only [hidesAt, far, far', and_false, decide_false, Bool.and_false])
  have two : after.any (hidesAt (splice text [x]) (stepped r x m before after at_)
      (pos + x.put.length - (x.span.stop - x.span.start)) ∘ movedToken x) =
      after.any (hidesAt text r pos) := list_any_congr (fun t ht => by
    have same := aim.right_same ht
    have right := aim.right t ht
    have holds_ := same.2.2.1
    rw [same.2.2.2] at holds_
    simp only [Function.comp_apply, hidesAt, same.2.1, holds_, same.2.2.2]
    exact congrArg _ (decide_eq_decide.2 (by omega)))
  have three : hidesAt (splice text [x]) (stepped r x m before after at_)
      (pos + x.put.length - (x.span.stop - x.span.start)) (tokenAt at_ m) =
      mid.any (hidesAt text r pos) := by
    have put := e.put
    have spot := aim.spot
    have far : ¬ (pos + x.put.length - (x.span.stop - x.span.start) < at_ + (tokenText m).length) := by
      omega
    unfold hidesAt
    simp only [tokenAt, far, and_false, decide_false, Bool.and_false]
    cases spot with
    | insert _ _ _ => rfl
    | @replace t k on read _ =>
      dsimp only at h
      have : ¬ (pos < t.span.stop) := by omega
      simp [this]
  have four : ((r.linePriorities text).any
      ((fun p => decide (p.1.start ≤ pos + x.put.length - (x.span.stop - x.span.start) ∧
        pos + x.put.length - (x.span.stop - x.span.start) < p.1.stop)) ∘
          fun p => (moved x p.1, p.2))) =
      (r.linePriorities text).any (fun p => decide (p.1.start ≤ pos ∧ pos < p.1.stop)) :=
    list_any_congr (fun p hp => by
      have apart := (aim.prios p (List.mem_filter.1 hp).1).2.2
      unfold Apart at apart
      simp only [Function.comp_apply, moved]
      by_cases h' : x.span.stop ≤ p.1.start
      · rw [ite_eq_left h', Bool.eq_iff_iff]
        simp only [decide_eq_true_eq]
        omega
      · rw [ite_eq_right h', Bool.eq_iff_iff]
        simp only [decide_eq_true_eq]
        omega)
  rw [one, two, three, four, Bool.or_assoc]

theorem Aim.shown_inside (aim : Aim text r x m before mid after at_) {pos : Nat}
    (low : x.span.start ≤ pos) (high : pos < x.span.start + x.put.length)
    (shown : shownAt (splice text [x]) (stepped r x m before after at_) pos = true) :
    mid = [] ∧ (splice text [x])[pos]? = some 32 := by
  have e := aim.edges
  have put := e.put
  have order := e.order
  have inside := e.high
  have fits := e.fits
  have hidden : ¬ at_ ≤ pos := by
    intro h
    rw [shown_at] at shown
    have : (stepped r x m before after at_).tokens.any
        (hidesAt (splice text [x]) (stepped r x m before after at_) pos) = true := by
      refine List.any_eq_true.2 ⟨tokenAt at_ m, by simp [stepped], ?_⟩
      unfold hidesAt
      rw [aim.new_holds, aim.new_token.2]
      simp only [tokenAt, Option.isSome_some, Bool.and_self, Bool.true_and]
      exact decide_eq_true ⟨h, by omega⟩
    rw [this] at shown
    cases shown
  have spot := aim.spot
  cases spot with
  | @insert p _ _ _ =>
    refine ⟨rfl, ?_⟩
    have : pos = p := by simp [insertAt] at low; omega
    subst this
    rw [one_splice]
    simp only [insertAt, List.append_assoc, List.cons_append]
    exact byte_middle _ _ _ (by simp [insertAt] at inside ⊢; omega)
  | replace _ _ _ => exact absurd low hidden

theorem Aim.hidden_old (aim : Aim text r x m before mid after at_) :
    shownFrom text r x.span.start (x.span.stop - x.span.start) = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 (fun c hc => ?_)
  obtain ⟨i, low, high, shown, _⟩ := shown_mem hc
  have order := aim.edges.order
  have tokens := aim.tokens
  have spot := aim.spot
  cases spot with
  | insert _ _ _ => simp [insertAt] at low high; omega
  | @replace t k on read _ =>
    dsimp only at low high order
    rw [shown_at, tokens] at shown
    have : hidesAt text r i t = true := by
      unfold hidesAt
      rw [on, read]
      simp only [Option.isSome_some, Bool.and_self, Bool.true_and, decide_eq_true_eq]
      omega
    simp [this] at shown

theorem Aim.same_title (aim : Aim text r x m before mid after at_) :
    title (splice text [x]) (stepped r x m before after at_) = title text r := by
  have e := aim.edges
  have low := e.low
  have order := e.order
  have high := e.high
  have fits := e.fits
  rw [title_shown, title_shown, aim.next_line.1]
  show [32].intercalate (words (shownFrom _ _ r.checkbox.stop (_ - r.checkbox.stop))) = _
  congr 1
  rw [show r.lineStop text - r.checkbox.stop = (x.span.start - r.checkbox.stop) +
      ((x.span.stop - x.span.start) + (r.lineStop text - x.span.stop)) by omega,
    show r.lineStop text + x.put.length - (x.span.stop - x.span.start) - r.checkbox.stop =
      (x.span.start - r.checkbox.stop) + (x.put.length + (r.lineStop text - x.span.stop)) by omega,
    shown_split, shown_split, shown_split, shown_split,
    show r.checkbox.stop + (x.span.start - r.checkbox.stop) = x.span.start by omega,
    aim.hidden_old, List.nil_append, ← List.append_assoc]
  have one : shownFrom (splice text [x]) (stepped r x m before after at_) r.checkbox.stop
      (x.span.start - r.checkbox.stop) =
      shownFrom text r r.checkbox.stop (x.span.start - r.checkbox.stop) :=
    shown_same _ _ _ (fun i hi => ⟨aim.shown_before (by omega), byte_before order (by omega) (by omega)⟩)
  have three : shownFrom (splice text [x]) (stepped r x m before after at_)
      (x.span.start + x.put.length) (r.lineStop text - x.span.stop) =
      shownFrom text r (x.span.start + (x.span.stop - x.span.start)) (r.lineStop text - x.span.stop) :=
    shown_same _ _ _ (fun i hi => by
      have at1 := aim.shown_after (pos := x.span.stop + i) (by omega)
      have at2 := byte_after (text := text) (x := x) (i := x.span.stop + i) order (by omega) (by omega)
      rw [show x.span.stop + i + x.put.length - (x.span.stop - x.span.start) =
        x.span.start + x.put.length + i by omega] at at1 at2
      rw [show x.span.start + (x.span.stop - x.span.start) + i = x.span.stop + i by omega]
      exact ⟨at1, at2⟩)
  rw [one, three]
  refine words_drop_blanks (fun c hc => ?_) _ ?_
  · obtain ⟨i, a, b, shown, byte⟩ := shown_mem hc
    have := (aim.shown_inside a b shown).2
    rw [this] at byte
    cases byte
    decide
  · cases hmid : mid with
    | cons t rest =>
      refine Or.inl (List.eq_nil_iff_forall_not_mem.2 (fun c hc => ?_))
      obtain ⟨i, a, b, shown, _⟩ := shown_mem hc
      have := (aim.shown_inside a b shown).1
      rw [hmid] at this
      cases this
    | nil =>
      have spot := aim.spot
      rw [hmid] at spot
      cases spot with
      | @insert p _ _ edge =>
        refine Or.inr (edge.imp (fun h => ?_) (fun h => ?_))
        · subst h
          simp [insertAt, shownFrom]
        · intro c hc
          obtain ⟨i, a, b, shown, byte⟩ := shown_mem hc
          simp only [insertAt] at a b high
          exact h i c (by omega) (by omega) shown byte

theorem Aim.blank_stays (aim : Aim text r x m before mid after at_) {p : Nat}
    (h : p ≤ x.span.start) (blank : BlankFrom text r p) :
    BlankFrom (splice text [x]) (stepped r x m before after at_) p := by
  have e := aim.edges
  have order := e.order
  have high := e.high
  have fits := e.fits
  intro i c low stop shown byte
  rw [aim.next_line.1] at stop
  by_cases first : i < x.span.start
  · rw [aim.shown_before first] at shown
    rw [byte_before order (by omega) first] at byte
    exact blank i c low (by omega) shown byte
  · by_cases second : i < x.span.start + x.put.length
    · rw [(aim.shown_inside (by omega) second shown).2] at byte
      cases byte
      decide
    · obtain ⟨j, rfl, hj⟩ : ∃ j, i = j + x.put.length - (x.span.stop - x.span.start) ∧
          x.span.stop ≤ j := ⟨i + (x.span.stop - x.span.start) - x.put.length, by omega, by omega⟩
      rw [aim.shown_after hj] at shown
      rw [byte_after order (by omega) hj] at byte
      exact blank j c (by omega) (by omega) shown byte

end AnthologyWriteback
