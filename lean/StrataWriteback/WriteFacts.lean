import StrataWriteback.AgendaFacts
import StrataWriteback.DateFacts
import StrataWriteback.Facts

namespace StrataWriteback

open Strata StrataAgenda
open StrataParse (Span)

def ShowsTheVisibleWords (title : Bytes → TaskSyntax → Bytes) : Prop :=
  ∀ (text : Bytes) (r : TaskSyntax),
    let from_ := r.checkbox.stop
    let covers := fun (s : Span) (pos : Nat) => decide (s.start ≤ pos ∧ pos < s.stop)
    let seen := (List.range' from_ (StrataWriteback.lineStop text r.checkbox.start - from_)).filter
      (fun pos => !(r.lineTokens text).any (fun t => (meaning text t).isSome && covers t.span pos) &&
        !(r.linePriorities text).any (fun p => covers p.1 pos))
    title text r = [32].intercalate (words (seen.filterMap (fun pos => text[pos]?)))

def pieces (l : Bytes) : List Bytes :=
  l.foldr (fun c acc => if isBlank c then [] :: acc else (c :: acc.headD []) :: acc.drop 1) [[]]

theorem pieces_ne (l : Bytes) : pieces l ≠ [] := by
  cases l with
  | nil => simp [pieces]
  | cons c l => simp only [pieces, List.foldr_cons]; split <;> simp

theorem words_split (l : Bytes) : words l = (if (pieces l).headD [] = [] then [] else
    [(pieces l).headD []]) ++ ((pieces l).drop 1).filter (fun w => !w.isEmpty) := by
  show (pieces l).filter (fun w => !w.isEmpty) = _
  cases h : pieces l with
  | nil => exact absurd h (pieces_ne l)
  | cons a rest => cases a <;> simp

def spaced (ws : List Bytes) : Bytes := if ws = [] then [] else 32 :: [32].intercalate ws

theorem intercalate_first (w : Bytes) (ws : List Bytes) :
    [32].intercalate (w :: ws) = w ++ spaced ws := by
  cases ws <;> simp [spaced, List.intercalate, List.intersperse]

theorem tidy_words (l : Bytes) : (∀ gap, tidy false gap l = [32].intercalate (words l)) ∧
    tidy true true l = spaced (words l) ∧
    tidy true false l = (pieces l).headD [] ++
      spaced (((pieces l).drop 1).filter (fun w => !w.isEmpty)) := by
  induction l with
  | nil =>
    refine ⟨fun gap => ?_, ?_, ?_⟩ <;> simp [tidy, words, pieces, spaced, List.intercalate]
  | cons c l ih =>
    obtain ⟨first, after, inside⟩ := ih
    cases h : isBlank c with
    | true =>
      have skip : pieces (c :: l) = [] :: pieces l := by simp [pieces, h]
      have same : words (c :: l) = words l := by
        show (pieces (c :: l)).filter (fun w => !w.isEmpty) = (pieces l).filter (fun w => !w.isEmpty)
        simp [skip]
      refine ⟨fun gap => ?_, ?_, ?_⟩
      · rw [tidy, ite_eq_left h, first, same]
      · rw [tidy, ite_eq_left h, after, same]
      · rw [tidy, ite_eq_left h, after, skip]
        simp [words, pieces]
    | false =>
      have grow : pieces (c :: l) = (c :: (pieces l).headD []) :: (pieces l).drop 1 := by
        simp [pieces, h]
      have whole : words (c :: l) =
          (c :: (pieces l).headD []) :: ((pieces l).drop 1).filter (fun w => !w.isEmpty) := by
        rw [words_split, grow]; simp
      have no : ¬ isBlank c = true := by simp [h]
      refine ⟨fun gap => ?_, ?_, ?_⟩
      · rw [tidy, ite_eq_right no, whole, intercalate_first, inside]
        simp
      · rw [tidy, ite_eq_right no, whole, inside]
        simp [spaced, intercalate_first]
      · rw [tidy, ite_eq_right no, grow, inside]
        simp

theorem shown_bytes (text : Bytes) (keep : Nat → Bool) (n : Nat) : ∀ from_ : Nat,
    ((((text.drop from_).take n).zipIdx from_).filter (fun x => keep x.2)).map (·.1) =
      ((List.range' from_ n).filter keep).filterMap (fun pos => text[pos]?) := by
  induction n with
  | zero => intro from_; simp
  | succ n ih =>
    intro from_
    rw [List.range'_succ]
    by_cases h : from_ < text.length
    · rw [List.drop_eq_getElem_cons h, List.take_succ_cons, List.zipIdx_cons]
      cases hk : keep from_ with
      | true => simp [hk, ih, h]
      | false => simp [hk, ih]
    · have gone : text.drop from_ = [] := List.drop_of_length_le (by omega)
      have rest := ih (from_ + 1)
      rw [List.drop_of_length_le (by omega)] at rest
      simp only [List.take_nil, List.zipIdx_nil, List.filter_nil, List.map_nil] at rest
      have past : text[from_]? = none := List.getElem?_eq_none (by omega)
      simp only [gone, List.take_nil, List.zipIdx_nil, List.filter_nil, List.map_nil]
      cases hk : keep from_ with
      | true => rw [List.filter_cons_of_pos hk, List.filterMap_cons_none past, ← rest]
      | false => rw [List.filter_cons_of_neg (by simp [hk]), ← rest]

theorem title_shows_the_visible_words : ShowsTheVisibleWords title := by
  intro text r
  let hidden := ((r.lineTokens text).filter (fun t => (meaning text t).isSome)).map (·.span) ++
    (r.linePriorities text).map (·.1)
  have shown := shown_bytes text (fun pos => !hidden.any (fun s => decide (s.start ≤ pos ∧ pos < s.stop)))
    (StrataWriteback.lineStop text r.checkbox.start - r.checkbox.stop) r.checkbox.stop
  simp only [title, slice, TaskSyntax.lineStop]
  rw [(tidy_words _).1]
  refine congrArg (fun l => [32].intercalate (words l)) (shown.trans ?_)
  congr 2
  funext pos
  simp [hidden, List.any_append, List.any_map, List.any_filter, Function.comp_def]

def FindsTheOnlyMatch (find : LocateFn) : Prop :=
  ∀ (file : Bytes) (entries : List Entry) (s : Stored) (matches_ : List Entry),
    matches_ = entries.filter (fun e => decide (e.line = s.line ∧
      (file = s.seen.file → e.offset = s.offset))) →
    let certain := file = s.seen.file ∨ s.seen.lines.count s.line = 1 ∧ copies (bodyOf file) s.line = 1
    (matches_ = [] → find file entries s = .notFound) ∧
    (∀ e, matches_ = [e] → certain → find file entries s = .found e) ∧
    (matches_ ≠ [] → ¬ (certain ∧ matches_.length = 1) → find file entries s = .ambiguous)

theorem locate_finds_the_only_match : FindsTheOnlyMatch locate := by
  intro file entries s matches_ is
  dsimp only
  have many : ∀ l : List Entry, l ≠ [] → l.length ≠ 1 → toLocated l = .ambiguous := by
    intro l ne one
    match l with
    | [] => exact absurd rfl ne
    | [_] => exact absurd rfl one
    | _ :: _ :: _ => rfl
  by_cases same : file = s.seen.file
  · have eq : locate file entries s = toLocated matches_ := by
      simp only [locate, same, ite_true, is, List.filter_filter]
      congr 2
      funext e
      simp [Bool.and_comm, Bool.beq_eq_decide_eq]
    rw [eq]
    exact ⟨fun h => by rw [h]; rfl, fun e h _ => by rw [h]; rfl,
      fun ne not => many _ ne (fun one => not ⟨Or.inl same, one⟩)⟩
  · have eq : matches_ = entries.filter (fun e => e.line == s.line) := by
      rw [is]
      congr 1
      funext e
      simp [same, Bool.beq_eq_decide_eq]
    simp only [locate, same, ite_false, ← eq, false_or]
    refine ⟨fun h => by simp [h, toLocated], fun e h certain => by simp [h, certain, toLocated],
      fun ne not => ?_⟩
    by_cases certain : s.seen.lines.count s.line = 1 ∧ copies (bodyOf file) s.line = 1
    · simp [certain, many _ ne (fun one => not ⟨certain, one⟩)]
    · have : (s.seen.lines.count s.line == 1 && copies (bodyOf file) s.line == 1) = false := by
        rw [Bool.eq_false_iff]
        simpa using certain
      simp [this, ne]

theorem isLineAt_everywhere (text : Bytes) (pos : Nat) :
    IsLineAt text (lineStart text pos) (lineAt text pos) := by
  by_cases h : pos ≤ text.length
  · exact ((line_is_the_whole_line text pos).1 h).1
  · obtain ⟨start, line⟩ := (line_is_the_whole_line text pos).2 (by omega)
    rw [start, line]
    exact ((line_is_the_whole_line text text.length).1 (Nat.le_refl _)).1

theorem isLineAt_is_lineAt {text line : Bytes} {start : Nat} (h : IsLineAt text start line) :
    lineStart text start = start ∧ lineAt text start = line := by
  obtain ⟨fits, split, clean, next, first⟩ := h
  have back : (text.take start).reverse.takeWhile (fun c => !isEol c) = [] := by
    rcases first with rfl | last
    · simp
    · rw [← List.head?_reverse] at last
      cases hr : (text.take start).reverse with
      | nil => rfl
      | cons c l => rw [hr] at last; simp at last; simp [last]
  have rest : text.drop start = line ++ text.drop (start + line.length) := by
    conv => lhs; rw [split]
    rw [List.append_assoc, List.drop_left' (by simp [fits])]
  refine ⟨by simp [lineStart, back, fits, Nat.min_eq_left], ?_⟩
  rw [lineAt_pieces, back, List.reverse_nil, List.nil_append, rest,
    List.takeWhile_append_of_pos (fun c hc => List.all_eq_true.1 clean c hc)]
  cases hd : text.drop (start + line.length) with
  | nil => simp
  | cons c l => rw [hd] at next; simp at next; simp [next]

def FindsWhereTheLineStands (place : Receipt → Bytes → Option Nat) : Prop :=
  ∀ (rc : Receipt) (text : Bytes),
    (∀ at_, place rc text = some at_ → StillThere rc text at_) ∧
    (place rc text = none → ∀ at_, ¬ StillThere rc text at_)

theorem place_finds_where_the_line_stands : FindsWhereTheLineStands Receipt.place := by
  intro rc text
  have here : ∀ at_, lineStart text at_ = at_ ∧ lineAt text at_ = lineAt rc.text rc.offset →
      IsLineAt text at_ (lineAt rc.text rc.offset) := by
    rintro at_ ⟨start, line⟩
    have := isLineAt_everywhere text at_
    rwa [start, line] at this
  constructor
  · intro at_ h
    simp only [Receipt.place] at h
    split at h
    · cases h
    · rename_i count
      have count := Decidable.not_not.1 count
      split at h
      · rename_i ok
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at ok
        exact ⟨here _ ok.1, count, Or.inl ok.2⟩
      · split at h
        · rename_i ok
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq] at ok
          exact ⟨here _ ok.1, count, Or.inr ok.2⟩
        · cases h
  · rintro none at_ ⟨line, count, same⟩
    obtain ⟨start, is⟩ := isLineAt_is_lineAt line
    simp only [Receipt.place, count, ne_eq, not_true_eq_false, ite_false] at none
    have fits : at_ + (lineAt rc.text rc.offset).length ≤ text.length := by
      have len := congrArg List.length line.2.1
      have le := line.1
      simp only [List.length_append, List.length_take, List.length_drop] at len
      omega
    split at none
    · cases none
    · rename_i above
      split at none
      · cases none
      · rename_i below
        simp only [Bool.and_eq_true, beq_iff_eq] at above below
        rcases same with same | same
        · have len := congrArg List.length same
          rw [List.length_take, Nat.min_eq_left (by omega)] at len
          rw [← len] at above
          exact above ⟨⟨start, is⟩, same⟩
        · have len := congrArg List.length same
          rw [List.length_drop] at len
          have at_is : text.length - (rc.text.drop (rc.offset +
              (lineAt rc.text rc.offset).length)).length - (lineAt rc.text rc.offset).length = at_ := by
            omega
          rw [at_is] at below
          exact below ⟨⟨start, is⟩, same⟩

def InOrderWithin (text : Bytes) (edits : List Splice) : Prop :=
  (∀ e ∈ edits, e.span.start ≤ e.span.stop ∧ e.span.stop ≤ text.length) ∧
    edits.Pairwise (fun a b => a.span.stop ≤ b.span.start)

def CoversEveryEdit (cover : List Splice → Edit) : Prop :=
  ∀ (text : Bytes) (first last : Splice) (edits : List Splice), InOrderWithin text edits →
    edits.head? = some first → edits.getLast? = some last →
    (cover edits).start = first.span.start ∧
    (cover edits).start + (cover edits).oldLen = last.span.stop ∧
    ∃ new : Bytes, new.length = (cover edits).newLen ∧
      splice text edits = text.take first.span.start ++ new ++ text.drop last.span.stop

theorem slice_length (text : Bytes) {a b : Nat} (h : b ≤ text.length) :
    (slice text ⟨a, b⟩).length = b - a := by
  simp [slice]; omega

theorem spliceFrom_hull (text : Bytes) (rest : List Splice) : ∀ (s : Splice) (from_ : Nat),
    InOrderWithin text (s :: rest) →
    let last := (rest.getLast?).getD s
    let removed := ((s :: rest).map (fun x => x.span.stop - x.span.start)).sum
    let added := ((s :: rest).map (·.put.length)).sum
    ∃ new : Bytes, spliceFrom text from_ (s :: rest) =
        slice text ⟨from_, s.span.start⟩ ++ new ++ text.drop last.span.stop ∧
      new.length + removed = last.span.stop - s.span.start + added ∧
      s.span.start + removed ≤ last.span.stop := by
  induction rest with
  | nil =>
    intro s from_ ⟨fits, _⟩
    have := fits s List.mem_cons_self
    refine ⟨s.put, rfl, ?_, ?_⟩ <;> simp <;> omega
  | cons s' rest ih =>
    intro s from_ ⟨fits, ordered⟩
    rw [List.pairwise_cons] at ordered
    obtain ⟨new, eq, len, le⟩ := ih s' s.span.stop
      ⟨fun e he => fits e (List.mem_cons_of_mem _ he), ordered.2⟩
    have last : ((s' :: rest).getLast?).getD s = (rest.getLast?).getD s' := by
      rw [List.getLast?_cons]; rfl
    have a := fits s List.mem_cons_self
    have b := fits s' (by simp)
    have c := ordered.1 s' List.mem_cons_self
    have gap := slice_length text (a := s.span.stop) (b := s'.span.start) (by omega)
    dsimp only at len le ⊢
    rw [last]
    refine ⟨s.put ++ slice text ⟨s.span.stop, s'.span.start⟩ ++ new, ?_, ?_, ?_⟩
    · rw [spliceFrom, eq]; simp [List.append_assoc]
    · simp only [List.map_cons, List.sum_cons, List.length_append] at len le ⊢
      omega
    · simp only [List.map_cons, List.sum_cons] at len le ⊢
      omega

theorem hull_covers_every_edit : CoversEveryEdit hull := by
  intro text first last edits ok head tail
  cases edits with
  | nil => cases head
  | cons s rest =>
    cases head
    have is : (rest.getLast?).getD first = last := by
      rw [List.getLast?_cons] at tail
      exact Option.some.inj tail
    obtain ⟨new, eq, len, le⟩ := spliceFrom_hull text rest first 0 ok
    rw [is] at eq len le
    refine ⟨rfl, ?_, new, ?_, ?_⟩
    · simp only [hull, is]; omega
    · simp only [hull, is]; omega
    · rw [splice, eq]; simp [slice]

def PutsBackWhatWasThere (back : Bytes → List Splice → List Splice) : Prop :=
  ∀ (text : Bytes) (edits : List Splice), InOrderWithin text edits →
    splice (splice text edits) (back text edits) = text ∧
    (back text edits).map (·.put) = edits.map (fun e => slice text e.span) ∧
    (back text edits).map (fun e => e.span.stop - e.span.start) = edits.map (·.put.length)

theorem invert_spliceFrom (text : Bytes) (edits : List Splice) :
    ∀ (from_ added removed : Nat) (before : Bytes), before.length + removed = from_ + added →
    removed ≤ from_ → InOrderWithin text edits → (∀ e ∈ edits, from_ ≤ e.span.start) →
    spliceFrom (before ++ spliceFrom text from_ edits) before.length
      (invert text added removed edits) = text.drop from_ := by
  induction edits with
  | nil => intro from_ added removed before _ _ _ _; simp [invert, spliceFrom]
  | cons s rest ih =>
    intro from_ added removed before balance le ⟨fits, ordered⟩ later
    rw [List.pairwise_cons] at ordered
    have a := fits s List.mem_cons_self
    have b := later s List.mem_cons_self
    have gap := slice_length text (a := from_) (b := s.span.start) (by omega)
    have start : s.span.start + added - removed =
        (before ++ slice text ⟨from_, s.span.start⟩).length := by
      rw [List.length_append, gap]; omega
    have next := ih s.span.stop (added + s.put.length) (removed + (s.span.stop - s.span.start))
      (before ++ slice text ⟨from_, s.span.start⟩ ++ s.put)
      (by simp only [List.length_append, gap]; omega) (by omega)
      ⟨fun e he => fits e (List.mem_cons_of_mem _ he), ordered.2⟩ ordered.1
    simp only [invert, spliceFrom, start]
    have whole : before ++ (slice text ⟨from_, s.span.start⟩ ++ s.put ++
        spliceFrom text s.span.stop rest) =
        before ++ slice text ⟨from_, s.span.start⟩ ++ s.put ++ spliceFrom text s.span.stop rest := by
      simp [List.append_assoc]
    have kept : slice (before ++ slice text ⟨from_, s.span.start⟩ ++ s.put ++
        spliceFrom text s.span.stop rest) ⟨before.length,
          (before ++ slice text ⟨from_, s.span.start⟩).length⟩ = slice text ⟨from_, s.span.start⟩ := by
      have := slice_cuts_out_the_span before (slice text ⟨from_, s.span.start⟩)
        (s.put ++ spliceFrom text s.span.stop rest)
      simpa [List.append_assoc] using this
    rw [← List.length_append, whole, next, kept]
    have one : s.span.start = from_ + (s.span.start - from_) := by omega
    have two : s.span.stop = s.span.start + (s.span.stop - s.span.start) := by omega
    have second : slice text s.span ++ text.drop s.span.stop = text.drop s.span.start := by
      conv => lhs; rhs; rw [two, ← List.drop_drop]
      exact List.take_append_drop _ _
    rw [List.append_assoc, second]
    conv => lhs; rhs; rw [one, ← List.drop_drop]
    exact List.take_append_drop _ _

theorem invert_shape (text : Bytes) (edits : List Splice) : ∀ added removed : Nat,
    (invert text added removed edits).map (·.put) = edits.map (fun e => slice text e.span) ∧
      (invert text added removed edits).map (fun e => e.span.stop - e.span.start) =
        edits.map (·.put.length) := by
  induction edits with
  | nil => intro _ _; exact ⟨rfl, rfl⟩
  | cons s rest ih =>
    intro added removed
    obtain ⟨put, len⟩ := ih (added + s.put.length) (removed + (s.span.stop - s.span.start))
    exact ⟨by simp only [invert, List.map_cons, put], by
      simp only [invert, List.map_cons, len, Nat.add_sub_cancel_left]⟩

theorem invert_puts_back : PutsBackWhatWasThere (fun text edits => invert text 0 0 edits) := by
  intro text edits ok
  refine ⟨?_, (invert_shape text edits 0 0).1, (invert_shape text edits 0 0).2⟩
  have := invert_spliceFrom text edits 0 0 0 [] rfl (Nat.le_refl _) ok (fun _ _ => Nat.zero_le _)
  simpa [splice] using this

end StrataWriteback
