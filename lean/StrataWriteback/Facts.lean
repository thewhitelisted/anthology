import StrataAgenda.Pure
import StrataWriteback.Spec

namespace StrataWriteback

open Strata StrataAgenda
open StrataParse (Span)

def SplitsOffTheBom (head body : Bytes → Bytes) : Prop :=
  ∀ text : Bytes,
    (¬ [239, 187, 191] <+: text → head text = [] ∧ body text = text) ∧
    head ([239, 187, 191] ++ text) = [239, 187, 191] ∧ body ([239, 187, 191] ++ text) = text

theorem splits_off_the_bom : SplitsOffTheBom bomOf bodyOf := by
  intro text
  have with_bom : bomOf ([239, 187, 191] ++ text) = [239, 187, 191] := by
    simp [bomOf, bom, List.isPrefixOf]
  refine ⟨fun h => ?_, with_bom, by unfold bodyOf; rw [with_bom]; rfl⟩
  have none : bomOf text = [] := by
    unfold bomOf
    rw [ite_eq_right]
    exact fun hp => h (List.isPrefixOf_iff_prefix.1 hp)
  exact ⟨none, by simp [bodyOf, none]⟩

def IsEncodedText (valid : Bytes → Bool) : Prop :=
  ∀ file : Bytes, valid file = true ↔ ∃ chars : List Char, file = chars.flatMap String.utf8EncodeChar

theorem utf8_is_encoded_text : IsEncodedText isUtf8 := by
  intro file
  unfold isUtf8
  rw [ByteArray.validateUTF8_eq_true_iff]
  constructor
  · rintro ⟨chars, h⟩
    refine ⟨chars, ?_⟩
    have := congrArg (fun x => x.data.toList) h
    simpa [List.utf8Encode] using this
  · rintro ⟨chars, rfl⟩
    exact ⟨chars, by simp [List.utf8Encode]⟩

def NoLineEnding (line : Bytes) : Prop := ∀ c ∈ line, c ≠ 10 ∧ c ≠ 13

def LinesEndAtLineEndings (lines : Bytes → List Bytes) : Prop :=
  ∀ line : Bytes, NoLineEnding line →
    lines line = [line] ∧
    ∀ rest : Bytes, lines (line ++ 10 :: rest) = line :: lines rest ∧
      lines (line ++ 13 :: rest) = line :: lines rest

theorem linesOf_eol {c : UInt8} (h : isEol c = true) (text : Bytes) :
    linesOf (c :: text) = [] :: linesOf text := by
  simp [linesOf, h]

theorem linesOf_other {c : UInt8} (h : isEol c = false) (text : Bytes) :
    linesOf (c :: text) = (c :: (linesOf text).headD []) :: (linesOf text).drop 1 := by
  simp [linesOf, h]

theorem lines_end_at_line_endings : LinesEndAtLineEndings linesOf := by
  intro line
  induction line with
  | nil => intro _; exact ⟨rfl, fun rest => ⟨linesOf_eol rfl rest, linesOf_eol rfl rest⟩⟩
  | cons c line ih =>
    intro h
    obtain ⟨one, more⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hc : isEol c = false := by
      have := h c List.mem_cons_self
      simp [isEol, this.1, this.2]
    refine ⟨by rw [linesOf_other hc, one]; rfl, fun rest => ⟨?_, ?_⟩⟩
    · rw [List.cons_append, linesOf_other hc, (more rest).1]; rfl
    · rw [List.cons_append, linesOf_other hc, (more rest).2]; rfl

def CountsWholeLines (count : Bytes → Bytes → Nat) : Prop :=
  ∀ line wanted : Bytes, NoLineEnding line →
    count line wanted = (if line = wanted then 1 else 0) ∧
    ∀ rest : Bytes,
      count (line ++ 10 :: rest) wanted = (if line = wanted then 1 else 0) + count rest wanted ∧
      count (line ++ 13 :: rest) wanted = (if line = wanted then 1 else 0) + count rest wanted

theorem copies_counts_whole_lines : CountsWholeLines copies := by
  intro line wanted h
  obtain ⟨one, more⟩ := lines_end_at_line_endings line h
  refine ⟨?_, fun rest => ⟨?_, ?_⟩⟩
  · simp [copies, one, List.count_singleton]
  · simp only [copies, (more rest).1, List.count_cons, beq_iff_eq]; omega
  · simp only [copies, (more rest).2, List.count_cons, beq_iff_eq]; omega

theorem slice_pieces (text : Bytes) (pos : Nat) (a : Nat) (ha : a ≤ min pos text.length) (c : Nat) :
    slice text ⟨min pos text.length - a, min pos text.length + c⟩ =
      (text.take pos).drop ((text.take pos).length - a) ++ (text.drop pos).take c := by
  unfold slice
  by_cases h : pos ≤ text.length
  · rw [Nat.min_eq_left h] at ha ⊢
    have split : text = text.take pos ++ text.drop pos := (List.take_append_drop pos text).symm
    have len : (text.take pos).length = pos := by simp [h]
    conv => lhs; rw [split]
    simp only
    have le : pos - a ≤ (text.take pos).length := by omega
    have total : pos + c - (pos - a) = a + c := by omega
    have left : ((text.take pos).drop (pos - a)).length = a := by rw [List.length_drop, len]; omega
    rw [List.drop_append_of_le_length le, total, List.take_append, left,
      List.take_of_length_le (by omega), len, Nat.add_sub_cancel_left]
  · have h' : text.length ≤ pos := by omega
    rw [Nat.min_eq_right h'] at ha ⊢
    rw [List.take_of_length_le h', List.drop_of_length_le h', List.take_nil, List.append_nil]
    exact List.take_of_length_le (by simp; omega)

theorem drop_takeWhile_reverse (p : UInt8 → Bool) (l : Bytes) :
    l.drop (l.length - (l.reverse.takeWhile p).length) = (l.reverse.takeWhile p).reverse := by
  have h : l.reverse.takeWhile p = l.reverse.take (l.reverse.takeWhile p).length :=
    (List.prefix_iff_eq_take.1 (List.takeWhile_prefix p))
  conv => rhs; rw [h]
  rw [List.take_reverse, List.reverse_reverse]

theorem takeWhile_length_le (p : UInt8 → Bool) (l : Bytes) : (l.takeWhile p).length ≤ l.length :=
  (List.takeWhile_sublist p).length_le

theorem lineStart_le (text : Bytes) (pos : Nat) : lineStart text pos ≤ min pos text.length := by
  simp only [lineStart, List.length_take]; omega

theorem lineAt_pieces (text : Bytes) (pos : Nat) :
    lineAt text pos = ((text.take pos).reverse.takeWhile (fun c => !isEol c)).reverse ++
      (text.drop pos).takeWhile (fun c => !isEol c) := by
  have back := takeWhile_length_le (fun c => !isEol c) (text.take pos).reverse
  have eq := slice_pieces text pos ((text.take pos).reverse.takeWhile (fun c => !isEol c)).length
    (by simpa using back) ((text.drop pos).takeWhile (fun c => !isEol c)).length
  unfold lineAt lineStart lineStop
  rw [List.length_take, eq, drop_takeWhile_reverse,
    ← List.prefix_iff_eq_take.1 (List.takeWhile_prefix _)]

theorem lineStop_eq (text : Bytes) (pos : Nat) :
    lineStart text pos + (lineAt text pos).length = lineStop text pos := by
  rw [lineAt_pieces]
  have back := takeWhile_length_le (fun c => !isEol c) (text.take pos).reverse
  simp only [lineStart, lineStop, List.length_append, List.length_reverse] at *
  omega

def IsTheWholeLine (start : Bytes → Nat → Nat) (line : Bytes → Nat → Bytes) : Prop :=
  ∀ (text : Bytes) (pos : Nat), pos ≤ text.length →
    IsLineAt text (start text pos) (line text pos) ∧ start text pos ≤ pos ∧
      pos ≤ start text pos + (line text pos).length

theorem head_dropWhile (p : UInt8 → Bool) (l : Bytes) :
    (l.drop (l.takeWhile p).length).head?.all (fun c => !p c) = true := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    by_cases h : p c = true
    · simpa [List.takeWhile_cons, h] using ih
    · simp [h]

theorem line_is_the_whole_line : IsTheWholeLine lineStart lineAt := by
  intro text pos hpos
  have stop := lineStop_eq text pos
  have start := lineStart_le text pos
  have len : (text.take pos).length = pos := by simp [hpos]
  have stopEq : lineStop text pos = pos + ((text.drop pos).takeWhile (fun c => !isEol c)).length := by
    simp [lineStop, hpos, Nat.min_eq_left]
  have startEq : lineStart text pos =
      pos - ((text.take pos).reverse.takeWhile (fun c => !isEol c)).length := by
    simp [lineStart, hpos, Nat.min_eq_left]
  have fits : lineStop text pos ≤ text.length := by
    have := takeWhile_length_le (fun c => !isEol c) (text.drop pos)
    simp only [List.length_drop] at this
    omega
  refine ⟨⟨by omega, ?_, ?_, ?_, ?_⟩, by omega, by omega⟩
  · have whole : lineAt text pos = (text.drop (lineStart text pos)).take (lineAt text pos).length := by
      have : (lineAt text pos).length = lineStop text pos - lineStart text pos := by omega
      rw [this]
      rfl
    conv => rhs; rw [whole]
    rw [List.append_assoc]
    have : (text.drop (lineStart text pos)).take (lineAt text pos).length ++
        text.drop (lineStart text pos + (((text.drop (lineStart text pos)).take
          (lineAt text pos).length)).length) = text.drop (lineStart text pos) := by
      rw [← whole, ← List.drop_drop]
      conv => lhs; lhs; rw [whole]
      exact List.take_append_drop _ _
    rw [this, List.take_append_drop]
  · rw [lineAt_pieces, List.all_append, List.all_reverse, Bool.and_eq_true]
    constructor <;> exact List.all_takeWhile
  · rw [stop, stopEq, ← List.drop_drop]
    simpa using head_dropWhile (fun c => !isEol c) (text.drop pos)
  · by_cases h : lineStart text pos = 0
    · exact Or.inl h
    · refine Or.inr ?_
      let run := ((text.take pos).reverse.takeWhile (fun c => !isEol c)).length
      have next := head_dropWhile (fun c => !isEol c) (text.take pos).reverse
      have shorter : text.take (lineStart text pos) =
          ((text.take pos).reverse.drop run).reverse := by
        rw [List.drop_reverse, List.reverse_reverse, List.take_take, len]
        congr 1
        omega
      rw [shorter, List.getLast?_reverse]
      cases hx : ((text.take pos).reverse.drop run).head? with
      | none =>
        have : (text.take pos).reverse.length ≤ run := by simpa using hx
        simp only [List.length_reverse, len] at this
        omega
      | some c =>
        simp only [run] at hx
        rw [hx] at next
        simpa using next

def NumbersLinesFromTheTop (number : Bytes → Nat → Nat) : Prop :=
  ∀ (file above below : Bytes), bodyOf file = above ++ below →
    number file above.length = (above.filter (fun c => c == 10 || c == 13)).length ∧
    (linesOf (bodyOf file))[number file above.length]? = some (lineAt (bodyOf file) above.length)

theorem linesOf_head (text : Bytes) :
    (linesOf text)[0]? = some (text.takeWhile (fun c => !isEol c)) := by
  induction text with
  | nil => rfl
  | cons c text ih =>
    cases h : isEol c with
    | true => simp [linesOf_eol h, h]
    | false =>
      rw [linesOf_other h]
      have : (linesOf text).headD [] = text.takeWhile (fun c => !isEol c) := by
        rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, ih]; rfl
      rw [List.getElem?_cons_zero, this, List.takeWhile_cons, h]
      rfl

theorem takeWhile_all {l : Bytes} (h : l.countP isEol = 0) (rest : Bytes) :
    (l ++ rest).takeWhile (fun c => !isEol c) = l ++ rest.takeWhile (fun c => !isEol c) := by
  rw [List.countP_eq_zero] at h
  exact List.takeWhile_append_of_pos (fun c hc => by simpa using h c hc)

theorem lastRun_cons_of_mem {t : Bytes} (c : UInt8) (h : 0 < t.countP isEol) :
    (t.reverse ++ [c]).takeWhile (fun c => !isEol c) = t.reverse.takeWhile (fun c => !isEol c) := by
  obtain ⟨x, hx, he⟩ := List.countP_pos_iff.1 h
  rw [List.takeWhile_append, ite_eq_right]
  intro hlen
  have whole : t.reverse.takeWhile (fun c => !isEol c) = t.reverse :=
    (List.takeWhile_sublist _).eq_of_length hlen
  have := List.all_takeWhile (p := fun c => !isEol c) (l := t.reverse)
  rw [whole, List.all_eq_true] at this
  simpa [he] using this x (List.mem_reverse.2 hx)

theorem linesOf_number (above below : Bytes) :
    (linesOf (above ++ below))[above.countP isEol]? =
      some ((above.reverse.takeWhile (fun c => !isEol c)).reverse ++
        below.takeWhile (fun c => !isEol c)) := by
  induction above with
  | nil => simpa using linesOf_head below
  | cons c t ih =>
    rw [List.cons_append, List.reverse_cons]
    cases h : isEol c with
    | true =>
      rw [linesOf_eol h, List.countP_cons_of_pos h, List.getElem?_cons_succ, ih]
      congr 2
      by_cases ht : 0 < t.countP isEol
      · rw [lastRun_cons_of_mem c ht]
      · have none : t.reverse.countP isEol = 0 := by rw [List.countP_reverse]; omega
        rw [takeWhile_all none]
        have self : t.reverse.takeWhile (fun c => !isEol c) = t.reverse := by
          simpa using takeWhile_all none []
        simp [self, h]
    | false =>
      rw [linesOf_other h, List.countP_cons_of_neg (by simp [h])]
      by_cases ht : 0 < t.countP isEol
      · rw [lastRun_cons_of_mem c ht]
        obtain ⟨k, hk⟩ : ∃ k, t.countP isEol = k + 1 := ⟨t.countP isEol - 1, by omega⟩
        rw [hk] at ih ⊢
        rw [List.getElem?_cons_succ, List.getElem?_drop, Nat.add_comm 1 k, ih]
      · have zero : t.countP isEol = 0 := by omega
        have none : t.reverse.countP isEol = 0 := by rw [List.countP_reverse]; exact zero
        rw [zero] at ih ⊢
        have self : t.reverse.takeWhile (fun c => !isEol c) = t.reverse := by
          simpa using takeWhile_all none []
        rw [self, List.reverse_reverse] at ih
        have : (linesOf (t ++ below)).headD [] = t ++ below.takeWhile (fun c => !isEol c) := by
          rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, ih]; rfl
        rw [List.getElem?_cons_zero, this, takeWhile_all none]
        simp [h]

theorem numbers_lines_from_the_top : NumbersLinesFromTheTop lineNumber := by
  intro file above below h
  have count : lineNumber file above.length = above.countP isEol := by
    simp [lineNumber, h]
  refine ⟨by rw [count, List.countP_eq_length_filter]; rfl, ?_⟩
  rw [count, h, linesOf_number, lineAt_pieces]
  simp

def StoresWhatWasSeen (store : Bytes → Nat → Stored) : Prop :=
  ∀ (file above below : Bytes), bodyOf file = above ++ below →
    (above = [] ∨ above.getLast?.any isEol = true) →
    let s := store file above.length
    s.seen.file = file ∧ s.seen.lines = linesOf (bodyOf file) ∧ s.offset = above.length ∧
      IsLineAt (bodyOf file) above.length s.line

theorem stores_what_was_seen : StoresWhatWasSeen storedAt := by
  intro file above below h starts
  refine ⟨rfl, rfl, rfl, ?_⟩
  have whole := (line_is_the_whole_line (bodyOf file) above.length (by rw [h]; simp)).1
  have here : lineStart (bodyOf file) above.length = above.length := by
    simp only [lineStart, h, List.take_left]
    have : above.reverse.takeWhile (fun c => !isEol c) = [] := by
      rcases starts with rfl | last
      · rfl
      · rw [← List.head?_reverse] at last
        cases hr : above.reverse with
        | nil => rfl
        | cons c l => rw [hr] at last; simp at last; simp [last]
    simp [this]
  rw [here] at whole
  exact whole

def CutsOutTheSpan (cut : Bytes → Span → Bytes) : Prop :=
  ∀ before inside after : Bytes,
    cut (before ++ inside ++ after) ⟨before.length, before.length + inside.length⟩ = inside

theorem slice_cuts_out_the_span : CutsOutTheSpan slice := by
  intro before inside after
  simp [slice]

def AppliesTheLastEditFirst (apply : Bytes → List Splice → Bytes) : Prop :=
  ∀ text : Bytes, apply text [] = text ∧
    ∀ (s : Splice) (rest : List Splice), s.span.start ≤ s.span.stop → s.span.stop ≤ text.length →
      (∀ o ∈ rest, s.span.stop ≤ o.span.start) →
      apply text (s :: rest) =
        (apply text rest).take s.span.start ++ s.put ++ (apply text rest).drop s.span.stop

theorem spliceFrom_later (text : Bytes) (rest : List Splice) (p : Nat)
    (later : ∀ o ∈ rest, p ≤ o.span.start) :
    spliceFrom text 0 rest = text.take p ++ spliceFrom text p rest := by
  cases rest with
  | nil => simp [spliceFrom]
  | cons o rest =>
    have ho := later o List.mem_cons_self
    simp only [spliceFrom, slice, List.drop_zero, Nat.sub_zero]
    have : text.take o.span.start = text.take p ++ (text.drop p).take (o.span.start - p) := by
      have : o.span.start = p + (o.span.start - p) := by omega
      conv => lhs; rw [this, List.take_add]
    rw [this]
    simp [List.append_assoc]

theorem splice_applies_the_last_edit_first : AppliesTheLastEditFirst splice := by
  intro text
  refine ⟨by simp [splice, spliceFrom], fun s rest ordered fits later => ?_⟩
  have tail := spliceFrom_later text rest s.span.stop later
  have len : (text.take s.span.stop).length = s.span.stop := by simp [fits]
  unfold splice
  rw [tail, List.drop_left' len, List.take_append_of_le_length (by rw [len]; exact ordered),
    List.take_take, Nat.min_eq_left ordered]
  simp [spliceFrom, slice]

def ListsEveryMark (marks : Bytes → Parsed → List (MarkKind × List Bytes)) : Prop :=
  ∀ (text : Bytes) (tasks : List TaskSyntax), marks text ⟨tasks, []⟩ = [] ∧
    ∀ (m : Mark) (rest : List Mark),
      marks text ⟨tasks, m :: rest⟩ = (m.kind, m.spans.map (slice text)) :: marks text ⟨tasks, rest⟩

theorem marksIn_lists_every_mark : ListsEveryMark marksIn :=
  fun _ _ => ⟨rfl, fun _ _ => rfl⟩

def FirstOf {α β : Type} (list : List α) (gives : α → Option β) (first : Option β) : Prop :=
  ((∀ x ∈ list, gives x = none) → first = none) ∧
    ∀ earlier x later y, list = earlier ++ x :: later → (∀ o ∈ earlier, gives o = none) →
      gives x = some y → first = some y

theorem firstOf_filterMap {α β : Type} (list : List α) (gives : α → Option β) :
    FirstOf list gives (list.filterMap gives).head? := by
  refine ⟨fun none => ?_, fun earlier x later y split none here => ?_⟩
  · rw [List.filterMap_eq_nil_iff.2 none]; rfl
  · rw [split, List.filterMap_append, List.filterMap_eq_nil_iff.2 none, List.filterMap_cons, here]
    rfl

def asSched : Meaning → Option Date
  | .sched d => some d
  | _ => none

def asDue : Meaning → Option Date
  | .due d => some d
  | _ => none

def asRepeat : Meaning → Option Rule
  | .repeats rule => some rule
  | _ => none

def ReadsEveryTask (read : ReadFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (text : Bytes),
    (read parse path text).map (·.source) = (parse text).tasks ∧
    ∀ e ∈ read parse path text,
      let tokens := e.source.tokens.filter (fun t => onLine e t.span)
      let priorities := e.source.priorities.filter (fun p => onLine e p.1)
      e.task.loc.path = path ∧ e.task.status = e.source.status ∧
      FirstOf tokens (fun t => (meaning text t).bind asSched) e.task.sched ∧
      FirstOf tokens (fun t => (meaning text t).bind asDue) e.task.due ∧
      FirstOf tokens (fun t => (meaning text t).bind asRepeat) e.task.rule ∧
      e.task.invalid = (tokens.filter (fun t => meaning text t = some .invalid)).length ∧
      e.task.prio = (priorities.map (·.2)).headD .none_ ∧
      (e.source.checkbox.start ≤ text.length → IsLineAt text e.offset e.line ∧
        e.offset ≤ e.source.checkbox.start ∧ e.source.checkbox.start ≤ e.offset + e.line.length)

theorem holds_is_onLine (path : Nat) (text : Bytes) (r : TaskSyntax) (s : Span) :
    r.holds text s = onLine (entryOf path text r) s := by
  have stop := lineStop_eq text r.checkbox.start
  simp only [TaskSyntax.holds, onLine, entryOf, Facts.offset, taskOf, reflag, TaskSyntax.lineStart,
    TaskSyntax.lineStop, TaskSyntax.line, stop]
  exact (Bool.decide_and _ _).symm

theorem reads_every_task : ReadsEveryTask entriesOf := by
  intro parse path text
  refine ⟨by simp [entriesOf, entryOf, Function.comp_def], fun e he => ?_⟩
  obtain ⟨r, _, rfl⟩ := List.mem_map.1 he
  have tokens : r.lineTokens text = r.tokens.filter (fun t => onLine (entryOf path text r) t.span) :=
    List.filter_congr (fun t _ => holds_is_onLine path text r t.span)
  have priorities : r.linePriorities text =
      r.priorities.filter (fun p => onLine (entryOf path text r) p.1) :=
    List.filter_congr (fun p _ => holds_is_onLine path text r p.1)
  have first {β : Type} (pick : Token → Option (Token × β)) (want : Token → Option β)
      (same : ∀ t, (pick t).map (·.2) = want t) :
      FirstOf (r.lineTokens text) want (((r.lineTokens text).filterMap pick).head?.map (·.2)) := by
    have := firstOf_filterMap (r.lineTokens text) want
    rw [← funext same, ← List.map_filterMap, List.head?_map] at this
    rwa [funext same] at this
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, fun inside => ?_⟩
  · rw [show (entryOf path text r).source = r from rfl, ← tokens]
    refine first _ _ (fun t => ?_)
    rcases meaning text t with _ | (_ | _ | _ | _) <;> rfl
  · rw [show (entryOf path text r).source = r from rfl, ← tokens]
    refine first _ _ (fun t => ?_)
    rcases meaning text t with _ | (_ | _ | _ | _) <;> rfl
  · rw [show (entryOf path text r).source = r from rfl, ← tokens]
    refine first _ _ (fun t => ?_)
    rcases meaning text t with _ | (_ | _ | _ | _) <;> rfl
  · rw [show (entryOf path text r).source = r from rfl, ← tokens]
    simp only [entryOf, taskOf, reflag, invalidTokens]
    congr 1
    exact List.filter_congr (fun t _ => by simp [Bool.beq_eq_decide_eq])
  · rw [show (entryOf path text r).source = r from rfl, ← priorities]
    simp [entryOf, taskOf, reflag, List.headD_eq_head?_getD]
  · exact line_is_the_whole_line text r.checkbox.start inside

def ListsTheTasksOfValidNotes (rows : Parser → Nat → Bytes → List Task) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes),
    ((¬ ∃ chars : List Char, file = chars.flatMap String.utf8EncodeChar) → rows parse path file = []) ∧
    ∀ chars : List Char, file = chars.flatMap String.utf8EncodeChar →
      (rows parse path file).length = (parse (bodyOf file)).tasks.length ∧
      ∀ x ∈ (rows parse path file).zip (entriesOf parse path (bodyOf file)), x.1 = x.2.task

theorem zip_map_same {α β : Type} (f : α → β) (l : List α) :
    ∀ x ∈ (l.map f).zip l, x.1 = f x.2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rfl
    · exact ih x hx

theorem lists_the_tasks_of_valid_notes : ListsTheTasksOfValidNotes tasksOf := by
  intro parse path file
  refine ⟨fun bad => ?_, fun chars h => ?_⟩
  · have : isUtf8 file = false := by
      rw [Bool.eq_false_iff]
      exact fun h => bad ((utf8_is_encoded_text file).1 h)
    simp [tasksOf, this]
  · have valid := (utf8_is_encoded_text file).2 ⟨chars, h⟩
    simp only [tasksOf, valid, ite_true, List.length_map, entriesOf]
    exact ⟨trivial, zip_map_same _ _⟩

theorem tasksOf_path (parse : Parser) (path : Nat) (file : Bytes) :
    ∀ t ∈ tasksOf parse path file, t.loc.path = path := by
  intro t ht
  unfold tasksOf at ht
  split at ht
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 he
    rfl
  · simp at ht

def ReportsEveryResolve (report : Op → Option (Nat × Bool)) : Prop :=
  ∀ (op : Op) (id : Nat) (ok : Bool),
    report op = some (id, ok) ↔ ∃ o, op = .resolve id o ∧ (ok = true ↔ o ≠ .fail)

theorem reports_every_resolve : ReportsEveryResolve reported := by
  intro op id ok
  cases op with
  | resolve k o =>
    cases o <;> cases ok <;> simp only [reported, Op.resolve.injEq, Option.some.injEq, Prod.mk.injEq] <;>
      constructor <;> first
      | (rintro ⟨rfl, h⟩; exact ⟨_, ⟨rfl, rfl⟩, by simp_all⟩)
      | (rintro ⟨_, ⟨rfl, rfl⟩, h⟩; simp_all)
  | _ => simp [reported]

def TellsWhatHappened (tell : FeedFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (held : Bytes) (id : Nat) (r : Result),
    ∃ o, (r.verdict.isWritten = false → o = .fail) ∧
      (∀ w, r.verdict = .written w → o = .ok path (w.after.map (·.task)) w.edit) ∧
      (held = r.base → tell parse path held id r = [.resolve id o]) ∧
      (held ≠ r.base → tell parse path held id r =
        [.file path (tasksOf parse path r.base), .resolve id o])

theorem feed_tells_what_happened : TellsWhatHappened feed := by
  intro parse path held id r
  cases hv : r.verdict with
  | written w =>
    refine ⟨.ok path (w.after.map (·.task)) w.edit, by simp [Verdict.isWritten],
      fun x hx => by rw [(Verdict.written.inj hx)], fun h => by simp [feed, hv, h],
      fun h => by simp [feed, hv, h]⟩
  | aborted why =>
    exact ⟨.fail, fun _ => rfl, by simp, fun h => by simp [feed, hv, h], fun h => by simp [feed, hv, h]⟩
  | refused why =>
    exact ⟨.fail, fun _ => rfl, by simp, fun h => by simp [feed, hv, h], fun h => by simp [feed, hv, h]⟩

theorem SameFor.refl (notes : Nat → Bool) (a : State) : SameFor notes a a := ⟨rfl, rfl⟩

theorem SameFor.trans {notes : Nat → Bool} {a b c : State} (h : SameFor notes a b)
    (g : SameFor notes b c) : SameFor notes a c := ⟨h.1.trans g.1, h.2.trans g.2⟩

theorem filter_filter_absorb {α : Type} (p q : α → Bool) (l : List α) (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter q).filter p = l.filter p := by
  rw [List.filter_filter]
  refine List.filter_congr (fun x hx => ?_)
  cases hp : p x with
  | true => simp [h x hx hp]
  | false => simp

theorem filterMap_then_filter {α : Type} (f : α → Option α) (p : α → Bool) (l : List α)
    (keeps : ∀ x ∈ l, p x = true → f x = some x) (out : ∀ x ∈ l, p x = false → ∀ y ∈ f x, p y = false) :
    (l.filterMap f).filter p = l.filter p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih := ih (fun x hx => keeps x (List.mem_cons_of_mem _ hx))
      (fun x hx => out x (List.mem_cons_of_mem _ hx))
    cases hp : p a with
    | true => simp [keeps a List.mem_cons_self hp, hp, ih]
    | false =>
      cases hf : f a with
      | none => simp [hf, hp, ih]
      | some y => simp [hf, hp, out a List.mem_cons_self hp y hf, ih]

theorem remapPending_path (f : Nat) (e : Edit) (ts : List Task) (p p' : Pending)
    (h : remapPending f e ts p = some p') : p'.loc.path = p.loc.path := by
  unfold remapPending remapPendingWith at h
  split at h
  · cases h; rfl
  · rename_i same
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
          exact (Decidable.not_not.1 same).symm
        · cases h

theorem file_leaves (notes : Nat → Bool) (st : State) (f : Nat) (ts : List Task) (hf : notes f = false)
    (hts : ∀ t ∈ ts, t.loc.path = f) : SameFor notes (specStep st (.file f ts)) st := by
  have none : ts.filter (fun t => notes t.loc.path) = [] :=
    List.filter_eq_nil_iff.2 (fun t ht => by simp [hts t ht, hf])
  refine ⟨?_, ?_⟩
  · simp only [specStep, State.applyFile, List.filter_append, none, List.append_nil]
    exact filter_filter_absorb _ _ _ (fun x _ hx => by
      rw [bne_iff_ne]; rintro rfl; rw [hf] at hx; cases hx)
  · exact filter_filter_absorb _ _ _ (fun x _ hx => by
      rw [bne_iff_ne]; rintro rfl; rw [hf] at hx; cases hx)

theorem fail_leaves (notes : Nat → Bool) (st : State) (k : Nat)
    (hk : ∀ p ∈ st.pending, p.id = k → notes p.loc.path = false) :
    SameFor notes (specStep st (.resolve k .fail)) st := by
  refine ⟨rfl, ?_⟩
  simp only [specStep, dropFrom]
  split
  · rfl
  · rename_i p hp
    have mem := List.mem_of_find?_eq_some hp
    have id : p.id = k := by simpa using List.find?_some hp
    refine filter_filter_absorb _ _ _ (fun x _ hx => ?_)
    have : x.loc ≠ p.loc := by
      intro same
      rw [same, hk p mem id] at hx
      cases hx
    simp [this]

theorem ok_leaves (notes : Nat → Bool) (st : State) (k f : Nat) (ts : List Task) (e : Edit)
    (hf : notes f = false) (hts : ∀ t ∈ ts, t.loc.path = f)
    (hk : ticketPathOk st.tickets k f = true → ∀ p ∈ st.pending, p.id = k → notes p.loc.path = false) :
    SameFor notes (specStep st (.resolve k (.ok f ts e))) st := by
  simp only [specStep]
  split
  · rename_i fits
    have none : ts.filter (fun t => notes t.loc.path) = [] :=
      List.filter_eq_nil_iff.2 (fun t ht => by simp [hts t ht, hf])
    refine ⟨?_, ?_⟩
    · simp only [State.applyOwn, List.filter_append, none, List.append_nil]
      exact filter_filter_absorb _ _ _ (fun x _ hx => by
        rw [bne_iff_ne]; rintro rfl; rw [hf] at hx; cases hx)
    · simp only [State.applyOwn]
      rw [filterMap_then_filter]
      · refine filter_filter_absorb _ _ _ (fun x hx own => ?_)
        rw [bne_iff_ne]
        intro id
        rw [hk fits x hx id] at own
        cases own
      · intro x _ own
        have : x.loc.path ≠ f := by rintro same; rw [same, hf] at own; cases own
        simp [remapPending, remapPendingWith, this]
      · intro x _ other y hy
        rw [remapPending_path _ _ _ _ _ hy]
        exact other
  · exact SameFor.refl _ _

def LeavesOtherNotesAlone (tell : FeedFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (held : Bytes) (id : Nat) (r : Result) (st : State),
    (∀ p ∈ st.pending, p.id = id → p.loc.path = path) →
    (∀ w, r.verdict = .written w → ∀ e ∈ w.after, e.task.loc.path = path) →
    let after := (tell parse path held id r).foldl specStep st
    SameFor (fun f => f != path) after st ∧
      (after.today, after.tickets, after.nextId) = (st.today, st.tickets, st.nextId)

theorem feed_leaves_other_notes_alone : LeavesOtherNotesAlone feed := by
  intro parse path held id r st own read
  obtain ⟨o, failed, wrote, same, changed⟩ := feed_tells_what_happened parse path held id r
  have resolve : ∀ st' : State, (∀ p ∈ st'.pending, p.id = id → p.loc.path = path) →
      SameFor (fun f => f != path) (specStep st' (.resolve id o)) st' ∧
        ((specStep st' (.resolve id o)).today, (specStep st' (.resolve id o)).tickets,
          (specStep st' (.resolve id o)).nextId) = (st'.today, st'.tickets, st'.nextId) := by
    intro st' own'
    cases hw : r.verdict.isWritten with
    | false =>
      rw [failed hw]
      exact ⟨fail_leaves _ _ _ (fun p hp hid => by simp [own' p hp hid]), rfl⟩
    | true =>
      cases hv : r.verdict with
      | written w =>
        rw [wrote w hv]
        refine ⟨ok_leaves _ _ _ _ _ _ (by simp) (fun t ht => ?_)
          (fun _ p hp hid => by simp [own' p hp hid]), ?_⟩
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
          exact read w hv e he
        · simp only [specStep]
          split <;> rfl
      | aborted why => rw [hv] at hw; cases hw
      | refused why => rw [hv] at hw; cases hw
  by_cases h : held = r.base
  · rw [same h]
    exact resolve st own
  · rw [changed h]
    simp only [List.foldl_cons, List.foldl_nil]
    have first := file_leaves (fun f => f != path) st path (tasksOf parse path r.base) (by simp)
      (tasksOf_path parse path r.base)
    have rest := resolve (specStep st (.file path (tasksOf parse path r.base)))
      (fun p hp hid => own p (List.mem_filter.1 hp |>.1) hid)
    exact ⟨rest.1.trans first, rest.2⟩

def IsAboutAnotherNote (about : Nat → List (Nat × Nat) → Op → Bool) : Prop :=
  ∀ (path : Nat) (tickets : List (Nat × Nat)) (op : Op), about path tickets op = true ↔
    (∃ f ts, op = .file f ts ∧ f ≠ path ∧ fileWF f ts = true) ∨
    (∃ loc a, op = .act loc a ∧ loc.path ≠ path) ∨
    (∃ id f ts e, op = .resolve id (.ok f ts e) ∧ f ≠ path ∧ fileWF f ts = true) ∨
    ∃ id, op = .resolve id .fail ∧ (id, path) ∉ tickets

theorem aboutOther_is_about_another_note : IsAboutAnotherNote aboutOther := by
  intro path tickets op
  cases op with
  | file f ts =>
    simp only [aboutOther, opWF, Bool.and_eq_true, bne_iff_ne]
    exact ⟨fun h => Or.inl ⟨f, ts, rfl, h.2, h.1⟩, by
      rintro (⟨_, _, h, x, y⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, h, _⟩) <;> cases h
      exact ⟨y, x⟩⟩
  | date today => simp [aboutOther]
  | act loc a => simp [aboutOther, opWF]
  | resolve id o =>
    cases o with
    | fail => simp [aboutOther, opWF]
    | ok f ts e =>
      simp only [aboutOther, opWF, Bool.and_eq_true, bne_iff_ne]
      exact ⟨fun h => Or.inr (Or.inr (Or.inl ⟨id, f, ts, e, rfl, h.2, h.1⟩)), by
        rintro (⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, _, h, x, y⟩ | ⟨_, h, _⟩) <;> cases h
        exact ⟨y, x⟩⟩

def LeavesThisNoteAlone (about : Nat → List (Nat × Nat) → Op → Bool) : Prop :=
  ∀ (path : Nat) (st : State) (op : Op), (st.tickets.map (·.1)).Nodup →
    (∀ p ∈ st.pending, p.loc.path = path → (p.id, path) ∈ st.tickets) →
    about path st.tickets op = true →
    SameFor (fun f => f == path) (specStep st op) st ∧ (specStep st op).today = st.today

theorem find_ticket {tickets : List (Nat × Nat)} {k f : Nat} (once : (tickets.map (·.1)).Nodup)
    (h : (k, f) ∈ tickets) : tickets.find? (fun t => t.1 == k) = some (k, f) := by
  induction tickets with
  | nil => cases h
  | cons t rest ih =>
    rw [List.map_cons, List.nodup_cons] at once
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have : t.1 ≠ k := by
        rintro rfl
        exact once.1 (List.mem_map.2 ⟨_, h, rfl⟩)
      rw [List.find?_cons_of_neg (by simpa using this)]
      exact ih once.2 h

theorem aboutOther_leaves_this_note_alone : LeavesThisNoteAlone aboutOther := by
  intro path st op once tickets about
  rcases (aboutOther_is_about_another_note path st.tickets op).1 about with
    ⟨f, ts, rfl, other, wf⟩ | ⟨loc, a, rfl, other⟩ | ⟨id, f, ts, e, rfl, other, wf⟩ | ⟨id, rfl, none⟩
  · simp only [fileWF, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at wf
    exact ⟨file_leaves _ _ _ _ (by simpa using other) wf.1, rfl⟩
  · simp only [specStep]
    split
    · exact ⟨⟨rfl, by simp [List.filter_append, other]⟩, rfl⟩
    · exact ⟨SameFor.refl _ _, rfl⟩
  · simp only [fileWF, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at wf
    refine ⟨ok_leaves _ _ _ _ _ _ (by simpa using other) wf.1 (fun fits p hp hid => ?_), ?_⟩
    · rw [beq_eq_false_iff_ne]
      intro own
      have found := find_ticket once (tickets p hp own)
      rw [hid] at found
      simp only [ticketPathOk, found, beq_iff_eq] at fits
      exact other fits.symm
    · simp only [specStep]
      split <;> rfl
  · refine ⟨fail_leaves _ _ _ (fun p hp hid => ?_), rfl⟩
    rw [beq_eq_false_iff_ne]
    intro own
    exact none (hid ▸ tickets p hp own)

def TokensMeanWhatTheySay (means : Bytes → Token → Option Meaning) : Prop :=
  ∀ (text : Bytes) (t : Token),
    let name := slice text t.name
    let arg := slice text t.arg
    (name = [115, 99, 104, 101, 100] →
      (∀ d, parseDate arg = some d → means text t = some (.sched d)) ∧
      (parseDate arg = none → means text t = some .invalid)) ∧
    (name = [100, 117, 101] →
      (∀ d, parseDate arg = some d → means text t = some (.due d)) ∧
      (parseDate arg = none → means text t = some .invalid)) ∧
    (name = [101, 118, 101, 114, 121] →
      (∀ i, parseInterval arg = some i → means text t = some (.repeats (.every i))) ∧
      (parseInterval arg = none → means text t = some .invalid)) ∧
    (name = [97, 102, 116, 101, 114] →
      (∀ i, parseInterval arg = some i → means text t = some (.repeats (.after i))) ∧
      (parseInterval arg = none → means text t = some .invalid)) ∧
    (name ∉ [[115, 99, 104, 101, 100], [100, 117, 101], [101, 118, 101, 114, 121],
      [97, 102, 116, 101, 114]] → means text t = none)

theorem tokens_mean_what_they_say : TokensMeanWhatTheySay meaning := by
  intro text t
  refine ⟨fun h => ⟨fun d hd => ?_, fun hn => ?_⟩, fun h => ⟨fun d hd => ?_, fun hn => ?_⟩,
    fun h => ⟨fun d hd => ?_, fun hn => ?_⟩, fun h => ⟨fun d hd => ?_, fun hn => ?_⟩, fun h => ?_⟩
  all_goals simp_all [meaning, schedName, dueName, everyName, afterName]

def digitByte (n : Nat) : UInt8 := UInt8.ofNat (48 + n)

def WritesYearMonthDay (write : Date → Bytes) : Prop :=
  ∀ date : Date, InRange date → ∃ a b c d e f g h : Nat,
    (a < 10 ∧ b < 10 ∧ c < 10 ∧ d < 10 ∧ e < 10 ∧ f < 10 ∧ g < 10 ∧ h < 10) ∧
    write date = [digitByte a, digitByte b, digitByte c, digitByte d, 45, digitByte e, digitByte f, 45,
      digitByte g, digitByte h] ∧
    date.y = 1000 * a + 100 * b + 10 * c + d ∧ date.m = 10 * e + f ∧ date.d = 10 * g + h

theorem writes_year_month_day : WritesYearMonthDay formatDate := by
  rintro ⟨y, m, d⟩ ⟨⟨m1, m2, d1, d2⟩, y1, y2⟩
  have := daysInMonth_le_31 (monthIndex ⟨y, m, d⟩)
  simp only at m1 m2 d1 d2 y1 y2
  refine ⟨(y / 1000 % 10).toNat, (y / 100 % 10).toNat, (y / 10 % 10).toNat, (y % 10).toNat,
    (m / 10 % 10).toNat, (m % 10).toNat, (d / 10 % 10).toNat, (d % 10).toNat, ?_, rfl, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · simp only; omega
  · simp only; omega
  · simp only; omega

def ReadsYearMonthDay (read : Bytes → Option Date) : Prop :=
  ∀ (arg : Bytes) (date : Date), read arg = some date ↔ date.Valid ∧ ∃ a b c d e f g h : Nat,
    (a < 10 ∧ b < 10 ∧ c < 10 ∧ d < 10 ∧ e < 10 ∧ f < 10 ∧ g < 10 ∧ h < 10) ∧
    arg = [digitByte a, digitByte b, digitByte c, digitByte d, 45, digitByte e, digitByte f, 45,
      digitByte g, digitByte h] ∧
    date = ⟨1000 * a + 100 * b + 10 * c + d, 10 * e + f, 10 * g + h⟩

theorem digitByte_isDigit {n : Nat} (h : n < 10) : isDigit (digitByte n) = true := by
  have : ∀ n : Fin 10, isDigit (digitByte n) = true := by decide
  exact this ⟨n, h⟩

theorem digitByte_value {n : Nat} (h : n < 10) : ((digitByte n).toNat : Int) - 48 = n := by
  have : ∀ n : Fin 10, ((digitByte n).toNat : Int) - 48 = (n : Nat) := by decide
  exact this ⟨n, h⟩

theorem digit_is_digitByte {c : UInt8} (h : isDigit c = true) :
    ∃ n, n < 10 ∧ c = digitByte n ∧ (c = 48 ↔ n = 0) := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_iff, UInt8.le_iff_toNat_le] at h
  have h1 : 48 ≤ c.toNat := h.1
  have h2 : c.toNat ≤ 57 := h.2
  have back : 48 + (c.toNat - 48) = c.toNat := by omega
  refine ⟨c.toNat - 48, by omega, ?_, ?_⟩
  · unfold digitByte
    rw [back, UInt8.ofNat_toNat]
  · rw [← UInt8.toNat_inj]
    show c.toNat = 48 ↔ _
    omega

theorem parseDate_of_digits {a b c d e f g h : Nat}
    (small : a < 10 ∧ b < 10 ∧ c < 10 ∧ d < 10 ∧ e < 10 ∧ f < 10 ∧ g < 10 ∧ h < 10) :
    let date : Date := ⟨1000 * a + 100 * b + 10 * c + d, 10 * e + f, 10 * g + h⟩
    parseDate [digitByte a, digitByte b, digitByte c, digitByte d, 45, digitByte e, digitByte f, 45,
      digitByte g, digitByte h] = if date.Valid then some date else none := by
  obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := small
  have year : number [digitByte a, digitByte b, digitByte c, digitByte d] =
      1000 * a + 100 * b + 10 * c + d := by
    simp only [number, List.foldl_cons, List.foldl_nil, digitByte_value ha, digitByte_value hb,
      digitByte_value hc, digitByte_value hd]
    omega
  have month : number [digitByte e, digitByte f] = 10 * e + f := by
    simp only [number, List.foldl_cons, List.foldl_nil, digitByte_value he, digitByte_value hf]
    omega
  have day : number [digitByte g, digitByte h] = 10 * g + h := by
    simp only [number, List.foldl_cons, List.foldl_nil, digitByte_value hg, digitByte_value hh]
    omega
  simp only [parseDate, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    year, month, day]
  simp [digitByte_isDigit, ha, hb, hc, hd, he, hf, hg, hh]

theorem reads_year_month_day : ReadsYearMonthDay parseDate := by
  intro arg date
  constructor
  · intro read
    have shape : arg.length = 10 ∧ arg[4]? = some 45 ∧ arg[7]? = some 45 ∧
        (arg.take 4 ++ (arg.drop 5).take 2 ++ arg.drop 8).all isDigit = true := by
      unfold parseDate at read
      dsimp only at read
      split at read
      · rename_i ok; exact ⟨ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1⟩
      · cases read
    obtain ⟨len, dash, dash', digits⟩ := shape
    match arg, len with
    | [x1, x2, x3, x4, x5, x6, x7, x8, x9, x10], _ =>
      cases (show some x5 = some 45 from dash)
      cases (show some x8 = some 45 from dash')
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        List.cons_append, List.nil_append, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true] at digits
      obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := digits
      obtain ⟨a, ha, rfl, _⟩ := digit_is_digitByte d1
      obtain ⟨b, hb, rfl, _⟩ := digit_is_digitByte d2
      obtain ⟨c, hc, rfl, _⟩ := digit_is_digitByte d3
      obtain ⟨d, hd, rfl, _⟩ := digit_is_digitByte d4
      obtain ⟨e, he, rfl, _⟩ := digit_is_digitByte d5
      obtain ⟨f, hf, rfl, _⟩ := digit_is_digitByte d6
      obtain ⟨g, hg, rfl, _⟩ := digit_is_digitByte d7
      obtain ⟨h, hh, rfl, _⟩ := digit_is_digitByte d8
      have small : a < 10 ∧ b < 10 ∧ c < 10 ∧ d < 10 ∧ e < 10 ∧ f < 10 ∧ g < 10 ∧ h < 10 :=
        ⟨ha, hb, hc, hd, he, hf, hg, hh⟩
      rw [parseDate_of_digits small] at read
      split at read
      · rename_i valid
        cases read
        exact ⟨valid, a, b, c, d, e, f, g, h, small, rfl, rfl⟩
      · cases read
  · rintro ⟨valid, a, b, c, d, e, f, g, h, small, rfl, rfl⟩
    rw [parseDate_of_digits small]
    exact ite_eq_left valid

def decimal (n : Nat) : Bytes :=
  if n < 10 then [digitByte n] else decimal (n / 10) ++ [digitByte (n % 10)]

def unitLetter : TimeUnit → UInt8
  | .day => 100
  | .week => 119
  | .month => 109
  | .year => 121

def ReadsCountAndUnit (read : Bytes → Option Interval) : Prop :=
  ∀ (arg : Bytes) (count : Nat) (unit : TimeUnit), read arg = some ⟨count, unit⟩ ↔
    1 ≤ count ∧ count ≤ 4294967295 ∧ arg = decimal count ++ [unitLetter unit]

theorem number_snoc (l : Bytes) (c : UInt8) : number (l ++ [c]) = number l * 10 + ((c.toNat : Int) - 48) := by
  simp [number, List.foldl_append]

theorem decimal_spec (n : Nat) :
    (decimal n).all isDigit = true ∧ number (decimal n) = n ∧ decimal n ≠ [] ∧
      (1 ≤ n → (decimal n).head? ≠ some 48) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold decimal
    split
    · rename_i h
      refine ⟨by simp [digitByte_isDigit h], ?_, by simp, fun one => ?_⟩
      · simpa [number] using digitByte_value h
      · have : ∀ n : Fin 10, 1 ≤ (n : Nat) → digitByte n ≠ 48 := by decide
        simpa using this ⟨n, h⟩ one
    · rename_i h
      obtain ⟨all, value, ne, head⟩ := ih (n / 10) (by omega)
      have small : n % 10 < 10 := by omega
      refine ⟨by simp [all, digitByte_isDigit small], ?_, by simp, fun _ => ?_⟩
      · rw [number_snoc, value, digitByte_value small]; omega
      · cases hd : decimal (n / 10) with
        | nil => exact absurd hd ne
        | cons c l =>
          have := head (by omega)
          rw [hd] at this
          simpa using this

theorem decimal_of_digits (k : Nat) : ∀ l : Bytes, l.length = k → l.all isDigit = true → l ≠ [] →
    l.head? ≠ some 48 → ∃ n : Nat, 1 ≤ n ∧ number l = n ∧ l = decimal n := by
  induction k with
  | zero => intro l len _ ne _; exact absurd (List.length_eq_zero_iff.1 len) ne
  | succ k ih =>
    intro l len digits ne head
    obtain ⟨init, c, rfl⟩ : ∃ init c, l = init ++ [c] :=
      ⟨l.dropLast, l.getLast ne, (List.dropLast_concat_getLast ne).symm⟩
    rw [List.all_append, Bool.and_eq_true] at digits
    obtain ⟨x, small, rfl, zero⟩ := digit_is_digitByte (c := c) (by simpa using digits.2)
    cases init with
    | nil =>
      have : x ≠ 0 := fun h => head (by simp [zero.2 h])
      refine ⟨x, by omega, ?_, ?_⟩
      · simpa [number] using digitByte_value small
      · rw [decimal, ite_eq_left small]; rfl
    | cons a rest =>
      obtain ⟨n, one, value, same⟩ := ih (a :: rest) (by simpa using len) digits.1 (by simp)
        (by simpa using head)
      refine ⟨n * 10 + x, by omega, ?_, ?_⟩
      · rw [number_snoc, value, digitByte_value small]; omega
      · rw [decimal, ite_eq_right (by omega)]
        have d1 : (n * 10 + x) / 10 = n := by omega
        have d2 : (n * 10 + x) % 10 = x := by omega
        rw [d1, d2, ← same]

theorem unit_letter (l : Bytes) (u : TimeUnit) : parseUnit l = some u ↔ l = [unitLetter u] := by
  constructor
  · intro h
    unfold parseUnit at h
    split at h <;> first | (cases h; rfl) | cases h
  · rintro rfl
    cases u <;> rfl

theorem reads_count_and_unit : ReadsCountAndUnit parseInterval := by
  intro arg count unit
  constructor
  · intro h
    unfold parseInterval at h
    simp only at h
    split at h
    · cases h
    · rename_i ok
      simp only [not_or, List.isEmpty_iff] at ok
      obtain ⟨ne, head, small⟩ := ok
      obtain ⟨u, hu, same⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨n, one, value, digits⟩ := decimal_of_digits _ _ rfl List.all_takeWhile ne head
      have hn : n = count := by
        have := congrArg Interval.count same
        simp only [value] at this
        omega
      have hun : u = unit := congrArg Interval.unit same
      subst hn hun
      refine ⟨one, ?_, ?_⟩
      · simp only [value, maxCount] at small; omega
      · rw [← digits, ← (unit_letter _ _).1 hu]
        have := List.takeWhile_append_dropWhile (p := isDigit) (l := arg)
        have dropped : arg.drop (arg.takeWhile isDigit).length = arg.dropWhile isDigit := by
          conv => lhs; rw [← this]
          rw [List.drop_left' (by rw [this])]
        rw [dropped, this]
  · rintro ⟨one, small, rfl⟩
    obtain ⟨all, value, ne, head⟩ := decimal_spec count
    have letter : isDigit (unitLetter unit) = false := by cases unit <;> rfl
    have digits : (decimal count ++ [unitLetter unit]).takeWhile isDigit = decimal count := by
      rw [List.takeWhile_append_of_pos (fun c hc => List.all_eq_true.1 all c hc)]
      simp [letter]
    unfold parseInterval
    simp only [digits, value, List.drop_left]
    rw [ite_eq_right, (unit_letter _ _).2 rfl]
    · rfl
    · simp only [not_or, List.isEmpty_iff]
      exact ⟨ne, head one, by simp only [maxCount]; omega⟩

def TellsTitlesApart (key : Bytes → Nat) : Prop := ∀ a b : Bytes, key a = key b → a = b

theorem textKey_snoc (l : Bytes) (c : UInt8) : textKey (l ++ [c]) = textKey l * 256 + c.toNat := by
  simp [textKey, List.foldl_append]

theorem textKey_pos (k : Nat) : ∀ l : Bytes, l.length = k → 1 ≤ textKey l := by
  induction k with
  | zero => intro l h; rw [List.length_eq_zero_iff.1 h]; decide
  | succ k ih =>
    intro l h
    have ne : l ≠ [] := by rintro rfl; cases h
    rw [← List.dropLast_concat_getLast ne, textKey_snoc]
    have := ih l.dropLast (by simp [h])
    omega

theorem textKey_tells_titles_apart : TellsTitlesApart textKey := by
  have all : ∀ (k : Nat) (a b : Bytes), a.length = k → textKey a = textKey b → a = b := by
    intro k
    induction k with
    | zero =>
      intro a b h same
      rw [List.length_eq_zero_iff.1 h] at same ⊢
      by_cases ne : b = []
      · exact ne.symm
      · rw [← List.dropLast_concat_getLast ne, textKey_snoc] at same
        have := textKey_pos _ b.dropLast rfl
        have one : textKey [] = 1 := rfl
        omega
    | succ k ih =>
      intro a b h same
      have na : a ≠ [] := by rintro rfl; cases h
      by_cases nb : b = []
      · subst nb
        rw [← List.dropLast_concat_getLast na, textKey_snoc] at same
        have := textKey_pos _ a.dropLast rfl
        have one : textKey [] = 1 := rfl
        omega
      · rw [← List.dropLast_concat_getLast na, ← List.dropLast_concat_getLast nb, textKey_snoc,
          textKey_snoc] at same
        have la := (a.getLast na).toNat_lt
        have lb := (b.getLast nb).toNat_lt
        have init := ih a.dropLast b.dropLast (by simp [h]) (by omega)
        have last : a.getLast na = b.getLast nb := UInt8.toNat_inj.1 (by omega)
        rw [← List.dropLast_concat_getLast na, ← List.dropLast_concat_getLast nb, init, last]
  exact fun a b => all _ a b rfl

def ChangesOnlyTheFlag (flag : Task → Task) : Prop :=
  ∀ t : Task, { flag t with pastMax := t.pastMax } = t ∧
    ((flag t).pastMax = true ↔ ∃ rule ∈ t.rule, ∃ placed ∈ t.sched.or t.due,
      before maxDate (stepOnce (ruleInterval rule) placed) = true)

theorem reflag_changes_only_the_flag : ChangesOnlyTheFlag reflag := by
  intro t
  refine ⟨rfl, ?_⟩
  simp only [reflag, stepPastMax, Task.placement, stepOnce]
  cases t.rule <;> cases t.sched.or t.due <;> simp

def ActsAsNamed (act : ActionFn) : Prop :=
  ∀ (today : Date) (t : Task),
    act today t .cancel = .updated { t with status := .cancelled } ∧
    (∀ d, act today t (.defer d) = .updated { t with sched := some d }) ∧
    (t.rule = none → act today t .done = .updated { t with status := .done }) ∧
    ∀ rule, t.rule = some rule →
      let next := advance ⟨t.sched, t.due⟩ rule today
      let past := ∃ d, (next.sched = some d ∨ next.due = some d) ∧ before maxDate d = true
      (past → act today t .done = .refused .repeatPastMax) ∧
      (¬ past → act today t .done = .updated { t with sched := next.sched, due := next.due })

theorem acts_as_named : ActsAsNamed (applyAction true true) := by
  intro today t
  refine ⟨rfl, fun _ => rfl, fun h => by simp [applyAction, h], fun rule h => ?_⟩
  simp only [applyAction, h]
  cases hs : (advance ⟨t.sched, t.due⟩ rule today).sched <;>
    cases hd : (advance ⟨t.sched, t.due⟩ rule today).due <;>
    simp_all [overflows]

def ActsOnTheOpenRow (act : List Task → Date → Loc → Action → Local) : Prop :=
  ∀ (tasks : List Task) (today : Date) (loc : Loc) (a : Action),
    ((∀ t ∈ tasks, t.loc ≠ loc) → act tasks today loc a = .refused .notOnAgenda) ∧
    ∀ earlier t later, tasks = earlier ++ t :: later → (∀ o ∈ earlier, o.loc ≠ loc) → t.loc = loc →
      (t.status ≠ .open_ → act tasks today loc a = .refused .notOnAgenda) ∧
      (t.status = .open_ → act tasks today loc a = applyAction true true today t a)

theorem acts_on_the_open_row : ActsOnTheOpenRow (actOn true true) := by
  intro tasks today loc a
  refine ⟨fun missing => ?_, fun earlier t later split missing here => ?_⟩
  · have : tasks.find? (fun x => x.loc == loc) = none :=
      List.find?_eq_none.2 (fun x hx => by simpa using missing x hx)
    simp [actOn, this]
  · have : tasks.find? (fun x => x.loc == loc) = some t := by
      rw [split, List.find?_append, List.find?_eq_none.2 (fun x hx => by simpa using missing x hx)]
      simp [here]
    exact ⟨fun closed => by simp [actOn, this, closed], fun opened => by simp [actOn, this, opened]⟩

def MarksTheBox (mark : TaskSyntax → UInt8 → Splice) : Prop :=
  ∀ (before after : Bytes) (r : TaskSyntax) (c : UInt8),
    r.checkbox = ⟨before.length, before.length + 3⟩ →
    splice (before ++ [91, 32, 93] ++ after) [mark r c] = before ++ [91, c, 93] ++ after

theorem marks_the_box : MarksTheBox markAs := by
  intro before after r c h
  have left : (before ++ 91 :: 32 :: 93 :: after).take (before.length + 1) = before ++ [91] := by
    rw [List.take_append, List.take_of_length_le (by omega)]; simp
  have right : (before ++ 91 :: 32 :: 93 :: after).drop (before.length + 2) = 93 :: after := by
    rw [List.drop_append, List.drop_of_length_le (by omega)]; simp
  simp [markAs, h, splice, spliceFrom, slice, left, right]

def tokenFrom (start : Nat) (name arg : Bytes) : Token :=
  ⟨⟨start, start + name.length + arg.length + 3⟩, ⟨start + 1, start + 1 + name.length⟩,
    ⟨start + 2 + name.length, start + 2 + name.length + arg.length⟩⟩

def AddsASchedToken (added : Date → Bytes) : Prop :=
  ∀ (date : Date) (before after : Bytes), parseDate (formatDate date) = some date →
    let text := before ++ added date ++ after
    let t := tokenFrom (before.length + 1) [115, 99, 104, 101, 100] (formatDate date)
    (added date).head? = some 32 ∧ (added date).length = 19 ∧ slice text t.span =
      [64, 115, 99, 104, 101, 100, 40] ++ formatDate date ++ [41] ∧ meaning text t = some (.sched date)

theorem adds_a_sched_token : AddsASchedToken schedText := by
  intro date before after reads
  have len : (formatDate date).length = 10 := rfl
  have name := slice_cuts_out_the_span (before ++ [32, 64]) [115, 99, 104, 101, 100]
    ([40] ++ formatDate date ++ [41] ++ after)
  have arg := slice_cuts_out_the_span (before ++ [32, 64, 115, 99, 104, 101, 100, 40])
    (formatDate date) ([41] ++ after)
  have whole := slice_cuts_out_the_span (before ++ [32])
    ([64, 115, 99, 104, 101, 100, 40] ++ formatDate date ++ [41]) after
  simp only [List.length_append, List.length_cons, List.length_nil, len, List.append_assoc,
    List.cons_append, List.nil_append] at name arg whole
  simp only [schedText, schedName, meaning, tokenFrom, len, List.length_cons, List.length_nil,
    List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨rfl, by simp [len], whole, ?_⟩
  rw [name, arg]
  simp [reads]

def MovesTheEdit (move : Nat → Nat → Splice → Splice) : Prop :=
  ∀ (from_ to len : Nat) (put : Bytes) (inLine : Nat),
    move from_ to ⟨⟨from_ + inLine, from_ + inLine + len⟩, put⟩ =
      ⟨⟨to + inLine, to + inLine + len⟩, put⟩

theorem slide_moves_the_edit : MovesTheEdit slide := by
  intro from_ to len put inLine
  simp only [slide, Splice.mk.injEq, Span.mk.injEq, and_true]
  omega

def StaysInsideTheLine (inside : Bytes → Nat → List Splice → Bool) : Prop :=
  ∀ (text : Bytes) (offset : Nat) (edits : List Splice),
    (inside text offset edits = true ↔ edits ≠ [] ∧
      (∀ e ∈ edits, offset < e.span.start ∧ e.span.start ≤ e.span.stop ∧
        e.span.stop ≤ lineStop text offset ∧ NoLineEnding e.put) ∧
      edits.Pairwise (fun a b => a.span.stop ≤ b.span.start)) ∧
    (inside text offset edits = true → ∃ line, NoLineEnding line ∧
      splice text edits = text.take (offset + 1) ++ line ++ text.drop (lineStop text offset))

theorem noLineEnding_iff (l : Bytes) : l.all (fun c => !isEol c) = true ↔ NoLineEnding l := by
  simp [NoLineEnding, isEol, List.all_eq_true]

theorem NoLineEnding.append {a b : Bytes} (ha : NoLineEnding a) (hb : NoLineEnding b) :
    NoLineEnding (a ++ b) := fun c hc => (List.mem_append.1 hc).elim (ha c) (hb c)

theorem spliceFrom_in_line (text : Bytes) (stop : Nat) (edits : List Splice) : ∀ from_ : Nat,
    from_ ≤ stop → stop ≤ text.length → NoLineEnding (slice text ⟨from_, stop⟩) →
    (∀ e ∈ edits, from_ ≤ e.span.start ∧ e.span.start ≤ e.span.stop ∧ e.span.stop ≤ stop ∧
      NoLineEnding e.put) → edits.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
    ∃ line, NoLineEnding line ∧ spliceFrom text from_ edits = line ++ text.drop stop := by
  induction edits with
  | nil =>
    intro from_ le fits clean _ _
    refine ⟨slice text ⟨from_, stop⟩, clean, ?_⟩
    have : stop = from_ + (stop - from_) := by omega
    simp only [spliceFrom, slice]
    conv => rhs; rw [this, ← List.drop_drop]
    have again : from_ + (stop - from_) - from_ = stop - from_ := by omega
    rw [again, List.take_append_drop]
  | cons e rest ih =>
    intro from_ le fits clean inside ordered
    obtain ⟨h1, h2, h3, h4⟩ := inside e List.mem_cons_self
    rw [List.pairwise_cons] at ordered
    have part : ∀ a b, from_ ≤ a → a ≤ b → b ≤ stop → NoLineEnding (slice text ⟨a, b⟩) := by
      intro a b ha hab hb c hc
      refine clean c ?_
      unfold slice at hc ⊢
      have : text.drop a = (text.drop from_).drop (a - from_) := by
        rw [List.drop_drop]; congr 1; omega
      simp only [this] at hc
      rw [List.take_drop] at hc
      have inner := List.mem_of_mem_drop hc
      have bound : a - from_ + (b - a) ≤ stop - from_ := by omega
      exact List.mem_of_mem_take (by rwa [List.take_take, Nat.min_eq_left bound] : c ∈
        ((text.drop from_).take (stop - from_)).take (a - from_ + (b - a)))
    obtain ⟨line, lineOk, eq⟩ := ih e.span.stop h3 fits (part _ _ (by omega) h3 (Nat.le_refl _))
      (fun o ho => ⟨ordered.1 o ho, (inside o (List.mem_cons_of_mem _ ho)).2⟩) ordered.2
    refine ⟨slice text ⟨from_, e.span.start⟩ ++ e.put ++ line,
      ((part _ _ (Nat.le_refl _) h1 (by omega)).append h4).append lineOk, ?_⟩
    simp only [spliceFrom, eq, List.append_assoc]

theorem insideLine_stays_inside_the_line : StaysInsideTheLine insideLine := by
  intro text offset edits
  have iff : insideLine text offset edits = true ↔ edits ≠ [] ∧
      (∀ e ∈ edits, offset < e.span.start ∧ e.span.start ≤ e.span.stop ∧
        e.span.stop ≤ lineStop text offset ∧ NoLineEnding e.put) ∧
      edits.Pairwise (fun a b => a.span.stop ≤ b.span.start) := by
    simp only [insideLine, Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff, and_assoc,
      ← noLineEnding_iff]
    simp
  refine ⟨iff, fun h => ?_⟩
  obtain ⟨ne, inside, ordered⟩ := iff.1 h
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨h1, h2, h3, _⟩ := inside e he
  have stop : lineStop text offset = min offset text.length +
      ((text.drop offset).takeWhile (fun c => !isEol c)).length := by simp [lineStop]
  have run := takeWhile_length_le (fun c => !isEol c) (text.drop offset)
  rw [List.length_drop] at run
  have short : offset < text.length := by
    by_cases long : text.length ≤ offset
    · rw [Nat.min_eq_right long] at stop
      omega
    · omega
  rw [Nat.min_eq_left (by omega)] at stop
  have clean : NoLineEnding (slice text ⟨offset + 1, lineStop text offset⟩) := by
    rw [← noLineEnding_iff, List.all_eq_true]
    intro c hc
    have whole : (text.drop offset).take (lineStop text offset - offset) =
        (text.drop offset).takeWhile (fun c => !isEol c) := by
      have : lineStop text offset - offset =
          ((text.drop offset).takeWhile (fun c => !isEol c)).length := by omega
      rw [this]
      exact (List.prefix_iff_eq_take.1 (List.takeWhile_prefix _)).symm
    unfold slice at hc
    simp only at hc
    rw [← List.drop_drop, List.take_drop] at hc
    have bound : 1 + (lineStop text offset - (offset + 1)) = lineStop text offset - offset := by omega
    rw [bound, whole] at hc
    exact List.all_eq_true.1 List.all_takeWhile c (List.mem_of_mem_drop hc)
  obtain ⟨line, lineOk, eq⟩ := spliceFrom_in_line text (lineStop text offset) edits (offset + 1)
    (by omega) (by omega) clean (fun o ho => ⟨(inside o ho).1, (inside o ho).2⟩) ordered
  refine ⟨line, lineOk, ?_⟩
  unfold splice
  rw [spliceFrom_later text edits (offset + 1) (fun o ho => (inside o ho).1), eq,
    List.append_assoc]

def ChecksTheTokenText (ok : Bytes → Token → Bool) : Prop :=
  ∀ (text : Bytes) (t : Token), ok text t = true ↔
    ∃ before name arg after : Bytes, text = before ++ [64] ++ name ++ [40] ++ arg ++ [41] ++ after ∧
      t = tokenFrom before.length name arg ∧ name ≠ [] ∧ (∀ c ∈ name, 97 ≤ c ∧ c ≤ 122) ∧
      NoLineEnding arg ∧ 41 ∉ arg

theorem split_at_byte {text : Bytes} {pos : Nat} {c : UInt8} (h : text[pos]? = some c) :
    text = text.take pos ++ c :: text.drop (pos + 1) ∧ pos < text.length := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact ⟨by rw [← List.drop_eq_getElem_cons lt, List.take_append_drop], lt⟩

theorem checks_the_token_text : ChecksTheTokenText tokenOk := by
  intro text t
  constructor
  · intro h
    simp only [tokenOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_iff, and_assoc] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    obtain ⟨s1, l1⟩ := split_at_byte h6
    obtain ⟨_, l2⟩ := split_at_byte h7
    obtain ⟨_, l3⟩ := split_at_byte h8
    have step : ∀ a b c, a ≤ b → text[b]? = some c →
        text.drop a = slice text ⟨a, b⟩ ++ c :: text.drop (b + 1) := by
      intro a b c hab hc
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hc
      have : b = a + (b - a) := by omega
      rw [← List.drop_eq_getElem_cons]
      conv => rhs; rhs; rw [this, ← List.drop_drop]
      exact (List.take_append_drop _ _).symm
    have nameLen : (slice text t.name).length = t.name.stop - t.name.start := by
      simp [slice]; omega
    have argLen : (slice text t.arg).length = t.arg.stop - t.arg.start := by
      simp [slice]; omega
    refine ⟨text.take t.span.start, slice text t.name, slice text t.arg, text.drop t.span.stop,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have a := step t.name.start t.name.stop 40 (by omega) h7
      have b := step t.arg.start t.arg.stop 41 h5 h8
      conv => lhs; rw [s1, ← h1, a, ← h2, b, ← h3]
      simp
    · have start : (text.take t.span.start).length = t.span.start := by simp; omega
      obtain ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ := t
      dsimp only at h1 h2 h3 h4 h5 nameLen argLen start
      unfold tokenFrom
      rw [nameLen, argLen, start]
      have e1 : a + (d - c) + (f - e) + 3 = b := by omega
      have e2 : a + 1 = c := by omega
      have e3 : c + (d - c) = d := by omega
      have e4 : a + 2 + (d - c) = e := by omega
      have e5 : e + (f - e) = f := by omega
      rw [e1, e2, e3, e4, e5]
    · intro none
      rw [none] at nameLen
      simp at nameLen
      omega
    · simpa [lowercase, List.all_eq_true] using h9
    · intro c hc
      have := List.all_eq_true.1 h10 c hc
      simp [isEol] at this
      exact this.1
    · intro hc
      have := List.all_eq_true.1 h10 41 hc
      simp at this
  · rintro ⟨before, name, arg, after, rfl, rfl, ne, lower, clean, close⟩
    have pos : 0 < name.length := List.length_pos_iff.2 ne
    have nameIs : slice (before ++ [64] ++ name ++ [40] ++ arg ++ [41] ++ after)
        (tokenFrom before.length name arg).name = name := by
      have := slice_cuts_out_the_span (before ++ [64]) name ([40] ++ arg ++ [41] ++ after)
      simpa [tokenFrom] using this
    have argIs : slice (before ++ [64] ++ name ++ [40] ++ arg ++ [41] ++ after)
        (tokenFrom before.length name arg).arg = arg := by
      have := slice_cuts_out_the_span (before ++ [64] ++ name ++ [40]) arg ([41] ++ after)
      have len : (before ++ [64] ++ name ++ [40]).length = before.length + 2 + name.length := by
        simp; omega
      rw [len] at this
      simpa [tokenFrom] using this
    have byte : ∀ (a : Bytes) (c : UInt8) (z : Bytes), (a ++ [c] ++ z)[a.length]? = some c := by
      intro a c z; simp
    have b1 := byte before 64 (name ++ [40] ++ arg ++ [41] ++ after)
    have b2 := byte (before ++ [64] ++ name) 40 (arg ++ [41] ++ after)
    have b3 := byte (before ++ [64] ++ name ++ [40] ++ arg) 41 after
    have l2 : (before ++ [64] ++ name).length = before.length + 1 + name.length := by simp; omega
    have l3 : (before ++ [64] ++ name ++ [40] ++ arg).length =
        before.length + 2 + name.length + arg.length := by simp; omega
    rw [l2] at b2
    rw [l3] at b3
    simp only [tokenOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_iff, nameIs, argIs]
    simp only [List.append_assoc] at b1 b2 b3 ⊢
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, ?_⟩, ?_⟩, ?_⟩, ?_⟩, b1⟩, b2⟩, b3⟩, ?_⟩, ?_⟩
    · simp only [tokenFrom]; omega
    · simp only [tokenFrom]; omega
    · simp only [tokenFrom]; omega
    · simp only [tokenFrom]; omega
    · simpa [lowercase, List.all_eq_true] using lower
    · rw [List.all_eq_true]
      intro c hc
      have : c ≠ 41 := by rintro rfl; exact close hc
      simp [isEol, clean c hc, this]

def ChecksAnOpenTaskLine (ok : Bytes → TaskSyntax → Bool) : Prop :=
  ∀ (text : Bytes) (r : TaskSyntax), ok text r = true ↔
    (∃ before after : Bytes, text = before ++ [91, 32, 93] ++ after ∧
      r.checkbox = ⟨before.length, before.length + 3⟩) ∧
    (∀ t ∈ r.tokens, r.checkbox.stop ≤ t.span.start → t.span.stop ≤ lineStop text r.checkbox.start →
      tokenOk text t = true) ∧
    (r.lineTokens text).Pairwise (fun a b => a.span.stop ≤ b.span.start)

theorem checks_an_open_task_line : ChecksAnOpenTaskLine lineOk := by
  intro text r
  have box : (r.checkbox.stop = r.checkbox.start + 3 ∧ slice text r.checkbox = [91, 32, 93]) ↔
      ∃ before after : Bytes, text = before ++ [91, 32, 93] ++ after ∧
        r.checkbox = ⟨before.length, before.length + 3⟩ := by
    constructor
    · rintro ⟨stop, is⟩
      have len := congrArg List.length is
      simp [slice, stop] at len
      refine ⟨text.take r.checkbox.start, text.drop r.checkbox.stop, ?_, ?_⟩
      · rw [← is]
        unfold slice
        rw [List.append_assoc]
        have : r.checkbox.stop = r.checkbox.start + (r.checkbox.stop - r.checkbox.start) := by omega
        conv => rhs; rhs; rhs; rw [this, ← List.drop_drop]
        rw [List.take_append_drop, List.take_append_drop]
      · have : (text.take r.checkbox.start).length = r.checkbox.start := by simp; omega
        rw [this, ← stop]
    · rintro ⟨before, after, rfl, is⟩
      rw [is]
      exact ⟨rfl, slice_cuts_out_the_span before [91, 32, 93] after⟩
  rw [← box]
  simp only [lineOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, TaskSyntax.lineTokens,
    List.mem_filter, TaskSyntax.holds, TaskSyntax.lineStop, and_imp, and_assoc]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, fun t ht h1 h2 => c t ht (decide_eq_true h1) (decide_eq_true h2),
      of_decide_eq_true d⟩,
    fun ⟨a, b, c, d⟩ => ⟨a, b, fun t ht h1 h2 =>
      c t ht (of_decide_eq_true h1) (of_decide_eq_true h2), decide_eq_true d⟩⟩

theorem replayAt_filter (notes : Nat → Bool) (ps : List Pending) (l : Loc) (h : notes l.path = true)
    (x : Task) : replayAt ps l x = replayAt (ps.filter (fun p => notes p.loc.path)) l x := by
  unfold replayAt
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons, ih]
    by_cases same : p.loc = l
    · rw [List.filter_cons_of_pos (by rw [same]; exact h), List.foldl_cons]
    · rw [ite_eq_right same]
      by_cases hp : notes p.loc.path = true
      · rw [List.filter_cons_of_pos (by exact hp), List.foldl_cons, ite_eq_right same]
      · rw [List.filter_cons_of_neg (by exact hp)]

theorem SameFor.rows {notes : Nat → Bool} {a b : State} (h : SameFor notes a b) :
    (a.disk.filter (fun t => notes t.loc.path)).map (fun x => replayAt a.pending x.loc x) =
      (b.disk.filter (fun t => notes t.loc.path)).map (fun x => replayAt b.pending x.loc x) := by
  rw [← h.1]
  refine List.map_congr_left (fun x hx => ?_)
  have own := (List.mem_filter.1 hx).2
  rw [replayAt_filter notes a.pending _ own, replayAt_filter notes b.pending _ own, h.2]

theorem same_agenda_looks_the_same (path : Nat) (a b : State) (h : SameAgenda path a b)
    (once : nodupLocs a.display = true) : agenda a.display a.today = agenda b.display b.today := by
  obtain ⟨own, others, rest⟩ := h
  have parts : ∀ s : State, List.Perm s.display
      ((s.disk.filter (fun t => t.loc.path == path)).map (fun x => replayAt s.pending x.loc x) ++
        (s.disk.filter (fun t => t.loc.path != path)).map (fun x => replayAt s.pending x.loc x)) := by
    intro s
    unfold State.display
    rw [← List.map_append]
    exact ((List.filter_append_perm (fun t => t.loc.path == path) s.disk).symm).map _
  have perm : List.Perm a.display b.display := by
    refine (parts a).trans ?_
    rw [own.rows, others.rows]
    exact (parts b).symm
  rw [agenda_perm_invariant_proof _ _ _ once perm, (Prod.mk.inj rest).1]

theorem onlyNote_starts (parse : Parser) (path : Nat) (file : Bytes) (today : Date) :
    StartsFrom parse path file (onlyNote parse path file today) := by
  refine ⟨List.filter_eq_self.2 (fun t ht => ?_), by simp [onlyNote, initState],
    by simp [onlyNote, initState]⟩
  simpa using tasksOf_path parse path file t ht

def History.leaves (path : Nat) (start : State) (h : History) : Prop :=
  h.others.disk = start.disk.filter (fun t => t.loc.path != path) ∧
    h.others.pending = start.pending ∧
    h.others.tickets.filter (fun t => t.2 != path) = start.tickets.filter (fun t => t.2 != path)

theorem ask_leaves {path : Nat} {start : State} {h : History} (want : Want) (line : Option Nat)
    (same : h.leaves path start) : (h.ask path want line).leaves path start := by
  refine ⟨same.1, same.2.1, ?_⟩
  cases want <;> simp [History.ask, List.filter_append, same.2.2]

theorem next_leaves {path : Nat} {start : State} {h : History} (parse : Parser) (e : Event)
    (own : ∀ op, e ≠ .elsewhere op) (same : h.leaves path start) :
    (h.next parse path e).leaves path start := by
  cases e with
  | elsewhere op => exact absurd rfl (own op)
  | click offset a =>
    simp only [History.next]
    split
    · exact ask_leaves _ _ same
    · exact same
  | undo id =>
    simp only [History.next]
    split
    · exact ask_leaves _ _ same
    · exact same
  | _ => simp only [History.next]; first | exact same | (split <;> exact same)

theorem history_leaves (parse : Parser) (path : Nat) (file : Bytes) (start : State)
    (events : List Event) (own : ∀ op, .elsewhere op ∉ events) :
    (history parse path file start events).leaves path start := by
  have all : ∀ (events : List Event) (h : History), (∀ op, .elsewhere op ∉ events) →
      h.leaves path start → (events.foldl (History.next parse path) h).leaves path start := by
    intro events
    induction events with
    | nil => exact fun _ _ same => same
    | cons e events ih =>
      intro h own same
      refine ih _ (fun op hop => own op (List.mem_cons_of_mem _ hop)) (next_leaves parse e ?_ same)
      rintro op rfl
      exact own op List.mem_cons_self
  exact all events _ own ⟨rfl, rfl, rfl⟩

theorem agenda_rows (parse : Parser) (path : Nat) (h : History) :
    ∃ rows waiting, (h.agenda parse path).disk = h.others.disk ++ rows ∧
      (h.agenda parse path).pending = h.others.pending ++ waiting ∧
      (∀ t ∈ rows, t.loc.path = path) ∧ ∀ p ∈ waiting, p.loc.path = path := by
  refine ⟨_, _, rfl, rfl, tasksOf_path parse path h.shown, fun p hp => ?_⟩
  obtain ⟨q, _, hq⟩ := List.mem_filterMap.1 hp
  split at hq
  · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hq
    obtain ⟨n, _, hf⟩ := Option.bind_eq_some_iff.1 ht
    exact tasksOf_path parse path h.shown t (List.mem_of_find?_eq_some hf)
  · cases hq

theorem other_notes_stay_untouched (go : SessionFn) (shows : ShowsTheFileAndWhatWaits go)
    (parse : Parser) (path : Nat) (file : Bytes) (start : State) (events : List Event)
    (starts : StartsFrom parse path file start) (own : ∀ op, .elsewhere op ∉ events) :
    let after := (go parse path file start events).agenda
    SameFor (fun f => f != path) after start ∧
      after.tickets.filter (fun t => t.2 != path) = start.tickets.filter (fun t => t.2 != path) := by
  obtain ⟨_, others, rest⟩ := shows parse path file start events starts
  obtain ⟨disk, pending, tickets⟩ := history_leaves parse path file start events own
  obtain ⟨rows, waiting, hd, hp, rowsOwn, waitingOwn⟩ :=
    agenda_rows parse path (history parse path file start events)
  have noRows : rows.filter (fun t => t.loc.path != path) = [] :=
    List.filter_eq_nil_iff.2 (fun t ht => by simp [rowsOwn t ht])
  have noWaiting : waiting.filter (fun p => p.loc.path != path) = [] :=
    List.filter_eq_nil_iff.2 (fun p hp => by simp [waitingOwn p hp])
  simp only [Prod.mk.injEq] at rest
  refine ⟨⟨others.1.trans ?_, others.2.trans ?_⟩, ?_⟩
  · rw [hd, disk, List.filter_append, noRows, List.append_nil, List.filter_filter]
    simp
  · rw [hp, pending, List.filter_append, noWaiting, List.append_nil]
  · rw [rest.2.1]
    exact tickets

theorem one_note_is_the_simple_case (go : SessionFn) (shows : ShowsTheFileAndWhatWaits go)
    (parse : Parser) (path : Nat) (file : Bytes) (today : Date) (events : List Event)
    (alone : ∀ op, .elsewhere op ∉ events) :
    (go parse path file (onlyNote parse path file today) events).agenda =
      (history parse path file (onlyNote parse path file today) events).agenda parse path := by
  obtain ⟨own, others, rest⟩ := shows parse path file _ events (onlyNote_starts parse path file today)
  obtain ⟨disk, pending, _⟩ := history_leaves parse path file (onlyNote parse path file today) events alone
  have disk : (history parse path file (onlyNote parse path file today) events).others.disk = [] := by
    rw [disk, List.filter_eq_nil_iff]
    intro t ht
    simpa using tasksOf_path parse path file t ht
  generalize history parse path file (onlyNote parse path file today) events = h at *
  generalize (go parse path file (onlyNote parse path file today) events).agenda = a at *
  obtain ⟨rowsHere, waitingHere, hd, hp, rowsOwn, waitingOwn⟩ := agenda_rows parse path h
  have rows : ∀ t ∈ (h.agenda parse path).disk, t.loc.path = path := by
    rw [hd, disk]; exact rowsOwn
  have waiting : ∀ p ∈ (h.agenda parse path).pending, p.loc.path = path := by
    rw [hp, pending]; exact waitingOwn
  have both : ∀ {α : Type} (l m : List α) (f : α → Nat), (∀ x ∈ m, f x = path) →
      l.filter (fun x => f x == path) = m.filter (fun x => f x == path) →
      l.filter (fun x => f x != path) = m.filter (fun x => f x != path) → l = m := by
    intro α l m f all mine theirs
    have m0 : m.filter (fun x => f x != path) = [] :=
      List.filter_eq_nil_iff.2 (fun x hx => by simp [all x hx])
    have m1 : m.filter (fun x => f x == path) = m :=
      List.filter_eq_self.2 (fun x hx => by simp [all x hx])
    rw [m0, List.filter_eq_nil_iff] at theirs
    have l1 : l.filter (fun x => f x == path) = l :=
      List.filter_eq_self.2 (fun x hx => by simpa using theirs x hx)
    rwa [m1, l1] at mine
  have hd := both a.disk (h.agenda parse path).disk (·.loc.path) rows own.1 others.1
  have hp := both a.pending (h.agenda parse path).pending (·.loc.path) waiting own.2 others.2
  cases a
  simp only [Prod.mk.injEq] at rest
  simp only at hd hp
  rw [hd, hp, rest.1, rest.2.1, rest.2.2]

theorem only_one {α : Type} {p : α → Bool} {l : List α} (once : l.countP p = 1) {x y : α}
    (hx : x ∈ l) (px : p x = true) (hy : y ∈ l) (py : p y = true) : x = y := by
  rw [List.countP_eq_length_filter] at once
  obtain ⟨z, hz⟩ := List.length_eq_one_iff.1 once
  have mx : x ∈ l.filter p := List.mem_filter.2 ⟨hx, px⟩
  have my : y ∈ l.filter p := List.mem_filter.2 ⟨hy, py⟩
  rw [hz, List.mem_singleton] at mx my
  rw [mx, my]

theorem stored_task_is_unique {file : Bytes} {entries : List Entry} {s : Stored} {a b : Entry}
    (ha : IsStoredTask file entries s a) (hb : IsStoredTask file entries s b) : a = b :=
  only_one ha.2.2.1 ha.1 (by simpa using ha.2.1) hb.1 (by simpa using hb.2.1)

theorem outcome_is_unique {e : Entry} {today : Date} {a : Action} {x y : Task}
    (hx : x ∈ outcomes e today a) (hy : y ∈ outcomes e today a) : x = y := by
  unfold outcomes accepted at hx hy
  split at hx <;> simp_all

theorem act_is_settled (w w' : RunFn) (h1 : ActVerdictIsExact w) (h1' : ActVerdictIsExact w')
    (h2 : TouchesOnlyCheckboxAndTokens w) (h2' : TouchesOnlyCheckboxAndTokens w')
    (h3 : UnchangedUnlessWritten w) (h3' : UnchangedUnlessWritten w') (parse : Parser) (path : Nat)
    (file : Bytes) (s : Stored) (today : Date) (a : Action) :
    (w parse path file (.act s today a)).file = (w' parse path file (.act s today a)).file ∧
      (w parse path file (.act s today a)).verdict.isWritten =
        (w' parse path file (.act s today a)).verdict.isWritten := by
  obtain ⟨u1, u2, u3, u4, u5⟩ := h1 parse path file s today a
  obtain ⟨v1, v2, v3, v4, v5⟩ := h1' parse path file s today a
  have same : ∀ v : Verdict, v.isWritten = false →
      ((w parse path file (.act s today a)).verdict = v ↔
        (w' parse path file (.act s today a)).verdict = v) := by
    intro v hv
    cases v with
    | written x => cases hv
    | refused why => exact (u4 why).trans (v4 why).symm
    | aborted why =>
      cases why with
      | notUtf8 => exact u1.trans v1.symm
      | notFound => exact u2.trans v2.symm
      | ambiguous => exact u3.trans v3.symm
      | unsafeEdit => exact u5.trans v5.symm
  cases hw : (w parse path file (.act s today a)).verdict.isWritten with
  | false =>
    have hw' : (w' parse path file (.act s today a)).verdict.isWritten = false := by
      rw [(same _ hw).1 rfl]; exact hw
    rw [(h3 _ _ _ _).2 hw, (h3' _ _ _ _).2 hw', hw']
    exact ⟨rfl, rfl⟩
  | true =>
    have hw' : (w' parse path file (.act s today a)).verdict.isWritten = true := by
      cases h : (w' parse path file (.act s today a)).verdict.isWritten with
      | true => rfl
      | false => rw [(same _ h).2 rfl, h] at hw; cases hw
    obtain ⟨e, _, he, _, new, hnew, edits, _, find, wrote⟩ := h2 parse path file s today a hw
    obtain ⟨e', _, he', _, new', hnew', edits', _, find', wrote'⟩ := h2' parse path file s today a hw'
    cases stored_task_is_unique he he'
    cases outcome_is_unique hnew hnew'
    rw [find] at find'
    cases find'
    rw [wrote, wrote', hw']
    exact ⟨rfl, rfl⟩

theorem mem_spots {rc : Receipt} {text : Bytes} {at_ : Nat} (range : at_ ∈ List.range (text.length + 1))
    (there : StillThere rc text at_) : at_ ∈ spots rc text :=
  List.mem_filter.2 ⟨range, decide_eq_true there⟩

theorem undo_is_settled (w w' : RunFn) (h1 : UndoVerdictIsExact w) (h1' : UndoVerdictIsExact w')
    (h2 : UndoRestoresOnlyItsOwnLine w) (h2' : UndoRestoresOnlyItsOwnLine w')
    (h3 : UnchangedUnlessWritten w) (h3' : UnchangedUnlessWritten w') (h4 : UndoRestoresTheFile w)
    (h4' : UndoRestoresTheFile w') (h5 : OnlyTheTargetLineChanges w)
    (parse parse' : Parser) (path path' : Nat) (file later : Bytes) (s : Stored) (today : Date)
    (a : Action) (x x' : Written) (acted : (w parse path file (.act s today a)).verdict = .written x)
    (acted' : (w' parse path file (.act s today a)).verdict = .written x')
    (receipt : x.receipt = x'.receipt) :
    (w parse' path' later (.undo x.receipt)).file = (w' parse' path' later (.undo x.receipt)).file ∧
      (w parse' path' later (.undo x.receipt)).verdict.isWritten =
        (w' parse' path' later (.undo x.receipt)).verdict.isWritten := by
  obtain ⟨u1, u2, u3, u4, u5⟩ := h1 parse' path' later x.receipt
  obtain ⟨v1, v2, v3, v4, v5⟩ := h1' parse' path' later x.receipt
  have same : ∀ v : Verdict, v.isWritten = false →
      ((w parse' path' later (.undo x.receipt)).verdict = v ↔
        (w' parse' path' later (.undo x.receipt)).verdict = v) := by
    intro v hv
    cases v with
    | written x => cases hv
    | refused why => exact ⟨fun h => absurd h (u4 why), fun h => absurd h (v4 why)⟩
    | aborted why =>
      cases why with
      | notUtf8 => exact u1.trans v1.symm
      | notFound => exact u2.trans v2.symm
      | ambiguous => exact ⟨fun h => absurd h u3, fun h => absurd h v3⟩
      | unsafeEdit => exact u5.trans v5.symm
  cases hw : (w parse' path' later (.undo x.receipt)).verdict.isWritten with
  | false =>
    have hw' : (w' parse' path' later (.undo x.receipt)).verdict.isWritten = false := by
      rw [(same _ hw).1 rfl]; exact hw
    rw [(h3 _ _ _ _).2 hw, (h3' _ _ _ _).2 hw', hw']
    exact ⟨rfl, rfl⟩
  | true =>
    have hw' : (w' parse' path' later (.undo x.receipt)).verdict.isWritten = true := by
      cases h : (w' parse' path' later (.undo x.receipt)).verdict.isWritten with
      | true => rfl
      | false => rw [(same _ h).2 rfl, h] at hw; cases hw
    obtain ⟨e, _, he, count, at_, range, line, where_, out⟩ :=
      h2 parse parse' path path' file later s today a x acted hw
    obtain ⟨e', _, he', count', at', range', line', where', out'⟩ :=
      h2' parse parse' path path' file later s today a x' acted' (by rw [← receipt]; exact hw')
    obtain ⟨_, _, text, r, _, hr, offset, _⟩ := h4 parse path file s today a x acted
    obtain ⟨_, _, text', r', _, hr', offset', _⟩ := h4' parse path file s today a x' acted'
    cases stored_task_is_unique he he'
    cases stored_task_is_unique he hr
    cases stored_task_is_unique he hr'
    rw [← text] at count line where_ out
    rw [← text', ← receipt] at count' line' where' out'
    have spot : at_ ∈ spots x.receipt (bodyOf later) :=
      mem_spots range (by unfold StillThere; rw [offset]; exact ⟨line, count, where_⟩)
    have spot' : at' ∈ spots x.receipt (bodyOf later) :=
      mem_spots range' (by unfold StillThere; rw [offset]; exact ⟨line', count', where'⟩)
    obtain ⟨t, _, target, _⟩ := h5 parse' path' later (.undo x.receipt) hw
    have target : spots x.receipt (bodyOf later) = [t.offset] := target
    rw [target, List.mem_singleton] at spot spot'
    rw [out, out', spot, spot', hw']
    exact ⟨rfl, rfl⟩

end StrataWriteback
