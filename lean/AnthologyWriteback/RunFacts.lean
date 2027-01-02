import AnthologyWriteback.WriteFacts

namespace AnthologyWriteback

open Anthology AnthologyAgenda
open AnthologyParse (Span)

abbrev PlanFn := Bytes → TaskSyntax → Task → Task → Action → List (List Splice)

def PlansThePermittedEdits (plan : PlanFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (text : Bytes), ∀ e ∈ entriesOf parse path text,
    lineOk text e.source = true → ∀ (today : Date) (a : Action), ∀ new ∈ outcomes e today a,
      plan text e.source e.task new a = permitted text e.source e.task new a

theorem picked_tokens {α : Type} (l : List Token) (pick : Token → Option (Token × α))
    (wanted : Token → Bool) (same : ∀ t, (pick t).map (·.1) = if wanted t then some t else none) :
    (l.filterMap pick).map (·.1) = l.filter wanted := by
  rw [List.map_filterMap, funext same]
  induction l with
  | nil => rfl
  | cons t l ih => cases h : wanted t <;> simp [h, ih]

theorem sched_tokens (text : Bytes) (r : TaskSyntax) :
    (schedTokens text r).map (·.1) = meaningTokens text r Meaning.isSched := by
  refine picked_tokens _ _ _ (fun t => ?_)
  rcases meaning text t with _ | (_ | _ | _ | _) <;> rfl

theorem due_tokens (text : Bytes) (r : TaskSyntax) :
    (dueTokens text r).map (·.1) = meaningTokens text r Meaning.isDue := by
  refine picked_tokens _ _ _ (fun t => ?_)
  rcases meaning text t with _ | (_ | _ | _ | _) <;> rfl

theorem repeat_tokens (text : Bytes) (r : TaskSyntax) :
    (repeatTokens text r).map (·.1) = meaningTokens text r Meaning.isRepeat := by
  refine picked_tokens _ _ _ (fun t => ?_)
  rcases meaning text t with _ | (_ | _ | _ | _) <;> rfl

theorem invalid_tokens (text : Bytes) (r : TaskSyntax) :
    invalidTokens text r = meaningTokens text r Meaning.isInvalid := by
  refine List.filter_congr (fun t _ => ?_)
  rcases meaning text t with _ | (_ | _ | _ | _) <;> rfl

theorem cutToken_is_cutEdit (text : Bytes) (t : Token) : cutToken text t = cutEdit text t := by
  unfold cutToken cutEdit
  cases text[t.span.start - 1]? with
  | none => simp
  | some prev =>
    cases text[t.span.stop]? with
    | none => cases h : isBlank prev <;> simp [h]
    | some next => cases h : isBlank prev <;> cases h' : isBlank next <;> cases h'' : isEol next <;>
        simp [h, h', h'']

theorem filter_one {α : Type} [DecidableEq α] {l : List α} {p : α → Bool} {x : α} (once : l.Nodup)
    (here : x ∈ l) (only : ∀ y ∈ l, p y = true ↔ y = x) : l.filter p = [x] := by
  have same : l.filter p = l.filter (· == x) :=
    List.filter_congr (fun y hy => by rw [Bool.eq_iff_iff, only y hy, beq_iff_eq])
  rw [same, List.filter_beq, once.count, ite_eq_left here]
  rfl

theorem blank_tail (rest : Bytes) (i : Nat) (low : rest.length -
    (rest.reverse.takeWhile isBlank).length ≤ i) (high : i < rest.length) :
    ∃ c, rest[i]? = some c ∧ isBlank c = true := by
  have tail := drop_takeWhile_reverse isBlank rest
  have byte : rest[i]? = (rest.drop (rest.length - (rest.reverse.takeWhile isBlank).length))[i -
      (rest.length - (rest.reverse.takeWhile isBlank).length)]? := by
    rw [List.getElem?_drop]; congr 1; omega
  refine ⟨rest[i], List.getElem?_eq_getElem high, ?_⟩
  rw [tail, List.getElem?_eq_getElem high] at byte
  have mem := List.mem_of_getElem? byte.symm
  exact List.all_eq_true.1 List.all_takeWhile _ (List.mem_reverse.1 mem)

theorem before_tail (rest : Bytes) (h : 0 < rest.length - (rest.reverse.takeWhile isBlank).length) :
    ∃ c, rest[rest.length - (rest.reverse.takeWhile isBlank).length - 1]? = some c ∧
      isBlank c = false := by
  have next := head_dropWhile isBlank rest.reverse
  have byte : (rest.reverse.drop (rest.reverse.takeWhile isBlank).length).head? =
      rest[rest.length - (rest.reverse.takeWhile isBlank).length - 1]? := by
    rw [List.head?_drop, List.getElem?_reverse (by omega)]
    congr 1
    omega
  rw [byte] at next
  have bound : rest.length - (rest.reverse.takeWhile isBlank).length - 1 < rest.length := by omega
  refine ⟨_, List.getElem?_eq_getElem bound, ?_⟩
  rw [List.getElem?_eq_getElem bound] at next
  simpa using next

theorem one_place_at_the_end (text : Bytes) (r : TaskSyntax)
    (inside : r.checkbox.stop ≤ r.lineStop text) (fits : r.lineStop text ≤ text.length) :
    ((List.range (r.lineStop text + 1)).drop r.checkbox.stop).filter (beforeTrailingBlanks text r) =
      [lineEnd text r] := by
  let rest := slice text ⟨r.checkbox.stop, r.lineStop text⟩
  have len : rest.length = r.lineStop text - r.checkbox.stop := slice_length text fits
  have run := takeWhile_length_le isBlank rest.reverse
  rw [List.length_reverse] at run
  have is : lineEnd text r =
      r.checkbox.stop + (rest.length - (rest.reverse.takeWhile isBlank).length) := rfl
  have byte : ∀ i, i < rest.length → rest[i]? = text[r.checkbox.stop + i]? := by
    intro i hi
    have := slice_reads_the_bytes_of_the_span text ⟨r.checkbox.stop, r.lineStop text⟩ i
    simp only at this
    rw [ite_eq_left (by omega)] at this
    exact this
  have tail : ∀ i, lineEnd text r ≤ i → i < r.lineStop text →
      ∃ c, text[i]? = some c ∧ isBlank c = true := by
    intro i low high
    obtain ⟨c, hc, blank⟩ := blank_tail rest (i - r.checkbox.stop) (by omega) (by omega)
    rw [byte _ (by omega), show r.checkbox.stop + (i - r.checkbox.stop) = i by omega] at hc
    exact ⟨c, hc, blank⟩
  have last : lineEnd text r = r.checkbox.stop ∨
      ∃ c, text[lineEnd text r - 1]? = some c ∧ isBlank c = false := by
    by_cases h : 0 < rest.length - (rest.reverse.takeWhile isBlank).length
    · obtain ⟨c, hc, solid⟩ := before_tail rest h
      rw [byte _ (by omega)] at hc
      refine Or.inr ⟨c, ?_, solid⟩
      rw [← hc]
      congr 1
      omega
    · exact Or.inl (by omega)
  have list : (List.range (r.lineStop text + 1)).drop r.checkbox.stop =
      List.range' r.checkbox.stop (r.lineStop text + 1 - r.checkbox.stop) := by
    rw [List.range_eq_range', List.drop_range']
    simp
  rw [list]
  refine filter_one List.nodup_range' (List.mem_range'_1.2 ⟨by omega, by omega⟩) (fun y hy => ?_)
  obtain ⟨low, high⟩ := List.mem_range'_1.1 hy
  have all : (slice text ⟨y, r.lineStop text⟩).all isBlank = true ↔
      ∀ i, y ≤ i → i < r.lineStop text → ∃ c, text[i]? = some c ∧ isBlank c = true := by
    rw [List.all_eq_true]
    constructor
    · intro h i a b
      have eq := slice_reads_the_bytes_of_the_span text ⟨y, r.lineStop text⟩ (i - y)
      simp only at eq
      rw [ite_eq_left (by omega), show y + (i - y) = i by omega,
        List.getElem?_eq_getElem (show i < text.length by omega)] at eq
      exact ⟨_, List.getElem?_eq_getElem (by omega), h _ (List.mem_of_getElem? eq)⟩
    · intro h c hc
      obtain ⟨i, bound, rfl⟩ := List.getElem_of_mem hc
      rw [slice_length text fits] at bound
      have eq := slice_reads_the_bytes_of_the_span text ⟨y, r.lineStop text⟩ i
      simp only at eq
      rw [ite_eq_left (by omega), List.getElem?_eq_getElem (by rw [slice_length text fits]; omega)] at eq
      obtain ⟨c, hc, blank⟩ := h (y + i) (by omega) (by omega)
      rw [hc] at eq
      rw [Option.some.inj eq]
      exact blank
  simp only [beforeTrailingBlanks, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, all]
  constructor
  · rintro ⟨blank, start⟩
    rcases Nat.lt_trichotomy y (lineEnd text r) with lt | eq | gt
    · rcases last with first | ⟨c, hc, solid⟩
      · omega
      · obtain ⟨c', hc', blank'⟩ := blank (lineEnd text r - 1) (by omega) (by omega)
        rw [hc] at hc'
        cases hc'
        rw [solid] at blank'
        cases blank'
    · exact eq
    · rcases start with first | solid
      · omega
      · obtain ⟨c, hc, blank'⟩ := tail (y - 1) (by omega) (by omega)
        simp [hc, blank'] at solid
  · rintro rfl
    refine ⟨tail, last.imp id ?_⟩
    rintro ⟨c, hc, solid⟩
    simp [hc, solid]

theorem box_inside {text : Bytes} {r : TaskSyntax} (ok : lineOk text r = true) :
    r.checkbox.stop ≤ r.lineStop text ∧ r.lineStop text ≤ text.length := by
  obtain ⟨⟨before, after, rfl, box⟩, _⟩ := (checks_an_open_task_line text r).1 ok
  have stop : r.lineStop (before ++ [91, 32, 93] ++ after) = before.length +
      (([91, 32, 93] ++ after).takeWhile (fun c => !isEol c)).length := by
    simp [TaskSyntax.lineStop, lineStop, box]
  have run := takeWhile_length_le (fun c => !isEol c) ([91, 32, 93] ++ after)
  have three : (([91, 32, 93] ++ after).takeWhile (fun c => !isEol c)).length =
      3 + (after.takeWhile (fun c => !isEol c)).length := by
    simp [isEol]; omega
  simp only [List.length_append] at run ⊢
  rw [stop, box]
  have box3 : ([91, 32, 93] : Bytes).length = 3 := rfl
  refine ⟨?_, by omega⟩
  show before.length + 3 ≤ _
  omega

theorem sched_edits {text : Bytes} {e : Entry} (ok : lineOk text e.source = true)
    (read : e.task.sched = (schedTokens text e.source).head?.map (·.2)) (d : Date) :
    setSched text e.source (some d) = (schedEdits text e.source e.task d).map (fun x => [x]) := by
  have tokens := sched_tokens text e.source
  cases h : schedTokens text e.source with
  | nil =>
    have none : e.task.sched.isSome = false := by simp [read, h]
    simp [setSched, h, schedEdits, none, one_place_at_the_end text e.source (box_inside ok).1
      (box_inside ok).2]
  | cons x rest =>
    have some_ : e.task.sched.isSome = true := by simp [read, h]
    rw [h] at tokens
    simp [setSched, h, schedEdits, some_, ← tokens]

theorem due_edits {text : Bytes} {e : Entry}
    (read : e.task.due = (dueTokens text e.source).head?.map (·.2)) (has : e.task.due ≠ none)
    (d : Date) : setDue text e.source (some d) = dueEdits text e.source d ∧
      ∃ y, dueEdits text e.source d = [y] := by
  have tokens := due_tokens text e.source
  cases h : dueTokens text e.source with
  | nil => simp [read, h] at has
  | cons x rest =>
    rw [h] at tokens
    simp [setDue, h, dueEdits, ← tokens]

theorem rule_text (rule : Rule) : tokenText (.repeats rule) = ruleText rule := by
  cases rule <;> rfl

theorem sched_text (d : Date) : 32 :: tokenText (.sched d) = schedText d := rfl

theorem places_are {text : Bytes} {r : TaskSyntax} (ok : lineOk text r = true) :
    places text r = [lineEnd text r, r.checkbox.stop] := by
  simp [places, one_place_at_the_end text r (box_inside ok).1 (box_inside ok).2]

theorem put_due_edits {path : Nat} {text : Bytes} {r : TaskSyntax} (ok : lineOk text r = true)
    (new : Task) (d : Date) :
    putDue text r d = permitted text r (taskOf path text r) new (.setDue d) := by
  have tokens := due_tokens text r
  have read : (taskOf path text r).due = (dueTokens text r).head?.map (·.2) := rfl
  cases h : dueTokens text r with
  | nil => simp [putDue, permitted, h, read, places_are ok, insertToken, insertAt, dueText, tokenText]
  | cons x rest =>
    rw [h] at tokens
    simp [putDue, permitted, h, read, setDue, dueEdits, ← tokens]

theorem put_repeat_edits {path : Nat} {text : Bytes} {r : TaskSyntax} (ok : lineOk text r = true)
    (new : Task) (rule : Rule) (to : Option Date) :
    putRepeat text r rule to = permitted text r (taskOf path text r) new (.setRepeat rule to) := by
  have tokens := repeat_tokens text r
  have schedTokens_ := sched_tokens text r
  have read : (taskOf path text r).rule = (repeatTokens text r).head?.map (·.2) := rfl
  have readSched : (taskOf path text r).sched = (schedTokens text r).head?.map (·.2) := rfl
  cases h : repeatTokens text r <;> rw [h] at tokens <;> cases to <;>
    cases h' : schedTokens text r <;> rw [h'] at schedTokens_ <;>
    simp [putRepeat, putRule, permitted, ruleEdits, schedEdits, h, h', read, readSched, setSched,
      places_are ok, one_place_at_the_end text r (box_inside ok).1 (box_inside ok).2, insertToken,
      insertAt, rule_text, sched_text, repeatFirst, ← tokens, ← schedTokens_]

theorem acted {e : Entry} {today : Date} {a : Action} {new : Task} (h : new ∈ outcomes e today a) :
    applyAction true true today e.task a = .updated new := by
  unfold outcomes at h
  simp only [actOn, List.find?_cons, beq_self_eq_true] at h
  split at h
  · simp [accepted] at h
  · cases hr : applyAction true true today e.task a with
    | refused why => simp [hr, accepted] at h
    | updated t => simp only [hr, accepted, List.mem_singleton] at h; rw [h]

theorem plans_the_permitted_edits : PlansThePermittedEdits plans := by
  intro parse path text e he ok today a new hnew
  have does := acted hnew
  obtain ⟨r, _, rfl⟩ := List.mem_map.1 he
  have sched : ∀ d, setSched text r (some d) =
      (schedEdits text r (entryOf path text r).task d).map (fun x => [x]) :=
    sched_edits (e := entryOf path text r) ok rfl
  have due : (entryOf path text r).task.due ≠ none → ∀ d,
      setDue text r (some d) = dueEdits text r d ∧ ∃ y, dueEdits text r d = [y] :=
    due_edits (e := entryOf path text r) rfl
  show plans text r (entryOf path text r).task new a =
    permitted text r (entryOf path text r).task new a
  have invalid : (entryOf path text r).task.invalid = (invalidTokens text r).length := rfl
  have setsRepeat := put_repeat_edits (path := path) ok new
  have setsDue := put_due_edits (path := path) ok new
  change ∀ rule to, putRepeat text r rule to =
    permitted text r (entryOf path text r).task new (.setRepeat rule to) at setsRepeat
  change ∀ d, putDue text r d = permitted text r (entryOf path text r).task new (.setDue d) at setsDue
  generalize (entryOf path text r).task = old at *
  cases a with
  | cancel => rfl
  | setRepeat rule to => exact setsRepeat rule to
  | setDue d => exact setsDue d
  | defer d =>
    cases does
    simp [plans, permitted, sched]
  | deferDay =>
    simp only [applyAction] at does
    split at does
    · cases does
    · cases does
      simp [plans, permitted, sched]
  | removeInvalid =>
    simp only [applyAction] at does
    split at does
    · cases does
    · rename_i some_
      rw [invalid] at some_
      simp only [plans, permitted, ← invalid_tokens]
      cases h : invalidTokens text r with
      | nil => simp [h] at some_
      | cons t rest => simp [cutToken_is_cutEdit]
  | removeRepeat =>
    simp only [plans, permitted, ← repeat_tokens, List.map_map, Function.comp_def,
      cutToken_is_cutEdit]
  | done =>
    cases hr : old.rule with
    | none => simp [plans, permitted, hr]
    | some rule =>
      simp only [applyAction, hr] at does
      split at does
      · cases does
      · cases does
        obtain ⟨placed, _, _, _, noDue, noSched, both⟩ :=
          advance_advances_by_the_rule ⟨old.sched, old.due⟩ rule today
        simp only [plans, permitted, hr, Option.isNone_some, Bool.false_eq_true, ite_false]
        cases hd : old.due with
        | none =>
          rw [hd] at noDue
          rw [noDue rfl]
          simp [sched, setDue, inOrder]
        | some due' =>
          have due := due (by simp [hd])
          cases hs : old.sched with
          | none =>
            rw [hs, hd] at noSched
            rw [noSched rfl (by simp)]
            obtain ⟨set, y, one⟩ := due placed
            simp [setSched, set, one, inOrder]
          | some sched' =>
            rw [hs, hd] at both
            rw [both sched' due' rfl rfl]
            obtain ⟨set, y, one⟩ := due (addDays placed (max 0 (toDays due' - toDays sched')))
            simp [sched, set, one, inOrder]
            exact List.map_eq_flatMap

def WritesTheFirstSafeEdit (parse : Parser) (path : Nat) (file : Bytes) (e : Entry) (new : Task)
    (candidates : List (List Splice)) (r : Result) : Prop :=
  let text := bodyOf file
  let safe := fun edits => insideLine text e.offset edits && faithful parse path text e new edits
  (∀ earlier edits later, candidates = earlier ++ edits :: later → (∀ o ∈ earlier, safe o = false) →
    safe edits = true → r = ⟨file, bomOf file ++ splice text edits, .written ⟨hull edits,
      entriesOf parse path (splice text edits),
      ⟨splice text edits, e.offset, e.task, invert text 0 0 edits⟩⟩⟩) ∧
  ((∀ edits ∈ candidates, safe edits = false) → r = ⟨file, file, .aborted .unsafeEdit⟩)

def CarriesOutTheRequest (w : RunFn) : Prop :=
  ∀ (parse : Parser) (path : Nat) (file : Bytes),
    let text := bodyOf file
    let entries := entriesOf parse path text
    (isUtf8 file = false → ∀ q, w parse path file q = ⟨file, file, .aborted .notUtf8⟩) ∧
    (isUtf8 file = true → ∀ (s : Stored) (today : Date) (a : Action),
      let r := w parse path file (.act s today a)
      (locate file entries s = .notFound → r = ⟨file, file, .aborted .notFound⟩) ∧
      (locate file entries s = .ambiguous → r = ⟨file, file, .aborted .ambiguous⟩) ∧
      ∀ e, locate file entries s = .found e →
        (∀ why, actOn true true [e.task] today e.task.loc a = .refused why →
          r = ⟨file, file, .refused why⟩) ∧
        ∀ new, actOn true true [e.task] today e.task.loc a = .updated new →
          WritesTheFirstSafeEdit parse path file e (reflag new)
            (if lineOk text e.source then plans text e.source e.task new a else []) r) ∧
    (isUtf8 file = true → ∀ rc : Receipt,
      let r := w parse path file (.undo rc)
      (rc.place text = none → r = ⟨file, file, .aborted .notFound⟩) ∧
      ∀ at_, rc.place text = some at_ →
        let there := entries.filter (fun e => e.offset == at_)
        (there.length ≠ 1 → r = ⟨file, file, .aborted .notFound⟩) ∧
        ∀ e, there = [e] →
          WritesTheFirstSafeEdit parse path file e { rc.task with loc := e.task.loc }
            [rc.back.map (slide rc.offset at_)] r)

theorem next_line_starts_later {text line line' : Bytes} {a b : Nat} (ha : IsLineAt text a line)
    (hb : IsLineAt text b line') (lt : a < b) : a + line.length < b := by
  by_cases h : a + line.length < b
  · exact h
  · exfalso
    obtain ⟨_, split, clean, _⟩ := ha
    obtain ⟨le, _, _, _, first⟩ := hb
    rcases first with zero | eol
    · omega
    · rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left le,
        List.getElem?_take_of_lt (by omega)] at eol
      have byte : text[b - 1]? = line[b - 1 - a]? := by
        conv => lhs; rw [split]
        have len : (text.take a).length = a := by simp; omega
        rw [List.append_assoc, List.getElem?_append_right (by omega), len,
          List.getElem?_append_left (by omega)]
      rw [byte, List.getElem?_eq_getElem (by omega)] at eol
      have := List.all_eq_true.1 clean _ (List.getElem_mem (show b - 1 - a < line.length by omega))
      simp only [Option.any_some] at eol
      simp [eol] at this

theorem entry_line {parse : Parser} {path : Nat} {text : Bytes} {e : Entry}
    (h : e ∈ entriesOf parse path text) : IsLineAt text e.offset e.line := by
  obtain ⟨r, _, rfl⟩ := List.mem_map.1 h
  exact isLineAt_everywhere text r.checkbox.start

theorem expected_is_carried {parse : Parser} {path : Nat} {text : Bytes} {e : Entry} {new : Task}
    {line : Bytes} {edits : List Splice} (he : e ∈ entriesOf parse path text)
    (inside : insideLine text e.offset edits = true) :
    expected (entriesOf parse path text) e.offset new line (hull edits) =
      (entriesOf parse path text).map (fun x => if x.offset = e.offset then ⟨new, line⟩
        else carried e.offset text.length (splice text edits).length x.toFacts) := by
  obtain ⟨ne, within, ordered⟩ := ((insideLine_stays_inside_the_line text e.offset edits).1).1 inside
  have own := entry_line he
  have stop : lineStop text e.offset = e.offset + e.line.length := by
    rw [← lineStop_eq, (isLineAt_is_lineAt own).1, (isLineAt_is_lineAt own).2]
  have ends : e.offset + e.line.length ≤ text.length := by
    have len := congrArg List.length own.2.1
    have le := own.1
    simp only [List.length_append, List.length_take, List.length_drop] at len
    omega
  obtain ⟨first, hfirst⟩ := Option.isSome_iff_exists.1 (List.isSome_head?.2 ne)
  obtain ⟨last, hlast⟩ : ∃ last, edits.getLast? = some last :=
    ⟨edits.getLast ne, List.getLast?_eq_some_getLast ne⟩
  have fits : InOrderWithin text edits := ⟨fun x hx => by have := within x hx; omega, ordered⟩
  obtain ⟨start, old, between, len, eq⟩ := hull_covers_every_edit text first last edits fits hfirst hlast
  have a := within first (List.mem_of_mem_head? hfirst)
  have b := within last (List.mem_of_mem_getLast? hlast)
  have total := congrArg List.length eq
  simp only [List.length_append, List.length_take, List.length_drop] at total
  refine List.map_congr_left (fun x hx => ?_)
  split
  · rfl
  · rename_i other
    have facts : carried e.offset text.length (splice text edits).length x.toFacts =
        if x.offset < e.offset then x.toFacts else { x.toFacts with task := { x.task with
          loc := ⟨x.task.loc.path, x.offset + (splice text edits).length - text.length⟩ } } := rfl
    rw [facts]
    obtain ⟨before, _, _, _, after⟩ := remap_moves_positions (hull edits) x.offset
    by_cases lt : x.offset < e.offset
    · rw [ite_eq_left lt]
      have : movedBy (hull edits) x.offset = x.offset := by
        rw [movedBy, before (by omega)]; rfl
      rw [this]
      rfl
    · rw [ite_eq_right lt]
      have beyond := next_line_starts_later own (entry_line hx) (by omega)
      have : movedBy (hull edits) x.offset = x.offset + (splice text edits).length - text.length := by
        rw [movedBy, after (x.offset - last.span.stop) (by omega) (by omega)]
        show _ = _
        simp only [Option.getD_some]
        omega
      rw [this]

theorem safeEdit_is_faithful {parse : Parser} {path : Nat} {text : Bytes} {e : Entry} {new : Task}
    (he : e ∈ entriesOf parse path text) (edits : List Splice) :
    safeEdit {} parse path text e new edits =
      (insideLine text e.offset edits && faithful parse path text e new edits) := by
  cases inside : insideLine text e.offset edits with
  | false => simp [safeEdit, inside]
  | true =>
    rw [Bool.eq_iff_iff]
    simp only [safeEdit, inside, faithful, sameEncoding, expected_is_carried he inside,
      Bool.true_and, Bool.and_eq_true, beq_iff_eq, decide_eq_true_iff]
    constructor
    · rintro ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, f⟩
      exact ⟨⟨⟨⟨a, b⟩, c.symm⟩, f⟩, d⟩
    · rintro ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, f⟩
      exact ⟨⟨⟨⟨a, b⟩, c.symm⟩, f⟩, d⟩

theorem commit_writes {parse : Parser} {path : Nat} {file : Bytes} {e : Entry} {new : Task}
    (he : e ∈ entriesOf parse path (bodyOf file)) (candidates : List (List Splice)) :
    WritesTheFirstSafeEdit parse path file e new candidates
      (commit {} parse path file e new candidates) := by
  have safe := funext (safeEdit_is_faithful (new := new) he)
  refine ⟨fun earlier edits later split none ok => ?_, fun none => ?_⟩
  · have found : candidates.find? (safeEdit {} parse path (bodyOf file) e new) = some edits := by
      rw [safe]
      exact (find_first _ _ _).2 ⟨earlier, later, split, none, ok⟩
    simp only [commit, found]
  · have found : candidates.find? (safeEdit {} parse path (bodyOf file) e new) = Option.none := by
      rw [safe]
      exact List.find?_eq_none.2 (fun edits h => by simpa using none edits h)
    simp only [commit, found]

theorem locate_mem {file : Bytes} {entries : List Entry} {s : Stored} {e : Entry}
    (h : locate file entries s = .found e) : e ∈ entries := by
  have one : ∀ l : List Entry, toLocated l = .found e → e ∈ l := by
    intro l h
    match l with
    | [] => cases h
    | [_] => cases h; simp
    | _ :: _ :: _ => cases h
  simp only [locate] at h
  split at h
  · exact (List.mem_filter.1 (List.mem_filter.1 (one _ h)).1).1
  · split at h
    · exact (List.mem_filter.1 (one _ h)).1
    · cases h

theorem run_carries_out_the_request : CarriesOutTheRequest run := by
  intro parse path file
  refine ⟨fun bad q => by simp [run, runWith, bad, stopped], fun good s today a => ?_,
    fun good rc => ?_⟩
  · simp only [run, runWith, good, ite_true, actWith]
    refine ⟨fun h => by simp [h, stopped], fun h => by simp [h, stopped], fun e h => ?_⟩
    refine ⟨fun why no => by simp [h, no], fun new yes => ?_⟩
    simp only [h, yes]
    exact commit_writes (locate_mem h) _
  · simp only [run, runWith, good, ite_true, undoWith]
    refine ⟨fun h => by simp [h, stopped], fun at_ h => ?_⟩
    refine ⟨fun several => ?_, fun e only => ?_⟩
    · simp only [h]
      split
      · rename_i one
        rw [one] at several
        exact absurd rfl several
      · rfl
    · simp only [h, only]
      exact commit_writes (List.mem_filter.1 (show e ∈ (entriesOf parse path (bodyOf file)).filter
        (fun e => e.offset == at_) by rw [only]; simp)).1 _

end AnthologyWriteback
