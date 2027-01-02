import AnthologyWriteback.WriteProofs

namespace AnthologyWriteback

open Anthology AnthologyAgenda
open AnthologyParse (Span)

theorem zip_same {α β γ : Type} {f : α → γ} {g : β → γ} : ∀ {l : List α} {k : List β},
    k.map g = l.map f → ∀ p ∈ l.zip k, g p.2 = f p.1 := by
  intro l
  induction l with
  | nil => intro k _ p hp; cases hp
  | cons x l ih =>
    intro k h p hp
    cases k with
    | nil => cases hp
    | cons y k =>
      simp only [List.map_cons, List.cons.injEq] at h
      rcases List.mem_cons.1 hp with rfl | hp
      · exact h.1
      · exact ih h.2 p hp

structure Wrote (parse : Parser) (path : Nat) (file : Bytes) (today : Date) (a : Action)
    (b c : Entry) (new : Task) (edits : List Splice) : Prop where
  line : lineOk (bodyOf file) b.source = true
  old : b = entryOf path (bodyOf file) b.source
  now : c = entryOf path (splice (bodyOf file) edits) c.source
  asks : new ∈ outcomes b today a
  planned : edits ∈ permitted (bodyOf file) b.source b.task new a
  holds : faithful parse path (bodyOf file) b (reflag new) edits = true
  same : bomOf (splice (bodyOf file) edits) = bomOf (bodyOf file)
  facts : c.toFacts = ⟨reflag new, lineAt (splice (bodyOf file) edits) b.offset⟩

theorem wrote {parse : Parser} {path : Nat} {file : Bytes} {s : Stored} {today : Date} {a : Action}
    {b c : Entry} (h : WritesTheTask run parse path file s today a b c) :
    ∃ new edits, Wrote parse path file today a b c new edits ∧
      (run parse path file (.act s today a)).file = bomOf file ++ splice (bodyOf file) edits ∧
      bodyOf (run parse path file (.act s today a)).file = splice (bodyOf file) edits := by
  obtain ⟨written, pair, stored⟩ := h
  obtain ⟨e, he, target, line, new, asks, edits, planned, found, file_⟩ :=
    touches_only_checkbox_and_tokens_proof parse path file s today a written
  have same : e = b := isStoredTask_unique stored he target.2.1
  subst same
  have holds : faithful parse path (bodyOf file) e (reflag new) edits = true := by
    have := List.find?_some found
    exact this
  have parts := holds
  simp only [faithful, Bool.and_eq_true, decide_eq_true_eq] at parts
  have body : bodyOf (run parse path file (.act s today a)).file = splice (bodyOf file) edits := by
    rw [file_]
    exact bodyOf_bom_append parts.1.1.1.2
  rw [body] at pair
  have entry : ∀ {text : Bytes} {x : Entry}, x ∈ entriesOf parse path text →
      x = entryOf path text x.source := by
    intro text x hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 hx
    rfl
  refine ⟨new, edits, ⟨line, entry he, entry (List.of_mem_zip pair).2, asks, planned, holds,
    parts.1.1.1.2, ?_⟩, file_, body⟩
  have := zip_same parts.2 _ pair
  simpa using this

theorem never_writes_an_impossible_value_proof : NeverWritesAnImpossibleValue run := by
  intro parse path file s today a hset out
  cases h : (run parse path file (.act s today a)).verdict.isWritten with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx⟩ : ∃ x, (run parse path file (.act s today a)).verdict = .written x := by
      cases hv : (run parse path file (.act s today a)).verdict with
      | written x => exact ⟨x, rfl⟩
      | _ => rw [hv] at h; cases h
    obtain ⟨e, _, _, _, new, asks, y, hy, facts, _⟩ :=
      reparse_gives_the_acted_task_proof parse path file s today a x hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 hy
    have task : taskOf path (bodyOf (run parse path file (.act s today a)).file) r = reflag (setTask a e.task) := by
      rw [← acts_as_asked hset (acted asks)]
      exact congrArg Facts.task facts
    have dates := task_dates_inRange_and_rule_pos path
      (bodyOf (run parse path file (.act s today a)).file) r
    have rules : ∀ rule, (taskOf path
        (bodyOf (run parse path file (.act s today a)).file) r).rule = some rule →
        intervalInRange (ruleInterval rule) := by
      intro rule hr
      have read : (repeatTokens (bodyOf (run parse path file (.act s today a)).file) r).head?.map
        (·.2) = some rule := hr
      obtain ⟨⟨t, rule'⟩, head, eq⟩ := Option.map_eq_some_iff.1 read
      cases eq
      obtain ⟨t', _, pick⟩ := List.mem_filterMap.1 (List.mem_of_head? head)
      have back := intervals_round_trip_proof.2
      unfold meaning at pick
      dsimp only at pick
      split at pick
      · rename_i eq
        cases pick
        split at eq
        · cases hp : parseDate (slice (bodyOf (run parse path file (.act s today a)).file) t.arg) <;>
            rw [hp] at eq <;> cases eq
        split at eq
        · cases hp : parseDate (slice (bodyOf (run parse path file (.act s today a)).file) t.arg) <;>
            rw [hp] at eq <;> cases eq
        split at eq
        · cases hp : parseInterval (slice (bodyOf (run parse path file (.act s today a)).file) t.arg) with
          | none => rw [hp] at eq; cases eq
          | some i => rw [hp] at eq; cases eq; exact (back _ _ hp).1
        split at eq
        · cases hp : parseInterval (slice (bodyOf (run parse path file (.act s today a)).file) t.arg) with
          | none => rw [hp] at eq; cases eq
          | some i => rw [hp] at eq; cases eq; exact (back _ _ hp).1
        · cases eq
      · cases pick
    rw [task] at dates rules
    apply out
    cases a with
    | done | cancel | defer _ | deferDay | removeInvalid | removeRepeat => cases hset
    | setDue d => exact dates.2.1 d rfl
    | setRepeat rule to =>
      cases to with
      | none => exact ⟨rules rule rfl, by simp⟩
      | some d => exact ⟨rules rule rfl, fun d' hd => by cases hd; exact dates.1 d rfl⟩

theorem written_in_range {parse : Parser} {path : Nat} {file : Bytes} {s : Stored} {today : Date}
    {a : Action} (hset : setsTokens a = true)
    (h : (run parse path file (.act s today a)).verdict.isWritten = true) : actionInRange a := by
  cases Decidable.em (actionInRange a) with
  | inl h => exact h
  | inr out => rw [never_writes_an_impossible_value_proof parse path file s today a hset out] at h; cases h

theorem first_read {α : Type} (text : Bytes) (l : List Token) (kind : Meaning → Bool)
    (pick : Option Meaning → Option α) (mk : α → Meaning) (v : α)
    (each : ∀ k, (k.any kind = false ∧ pick k = none) ∨
      ∃ v, k = some (mk v) ∧ k.any kind = true ∧ pick k = some v)
    (h : ((l.map (meaning text)).filterMap pick).head? = some v) :
    (l.filter (fun t => (meaning text t).any kind)).head?.bind (meaning text) = some (mk v) := by
  induction l with
  | nil => cases h
  | cons t l ih =>
    rw [List.map_cons, List.filterMap_cons] at h
    rcases each (meaning text t) with ⟨no, none_⟩ | ⟨v', eq, yes, some_⟩
    · rw [none_] at h
      rw [List.filter_cons, no]
      exact ih h
    · rw [some_] at h
      cases h
      rw [List.filter_cons, yes]
      exact eq

theorem asked_value (path : Nat) (text : Bytes) (r : TaskSyntax) {a : Action} {t : Task}
    (task : taskOf path text r = reflag (setTask a t)) : ∀ m ∈ asked a,
      (validTokens text r m).head?.bind (meaning text) = some m := by
  have sched : ∀ d, (taskOf path text r).sched = some d →
      (validTokens text r (.sched d)).head?.bind (meaning text) = some (.sched d) := fun d h =>
    first_read text _ _ pickSched .sched d (fun k => by
      rcases k with _ | (_ | _ | _ | _) <;> first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨_, rfl, rfl, rfl⟩)
      ((sched_reads text r).symm.trans h)
  have due : ∀ d, (taskOf path text r).due = some d →
      (validTokens text r (.due d)).head?.bind (meaning text) = some (.due d) := fun d h =>
    first_read text _ _ pickDue .due d (fun k => by
      rcases k with _ | (_ | _ | _ | _) <;> first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨_, rfl, rfl, rfl⟩)
      ((due_reads text r).symm.trans h)
  have rule : ∀ d, (taskOf path text r).rule = some d →
      (validTokens text r (.repeats d)).head?.bind (meaning text) = some (.repeats d) := fun d h =>
    first_read text _ _ pickRule .repeats d (fun k => by
      rcases k with _ | (_ | _ | _ | _) <;> first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨_, rfl, rfl, rfl⟩)
      ((rule_reads text r).symm.trans h)
  intro m hm
  cases a with
  | done | cancel | defer _ | deferDay | removeInvalid | removeRepeat => cases hm
  | setDue d =>
    cases List.mem_singleton.1 hm
    exact due d (by rw [task]; rfl)
  | setRepeat rule_ to =>
    cases to with
    | none =>
      cases List.mem_singleton.1 hm
      exact rule rule_ (by rw [task]; rfl)
    | some d =>
      simp only [asked, Option.toList_some, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact rule rule_ (by rw [task]; rfl)
      · exact sched d (by rw [task]; rfl)

theorem Wrote.task {parse : Parser} {path : Nat} {file : Bytes} {today : Date} {a : Action}
    {b c : Entry} {new : Task} {edits : List Splice}
    (w : Wrote parse path file today a b c new edits) (hset : setsTokens a = true) :
    c.task = reflag (setTask a b.task) := by
  rw [← acts_as_asked hset (acted w.asks)]
  exact congrArg Facts.task w.facts

theorem asked_sets {a : Action} {m : Meaning} (h : m ∈ asked a) : setsTokens a = true := by
  cases a <;> first | rfl | cases h

theorem the_new_value_counts_proof : TheNewValueCounts run := by
  intro parse path file s today a b c h
  obtain ⟨new, edits, w, _, body⟩ := wrote h
  dsimp only
  intro m hm
  rw [body]
  have task := w.task (asked_sets hm)
  rw [w.now] at task
  exact asked_value path _ _ task m hm

theorem adds_no_second_token_proof : AddsNoSecondToken run := by
  intro parse path file s today a b c h
  obtain ⟨new, edits, w, _, body⟩ := wrote h
  dsimp only
  intro ok alone m hm
  have hset := asked_sets hm
  have range := written_in_range hset h.1
  obtain ⟨stands, sees⟩ := alone new w.asks edits w.planned w.holds
  have pair := h.2.1
  rw [body] at pair ⊢
  have source : c.source = setSyntax b.source edits := by
    have sources : (entriesOf parse path (splice (bodyOf file) edits)).map (·.source) =
        (entriesOf parse path (bodyOf file)).map (fun x =>
          if x.source = b.source then syntaxAfter b.source b.task a edits
          else shiftTask edits x.source) := by
      unfold entriesOf
      rw [sees, List.map_map, List.map_map, List.map_map]
      rfl
    have := zip_same sources _ pair
    simpa [syntaxAfter, hset] using this
  have planned := w.planned
  have task : b.task = taskOf path (bodyOf file) b.source := congrArg (fun e : Entry => e.task) w.old
  rw [task] at planned
  rw [source]
  exact (set_lands ok range hset planned stands).counts m hm

theorem leaves_the_rest_of_the_task_proof : LeavesTheRestOfTheTask run := by
  intro parse path file s today a b c h
  obtain ⟨new, edits, w, _, _⟩ := wrote h
  dsimp only
  refine ⟨?_, ?_, fun hset => ?_⟩
  · rintro rule to rfl
    rw [w.task rfl]
    cases to with
    | none => exact ⟨rfl, fun _ => rfl⟩
    | some d => exact ⟨rfl, fun h => by cases h⟩
  · rintro d rfl
    rw [w.task rfl]
    exact ⟨rfl, rfl⟩
  · rw [w.task hset]
    exact set_keeps a b.task

theorem refusal_changes_nothing_proof : RefusalChangesNothing run := by
  intro parse path file s today a hset
  refine ⟨fun why h => ?_, (unchanged_unless_written_proof parse path file _).2⟩
  obtain ⟨_, e, _, _, refused⟩ := ((act_verdict_is_exact_proof parse path file s today a).2.2.2.1 why).1 h
  unfold actOn at refused
  split at refused
  · cases refused; rfl
  · split at refused
    · cases refused; rfl
    · cases a <;> first | cases refused | cases hset

end AnthologyWriteback
