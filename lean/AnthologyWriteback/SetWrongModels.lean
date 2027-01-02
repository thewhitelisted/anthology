import AnthologyWriteback.SetWitnesses

namespace AnthologyWriteback.Examples

open Anthology AnthologyAgenda AnthologyWriteback
open AnthologyParse (Span)

def setsWith (plan : Bytes → TaskSyntax → Action → List Splice) : Parts :=
  { trusting with plans := fun text r _ _ a => [plan text r a] }

def askedText (a : Action) : Bytes := (asked a).flatMap (fun m => 32 :: tokenText m)

def insertOnly (text : Bytes) (r : TaskSyntax) (a : Action) : List Splice :=
  [⟨⟨lineEnd text r, lineEnd text r⟩, askedText a⟩]

def replaceOr (pick : List Token → Option Token) (text : Bytes) (r : TaskSyntax) (a : Action) :
    List Splice :=
  (asked a).take 1 |>.map (fun m =>
    match pick (validTokens text r m) with
    | some t => ⟨t.span, tokenText m⟩
    | none => ⟨⟨lineEnd text r, lineEnd text r⟩, 32 :: tokenText m⟩)

def cutting (wanted : Meaning → Bool) (text : Bytes) (r : TaskSyntax) (a : Action) : List Splice :=
  (meaningTokens text r wanted).map (cutEdit text) ++ replaceOr List.head? text r a

def alwaysInserts : RunFn := runWith (setsWith insertOnly)

def replacesTheLast : RunFn := runWith (setsWith (replaceOr List.getLast?))

def swapsEveryAndAfter : RunFn := runWith (setsWith (fun text r a =>
  replaceOr List.head? text r (match a with
    | .setRepeat (.every i) s => .setRepeat (.after i) s
    | .setRepeat (.after i) s => .setRepeat (.every i) s
    | other => other)))

def forgetsTheDate : RunFn := runWith (setsWith (replaceOr List.head?))

def repeatDropsDue : RunFn := runWith (setsWith (cutting Meaning.isDue))

def setsDropSched : RunFn := runWith (setsWith (cutting Meaning.isSched))

def keepsBothRepeatKinds : RunFn := runWith (setsWith (fun text r a =>
  match a with
  | .setRepeat rule _ =>
    let same := (meaningTokens text r Meaning.isRepeat).filter (fun t =>
      slice text t.name == ruleName rule)
    match same.head? with
    | some t => [⟨t.span, ruleText rule⟩]
    | none => [⟨⟨r.checkbox.stop, r.checkbox.stop⟩, 32 :: ruleText rule⟩]
  | other => insertOnly text r other))

def insertsWithoutSpace : RunFn := runWith (setsWith (fun text r a =>
  [⟨⟨lineEnd text r, lineEnd text r⟩, (askedText a).drop 1⟩]))

def insertsAfterBlanks : RunFn := runWith (setsWith (fun text r a =>
  [⟨⟨r.lineStop text, r.lineStop text⟩, askedText a⟩]))

def replacesTheRestOfTheLine : RunFn := runWith (setsWith (fun text r a =>
  (replaceOr List.head? text r a).map (fun e => { e with span := ⟨e.span.start, r.lineStop text⟩ })))

def joinsWithNewlines : RunFn := runWith partsJoinWithNewlines

def addsFinalNewline : RunFn := runWith partsAddFinalNewline

def writesUnsafeEdits : RunFn := runWith { unsafeFile := fun _ next => next }

def needsARepeat (ts : List Task) (today : Date) (loc : Loc) (a : Action) : Local :=
  if setsTokens a && ts.all (fun t => t.rule.isNone) then .refused .noSuchToken
  else actOn true true ts today loc a

def refusesWithoutToken : RunFn := runWith { act := needsARepeat }

def setsNothing (ts : List Task) (today : Date) (loc : Loc) (a : Action) : Local :=
  if setsTokens a then .refused .notOnAgenda else actOn true true ts today loc a

def neverSets : RunFn := runWith { act := setsNothing }

abbrev everyWeek : Action := .setRepeat (.every ⟨1, .week⟩) none

abbrev dueLater : Action := .setDue (d 2026 12 20)

def resultOf (w : RunFn) (file : Bytes) (offset : Nat) (a : Action) : Bytes :=
  (w parse 1 file (.act (storedAt file offset) today a)).file

def writesAt (w : RunFn) (file : Bytes) (offset : Nat) (a : Action) : Prop :=
  WritesTheTask w parse 1 file (storedAt file offset) today a (entryAt file offset)
    (entryAt (resultOf w file offset a) offset)

instance (w : RunFn) (file : Bytes) (offset : Nat) (a : Action) :
    Decidable (writesAt w file offset a) := by
  unfold writesAt
  infer_instance

def missesValue (w : RunFn) (file : Bytes) (offset : Nat) (a : Action) : Prop :=
  let next := bodyOf (resultOf w file offset a)
  writesAt w file offset a ∧ ¬ ∀ m ∈ asked a,
    (validTokens next (entryAt (resultOf w file offset a) offset).source m).head?.bind
      (meaning next) = some m

instance (w : RunFn) (file : Bytes) (offset : Nat) (a : Action) :
    Decidable (missesValue w file offset a) := by
  unfold missesValue
  infer_instance

theorem fails_value (w : RunFn) (file : Bytes) (offset : Nat) (a : Action)
    (wrong : missesValue w file offset a) : ¬ TheNewValueCounts w := fun h =>
  wrong.2 (h parse 1 file _ today a _ _ wrong.1)

def addsSecond (w : RunFn) (file : Bytes) (offset : Nat) (a : Action) : Prop :=
  let next := bodyOf (resultOf w file offset a)
  let before := entryAt file offset
  writesAt w file offset a ∧ taskOk (bodyOf file) before.source = true ∧
    ReadsTheEditAlone parse 1 (bodyOf file) before today a ∧ ¬ ∀ m ∈ asked a,
      (validTokens next (entryAt (resultOf w file offset a) offset).source m).length =
        max 1 (validTokens (bodyOf file) before.source m).length

instance (w : RunFn) (file : Bytes) (offset : Nat) (a : Action) :
    Decidable (addsSecond w file offset a) := by
  unfold addsSecond
  infer_instance

theorem fails_second (w : RunFn) (file : Bytes) (offset : Nat) (a : Action)
    (wrong : addsSecond w file offset a) : ¬ AddsNoSecondToken w := fun h =>
  wrong.2.2.2 (h parse 1 file _ today a _ _ wrong.1 wrong.2.1 wrong.2.2.1)

theorem outside_sublist (text : Bytes) (spans : List Span) : (outside text spans).Sublist text := by
  have h := (List.filter_sublist (l := text.zipIdx)
    (p := fun x => !spans.any (fun s => decide (s.start ≤ x.2 ∧ x.2 < s.stop)))).map Prod.fst
  rwa [List.zipIdx_map_fst] at h

theorem count_in_span (text : Bytes) (s : Span) (n : Nat) :
    (text.zipIdx n).countP (fun x => decide (s.start ≤ x.2 ∧ x.2 < s.stop)) ≤
      min s.stop (n + text.length) - max s.start n := by
  induction text generalizing n with
  | nil => simp
  | cons c rest ih =>
    have more := ih (n + 1)
    simp only [List.zipIdx_cons, List.countP_cons, List.length_cons, decide_eq_true_eq]
    split <;> omega

theorem outside_one_length (text : Bytes) (s : Span) :
    text.length ≤ (outside text [s]).length + (slice text s).length := by
  have inside := count_in_span text s 0
  have all := List.length_eq_countP_add_countP
    (fun x : UInt8 × Nat => decide (s.start ≤ x.2 ∧ x.2 < s.stop)) (l := text.zipIdx)
  have kept : (outside text [s]).length = text.zipIdx.countP
      (fun x => !decide (s.start ≤ x.2 ∧ x.2 < s.stop)) := by
    simp [outside, List.countP_eq_length_filter]
  have cut : (slice text s).length = min (s.stop - s.start) (text.length - s.start) := by
    simp [slice]
  simp only [List.length_zipIdx, Bool.not_eq_true, decide_eq_false_iff_not] at all
  simp only [kept, cut]
  simp only [← decide_not] at *
  omega

def touchesMore (w : RunFn) (file : Bytes) (offset : Nat) (a : Action) (m : Meaning) : Prop :=
  let result := resultOf w file offset a
  let next := bodyOf result
  let before := entryAt file offset
  let first := (validTokens (bodyOf file) before.source m).head?
  let put := (if first.isNone then [32] else []) ++ tokenText m
  let rest := outside (bodyOf file) (first.toList.map (·.span))
  asked a = [m] ∧ writesAt w file offset a ∧ setsTokens a = true ∧
    (bomOf result ≠ bomOf file ∨ ¬ rest.Sublist next ∨ rest.length + put.length < next.length ∨
      ¬ put <:+: next)

instance (w : RunFn) (file : Bytes) (offset : Nat) (a : Action) (m : Meaning) :
    Decidable (touchesMore w file offset a m) := by
  unfold touchesMore
  infer_instance

theorem fails_only_tokens (w : RunFn) (file : Bytes) (offset : Nat) (a : Action) (m : Meaning)
    (wrong : touchesMore w file offset a m) : ¬ OnlyTheTokensChange w := by
  intro h
  obtain ⟨one, writes, sets, bad⟩ := wrong
  obtain ⟨sameBom, spans, put, _, rest⟩ := h parse 1 file _ today a _ _ writes sets
  rw [one] at put rest
  obtain ⟨s, rfl⟩ : ∃ s, spans = [s] :=
    List.length_eq_one_iff.1 (by simpa using congrArg List.length put)
  have put' := List.head_eq_of_cons_eq put
  have rest' : outside (bodyOf (resultOf w file offset a)) [s] =
      outside (bodyOf file) ((validTokens (bodyOf file)
        (entryAt file offset).source m).head?.toList.map (·.span)) := by
    refine Eq.trans rest ?_
    cases found : (validTokens (bodyOf file) (entryAt file offset).source m).head? <;> simp [found]
  have long := outside_one_length (bodyOf (resultOf w file offset a)) s
  have sub := outside_sublist (bodyOf (resultOf w file offset a)) [s]
  have inner : slice (bodyOf (resultOf w file offset a)) s <:+: bodyOf (resultOf w file offset a) :=
    (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  change slice (bodyOf (resultOf w file offset a)) s = _ at put'
  rw [rest'] at long sub
  rw [put'] at long inner
  rcases bad with bad | bad | bad | bad
  · exact bad sameBom
  · exact bad sub
  · exact absurd long (Nat.not_le.2 bad)
  · exact bad inner

theorem wrong_always_inserts_fails_value : ¬ TheNewValueCounts alwaysInserts :=
  fails_value _ rent 8 dueLater (by decide +kernel)

theorem wrong_replaces_the_last_fails_value : ¬ TheNewValueCounts replacesTheLast :=
  fails_value _ twoRepeats 0 everyWeek (by decide +kernel)

theorem wrong_replaces_the_last_due_fails_value : ¬ TheNewValueCounts replacesTheLast :=
  fails_value _ twoDates 0 (.setDue (d 2026 12 24)) (by decide +kernel)

theorem wrong_swaps_every_and_after_fails_value : ¬ TheNewValueCounts swapsEveryAndAfter :=
  fails_value _ three 0 everyWeek (by decide +kernel)

theorem wrong_forgets_the_date_fails_value : ¬ TheNewValueCounts forgetsTheDate :=
  fails_value _ three 0 everyWeekFrom (by decide +kernel)

theorem wrong_always_inserts_fails_second : ¬ AddsNoSecondToken alwaysInserts :=
  fails_second _ rent 8 everyWeek (by decide +kernel)

theorem wrong_always_inserts_due_fails_second : ¬ AddsNoSecondToken alwaysInserts :=
  fails_second _ rent 8 dueLater (by decide +kernel)

theorem wrong_keeps_both_repeat_kinds_fails_second : ¬ AddsNoSecondToken keepsBothRepeatKinds :=
  fails_second _ rent 8 (.setRepeat (.after ⟨2, .day⟩) none) (by decide +kernel)

theorem wrong_repeat_drops_due_fails_rest : ¬ LeavesTheRestOfTheTask repeatDropsDue := fun h =>
  absurd ((h parse 1 rent (storedAt rent 8) today everyWeek (entryAt rent 8)
    (entryAt (resultOf repeatDropsDue rent 8 everyWeek) 8) (by decide +kernel)).1 _ _ rfl).1
    (by decide +kernel)

theorem wrong_repeat_drops_sched_fails_rest : ¬ LeavesTheRestOfTheTask setsDropSched := fun h =>
  absurd (((h parse 1 rent (storedAt rent 8) today everyWeek (entryAt rent 8)
    (entryAt (resultOf setsDropSched rent 8 everyWeek) 8) (by decide +kernel)).1 _ _ rfl).2 rfl)
    (by decide +kernel)

theorem wrong_due_drops_sched_fails_rest : ¬ LeavesTheRestOfTheTask setsDropSched := fun h =>
  absurd ((h parse 1 rent (storedAt rent 8) today dueLater (entryAt rent 8)
    (entryAt (resultOf setsDropSched rent 8 dueLater) 8) (by decide +kernel)).2.1 _ rfl).1
    (by decide +kernel)

theorem wrong_replaces_the_rest_fails_rest : ¬ LeavesTheRestOfTheTask replacesTheRestOfTheLine :=
  fun h => absurd ((h parse 1 rent (storedAt rent 8) today everyWeek (entryAt rent 8)
    (entryAt (resultOf replacesTheRestOfTheLine rent 8 everyWeek) 8) (by decide +kernel)).2.2 rfl)
    (by decide +kernel)

theorem wrong_replaces_the_rest_fails_only_tokens : ¬ OnlyTheTokensChange replacesTheRestOfTheLine :=
  fails_only_tokens _ rent 8 everyWeek (.repeats (.every ⟨1, .week⟩)) (by decide +kernel)

theorem wrong_repeat_drops_due_fails_only_tokens : ¬ OnlyTheTokensChange repeatDropsDue :=
  fails_only_tokens _ rent 8 everyWeek (.repeats (.every ⟨1, .week⟩)) (by decide +kernel)

def windowsLine : Bytes := b "- [ ] Tax @due(2026-12-03)\r\n- [ ] Next\r\n"

theorem wrong_joins_with_newlines_fails_only_tokens : ¬ OnlyTheTokensChange joinsWithNewlines :=
  fails_only_tokens _ windowsLine 0 dueLater (.due (d 2026 12 20)) (by decide +kernel)

theorem wrong_adds_final_newline_fails_only_tokens : ¬ OnlyTheTokensChange addsFinalNewline :=
  fails_only_tokens _ three 0 dueLater (.due (d 2026 12 20)) (by decide +kernel)

theorem wrong_ignores_bom_fails_only_tokens : ¬ OnlyTheTokensChange (runWith partsIgnoreBom) :=
  fails_only_tokens _ rent 8 dueLater (.due (d 2026 12 20)) (by decide +kernel)

theorem wrong_inserts_without_space_fails_only_tokens : ¬ OnlyTheTokensChange insertsWithoutSpace :=
  fails_only_tokens _ hardBreak 0 everyWeek (.repeats (.every ⟨1, .week⟩)) (by decide +kernel)

theorem wrong_inserts_after_blanks_fails_touches_only :
    ¬ TouchesOnlyCheckboxAndTokens insertsAfterBlanks :=
  fails_touches_only _ hardBreak 0 dueLater (by decide +kernel)

theorem wrong_replaces_the_last_fails_touches_only :
    ¬ TouchesOnlyCheckboxAndTokens replacesTheLast :=
  fails_touches_only _ twoRepeats 0 everyWeek (by decide +kernel)

theorem wrong_writes_unsafe_edits_fails_refusal : ¬ RefusalChangesNothing writesUnsafeEdits :=
  fun h => absurd ((h parse 1 three (storedAt three 0) today (.setRepeat (.every ⟨0, .week⟩) none)
    rfl).2 (by decide +kernel)) (by decide +kernel)

theorem wrong_refuses_without_token_fails_refusal : ¬ RefusalChangesNothing refusesWithoutToken :=
  fun h => absurd ((h parse 1 three (storedAt three 0) today everyWeek rfl).1 .noSuchToken
    (by decide +kernel)) (by decide +kernel)

theorem wrong_always_inserts_fails_impossible :
    ¬ NeverWritesAnImpossibleValue alwaysInserts := fun h =>
  absurd (h parse 1 three (storedAt three 0) today (.setRepeat (.every ⟨0, .week⟩) none) rfl
    (by decide +kernel)) (by decide +kernel)

theorem wrong_always_inserts_due_fails_impossible :
    ¬ NeverWritesAnImpossibleValue alwaysInserts := fun h =>
  absurd (h parse 1 three (storedAt three 0) today (.setDue (d 2026 2 30)) rfl
    (by decide +kernel)) (by decide +kernel)

theorem wrong_never_sets_fails_writes : ¬ WritesWhenTheParserSeesOnlyTheEdit neverSets := fun h =>
  absurd (h parse 1 three (storedAt three 0) today everyWeek (entryAt three 0)
    (newTask three 0 everyWeek) (firstPlan three 0 everyWeek) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem wrong_never_sets_due_fails_writes :
    ¬ WritesWhenTheParserSeesOnlyTheEdit neverSets := fun h =>
  absurd (h parse 1 three (storedAt three 0) today dueLater (entryAt three 0)
    (newTask three 0 dueLater) (firstPlan three 0 dueLater) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem wrong_no_unit_fails_intervals :
    ¬ IntervalsRoundTrip parseInterval (fun i => (formatInterval i).dropLast) := fun h =>
  absurd (h.1 ⟨1, .week⟩ (by decide +kernel)) (by decide +kernel)

theorem wrong_leading_zero_fails_intervals :
    ¬ IntervalsRoundTrip parseInterval (fun i => 48 :: formatInterval i) := fun h =>
  absurd (h.1 ⟨1, .week⟩ (by decide +kernel)) (by decide +kernel)

theorem wrong_months_as_days_fails_intervals :
    ¬ IntervalsRoundTrip parseInterval (fun i =>
      if i.unit = .month then formatInterval ⟨i.count, .day⟩ else formatInterval i) := fun h =>
  absurd (h.1 ⟨1, .month⟩ (by decide +kernel)) (by decide +kernel)

theorem wrong_accepts_zero_fails_intervals :
    ¬ IntervalsRoundTrip (fun arg => if arg = b "0w" then some ⟨0, .week⟩ else parseInterval arg)
      formatInterval := fun h =>
  absurd (h.2 (b "0w") ⟨0, .week⟩ (by decide +kernel)).1 (by decide +kernel)

end AnthologyWriteback.Examples
