import AnthologyWriteback.SetSteps

namespace AnthologyWriteback

open Anthology AnthologyAgenda
open AnthologyParse (Span)

def pickSched : Option Meaning → Option Date
  | some (.sched d) => some d
  | _ => none

def pickDue : Option Meaning → Option Date
  | some (.due d) => some d
  | _ => none

def pickRule : Option Meaning → Option Rule
  | some (.repeats rule) => some rule
  | _ => none

def readsOf (text : Bytes) (r : TaskSyntax) (tokens : List Token) : List (Option Meaning) :=
  (tokens.filter (fun t => r.holds text t.span)).map (meaning text)

theorem picked_values {α : Type} (text : Bytes) (l : List Token) (f : Token → Option (Token × α))
    (pick : Option Meaning → Option α) (h : ∀ t, (f t).map (·.2) = pick (meaning text t)) :
    (l.filterMap f).map (·.2) = (l.map (meaning text)).filterMap pick := by
  rw [List.map_filterMap, List.filterMap_map]
  exact congrArg (fun g => l.filterMap g) (funext h)

theorem sched_reads (text : Bytes) (r : TaskSyntax) :
    (schedTokens text r).head?.map (·.2) = ((readsOf text r r.tokens).filterMap pickSched).head? := by
  rw [← List.head?_map]
  exact congrArg List.head? (picked_values text _ _ _ (fun t => by
    rcases meaning text t with _ | (_ | _ | _ | _) <;> rfl))

theorem due_reads (text : Bytes) (r : TaskSyntax) :
    (dueTokens text r).head?.map (·.2) = ((readsOf text r r.tokens).filterMap pickDue).head? := by
  rw [← List.head?_map]
  exact congrArg List.head? (picked_values text _ _ _ (fun t => by
    rcases meaning text t with _ | (_ | _ | _ | _) <;> rfl))

theorem rule_reads (text : Bytes) (r : TaskSyntax) :
    (repeatTokens text r).head?.map (·.2) = ((readsOf text r r.tokens).filterMap pickRule).head? := by
  rw [← List.head?_map]
  exact congrArg List.head? (picked_values text _ _ _ (fun t => by
    rcases meaning text t with _ | (_ | _ | _ | _) <;> rfl))

theorem valid_count (text : Bytes) (r : TaskSyntax) (m : Meaning) :
    (validTokens text r m).length = (readsOf text r r.tokens).countP (fun k => k.any (sameKind m)) := by
  unfold readsOf
  rw [List.countP_map, List.countP_eq_length_filter]
  rfl

theorem invalid_reads (text : Bytes) (r : TaskSyntax) : (invalidTokens text r).length =
    (readsOf text r r.tokens).countP (fun k => k.any Meaning.isInvalid) := by
  rw [invalid_tokens]
  exact valid_count text r .invalid

theorem reads_append (text : Bytes) (r : TaskSyntax) (a b : List Token) :
    readsOf text r (a ++ b) = readsOf text r a ++ readsOf text r b := by
  simp [readsOf]

def setMeaning : Meaning → Task → Task
  | .sched d, t => { t with sched := some d }
  | .due d, t => { t with due := some d }
  | .repeats rule, t => { t with rule := some rule }
  | .invalid, t => t

def NoneOf (m : Meaning) (l : List (Option Meaning)) : Prop :=
  ∀ k ∈ l, k.any (sameKind m) = false

variable {text : Bytes} {r : TaskSyntax} {x : Splice} {m : Meaning} {before mid after : List Token}
  {at_ : Nat}

theorem Aim.reads_before (aim : Aim text r x m before mid after at_) :
    readsOf (splice text [x]) (stepped r x m before after at_) before = readsOf text r before := by
  unfold readsOf
  rw [List.filter_congr (fun t h => (aim.left_same h).2.2.2)]
  exact List.map_congr_left (fun t h => (aim.left_same (List.mem_filter.1 h).1).2.2.1)

theorem Aim.reads_after (aim : Aim text r x m before mid after at_) :
    readsOf (splice text [x]) (stepped r x m before after at_) (after.map (movedToken x)) =
      readsOf text r after := by
  unfold readsOf
  rw [List.filter_map, List.map_map]
  have same : after.filter ((fun t => (stepped r x m before after at_).holds (splice text [x])
      t.span) ∘ movedToken x) = after.filter (fun t => r.holds text t.span) :=
    List.filter_congr (fun t h => (aim.right_same h).2.2.1)
  rw [same]
  exact List.map_congr_left (fun t h => (aim.right_same (List.mem_filter.1 h).1).2.1)

theorem Aim.reads (aim : Aim text r x m before mid after at_) :
    readsOf (splice text [x]) (stepped r x m before after at_)
        (stepped r x m before after at_).tokens =
      readsOf text r before ++ some m :: readsOf text r after ∧
    ((mid = [] ∧ readsOf text r r.tokens = readsOf text r before ++ readsOf text r after) ∨
      ∃ k, sameKind m k = true ∧
        readsOf text r r.tokens = readsOf text r before ++ some k :: readsOf text r after) := by
  constructor
  · show readsOf _ _ (before ++ tokenAt at_ m :: after.map (movedToken x)) = _
    rw [show before ++ tokenAt at_ m :: after.map (movedToken x) =
      before ++ ([tokenAt at_ m] ++ after.map (movedToken x)) by rfl, reads_append, reads_append,
      aim.reads_before, aim.reads_after]
    have one : readsOf (splice text [x]) (stepped r x m before after at_) [tokenAt at_ m] =
        [some m] := by
      simp [readsOf, aim.new_holds, aim.new_token.2]
    rw [one]
    rfl
  · have tokens := aim.tokens
    have spot := aim.spot
    cases spot with
    | insert _ _ _ =>
      refine Or.inl ⟨rfl, ?_⟩
      rw [tokens, reads_append, reads_append]
      simp [readsOf]
    | @replace t k on read same =>
      refine Or.inr ⟨k, same, ?_⟩
      rw [tokens, reads_append, reads_append]
      simp [readsOf, on, read]

theorem Aim.count_other (aim : Aim text r x m before mid after at_) (p : Meaning → Bool)
    (h : ∀ k, sameKind m k = true → p k = false) :
    (readsOf (splice text [x]) (stepped r x m before after at_)
        (stepped r x m before after at_).tokens).countP (fun k => k.any p) =
      (readsOf text r r.tokens).countP (fun k => k.any p) := by
  have self : sameKind m m = true := by cases m <;> rfl
  obtain ⟨new, old⟩ := aim.reads
  rw [new]
  rcases old with ⟨_, old⟩ | ⟨k, same, old⟩ <;> rw [old]
  · simp [List.countP_append, h m self]
  · simp [List.countP_append, h m self, h k same]

theorem Aim.count_same (aim : Aim text r x m before mid after at_)
    (lone : mid = [] → NoneOf m (readsOf text r r.tokens)) :
    (readsOf (splice text [x]) (stepped r x m before after at_)
        (stepped r x m before after at_).tokens).countP (fun k => k.any (sameKind m)) =
      max 1 ((readsOf text r r.tokens).countP (fun k => k.any (sameKind m))) := by
  have self : sameKind m m = true := by cases m <;> rfl
  obtain ⟨new, old⟩ := aim.reads
  rw [new]
  rcases old with ⟨empty, old⟩ | ⟨k, same, old⟩
  · have none_ : (readsOf text r r.tokens).countP (fun k => k.any (sameKind m)) = 0 :=
      List.countP_eq_zero.2 (fun k hk => by rw [lone empty k hk]; decide)
    rw [none_]
    rw [old, List.countP_append] at none_
    simp [List.countP_append, self]
    omega
  · rw [old]
    simp [List.countP_append, self, same]
    omega

theorem skip_none {α : Type} (pick : Option Meaning → Option α) {m : Meaning}
    {a : List (Option Meaning)} (h : NoneOf m a)
    (only : ∀ k, k.any (sameKind m) = false → pick k = none) : a.filterMap pick = [] :=
  List.filterMap_eq_nil_iff.2 (fun k hk => only k (h k hk))

theorem Aim.task (aim : Aim text r x m before mid after at_) (path : Nat)
    (first : NoneOf m (readsOf text r before)) :
    taskOf path (splice text [x]) (stepped r x m before after at_) =
      reflag (setMeaning m (taskOf path text r)) := by
  have self : sameKind m m = true := by cases m <;> rfl
  have valid := in_range_valid aim.range
  have invalid := aim.count_other Meaning.isInvalid (by
    intro k h
    cases m <;> cases k <;> first | exact absurd rfl valid | rfl | cases h)
  have prio : ((stepped r x m before after at_).linePriorities (splice text [x])).head?.map (·.2) =
      (r.linePriorities text).head?.map (·.2) := by
    rw [aim.next_prios, List.head?_map, Option.map_map]
    rfl
  obtain ⟨new, old⟩ := aim.reads
  have picks : ∀ {α : Type} (pick : Option Meaning → Option α),
      (∀ k, sameKind m k = true → pick (some k) = none) →
      (readsOf (splice text [x]) (stepped r x m before after at_)
        (stepped r x m before after at_).tokens).filterMap pick =
      (readsOf text r r.tokens).filterMap pick := by
    intro α pick h
    rw [new]
    rcases old with ⟨_, old⟩ | ⟨k, same, old⟩ <;> rw [old]
    · simp [List.filterMap_append, h m self]
    · simp [List.filterMap_append, h m self, h k same]
  unfold taskOf
  rw [aim.next_line.2, aim.same_title, prio, sched_reads, sched_reads, due_reads, due_reads,
    rule_reads, rule_reads, invalid_reads, invalid_reads, invalid]
  cases m with
  | invalid => exact absurd rfl valid
  | sched d =>
    rw [picks pickDue (by intro k h; cases k <;> first | rfl | cases h),
      picks pickRule (by intro k h; cases k <;> first | rfl | cases h), new,
      List.filterMap_append, skip_none pickSched first (by
        intro k h; rcases k with _ | (_ | _ | _ | _) <;> first | rfl | cases h)]
    exact reflag_eq_of_fields rfl rfl rfl rfl rfl rfl rfl rfl
  | due d =>
    rw [picks pickSched (by intro k h; cases k <;> first | rfl | cases h),
      picks pickRule (by intro k h; cases k <;> first | rfl | cases h), new,
      List.filterMap_append, skip_none pickDue first (by
        intro k h; rcases k with _ | (_ | _ | _ | _) <;> first | rfl | cases h)]
    exact reflag_eq_of_fields rfl rfl rfl rfl rfl rfl rfl rfl
  | repeats rule =>
    rw [picks pickSched (by intro k h; cases k <;> first | rfl | cases h),
      picks pickDue (by intro k h; cases k <;> first | rfl | cases h), new,
      List.filterMap_append, skip_none pickRule first (by
        intro k h; rcases k with _ | (_ | _ | _ | _) <;> first | rfl | cases h)]
    exact reflag_eq_of_fields rfl rfl rfl rfl rfl rfl rfl rfl

end AnthologyWriteback
