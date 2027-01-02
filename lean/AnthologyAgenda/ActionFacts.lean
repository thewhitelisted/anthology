import AnthologyAgenda.DateFacts
import AnthologyAgenda.Pure

namespace AnthologyAgenda

open Anthology

def IsPastTheLastDate (past : Option Date → Bool) : Prop :=
  ∀ date, past date = true ↔ ∃ x, date = some x ∧ before maxDate x = true

theorem overflows_is_past_the_last_date : IsPastTheLastDate overflows := by
  intro date
  cases date <;> simp [overflows]

def IsTheLaterOfSchedAndToday (base : Date → Task → Date) : Prop :=
  ∀ (today : Date) (t : Task), (t.sched = none → base today t = today) ∧
    ∀ s, t.sched = some s → (before today s = true → base today t = s) ∧
      (before today s = false → base today t = today)

theorem deferBase_is_the_later : IsTheLaterOfSchedAndToday deferBase := by
  intro today t
  refine ⟨fun h => by simp [deferBase, h], fun s h => ⟨fun later => ?_, fun not => ?_⟩⟩
  · simp [deferBase, h, before_asymm _ _ later]
  · rcases before_trichotomy s today with lt | rfl | gt
    · simp [deferBase, h, lt]
    · simp [deferBase, h, before_irrefl]
    · rw [not] at gt; cases gt

def ActsAsNamed (act : ActionFn) : Prop :=
  ∀ (today : Date) (t : Task),
    act today t .cancel = .updated { t with status := .cancelled } ∧
    (∀ d, act today t (.defer d) = .updated { t with sched := some d }) ∧
    (t.rule = none → act today t .done = .updated { t with status := .done }) ∧
    (t.invalid = 0 → act today t .removeInvalid = .refused .noSuchToken) ∧
    (∀ n, t.invalid = n + 1 → act today t .removeInvalid = .updated { t with invalid := n }) ∧
    (t.pastMax = false → act today t .removeRepeat = .refused .noSuchToken) ∧
    (t.pastMax = true →
      act today t .removeRepeat = .updated { t with rule := none, pastMax := false }) ∧
    (∀ start, (t.sched = some start ∧ before today start = true) ∨
        (start = today ∧ ∀ s, t.sched = some s → before today s = false) →
      (before maxDate (nextDay start) = true → act today t .deferDay = .refused .deferPastMax) ∧
      (before maxDate (nextDay start) = false →
        act today t .deferDay = .updated { t with sched := some (nextDay start) })) ∧
    ∀ rule, t.rule = some rule →
      let next := advance ⟨t.sched, t.due⟩ rule today
      let past := ∃ d, (next.sched = some d ∨ next.due = some d) ∧ before maxDate d = true
      (past → act today t .done = .refused .repeatPastMax) ∧
      (¬ past → act today t .done = .updated { t with sched := next.sched, due := next.due })

def SetsWhatWasAsked (act : ActionFn) : Prop :=
  ∀ (today : Date) (t : Task),
    (∀ rule d, act today t (.setRepeat rule (some d)) =
      .updated { t with rule := some rule, sched := some d }) ∧
    (∀ rule, act today t (.setRepeat rule none) = .updated { t with rule := some rule }) ∧
    ∀ d, act today t (.setDue d) = .updated { t with due := some d }

theorem sets_what_was_asked : SetsWhatWasAsked (applyAction true true) := fun _ _ =>
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem acts_as_named : ActsAsNamed (applyAction true true) := by
  intro today t
  refine ⟨rfl, fun _ => rfl, fun h => by simp [applyAction, h], fun h => by simp [applyAction, h],
    fun n h => by simp [applyAction, h], fun h => by simp [applyAction, h],
    fun h => by simp [applyAction, h], fun start h => ?_, fun rule h => ?_⟩
  · have base : deferBase today t = start := by
      unfold deferBase
      rcases h with ⟨sched, later⟩ | ⟨rfl, none⟩
      · simp [sched, before_asymm _ _ later]
      · cases hs : t.sched with
        | none => rfl
        | some s =>
          rcases before_trichotomy s start with lt | eq | gt
          · simp [lt]
          · simp [eq, before_irrefl]
          · rw [none s hs] at gt; cases gt
    exact ⟨fun past => by simp [applyAction, base, overflows, past],
      fun fits => by simp [applyAction, base, overflows, fits]⟩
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

def PutsTheTaskInItsPlace (put : List Task → Task → List Task) : Prop :=
  ∀ t : Task, put [] t = [] ∧ ∀ x rest, (x.loc = t.loc → put (x :: rest) t = t :: put rest t) ∧
    (x.loc ≠ t.loc → put (x :: rest) t = x :: put rest t)

theorem replaceLoc_puts_the_task_in_its_place : PutsTheTaskInItsPlace replaceLoc := by
  intro t
  exact ⟨rfl, fun x rest => ⟨fun h => by simp [replaceLoc, h], fun h => by simp [replaceLoc, h]⟩⟩

def MovesPositionsWithTheEdit (move : Edit → Nat → Option Nat) : Prop :=
  ∀ (e : Edit) (pos : Nat),
    (pos < e.start → move e pos = some pos) ∧
    (pos = e.start → e.oldLen = 0 ∨ 0 < e.newLen → move e pos = some pos) ∧
    (pos = e.start → 0 < e.oldLen → e.newLen = 0 → move e pos = none) ∧
    (e.start < pos → pos < e.start + e.oldLen → move e pos = none) ∧
    ∀ past, pos = e.start + e.oldLen + past → e.start < pos →
      move e pos = some (e.start + e.newLen + past)

theorem remap_moves_positions : MovesPositionsWithTheEdit Edit.remap := by
  intro e pos
  refine ⟨fun h => by simp [Edit.remap, h], ?_, ?_, fun h1 h2 => ?_, ?_⟩
  · rintro rfl (h | h) <;> simp [Edit.remap, h]
  · rintro rfl h1 h2
    have : ¬ e.oldLen = 0 := by omega
    simp [Edit.remap, h1, h2, this]
  · have a : ¬ pos < e.start := by omega
    have b : ¬ pos = e.start := by omega
    simp [Edit.remap, a, b, h2]
  · rintro past rfl later
    have a : ¬ e.start + e.oldLen + past < e.start := by omega
    have b : ¬ e.start + e.oldLen + past = e.start := by omega
    have c : ¬ e.start + e.oldLen + past < e.start + e.oldLen := by omega
    have d : e.start + e.oldLen + past + e.newLen - e.oldLen = e.start + e.newLen + past := by omega
    simp only [Edit.remap, a, b, c, d, ite_false, beq_iff_eq, Bool.and_eq_true, false_and]

theorem find_first {α : Type} (p : α → Bool) (l : List α) (x : α) : l.find? p = some x ↔
    ∃ earlier later, l = earlier ++ x :: later ∧ (∀ o ∈ earlier, p o = false) ∧ p x = true := by
  rw [List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨hx, earlier, later, split, none⟩
    exact ⟨earlier, later, split, fun o ho => by simpa using none o ho, hx⟩
  · rintro ⟨earlier, later, split, none, hx⟩
    exact ⟨hx, earlier, later, split, fun o ho => by simpa using none o ho⟩

def FollowsTheTask (follow : (Edit → Nat → Option Nat) → Bool → Nat → Edit → List Task → Pending →
    Option Pending) : Prop :=
  ∀ (move : Edit → Nat → Option Nat) (sameTitle : Bool) (path : Nat) (e : Edit) (rows : List Task)
      (p : Pending),
    (p.loc.path ≠ path → follow move sameTitle path e rows p = some p) ∧
    (p.loc.path = path → ∀ p' : Pending, follow move sameTitle path e rows p = some p' ↔
      ∃ pos earlier row later, move e p.loc.offset = some pos ∧ rows = earlier ++ row :: later ∧
        (∀ o ∈ earlier, o.loc ≠ ⟨path, pos⟩) ∧ row.loc = ⟨path, pos⟩ ∧
        (sameTitle = true → row.text = p.text) ∧ p' = { p with loc := ⟨path, pos⟩ })

theorem remapPendingWith_follows_the_task : FollowsTheTask remapPendingWith := by
  intro move sameTitle path e rows p
  refine ⟨fun other => by simp [remapPendingWith, other], fun own p' => ?_⟩
  simp only [remapPendingWith, own, ne_eq, not_true_eq_false, ite_false]
  cases hpos : move e p.loc.offset with
  | none => simp
  | some pos =>
    cases hrow : rows.find? (fun x => x.loc == ⟨path, pos⟩) with
    | none =>
      simp only [hrow, reduceCtorEq, false_iff]
      rintro ⟨_, earlier, row, later, same, rfl, _, here, _⟩
      cases same
      simpa [here] using List.find?_eq_none.1 hrow row (by simp)
    | some row =>
      obtain ⟨earlier, later, split, none, here⟩ := (find_first _ _ _).1 hrow
      simp only [hrow]
      constructor
      · intro h
        split at h
        · rename_i fits
          cases h
          exact ⟨pos, earlier, row, later, rfl, split, fun o ho => by simpa using none o ho,
            by simpa using here, fun checks => by simpa [checks] using fits, rfl⟩
        · cases h
      · rintro ⟨_, earlier', row', later', same, split', none', here', text, rfl⟩
        cases same
        have again : rows.find? (fun x => x.loc == ⟨path, pos⟩) = some row' :=
          (find_first _ _ _).2 ⟨earlier', later', split', fun o ho => by simpa using none' o ho,
            by simpa using here'⟩
        cases hrow.symm.trans again
        cases sameTitle
        · simp
        · simp [text rfl]

def FindsTheSameTaskAfterTheEdit (follow : Nat → Edit → List Task → Pending → Option Pending) :
    Prop :=
  ∀ (path : Nat) (e : Edit) (rows : List Task) (p : Pending),
    (p.loc.path ≠ path → follow path e rows p = some p) ∧
    (p.loc.path = path → ∀ p' : Pending, follow path e rows p = some p' ↔
      ∃ pos earlier row later, e.remap p.loc.offset = some pos ∧ rows = earlier ++ row :: later ∧
        (∀ o ∈ earlier, o.loc ≠ ⟨path, pos⟩) ∧ row.loc = ⟨path, pos⟩ ∧ row.text = p.text ∧
        p' = { p with loc := ⟨path, pos⟩ })

theorem remapPending_finds_the_same_task : FindsTheSameTaskAfterTheEdit remapPending := by
  intro path e rows p
  simpa [remapPending] using remapPendingWith_follows_the_task Edit.remap true path e rows p

def DropsTheActionAndLaterOnes (drop : List Pending → Nat → List Pending) : Prop :=
  ∀ (waiting : List Pending) (id : Nat),
    ((∀ p ∈ waiting, p.id ≠ id) → drop waiting id = waiting) ∧
    ∀ earlier p later, waiting = earlier ++ p :: later → (∀ o ∈ earlier, o.id ≠ id) → p.id = id →
      (drop waiting id).Sublist waiting ∧
      ∀ q, (drop waiting id).count q = if q.loc = p.loc ∧ id ≤ q.id then 0 else waiting.count q

theorem dropFrom_drops_the_action : DropsTheActionAndLaterOnes dropFrom := by
  intro waiting id
  refine ⟨fun none => ?_, fun earlier p later split none here => ?_⟩
  · have : waiting.find? (fun p => p.id == id) = Option.none :=
      List.find?_eq_none.2 (fun p hp => by simpa using none p hp)
    simp [dropFrom, this]
  · have found : waiting.find? (fun p => p.id == id) = some p :=
      (find_first _ _ _).2 ⟨earlier, later, split, fun o ho => by simpa using none o ho,
        by simpa using here⟩
    simp only [dropFrom, found]
    refine ⟨List.filter_sublist, fun q => ?_⟩
    by_cases gone : q.loc = p.loc ∧ id ≤ q.id
    · rw [ite_eq_left gone, List.count_eq_zero]
      intro hq
      have := (List.mem_filter.1 hq).2
      simp [gone] at this
    · rw [ite_eq_right gone]
      refine List.count_filter ?_
      by_cases same : q.loc = p.loc
      · simpa [same] using gone
      · simp [same]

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

def FitsUnlessClickedElsewhere (fits : List (Nat × Nat) → Nat → Nat → Bool) : Prop :=
  ∀ (tickets : List (Nat × Nat)) (id path : Nat), (tickets.map (·.1)).Nodup →
    (fits tickets id path = true ↔ ∀ clicked, (id, clicked) ∈ tickets → clicked = path)

theorem ticket_fits_unless_clicked_elsewhere : FitsUnlessClickedElsewhere ticketPathOk := by
  intro tickets id path once
  constructor
  · intro fits clicked h
    simpa [ticketPathOk, find_ticket once h] using fits
  · intro only
    unfold ticketPathOk
    split
    · rfl
    · rename_i k clicked found
      have same : k = id := by simpa using List.find?_some found
      simpa using only clicked (same ▸ List.mem_of_find?_eq_some found)

def HasOneTaskPerPlace (once : List Task → Bool) : Prop :=
  ∀ tasks, once tasks = true ↔ tasks.Pairwise (fun a b => a.loc ≠ b.loc)

theorem nodupLocs_has_one_task_per_place : HasOneTaskPerPlace nodupLocs := fun _ =>
  ⟨pairwise_loc_of_nodupLocs, nodupLocs_of_pairwise⟩

def ChecksTheRowsOfANote (rows : Nat → List Task → Bool) (op : Op → Bool) : Prop :=
  (∀ (path : Nat) (tasks : List Task), rows path tasks = true ↔
    (∀ t ∈ tasks, t.loc.path = path) ∧ (tasks.map (·.loc.offset)).Nodup) ∧
  (∀ path tasks, op (.file path tasks) = rows path tasks) ∧
  (∀ id path tasks e, op (.resolve id (.ok path tasks e)) = rows path tasks) ∧
  (∀ id, op (.resolve id .fail) = true) ∧ (∀ loc a, op (.act loc a) = true) ∧
  ∀ today, op (.date today) = true

theorem rows_of_a_note_are_checked : ChecksTheRowsOfANote fileWF opWF := by
  refine ⟨fun path tasks => ?_, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun _ => rfl⟩
  simp only [fileWF, nodupLocs, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_iff]
  refine and_congr_right (fun own => ?_)
  unfold List.Nodup
  rw [List.pairwise_map, List.pairwise_map]
  refine ⟨fun h => h.imp_of_mem (fun {a b} ha hb ne same => ne ?_),
    fun h => h.imp (fun ne same => ne (by rw [same]))⟩
  have pa := own a ha
  have pb := own b hb
  rcases ha' : a.loc with ⟨x, y⟩
  rcases hb' : b.loc with ⟨x', y'⟩
  rw [ha'] at pa same
  rw [hb'] at pb same
  dsimp only at pa pb same
  rw [pa, pb, same]

def ReplaysTheAction (replay : Pending → Task → Task) : Prop :=
  ∀ (p : Pending) (t : Task), (t.status ≠ .open_ → replay p t = t) ∧
    (t.status = .open_ →
      (∀ why, applyAction true true p.today t p.action = .refused why → replay p t = t) ∧
      ∀ new, applyAction true true p.today t p.action = .updated new → replay p t = new)

theorem replayOne_replays_the_action : ReplaysTheAction replayOne := by
  intro p t
  exact ⟨fun closed => by simp [replayOne, closed], fun opened =>
    ⟨fun why h => by simp [replayOne, opened, h], fun new h => by simp [replayOne, opened, h]⟩⟩

def ReplaysInOrder (replay : List Pending → Loc → Task → Task) : Prop :=
  ∀ (loc : Loc) (t : Task), replay [] loc t = t ∧ ∀ waiting p,
    (p.loc = loc → replay (waiting ++ [p]) loc t = replayOne p (replay waiting loc t)) ∧
    (p.loc ≠ loc → replay (waiting ++ [p]) loc t = replay waiting loc t)

theorem replayAt_replays_in_order : ReplaysInOrder replayAt := by
  intro loc t
  exact ⟨rfl, fun waiting p => ⟨fun h => by simp [replayAt, List.foldl_append, h],
    fun h => by simp [replayAt, List.foldl_append, h]⟩⟩

theorem applyAction_keeps_loc {today : Date} {t new : Task} {a : Action}
    (h : applyAction true true today t a = .updated new) : new.loc = t.loc := by
  cases a <;> simp only [applyAction] at h
  · split at h
    · cases h; rfl
    · split at h <;> cases h; rfl
  · cases h; rfl
  · split at h <;> cases h; rfl
  · cases h; rfl
  · split at h <;> cases h; rfl
  · split at h <;> cases h; rfl
  · cases h; rfl
  · cases h; rfl

theorem replayOne_loc (p : Pending) (t : Task) : (replayOne p t).loc = t.loc := by
  unfold replayOne
  split
  · rfl
  · split
    · rename_i h; exact applyAction_keeps_loc h
    · rfl

theorem replayOne_acts (p : Pending) (t : Task) (here : t.loc = p.loc) : replayOne p t =
    match actOn true true [t] p.today p.loc p.action with
    | .updated new => new
    | .refused _ => t := by
  have found : [t].find? (fun x => x.loc == p.loc) = some t := by simp [here]
  simp only [replayOne, actOn, found]
  split
  · rfl
  · cases applyAction true true p.today t p.action <;> rfl

theorem replayAt_loc (ps : List Pending) (l : Loc) (x : Task) : (replayAt ps l x).loc = x.loc := by
  unfold replayAt
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons, ih]
    split
    · exact replayOne_loc p x
    · rfl

theorem zip_map_map {α β γ : Type} (f : α → β) (g : α → γ) (l : List α) :
    ∀ x ∈ (l.map f).zip (l.map g), ∃ a, x = (f a, g a) := by
  intro x hx
  rw [List.zip_map'] at hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
  exact ⟨a, rfl⟩

def ShowsEveryWaitingAction (display : State → List Task) : Prop :=
  ∀ st : State, display { st with pending := [] } = st.disk ∧
    ∀ (waiting : List Pending) (p : Pending),
      let sofar := display { st with pending := waiting }
      let now := display { st with pending := waiting ++ [p] }
      now.length = sofar.length ∧ ∀ x ∈ sofar.zip now,
        (x.1.loc ≠ p.loc → x.2 = x.1) ∧
        (x.1.loc = p.loc → ∀ why, actOn true true [x.1] p.today p.loc p.action = .refused why →
          x.2 = x.1) ∧
        (x.1.loc = p.loc → ∀ new, actOn true true [x.1] p.today p.loc p.action = .updated new →
          x.2 = new)

theorem display_shows_every_waiting_action : ShowsEveryWaitingAction State.display := by
  intro st
  refine ⟨by simp [State.display, replayAt], fun waiting p => ⟨by simp [State.display], ?_⟩⟩
  intro x hx
  obtain ⟨row, rfl⟩ := zip_map_map _ _ _ x hx
  have loc : (replayAt waiting row.loc row).loc = row.loc := replayAt_loc _ _ _
  have step : replayAt (waiting ++ [p]) row.loc row =
      if p.loc = row.loc then replayOne p (replayAt waiting row.loc row)
      else replayAt waiting row.loc row := by
    simp [replayAt, List.foldl_append]
  dsimp only
  rw [step, loc]
  have acts (same : row.loc = p.loc) := replayOne_acts p _ (loc.trans same)
  refine ⟨fun other => ite_eq_right (fun same => other same.symm), fun same why refused => ?_,
    fun same new updated => ?_⟩
  · rw [ite_eq_left same.symm, acts same, refused]
  · rw [ite_eq_left same.symm, acts same, updated]

def StepsTheAgenda (step : State → Op → State) : Prop :=
  ∀ st : State,
    (∀ path rows, step st (.file path rows) =
      ⟨st.disk.filter (fun t => t.loc.path != path) ++ rows, st.today,
        st.pending.filter (fun p => p.loc.path != path), st.tickets, st.nextId⟩) ∧
    (∀ today, step st (.date today) = ⟨st.disk, today, st.pending, st.tickets, st.nextId⟩) ∧
    (∀ loc a why, actOn true true st.display st.today loc a = .refused why →
      step st (.act loc a) = st) ∧
    (∀ loc a new, actOn true true st.display st.today loc a = .updated new →
      step st (.act loc a) = ⟨st.disk, st.today,
        st.pending ++ [⟨st.nextId, loc, a, st.today, new.text⟩],
        st.tickets ++ [(st.nextId, loc.path)], st.nextId + 1⟩) ∧
    (∀ id, step st (.resolve id .fail) =
      ⟨st.disk, st.today, dropFrom st.pending id, st.tickets, st.nextId⟩) ∧
    (∀ id path rows e, ticketPathOk st.tickets id path = false →
      step st (.resolve id (.ok path rows e)) = st) ∧
    ∀ id path rows e, ticketPathOk st.tickets id path = true →
      step st (.resolve id (.ok path rows e)) =
        ⟨st.disk.filter (fun t => t.loc.path != path) ++ rows, st.today,
          (st.pending.filter (fun p => p.id != id)).filterMap (remapPending path e rows),
          st.tickets, st.nextId⟩

theorem specStep_steps_the_agenda : StepsTheAgenda specStep := by
  intro st
  refine ⟨fun _ _ => rfl, fun _ => rfl, fun loc a why h => ?_, fun loc a new h => ?_, fun _ => rfl,
    fun id path rows e h => ?_, fun id path rows e h => ?_⟩
  · simp only [specStep, h]
  · simp only [specStep, h]
  · simp [specStep, h]
  · simp [specStep, h, State.applyOwn]

def StartsWithNothingWaiting (start : List Task → Date → State) : Prop :=
  ∀ tasks today, (start tasks today).disk = tasks ∧ (start tasks today).today = today ∧
    (start tasks today).pending = [] ∧ (start tasks today).tickets = [] ∧
    (start tasks today).nextId = 0

theorem initState_starts_with_nothing_waiting : StartsWithNothingWaiting initState := fun _ _ =>
  ⟨rfl, rfl, rfl, rfl, rfl⟩

def TakesEveryStep (run : List Task → Date → List Op → State) : Prop :=
  ∀ tasks today, run tasks today [] = initState tasks today ∧
    ∀ ops op, run tasks today (ops ++ [op]) = specStep (run tasks today ops) op

theorem specRun_takes_every_step : TakesEveryStep specRun := fun _ _ =>
  ⟨rfl, fun _ _ => by simp [specRun, List.foldl_append]⟩

end AnthologyAgenda
