import StrataAgenda.Spec

namespace StrataWriteback

open Strata StrataAgenda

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

def FindsTheSameTaskAfterTheEdit (follow : Nat → Edit → List Task → Pending → Option Pending) :
    Prop :=
  ∀ (path : Nat) (e : Edit) (rows : List Task) (p : Pending),
    (p.loc.path ≠ path → follow path e rows p = some p) ∧
    (p.loc.path = path → ∀ p' : Pending, follow path e rows p = some p' ↔
      ∃ pos earlier row later, e.remap p.loc.offset = some pos ∧ rows = earlier ++ row :: later ∧
        (∀ o ∈ earlier, o.loc ≠ ⟨path, pos⟩) ∧ row.loc = ⟨path, pos⟩ ∧ row.text = p.text ∧
        p' = { p with loc := ⟨path, pos⟩ })

theorem find_first {α : Type} (p : α → Bool) (l : List α) (x : α) : l.find? p = some x ↔
    ∃ earlier later, l = earlier ++ x :: later ∧ (∀ o ∈ earlier, p o = false) ∧ p x = true := by
  rw [List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨hx, earlier, later, split, none⟩
    exact ⟨earlier, later, split, fun o ho => by simpa using none o ho, hx⟩
  · rintro ⟨earlier, later, split, none, hx⟩
    exact ⟨hx, earlier, later, split, fun o ho => by simpa using none o ho⟩

theorem remapPending_finds_the_same_task : FindsTheSameTaskAfterTheEdit remapPending := by
  intro path e rows p
  refine ⟨fun other => by simp [remapPending, remapPendingWith, other], fun own p' => ?_⟩
  simp only [remapPending, remapPendingWith, own, ne_eq, not_true_eq_false, ite_false, Bool.not_true,
    Bool.false_or, beq_iff_eq]
  cases hpos : e.remap p.loc.offset with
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
        · cases h
          exact ⟨pos, earlier, row, later, rfl, split, fun o ho => by simpa using none o ho,
            by simpa using here, by assumption, rfl⟩
        · cases h
      · rintro ⟨_, earlier', row', later', same, split', none', here', text, rfl⟩
        cases same
        have again : rows.find? (fun x => x.loc == ⟨path, pos⟩) = some row' :=
          (find_first _ _ _).2 ⟨earlier', later', split', fun o ho => by simpa using none' o ho,
            by simpa using here'⟩
        cases hrow.symm.trans again
        simp [text]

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

end StrataWriteback
