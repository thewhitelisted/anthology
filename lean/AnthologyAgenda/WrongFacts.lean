import AnthologyAgenda.Examples
import AnthologyAgenda.ActionFacts
import AnthologyAgenda.OrderFacts

namespace AnthologyAgenda.Examples

open Anthology AnthologyAgenda

def dec7 : Date := d 2026 12 7

theorem wrong_2000_is_no_leap_year_fails_leap_year :
    ¬ IsALeapYear (fun y => y % 4 == 0 && y % 100 != 0) := fun h =>
  absurd ((h 2000).2 (by decide)) (by decide)

theorem wrong_months_from_one_fails_numbers_months : ¬ NumbersTheMonths (fun x => x.y * 12 + x.m) :=
  fun h => absurd (h 0 1) (by decide)

theorem wrong_september_has_31_days_fails_length : ¬ GivesTheLengthOfTheMonth (fun index =>
    if index % 12 = 8 then 31 else daysInMonth index) := fun h =>
  absurd (h 2026 9 1 (by decide)) (by decide)

theorem wrong_a_date_before_itself_fails_compares :
    ¬ ComparesYearMonthDay (fun x y => !before y x) := fun h =>
  absurd ((h dec7 dec7).1 (by decide)) (by decide)

theorem wrong_a_day_late_fails_day_number_back : ¬ ReadsTheDayNumberBack (fun n => ofDays (n + 1)) :=
  fun h => absurd (h dec7 (by decide)) (by decide +kernel)

theorem wrong_thirty_one_days_fails_real_date :
    ¬ IsARealDate (fun x => 1 ≤ x.m ∧ x.m ≤ 12 ∧ 1 ≤ x.d ∧ x.d ≤ 31) := fun h =>
  absurd ((h 2026 2 30).1 (by decide)) (by decide)

theorem wrong_a_day_early_fails_last_date : ¬ IsTheLastDate ⟨9999, 12, 30⟩ := fun h =>
  absurd (h.2 maxDate (by decide)) (by decide)

theorem wrong_skips_a_day_fails_day_after : ¬ IsTheDayAfter (fun x => addDays x 2) := fun h =>
  absurd ((h (d 2026 1 1) (by decide)).2.2 (d 2026 1 2) (by decide) (by decide)) (by decide +kernel)

theorem wrong_thirty_day_months_fails_counts_days : ¬ CountsDaysFrom1970 (fun x =>
    365 * (x.y - 1970) + 30 * (x.m - 1) + x.d - 1) := fun h =>
  absurd (h.2 (d 2026 1 31) (by decide)) (by decide +kernel)

theorem wrong_runs_past_the_month_fails_adds_days :
    ¬ AddsDays (fun x n => ⟨x.y, x.m, x.d + n⟩) := fun h =>
  absurd ((h (d 2026 1 31) (by decide)).2 1).1 (by decide)

theorem wrong_eight_day_week_fails_steps_by_the_unit : ¬ StepsByTheUnit (fun x iv k =>
    jump x (if iv.unit = .week then ⟨8 * iv.count, .day⟩ else iv) k) := fun h =>
  absurd (h (d 2026 12 7) 1 1).2.1 (by decide +kernel)

theorem wrong_thirteen_month_year_fails_steps_by_the_unit : ¬ StepsByTheUnit (fun x iv k =>
    jump x (if iv.unit = .year then ⟨13 * iv.count, .month⟩ else iv) k) := fun h =>
  absurd (h (d 2026 12 7) 1 1).2.2.2.2.2.1 (by decide +kernel)

def jumpForgettingShortMonths (x : Date) (iv : Interval) (k : Int) : Date :=
  if iv.unit = .month then
    let to := monthIndex x + k * iv.count
    ⟨to / 12, to % 12 + 1, min x.d (daysInMonth to)⟩
  else jump x iv k

theorem wrong_forgets_short_months_fails_steps_by_the_unit :
    ¬ StepsByTheUnit jumpForgettingShortMonths := fun h =>
  absurd ((h (d 2026 1 31) 1 2).2.2.1.2.2.2.2.2 1 (by decide) (by decide)) (by decide +kernel)

theorem wrong_one_step_too_many_fails_counts_steps :
    ¬ CountsStepsToToday (fun x iv now => stepsToReach x iv now + 1) := by
  intro h
  obtain ⟨k, steps, _, _, earlier⟩ := h (d 2026 12 1) ⟨1, .week⟩ dec7 (by decide) (by decide) (by decide)
  have two : (2 : Int) = k := Eq.trans (by decide +kernel) steps
  exact absurd (earlier 1 (by decide) (by omega)) (by decide +kernel)

theorem wrong_due_stays_fails_advances_by_the_rule : ¬ AdvancesByTheRule (fun dates rule now =>
    { advance dates rule now with due := dates.due }) := by
  intro h
  obtain ⟨placed, after, _, _, _, _, both⟩ :=
    h ⟨some (d 2026 12 1), some (d 2026 12 3)⟩ (.after ⟨1, .week⟩) dec7
  have moved := both _ _ rfl rfl
  rw [after _ rfl] at moved
  revert moved
  decide +kernel

theorem wrong_legacy_remap_fails_moves_positions : ¬ MovesPositionsWithTheEdit Edit.remapLegacy :=
  fun h => absurd ((h ⟨0, 1, 0⟩ 0).2.2.1 rfl (by decide) rfl) (by decide)

theorem wrong_nothing_moves_fails_moves_positions :
    ¬ MovesPositionsWithTheEdit (fun _ pos => some pos) := fun h =>
  absurd ((h ⟨0, 0, 1⟩ 5).2.2.2.2 5 rfl (by decide)) (by decide)

def plainRow (path offset text : Nat) : Task :=
  ⟨⟨path, offset⟩, .open_, .none_, none, none, none, 0, false, text⟩

def waits (id offset : Nat) (a : Action) : Pending := ⟨id, ⟨1, offset⟩, a, dec7, 0⟩

theorem wrong_any_title_fails_same_task :
    ¬ FindsTheSameTaskAfterTheEdit (remapPendingWith Edit.remap false) := by
  intro h
  obtain ⟨_, earlier, row, later, at_, split, _, _, text, _⟩ :=
    ((h 1 ⟨9, 0, 0⟩ [plainRow 1 0 7] (waits 0 0 .done)).2 rfl (waits 0 0 .done)).1 (by decide)
  have here : row ∈ [plainRow 1 0 7] := by rw [split]; simp
  rw [List.mem_singleton.1 here] at text
  revert text
  decide

theorem wrong_drops_only_itself_fails_drops_later :
    ¬ DropsTheActionAndLaterOnes (fun waiting id => waiting.filter (fun p => p.id != id)) := fun h =>
  absurd (((h [waits 0 0 .deferDay, waits 1 0 .done] 0).2 [] _ _ rfl (by simp) rfl).2 (waits 1 0 .done))
    (by decide)

theorem wrong_any_path_fits_fails_clicked_elsewhere :
    ¬ FitsUnlessClickedElsewhere (fun _ _ _ => true) := fun h =>
  absurd ((h [(0, 1)] 0 4 (by decide)).1 rfl 1 (by decide)) (by decide)

theorem wrong_no_ticket_no_fit_fails_clicked_elsewhere :
    ¬ FitsUnlessClickedElsewhere (fun tickets id path => tickets.contains (id, path)) := fun h =>
  absurd ((h [] 0 1 (by decide)).2 (by simp)) (by decide)

theorem wrong_two_rows_on_a_line_fails_checks_rows :
    ¬ ChecksTheRowsOfANote (fun path rows => rows.all (fun t => t.loc.path == path)) opWF := fun h =>
  absurd ((h.1 1 [plainRow 1 0 7, plainRow 1 0 8]).1 (by decide)).2 (by decide)

theorem wrong_a_written_note_is_not_checked_fails_checks_rows :
    ¬ ChecksTheRowsOfANote fileWF (fun op => (op matches .resolve _ _) || opWF op) := fun h =>
  absurd (h.2.2.1 0 1 [plainRow 2 0 7] ⟨0, 0, 0⟩) (by decide)

theorem wrong_shows_the_disk_fails_waiting_action : ¬ ShowsEveryWaitingAction (·.disk) := fun h =>
  absurd (((h ⟨[plainRow 1 0 0], dec7, [], [], 1⟩).2 [] (waits 0 0 .cancel)).2
    (plainRow 1 0 0, plainRow 1 0 0) (by simp) |>.2.2 rfl { plainRow 1 0 0 with status := .cancelled }
    (by decide)) (by decide)

theorem wrong_a_refresh_keeps_actions_fails_steps_the_agenda : ¬ StepsTheAgenda (fun st op =>
    { specStep st op with pending := if op matches .file _ _ then st.pending else (specStep st op).pending }) :=
  fun h => absurd (congrArg State.pending
    ((h ⟨[plainRow 1 0 0], dec7, [waits 0 0 .cancel], [], 1⟩).1 1 [])) (by decide)

theorem wrong_cancel_completes_fails_acts :
    ¬ ActsAsNamed (fun today t a => applyAction true true today t (if a = .cancel then .done else a)) :=
  fun h => absurd (h (d 2026 12 7) (plainRow 1 0 7)).1 (by decide +kernel)

theorem wrong_defer_moves_due_fails_acts :
    ¬ ActsAsNamed (fun today t a =>
      match a with
      | .defer x => .updated { t with sched := some x, due := some x }
      | _ => applyAction true true today t a) :=
  fun h => absurd ((h (d 2026 12 7) (plainRow 1 0 7)).2.1 (d 2026 12 20)) (by decide +kernel)

theorem wrong_defers_from_the_old_date_fails_acts : ¬ ActsAsNamed (fun now t a =>
    if a = .deferDay then .updated { t with sched := some (nextDay (t.sched.getD now)) }
    else applyAction true true now t a) := fun h =>
  absurd (((h dec7 { plainRow 1 0 0 with sched := some (d 2026 12 1) }).2.2.2.2.2.2.2.1 dec7
    (Or.inr ⟨rfl, fun s hs => by cases hs; decide⟩)).2 (by decide)) (by decide)

theorem wrong_acts_on_closed_rows_fails_open_row :
    ¬ ActsOnTheOpenRow (fun tasks today loc a =>
      match tasks.find? (fun x => x.loc == loc) with
      | none => .refused .notOnAgenda
      | some t => applyAction true true today t a) := by
  intro h
  have := ((h [{ plainRow 1 0 7 with status := .done }] (d 2026 12 7) (plainRow 1 0 7).loc .cancel).2 []
    { plainRow 1 0 7 with status := .done } [] rfl (by simp) rfl).1 (by decide)
  revert this
  decide +kernel

theorem wrong_acts_on_the_first_row_fails_open_row :
    ¬ ActsOnTheOpenRow (fun tasks today _ a =>
      (tasks.head?.map (fun t => applyAction true true today t a)).getD (.refused .notOnAgenda)) := by
  intro h
  have := (h [(plainRow 1 0 7)] (d 2026 12 7) ⟨2, 0⟩ .cancel).1 (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_eight_days_fails_days_of_a_unit : ¬ DaysOfAUnit (fun
    | .week => 8
    | _ => 1) := fun h => absurd h.2 (by decide)

theorem wrong_thirteen_months_fails_months_of_a_unit : ¬ MonthsOfAUnit (fun
    | .year => 13
    | _ => 1) := fun h => absurd h.2 (by decide)

theorem wrong_low_is_above_none_fails_high_to_low : ¬ RanksFromHighToLow (fun
    | .high => 0
    | .med => 1
    | .low => 2
    | .none_ => 3) := fun h => absurd h.2.2 (by decide)

theorem wrong_low_is_listed_before_none_fails_each_priority :
    ¬ ListsEachPriorityByRank [.high, .med, .low, .none_] := fun h => absurd h.2 (by decide)

def emptyWith (med none_ : List Task) : Index :=
  { Index.empty dec7 with todayMed := med, todayNone := none_ }

theorem wrong_none_reads_medium_fails_one_set : ¬ HasOneSetPerPriority (fun i p =>
    i.todaySet (if p = .none_ then .med else p)) := fun h =>
  absurd (h (emptyWith [plainRow 1 0 7] [])).2.2.1 (by decide)

theorem wrong_none_is_shown_before_medium_fails_high_to_low : ¬ ShowsTheSetsFromHighToLow (fun i =>
    { i.view with today := i.todayHigh ++ i.todayNone ++ i.todayMed ++ i.todayLow }) := fun h =>
  absurd (h (emptyWith [plainRow 1 0 7] [plainRow 1 9 7])) (by decide)

theorem wrong_repeat_past_max_is_not_flagged_fails_flagged :
    ¬ HasAnInvalidTokenOrRepeatPastMax (fun t => t.invalid != 0) := fun h =>
  absurd ((h { plainRow 1 0 7 with pastMax := true }).2 (.inr rfl)) (by decide)

def both (sched due : Date) : Task := { plainRow 1 0 7 with sched := some sched, due := some due }

theorem wrong_due_comes_first_fails_sched_or_else_due : ¬ IsSchedOrElseDue (fun t => t.due.or t.sched) :=
  fun h => absurd ((h (both dec5 dec7)).1 dec5 rfl) (by decide)

theorem wrong_due_today_is_overdue_fails_due_before_today :
    ¬ WasDueBeforeToday (fun today t => t.due.any (fun date => !before today date)) := fun h => by
  obtain ⟨date, same, earlier⟩ := (h dec7 (both dec5 dec7)).1 (by decide)
  cases same
  revert earlier
  decide

theorem wrong_scheduled_today_is_due_fails_due_today :
    ¬ IsDueToday (fun today t => t.placement == some today) := fun h =>
  absurd ((h dec7 (both dec7 dec5)).1 (by decide)) (by decide)

theorem wrong_overdue_counts_as_today_fails_section : ¬ PutsATaskInItsSection (fun today t =>
    if classify today t = some .overdue then some .today else classify today t) := fun h =>
  absurd ((h dec7 (both dec5 dec5)).2.1.2 ⟨by decide, dec5, by decide, by decide⟩) (by decide)

theorem wrong_only_the_first_number_counts_fails_first_difference :
    ¬ ComparesTheFirstDifference (fun a b => decide (a.headD 0 < b.headD 0)) := fun h =>
  absurd ((h [1, 2] [1, 3]).2 (.inr ⟨[1], 2, 3, [], [], by decide, by decide, by decide⟩)) (by decide)

theorem wrong_no_date_is_the_year_one_fails_all_zero : ¬ IsAllZero ⟨1, 1, 1⟩ := fun h =>
  absurd h.1 (by decide)

theorem wrong_month_before_year_fails_sorts_by_date : ¬ SortsByDate (fun x => [x.m, x.y, x.d]) :=
  fun h => absurd ((h (d 2025 12 1) (d 2026 1 1) [] []).2 (.inl (by decide))) (by decide)

theorem wrong_offset_before_path_fails_path_then_offset :
    ¬ SortsByPathThenOffset (fun l => [l.offset, l.path]) := fun h =>
  absurd ((h ⟨1, 9⟩ ⟨2, 0⟩ [] []).2 (.inl (by decide))) (by decide)

theorem wrong_no_priority_fails_sorts_by_priority : ¬ SortsByPriority (fun _ => [0]) := fun h =>
  absurd ((h { plainRow 1 0 7 with prio := .high } (plainRow 1 0 7) [] []).2 (.inl (by decide)))
    (by decide)

theorem wrong_priority_before_due_fails_sorts_the_overdue :
    ¬ SortsTheOverdue (fun t => rankKey t ++ dateKey (t.due.getD noDate) ++ locKey t.loc) := fun h =>
  absurd (h { both dec5 dec7 with prio := .high } (both dec5 dec5) rfl rfl) (by decide)

theorem wrong_priority_before_date_fails_sorts_the_upcoming :
    ¬ SortsTheUpcoming (fun t => rankKey t ++ dateKey (t.placement.getD noDate) ++ locKey t.loc) :=
  fun h => absurd (h { both dec7 dec7 with prio := .high } (both dec5 dec7) rfl rfl) (by decide)

theorem wrong_place_before_priority_fails_sorts_the_inbox :
    ¬ SortsTheInbox (fun t => locKey t.loc ++ rankKey t) := fun h =>
  absurd (h (plainRow 1 0 7) { plainRow 1 9 7 with prio := .high }) (by decide)

theorem wrong_equal_keys_are_kept_fails_inserts : ¬ InsertsBeforeTheFirstLater (fun key t l =>
    l.takeWhile (fun x => !lexLt (key t) (key x)) ++
      t :: l.dropWhile (fun x => !lexLt (key t) (key x))) := fun h =>
  absurd (((h inboxKey (plainRow 1 0 7) [] (by simp)).2 (plainRow 1 0 8) []).2 (by decide)) (by decide)

theorem wrong_overdue_tasks_are_left_out_fails_the_agenda :
    ¬ IsTheAgenda (fun tasks today => { agenda tasks today with overdue := [] }) := fun h =>
  absurd (h.1 [both dec5 dec5] dec7 (both dec5 dec5) (by decide)) (by decide)

theorem wrong_the_last_date_is_past_it_fails_past_the_last_date :
    ¬ IsPastTheLastDate (fun date => date.any (fun x => !before x maxDate)) := fun h => by
  obtain ⟨x, same, past⟩ := (h (some maxDate)).1 (by decide)
  cases same
  revert past
  decide

theorem wrong_defers_from_an_old_date_fails_later_of_both :
    ¬ IsTheLaterOfSchedAndToday (fun today t => t.sched.getD today) := fun h =>
  absurd (((h dec7 (both dec5 dec5)).2 dec5 rfl).2 (by decide)) (by decide)

theorem wrong_the_note_is_enough_fails_in_its_place : ¬ PutsTheTaskInItsPlace (fun tasks t =>
    tasks.map (fun x => if x.loc.path = t.loc.path then t else x)) := fun h =>
  absurd (((h (plainRow 1 0 7)).2 (plainRow 1 9 8) []).2 (by decide)) (by decide)

theorem wrong_a_moved_action_is_taken_tomorrow_fails_follows_the_task :
    ¬ FollowsTheTask (fun move sameTitle path e rows p =>
      (remapPendingWith move sameTitle path e rows p).map (fun q => { q with today := nextDay q.today })) :=
  fun h => absurd ((h Edit.remap true 2 ⟨0, 0, 0⟩ [] (waits 0 0 .done)).1 (by decide)) (by decide +kernel)

theorem wrong_the_same_offset_twice_fails_one_task_per_place :
    ¬ HasOneTaskPerPlace (fun tasks => decide ((tasks.map (·.loc.offset)).Nodup)) := fun h =>
  absurd ((h [plainRow 1 0 7, plainRow 2 0 7]).2 (by simp [plainRow])) (by decide)

theorem wrong_a_closed_task_is_reopened_fails_replays : ¬ ReplaysTheAction (fun p t =>
    replayOne p { t with status := .open_ }) := fun h =>
  absurd ((h (waits 0 0 .deferDay) { plainRow 1 0 7 with status := .done }).1 (by decide))
    (by decide +kernel)

theorem wrong_replays_the_newest_first_fails_in_order : ¬ ReplaysInOrder (fun waiting =>
    replayAt waiting.reverse) := fun h =>
  absurd (((h ⟨1, 0⟩ (plainRow 1 0 7)).2 [waits 0 0 (.defer dec5)] (waits 1 0 (.defer dec7))).1 rfl)
    (by decide +kernel)

theorem wrong_tickets_start_at_one_fails_nothing_waiting :
    ¬ StartsWithNothingWaiting (fun tasks today => { initState tasks today with nextId := 1 }) :=
  fun h => absurd (h [] dec7).2.2.2.2 (by decide)

theorem wrong_the_first_step_is_skipped_fails_every_step :
    ¬ TakesEveryStep (fun tasks today ops => specRun tasks today (ops.drop 1)) := fun h =>
  absurd (congrArg State.today ((h [] dec7).2 [] (.date dec5))) (by decide)

theorem wrong_picking_a_date_deletes_due_fails_acts : ¬ ActsAsNamed (fun today t a =>
    match a with
    | .defer x => .updated { t with sched := some x, due := none }
    | _ => applyAction true true today t a) := fun h =>
  absurd ((h dec7 (both dec5 dec7)).2.1 dec7) (by decide +kernel)

theorem wrong_a_new_repeat_deletes_due_fails_sets : ¬ SetsWhatWasAsked (fun today t a =>
    match a with
    | .setRepeat rule sched => .updated { t with rule := some rule, sched := sched.or t.sched, due := none }
    | _ => applyAction true true today t a) := fun h =>
  absurd ((h dec7 (both dec5 dec7)).2.1 (.every ⟨1, .week⟩)) (by decide +kernel)

theorem wrong_a_new_repeat_deletes_sched_fails_sets : ¬ SetsWhatWasAsked (fun today t a =>
    match a with
    | .setRepeat rule sched => .updated { t with rule := some rule, sched := sched }
    | _ => applyAction true true today t a) := fun h =>
  absurd ((h dec7 (both dec5 dec7)).2.1 (.every ⟨1, .week⟩)) (by decide +kernel)

theorem wrong_a_new_repeat_keeps_the_old_date_fails_sets : ¬ SetsWhatWasAsked (fun today t a =>
    match a with
    | .setRepeat rule sched => .updated { t with rule := some rule, sched := t.sched.or sched }
    | _ => applyAction true true today t a) := fun h =>
  absurd ((h dec7 (both dec5 dec7)).1 (.every ⟨1, .week⟩) dec7) (by decide +kernel)

theorem wrong_a_new_due_date_moves_sched_fails_sets : ¬ SetsWhatWasAsked (fun today t a =>
    match a with
    | .setDue x => .updated { t with sched := some x, due := some x }
    | _ => applyAction true true today t a) := fun h =>
  absurd ((h dec7 (both dec5 dec7)).2.2 dec7) (by decide +kernel)

def completesWithoutDue (today : Date) (t : Task) (a : Action) : Local :=
  match applyAction true true today t a with
  | .updated new => .updated { new with due := t.due }
  | .refused why => .refused why

theorem wrong_a_repeat_keeps_its_due_date_fails_acts : ¬ ActsAsNamed completesWithoutDue := by
  intro h
  obtain ⟨refused, moved⟩ := (h dec7 { both dec5 dec7 with rule := some (.every ⟨1, .week⟩) }).2.2.2.2.2.2.2.2
    (.every ⟨1, .week⟩) rfl
  exact absurd (moved (fun past => absurd (refused past) (by decide +kernel))) (by decide +kernel)

theorem wrong_positions_a_byte_late_fails_moves_positions : ¬ MovesPositionsWithTheEdit (fun e pos =>
    if e.start + e.oldLen ≤ pos then (e.remap pos).map (· + 1) else e.remap pos) := fun h =>
  absurd ((h ⟨0, 0, 1⟩ 5).2.2.2.2 5 rfl (by decide)) (by decide)

end AnthologyAgenda.Examples
