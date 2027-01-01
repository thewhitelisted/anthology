import AnthologyVersions.Theorems

namespace AnthologyVersions.Examples

open AnthologyVersions

def small : Config := { interval := 10, gap := 30 }

def fresh : Launch := ⟨0, none⟩

def recent : Launch := ⟨0, some 0⟩

def edit (t : Nat) : Event := ⟨.edit, t⟩

def idle (t : Nat) : Event := ⟨.trigger .idle, t⟩

def blur (t : Nat) : Event := ⟨.trigger .blur, t⟩

def tab (t : Nat) : Event := ⟨.trigger .tabSwitch, t⟩

def quit (t : Nat) : Event := ⟨.trigger .quit, t⟩

def restore (t : Nat) : Event := ⟨.trigger .beforeRestore, t⟩

def tick (t : Nat) : Event := ⟨.tick, t⟩

def done (t : Nat) : Event := ⟨.finished .treeChanged, t⟩

def same (t : Nat) : Event := ⟨.finished .treeSame, t⟩

def failed (t : Nat) : Event := ⟨.finished .error, t⟩

def version (id time day : Nat) (restorePoint : Bool := false) : Version :=
  { id, time, day, restorePoint }

def logOf (a : Launch) (es : List Event) : List Entry :=
  logWith .correct small (startWith .correct small a) es

def starts (t : List Entry) : List Nat := (t.filter (·.began.isSome)).map Entry.now

def answers (a : Launch) (es : List Event) : List (Nat × Purpose) :=
  (logOf a es).filterMap fun x => x.began.map fun q => (x.now, q)

theorem parameters_are_five_and_thirty_minutes :
    ({} : Config).interval = 5 * 60 * 1000 ∧ ({} : Config).gap = 30 * 60 * 1000 := by
  decide

theorem cause_classes :
    [Cause.idle, .blur, .tabSwitch].all (!·.forced) = true ∧
    [Cause.quit, .windowClose, .beforeRestore, .beforeReplace, .manual].all (·.forced) = true := by
  decide

theorem typing_saved_every_ten_seconds_for_half_an_hour :
    starts (logWith .correct {} (start {} fresh) ((List.range 180).flatMap fun i =>
      [edit (10000 * i + 1), tick (10000 * i + 10000), done (10000 * i + 10000)])) =
        [310000, 620000, 930000, 1240000, 1550000] := by
  decide +kernel

theorem switching_tabs_after_every_edit_for_half_an_hour :
    starts (logWith .correct {} (start {} recent) ((List.range 180).flatMap fun i =>
      [edit (10000 * i + 1), tab (10000 * i + 10000), done (10000 * i + 10000)])) =
        [300000, 600000, 900000, 1200000, 1500000, 1800000] := by
  decide +kernel

theorem spacing_across_clock_steps :
    answers ⟨100, some 95⟩ [edit 100, quit 101, done 101, edit 102, blur 40, tick 48, tick 49] =
      [(101, .changes), (49, .changes)] ∧
    answers ⟨100, some 95⟩
      [edit 100, quit 101, done 101, edit 102, blur 90000, done 90000, edit 90001, blur 90002] =
      [(101, .changes), (90000, .changes)] := by
  decide +kernel

theorem interval_runs_from_the_start_of_an_attempt :
    answers fresh [edit 0, blur 0, edit 1, done 6, blur 9, tick 10] =
      [(0, .changes), (10, .changes)] := by
  decide +kernel

theorem unchanged_attempt_does_not_restart_interval :
    answers fresh [edit 0, blur 1, same 2, edit 3, blur 4] = [(1, .changes), (4, .changes)] := by
  decide +kernel

theorem launch_cases :
    answers fresh [edit 1, blur 1] = [(1, .changes)] ∧
    answers ⟨100, some 20⟩ [edit 100, blur 100] = [(100, .changes)] ∧
    answers ⟨7, some 5⟩ [edit 8, blur 9, tick 14, tick 15] = [(15, .changes)] ∧
    answers ⟨7, some 5000⟩ [edit 8, blur 9, tick 16, tick 17] = [(17, .changes)] := by
  decide +kernel

theorem clean_triggers_take_nothing_but_restore :
    answers fresh [quit 1, blur 2, tick 500, restore 501, same 502, quit 503] =
      [(501, .restorePoint)] := by
  decide +kernel

theorem restore_waits_for_its_version :
    (logOf fresh [restore 1, same 2, restore 3, failed 4, edit 5, restore 6, done 7]).map
      (fun x => (x.recorded, x.mayRestore)) =
      [(none, false), (some .restorePoint, true), (none, false), (none, false), (none, false),
        (none, false), (some .restorePoint, true)] := by
  decide +kernel

theorem restore_during_a_flight_starts_when_it_ends :
    answers fresh [edit 0, blur 0, restore 1, done 2, same 3] =
      [(0, .changes), (2, .restorePoint)] ∧
    (logOf fresh [edit 0, blur 0, restore 1, done 2, same 3]).map Entry.mayRestore =
      [false, false, false, false, true] := by
  decide +kernel

theorem quit_during_a_flight :
    answers fresh [edit 0, blur 0, quit 1, done 2] = [(0, .changes)] ∧
    answers fresh [edit 0, blur 0, edit 1, quit 1, done 2] = [(0, .changes), (2, .changes)] ∧
    answers fresh [edit 0, blur 0, quit 1, failed 2] = [(0, .changes), (2, .changes)] := by
  decide +kernel

theorem trigger_during_a_flight_is_remembered :
    answers fresh [edit 0, blur 0, edit 1, blur 2, done 3, tick 9, tick 10] =
      [(0, .changes), (10, .changes)] := by
  decide +kernel

theorem failed_flight_keeps_old_and_new_edits :
    answers fresh [edit 0, blur 1, edit 2, failed 3, tick 10, tick 11] =
      [(1, .changes), (11, .changes)] ∧
    answers fresh [edit 0, blur 1, failed 3, quit 4] = [(1, .changes), (4, .changes)] := by
  decide +kernel

theorem young_change_after_a_quiet_hour_waits_for_a_trigger :
    answers recent [tick 3600, edit 3601, tick 3602, idle 3603] = [(3603, .changes)] := by
  decide +kernel

def Reaches (q : Config → Launch → List Entry → Entry → Bool) : Prop :=
  ∃ a es, (splits (logOf a es)).any (fun s => q small a s.1 s.2.1) = true

theorem sat_automatic_spacing : Reaches fun c _ pre y =>
    decide (Unforced pre y ∧ y.kind = .tick ∧ RestedSinceAttempts c (arrived pre y)) &&
      pre.any fun x => x.recorded.isSome :=
  ⟨recent, [edit 0, quit 1, done 2, edit 3, blur 4, tick 11], by decide +kernel⟩

theorem sat_forced_always : Reaches fun _ _ pre y => decide (y.kind.isForced = true ∧
    inFlight pre = none ∧ Unsaved (arrived pre y)) :=
  ⟨recent, [edit 1, quit 2], by decide +kernel⟩

theorem sat_due_trigger : Reaches fun c a pre y => decide (y.kind.notices = true ∧
    inFlight pre = none ∧ Unsaved (arrived pre y) ∧ RestedSinceAttempts c (arrived pre y) ∧
    RestedSinceLaunch c a (arrived pre y)) :=
  ⟨recent, [edit 1, blur 10], by decide +kernel⟩

theorem sat_need_served : Reaches fun c a pre y => decide (y.kind.outcome? ≠ none ∧
    inFlight (arrived pre y) = none ∧ ¬ Owed pre ∧ Reason c (arrived pre y) ∧
    RestedSinceAttempts c (arrived pre y) ∧ RestedSinceLaunch c a (arrived pre y)) :=
  ⟨fresh, [edit 0, blur 0, edit 1, blur 2, same 3], by decide +kernel⟩

theorem sat_forced_after_flight : Reaches fun _ _ pre y => decide (y.kind.outcome? ≠ none ∧
    Owed pre ∧ ¬ RestoreOwed pre ∧ Unsaved (arrived pre y)) :=
  ⟨fresh, [edit 0, blur 0, edit 1, quit 1, done 2], by decide +kernel⟩

theorem sat_restore_after_flight : Reaches fun _ _ pre y => decide (y.kind.outcome? ≠ none ∧
    RestoreOwed pre ∧ ¬ Unsaved (arrived pre y)) :=
  ⟨fresh, [edit 0, blur 0, restore 1, done 2], by decide +kernel⟩

theorem sat_one_at_a_time : Reaches fun _ _ pre y => decide (inFlight (arrived pre y) ≠ none ∧
    y.kind.isForced = true ∧ Unsaved (arrived pre y)) :=
  ⟨fresh, [edit 0, blur 0, edit 1, quit 1], by decide +kernel⟩

theorem sat_steady_spacing :
    let t := logOf fresh [edit 0, quit 1, done 1, edit 2, blur 3, tick 11]
    t[1]?.map Entry.began = some (some .changes) ∧ t[5]?.map Entry.began = some (some .changes) ∧
      Steady (readings t) ∧ Counted ⟨quit 1, some .changes, none, false⟩ (t.drop 2) := by
  decide +kernel

theorem sat_change_bound :
    (logOf recent [edit 1, edit 5, edit 9, tick 10, tick 11]).map Entry.began =
      [none, none, none, none, some .changes] ∧
    small.interval ≤ travel 1 [5, 9, 10, 11] := by
  decide +kernel

theorem sat_step_cannot_block :
    (logOf ⟨100, none⟩ [edit 100, tick 50, tick 59, tick 60]).map Entry.began =
      [none, none, none, some .changes] ∧ Steady [50, 59, 60] := by
  decide +kernel

theorem sat_trigger_served :
    (logOf recent [edit 5, blur 6, tick 9, tick 10]).map Entry.began =
      [none, none, none, some .changes] := by
  decide +kernel

theorem sat_failure_retried :
    (logOf fresh [edit 0, blur 1, failed 2, tick 10, tick 11]).map Entry.began =
      [none, some .changes, none, none, some .changes] ∧
    Unsaved (arrived (logOf fresh [edit 0]) ⟨blur 1, none, none, false⟩) ∧
    outcomeOf ((logOf fresh [edit 0, blur 1, failed 2, tick 10, tick 11]).drop 2) = some .error ∧
    small.interval ≤ travel 1 [2, 10, 11] := by
  decide +kernel

theorem sat_edit_during_flight :
    (logOf fresh [edit 0, blur 0, edit 1, done 2, quit 3]).map Entry.began =
      [none, some .changes, none, none, some .changes] ∧
    outcomeOf ((logOf fresh [edit 0, blur 0, edit 1]).drop 2) = none := by
  decide +kernel

theorem sat_wake :
    wake small { dirty := true, wanted := true, waited := 4, age := 1, seen := 7 } = some 6 ∧
    wake small { dirty := true, wanted := false, waited := 4, age := 1, seen := 7 } = some 9 ∧
    wake small { waited := 4, seen := 7 } = none := by
  decide

theorem sat_restore_versions_shown :
    let t := logOf fresh [edit 0, quit 1, done 1, restore 5, same 6, edit 7, quit 8, done 8]
    (historyOf (fun i => i) (fun _ => 0) t).map (fun v => (v.id, v.restorePoint)) =
      [(7, false), (4, true), (2, false)] ∧
    (sessions small (historyOf (fun i => i) (fun _ => 0) t)).map (·.versions.map Version.id) =
      [[7], [4, 2]] := by
  decide +kernel

theorem sat_baseline_of_a_page :
    (pageWith .correct small true [version 2 80 0, version 1 40 0]).map (·.2) =
      [.version (version 1 40 0), .notLoaded] ∧
    (pageWith .correct small false [version 2 80 0, version 1 40 0]).map (·.2) =
      [.version (version 1 40 0), .beginning] := by
  decide +kernel

def history : List Version :=
  [version 9 200 1, version 8 190 1, version 7 185 1 true, version 6 184 1, version 5 150 1,
    version 4 120 1, version 3 95 1, version 2 90 0, version 1 85 0, version 0 10 0]

theorem history_sessions :
    (sessions small history).map (fun s => (s.versions.map Version.id, s.baseline.map Version.id)) =
      [([9, 8], some 7), ([7, 6], some 5), ([5, 4, 3], some 2), ([2, 1], some 0), ([0], none)] ∧
    (sessions small history).map (fun s => s.shown.map Version.id) =
      [some 9, some 7, some 5, some 2, some 0] := by
  decide +kernel

theorem sat_gap_is_inclusive :
    Together small (version 1 30 0) (version 0 0 0) ∧ ¬ Together small (version 1 31 0) (version 0 0 0) ∧
    ¬ Together small (version 1 30 1) (version 0 0 0) ∧
    ¬ Together small (version 1 30 0) (version 0 0 0 true) := by
  decide

theorem sat_grouping_hypotheses :
    let gs := [[version 2 80 0, version 1 60 0], [version 0 0 0]]
    gs.flatten = [version 2 80 0, version 1 60 0, version 0 0 0] ∧ (∀ g ∈ gs, g ≠ []) ∧
      Inside small gs ∧ Apart small gs := by
  intro gs
  have h : gs = (sessionsWith .correct small [version 2 80 0, version 1 60 0, version 0 0 0]).map
      Session.versions := by decide +kernel
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [h]
    exact sessions_hold_together _ _
  · rw [h]
    exact sessions_are_maximal _ _

theorem sat_restore_point :
    version 7 185 1 true ∈ history ∧ (version 7 185 1 true).restorePoint = true := by
  decide

theorem sat_newest_changes :
    sessions small (version 10 210 1 :: history) =
      ⟨[version 10 210 1, version 9 200 1, version 8 190 1], some (version 7 185 1 true)⟩ ::
        (sessions small history).tail ∧
    sessions small (version 10 300 1 :: history) =
      ⟨[version 10 300 1], some (version 9 200 1)⟩ :: sessions small history := by
  decide +kernel

theorem sat_older_page :
    ((sessions small (history.take 4)).dropLast).map (·.versions.map Version.id) = [[9, 8]] ∧
    (sessions small (history.take 6)).getLast?.map (fun s => (s.versions.map Version.id, s.baseline)) =
      some ([5, 4], none) := by
  decide +kernel

end AnthologyVersions.Examples
