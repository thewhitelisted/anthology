import AnthologyVersions.Theorems

namespace AnthologyVersions.Examples

open AnthologyVersions

def small : Config := { interval := 10, gap := 30 }

def edit (t : Nat) : Event := ⟨.edit, t, .wrote⟩

def idle (t : Nat) (r : Result := .wrote) : Event := ⟨.trigger .idle, t, r⟩

def blur (t : Nat) (r : Result := .wrote) : Event := ⟨.trigger .blur, t, r⟩

def quit (t : Nat) (r : Result := .wrote) : Event := ⟨.trigger .quit, t, r⟩

def restore (t : Nat) (r : Result := .wrote) : Event := ⟨.trigger .beforeRestore, t, r⟩

def tick (t : Nat) (r : Result := .wrote) : Event := ⟨.tick, t, r⟩

def yes (e : Event) : Entry := ⟨e, true⟩

def no (e : Event) : Entry := ⟨e, false⟩

def logOf (now : Nat) (last : Option Nat) (es : List Event) : List Entry :=
  logWith .correct small (startWith .correct small now last) es

def writes (t : List Entry) : List Nat :=
  (t.filter fun x => x.taken && x.event.result == .wrote).map Entry.now

theorem parameters_are_five_and_thirty_minutes :
    ({} : Config).interval = 5 * 60 * 1000 ∧ ({} : Config).gap = 30 * 60 * 1000 := by
  decide

theorem cause_classes :
    [Cause.idle, .blur, .tabSwitch].all (!·.forced) = true ∧
    [Cause.quit, .windowClose, .beforeRestore, .beforeReplace, .manual].all (·.forced) = true := by
  decide

theorem typing_saved_every_ten_seconds_for_half_an_hour :
    writes (logWith .correct {} (start {} 0 none)
      ((List.range 180).flatMap fun i => [edit (10000 * i + 1), tick (10000 * i + 10000)])) =
        [310000, 620000, 930000, 1240000, 1550000] := by
  decide +kernel

theorem switching_tabs_after_every_edit_for_half_an_hour :
    writes (logWith .correct {} (start {} 0 (some 0))
      ((List.range 180).flatMap fun i => [edit (10000 * i + 1), blur (10000 * i + 10000)])) =
        [300000, 600000, 900000, 1200000, 1500000, 1800000] := by
  decide +kernel

theorem sat_spacing :
    LogOf .correct small [no (edit 0), yes (quit 1), no (edit 2), no (blur 3), yes (tick 11)] ∧
    (quit 1).result ≠ .unchanged ∧ (tick 11).kind.automatic = true ∧
    Steady [0, 1, 2, 3, 11] := by
  refine ⟨⟨0, none, [edit 0, quit 1, edit 2, blur 3, tick 11], by decide +kernel⟩, ?_⟩
  simp [Steady, quit, tick, Kind.automatic]

theorem sat_spacing_across_clock_steps :
    logOf 100 (some 95) [edit 100, quit 101, edit 102, blur 40, tick 48, tick 49] =
      [no (edit 100), yes (quit 101), no (edit 102), no (blur 40), no (tick 48), yes (tick 49)] ∧
    logOf 100 (some 95) [edit 100, quit 101, edit 102, blur 90000, edit 90001, blur 90002] =
      [no (edit 100), yes (quit 101), no (edit 102), yes (blur 90000), no (edit 90001),
        no (blur 90002)] := by
  decide +kernel

theorem unchanged_attempt_does_not_restart_interval :
    logOf 0 none [edit 0, blur 1 .unchanged, edit 2, blur 3] =
      [no (edit 0), yes (blur 1 .unchanged), no (edit 2), yes (blur 3)] := by
  decide +kernel

theorem sat_launch_spacing :
    logOf 7 (some 5) [edit 8, blur 9, tick 14, tick 15] =
      [no (edit 8), no (blur 9), no (tick 14), yes (tick 15)] ∧ Steady [5, 7, 8, 9, 14, 15] := by
  refine ⟨by decide +kernel, ?_⟩
  simp [Steady]

theorem launch_after_clock_went_back_waits_one_interval :
    logOf 7 (some 5000) [edit 8, tick 17, tick 18] =
      [no (edit 8), no (tick 17), yes (tick 18)] := by
  decide +kernel

theorem sat_unsaved :
    Unsaved [no (edit 0), yes (quit 1 .failed), no (blur 2)] ∧
    logOf 0 none [edit 0, quit 1 .failed, blur 2, quit 3] =
      [no (edit 0), yes (quit 1 .failed), no (blur 2), yes (quit 3)] ∧
    (quit 3).kind.isForced = true := by
  refine ⟨⟨[], no (edit 0), _, rfl, rfl, ?_⟩, by decide +kernel, rfl⟩
  simp [Uncaptured, no, yes, quit, Entry.result]

theorem clean_triggers_take_nothing :
    logOf 0 none [quit 1, blur 2, tick 500, restore 501, edit 502, restore 503, quit 504] =
      [no (quit 1), no (blur 2), no (tick 500), no (restore 501), no (edit 502),
        yes (restore 503), no (quit 504)] := by
  decide +kernel

theorem sat_change_bound :
    logOf 0 (some 0) [edit 1, edit 5, edit 9, tick 10, tick 11] =
      [no (edit 1), no (edit 5), no (edit 9), no (tick 10), yes (tick 11)] ∧
    small.interval ≤ travel (edit 1).now [5, 9, 10, 11] := by
  decide +kernel

theorem sat_step_cannot_block :
    logOf 100 none [edit 100, tick 50, tick 59, tick 60] =
      [no (edit 100), no (tick 50), no (tick 59), yes (tick 60)] ∧
    (tick 50).now + small.interval ≤ (tick 60).now ∧ Steady [50, 59, 60] := by
  refine ⟨by decide +kernel, by decide, ?_⟩
  simp [Steady]

theorem sat_failure_retried :
    logOf 0 none [edit 0, blur 1 .failed, tick 2, tick 10, tick 11] =
      [no (edit 0), yes (blur 1 .failed), no (tick 2), no (tick 10), yes (tick 11)] ∧
    small.interval ≤ travel (blur 1).now [2, 10, 11] := by
  decide +kernel

theorem sat_trigger_served :
    logOf 0 none [edit 0, quit 0, edit 4, blur 4 .unchanged, edit 5, idle 6, tick 9, tick 10] =
      [no (edit 0), yes (quit 0), no (edit 4), no (blur 4 .unchanged), no (edit 5), no (idle 6),
        no (tick 9), yes (tick 10)] ∧
    (idle 6).kind.notices = true ∧ (tick 10).kind ≠ .edit ∧
    small.interval ≤ travel (quit 0).now [4, 4, 5, 6, 9, 10] := by
  decide +kernel

theorem sat_tick_reasons :
    logOf 0 none [edit 0, tick 9, tick 10] = [no (edit 0), no (tick 9), yes (tick 10)] ∧
    logOf 0 (some 0) [edit 5, blur 6, tick 10] = [no (edit 5), no (blur 6), yes (tick 10)] := by
  decide +kernel

theorem young_change_after_a_quiet_hour_waits_for_a_trigger :
    logOf 0 (some 0) [tick 3600, edit 3601, tick 3602, idle 3603] =
      [no (tick 3600), no (edit 3601), no (tick 3602), yes (idle 3603)] := by
  decide +kernel

theorem sat_wake :
    wake small { dirty := true, wanted := true, waited := 4, age := 1, seen := 7, mark := 3 } = some 6 ∧
    wake small { dirty := true, wanted := false, waited := 4, age := 1, seen := 7, mark := 3 } = some 9 ∧
    wake small { waited := 4, seen := 7, mark := 3 } = none := by
  decide

def version (id time day : Nat) (restorePoint : Bool := false) : Version :=
  { id, time, day, restorePoint }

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
