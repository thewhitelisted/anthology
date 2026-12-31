import AnthologyVersions.Witnesses

namespace AnthologyVersions.Examples

open AnthologyVersions

theorem snapshots_the_clean_state : ¬ OnlyUnsavedChanges { skipClean := false } := by
  intro h
  obtain ⟨a, x, m, e, -⟩ := h small _ [] (yes (quit 5)) [] ⟨0, none, [quit 5], rfl⟩
    (by decide +kernel) rfl
  simp at e

theorem quit_waits_for_the_interval : ¬ ForcedAlways { forcedAtOnce := false } := by
  intro h
  have := h small _ [no (edit 1)] (no (quit 2)) [] ⟨0, some 0, [edit 1, quit 2], rfl⟩
    (by decide +kernel) rfl ⟨[], _, [], rfl, rfl, by simp [Uncaptured]⟩
  exact absurd this (by decide)

theorem no_minimum_interval_breaks_automatic_spacing : ¬ AutomaticSpacing { holdsInterval := false } := by
  intro h
  have := h small _ [no (edit 0)] (yes (blur 1)) [no (edit 2)] (yes (blur 3)) [] ⟨0, none, [edit 0, blur 1, edit 2, blur 3], rfl⟩
    (by decide +kernel) rfl (by decide) rfl rfl
  revert this
  decide +kernel

theorem failure_retried_at_once_breaks_automatic_spacing : ¬ AutomaticSpacing { failureRestartsInterval := false } := by
  intro h
  have := h small _ [no (edit 0)] (yes (blur 1 .failed)) [] (yes (blur 2)) [] ⟨0, none, [edit 0, blur 1 .failed, blur 2], rfl⟩
    (by decide +kernel) rfl (by decide) rfl rfl
  revert this
  decide +kernel

theorem no_minimum_interval_breaks_steady_spacing : ¬ SteadySpacing { holdsInterval := false } := by
  intro h
  have := h small _ [no (edit 0)] (yes (blur 1)) [no (edit 2)] (yes (blur 3)) [] ⟨0, none, [edit 0, blur 1, edit 2, blur 3], rfl⟩
    (by decide +kernel) (by simp [Steady, readings, logWith, Entry.now, edit, blur]) rfl (by decide) rfl rfl
  revert this
  decide +kernel

theorem failure_retried_at_once_breaks_steady_spacing : ¬ SteadySpacing { failureRestartsInterval := false } := by
  intro h
  have := h small _ [no (edit 0)] (yes (blur 1 .failed)) [] (yes (blur 2)) [] ⟨0, none, [edit 0, blur 1 .failed, blur 2], rfl⟩
    (by decide +kernel) (by simp [Steady, readings, logWith, Entry.now, edit, blur]) rfl (by decide) rfl rfl
  revert this
  decide +kernel

theorem backward_step_counts_as_due_breaks_automatic_spacing : ¬ AutomaticSpacing { clock := .backwardIsDue } := by
  intro h
  have := h small _ [no (edit 100)] (yes (quit 100)) [no (edit 100)] (yes (blur 99)) [] ⟨100, none, [edit 100, quit 100, edit 100, blur 99], rfl⟩
    (by decide +kernel) rfl (by decide) rfl rfl
  revert this
  decide +kernel

theorem no_minimum_interval_breaks_launch_spacing : ¬ LaunchSpacing { holdsInterval := false } := by
  intro h
  have := h small 1 0 [edit 1, blur 2] [no (edit 1)] (yes (blur 2)) [] (by decide +kernel)
    (by simp [Steady, readings, Entry.now, no, yes, edit, blur]) rfl rfl
  revert this
  decide +kernel

theorem last_version_forgotten_at_launch : ¬ LaunchSpacing { readsLastVersion := false } := by
  intro h
  have := h small 1 0 [edit 1, blur 2] [no (edit 1)] (yes (blur 2)) [] (by decide +kernel)
    (by simp [Steady, readings, Entry.now, no, yes, edit, blur]) rfl rfl
  revert this
  decide +kernel

theorem no_ageing_breaks_change_bound : ¬ ChangeBound { ages := false } := by
  intro h
  have := h small _ [] (no (edit 0)) [no (tick 0)] (no (tick 10)) [] ⟨0, none, [edit 0, tick 0, tick 10], rfl⟩
    (by decide +kernel) rfl (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem age_restarted_by_each_edit_breaks_change_bound : ¬ ChangeBound { ageFromFirstEdit := false } := by
  intro h
  have := h small _ [] (no (edit 0)) [no (edit 5)] (no (tick 10)) [] ⟨0, none, [edit 0, edit 5, tick 10], rfl⟩
    (by decide +kernel) rfl (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem no_ageing_breaks_step_cannot_block : ¬ StepCannotBlock { ages := false } := by
  intro h
  have := h small _ [] (no (edit 0)) [] (no (tick 0)) [] (no (tick 10)) [] ⟨0, none, [edit 0, tick 0, tick 10], rfl⟩
    (by decide +kernel) rfl (by decide) (by simp [Steady, readings, Entry.now, no, tick]) (by decide)
  revert this
  decide +kernel

theorem age_restarted_by_each_edit_breaks_step_cannot_block : ¬ StepCannotBlock { ageFromFirstEdit := false } := by
  intro h
  have := h small _ [] (no (edit 0)) [] (no (tick 0)) [no (edit 5)] (no (tick 10)) [] ⟨0, none, [edit 0, tick 0, edit 5, tick 10], rfl⟩
    (by decide +kernel) rfl (by decide) (by simp [Steady, readings, Entry.now, no, tick, edit]) (by decide)
  revert this
  decide +kernel

theorem time_since_snapshot_breaks_change_bound : ¬ ChangeBound { clock := .sinceSnapshot } := by
  intro h
  have := h small _ [] (no (edit 100)) [no (tick 50)] (no (tick 60)) [] ⟨100, none, [edit 100, tick 50, tick 60], rfl⟩
    (by decide +kernel) rfl (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem time_since_snapshot_breaks_step_cannot_block : ¬ StepCannotBlock { clock := .sinceSnapshot } := by
  intro h
  have := h small _ [] (no (edit 100)) [] (no (tick 50)) [] (no (tick 60)) [] ⟨100, none, [edit 100, tick 50, tick 60], rfl⟩
    (by decide +kernel) rfl (by decide) (by simp [Steady, readings, Entry.now, no, tick]) (by decide)
  revert this
  decide +kernel

theorem failure_counts_as_captured : ¬ FailureRetried { keepsFailed := false } := by
  intro h
  have := h small _ [no (edit 0)] (yes (quit 0 .failed)) [] (no (tick 10)) [] ⟨0, none, [edit 0, quit 0 .failed, tick 10], rfl⟩
    (by decide +kernel) rfl rfl (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem refused_trigger_is_forgotten : ¬ TriggerServed { remembers := false } := by
  intro h
  have := h small _ [no (edit 0)] (yes (quit 0)) [] (no (edit 5)) [] (no (blur 6)) [] (no (tick 10)) [] ⟨0, none, [edit 0, quit 0, edit 5, blur 6, tick 10], rfl⟩
    (by decide +kernel) rfl (by decide) (by simp) rfl rfl (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem trigger_remembered_while_clean : ¬ TickNeedsReason { remembersOnlyDirty := false } := by
  intro h
  obtain ⟨a, x, m, e, hx, -, hr⟩ := h small _ [no (blur 1), no (edit 2)] (yes (tick 3)) []
    ⟨0, none, [blur 1, edit 2, tick 3], rfl⟩ (by decide +kernel) rfl rfl
  match a, e with
  | [], e =>
    simp at e
    simp [← e.1, no, blur, Entry.kind] at hx
  | [_], e =>
    simp at e
    obtain ⟨-, rfl, rfl⟩ := e
    revert hr
    decide +kernel
  | _ :: _ :: _, e => simp at e

theorem tick_takes_any_change : ¬ TickNeedsReason { tickNeedsReason := false } := by
  intro h
  obtain ⟨a, x, m, e, hx, -, hr⟩ := h small _ [no (edit 2)] (yes (tick 3)) []
    ⟨0, none, [edit 2, tick 3], rfl⟩ (by decide +kernel) rfl rfl
  match a, e with
  | [], e =>
    simp at e
    obtain ⟨rfl, rfl⟩ := e
    revert hr
    decide +kernel
  | _ :: _, e => simp at e

theorem wake_ignores_elapsed_time : ¬ WakeExact { wakeSubtractsElapsed := false } := by
  intro h
  have := h small { dirty := true, wanted := true, waited := 5, seen := 0, mark := 0 }
  simp only [wakeWith, small] at this
  have := (this 5 .wrote).1 (by decide +kernel)
  revert this
  decide

def three : List Version := [version 2 60 0, version 1 40 0, version 0 20 0]

def four : List Version := version 3 80 0 :: three

theorem middle_versions_dropped_breaks_nothing_lost : ¬ NothingLost { keepsAllVersions := false } := by
  intro h
  have := (h small three).1
  revert this
  decide +kernel

theorem middle_versions_dropped_breaks_only_newest_changes :
    ¬ OnlyNewestChanges { keepsAllVersions := false } := by
  intro h
  rcases h small (version 2 60 0) [version 1 40 0, version 0 20 0] with h | ⟨s, rest, h1, h2⟩
  · revert h
    decide +kernel
  · have e : sessionsWith { keepsAllVersions := false } small [version 1 40 0, version 0 20 0] =
        [⟨[version 1 40 0], none⟩] := by decide +kernel
    rw [e] at h1
    simp at h1
    obtain ⟨rfl, rfl⟩ := h1
    revert h2
    decide +kernel

theorem gap_ignored_breaks_sessions_hold_together :
    ¬ SessionsHoldTogether { splitsOnGap := false } := by
  intro h
  have := h small [version 1 100 0, version 0 0 0] _ (List.mem_cons_self ..) [] (version 1 100 0)
    (version 0 0 0) [] (by decide +kernel)
  revert this
  decide

theorem day_ignored_breaks_sessions_hold_together :
    ¬ SessionsHoldTogether { splitsOnDay := false } := by
  intro h
  have := h small [version 1 10 1, version 0 0 0] _ (List.mem_cons_self ..) [] (version 1 10 1)
    (version 0 0 0) [] (by decide +kernel)
  revert this
  decide

theorem day_ignored_breaks_one_day : ¬ OneDay { splitsOnDay := false } := by
  intro h
  have := h small [version 1 10 1, version 0 0 0]
    ⟨[version 1 10 1, version 0 0 0], none⟩ (by decide +kernel) (version 1 10 1) (by decide)
    (version 0 0 0) (by decide)
  revert this
  decide

theorem restore_point_folded_breaks_restore_points_shown :
    ¬ RestorePointsShown { splitsAtRestorePoint := false } := by
  intro h
  have := h small [version 1 10 0, version 0 0 0 true] (version 0 0 0 true) (by decide) rfl
  revert this
  decide +kernel

theorem restore_point_splits_below_breaks_restore_points_shown :
    ¬ RestorePointsShown { restorePointAtTop := false } := by
  intro h
  have := h small [version 1 10 0, version 0 0 0 true] (version 0 0 0 true) (by decide) rfl
  revert this
  decide +kernel

theorem restore_point_splits_below_breaks_marking_newest :
    ¬ MarkingNewestKeepsSessions { restorePointAtTop := false } := by
  intro h
  obtain ⟨below, baseline, rest, h1, h2⟩ := h small (version 1 10 0) [version 0 0 0]
  have e1 : sessionsWith { restorePointAtTop := false } small [version 1 10 0, version 0 0 0] =
      [⟨[version 1 10 0, version 0 0 0], none⟩] := by decide +kernel
  have e2 : sessionsWith { restorePointAtTop := false } small
      [{ version 1 10 0 with restorePoint := true }, version 0 0 0] =
      [⟨[version 1 10 0 true], some (version 0 0 0)⟩, ⟨[version 0 0 0], none⟩] := by decide +kernel
  rw [e1] at h1
  rw [e2] at h2
  simp at h1 h2
  exact absurd (h2.2.trans h1.2) (by simp)

theorem gap_from_oldest_breaks_sessions_are_maximal : ¬ SessionsAreMaximal { gapFromOldest := true } := by
  intro h
  exact h small three [] [version 2 60 0] [version 1 40 0, version 0 20 0] [] (version 2 60 0)
    (version 1 40 0) (by decide +kernel) rfl rfl (by decide)

theorem gap_from_oldest_breaks_only_grouping : ¬ OnlyGrouping { gapFromOldest := true } := by
  intro h
  have e : [three] = (sessionsWith .correct small three).map Session.versions := by decide +kernel
  have := h small three [three] (by decide) (by decide)
    (e ▸ sessions_hold_together small three) (e ▸ sessions_are_maximal small three)
  revert this
  decide +kernel

theorem gap_from_oldest_breaks_older_page : ¬ OlderPageKeepsSessions { gapFromOldest := true } := by
  intro h
  have := h small (four.take 3) (four.drop 3)
  revert this
  decide +kernel

theorem baseline_inside_the_session : ¬ BaselineIsVersionBefore { baselineIsOldestShown := true } := by
  intro h
  have := h small [version 1 100 0, version 0 0 0] [] ⟨[version 1 100 0], some (version 1 100 0)⟩
    [⟨[version 0 0 0], some (version 0 0 0)⟩] (by decide +kernel)
  revert this
  decide +kernel

end AnthologyVersions.Examples
