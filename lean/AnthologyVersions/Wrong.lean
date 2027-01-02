import AnthologyVersions.Witnesses

namespace AnthologyVersions.Examples

open AnthologyVersions

theorem breaks {p : Policy} {r : Rule} [∀ c a pre y, Decidable (r c a pre y)] (a : Launch)
    (es : List Event)
    (h : decide (Always r small a (logWith p small (startWith p small a) es)) = false) :
    ¬ Keeps p r := fun k => absurd (k small a es) (of_decide_eq_false h)

theorem clean_state_snapshotted : ¬ Keeps { skipClean := false } OnlyUnsavedChanges :=
  breaks fresh [quit 1] (by decide +kernel)

theorem quit_waits_for_the_interval : ¬ Keeps { forcedAtOnce := false } ForcedAlways :=
  breaks recent [edit 1, quit 2] (by decide +kernel)

theorem no_minimum_interval_after_an_attempt : ¬ Keeps { holdsInterval := false } AutomaticSpacing :=
  breaks fresh [edit 0, blur 1, done 1, edit 2, blur 3] (by decide +kernel)

theorem no_minimum_interval_after_launch : ¬ Keeps { holdsInterval := false } LaunchSpacing :=
  breaks recent [edit 1, blur 2] (by decide +kernel)

theorem refused_trigger_forgotten : ¬ Keeps { remembers := false } NeedServedWhenDue :=
  breaks recent [edit 5, blur 6, tick 10] (by decide +kernel)

theorem trigger_remembered_while_clean : ¬ Keeps { remembersOnlyDirty := false } TickNeedsReason :=
  breaks fresh [blur 1, edit 2, tick 3] (by decide +kernel)

theorem trigger_during_flight_forgotten : ¬ Keeps { remembersInFlight := false } NeedServedWhenDue :=
  breaks fresh [edit 0, blur 0, edit 1, blur 2, done 3, tick 10] (by decide +kernel)

theorem tick_takes_any_change : ¬ Keeps { tickNeedsReason := false } TickNeedsReason :=
  breaks fresh [edit 2, tick 3] (by decide +kernel)

theorem no_ageing : ¬ Keeps { ages := false } NeedServedWhenDue :=
  breaks fresh [edit 0, tick 10] (by decide +kernel)

theorem age_restarted_by_each_edit : ¬ Keeps { ageFromFirstEdit := false } NeedServedWhenDue :=
  breaks fresh [edit 0, edit 5, tick 10] (by decide +kernel)

theorem failure_counts_as_saved : ¬ Keeps { keepsFailed := false } ForcedAlways :=
  breaks fresh [edit 0, blur 0, failed 1, quit 2] (by decide +kernel)

theorem failure_retried_at_once : ¬ Keeps { failureRestartsInterval := false } AutomaticSpacing :=
  breaks fresh [edit 0, blur 1, failed 2, blur 3] (by decide +kernel)

theorem unchanged_attempt_restarts_interval : ¬ Keeps { unchangedKeepsInterval := false } DueTriggerTakenAtOnce :=
  breaks fresh [edit 0, blur 1, same 2, edit 3, blur 4] (by decide +kernel)

theorem last_version_forgotten_at_launch : ¬ Keeps { atLaunch := .alwaysDue } LaunchSpacing :=
  breaks recent [edit 1, blur 2] (by decide +kernel)

theorem launch_waits_although_there_is_no_version : ¬ Keeps { atLaunch := .alwaysWaits } DueTriggerTakenAtOnce :=
  breaks fresh [edit 1, blur 2] (by decide +kernel)

theorem launch_waits_although_the_last_version_is_old : ¬ Keeps { atLaunch := .alwaysWaits } DueTriggerTakenAtOnce :=
  breaks ⟨100, some 20⟩ [edit 101, blur 102] (by decide +kernel)

theorem time_since_snapshot_blocks_after_a_step : ¬ Keeps { clock := .sinceSnapshot } NeedServedWhenDue :=
  breaks ⟨100, none⟩ [edit 100, tick 50, tick 60] (by decide +kernel)

theorem time_since_a_future_version_blocks_at_launch : ¬ Keeps { clock := .sinceSnapshot } DueTriggerTakenAtOnce :=
  breaks ⟨7, some 5000⟩ [edit 8, blur 17] (by decide +kernel)

theorem backward_step_counts_as_due : ¬ Keeps { clock := .backwardIsDue } AutomaticSpacing :=
  breaks ⟨100, none⟩ [edit 100, quit 100, done 100, edit 100, blur 99] (by decide +kernel)

theorem due_idle_left_for_later : ¬ Keeps { takesDueTrigger := false } DueTriggerTakenAtOnce :=
  breaks fresh [edit 1, idle 2] (by decide +kernel)

theorem due_blur_left_for_later : ¬ Keeps { takesDueTrigger := false } DueTriggerTakenAtOnce :=
  breaks fresh [edit 1, blur 2] (by decide +kernel)

theorem due_tab_left_for_later : ¬ Keeps { takesDueTrigger := false } DueTriggerTakenAtOnce :=
  breaks fresh [edit 1, tab 2] (by decide +kernel)

theorem edit_takes_until_the_first_attempt : ¬ Keeps { editsNeverTake := false } EditsNeverTake :=
  breaks fresh [edit 1] (by decide +kernel)

theorem two_in_flight : ¬ Keeps { oneAtATime := false } OneAtATime :=
  breaks fresh [edit 0, quit 0, edit 1, quit 1] (by decide +kernel)

theorem edits_during_flight_cleared_at_the_end : ¬ Keeps { keepsEditsInFlight := false } ForcedAlways :=
  breaks fresh [edit 0, blur 0, edit 1, done 2, quit 3] (by decide +kernel)

theorem forced_trigger_during_flight_dropped : ¬ Keeps { servesForcedAfterFlight := false } ForcedServedAfterFlight :=
  breaks fresh [edit 0, blur 0, edit 1, quit 1, done 2] (by decide +kernel)

theorem restore_during_flight_dropped : ¬ Keeps { servesForcedAfterFlight := false } RestoreAlwaysRecorded :=
  breaks fresh [edit 0, blur 0, restore 1, done 2] (by decide +kernel)

theorem restore_skipped_when_clean : ¬ Keeps { restoresWhenClean := false } RestoreAlwaysRecorded :=
  breaks fresh [restore 1] (by decide +kernel)

theorem restore_skipped_on_an_unchanged_tree : ¬ Keeps { restoreWritesSameTree := false } RestoreAlwaysRecorded :=
  breaks fresh [restore 1, same 2] (by decide +kernel)

theorem restore_version_not_marked : ¬ Keeps { marksRestorePoint := false } RestoreAlwaysRecorded :=
  breaks fresh [restore 1] (by decide +kernel)

theorem other_versions_marked_as_restore_points : ¬ Keeps { marksOnlyRestores := false } OnlyRestoresMark :=
  breaks fresh [edit 1, quit 2] (by decide +kernel)

theorem unchanged_tree_recorded : ¬ Keeps { skipsSameTree := false } VersionsRecorded :=
  breaks fresh [edit 1, quit 2, same 3] (by decide +kernel)

theorem restore_proceeds_after_a_failure : ¬ Keeps { restoreNeedsVersion := false } RestoreNeedsVersion :=
  breaks fresh [restore 1, failed 2] (by decide +kernel)

theorem no_minimum_interval_breaks_steady_spacing : ¬ SteadySpacing { holdsInterval := false } := by
  intro h
  have := h small fresh [edit 0, blur 1, done 1, edit 2, blur 3] [⟨edit 0, none, none, false⟩] ⟨blur 1, some .changes, none, false⟩ [⟨done 1, none, some .changes, false⟩, ⟨edit 2, none, none, false⟩] ⟨blur 3, some .changes, none, false⟩ [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem no_ageing_breaks_change_bound : ¬ ChangeBound { ages := false } := by
  intro h
  have := h small fresh [edit 0, tick 10] [] ⟨edit 0, none, none, false⟩ [] ⟨tick 10, none, none, false⟩ [] (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem age_restarted_by_each_edit_breaks_change_bound : ¬ ChangeBound { ageFromFirstEdit := false } := by
  intro h
  have := h small fresh [edit 0, edit 5, tick 10] [] ⟨edit 0, none, none, false⟩ [⟨edit 5, none, none, false⟩] ⟨tick 10, none, none, false⟩ [] (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem time_since_snapshot_breaks_step_cannot_block : ¬ StepCannotBlock { clock := .sinceSnapshot } := by
  intro h
  have := h small ⟨100, none⟩ [edit 100, tick 50, tick 60] [] ⟨edit 100, none, none, false⟩ [] ⟨tick 50, none, none, false⟩ [] ⟨tick 60, none, none, false⟩ [] (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem refused_trigger_forgotten_breaks_trigger_served : ¬ TriggerServed { remembers := false } := by
  intro h
  have := h small recent [edit 5, blur 6, tick 10] [] ⟨edit 5, none, none, false⟩ [] ⟨blur 6, none, none, false⟩ [] ⟨tick 10, none, none, false⟩ [] (by decide +kernel) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem failure_counts_as_saved_breaks_failure_retried : ¬ FailureRetried { keepsFailed := false } := by
  intro h
  have := h small fresh [edit 0, blur 0, failed 1, tick 10] [⟨edit 0, none, none, false⟩] ⟨blur 0, some .changes, none, false⟩ [⟨failed 1, none, none, false⟩] ⟨tick 10, none, none, false⟩ [] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem edits_cleared_at_the_end_breaks_edit_during_flight_kept : ¬ EditDuringFlightKept { keepsEditsInFlight := false } := by
  intro h
  have := h small fresh [edit 0, blur 0, edit 1, done 2, quit 3] [⟨edit 0, none, none, false⟩] ⟨blur 0, some .changes, none, false⟩ [] ⟨edit 1, none, none, false⟩ [] ⟨done 2, none, some .changes, false⟩ [] ⟨quit 3, none, none, false⟩ [] (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide) rfl
  revert this
  decide +kernel

theorem failure_counts_as_saved_breaks_failed_flight_keeps_old_edits : ¬ FailedFlightKeepsOldEdits { keepsFailed := false } := by
  intro h
  have := h small fresh [edit 0, blur 0, failed 1, quit 2] [⟨edit 0, none, none, false⟩] ⟨blur 0, some .changes, none, false⟩ [] ⟨failed 1, none, none, false⟩ [] ⟨quit 2, none, none, false⟩ [] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) rfl rfl
  revert this
  decide +kernel

theorem restore_version_folded : ¬ RestoreVersionsShown { splitsAtRestorePoint := false } := by
  intro h
  have := h small fresh [restore 1, same 2, edit 3, quit 4, done 5] (fun i => i) (fun _ => 0) 1
    (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wake_ignores_elapsed_time : ¬ WakeExact { wakeSubtractsElapsed := false } := by
  intro h
  have := h small { dirty := true, wanted := true, waited := 5, seen := 0 } rfl
  simp only [wakeWith, small] at this
  have := (this 5).1 (by decide +kernel)
  revert this
  decide

theorem state_kept_per_window_breaks_spacing_and_one_at_a_time :
    let split := perWindowLog small (start small fresh) (start small fresh)
    ¬ Always AutomaticSpacing small fresh
      (split [(true, edit 0), (true, blur 0), (true, done 0), (false, edit 1), (false, blur 1)]) ∧
    ¬ Always OneAtATime small fresh
      (split [(true, edit 0), (true, blur 0), (false, edit 1), (false, blur 1)]) := by
  decide +kernel

theorem missing_baseline_taken_for_the_beginning :
    ¬ BaselineNeverGuessed { knowsMoreHistory := false } := by
  intro h
  have := (h small [version 1 40 0] [version 0 0 0] [] [version 1 40 0] .beginning []
    (by decide +kernel)).1.1 rfl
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
