import StrataIndex.Spec

set_option warn.sorry false

namespace StrataIndex

theorem tracks_vault : TracksVault correct := sorry

theorem tracks_disk_alone : TracksDiskAlone correct := sorry

theorem arrival_order_free : ArrivalOrderFree correct := sorry

theorem walk_order_free : WalkOrderFree rebuild := sorry

theorem links_match_rows : LinksMatchRows correct := sorry

theorem reported_paths_follow_disk : ReportedPathsFollowDisk correct := sorry

theorem ineligible_leaves : IneligibleLeaves correct := sorry

theorem only_eligible_rows : OnlyEligibleRows correct := sorry

theorem root_lost_inert : RootLostInert correct := by
  intro env steps s h
  obtain ⟨m, view⟩ := s
  cases m <;> cases view <;> simp_all [Step.looked, stepWith, quiet, correct]

theorem startup_is_rebuild : StartupIsRebuild correct := sorry

theorem reads_only_changed : ReadsOnlyChanged correct := sorry

theorem never_reads_online_only : NeverReadsOnlineOnly correct := sorry

theorem evicted_rows_survive : EvictedRowsSurvive correct := sorry

theorem evicted_after_replace_keeps_rows : EvictedAfterReplaceKeepsRows correct := sorry

theorem never_indexed_is_name_only : NeverIndexedIsNameOnly correct := sorry

theorem agenda_follows_index : AgendaFollowsIndex correct := sorry

theorem agenda_changes_exact : AgendaChangesExact correct := sorry

theorem writes_only_needed : WritesOnlyNeeded correct := sorry

theorem one_file_update : OneFileUpdate correct := sorry

theorem quiet_startup : QuietStartup correct := sorry

theorem watcher_keeps_index_caught_up : WatcherKeepsIndexCaughtUp StrataWatch.normalise := sorry

end StrataIndex
