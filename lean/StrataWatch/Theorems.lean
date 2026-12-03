import StrataWatch.Spec

namespace StrataWatch

theorem table_sound_touched : TableSoundTouched normalise := sorry
theorem table_sound_reported : TableSoundReported normalise := sorry
theorem shadow_stays_well_formed : ShadowStaysWellFormed normalise := sorry
theorem rescan_complete : RescanComplete normalise := sorry
theorem rename_emitted : RenameEmitted normalise := sorry
theorem swap_emitted : SwapEmitted normalise := sorry
theorem no_rename_from_live_link : NoRenameFromLiveLink normalise := sorry
theorem hard_link_is_created : HardLinkIsCreated normalise := sorry
theorem replace_is_change : ReplaceIsChange normalise := sorry
theorem net_effect : NetEffect normalise := sorry
theorem same_path_replace_is_changed : SamePathReplaceIsChanged normalise := sorry
theorem folder_expansion : FolderExpansion normalise := sorry
theorem quiescent : Quiescent normalise := sorry
theorem own_write_silent : OwnWriteSilent normalise := sorry
theorem own_write_then_external : OwnWriteThenExternal normalise := sorry
theorem events_replay : EventsReplay normalise := sorry
theorem split_rename_located : SplitRenameLocated normalise := sorry
theorem vanished_without_locate_is_removed : VanishedWithoutLocateIsRemoved normalise := sorry

end StrataWatch
