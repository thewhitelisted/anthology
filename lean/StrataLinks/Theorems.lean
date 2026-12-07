import StrataLinks.Spec

set_option warn.sorry false

namespace StrataLinks

theorem any_spelling_names_the_file : AnySpellingNamesTheFile locate := sorry
theorem dot_segments : DotSegments locate := sorry
theorem never_leaves_vault : NeverLeavesVault resolve := sorry
theorem non_files_never_resolve : NonFilesNeverResolve resolve := sorry
theorem resolves_to_best_match : ResolvesToBestMatch resolve := sorry
theorem discovery_order_irrelevant : DiscoveryOrderIrrelevant resolve := sorry
theorem written_target_resolves : WrittenTargetResolves writeTarget := sorry
theorem written_target_reads_back : WrittenTargetReadsBack writeTarget := sorry
theorem moves_apply_as_a_set : MovesApplyAsASet moveAll := sorry
theorem folder_rename_moves_every_file : FolderRenameMovesEveryFile folderMoves := sorry
theorem rename_keeps_target : RenameKeepsTarget rewriteDest := sorry
theorem edited_only_when_needed : EditedOnlyWhenNeeded rewriteDest := sorry
theorem edited_link_is_canonical : EditedLinkIsCanonical rewriteDest := sorry
theorem fragment_kept : FragmentKept rewriteDest := sorry
theorem rewritten_destination_reads_back : RewrittenDestinationReadsBack rewriteDest := sorry
theorem dangling_untouched : DanglingUntouched rewriteDest := sorry
theorem lost_target_untouched : LostTargetUntouched rewriteDest := sorry
theorem dangling_captured_only_by_arrival : DanglingCapturedOnlyByArrival rewriteDest := sorry
theorem unaffected_untouched : UnaffectedUntouched rewriteDest := sorry
theorem only_destinations_change : OnlyDestinationsChange rewriteFile := sorry
theorem file_rename_keeps_targets : FileRenameKeepsTargets rewriteFile := sorry
theorem move_order_irrelevant : MoveOrderIrrelevant rewriteFile := sorry
theorem reverse_rename_restores_bytes : ReverseRenameRestoresBytes rewriteFile := sorry
theorem reverse_rename_keeps_targets : ReverseRenameKeepsTargets rewriteFile := sorry
theorem backlinks_are_links_to_file : BacklinksAreLinksToFile backlinks := sorry

end StrataLinks
