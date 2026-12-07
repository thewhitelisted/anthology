import StrataLinks.Spec

set_option warn.sorry false

namespace StrataLinks

theorem any_spelling_names_the_file : AnySpellingNamesTheFile locate := sorry
theorem folders_are_walked : FoldersAreWalked locate := sorry
theorem outside_targets_are_named : OutsideTargetsAreNamed locate := sorry
theorem escapes_are_transparent : EscapesAreTransparent locate := sorry
theorem every_other_target_is_a_path : EveryOtherTargetIsAPath locate := sorry
theorem never_leaves_vault : NeverLeavesVault resolve := sorry
theorem non_files_never_resolve : NonFilesNeverResolve resolve := sorry
theorem resolves_to_best_match : ResolvesToBestMatch resolve := sorry
theorem discovery_order_irrelevant : DiscoveryOrderIrrelevant resolve := sorry
theorem narrower_set_agrees : NarrowerSetAgrees resolve := sorry
theorem written_target_names_location : WrittenTargetNamesLocation writeTarget := sorry
theorem written_target_resolves : WrittenTargetResolves writeTarget := sorry
theorem written_target_reads_back : WrittenTargetReadsBack writeTarget := sorry
theorem written_target_is_shortest : WrittenTargetIsShortest writeTarget := sorry
theorem moves_apply_as_a_set : MovesApplyAsASet moveAll := sorry
theorem follows_the_file : FollowsTheFile Change.follow := sorry
theorem carried_by_deepest_renamed_folder : CarriedByDeepestRenamedFolder carry := sorry
theorem folder_rename_moves_every_file : FolderRenameMovesEveryFile renameFolder := sorry
theorem rename_keeps_target : RenameKeepsTarget rewriteDest := sorry
theorem moved_note_keeps_vacant_location : MovedNoteKeepsVacantLocation rewriteDest := sorry
theorem unmoved_note_leaves_vacant_links : UnmovedNoteLeavesVacantLinks rewriteDest := sorry
theorem non_files_untouched : NonFilesUntouched rewriteDest := sorry
theorem dangling_captured_only_by_arrival : DanglingCapturedOnlyByArrival rewriteDest := sorry
theorem edited_only_when_needed : EditedOnlyWhenNeeded rewriteDest := sorry
theorem edited_link_is_canonical : EditedLinkIsCanonical rewriteDest := sorry
theorem fragment_kept : FragmentKept rewriteDest := sorry
theorem rewritten_destination_reads_back : RewrittenDestinationReadsBack rewriteDest := sorry
theorem unaffected_untouched : UnaffectedUntouched rewriteDest := sorry
theorem only_destinations_change : OnlyDestinationsChange plan := sorry
theorem rewritten_links_read_back : RewrittenLinksReadBack plan := sorry
theorem outcome_is_justified : OutcomeIsJustified plan := sorry
theorem whole_vault_after_rename : WholeVaultAfterRename rewriteVault := sorry
theorem records_redirected_links : RecordsRedirectedLinks rewriteVault := sorry
theorem notes_stay_distinct : NotesStayDistinct rewriteVault := sorry
theorem no_link_silently_broken : NoLinkSilentlyBroken rewriteVault := sorry
theorem move_order_irrelevant : MoveOrderIrrelevant plan := sorry
theorem scan_order_irrelevant : ScanOrderIrrelevant plan := sorry
theorem hidden_note_returns_untouched : HiddenNoteReturnsUntouched plan := sorry
theorem reverse_rename_restores_bytes : ReverseRenameRestoresBytes plan := sorry
theorem reverse_file_rename_restores_bytes : ReverseFileRenameRestoresBytes plan := sorry
theorem reverse_folder_rename_restores_bytes : ReverseFolderRenameRestoresBytes plan := sorry
theorem reverse_rename_keeps_targets : ReverseRenameKeepsTargets plan := sorry
theorem every_file_returns : EveryFileReturns undoPath := sorry
theorem undo_never_overwrites : UndoNeverOverwrites undo := sorry
theorem undo_inverts_only_own_edits : UndoInvertsOnlyOwnEdits undo := sorry
theorem undo_reports_broken_notes : UndoReportsBrokenNotes undo := sorry
theorem no_link_silently_broken_by_undo : NoLinkSilentlyBrokenByUndo undo := sorry
theorem undo_restores_the_vault : UndoRestoresTheVault undo := sorry
theorem backlinks_are_links_between_notes : BacklinksAreLinksBetweenNotes backlinks := sorry

end StrataLinks
