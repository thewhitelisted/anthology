import AnthologyLinks.Undo
import AnthologyLinks.Folder
import AnthologyLinks.Text

namespace AnthologyLinks

theorem any_spelling_names_the_file : AnySpellingNamesTheFile locate := spelling_names_file
theorem folders_are_walked : FoldersAreWalked locate := walked_folders
theorem outside_targets_are_named : OutsideTargetsAreNamed locate := outside_targets
theorem escapes_are_transparent : EscapesAreTransparent locate := escapes_transparent
theorem every_other_target_is_a_path : EveryOtherTargetIsAPath locate := other_targets_are_paths
theorem never_leaves_vault : NeverLeavesVault resolve := never_escapes_vault
theorem non_files_never_resolve : NonFilesNeverResolve resolve := non_files_unresolved
theorem resolves_to_best_match : ResolvesToBestMatch resolve := resolves_best
theorem discovery_order_irrelevant : DiscoveryOrderIrrelevant resolve := resolve_ignores_order
theorem narrower_set_agrees : NarrowerSetAgrees resolve := narrower_agrees
theorem written_target_names_location : WrittenTargetNamesLocation writeTarget := written_names_location
theorem written_target_resolves : WrittenTargetResolves writeTarget := written_resolves
theorem written_target_reads_back : WrittenTargetReadsBack writeTarget := written_reads_back
theorem written_target_is_shortest : WrittenTargetIsShortest writeTarget := written_is_shortest
theorem moves_apply_as_a_set : MovesApplyAsASet moveAll := applies_moves_as_a_set
theorem follows_the_file : FollowsTheFile Change.follow := follows_file
theorem carried_by_deepest_renamed_folder : CarriedByDeepestRenamedFolder carry := carries_by_deepest_folder
theorem folder_rename_moves_every_file : FolderRenameMovesEveryFile renameFolder := folder_moves_files
theorem rename_keeps_target : RenameKeepsTarget rewriteDest := keeps_target
theorem moved_note_keeps_vacant_location : MovedNoteKeepsVacantLocation rewriteDest := keeps_vacant_location
theorem unmoved_note_leaves_vacant_links : UnmovedNoteLeavesVacantLinks rewriteDest := leaves_vacant_links
theorem non_files_untouched : NonFilesUntouched rewriteDest := non_files_kept
theorem dangling_captured_only_by_arrival : DanglingCapturedOnlyByArrival rewriteDest := captured_only_by_arrival
theorem edited_only_when_needed : EditedOnlyWhenNeeded rewriteDest := edited_when_needed
theorem edited_link_is_canonical : EditedLinkIsCanonical rewriteDest := edited_is_canonical
theorem fragment_kept : FragmentKept rewriteDest := keeps_fragment
theorem rewritten_destination_reads_back : RewrittenDestinationReadsBack rewriteDest := destination_reads_back
theorem unaffected_untouched : UnaffectedUntouched rewriteDest := unaffected_kept
theorem only_destinations_change : OnlyDestinationsChange plan := only_destinations
theorem rewritten_links_read_back : RewrittenLinksReadBack plan := links_read_back
theorem rewritten_text_is_utf8 : RewrittenTextIsUtf8 plan := text_stays_utf8
theorem outcome_is_justified : OutcomeIsJustified plan := outcome_justified
theorem whole_vault_after_rename : WholeVaultAfterRename rewriteVault := vault_after_rename
theorem records_redirected_links : RecordsRedirectedLinks rewriteVault := redirected_links_recorded
theorem notes_stay_distinct : NotesStayDistinct rewriteVault := notes_distinct
theorem no_link_silently_broken : NoLinkSilentlyBroken rewriteVault := no_silent_break
theorem move_order_irrelevant : MoveOrderIrrelevant plan := move_order
theorem scan_order_irrelevant : ScanOrderIrrelevant plan := scan_order
theorem hidden_note_returns_untouched : HiddenNoteReturnsUntouched plan := hidden_note_returns
theorem reverse_rename_restores_bytes : ReverseRenameRestoresBytes plan := reverse_restores
theorem reverse_file_rename_restores_bytes : ReverseFileRenameRestoresBytes plan := reverse_file_restores
theorem reverse_folder_rename_restores_bytes : ReverseFolderRenameRestoresBytes plan := reverse_folder_restores
theorem reverse_rename_keeps_targets : ReverseRenameKeepsTargets plan := reverse_keeps_targets
theorem every_file_returns : EveryFileReturns undoPath := files_return
theorem undo_never_overwrites : UndoNeverOverwrites undo := never_overwrites
theorem undo_inverts_only_own_edits : UndoInvertsOnlyOwnEdits undo := inverts_only_own_edits
theorem undo_reports_broken_notes : UndoReportsBrokenNotes undo := reports_broken_notes
theorem no_link_silently_broken_by_undo : NoLinkSilentlyBrokenByUndo undo := no_silent_break_by_undo
theorem undo_restores_the_vault : UndoRestoresTheVault undo := undo_restores
theorem backlinks_are_links_between_notes : BacklinksAreLinksBetweenNotes backlinks := backlinks_between_notes

end AnthologyLinks
