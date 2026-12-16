import AnthologyAgenda.Shared
import AnthologyIndex.WrongFacts
import AnthologyIndex.Theorems

namespace AnthologyIndex

def sharedDefinitions : List SharedDefinitions.Row := [
  ⟨[`AnthologyWatch.find], `AnthologyIndex.find_finds_the_first,
    [`AnthologyIndex.Examples.wrong_table_takes_the_last_entry], []⟩,
  ⟨[`AnthologyWatch.keys], `AnthologyIndex.keys_lists_each_path,
    [`AnthologyIndex.Examples.wrong_keys_skip_repeats], []⟩,
  ⟨[`AnthologyWatch.dedup], `AnthologyIndex.dedup_keeps_last_copies,
    [`AnthologyIndex.Examples.wrong_dedup_keeps_first_copies], []⟩,
  ⟨[`AnthologyWatch.inoAt], `AnthologyIndex.inoAt_reads_the_inode,
    [`AnthologyIndex.Examples.wrong_inode_of_files_only], []⟩,
  ⟨[`AnthologyWatch.ignored], `AnthologyIndex.ignored_is_inside_name_zero,
    [`AnthologyIndex.Examples.wrong_git_only_at_the_top], [`AnthologyWatch.gitName]⟩,
  ⟨[`AnthologyWatch.wanted], `AnthologyIndex.wanted_is_outside_git,
    [`AnthologyIndex.Examples.wrong_vault_folder_is_wanted], []⟩,
  ⟨[`AnthologyWatch.preSubject, `AnthologyWatch.postSubject], `AnthologyIndex.subjects_name_old_and_new,
    [`AnthologyIndex.Examples.wrong_rename_names_only_its_new_path,
      `AnthologyIndex.Examples.wrong_created_is_not_named], []⟩,
  ⟨[`AnthologyIndex.lookup], `AnthologyIndex.lookup_finds_the_first,
    [`AnthologyIndex.Examples.wrong_disk_stops_after_four_files], []⟩,
  ⟨[`AnthologyIndex.stats], `AnthologyIndex.stats_lists_each_stat,
    [`AnthologyIndex.Examples.wrong_stats_skip_folders], []⟩,
  ⟨[`AnthologyIndex.knownOf], `AnthologyIndex.knownOf_finds_the_first,
    [`AnthologyIndex.Examples.wrong_memory_takes_the_last_entry], []⟩,
  ⟨[`AnthologyIndex.rowIn], `AnthologyIndex.rowIn_finds_the_first,
    [`AnthologyIndex.Examples.wrong_rows_stop_after_two], []⟩,
  ⟨[`AnthologyIndex.Index.rowAt], `AnthologyIndex.rowAt_finds_the_first,
    [`AnthologyIndex.Examples.wrong_index_hides_unreadable_rows], []⟩,
  ⟨[`AnthologyIndex.Index.paths], `AnthologyIndex.paths_lists_each_row,
    [`AnthologyIndex.Examples.wrong_paths_stop_after_two], []⟩,
  ⟨[`AnthologyIndex.Index.contentAt], `AnthologyIndex.contentAt_reads_the_row,
    [`AnthologyIndex.Examples.wrong_content_only_if_current], []⟩,
  ⟨[`AnthologyIndex.shownAs], `AnthologyIndex.shownAs_reads_the_row,
    [`AnthologyIndex.Examples.wrong_shown_without_a_row], []⟩,
  ⟨[`AnthologyIndex.tasksOf], `AnthologyIndex.tasks_are_the_parsed_tasks,
    [`AnthologyIndex.Examples.wrong_tasks_stop_after_four], []⟩,
  ⟨[`AnthologyIndex.Index.tasksAt], `AnthologyIndex.tasksAt_reads_the_row,
    [`AnthologyIndex.Examples.wrong_tasks_under_the_folder], []⟩,
  ⟨[`AnthologyIndex.Env.foldPath], `AnthologyIndex.foldPath_folds_each_name,
    [`AnthologyIndex.Examples.wrong_folding_only_the_file_name], []⟩,
  ⟨[`AnthologyIndex.Written.content], `AnthologyIndex.written_content_is_what_the_write_left,
    [`AnthologyIndex.Examples.wrong_edit_left_the_base], []⟩,
  ⟨[`AnthologyIndex.writeBackWith], `AnthologyIndex.writeBack_reports_agenda_writes,
    [`AnthologyIndex.Examples.wrong_autosave_is_a_write_back], []⟩,
  ⟨[`AnthologyIndex.outside], `AnthologyIndex.outside_reports_different_content,
    [`AnthologyIndex.Examples.wrong_lost_content_is_not_reported], []⟩,
  ⟨[`AnthologyIndex.blocked], `AnthologyIndex.blocked_below,
    [`AnthologyIndex.Examples.wrong_unreadable_folder_blocks_one_level], []⟩,
  ⟨[`AnthologyIndex.holds], `AnthologyIndex.holds_any_file,
    [`AnthologyIndex.Examples.wrong_holds_looks_at_two_files], []⟩,
  ⟨[`AnthologyIndex.onlineOnlyIn], `AnthologyIndex.onlineOnlyIn_holds_an_online_only_file,
    [`AnthologyIndex.Examples.wrong_any_online_only_file_counts], []⟩,
  ⟨[`AnthologyIndex.isFile], `AnthologyIndex.isFile_is_a_regular_file,
    [`AnthologyIndex.Examples.wrong_symlink_is_a_file], []⟩,
  ⟨[`AnthologyIndex.files], `AnthologyIndex.files_keeps_regular_files,
    [`AnthologyIndex.Examples.wrong_files_three_folders_down_are_skipped], []⟩,
  ⟨[`AnthologyIndex.filesWith], `AnthologyIndex.filesWith_keeps_regular_files,
    [`AnthologyIndex.Examples.wrong_files_three_folders_down_are_skipped], []⟩,
  ⟨[`AnthologyIndex.about], `AnthologyIndex.about_is_about_the_path,
    [`AnthologyIndex.Examples.wrong_about_only_the_new_path], []⟩,
  ⟨[`AnthologyIndex.under], `AnthologyIndex.under_is_under_any_spelling,
    [`AnthologyIndex.Examples.wrong_under_the_exact_spelling], []⟩,
  ⟨[`AnthologyIndex.namesWith], `AnthologyIndex.names_what_was_reported,
    [`AnthologyIndex.Examples.wrong_names_only_the_first_report], []⟩,
  ⟨[`AnthologyIndex.racy], `AnthologyIndex.racy_doubts_unless_read_later,
    [`AnthologyIndex.Examples.wrong_same_tick_is_safe], []⟩,
  ⟨[`AnthologyIndex.inTheOpen], `AnthologyIndex.inTheOpen_has_no_hidden_name,
    [`AnthologyIndex.Examples.wrong_hidden_only_by_its_own_name], []⟩,
  ⟨[`AnthologyIndex.visible], `AnthologyIndex.visible_is_visible,
    [`AnthologyIndex.Examples.wrong_hidden_is_visible, `AnthologyIndex.Examples.wrong_git_is_visible], []⟩,
  ⟨[`AnthologyIndex.visibleFiles], `AnthologyIndex.visibleFiles_lists_visible_files,
    [`AnthologyIndex.Examples.wrong_only_notes_are_visible], []⟩,
  ⟨[`AnthologyIndex.eligible], `AnthologyIndex.eligible_is_a_visible_note,
    [`AnthologyIndex.Examples.wrong_note_by_its_folder], []⟩,
  ⟨[`AnthologyIndex.visibleFilesWith], `AnthologyIndex.visibleFilesWith_lists_visible_files,
    [`AnthologyIndex.Examples.wrong_hidden_files_are_listed], []⟩,
  ⟨[`AnthologyIndex.eligibleWith], `AnthologyIndex.eligibleWith_is_a_visible_note,
    [`AnthologyIndex.Examples.wrong_hidden_note_is_eligible], []⟩,
  ⟨[`AnthologyIndex.parsedLinks], `AnthologyIndex.links_are_the_parsed_links,
    [`AnthologyIndex.Examples.wrong_links_stop_after_five], []⟩,
  ⟨[`AnthologyIndex.targetWith], `AnthologyIndex.target_is_an_indexed_note,
    [`AnthologyIndex.Examples.wrong_links_to_attachments], []⟩,
  ⟨[`AnthologyIndex.linked], `AnthologyIndex.linked_changes_only_the_links,
    [`AnthologyIndex.Examples.wrong_linking_clears_the_stale_mark], []⟩,
  ⟨[`AnthologyIndex.rebuild], `AnthologyIndex.rebuild_lists_the_vault,
    [`AnthologyIndex.Examples.wrong_online_only_notes_are_current], []⟩,
  ⟨[`AnthologyIndex.rebuildWith], `AnthologyIndex.rebuildWith_lists_the_vault,
    [`AnthologyIndex.Examples.wrong_online_only_notes_are_current], []⟩,
  ⟨[`AnthologyIndex.correct], `AnthologyIndex.correct_sets_the_shared_parts,
    [`AnthologyIndex.Examples.wrong_symlinks_are_notes], []⟩]

def suite : SharedDefinitions.Suite where
  theorems := `AnthologyIndex.Theorems
  model := [`AnthologyIndex.stepWith, `AnthologyAgenda.run]
  buildsOn := AnthologyAgenda.sharedDefinitions

run_cmd SharedDefinitions.check suite sharedDefinitions

def withoutTheAgenda : SharedDefinitions.Suite := { suite with model := [`AnthologyIndex.stepWith] }

run_cmd
  SharedDefinitions.refuses withoutTheAgenda sharedDefinitions
    "the statements use AnthologyAgenda.run, which takes settings, so it belongs in the list of the model's functions"

end AnthologyIndex
