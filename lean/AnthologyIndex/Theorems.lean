import AnthologyIndex.AgendaProofs

namespace AnthologyIndex

open AnthologyWatch (find)

theorem tracks_vault : TracksVault correct := tracks_vault_proof

theorem walk_order_free : WalkOrderFree rebuild := walk_order_free_proof

theorem tracks_disk_alone : TracksDiskAlone correct := by
  intro env steps s hl hc hn p
  rw [tracks_vault env steps s hl hc p,
    rebuild_ignores_last (f := lastKnown correct env (steps ++ [s])) (g := fun _ => none) hn]

theorem arrival_order_free : ArrivalOrderFree correct := by
  intro env steps steps' s s' hl hc hc' hp hn p
  have hn' : nothingOnlineOnly env s'.view = true := by
    unfold nothingOnlineOnly at hn ⊢
    rw [List.all_eq_true] at hn ⊢
    exact fun e he => hn e (hp.mem_iff.2 he)
  rw [tracks_disk_alone env steps s hl hc hn p, tracks_disk_alone env steps' s' hl hc' hn' p]
  exact walk_order_free env _ _ _ hl hc.disk_ok hp p

theorem startup_is_rebuild : StartupIsRebuild correct := by
  intro env steps t d now hl hd ht he
  refine tracks_vault env steps ⟨.startup t [], d, now⟩ hl ⟨by simp, hd, he, ?_, ?_, ?_⟩
  · rw [run_snoc, startup_table]
    rw [sameFiles_iff] at ht ⊢
    intro p
    rw [find_files_idem, ht p]
  · rw [run_snoc]
    rfl
  · unfold noSilentEdits
    rw [List.all_eq_true]
    intro e _
    by_cases hf : find (run correct env (steps ++ [⟨.startup t [], d, now⟩])).table e.1 = some e.2.stat
    · have hnamed : namesFile env (.startup t [])
          (run correct env (steps ++ [⟨.startup t [], d, now⟩])).table e.2.stat.ino = true := by
        unfold namesFile
        rw [List.any_eq_true]
        exact ⟨(e.1, e.2.stat), AnthologyWatch.find_some_mem hf, by simp [names, namesWith]⟩
      have hre : recheckedFile env (run correct env steps)
          (run correct env (steps ++ [⟨.startup t [], d, now⟩])) (.startup t []) e.2.stat = true := by
        simp only [recheckedFile, hnamed, Bool.or_true]
        cases knownOf (run correct env steps).memory e.2.stat.ino <;> rfl
      simp only [noSilentEdit, hre, Bool.true_or, Bool.or_true]
    · simp [hf]

theorem settled_is_current : SettledIsCurrent correct := settled_is_current_proof

theorem readable_file_is_current : ReadableFileIsCurrent correct := readable_file_is_current_proof

theorem rows_are_eligible_files : RowsAreEligibleFiles correct := rows_are_eligible_files_proof

theorem rows_show_last_known : RowsShowLastKnown correct := rows_show_last_known_proof

theorem links_match_vault : LinksMatchVault correct := links_match_vault_proof

theorem remembers_last_read : RemembersLastRead correct := remembers_last_read_proof

theorem known_content_follows_file : KnownContentFollowsFile correct := known_content_follows_file_proof

theorem replacement_inherits : ReplacementInherits correct := replacement_inherits_proof

theorem never_indexed_is_name_only : NeverIndexedIsNameOnly correct := never_indexed_is_name_only_proof

theorem unreadable_is_kept : UnreadableIsKept correct := unreadable_is_kept_proof

theorem own_write_reaches_links : OwnWriteReachesLinks correct := own_write_reaches_links_proof

theorem root_lost_inert : RootLostInert correct := by
  intro env i view now
  rfl

theorem reads_only_needed : ReadsOnlyNeeded correct := reads_only_needed_proof

theorem never_reads_online_only : NeverReadsOnlineOnly correct := by
  intro env i s p hp
  unfold stepWith at hp ⊢
  split at hp
  · simp [correct, quiet] at hp
  · exact refresh_reads_sound p hp

theorem writes_only_needed : WritesOnlyNeeded correct := writes_only_needed_proof

theorem writes_are_enough : WritesAreEnough correct := writes_are_enough_proof

theorem one_file_update : OneFileUpdate correct := one_file_update_proof

theorem quiet_startup : QuietStartup correct := quiet_startup_proof

theorem agenda_changes_exact : AgendaChangesExact correct := agenda_changes_exact_proof

theorem agenda_follows_index : AgendaFollowsIndex correct := agenda_follows_index_proof

theorem pending_actions_exact : PendingActionsExact correct := pending_actions_exact_proof

theorem follows_messages : FollowsMessages correct := follows_messages_proof

theorem named_note_is_current : NamedNoteIsCurrent correct := named_note_is_current_proof

end AnthologyIndex
