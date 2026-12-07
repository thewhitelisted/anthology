import StrataIndex.Lemmas

set_option warn.sorry false

namespace StrataIndex

open StrataWatch (Path Meta Table find keys wanted)

theorem tracks_vault : TracksVault correct := sorry

theorem walk_order_free : WalkOrderFree rebuild := sorry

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
        exact ⟨(e.1, e.2.stat), StrataWatch.find_some_mem hf, by simp [names, namesWith]⟩
      have hre : recheckedFile env (run correct env steps)
          (run correct env (steps ++ [⟨.startup t [], d, now⟩])) (.startup t []) e.2.stat = true := by
        simp only [recheckedFile, hnamed, Bool.or_true]
        cases knownOf (run correct env steps).memory e.2.stat.ino <;> rfl
      simp only [noSilentEdit, hre, Bool.true_or, Bool.or_true]
    · simp [hf]

theorem settled_is_current : SettledIsCurrent correct := sorry

theorem readable_file_is_current : ReadableFileIsCurrent correct := sorry

theorem rows_are_eligible_files : RowsAreEligibleFiles correct := sorry

theorem rows_show_last_known : RowsShowLastKnown correct := sorry

theorem links_match_vault : LinksMatchVault correct := sorry

theorem remembers_last_read : RemembersLastRead correct := sorry

theorem known_content_follows_file : KnownContentFollowsFile correct := sorry

theorem replacement_inherits : ReplacementInherits correct := sorry

theorem never_indexed_is_name_only : NeverIndexedIsNameOnly correct := sorry

theorem unreadable_is_kept : UnreadableIsKept correct := sorry

theorem skipped_rules_change_nothing : SkippedRulesChangeNothing (rulesFrom correct) := sorry

theorem rules_outlive_their_file : RulesOutliveTheirFile correct := sorry

theorem own_write_reaches_links : OwnWriteReachesLinks correct := sorry

theorem root_lost_inert : RootLostInert correct := by
  intro env i view now
  rfl

theorem reads_only_needed : ReadsOnlyNeeded correct := sorry

theorem never_reads_online_only : NeverReadsOnlineOnly correct := by
  intro env i s p hp
  unfold stepWith at hp ⊢
  split at hp
  · simp [correct, quiet] at hp
  · exact refresh_reads_sound p hp

theorem writes_only_needed : WritesOnlyNeeded correct := sorry

theorem one_file_update : OneFileUpdate correct := sorry

theorem quiet_startup : QuietStartup correct := sorry

theorem agenda_changes_exact : AgendaChangesExact correct := sorry

theorem agenda_follows_index : AgendaFollowsIndex correct := sorry

theorem pending_actions_exact : PendingActionsExact correct := sorry

theorem follows_messages : FollowsMessages correct := sorry

theorem named_note_is_current : NamedNoteIsCurrent correct := sorry

theorem mirrors_watcher : MirrorsWatcher correct {} := sorry

theorem keeps_unreadable : KeepsUnreadable {} := sorry

theorem readable_again_is_current : ReadableAgainIsCurrent {} := sorry

theorem moves_unlistable : MovesUnlistable {} := sorry

theorem loses_nothing : LosesNothing {} := sorry

theorem stays_sound : StaysSound {} := sorry

theorem invents_nothing : InventsNothing {} := sorry

theorem moved_folder_keeps_notes : MovedFolderKeepsNotes correct {} := sorry

theorem table_catches_up : TableCatchesUp {} := by
  intro env w x p hx hc
  have hknown : ∀ known : Table, find (asKnown known x) p = find x.disk p := fun _ => find_asKnown hc
  refine ⟨?_, ?_, ?_⟩
  · apply find_files_congr
    intro hp
    simp only [watch, Emission.fs, ↓reduceIte]
    rw [find_whole_vault _ _ _ hp, hknown]
  · apply find_files_congr
    intro hp
    simp only [watch, emit, Emission.fs]
    rw [find_whole_vault _ _ _ hp, hknown]
  · intro hr
    by_cases hu : x.unreadable = []
    · apply find_files_congr
      intro hp
      simp only [asKnown_all_readable hu] at hr
      simp only [watch, emit, Emission.fs, asKnown_all_readable hu, ↓reduceIte]
      rw [table_sound_mixed hx.known_ok hr p, StrataWatch.view_find, hp]
      rfl
    · sorry

theorem index_follows_vault : IndexFollowsVault correct {} := by
  intro env earlier later s hs hl hdel before w htab hread hawake hd he hn
  have hm := fun p => mirrors_watcher env earlier (later ++ [s]) hs p hdel
  simp only [← List.append_assoc] at hm
  refine tracks_vault env before s hl ⟨hawake, hd, he, ?_, ?_, hn⟩
  · rw [sameFiles_iff] at htab ⊢
    intro p
    rw [find_files, (hm p).2.1, ← find_files, find_files_idem, htab p]
  · rw [(hm []).1]
    exact hread

end StrataIndex
