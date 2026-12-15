import AnthologyIndex.Lemmas

namespace AnthologyIndex

open AnthologyWatch (find)

def tracks_vault : Prop := TracksVault correct

def walk_order_free : Prop := WalkOrderFree rebuild

theorem tracks_disk_alone (hv : tracks_vault) : TracksDiskAlone correct := by
  intro env steps s hl hc hn p
  rw [hv env steps s hl hc p,
    rebuild_ignores_last (f := lastKnown correct env (steps ++ [s])) (g := fun _ => none) hn]

theorem arrival_order_free (hv : tracks_vault) (hw : walk_order_free) : ArrivalOrderFree correct := by
  intro env steps steps' s s' hl hc hc' hp hn p
  have hn' : nothingOnlineOnly env s'.view = true := by
    unfold nothingOnlineOnly at hn ⊢
    rw [List.all_eq_true] at hn ⊢
    exact fun e he => hn e (hp.mem_iff.2 he)
  rw [tracks_disk_alone hv env steps s hl hc hn p, tracks_disk_alone hv env steps' s' hl hc' hn' p]
  exact hw env _ _ _ hl hc.disk_ok hp p

theorem startup_is_rebuild (hv : tracks_vault) : StartupIsRebuild correct := by
  intro env steps t d now hl hd ht he
  refine hv env steps ⟨.startup t [], d, now⟩ hl ⟨by simp, hd, he, ?_, ?_, ?_⟩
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

def settled_is_current : Prop := SettledIsCurrent correct

def readable_file_is_current : Prop := ReadableFileIsCurrent correct

def rows_are_eligible_files : Prop := RowsAreEligibleFiles correct

def rows_show_last_known : Prop := RowsShowLastKnown correct

def links_match_vault : Prop := LinksMatchVault correct

def remembers_last_read : Prop := RemembersLastRead correct

def known_content_follows_file : Prop := KnownContentFollowsFile correct

def replacement_inherits : Prop := ReplacementInherits correct

def never_indexed_is_name_only : Prop := NeverIndexedIsNameOnly correct

def unreadable_is_kept : Prop := UnreadableIsKept correct

def own_write_reaches_links : Prop := OwnWriteReachesLinks correct

theorem root_lost_inert : RootLostInert correct := by
  intro env i view now
  rfl

def reads_only_needed : Prop := ReadsOnlyNeeded correct

theorem never_reads_online_only : NeverReadsOnlineOnly correct := by
  intro env i s p hp
  unfold stepWith at hp ⊢
  split at hp
  · simp [correct, quiet] at hp
  · exact refresh_reads_sound p hp

def writes_only_needed : Prop := WritesOnlyNeeded correct

def writes_are_enough : Prop := WritesAreEnough correct

def one_file_update : Prop := OneFileUpdate correct

def quiet_startup : Prop := QuietStartup correct

def agenda_changes_exact : Prop := AgendaChangesExact correct

def agenda_follows_index : Prop := AgendaFollowsIndex correct

def pending_actions_exact : Prop := PendingActionsExact correct

def follows_messages : Prop := FollowsMessages correct

def named_note_is_current : Prop := NamedNoteIsCurrent correct

end AnthologyIndex
