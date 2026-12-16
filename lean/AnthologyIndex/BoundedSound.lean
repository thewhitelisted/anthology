import AnthologyIndex.Bounded

namespace AnthologyIndex.Bounded

open AnthologyWatch (Path Meta find inoAt)
open AnthologyIndex.Examples (toy toyLaws today)

abbrev Sound (cs : List Check) : Prop := ∀ x ∈ cs, x.holds = true

theorem holds_of {hyp concl : Prop} [Decidable hyp] [Decidable concl] (h : hyp → concl) :
    (check hyp concl).holds = true := decide_eq_true h

theorem some_mem {α : Type} {o : Option α} {x : α} (h : o = some x) : x ∈ o.toList := by simp [h]

theorem tracks_vault_bounded (h : TracksVault correct) (steps : List Step) (s : Step) :
    Sound (tracksVault correct steps s) := by
  simp only [Sound, tracksVault, List.mem_singleton, forall_eq]
  exact holds_of fun hc p _ => h toy steps s toyLaws hc p

theorem tracks_disk_alone_bounded (h : TracksDiskAlone correct) (steps : List Step) (s : Step) :
    Sound (tracksDiskAlone correct steps s) := by
  simp only [Sound, tracksDiskAlone, List.mem_singleton, forall_eq]
  exact holds_of fun hc p _ => h toy steps s toyLaws hc.1 hc.2 p

theorem walk_order_free_bounded (h : WalkOrderFree rebuild) (steps : List Step) (s : Step) :
    Sound (walkOrderFree correct steps s) := by
  simp only [Sound, walkOrderFree, List.mem_flatMap, List.mem_map]
  rintro _ ⟨last, -, d', -, rfl⟩
  exact holds_of fun hc p _ => h toy last s.view d' toyLaws hc.1 hc.2 p

theorem startup_is_rebuild_bounded (h : StartupIsRebuild correct) (steps : List Step) (s : Step) :
    Sound (startupIsRebuild correct steps s) := by
  unfold startupIsRebuild
  split
  · simp only [Sound, List.mem_singleton, forall_eq]
    rename_i t _
    exact holds_of fun hc p _ => h toy steps t s.view s.now toyLaws hc.1 hc.2.1 hc.2.2 p
  · simp [Sound]

theorem settled_is_current_bounded (h : SettledIsCurrent correct) (steps : List Step) (dk : Disk)
    (now : Nat) : Sound (settledIsCurrent correct steps dk now) := by
  simp only [Sound, settledIsCurrent, List.mem_singleton, forall_eq]
  exact holds_of fun hc p _ => h toy steps dk now toyLaws hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 p

theorem readable_file_is_current_bounded (h : ReadableFileIsCurrent correct) (steps : List Step)
    (s : Step) : Sound (readableFileIsCurrent correct steps s) := by
  simp only [Sound, readableFileIsCurrent, List.mem_flatMap, List.mem_map]
  rintro _ ⟨p, -, e, -, rfl⟩
  refine holds_of fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => ?_
  obtain ⟨r, hr, hc⟩ := h toy steps s p e toyLaws h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨r, some_mem hr, hc⟩

theorem rows_are_eligible_files_bounded (h : RowsAreEligibleFiles correct) (steps : List Step) :
    Sound (rowsAreEligibleFiles correct steps) := by
  simp only [Sound, rowsAreEligibleFiles, List.mem_map]
  rintro _ ⟨p, -, rfl⟩
  exact holds_of fun _ => h toy steps p toyLaws

theorem rows_show_last_known_bounded (h : RowsShowLastKnown correct) (steps : List Step) :
    Sound (rowsShowLastKnown correct steps) := by
  simp only [Sound, rowsShowLastKnown, List.mem_flatMap, List.mem_map]
  rintro _ ⟨p, -, r, hr, rfl⟩
  refine holds_of fun _ => ?_
  obtain ⟨m, hm, hc, hs⟩ := h toy steps p r toyLaws (by simpa using hr)
  refine ⟨m, some_mem hm, hc, ?_⟩
  rw [hs]
  constructor
  · rintro ⟨h1, h2, k, hk, h3⟩
    exact ⟨h1, h2, k, some_mem hk, h3⟩
  · rintro ⟨h1, h2, k, hk, h3⟩
    exact ⟨h1, h2, k, by simpa using hk, h3⟩

theorem links_match_vault_bounded (h : LinksMatchVault correct) (steps : List Step) :
    Sound (linksMatchVault correct steps) := by
  simp only [Sound, linksMatchVault, List.mem_flatMap, List.mem_map]
  rintro _ ⟨p, -, r, hr, rfl⟩
  exact holds_of fun _ => h toy steps p r toyLaws (by simpa using hr)

theorem remembers_last_read_bounded (h : RemembersLastRead correct) (steps : List Step) :
    Sound (remembersLastRead correct steps) := by
  simp only [Sound, remembersLastRead, List.mem_map]
  rintro _ ⟨n, -, rfl⟩
  exact holds_of fun _ => h toy steps n

theorem known_content_follows_file_bounded (h : KnownContentFollowsFile correct)
    (steps later : List Step) : Sound (knownContentFollowsFile correct steps later) := by
  simp only [Sound, knownContentFollowsFile, List.mem_flatMap, List.mem_map]
  rintro _ ⟨n, -, cn, hc, rfl⟩
  exact holds_of fun hm p _ r hr hi =>
    h toy steps later n cn toyLaws (by simpa using hc) hm p r hi (by simpa using hr)

theorem replacement_inherits_bounded (h : ReplacementInherits correct) (steps : List Step)
    (s : Step) : Sound (replacementInherits correct steps s) := by
  simp only [Sound, replacementInherits, List.mem_flatMap, List.mem_map]
  rintro _ ⟨q, -, old, ho, cn, hc, n, hn, rfl⟩
  exact holds_of fun ⟨h1, h2, h3, h4⟩ =>
    h toy steps s q old n cn (by simpa using ho) (by simpa using hc) (by simpa using hn) h1 h2 h3 h4

theorem never_indexed_is_name_only_bounded (h : NeverIndexedIsNameOnly correct) (steps : List Step)
    (s : Step) : Sound (neverIndexedIsNameOnly correct steps s) := by
  simp only [Sound, neverIndexedIsNameOnly, List.mem_flatMap, List.mem_map]
  rintro _ ⟨q, -, n, hn, r, hr, rfl⟩
  exact holds_of fun ⟨h1, h2, h3⟩ =>
    h toy steps s q n r toyLaws (by simpa using hn) h1 h2 h3 (by simpa using hr)

theorem unreadable_is_kept_bounded (h : UnreadableIsKept correct) (steps : List Step) (s : Step) :
    Sound (unreadableIsKept correct steps s) := by
  simp only [Sound, unreadableIsKept, List.mem_flatMap, List.mem_map]
  rintro _ ⟨p, -, m, hm, rfl⟩
  exact holds_of fun hl => h toy steps s p m toyLaws (by simpa using hm) hl

theorem own_write_reaches_links_bounded (h : OwnWriteReachesLinks correct) (steps : List Step)
    (s : Step) : Sound (ownWriteReachesLinks correct steps s) := by
  unfold ownWriteReachesLinks
  split
  · rename_i rs w _
    simp only [Sound, List.mem_flatMap, List.mem_map]
    rintro _ ⟨m, -, q, -, r, hr, rfl⟩
    exact holds_of fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
      h toy steps rs w s.view s.now m q r toyLaws h1 h2 h3 h4 h5 h6 (by simpa using hr)
  · simp [Sound]

theorem root_lost_inert_bounded (h : RootLostInert correct) (steps : List Step) (s : Step) :
    Sound (rootLostInert correct steps s) := by
  simp only [Sound, rootLostInert, List.mem_singleton, forall_eq]
  exact holds_of fun _ => h toy _ s.view s.now

theorem reads_only_needed_bounded (h : ReadsOnlyNeeded correct) (steps : List Step) (s : Step) :
    Sound (readsOnlyNeeded correct steps s) := by
  simp only [Sound, readsOnlyNeeded, List.mem_singleton, forall_eq]
  refine holds_of fun _ => ?_
  obtain ⟨h1, h2, h3, h4⟩ := h toy steps s toyLaws
  refine ⟨h1, h2, fun p hp => ?_, h4⟩
  obtain ⟨m, hm, hr⟩ := h3 p hp
  exact ⟨m, some_mem hm, hr⟩

theorem never_reads_online_only_bounded (h : NeverReadsOnlineOnly correct) (steps : List Step)
    (s : Step) : Sound (neverReadsOnlineOnly correct steps s) := by
  simp only [Sound, neverReadsOnlineOnly, List.mem_singleton, forall_eq]
  refine holds_of fun _ p hp => ?_
  obtain ⟨hb, e, he, ho⟩ := h toy _ s p hp
  exact ⟨hb, e, some_mem he, ho⟩

theorem writes_only_needed_bounded (h : WritesOnlyNeeded correct) (steps : List Step) (s : Step) :
    Sound (writesOnlyNeeded correct steps s) := by
  simp only [Sound, writesOnlyNeeded, List.mem_singleton, forall_eq]
  exact holds_of fun _ => h toy steps s toyLaws

theorem writes_are_enough_bounded (h : WritesAreEnough correct) (steps : List Step) (s : Step) :
    Sound (writesAreEnough correct steps s) := by
  simp only [Sound, writesAreEnough, List.mem_singleton, forall_eq]
  exact holds_of fun _ => ⟨(h toy steps s toyLaws).1, fun p _ => (h toy steps s toyLaws).2 p⟩

theorem one_file_update_bounded (h : OneFileUpdate correct) (steps : List Step) (s : Step) :
    Sound (oneFileUpdate correct steps s) := by
  simp only [Sound, oneFileUpdate, List.mem_map]
  rintro _ ⟨p, -, rfl⟩
  refine holds_of fun ⟨h1, h2, h3, h4, h5⟩ => ?_
  obtain ⟨c1, c2, c3, c4, c5⟩ := h toy steps s p toyLaws h1 h2 h3 h4 h5
  refine ⟨c1, ?_, c3, fun q _ => c4 q, c5⟩
  rcases c2 with c2 | ⟨w, hw, hp⟩
  · exact .inl c2
  · exact .inr ⟨w, by simp [hw], hw, hp⟩

theorem quiet_startup_bounded (h : QuietStartup correct) (steps : List Step) (dk : Disk) (now : Nat) :
    Sound (quietStartup correct steps dk now) := by
  simp only [Sound, quietStartup, List.mem_map]
  rintro _ ⟨t, -, rfl⟩
  exact holds_of fun ⟨h1, h2⟩ => h toy steps t dk now toyLaws h1 h2

theorem agenda_changes_exact_bounded (h : AgendaChangesExact correct) (steps : List Step) (s : Step) :
    Sound (agendaChangesExact correct steps s) := by
  simp only [Sound, agendaChangesExact, List.mem_map]
  rintro _ ⟨p, -, rfl⟩
  exact holds_of fun _ => h toy steps s p toyLaws

theorem agenda_follows_index_bounded (h : AgendaFollowsIndex correct) (steps later : List Step) :
    Sound (agendaFollowsIndex correct steps later) := by
  simp only [Sound, agendaFollowsIndex, List.mem_map]
  rintro _ ⟨life, -, rfl⟩
  refine holds_of fun ⟨h1, h2⟩ => ?_
  obtain ⟨c1, c2⟩ := h toy steps life today toyLaws h1 h2
  exact ⟨c1, fun p _ => c2 p⟩

theorem pending_actions_exact_bounded (h : PendingActionsExact correct) (steps : List Step) (s : Step) :
    Sound (pendingActionsExact correct steps s) := by
  simp only [Sound, pendingActionsExact, List.mem_flatMap, List.mem_map]
  rintro _ ⟨st, -, p, -, rfl⟩
  refine holds_of fun hf => ?_
  obtain ⟨c1, c2⟩ := h toy steps s st p toyLaws hf
  refine ⟨fun hb => c1 fun b hw => hb b (some_mem hw), fun b hb hp => c2 b ?_ hp⟩
  simpa using hb

theorem follows_messages_bounded (h : FollowsMessages correct) (steps : List Step) (s : Step) :
    Sound (followsMessages correct steps s) := by
  simp only [Sound, followsMessages, List.mem_map]
  rintro _ ⟨p, -, rfl⟩
  exact holds_of fun _ => h toy steps s p

theorem named_note_is_current_bounded (h : NamedNoteIsCurrent correct) (steps : List Step)
    (s : Step) : Sound (namedNoteIsCurrent correct steps s) := by
  simp only [Sound, namedNoteIsCurrent, List.mem_flatMap, List.mem_map]
  rintro _ ⟨p, -, e, -, rfl⟩
  refine holds_of fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ?_
  obtain ⟨r, hr, hc⟩ := h toy steps s p e toyLaws h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨r, some_mem hr, hc⟩

theorem arrival_order_free_bounded (h : ArrivalOrderFree correct) (x y : Case) (sx sy : Step)
    (hx : x.steps.getLast? = some sx) (hy : y.steps.getLast? = some sy)
    (cx : CaughtUp correct toy x.steps.dropLast sx) (cy : CaughtUp correct toy y.steps.dropLast sy)
    (hp : sx.view.Perm sy.view) (hn : nothingOnlineOnly toy sx.view = true) (ps : List Path) :
    ps.all (fun p => rowIn (run correct toy x.steps).rows p == rowIn (run correct toy y.steps).rows p) =
      true := by
  have last {l : List Step} {z : Step} (hz : l.getLast? = some z) : l.dropLast ++ [z] = l := by
    have hne : l ≠ [] := by rintro rfl; simp at hz
    rw [List.getLast?_eq_some_getLast hne] at hz
    cases hz
    exact List.dropLast_concat_getLast hne
  have e := h toy _ _ sx sy toyLaws cx cy hp hn
  rw [last hx, last hy] at e
  simp only [List.all_eq_true, beq_iff_eq]
  exact fun p _ => e p

end AnthologyIndex.Bounded
