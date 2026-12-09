import AnthologyWatch.RunSpec
import AnthologyWatch.Describe
import AnthologyWatch.RunDescribe
import AnthologyWatch.Lemmas
import AnthologyWatch.RunLemmas

set_option warn.sorry false

namespace AnthologyWatch

theorem table_matches_the_disk_once_every_report_has_arrived : Converges settle record := sorry

theorem own_operations_record_only_what_anthology_did : OwnRecordsOnlyWhatAnthologyDid record := sorry

theorem own_operations_the_disk_does_not_show_are_not_recorded : OwnFailsLikeTheDisk record := by
  intro sh d op h
  simp [record, recordWith, recording, h]

theorem own_operations_alone_leave_nothing_to_report : OwnAloneIsQuiet record := sorry

theorem outside_changes_around_own_operations_are_reported_by_the_next_rescan :
    OwnLeavesOutsideChanges record := sorry

theorem the_next_rescan_reports_only_outside_changes : OwnReportsOnlyOutsideChanges record := sorry

theorem own_operations_leave_other_entries_alone : OwnLeavesOthersAlone record := sorry

theorem a_batch_of_own_writes_is_recorded_as_one_after_another : BatchIsOneAfterAnother record := sorry

theorem a_batch_of_own_writes_lists_each_folder_once : ListsEachFolderOnce record batchFolders := sorry

theorem widen_adds_the_stale_links_of_doubted_inodes : WidenAddsStaleDoubtedLinks (widen fixed) := by
  intro w d b
  refine ⟨by simp [widen, fixed], fun x => ?_⟩
  simp only [widen, fixed, List.mem_append, List.mem_filter, ite_true, Bool.false_or]
  constructor
  · rintro (hx | ⟨hx, hs⟩)
    · exact Or.inl hx
    · right
      simp only [watchedLinks, List.mem_flatMap, holders, keys, List.mem_map, List.mem_filter] at hx
      obtain ⟨i, hi, ⟨y, m⟩, ⟨hm, he⟩, rfl⟩ := hx
      simp only [beq_iff_eq] at he
      subst he
      exact ⟨⟨m, hm, hi⟩, by simpa [stale] using hs⟩
  · rintro (hx | ⟨⟨m, hm, hi⟩, hs⟩)
    · exact Or.inl hx
    · right
      refine ⟨?_, by simpa [stale] using hs⟩
      simp only [watchedLinks, List.mem_flatMap, holders, keys, List.mem_map, List.mem_filter]
      exact ⟨m.ino, hi, (x, m), ⟨hm, by simp⟩, rfl⟩

theorem a_batch_reads_only_reported_paths_and_stale_doubted_links : SettleIsBounded settle := by
  intro w d b
  refine ⟨widen fixed w d b, rfl, fun h => ?_, fun x hx => ?_⟩
  · simp only [(widen_adds_the_stale_links_of_doubted_inodes w d b).1, h, Bool.false_eq_true, ite_false,
      List.append_nil]
  · exact ((widen_adds_the_stale_links_of_doubted_inodes w d b).2 x).1 hx

theorem only_inodes_missing_links_are_doubted : DoubtsOnlyMissingLinks settle := sorry

theorem fixpoint_stops_when_nothing_grows : FixpointStopsWhenNothingGrows fixpoint := by
  intro f n
  induction n with
  | zero => intro s; exact ⟨0, Nat.le_refl 0, rfl, fun j hj => absurd hj (Nat.not_lt_zero j), fun h => absurd h (Nat.lt_irrefl 0)⟩
  | succ n ih =>
    intro s
    by_cases h : (f s).length = s.length
    · refine ⟨0, Nat.zero_le _, ?_, fun j hj => absurd hj (Nat.not_lt_zero j), fun _ => h⟩
      simp [fixpoint, h, iter]
    · obtain ⟨k, hk, he, hj, hl⟩ := ih (f s)
      refine ⟨k + 1, Nat.succ_le_succ hk, ?_, fun j hjk => ?_, fun hlt => hl (Nat.lt_of_succ_lt_succ hlt)⟩
      · simp only [fixpoint, beq_iff_eq, h, ite_false]
        exact he
      · cases j with
        | zero => exact h
        | succ j => exact hj j (Nat.lt_of_succ_lt_succ hjk)

theorem fuel_suffices_to_reach_the_fixpoint : FuelSuffices fuel := sorry

theorem properAncestors_are_the_folders_above : ProperAncestorsAreTheFoldersAbove properAncestors := by
  intro p
  refine ⟨?_, fun x => ?_⟩
  · unfold properAncestors
    have hr := (List.pairwise_lt_range (n := p.length))
    rw [List.Pairwise.and_mem] at hr
    apply List.Pairwise.filterMap _ _ hr
    intro k k' ⟨hk, hk', hlt⟩ y hy y' hy' heq
    simp only [List.mem_range] at hk hk'
    split at hy <;> simp at hy
    split at hy' <;> simp at hy'
    subst hy hy'
    have := congrArg List.length heq
    simp [List.length_take] at this
    omega
  · simp only [properAncestors, List.mem_filterMap, List.mem_range, StrictlyBelow]
    constructor
    · rintro ⟨k, hk, he⟩
      split at he
      · cases he
      · next h0 =>
        simp only [Option.some.injEq] at he
        subst he
        refine ⟨?_, p.drop k, ?_, (List.take_append_drop k p).symm⟩
        · intro h
          have := congrArg List.length h
          simp only [List.length_take, List.length_nil] at this
          omega
        · intro h
          have := congrArg List.length h
          simp only [List.length_drop, List.length_nil] at this
          omega
    · rintro ⟨hx, s, hs, rfl⟩
      refine ⟨x.length, ?_, ?_⟩
      · simp only [List.length_append]
        exact Nat.lt_add_of_pos_right (List.length_pos_iff.2 hs)
      · have h0 : x.length ≠ 0 := fun h => hx (List.length_eq_zero_iff.1 h)
        simp [h0]

theorem seeds_are_the_seeded_paths : SeedsAreTheSeeded seeds := by
  intro v sh fs b
  refine ⟨nodup_dedup _, fun x => ?_⟩
  simp only [seeds, mem_dedup, List.mem_filter, List.mem_append]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have h' := h
  simp only [seeded, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h'
  rcases h'.2 with ((ht | hr) | ⟨hk | hk, _⟩)
  · exact Or.inl (Or.inl (Or.inl ht))
  · exact Or.inl (Or.inl (Or.inr hr))
  · exact Or.inl (Or.inr hk)
  · exact Or.inr hk

theorem isKind_reads_the_kind : IsKindReadsTheKind isKind := by
  intro k m
  cases m <;> simp [isKind]

theorem strictUnder_is_strictly_below : StrictUnderIsStrictlyBelow strictUnder := by
  intro a p
  simp only [strictUnder, Bool.and_eq_true, decide_eq_true_eq, List.isPrefixOf_iff_prefix, StrictlyBelow]
  constructor
  · rintro ⟨hl, s, rfl⟩
    refine ⟨s, ?_, rfl⟩
    rintro rfl
    simp at hl
  · rintro ⟨s, hs, rfl⟩
    refine ⟨?_, s, rfl⟩
    simp only [List.length_append]
    exact Nat.lt_add_of_pos_right (List.length_pos_iff.2 hs)

theorem foldedUnder_in_any_spelling : FoldedUnderInAnySpelling foldedUnder := by
  intro fs r p
  rw [foldedUnder, List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨p.take r.length, p.drop r.length, (List.take_append_drop _ _).symm, ?_⟩
    rw [List.map_take, ← ht, List.take_left' (List.length_map _)]
  · rintro ⟨q, s, rfl, hq⟩
    exact ⟨s.map fs.fold, by rw [← hq, List.map_append]⟩

theorem walkUnder_follows_the_setting : WalkUnderFollowsTheSetting walkUnder := by
  intro v fs r p
  unfold walkUnder BelowAs
  cases hv : v.foldWalks
  · simp only [Bool.false_eq_true, ite_false, List.isPrefixOf_iff_prefix]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨r, t, rfl, rfl⟩
    · rintro ⟨q, s, rfl, rfl⟩
      exact ⟨s, rfl⟩
  · simp only [ite_true]
    exact foldedUnder_in_any_spelling fs r p

theorem maximalTouched_is_outermost : MaximalTouchedIsOutermost maximalTouched := by
  intro b x
  simp only [maximalTouched, List.mem_filter, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true,
    not_and, Outermost]
  constructor
  · rintro ⟨⟨hx, hw⟩, hn⟩
    refine ⟨hx, hw, ?_⟩
    rintro ⟨a, ha, haw, hs⟩
    exact hn a ha haw ((strictUnder_is_strictly_below a x).2 hs)
  · rintro ⟨hx, hw, hn⟩
    exact ⟨⟨hx, hw⟩, fun a ha haw hs => hn ⟨a, ha, haw, (strictUnder_is_strictly_below a x).1 hs⟩⟩

theorem walkRoots_follow_the_setting : WalkRootsFollowTheSetting walkRoots := by
  intro v b x
  unfold walkRoots
  cases hv : v.walkEvery
  · simp only [Bool.false_eq_true, ite_false, maximalTouched_is_outermost b x, forall_const]
  · simp [List.mem_filter]

theorem seeded_is_what_the_batch_names : SeededIsWhatTheBatchNames seeded := by
  intro v sh fs b x
  have hroots : (∃ t ∈ walkRoots v b, BelowAs v fs t x) ↔
      ∃ t ∈ b.touched, wanted t = true ∧ (v.walkEvery = true ∨ Outermost b t) ∧ BelowAs v fs t x := by
    constructor
    · rintro ⟨t, ht, hb⟩
      obtain ⟨h1, h2, h3⟩ := (walkRoots_follow_the_setting v b t).1 ht
      refine ⟨t, h1, h2, ?_, hb⟩
      cases hw : v.walkEvery
      · exact Or.inr (h3 hw)
      · exact Or.inl rfl
    · rintro ⟨t, h1, h2, h3, hb⟩
      refine ⟨t, (walkRoots_follow_the_setting v b t).2 ⟨h1, h2, fun hw => ?_⟩, hb⟩
      rcases h3 with h3 | h3
      · rw [hw] at h3
        cases h3
      · exact h3
  have hw : ∀ r, walkUnder v fs r x = true ↔ BelowAs v fs r x := fun r => walkUnder_follows_the_setting v fs r x
  simp only [seeded, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, hw]
  rw [hroots, or_assoc]

theorem sameObject_compares_inodes : SameObjectComparesInodes sameObject := by
  intro v a b
  cases a <;> cases b <;> simp only [sameObject, sameMeta] <;> cases v.kindIdentity <;> simp

theorem grow_adds_what_the_rules_name : GrowAddsWhatTheRulesName grow := by
  intro v sh fs s
  refine ⟨nodup_dedup _, fun x => ?_⟩
  have hso : ∀ a b, sameObject v a b = true ↔
      ∃ x y, a = some x ∧ b = some y ∧ x.ino = y.ino ∧ (v.kindIdentity = true → x.kind = y.kind) :=
    sameObject_compares_inodes v
  have hk : ∀ k m, isKind k m = true ↔ ∃ x, m = some x ∧ x.kind = k := isKind_reads_the_kind
  have hsu : ∀ a p, strictUnder a p = true ↔ StrictlyBelow a p := strictUnder_is_strictly_below
  have hpa : ∀ p y, y ∈ properAncestors p ↔ y ≠ [] ∧ StrictlyBelow y p :=
    fun p => (properAncestors_are_the_folders_above p).2
  simp only [grow, mem_dedup, List.mem_filter, List.mem_append]
  rw [and_comm]
  apply and_congr Iff.rfl
  unfold Grows
  constructor
  · rintro (((((hs | ha) | hd) | hl) | hi) | hp)
    · exact Or.inl hs
    · right; left
      split at ha
      · next hv =>
        obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 ha
        exact ⟨hv, p, hp, ((hpa p x).1 hx).1, ((hpa p x).1 hx).2⟩
      · cases ha
    · right; right; left
      split at hd
      · next hv =>
        obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hd
        split at hx
        · cases hx
        · next hno =>
          refine ⟨hv, p, hp, fun ⟨o, n, ho, hn, hi, hkk⟩ => hno ((hso _ _).2 ⟨o, n, ho, hn, hi, hkk⟩), ?_⟩
          rcases List.mem_append.1 hx with hx | hx
          · split at hx
            · next hdk =>
              obtain ⟨hxk, hxs⟩ := List.mem_filter.1 hx
              exact ⟨(hsu p x).1 hxs, Or.inl ⟨(hk _ _).1 hdk, hxk⟩⟩
            · cases hx
          · split at hx
            · next hsk =>
              obtain ⟨hxk, hxs⟩ := List.mem_filter.1 hx
              exact ⟨(hsu p x).1 hxs, Or.inr ⟨(hk _ _).1 hsk, hxk⟩⟩
            · cases hx
      · cases hd
    · right; right; right; left
      revert hl
      cases hloc : fs.locate with
      | none => intro hl; cases hl
      | some f =>
        intro hl
        cases hu : v.useLocate
        · simp [hu] at hl
        · simp only [hu, Bool.not_true, Bool.false_eq_true, ite_false] at hl
          obtain ⟨p, hp, hx⟩ := List.mem_filterMap.1 hl
          refine ⟨rfl, f, rfl, p, hp, ?_⟩
          revert hx
          cases hm : find sh p with
          | none => intro hx; cases hx
          | some m =>
            intro hx
            cases hb : s.any (fun q => inoAt fs.entries q == some m.ino)
            · simp [hb] at hx
              refine ⟨m, rfl, fun ⟨q, hq, hi⟩ => ?_, hx⟩
              have := List.any_eq_false.1 hb q hq
              simp [hi] at this
            · simp [hb] at hx
    · right; right; right; right; left
      split at hi
      · next hv =>
        obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hi
        obtain ⟨m, hm, hx⟩ := List.mem_flatMap.1 hx
        have hm' : find sh p = some m ∨ find fs.entries p = some m := by
          simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id] at hm
          obtain ⟨o, ho, ho'⟩ := hm
          rcases ho with h | h
          · exact Or.inl (h ▸ ho')
          · exact Or.inr (h ▸ ho')
        split at hx
        · next hc =>
          simp only [keys, List.mem_map, List.mem_filter, beq_iff_eq] at hx
          obtain ⟨e, ⟨he, hei⟩, rfl⟩ := hx
          refine ⟨hv, p, hp, m, hm', ?_, e, he, rfl, hei⟩
          simpa using hc
        · cases hx
      · cases hi
    · right; right; right; right; right
      split at hp
      · next hv =>
        obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hp
        obtain ⟨hk', hc⟩ := List.mem_filter.1 hx
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
        refine ⟨hv, p, hp, hc.1, hc.2, ?_⟩
        rcases List.mem_append.1 hk' with h1 | h1
        · exact Or.inl h1
        · split at h1
          · next hsh => exact Or.inr ⟨hsh, h1⟩
          · cases h1
      · cases hp
  · rintro (hs | ⟨hv, p, hp, hx0, hxb⟩ | ⟨hv, p, hp, hno, hxb, hk'⟩ | ⟨hv, f, hf, p, hp, m, hm, hh, hx⟩ |
      ⟨hv, p, hp, m, hm, hfo, e, he, hex, hei⟩ | ⟨hv, p, hp, hxp, hfold, hk'⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hs))))
    · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_))))
      simp only [hv, ite_true]
      exact List.mem_flatMap.2 ⟨p, hp, (hpa p x).2 ⟨hx0, hxb⟩⟩
    · refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
      simp only [hv, ite_true]
      refine List.mem_flatMap.2 ⟨p, hp, ?_⟩
      have hns : sameObject v (find sh p) (find fs.entries p) = false := by
        cases h : sameObject v (find sh p) (find fs.entries p)
        · rfl
        · obtain ⟨o, n, ho, hn, hi, hkk⟩ := (hso _ _).1 h
          exact absurd ⟨o, n, ho, hn, hi, hkk⟩ hno
      simp only [hns, Bool.false_eq_true, ite_false]
      rcases hk' with ⟨hdk, hxk⟩ | ⟨hsk, hxk⟩
      · refine List.mem_append.2 (Or.inl ?_)
        rw [ite_eq_left ((hk _ _).2 hdk)]
        exact List.mem_filter.2 ⟨hxk, (hsu p x).2 hxb⟩
      · refine List.mem_append.2 (Or.inr ?_)
        rw [ite_eq_left ((hk _ _).2 hsk)]
        exact List.mem_filter.2 ⟨hxk, (hsu p x).2 hxb⟩
    · refine Or.inl (Or.inl (Or.inr ?_))
      rw [hf]
      simp only [hv, Bool.not_true, Bool.false_eq_true, ite_false]
      refine List.mem_filterMap.2 ⟨p, hp, ?_⟩
      rw [hm]
      have hn : (s.any fun q => inoAt fs.entries q == some m.ino) = false := by
        cases h : s.any fun q => inoAt fs.entries q == some m.ino
        · rfl
        · obtain ⟨q, hq, hi⟩ := List.any_eq_true.1 h
          exact absurd ⟨q, hq, by simpa using hi⟩ hh
      simp only [hn, Bool.false_eq_true, ite_false]
      exact hx
    · refine Or.inl (Or.inr ?_)
      simp only [hv, ite_true]
      refine List.mem_flatMap.2 ⟨p, hp, List.mem_flatMap.2 ⟨m, ?_, ?_⟩⟩
      · simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id]
        rcases hm with hm | hm
        · exact ⟨_, Or.inl rfl, hm⟩
        · exact ⟨_, Or.inr rfl, hm⟩
      · have hc : (!v.fileSiblingsOnly || decide (m.kind = .file)) = true := by
          rcases hfo with h | h <;> simp [h]
        rw [ite_eq_left hc]
        simp only [keys, List.mem_map, List.mem_filter, beq_iff_eq]
        exact ⟨e, ⟨he, hei⟩, hex⟩
    · refine Or.inr ?_
      simp only [hv, ite_true]
      refine List.mem_flatMap.2 ⟨p, hp, List.mem_filter.2 ⟨?_, by simp [hxp, hfold]⟩⟩
      rcases hk' with h1 | ⟨hsh, h1⟩
      · exact List.mem_append.2 (Or.inl h1)
      · exact List.mem_append.2 (Or.inr (by simp only [hsh, ite_true]; exact h1))

theorem scope_is_the_grown_seeds : ScopeIsTheGrownSeeds scope := by
  intro v sh fs b hc
  obtain ⟨k, -, he, -, -⟩ := fixpoint_stops_when_nothing_grows (grow v sh fs) (fuel sh fs (seeds v sh fs b))
    (seeds v sh fs b)
  exact ⟨k, he, fuel_suffices_to_reach_the_fixpoint v sh fs b hc⟩

theorem correct_is_the_watcher : CorrectIsTheWatcher correct := by
  simp [CorrectIsTheWatcher, correct]

theorem below_is_a_prefix : BelowIsAPrefix below := by
  intro p x
  rw [below, List.isPrefixOf_iff_prefix]
  exact ⟨fun ⟨s, hs⟩ => ⟨s, hs.symm⟩, fun ⟨s, hs⟩ => ⟨s, hs.symm⟩⟩

theorem folderOf_drops_the_name : FolderOfDropsTheName folderOf :=
  ⟨rfl, fun p n => by simp [folderOf]⟩

theorem moveUnder_swaps_the_prefix : MoveUnderSwapsThePrefix moveUnder := by
  intro src dst s
  simp [moveUnder]

theorem holders_are_the_paths_of_an_inode : HoldersAreThePathsOfAnInode holders := by
  intro t i
  refine ⟨by simp [holders, keys], fun p => ?_⟩
  simp [holders, keys]

theorem nlink_counts_every_link : NlinkCountsEveryLink nlink := by
  intro w i
  simp [nlink, holders, keys]

theorem comparable_forgets_folder_stamps : ComparableForgetsFolderStamps comparable := by
  intro m
  by_cases h : m.kind = .dir <;> simp [comparable, h]

theorem comparableTable_compares_every_entry : ComparableTableComparesEveryEntry comparableTable := by
  intro t p
  induction t with
  | nil => rfl
  | cons e es ih =>
    simp only [comparableTable, List.map_cons] at ih ⊢
    rw [find_cons, find_cons, ih]
    split <;> simp

theorem recordable_is_what_the_disk_shows : RecordableIsWhatTheDiskShows recordable := by
  refine ⟨fun d p m => ?_, fun d src dst => ?_, fun _ _ => rfl, fun d ws => ?_⟩
  · simp [recordable, Option.isSome_iff_exists]
  · simp [recordable, Option.isSome_iff_exists]
  · simp [recordable, Option.isSome_iff_exists]

theorem stampAll_stamps_the_inodes : StampAllStampsTheInodes stampAll := by
  intro t inos c
  refine ⟨?_, fun x => find_stampAll⟩
  simp [stampAll_as_map]

theorem parentIsFolder_reads_the_parent : ParentIsFolderReadsTheParent parentIsFolder := by
  intro d p
  simp only [parentIsFolder, Bool.or_eq_true, beq_iff_eq]
  rw [isKind_reads_the_kind]

theorem emptyFolder_has_nothing_below : EmptyFolderHasNothingBelow emptyFolder := by
  intro d p
  unfold emptyFolder
  rw [Bool.and_eq_true, isKind_reads_the_kind, Bool.not_eq_true', List.any_eq_false]
  apply and_congr Iff.rfl
  constructor
  · intro hb e he hs
    exact hb e.1 (List.mem_map_of_mem he) ((strictUnder_is_strictly_below p e.1).2 hs)
  · intro hb x hx h
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact hb e he ((strictUnder_is_strictly_below _ _).1 h)

theorem writeWorks_like_the_disk : WriteWorksLikeTheDisk writeWorks := by
  intro d p m
  have hk : isKind .dir (find d p) = false ↔ ∀ n, find d p = some n → n.kind ≠ .dir := by
    rw [Bool.eq_false_iff, Ne, isKind_reads_the_kind]
    constructor
    · intro h n hn hd
      exact h ⟨n, hn, hd⟩
    · rintro h ⟨n, hn, hd⟩
      exact h n hn hd
  unfold writeWorks
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.isEmpty_eq_false_iff, hk]
  constructor
  · rintro ⟨⟨⟨⟨hp, hf⟩, hn⟩, hm⟩, hi⟩
    exact ⟨hp, hf, hn, hm, hi⟩
  · rintro ⟨hp, hf, hn, hm, hi⟩
    exact ⟨⟨⟨⟨hp, hf⟩, hn⟩, hm⟩, hi⟩

theorem newInode_is_fresh_or_in_place : NewInodeIsFreshOrInPlace newInode := by
  intro d p m
  simp [newInode]

theorem renameWorks_like_the_disk : RenameWorksLikeTheDisk renameWorks := by
  intro d src dst
  have hu : (!strictUnder src dst) = true ↔ ¬ StrictlyBelow src dst := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, strictUnder_is_strictly_below]
  unfold renameWorks
  rw [Bool.and_eq_true, hu]
  apply and_congr Iff.rfl
  cases hs : find d src with
  | none => simp
  | some m =>
    cases hd : find d dst with
    | none => simp [List.isEmpty_eq_false_iff]
    | some n =>
      by_cases hk : m.kind = .dir
      · by_cases hn : n.kind = .dir <;> simp [hk, hn, isKind]
      · by_cases hn : n.kind = .dir <;> simp [hk, hn]

theorem writeOn_writes_every_link : WriteOnWritesEveryLink writeOn := by
  intro t p m c
  have hg : (fun e : Path × Meta => if e.2.ino == m.ino then (e.1, { m with cstamp := c m.ino }) else e) =
      (fun e => (e.1, if e.2.ino = m.ino then { m with cstamp := c m.ino } else e.2)) := by
    funext e
    by_cases h : e.2.ino = m.ino <;> simp [h]
  have hA : ∀ x, x ≠ p → find (stampAll ((t.filter (fun e => e.1 != p)).map
      (fun e => if e.2.ino == m.ino then (e.1, { m with cstamp := c m.ino }) else e))
      (((find t p).map (·.ino)).toList.filter (· != m.ino)) c) x =
      (find t x).map (fun n => if n.ino = m.ino then { m with cstamp := c m.ino }
        else if inoAt t p = some n.ino then { n with cstamp := c n.ino } else n) := by
    intro x hx
    rw [find_stampAll, hg, find_map_meta (g := fun n => if n.ino = m.ino then { m with cstamp := c m.ino } else n),
      find_filter_ne hx, Option.map_map]
    congr 1
    funext n
    by_cases hn : n.ino = m.ino
    · simp [hn]
    · have key : ∀ o : Option Meta, (if n.ino ∈ (o.map (·.ino)).toList.filter (· != m.ino) then
          { n with cstamp := c n.ino } else n) =
          (if o.map (·.ino) = some n.ino then { n with cstamp := c n.ino } else n) := by
        intro o
        cases o with
        | none => simp
        | some k =>
          by_cases hk : k.ino = n.ino
          · simp [hk, hn]
          · simp [hk, Ne.symm hk]
      simp only [Function.comp, hn, ite_false, inoAt]
      exact key (find t p)
  have hnone : find (stampAll ((t.filter (fun e => e.1 != p)).map
      (fun e => if e.2.ino == m.ino then (e.1, { m with cstamp := c m.ino }) else e))
      (((find t p).map (·.ino)).toList.filter (· != m.ino)) c) p = none := by
    rw [find_stampAll, hg, find_map_meta (g := fun n => if n.ino = m.ino then { m with cstamp := c m.ino } else n),
      find_filter_key (g := fun q => q != p)]
    simp
  refine ⟨?_, fun x hx => ?_⟩
  · simp only [writeOn]
    rw [find_append, hnone]
    simp [find_cons]
  · simp only [writeOn]
    rw [find_append, hA x hx]
    have hq : find [(p, { m with cstamp := c m.ino })] x = none := by
      rw [find_cons, ite_eq_right (Ne.symm hx)]
      rfl
    rw [hq]
    cases find t x <;> rfl

theorem renameOn_moves_the_tree : RenameOnMovesTheTree renameOn := by
  intro t src dst m c
  have hr : renameOn t src dst m c =
      stampAll (t.filter (fun e => !below src e.1 && !below dst e.1))
        (m.ino :: (t.filter (fun e => below dst e.1 && !below src e.1)).map (·.2.ino)) c ++
      movedPart t src dst { m with cstamp := c m.ino } := rfl
  have hrest : ∀ x, find (t.filter (fun e => !below src e.1 && !below dst e.1)) x =
      if (!below src x && !below dst x) = true then find t x else none := fun x =>
    find_filter_key (g := fun q => !below src q && !below dst q)
  refine ⟨fun h => ?_, fun s hs => ?_, fun x hs hd => ?_, fun x hs hd => ?_⟩
  · rw [hr, find_append, find_stampAll, hrest, find_movedPart_dst h]
    simp [below_self]
  · rw [hr, find_append, find_stampAll, hrest, find_movedPart_below hs]
    simp [below_append]
  · rw [hr, find_append, find_stampAll, hrest, find_movedPart_outside hd]
    simp [hs]
  · rw [hr, find_append, find_stampAll, hrest, find_movedPart_outside hd]
    simp only [hs, hd, Bool.not_false, Bool.and_self, ite_true]
    cases find t x with
    | none => rfl
    | some n =>
      simp only [Option.map_some, Option.some_or]
      congr 1
      have hc : n.ino ∈ m.ino :: (t.filter (fun e => below dst e.1 && !below src e.1)).map (·.2.ino) ↔
          (n.ino = m.ino ∨ (t.any fun e => below dst e.1 && !below src e.1 && e.2.ino == n.ino) = true) := by
        simp only [List.mem_cons, List.mem_map, List.mem_filter, List.any_eq_true, Bool.and_eq_true,
          beq_iff_eq]
        exact or_congr Iff.rfl ⟨fun ⟨e, ⟨he, hb⟩, hi⟩ => ⟨e, he, hb, hi⟩, fun ⟨e, he, hb, hi⟩ => ⟨e, ⟨he, hb⟩, hi⟩⟩
      by_cases h1 : n.ino = m.ino ∨ (t.any fun e => below dst e.1 && !below src e.1 && e.2.ino == n.ino) = true
      · rw [ite_eq_left (hc.2 h1), ite_eq_left h1]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h1 (hc.1 h))),
          ite_eq_right_of_eq_false _ _ (eq_false h1)]

theorem removeOn_removes_the_tree : RemoveOnRemovesTheTree removeOn := by
  intro t p c x
  simp only [removeOn, find_stampAll]
  rw [find_filter_key (g := fun q => !below p q)]
  constructor
  · intro h
    simp [h]
  · intro h
    simp only [h, Bool.not_false, ite_true]
    congr 1
    funext n
    have hc : n.ino ∈ (t.filter (fun e => below p e.1)).map (fun x => x.2.ino) ↔
        (t.any fun e => below p e.1 && e.2.ino == n.ino) = true := by
      simp only [List.mem_map, List.mem_filter, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact ⟨fun ⟨e, ⟨he, hb⟩, hi⟩ => ⟨e, he, hb, hi⟩, fun ⟨e, he, hb, hi⟩ => ⟨e, ⟨he, hb⟩, hi⟩⟩
    by_cases h1 : (t.any fun e => below p e.1 && e.2.ino == n.ino) = true
    · rw [ite_eq_left (hc.2 h1), ite_eq_left h1]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h1 (hc.1 h))),
        ite_eq_right_of_eq_false _ _ (eq_false h1)]

theorem applyWrite_writes_when_it_works : ApplyWriteWritesWhenItWorks applyWrite := fun _ _ _ => rfl

theorem applyOwn_follows_the_disk : ApplyOwnFollowsTheDisk applyOwn := by
  refine ⟨fun _ _ _ _ => rfl, fun d src dst c => ?_, fun d p c => ?_, fun _ _ _ => rfl⟩
  · simp only [applyOwn]
    cases hw : renameWorks d src dst <;> simp only [Bool.not_false, Bool.not_true, ite_true, ite_false,
      Bool.false_eq_true]
    cases find d src <;> simp only [Option.map_none, Option.map_some]
    split <;> next h => simp_all
  · simp only [applyOwn]

theorem ownInos_are_the_touched_inodes : OwnInosAreTheTouchedInodes ownInos := by
  intro sh i
  refine ⟨fun p m => by simp [ownInos], fun src dst => ?_, fun p => ?_, fun ws => by simp [ownInos]⟩ <;>
    simp only [ownInos, List.mem_map, List.mem_filter, Bool.or_eq_true, Prod.exists] <;>
    exact ⟨fun ⟨a, b, ⟨h1, h2⟩, h3⟩ => ⟨a, b, h1, h3, h2⟩, fun ⟨a, b, h1, h3, h2⟩ => ⟨a, b, ⟨h1, h2⟩, h3⟩⟩

theorem stepWith_follows_the_moment : StepWithFollowsTheMoment stepWith := by
  intro S R s
  refine ⟨fun _ => rfl, fun _ _ _ => rfl, fun op c look r t h => ?_, fun op c look r h => ?_⟩ <;>
    simp [stepWith, h]

theorem sameMeta_compares_inodes : SameMetaComparesInodes sameMeta := by
  intro v o n
  simp only [sameMeta]
  cases v.kindIdentity <;> simp

theorem inosOf_lists_every_inode : InosOfListsEveryInode inosOf := fun _ => rfl

theorem freeAt_is_an_empty_spot : FreeAtIsAnEmptySpot freeAt := by
  intro d p
  simp [freeAt, Option.isNone_iff_eq_none, and_assoc]

theorem metaOf_reads_a_link : MetaOfReadsALink metaOf := by
  intro d i m
  unfold metaOf
  cases h : d.find? (fun e => e.2.ino == i) with
  | some e =>
    left
    exact ⟨e, List.mem_of_find?_eq_some h, by simpa using List.find?_some h, rfl⟩
  | none =>
    right
    refine ⟨fun e he hi => ?_, rfl⟩
    have := List.find?_eq_none.1 h e he
    simp [hi] at this

theorem countIn_counts_the_file_links : CountInCountsTheFileLinks countIn := by
  intro t i
  simp [countIn, List.countP_eq_length_filter]

theorem onDisk_replaces_the_entries : OnDiskReplacesTheEntries onDisk := fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

theorem applyOp_changes_the_disk : ApplyOpChangesTheDisk applyOp := by
  intro w
  refine ⟨fun p m => ?_, fun i content k => ?_, fun p k => rfl, fun p k => ?_, fun src dst k => ?_,
    fun src k => ?_, fun dst m k => ?_, fun src dst k => rfl, fun p k => ?_, fun dst t k => ?_, rfl,
    fun i n k => ?_⟩
  · simp only [applyOp]
    by_cases h : freeAt w.fs.entries p = true ∧ m.ino ∉ inosOf w.fs.entries ∧ w.outside m.ino = 0
    · rw [ite_eq_left h]; simp_all
    · rw [ite_eq_right h]; simp_all
  · simp only [applyOp]
    by_cases h : ∃ e ∈ w.fs.entries, e.2.ino = i ∧ e.2.kind = .dir
    · rw [ite_eq_left h]; simp_all
    · rw [ite_eq_right h]; simp_all <;> exact h
  · simp only [applyOp]
    cases find w.fs.entries p with
    | none => rfl
    | some n =>
      dsimp only [Option.bind]
      by_cases h : n.kind = .dir ∧ ∃ e ∈ w.fs.entries, strictUnder p e.1 = true
      · rw [ite_eq_left h, ite_eq_left (by simpa [keys, List.any_map, List.any_eq_true, Function.comp_def] using h)]
      · rw [ite_eq_right h, ite_eq_right (by simpa [keys, List.any_map, List.any_eq_true, Function.comp_def] using h)]
  · simp only [applyOp]
    cases find w.fs.entries src <;> simp
  · simp only [applyOp]
    cases find w.fs.entries src <;> simp
  · simp only [applyOp]
    by_cases h1 : (metaOf w.fs.entries m.ino m).kind = .dir <;>
      by_cases h2 : freeAt w.fs.entries dst = true <;>
      by_cases h3 : w.outside m.ino = 0 <;> simp [h1, h2, h3]
  · simp only [applyOp]
    cases find w.fs.entries p <;> rfl
  · simp only [applyOp]
    cases find t [] with
    | none => rfl
    | some n =>
      have hm : (fun e : Path × Meta => (dst ++ e.1, if e.1.isEmpty then { metaOf w.fs.entries e.2.ino e.2 with cstamp := k }
          else metaOf w.fs.entries e.2.ino e.2)) = (fun e => (dst ++ e.1, if e.1 = [] then
          { metaOf w.fs.entries e.2.ino e.2 with cstamp := k } else metaOf w.fs.entries e.2.ino e.2)) := by
        funext e
        cases e.1 <;> rfl
      dsimp only [Option.bind]
      by_cases h : freeAt w.fs.entries dst = false ∨ ∃ e ∈ t, w.outside e.2.ino < countIn t e.2.ino
      · rw [ite_eq_left h, ite_eq_left (by simpa [List.any_eq_true] using h)]
      · rw [ite_eq_right h, ite_eq_right (by simpa [List.any_eq_true] using h), hm]
  · simp only [applyOp]
    by_cases h : w.outside i = 0 <;> simp [h]

theorem moment_world_is_the_disk_after : MomentWorldIsTheDiskAfter Moment.world := by
  refine ⟨fun d op look r w h => ?_, fun d op look r h => ?_, fun _ _ => rfl, fun d op c look r t h => ?_,
    fun d op c look r h => ?_⟩ <;> simp [Moment.world, h]

theorem worlds_list_every_disk : WorldsListEveryDisk worlds := fun _ => ⟨rfl, fun _ _ => rfl⟩

theorem runWith_takes_the_moments_in_order : RunWithTakesTheMomentsInOrder runWith :=
  fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩

end AnthologyWatch
