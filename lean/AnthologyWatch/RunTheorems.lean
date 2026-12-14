import AnthologyWatch.RunSpec
import AnthologyWatch.Describe
import AnthologyWatch.RunDescribe
import AnthologyWatch.Lemmas
import AnthologyWatch.RunLemmas
import AnthologyWatch.RunWellFormed
import AnthologyWatch.Theorems

namespace AnthologyWatch

private theorem contentAndFlagOf_restamp (m : Meta) (k : Nat) :
    contentAndFlagOf (restamp m k) = contentAndFlagOf m := by
  unfold contentAndFlagOf comparable restamp flagOf
  by_cases hk : m.kind = .dir
  · simp [hk]
  · simp [hk]

private theorem contentAndFlagOf_restampWith (d : Table) (p : Path) (m : Meta) :
    contentAndFlagOf (restampWith recording d p m) = contentAndFlagOf m := by
  unfold restampWith
  cases find d p with
  | none => rfl
  | some n =>
    simp only [recording, Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and]
    split
    · exact contentAndFlagOf_restamp m (n.cstamp / 2)
    · rfl

@[simp] private theorem restampWith_ino (d : Table) (p : Path) (m : Meta) :
    (restampWith recording d p m).ino = m.ino := by
  unfold restampWith
  cases find d p with
  | none => rfl
  | some n =>
    simp only [recording, Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and]
    split <;> rfl

@[simp] private theorem restampWith_kind (d : Table) (p : Path) (m : Meta) :
    (restampWith recording d p m).kind = m.kind := by
  unfold restampWith
  cases find d p with
  | none => rfl
  | some n =>
    simp only [recording, Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and]
    split <;> rfl

private theorem find_relink (r : Recording) (d t : Table) (inos : List Nat) (x : Path) :
    find (relink r d t inos) x =
      (find t x).map (fun m => if inos.contains m.ino then restampWith r d x m else m) := by
  induction t with
  | nil => rfl
  | cons e es ih =>
    simp only [relink, List.map_cons] at ih ⊢
    cases hc : inos.contains e.2.ino
    · simp only [Bool.false_eq_true, ite_false, find_cons]
      by_cases hx : e.1 = x
      · subst hx; simp only [ite_true, Option.map_some, hc, Bool.false_eq_true, ite_false]
      · rw [ite_eq_right hx, ite_eq_right hx, ih]
    · simp only [ite_true, find_cons]
      by_cases hx : e.1 = x
      · subst hx; simp only [ite_true, Option.map_some, hc]
      · rw [ite_eq_right hx, ite_eq_right hx, ih]

private theorem contentAndFlagAt_relink (d t : Table) (inos : List Nat) (x : Path) :
    contentAndFlagAt (relink recording d t inos) x = contentAndFlagAt t x := by
  simp only [contentAndFlagAt, find_relink, Option.map_map]
  cases find t x with
  | none => rfl
  | some m =>
    simp only [Option.map_some, Function.comp_def]
    split
    · rw [contentAndFlagOf_restampWith]
    · rfl

private theorem record_eq_of_recordable {sh d : Table} {op : Own} (h : recordable d op = true) :
    record sh d op = recordOnce recording sh d op := by
  simp [record, recordWith, recording, h]

private theorem recordWrite_recording (d sh : Table) (p : Path) (m : Meta) :
    recordWrite recording d sh p m =
      relink recording d
        ((sh.filter (fun e => e.1 != p)).map (fun e => if e.2.ino == m.ino then (e.1, restampWith recording d p m) else e))
        (((find sh p).map (·.ino)).toList.filter (· != m.ino)) ++ [(p, restampWith recording d p m)] := rfl

private theorem find_recordWrite_eq (d sh : Table) (p : Path) (m : Meta) :
    find (recordWrite recording d sh p m) p = some (restampWith recording d p m) := by
  rw [recordWrite_recording, find_append, find_relink]
  have hg : (fun e : Path × Meta => if e.2.ino == m.ino then (e.1, restampWith recording d p m) else e) =
      (fun e => (e.1, if e.2.ino = m.ino then restampWith recording d p m else e.2)) := by
    funext e; by_cases h : e.2.ino = m.ino <;> simp [h]
  rw [hg, find_map_meta (g := fun n => if n.ino = m.ino then restampWith recording d p m else n),
    find_filter_key (g := fun q => q != p)]
  simp [find_cons]

private theorem find_recordWrite_ne (d sh : Table) (p : Path) (m : Meta) {x : Path} (hx : x ≠ p) :
    find (recordWrite recording d sh p m) x =
      (find sh x).map (fun n =>
        if n.ino = m.ino then restampWith recording d p m
        else if inoAt sh p = some n.ino then restampWith recording d x n else n) := by
  rw [recordWrite_recording, find_append, find_relink]
  have hg : (fun e : Path × Meta => if e.2.ino == m.ino then (e.1, restampWith recording d p m) else e) =
      (fun e => (e.1, if e.2.ino = m.ino then restampWith recording d p m else e.2)) := by
    funext e; by_cases h : e.2.ino = m.ino <;> simp [h]
  rw [hg, find_map_meta (g := fun n => if n.ino = m.ino then restampWith recording d p m else n),
    find_filter_ne hx, Option.map_map]
  have hq : find [(p, restampWith recording d p m)] x = none := by
    rw [find_cons, ite_eq_right (Ne.symm hx)]; rfl
  rw [hq]
  cases hfx : find sh x with
  | none => rfl
  | some n =>
    simp only [Option.map_some, Option.or_none, Function.comp_def, Option.some.injEq]
    by_cases hn : n.ino = m.ino
    · simp only [hn, ite_true, restampWith_ino]
      have hnot : ((((find sh p).map (·.ino)).toList.filter (· != m.ino)).contains m.ino) = false := by
        simp
      rw [hnot]; rfl
    · simp only [hn, ite_false]
      cases hfp : find sh p with
      | none => simp [inoAt, hfp]
      | some k =>
        by_cases hk : k.ino = n.ino
        · simp [inoAt, hfp, hk, hn]
        · simp [inoAt, hfp, hk, Ne.symm hk]

private theorem inoAt_recordWrite (d sh : Table) (p : Path) (m : Meta) (x : Path) :
    inoAt (recordWrite recording d sh p m) x = if x = p then some m.ino else inoAt sh x := by
  by_cases hx : x = p
  · subst hx
    simp [inoAt, find_recordWrite_eq]
  · simp only [hx, ite_false, inoAt, find_recordWrite_ne d sh p m hx, Option.map_map]
    cases find sh x with
    | none => rfl
    | some n =>
      simp only [Option.map_some, Function.comp_def, Option.some.injEq]
      by_cases h1 : n.ino = m.ino
      · simp [h1]
      · simp only [h1, ite_false]
        by_cases h2 : Option.map (fun x => x.ino) (find sh p) = some n.ino <;>
          simp only [h2, ite_true, ite_false, restampWith_ino]

private theorem contentAndFlagAt_recordWrite_congr {d1 d2 t1 t2 : Table} {p : Path} {m : Meta}
    (h : ∀ x, contentAndFlagAt t1 x = contentAndFlagAt t2 x) (x : Path) :
    contentAndFlagAt (recordWrite recording d1 t1 p m) x =
      contentAndFlagAt (recordWrite recording d2 t2 p m) x := by
  by_cases hx : x = p
  · subst hx
    simp only [contentAndFlagAt, find_recordWrite_eq, Option.map_some, contentAndFlagOf_restampWith]
  · simp only [contentAndFlagAt, find_recordWrite_ne _ _ _ _ hx, Option.map_map]
    have hfx := h x
    simp only [contentAndFlagAt] at hfx
    cases h1 : find t1 x <;> cases h2 : find t2 x <;> simp [h1, h2] at hfx ⊢
    · next n1 n2 =>
      have hino : n1.ino = n2.ino := by
        have := congrArg Prod.fst hfx
        by_cases hk1 : n1.kind = .dir <;> by_cases hk2 : n2.kind = .dir <;>
          simp [contentAndFlagOf, comparable, hk1, hk2] at this <;> exact this
      simp only [hino]
      by_cases hnm : n2.ino = m.ino
      · simp [hnm, contentAndFlagOf_restampWith]
      · simp only [hnm, ite_false]
        split <;> split <;> simp [contentAndFlagOf_restampWith, hfx]

theorem own_operations_record_only_what_anthology_did : OwnRecordsOnlyWhatAnthologyDid record := by
  intro sh d d' op x hd hd'
  rw [record_eq_of_recordable hd, record_eq_of_recordable hd']
  cases op with
  | wrote p m =>
    exact contentAndFlagAt_recordWrite_congr (fun _ => rfl) x
  | removed p =>
    simp only [recordOnce]
    rw [contentAndFlagAt_relink, contentAndFlagAt_relink]
  | renamed src dst =>
    simp only [recordOnce]
    cases hs : find sh src with
    | none => rfl
    | some m =>
      simp only [contentAndFlagAt, find_append]
      have hrel : ∀ t D inos, (find (relink recording D t inos) x).map contentAndFlagOf =
          (find t x).map contentAndFlagOf := fun t D inos => contentAndFlagAt_relink D t inos x
      have hrel_isNone : ∀ t D inos, find (relink recording D t inos) x = none ↔ find t x = none := by
        intro t D inos; simp [find_relink]
      have hmov : ∀ l : Table, (find (l.map (fun e =>
            if e.1 = src then (dst, restampWith recording d dst m) else (moveUnder src dst e.1, e.2))) x).map
            contentAndFlagOf =
          (find (l.map (fun e =>
            if e.1 = src then (dst, restampWith recording d' dst m) else (moveUnder src dst e.1, e.2))) x).map
            contentAndFlagOf := by
        intro l
        induction l with
        | nil => rfl
        | cons e es ih =>
          simp only [List.map_cons]
          by_cases he : e.1 = src
          · simp only [he, ite_true, find_cons]
            by_cases hdx : dst = x
            · simp [hdx, contentAndFlagOf_restampWith]
            · simp [hdx, ih]
          · simp only [he, ite_false, find_cons]
            by_cases hmx : moveUnder src dst e.1 = x
            · simp [hmx]
            · simp [hmx, ih]
      cases hfr : find (sh.filter (fun e => !below src e.1 && !below dst e.1)) x with
      | none =>
        rw [(hrel_isNone _ d _).2 hfr, (hrel_isNone _ d' _).2 hfr]
        simp only [Option.none_or]
        exact hmov _
      | some n =>
        have hd1 : (find (relink recording d (sh.filter (fun e => !below src e.1 && !below dst e.1))
            (m.ino :: (sh.filter (fun e => below dst e.1 && !below src e.1)).map (·.2.ino))) x).isSome := by
          simp [find_relink, hfr]
        have hd2 : (find (relink recording d' (sh.filter (fun e => !below src e.1 && !below dst e.1))
            (m.ino :: (sh.filter (fun e => below dst e.1 && !below src e.1)).map (·.2.ino))) x).isSome := by
          simp [find_relink, hfr]
        cases h1 : find (relink recording d (sh.filter (fun e => !below src e.1 && !below dst e.1))
            (m.ino :: (sh.filter (fun e => below dst e.1 && !below src e.1)).map (·.2.ino))) x with
        | none => simp [h1] at hd1
        | some n1 =>
          cases h2 : find (relink recording d' (sh.filter (fun e => !below src e.1 && !below dst e.1))
              (m.ino :: (sh.filter (fun e => below dst e.1 && !below src e.1)).map (·.2.ino))) x with
          | none => simp [h2] at hd2
          | some n2 =>
            simp only [Option.some_or]
            have hc1 := hrel (sh.filter (fun e => !below src e.1 && !below dst e.1)) d
              (m.ino :: (sh.filter (fun e => below dst e.1 && !below src e.1)).map (·.2.ino))
            have hc2 := hrel (sh.filter (fun e => !below src e.1 && !below dst e.1)) d'
              (m.ino :: (sh.filter (fun e => below dst e.1 && !below src e.1)).map (·.2.ino))
            rw [h1] at hc1; rw [h2] at hc2
            exact hc1.trans hc2.symm
  | wroteAll ws =>
    change contentAndFlagAt (ws.foldl (fun t w => recordWrite recording (snapshot d (batchFolders sh ws)) t w.1 w.2) sh) x =
      contentAndFlagAt (ws.foldl (fun t w => recordWrite recording (snapshot d' (batchFolders sh ws)) t w.1 w.2) sh) x
    let D1 := snapshot d (batchFolders sh ws)
    let D2 := snapshot d' (batchFolders sh ws)
    suffices ∀ (rem : List (Path × Meta)) (t1 t2 : Table), (∀ y, contentAndFlagAt t1 y = contentAndFlagAt t2 y) →
        ∀ y, contentAndFlagAt (rem.foldl (fun t w => recordWrite recording D1 t w.1 w.2) t1) y =
             contentAndFlagAt (rem.foldl (fun t w => recordWrite recording D2 t w.1 w.2) t2) y by
      exact this ws sh sh (fun _ => rfl) x
    intro rem
    induction rem with
    | nil => intro t1 t2 ht y; exact ht y
    | cons w rem' ih =>
      intro t1 t2 ht y
      exact ih _ _ (contentAndFlagAt_recordWrite_congr ht) y

theorem own_operations_the_disk_does_not_show_are_not_recorded : OwnFailsLikeTheDisk record := by
  intro sh d op h
  simp [record, recordWith, recording, h]







private theorem find_recordWrite_untouched {d sh : Table} {p : Path} {m : Meta} {x : Path}
    (h : touchedByWrite sh p m x = false) :
    find (recordWrite recording d sh p m) x = find sh x := by
  simp only [touchedByWrite, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  obtain ⟨⟨hxp, hino⟩, hsame⟩ := h
  rw [find_recordWrite_ne d sh p m hxp]
  cases hfx : find sh x with
  | none => rfl
  | some n =>
    simp only [Option.map_some, Option.some.injEq]
    have hn1 : n.ino ≠ m.ino := by
      intro heq; apply hino; simp [inoAt, hfx, heq]
    have hn2 : inoAt sh p ≠ some n.ino := by
      intro heq
      rcases hsame with h1 | h1
      · simp [inoAt, hfx] at h1
      · apply h1; rw [heq]; simp [inoAt, hfx]
    simp [hn1, hn2]

theorem own_operations_leave_other_entries_alone : OwnLeavesOthersAlone record := by
  intro sh d op x h
  by_cases hrec : recordable d op = true
  · rw [record_eq_of_recordable hrec]
    cases op with
    | wrote p m =>
      exact find_recordWrite_untouched h
    | removed p =>
      simp only [touchedBy, Bool.or_eq_false_iff] at h
      obtain ⟨hnb, hni⟩ := h
      simp only [recordOnce, find_relink, find_filter_key (g := fun q => !below p q), hnb, Bool.not_false, ite_true]
      cases hfx : find sh x with
      | none => rfl
      | some n =>
        simp only [Option.map_some, Option.some.injEq]
        have hnot : (((sh.filter (fun e => below p e.1)).map (·.2.ino)).contains n.ino) = false := by
          rw [Bool.eq_false_iff]
          intro hc
          simp only [List.contains_iff_mem, List.mem_map, List.mem_filter] at hc
          obtain ⟨e, ⟨he, hb⟩, hei⟩ := hc
          simp only [inoAt, hfx, Option.map_some, Option.any_some, List.any_eq_false, List.mem_filter,
            beq_iff_eq, and_imp] at hni
          exact hni e he hb hei
        rw [hnot]; rfl
    | renamed src dst =>
      simp only [touchedBy, Bool.or_eq_false_iff] at h
      obtain ⟨⟨hns, hnd⟩, hni⟩ := h
      simp only [recordOnce]
      cases hs : find sh src with
      | none =>
        rw [find_filter_key (g := fun q => !below src q && !below dst q)]
        simp [hns, hnd]
      | some m =>
        rw [find_append, find_relink, find_filter_key (g := fun q => !below src q && !below dst q)]
        simp only [hns, hnd, Bool.not_false, Bool.and_self, ite_true]
        have hmov : find ((sh.filter (fun e => below src e.1)).map (fun e =>
            if e.1 = src then (dst, restampWith recording d dst m) else (moveUnder src dst e.1, e.2))) x = none := by
          apply find_none_iff.2
          simp only [keys, List.mem_map, List.mem_filter, not_exists, not_and]
          rintro _ ⟨e, ⟨_, hbs⟩, rfl⟩ hkey
          split at hkey
          · subst hkey; simp [below_self] at hnd
          · obtain ⟨r, hr⟩ := (below_iff _ _).1 hbs
            rw [hr, moveUnder_append] at hkey
            subst hkey
            simp [below_append] at hnd
        rw [hmov]
        cases hfx : find sh x with
        | none => rfl
        | some n =>
          simp only [Option.map_some, Option.some_or, Option.some.injEq]
          simp only [inoAt, hfx, Option.map_some, Option.any_some, List.any_eq_false, List.mem_filter,
            Bool.or_eq_true, beq_iff_eq, and_imp] at hni
          have hnm : m.ino ≠ n.ino :=
            hni (src, m) (find_some_mem hs) (Or.inl (below_self src))
          have hnot : ((m.ino :: (sh.filter (fun e => below dst e.1 && !below src e.1)).map (·.2.ino)).contains n.ino) = false := by
            rw [Bool.eq_false_iff]
            intro hc
            simp only [List.contains_iff_mem, List.mem_cons, List.mem_map, List.mem_filter,
              Bool.and_eq_true] at hc
            rcases hc with hc | ⟨e, ⟨he, hbd, _⟩, hei⟩
            · exact hnm hc.symm
            · exact hni e he (Or.inr hbd) hei
          rw [hnot]; rfl
    | wroteAll ws =>
      simp only [touchedBy, List.any_eq_false] at h
      have h' : ∀ w ∈ ws, touchedByWrite sh w.1 w.2 x = false :=
        fun w hw => Bool.eq_false_iff.2 (h w hw)
      change find (ws.foldl (fun t w => recordWrite recording (snapshot d (batchFolders sh ws)) t w.1 w.2) sh) x = find sh x
      let D := snapshot d (batchFolders sh ws)
      suffices ∀ (rem : List (Path × Meta)) (t : Table),
          (∀ w ∈ rem, touchedByWrite sh w.1 w.2 x = false) →
          find t x = find sh x →
          (∀ n, find sh x = some n → ∀ w ∈ rem, inoAt t w.1 ≠ some n.ino) →
          find (rem.foldl (fun t w => recordWrite recording D t w.1 w.2) t) x = find sh x by
        apply this ws sh h' rfl
        intro n hfx w hw heq
        have htw := h' w hw
        simp only [touchedByWrite, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at htw
        rcases htw.2 with h1 | h1
        · simp [inoAt, hfx] at h1
        · exact h1 (by rw [heq]; simp [inoAt, hfx])
      intro rem
      induction rem with
      | nil => intro t _ htx _; exact htx
      | cons w rem' ih =>
        intro t hrem htx hti
        have htw := hrem w List.mem_cons_self
        have htw' : touchedByWrite t w.1 w.2 x = false := by
          simp only [touchedByWrite, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at htw ⊢
          refine ⟨⟨htw.1.1, ?_⟩, ?_⟩
          · simp only [inoAt, htx]; exact htw.1.2
          · cases hfx : find sh x with
            | none => left; simp [inoAt, htx, hfx]
            | some n =>
              right
              have hne := hti n hfx w List.mem_cons_self
              simp [inoAt, htx, hfx]
              exact Ne.symm hne
        have htx' : find (recordWrite recording D t w.1 w.2) x = find sh x := by
          rw [find_recordWrite_untouched htw', htx]
        apply ih _ (fun u hu => hrem u (List.mem_cons_of_mem _ hu)) htx'
        intro n hfx u hu heq
        rw [inoAt_recordWrite] at heq
        split at heq
        · simp only [Option.some.injEq] at heq
          simp only [touchedByWrite, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at htw
          exact htw.1.2 (by simp [inoAt, hfx, heq])
        · exact hti n hfx u (List.mem_cons_of_mem _ hu) heq
  · have hfalse : recordable d op = false := Bool.eq_false_iff.2 hrec
    rw [own_operations_the_disk_does_not_show_are_not_recorded sh d op hfalse]

private theorem mem_batchFolders_of_write (sh : Table) (ws : List (Path × Meta)) {w : Path × Meta}
    (hw : w ∈ ws) : folderOf w.1 ∈ batchFolders sh ws := by
  simp only [batchFolders, batchFoldersWith, recording, ite_true, mem_dedup, List.mem_map, List.mem_append]
  exact ⟨w.1, Or.inl ⟨w, hw, rfl⟩, rfl⟩

private theorem mem_batchFolders_of_linked (sh : Table) (ws : List (Path × Meta)) {x : Path} {m : Meta}
    (hx : (x, m) ∈ sh) (hino : (∃ w ∈ ws, w.2.ino = m.ino) ∨ ∃ w ∈ ws, inoAt sh w.1 = some m.ino) :
    folderOf x ∈ batchFolders sh ws := by
  simp only [batchFolders, batchFoldersWith, recording, ite_true, mem_dedup, List.mem_map, List.mem_append]
  refine ⟨x, Or.inr ?_, rfl⟩
  simp only [linkedTo, keys, List.mem_map, List.mem_filter, List.contains_iff_mem, List.mem_append,
    List.mem_filterMap]
  refine ⟨(x, m), ⟨hx, ?_⟩, rfl⟩
  rcases hino with ⟨w, hw, hi⟩ | ⟨w, hw, hi⟩
  · exact Or.inr ⟨w, hw, hi⟩
  · exact Or.inl ⟨w, hw, hi⟩

private theorem find_snapshot_eq {d : Table} {fs : List Path} {x : Path} (h : folderOf x ∈ fs) :
    find (snapshot d fs) x = find d x := by
  simp only [snapshot, find_filter_key (g := fun q => fs.contains (folderOf q))]
  simp [h]

theorem a_batch_of_own_writes_is_recorded_as_one_after_another : BatchIsOneAfterAnother record := by
  intro sh d ws hrec
  rw [record_eq_of_recordable hrec]
  change SameTable
    (ws.foldl (fun t w => recordWrite recording (snapshot d (batchFolders sh ws)) t w.1 w.2) sh)
    (ws.foldl (fun t w => record t d (.wrote w.1 w.2)) sh)
  have hrec_each : ∀ w ∈ ws, recordable d (.wrote w.1 w.2) = true := by
    simp only [recordable, List.all_eq_true] at hrec ⊢
    exact hrec
  let F := batchFolders sh ws
  let listed := snapshot d F
  suffices ∀ (rem : List (Path × Meta)) (t1 t2 : Table),
      (∀ w ∈ rem, w ∈ ws) →
      SameTable t1 t2 →
      (∀ y i, inoAt t1 y = some i → (∃ w ∈ ws, w.1 = y) ∨ inoAt sh y = some i) →
      (∀ y i, inoAt t1 y = some i → (∃ w ∈ ws, w.2.ino = i) ∨ inoAt sh y = some i) →
      SameTable (rem.foldl (fun t w => recordWrite recording listed t w.1 w.2) t1)
                (rem.foldl (fun t w => record t d (.wrote w.1 w.2)) t2) by
    exact this ws sh sh (fun _ h => h) (fun _ => rfl) (fun _ _ h => Or.inr h) (fun _ _ h => Or.inr h)
  intro rem
  induction rem with
  | nil => intro t1 t2 _ hs _ _; exact hs
  | cons w rem' ih =>
    intro t1 t2 hsub hs hp1 hp2
    have hw : w ∈ ws := hsub w List.mem_cons_self
    have hrw : record t2 d (.wrote w.1 w.2) = recordWrite recording d t2 w.1 w.2 :=
      record_eq_of_recordable (hrec_each w hw)
    rw [List.foldl_cons, List.foldl_cons, hrw]
    have hstep : SameTable (recordWrite recording listed t1 w.1 w.2) (recordWrite recording d t2 w.1 w.2) := by
      intro x
      by_cases hx : x = w.1
      · subst hx
        rw [find_recordWrite_eq, find_recordWrite_eq]
        congr 1
        unfold restampWith
        rw [find_snapshot_eq (mem_batchFolders_of_write sh ws hw)]
      · rw [find_recordWrite_ne _ _ _ _ hx, find_recordWrite_ne _ _ _ _ hx, hs x]
        have hino_eq : inoAt t1 w.1 = inoAt t2 w.1 := by simp [inoAt, hs w.1]
        rw [hino_eq]
        cases hfx : find t2 x with
        | none => rfl
        | some n =>
          simp only [Option.map_some, Option.some.injEq]
          by_cases hnm : n.ino = w.2.ino
          · simp only [hnm, ite_true]
            unfold restampWith
            rw [find_snapshot_eq (mem_batchFolders_of_write sh ws hw)]
          · simp only [hnm, ite_false]
            by_cases hwp : inoAt t2 w.1 = some n.ino
            · simp only [hwp, ite_true]
              unfold restampWith
              have hfx1 : inoAt t1 x = some n.ino := by simp [inoAt, hs x, hfx]
              have hfw1 : inoAt t1 w.1 = some n.ino := hino_eq.trans hwp
              have hmemF : folderOf x ∈ F := by
                rcases hp1 x n.ino hfx1 with ⟨w', hw', rfl⟩ | hshx
                · exact mem_batchFolders_of_write sh ws hw'
                · cases hfsh : find sh x with
                  | none => simp [inoAt, hfsh] at hshx
                  | some msh =>
                    have hmsh_ino : msh.ino = n.ino := by simpa [inoAt, hfsh] using hshx
                    apply mem_batchFolders_of_linked sh ws (find_some_mem hfsh)
                    rcases hp2 w.1 n.ino hfw1 with ⟨w', hw', hi⟩ | hshw
                    · exact Or.inl ⟨w', hw', hi.trans hmsh_ino.symm⟩
                    · exact Or.inr ⟨w, hw, hshw.trans (congrArg some hmsh_ino.symm)⟩
              rw [find_snapshot_eq hmemF]
            · simp [hwp]
    apply ih _ _ (fun u hu => hsub u (List.mem_cons_of_mem _ hu)) hstep
    · intro y i hy
      rw [inoAt_recordWrite] at hy
      split at hy
      · next heq => exact Or.inl ⟨w, hw, heq.symm⟩
      · exact hp1 y i hy
    · intro y i hy
      rw [inoAt_recordWrite] at hy
      split at hy
      · simp only [Option.some.injEq] at hy
        exact Or.inl ⟨w, hw, hy⟩
      · exact hp2 y i hy

theorem a_batch_of_own_writes_lists_each_folder_once : ListsEachFolderOnce record batchFolders := by
  intro sh ws
  refine ⟨nodup_dedup _, fun f hf => ?_, fun d d' heq => ?_⟩
  · simp only [batchFolders, batchFoldersWith, recording, ite_true, mem_dedup, List.mem_map, List.mem_append] at hf
    obtain ⟨x, hx, rfl⟩ := hf
    refine ⟨x, ?_, rfl⟩
    rcases hx with ⟨w, hw, rfl⟩ | hx
    · exact Or.inl ⟨w, hw, rfl⟩
    · right
      simp only [linkedTo, keys, List.mem_map, List.mem_filter, List.contains_iff_mem, List.mem_append,
        List.mem_filterMap] at hx
      obtain ⟨⟨y, m⟩, ⟨hm, hino⟩, rfl⟩ := hx
      refine ⟨m, hm, ?_⟩
      rcases hino with ⟨w, hw, hi⟩ | ⟨w, hw, hi⟩
      · exact ⟨w, hw, Or.inr hi⟩
      · exact ⟨w, hw, Or.inl hi.symm⟩
  · have hsnap : snapshot d (batchFolders sh ws) = snapshot d' (batchFolders sh ws) := heq
    have hrec : recordable d (.wroteAll ws) = recordable d' (.wroteAll ws) := by
      apply Bool.eq_iff_iff.2
      simp only [recordable, List.all_eq_true]
      constructor <;> intro h w hw
      · have h1 := h w hw
        rw [← find_snapshot_eq (mem_batchFolders_of_write sh ws hw), hsnap,
          find_snapshot_eq (mem_batchFolders_of_write sh ws hw)] at h1
        exact h1
      · have h1 := h w hw
        rw [← find_snapshot_eq (mem_batchFolders_of_write sh ws hw), ← hsnap,
          find_snapshot_eq (mem_batchFolders_of_write sh ws hw)] at h1
        exact h1
    by_cases hr : recordable d (.wroteAll ws) = true
    · have hr' : recordable d' (.wroteAll ws) = true := hrec ▸ hr
      rw [record_eq_of_recordable hr, record_eq_of_recordable hr']
      change ws.foldl (fun t w => recordWrite recording (snapshot d (batchFolders sh ws)) t w.1 w.2) sh =
        ws.foldl (fun t w => recordWrite recording (snapshot d' (batchFolders sh ws)) t w.1 w.2) sh
      rw [hsnap]
    · have hf : recordable d (.wroteAll ws) = false := Bool.eq_false_iff.2 hr
      have hf' : recordable d' (.wroteAll ws) = false := hrec ▸ hf
      rw [own_operations_the_disk_does_not_show_are_not_recorded sh d _ hf,
          own_operations_the_disk_does_not_show_are_not_recorded sh d' _ hf']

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

theorem only_inodes_missing_links_are_doubted : DoubtsOnlyMissingLinks settle := by
  intro w d b i hi
  simp only [settle, settleWith, fixed, ite_true, doubtWith, Bool.false_or, List.mem_filter,
    Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hi
  obtain ⟨_, hne, hlt⟩ := hi
  cases hh : holders (normalise w.table d.fs (widen fixed w d b)).shadow i with
  | nil => exact absurd hh hne
  | cons x xs =>
    have hx : x ∈ holders (normalise w.table d.fs (widen fixed w d b)).shadow i := by
      rw [hh]; exact List.mem_cons_self
    simp only [holders, keys, List.mem_map, List.mem_filter, beq_iff_eq] at hx
    obtain ⟨⟨y, m⟩, ⟨hm, hino⟩, rfl⟩ := hx
    refine ⟨y, m, hm, hino, ?_⟩
    simpa [settle, settleWith, fixed, holders, keys, nlink] using hlt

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

private theorem grow_v_props (v : Variant) (sh : Table) (fs : Fs) (s : List Path) :
    (grow v sh fs s).Nodup ∧ (∀ x ∈ grow v sh fs s, wanted x = true) ∧
      ((∀ x ∈ s, wanted x = true) → s ⊆ grow v sh fs s) := by
  obtain ⟨hnd, hmem⟩ := grow_adds_what_the_rules_name v sh fs s
  exact ⟨hnd, fun x hx => (hmem x).1 hx |>.1, fun hw x hx => (hmem x).2 ⟨hw x hx, Or.inl hx⟩⟩

private theorem grows_cases {v : Variant} {sh : Table} {fs : Fs} {s : List Path} {x : Path}
    (hloc : LocateSound fs) (h : Grows v sh fs s x) :
    (∃ p ∈ s, x ∈ properAncestors p) ∨ x ∈ keys fs.entries ∨ x ∈ keys sh := by
  rcases h with ⟨_, p, hp, hx0, hxb⟩ | ⟨_, p, hp, _, _, ⟨_, hx⟩ | ⟨_, hx⟩⟩ |
      ⟨_, f, hf, p, hp, m, _, _, hx⟩ | ⟨_, p, hp, m, _, _, e, he, rfl, _⟩ |
      ⟨_, p, hp, _, _, hx | ⟨_, hx⟩⟩
  · exact Or.inl ⟨p, hp, (properAncestors_are_the_folders_above p).2 x |>.2 ⟨hx0, hxb⟩⟩
  · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr hx)
  · exact Or.inr (Or.inl (located_mem_keys hloc hf hx))
  · exact Or.inr (Or.inr (mem_keys_of_mem he))
  · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr hx)

private theorem treeClosed_take_any {t : Table} (ht : treeClosed t = true) :
    ∀ n (y : Path) (m : Meta), y.length = n → (y, m) ∈ t → ∀ k, 0 < k → k < y.length →
      ∃ m', find t (y.take k) = some m' ∧ m'.kind = .dir := by
  intro n
  induction n with
  | zero => intro y m hy _ k hk0 hk; omega
  | succ n ih =>
    intro y m hy hm k hk0 hk
    unfold treeClosed at ht
    rw [List.all_eq_true] at ht
    have h1 := ht _ hm
    simp only [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with h1 | h1
    · omega
    · obtain ⟨m', hm', hdir⟩ := isKind_dir h1
      have hdl : y.dropLast = y.take (y.length - 1) := List.dropLast_eq_take
      by_cases hkl : k = y.length - 1
      · subst hkl
        rw [← hdl]
        exact ⟨m', hm', hdir⟩
      · have hmem := find_some_mem hm'
        have hlen : y.dropLast.length = n := by simp; omega
        have := ih y.dropLast m' hlen hmem k hk0 (by simp; omega)
        rw [hdl, List.take_take] at this
        rw [show min k (y.length - 1) = k by omega] at this
        exact this

private theorem ancestor_mem_keys_any {t : Table} (ht : treeClosed t = true)
    {x y : Path} (hy : y ∈ keys t) (hx : x ∈ properAncestors y) :
    ∃ m', find t x = some m' ∧ m'.kind = .dir := by
  obtain ⟨m, hm⟩ := mem_keys.1 hy
  obtain ⟨k, hk0, hk, rfl⟩ := mem_properAncestors.1 hx
  exact treeClosed_take_any ht _ y m rfl hm k hk0 hk

private theorem grows_fixpoint_of_no_new_K {v : Variant} {sh : Table} {fs : Fs} {s : List Path}
    (hloc : LocateSound fs) (hinj : ∀ a b, fs.fold a = fs.fold b → a = b)
    (hw : ∀ x ∈ s, wanted x = true)
    (hno : ∀ x ∈ grow v sh fs s, x ∈ keys fs.entries ∨ x ∈ keys sh → x ∈ s) :
    grow v sh fs (grow v sh fs s) ⊆ grow v sh fs s := by
  intro x hx
  have hmem := (grow_adds_what_the_rules_name v sh fs (grow v sh fs s)).2 x |>.1 hx
  rcases hmem.2 with hx' | hg
  · exact hx'
  · refine (grow_adds_what_the_rules_name v sh fs s).2 x |>.2 ⟨hmem.1, Or.inr ?_⟩
    rcases hg with ⟨hv, p, hp, hx0, hxb⟩ | ⟨hv, p, hp, hno_so, hxb, hk⟩ |
        ⟨hv, f, hf, p, hp, m, hm, hh, hfx⟩ | ⟨hv, p, hp, m, hm, hfo, e, he, hex, hei⟩ |
        ⟨hv, p, hp, hxp, hfold, hk⟩
    · left
      by_cases hps : p ∈ s
      · exact ⟨hv, p, hps, hx0, hxb⟩
      · have hpg := ((grow_adds_what_the_rules_name v sh fs s).2 p).1 hp
        rcases hpg.2 with hps' | hpg'
        · exact absurd hps' hps
        · rcases grows_cases hloc hpg' with ⟨q, hqs, hpq⟩ | hpk | hpk
          · have hxpq : StrictlyBelow x q := by
              have h1 := ((properAncestors_are_the_folders_above q).2 p).1 hpq |>.2
              obtain ⟨s1, hs1, rfl⟩ := hxb
              obtain ⟨s2, hs2, rfl⟩ := h1
              exact ⟨s1 ++ s2, by simp [hs1], by simp [List.append_assoc]⟩
            exact ⟨hv, q, hqs, hx0, hxpq⟩
          · exact absurd (hno p hp (Or.inl hpk)) hps
          · exact absurd (hno p hp (Or.inr hpk)) hps
    · right; left
      have hps : p ∈ s := by
        apply hno p hp
        rcases hk with ⟨⟨n, hn, _⟩, _⟩ | ⟨⟨o, ho, _⟩, _⟩
        · exact Or.inl (mem_keys.2 ⟨n, find_some_mem hn⟩)
        · exact Or.inr (mem_keys.2 ⟨o, find_some_mem ho⟩)
      exact ⟨hv, p, hps, hno_so, hxb, hk⟩
    · right; right; left
      have hps : p ∈ s := hno p hp (Or.inr (mem_keys.2 ⟨m, find_some_mem hm⟩))
      have hsub := (grow_v_props v sh fs s).2.2 hw
      exact ⟨hv, f, hf, p, hps, m, hm, fun ⟨q, hqs, hqi⟩ => hh ⟨q, hsub hqs, hqi⟩, hfx⟩
    · right; right; right; left
      have hps : p ∈ s := by
        apply hno p hp
        rcases hm with hm | hm
        · exact Or.inr (mem_keys.2 ⟨m, find_some_mem hm⟩)
        · exact Or.inl (mem_keys.2 ⟨m, find_some_mem hm⟩)
      exact ⟨hv, p, hps, m, hm, hfo, e, he, hex, hei⟩
    · exfalso
      apply hxp
      clear hx hmem hxp hk hp
      induction x generalizing p with
      | nil => cases p <;> simp at hfold ⊢
      | cons a as ih =>
        cases p with
        | nil => simp at hfold
        | cons b bs =>
          simp only [List.map_cons, List.cons.injEq] at hfold
          rw [hinj a b hfold.1, ih bs hfold.2]

private theorem fixpoint_closed_inj {v : Variant} {sh : Table} {fs : Fs}
    (hloc : LocateSound fs) (hinj : ∀ a b, fs.fold a = fs.fold b → a = b) :
    ∀ n s, s.Nodup → (∀ x ∈ s, wanted x = true) →
      (keys fs.entries ++ keys sh).length + 1 ≤
        n + (s.filter (fun x => (keys fs.entries ++ keys sh).contains x)).length →
      grow v sh fs (fixpoint (grow v sh fs) n s) ⊆ fixpoint (grow v sh fs) n s
  | 0, s, hnd, _, hle => by
    exfalso
    have hsub : s.filter (fun x => (keys fs.entries ++ keys sh).contains x) ⊆ keys fs.entries ++ keys sh := by
      intro x hx
      simpa [List.mem_filter] using (List.mem_filter.1 hx).2
    have h1 := List.Nodup.length_le_of_subset (hnd.filter _) hsub
    omega
  | n + 1, s, hnd, hw, hle => by
    unfold fixpoint
    dsimp only
    obtain ⟨gnd, gw, gsub⟩ := grow_v_props v sh fs s
    have hsub := gsub hw
    split <;> rename_i heq
    · simp only [beq_iff_eq] at heq
      exact subset_of_nodup_length hnd hsub gnd (by omega)
    · by_cases hnew : ∃ y ∈ grow v sh fs s, (y ∈ keys fs.entries ∨ y ∈ keys sh) ∧ y ∉ s
      · obtain ⟨y, hy, hyK, hyns⟩ := hnew
        have hlen_lt : (s.filter (fun x => (keys fs.entries ++ keys sh).contains x)).length <
            ((grow v sh fs s).filter (fun x => (keys fs.entries ++ keys sh).contains x)).length := by
          have hy_not : y ∉ s.filter (fun x => (keys fs.entries ++ keys sh).contains x) :=
            fun h => hyns (List.mem_filter.1 h).1
          have hnd' : (y :: s.filter (fun x => (keys fs.entries ++ keys sh).contains x)).Nodup :=
            List.nodup_cons.2 ⟨hy_not, hnd.filter _⟩
          have hsub' : y :: s.filter (fun x => (keys fs.entries ++ keys sh).contains x) ⊆
              (grow v sh fs s).filter (fun x => (keys fs.entries ++ keys sh).contains x) := by
            intro z hz
            rcases List.mem_cons.1 hz with rfl | hz
            · exact List.mem_filter.2 ⟨hy, by simpa [List.contains_iff_mem] using hyK⟩
            · obtain ⟨hzs, hzk⟩ := List.mem_filter.1 hz
              exact List.mem_filter.2 ⟨hsub hzs, hzk⟩
          have h2 := List.Nodup.length_le_of_subset hnd' hsub'
          simp only [List.length_cons] at h2
          omega
        exact fixpoint_closed_inj hloc hinj n (grow v sh fs s) gnd gw (by omega)
      · have hno : ∀ x ∈ grow v sh fs s, x ∈ keys fs.entries ∨ x ∈ keys sh → x ∈ s := by
          intro x hx hxk
          by_cases hxs : x ∈ s
          · exact hxs
          · exact absurd ⟨x, hx, hxk, hxs⟩ hnew
        have hfp : grow v sh fs (grow v sh fs s) ⊆ grow v sh fs s :=
          grows_fixpoint_of_no_new_K hloc hinj hw hno
        have hfp_sub := (grow_v_props v sh fs (grow v sh fs s)).2.2 gw
        have hfp_len : (grow v sh fs (grow v sh fs s)).length = (grow v sh fs s).length := by
          have h1 := List.Nodup.length_le_of_subset gnd hfp_sub
          have h2 := List.Nodup.length_le_of_subset (grow_v_props v sh fs (grow v sh fs s)).1 hfp
          omega
        cases n with
        | zero => exact hfp
        | succ m =>
          unfold fixpoint
          dsimp only
          simp [hfp_len, hfp]

theorem fuel_suffices_to_reach_the_fixpoint : FuelSuffices fuel := by
  intro v sh fs b ⟨hloc, hcond⟩ x
  have hseeds_nd : (seeds v sh fs b).Nodup := (seeds_are_the_seeded_paths v sh fs b).1
  have hseeds_w : ∀ y ∈ seeds v sh fs b, wanted y = true := fun y hy =>
    (seeded_is_what_the_batch_names v sh fs b y).1 ((seeds_are_the_seeded_paths v sh fs b).2 y |>.1 hy) |>.1
  have hfp_w : ∀ y ∈ fixpoint (grow v sh fs) (fuel sh fs (seeds v sh fs b)) (seeds v sh fs b),
      wanted y = true :=
    fixpoint_inv (grow v sh fs) (fun s => ∀ y ∈ s, wanted y = true)
      (fun s _ => (grow_v_props v sh fs s).2.1) _ _ hseeds_w
  refine ⟨fun hx => ?_, fun hx => (grow_v_props v sh fs _).2.2 hfp_w hx⟩
  rcases hcond with ⟨hst, hdt⟩ | hinj
  · obtain ⟨s0, hs0⟩ : ∃ s0, s0 = seeds v sh fs b := ⟨_, rfl⟩
    let U := s0 ++ s0.flatMap properAncestors ++ keys fs.entries ++ keys sh
    have hanc : ∀ y ∈ U, ∀ z ∈ properAncestors y, z ∈ U := by
      intro y hy z hz
      simp only [U, List.mem_append, List.mem_flatMap] at hy ⊢
      rcases hy with ((hy | ⟨w, hw, hy⟩) | hy) | hy
      · exact Or.inl (Or.inl (Or.inr ⟨y, hy, hz⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨w, hw, properAncestors_trans hz hy⟩))
      · obtain ⟨m, hm, _⟩ := ancestor_mem_keys_any hdt hy hz
        exact Or.inl (Or.inr (mem_keys.2 ⟨m, find_some_mem hm⟩))
      · obtain ⟨m, hm, _⟩ := ancestor_mem_keys_any hst hy hz
        exact Or.inr (mem_keys.2 ⟨m, find_some_mem hm⟩)
    let Q : List Path → Prop := fun s => s.Nodup ∧ (∀ y ∈ s, wanted y = true) ∧ s ⊆ U
    have hQ : ∀ s, Q s → Q (grow v sh fs s) := by
      rintro s ⟨h1, h2, h3⟩
      obtain ⟨g1, g2, _⟩ := grow_v_props v sh fs s
      refine ⟨g1, g2, fun z hz => ?_⟩
      rcases ((grow_adds_what_the_rules_name v sh fs s).2 z).1 hz |>.2 with hz' | hg
      · exact h3 hz'
      · rcases grows_cases hloc hg with ⟨p, hp, hzp⟩ | hzk | hzk
        · exact hanc p (h3 hp) z hzp
        · simp [U, hzk]
        · simp [U, hzk]
    have hsub : ∀ s, Q s → s ⊆ grow v sh fs s := fun s h => (grow_v_props v sh fs s).2.2 h.2.1
    have hB : ∀ s, Q s → s.length ≤ U.length := fun s h => List.Nodup.length_le_of_subset h.1 h.2.2
    have hQ0 : Q s0 := ⟨hs0 ▸ hseeds_nd, hs0 ▸ hseeds_w, fun y hy => by simp [U, hy]⟩
    have hcl := fixpoint_closed (grow v sh fs) Q U.length hQ hsub (fun s h => h.1) hB
      (fuel sh fs s0) s0 hQ0 (by simp only [fuel, U, keys, List.length_append, List.length_map]; omega)
    rw [← hs0] at hx ⊢
    exact hcl hx
  · exact fixpoint_closed_inj hloc hinj (fuel sh fs (seeds v sh fs b)) (seeds v sh fs b)
      hseeds_nd hseeds_w (by simp only [fuel, keys, List.length_append, List.length_map]; omega) hx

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
  refine ⟨fun d p m => ?_, fun d src dst => ?_, fun d p => by simp [recordable], fun d ws => ?_⟩
  · simp [recordable, Option.isSome_iff_exists]
  · simp [recordable, Option.isSome_iff_exists, and_assoc]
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
  have hg : (fun e : Path × Meta => if e.2.ino == m.ino then (e.1, restamp m (c m.ino)) else e) =
      (fun e => (e.1, if e.2.ino = m.ino then restamp m (c m.ino) else e.2)) := by
    funext e
    by_cases h : e.2.ino = m.ino <;> simp [h]
  have hA : ∀ x, x ≠ p → find (stampAll ((t.filter (fun e => e.1 != p)).map
      (fun e => if e.2.ino == m.ino then (e.1, restamp m (c m.ino)) else e))
      (((find t p).map (·.ino)).toList.filter (· != m.ino)) c) x =
      (find t x).map (fun n => if n.ino = m.ino then restamp m (c m.ino)
        else if inoAt t p = some n.ino then restamp n (c n.ino) else n) := by
    intro x hx
    rw [find_stampAll, hg, find_map_meta (g := fun n => if n.ino = m.ino then restamp m (c m.ino) else n),
      find_filter_ne hx, Option.map_map]
    congr 1
    funext n
    by_cases hn : n.ino = m.ino
    · simp [hn]
    · have key : ∀ o : Option Meta, (if n.ino ∈ (o.map (·.ino)).toList.filter (· != m.ino) then
          restamp n (c n.ino) else n) =
          (if o.map (·.ino) = some n.ino then restamp n (c n.ino) else n) := by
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
      (fun e => if e.2.ino == m.ino then (e.1, restamp m (c m.ino)) else e))
      (((find t p).map (·.ino)).toList.filter (· != m.ino)) c) p = none := by
    rw [find_stampAll, hg, find_map_meta (g := fun n => if n.ino = m.ino then restamp m (c m.ino) else n),
      find_filter_key (g := fun q => q != p)]
    simp
  refine ⟨?_, fun x hx => ?_⟩
  · simp only [writeOn]
    rw [find_append, hnone]
    simp [find_cons]
  · simp only [writeOn]
    rw [find_append, hA x hx]
    have hq : find [(p, restamp m (c m.ino))] x = none := by
      rw [find_cons, ite_eq_right (Ne.symm hx)]
      rfl
    rw [hq]
    cases find t x <;> rfl

theorem renameOn_moves_the_tree : RenameOnMovesTheTree renameOn := by
  intro t src dst m c
  let keep : Path → Bool := fun x => !below dst x || below src x
  let σ : Path → Path := fun x => if below src x then moveUnder src dst x else x
  let inos := m.ino :: (t.filter (fun e => below dst e.1 && !below src e.1)).map (·.2.ino)
  have hr : renameOn t src dst m c =
      stampAll ((t.filter (fun e => keep e.1)).map (fun e => (σ e.1, e.2))) inos c := rfl
  have hc : ∀ n : Meta, n.ino ∈ inos ↔
      (n.ino = m.ino ∨ (t.any fun e => below dst e.1 && !below src e.1 && e.2.ino == n.ino) = true) := by
    intro n
    simp only [inos, List.mem_cons, List.mem_map, List.mem_filter, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq]
    exact or_congr Iff.rfl ⟨fun ⟨e, ⟨he, hb⟩, hi⟩ => ⟨e, he, hb, hi⟩, fun ⟨e, he, hb, hi⟩ => ⟨e, ⟨he, hb⟩, hi⟩⟩
  have hst : ∀ o : Option Meta, o.map (fun n => if n.ino ∈ inos then restamp n (c n.ino) else n) =
      o.map (fun n => if n.ino = m.ino ∨ (t.any fun e => below dst e.1 && !below src e.1 && e.2.ino == n.ino) = true
        then restamp n (c n.ino) else n) := by
    intro o
    cases o with
    | none => rfl
    | some n =>
      simp only [Option.map_some, Option.some.injEq]
      by_cases h1 : n.ino = m.ino ∨ (t.any fun e => below dst e.1 && !below src e.1 && e.2.ino == n.ino) = true
      · rw [ite_eq_left ((hc n).2 h1), ite_eq_left h1]
      · rw [ite_eq_right (fun h => h1 ((hc n).1 h)), ite_eq_right h1]
  have hσb : ∀ r, σ (src ++ r) = dst ++ r := by
    intro r; simp [σ, below_append, moveUnder_append]
  have hσn : ∀ x, below src x = false → σ x = x := by
    intro x hx; simp [σ, hx]
  have hkept : ∀ e ∈ t.filter (fun e => keep e.1), below src e.1 = false → below dst e.1 = false := by
    intro e he hb
    have := (List.mem_filter.1 he).2
    simp only [keep, hb, Bool.or_false, Bool.not_eq_true'] at this
    exact this
  have hside : ∀ s y, (∀ e ∈ t.filter (fun e => keep e.1), below src e.1 = false → σ e.1 = dst ++ s → False) →
      y = src ++ s → ∀ e ∈ t.filter (fun e => keep e.1), σ e.1 = dst ++ s ↔ e.1 = y := by
    intro s y hn hy e he
    subst hy
    cases hb : below src e.1
    · refine ⟨fun h => absurd h (fun h' => hn e he hb h'), fun h => ?_⟩
      rw [h, below_append] at hb
      cases hb
    · obtain ⟨r, hr⟩ := (below_iff _ _).1 hb
      rw [hr, hσb]
      exact ⟨fun h => by rw [List.append_cancel_left h], fun h => by rw [List.append_cancel_left h]⟩
  have hnot : ∀ s, ∀ e ∈ t.filter (fun e => keep e.1), below src e.1 = false → σ e.1 = dst ++ s → False := by
    intro s e he hb h
    have := hkept e he hb
    rw [← hσn _ hb, h, below_append] at this
    cases this
  have hkeep_src : ∀ s, (fun e : Path × Meta => keep e.1) (src ++ s, m) = true := by
    intro s; simp [keep, below_append]
  refine ⟨fun hm => ?_, fun s hs => ?_, fun x hs hd => ?_, fun x hs hd => ?_⟩
  · have hk := hside [] src (hnot []) (by simp)
    simp only [List.append_nil] at hk
    rw [hr, find_stampAll, find_map_key hk, find_filter_key (g := keep)]
    simp [keep, below_self, hm, inos]
  · rw [hr, find_stampAll, find_map_key (hside s (src ++ s) (hnot s) rfl), find_filter_key (g := keep)]
    have : keep (src ++ s) = true := by simp [keep, below_append]
    rw [this, ite_eq_left rfl]
    exact hst _
  · rw [hr, find_stampAll, find_map_key_none]
    · rfl
    · intro e he h
      cases hb : below src e.1
      · rw [hσn _ hb] at h
        rw [h, hs] at hb
        cases hb
      · obtain ⟨r, hr'⟩ := (below_iff _ _).1 hb
        rw [hr', hσb] at h
        rw [← h, below_append] at hd
        cases hd
  · have hk : ∀ e ∈ t.filter (fun e => keep e.1), σ e.1 = x ↔ e.1 = x := by
      intro e he
      cases hb : below src e.1
      · rw [hσn _ hb]
      · obtain ⟨r, hr'⟩ := (below_iff _ _).1 hb
        rw [hr', hσb]
        constructor
        · intro h; rw [← h, below_append] at hd; cases hd
        · intro h; rw [← h, below_append] at hs; cases hs
    rw [hr, find_stampAll, find_map_key hk, find_filter_key (g := keep)]
    have : keep x = true := by simp [keep, hd]
    rw [this, ite_eq_left rfl]
    exact hst _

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
  refine ⟨fun p m => ?_, fun i content k => ?_, fun p k => rfl, fun p k => ?_, fun p k => ?_,
    fun src dst k => ?_, fun src k => ?_, fun dst m k => ?_, fun src dst k => rfl, fun p k => ?_,
    fun dst t k => ?_, fun a b k => ?_, rfl, fun i n k => ?_⟩
  · simp only [applyOp]
    by_cases h : freeAt w.fs.entries p = true ∧ m.ino ∉ inosOf w.fs.entries ∧ w.outside m.ino = 0
    · rw [ite_eq_left h]; simp_all
    · rw [ite_eq_right h]; simp_all
  · simp only [applyOp]
    by_cases h : ∃ e ∈ w.fs.entries, e.2.ino = i ∧ e.2.kind = .dir
    · rw [ite_eq_left h]; simp_all
    · rw [ite_eq_right h]
      have hb : (w.fs.entries.any fun e => e.2.ino == i && e.2.kind == .dir) = false := by
        simpa [List.any_eq_true] using h
      rw [hb]
      simp only [Bool.false_eq_true, ite_false, stampAll, List.map_map, Option.some.injEq]
      congr 2
      funext e
      by_cases he : e.2.ino = i <;> simp [he]
  · simp only [applyOp]
    cases find w.fs.entries p with
    | none => rfl
    | some m =>
      simp only [Option.map_some, Option.some.injEq]
      congr 2
      funext e
      by_cases he : e.2.ino = m.ino <;> simp [he]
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
      dsimp only [Option.bind]
      by_cases h : freeAt w.fs.entries dst = false ∨ fitsIn w.fs.entries t = false ∨
          ∃ e ∈ t, w.outside e.2.ino < countIn t e.2.ino
      · rw [ite_eq_left h, ite_eq_left (by simpa [List.any_eq_true, or_assoc] using h)]
      · rw [ite_eq_right h, ite_eq_right (by simpa [List.any_eq_true, and_assoc] using h)]
  · simp only [applyOp]
    cases find w.fs.entries a with
    | none => rfl
    | some ma =>
      cases find w.fs.entries b with
      | none => rfl
      | some mb =>
        dsimp only
        by_cases h : below a b = true ∨ below b a = true
        · rw [ite_eq_left h, ite_eq_left (by simpa using h)]
        · rw [ite_eq_right h, ite_eq_right (by simpa using h)]
  · simp only [applyOp]
    by_cases h : w.outside i = 0 <;> simp [h]

theorem moment_world_is_the_disk_after : MomentWorldIsTheDiskAfter Moment.world := by
  refine ⟨fun d op look r w h => ?_, fun d op look r h => ?_, fun _ _ => rfl, fun d op c look r t h => ?_,
    fun d op c look r h => ?_⟩ <;> simp [Moment.world, h]

theorem worlds_list_every_disk : WorldsListEveryDisk worlds := fun _ => ⟨rfl, fun _ _ => rfl⟩

theorem runWith_takes_the_moments_in_order : RunWithTakesTheMomentsInOrder runWith :=
  fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩

theorem restamp_sets_the_ctime_and_keeps_the_flag : RestampSetsTheCtimeAndKeepsTheFlag restamp := by
  intro m k
  exact ⟨rfl, rfl, rfl, by simp only [restamp, flagOf]; omega, by simp only [restamp, flagOf]; omega⟩

theorem flipped_sets_the_ctime_and_flips_the_flag : FlippedSetsTheCtimeAndFlipsTheFlag flipped := by
  intro m k
  exact ⟨rfl, rfl, rfl, by simp only [flipped, flagOf]; omega, by simp only [flipped, flagOf]; omega⟩

theorem flagOf_is_the_low_bit : FlagOfIsTheLowBit flagOf := by
  intro m
  refine ⟨Nat.mod_lt _ (by decide), fun k b hb => ?_⟩
  simp only [flagOf]
  omega

theorem swapPath_exchanges_the_trees : SwapPathExchangesTheTrees swapPath := by
  intro a b hab hba
  have hna : ∀ s, below b (a ++ s) = false := by
    intro s
    cases h : below b (a ++ s)
    · rfl
    · exfalso
      obtain ⟨r, hr⟩ := (below_iff _ _).1 h
      rcases List.append_eq_append_iff.1 hr with ⟨u, rfl, -⟩ | ⟨u, rfl, -⟩
      · simp [below_append] at hab
      · simp [below_append] at hba
  refine ⟨fun s => ?_, fun s => ?_, fun x hx hy => ?_⟩
  · simp [swapPath, below_append, moveUnder_append]
  · have hb : below a (b ++ s) = false := by
      cases h : below a (b ++ s)
      · rfl
      · exfalso
        obtain ⟨r, hr⟩ := (below_iff _ _).1 h
        rcases List.append_eq_append_iff.1 hr with ⟨u, rfl, -⟩ | ⟨u, rfl, -⟩
        · simp [below_append] at hba
        · simp [below_append] at hab
    simp [swapPath, hb, below_append, moveUnder_append]
  · simp [swapPath, hx, hy]

theorem diskWF_is_a_well_formed_tree : DiskWFIsAWellFormedTree diskWF := by
  intro t
  simp only [diskWF, Bool.and_eq_true, nodupKeys_iff, treeClosed, linksShare, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff, and_assoc]
  apply and_congr Iff.rfl
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · apply forall_congr'
    intro e
    apply imp_congr_right
    intro _
    rw [isKind_reads_the_kind]
  · constructor
    · intro h e he g hg hi
      rcases h e he g hg with h1 | ⟨h2, h3⟩
      · exact absurd hi h1
      · exact ⟨h2, fun hk => by
          rcases h3 with h3 | h3
          · exact absurd hk h3
          · exact h3⟩
    · intro h e he g hg
      by_cases hi : e.2.ino = g.2.ino
      · obtain ⟨h2, h3⟩ := h e he g hg hi
        refine Or.inr ⟨h2, ?_⟩
        by_cases hk : e.2.kind = .dir
        · exact Or.inr (h3 hk)
        · exact Or.inl hk
      · exact Or.inl hi

theorem fitsIn_is_a_tree_of_new_or_file_inodes : FitsInIsATreeOfNewOrFileInodes fitsIn := by
  intro d t
  simp only [fitsIn, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    Bool.and_eq_true]
  apply and_congr Iff.rfl
  constructor
  · intro h e he g hg hi
    rcases h e he g hg with h1 | ⟨h2, h3⟩
    · exact absurd hi h1
    · exact ⟨by simpa using h2, by simpa using h3⟩
  · intro h e he g hg
    by_cases hi : g.2.ino = e.2.ino
    · obtain ⟨h2, h3⟩ := h e he g hg hi
      exact Or.inr ⟨by simpa using h2, by simpa using h3⟩
    · exact Or.inl hi

theorem disk_operations_keep_the_disk_well_formed : ApplyOpKeepsTheDiskWellFormed applyOp :=
  fun op w w' h he => diskWF_iff.2 (wf_apply_op op w w' (diskWF_iff.1 h) he)

theorem own_operations_keep_the_disk_well_formed : ApplyOwnKeepsTheDiskWellFormed applyOwn :=
  fun op d c d' h he => diskWF_iff.2 (wf_apply_own op d c d' (diskWF_iff.1 h) he)

private theorem applyWrite_isSome_pres {c : Nat → Nat} {d d' : Table} {w : Path × Meta} {y : Path}
    (h : applyWrite c d w = some d') (hy : (find d y).isSome = true) : (find d' y).isSome = true := by
  simp only [applyWrite] at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    by_cases hyw : y = w.1
    · subst hyw
      simp [(writeOn_writes_every_link d w.1 w.2 c).1]
    · rw [(writeOn_writes_every_link d w.1 w.2 c).2 y hyw]
      cases hdy : find d y <;> simp [hdy] at hy ⊢
  · cases h

private theorem foldlM_applyWrite_isSome {c : Nat → Nat} :
    ∀ (ws : List (Path × Meta)) (d d' : Table), ws.foldlM (applyWrite c) d = some d' →
      (∀ y, (find d y).isSome = true → (find d' y).isSome = true) ∧
      (∀ w ∈ ws, (find d' w.1).isSome = true)
  | [], d, d', h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨fun _ hy => hy, fun _ hw => by cases hw⟩
  | w :: ws', d, d', h => by
    simp only [List.foldlM_cons] at h
    cases h1 : applyWrite c d w with
    | none => simp [h1] at h
    | some d1 =>
      simp only [h1, bind, Option.bind] at h
      obtain ⟨hpres, hmem⟩ := foldlM_applyWrite_isSome ws' d1 d' h
      have hw1 : (find d1 w.1).isSome = true := by
        simp only [applyWrite] at h1
        split at h1
        · simp only [Option.some.injEq] at h1
          subst h1
          simp [(writeOn_writes_every_link d w.1 w.2 c).1]
        · cases h1
      refine ⟨fun y hy => hpres y (applyWrite_isSome_pres h1 hy), fun u hu => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu'
      · exact hpres u.1 hw1
      · exact hmem u hu'

private theorem recordable_of_applyOwn {d d' : Table} {op : Own} {c : Nat → Nat}
    (hfit : ownFits d op = true) (happ : applyOwn op d c = some d') : recordable d' op = true := by
  cases op with
  | wrote p m =>
    have hwp : wanted p = true := by
      simp only [ownFits, writeFits, Bool.and_eq_true] at hfit; exact hfit.1.1.1.1
    simp only [applyOwn, applyWrite] at happ
    split at happ
    · simp only [Option.some.injEq] at happ
      subst happ
      simp [recordable, hwp, (writeOn_writes_every_link d p m c).1]
    · cases happ
  | renamed src dst =>
    simp only [ownFits, Bool.and_eq_true, Bool.not_eq_true'] at hfit
    obtain ⟨⟨⟨⟨⟨⟨hwsrc, hwdst⟩, _⟩, _⟩, hnds⟩, _⟩, hmn⟩ := hfit
    simp only [applyOwn] at happ
    split at happ
    · cases happ
    · cases hs : find d src with
      | none => simp [hs] at happ
      | some m =>
        simp only [hs] at happ hmn
        have hino_ne : (inoAt d dst == some m.ino) = false := by
          cases hd : find d dst with
          | none => simp [inoAt, hd]
          | some n =>
            simp only [hd, Bool.and_eq_true, bne_iff_ne, ne_eq] at hmn
            simp [inoAt, hd, Ne.symm hmn.2]
        simp only [hino_ne, Bool.false_eq_true, ite_false, Option.some.injEq] at happ
        subst happ
        have hdst : find (renameOn d src dst m c) dst = some (restamp m (c m.ino)) :=
          (renameOn_moves_the_tree d src dst m c).1 hs
        have hsrc' : find (renameOn d src dst m c) src = none :=
          (renameOn_moves_the_tree d src dst m c).2.2.1 src (below_self src) hnds
        simp [recordable, hwsrc, hwdst, hdst, hsrc']
  | removed p =>
    simp only [ownFits, Bool.and_eq_true] at hfit
    exact hfit.1.1
  | wroteAll ws =>
    simp only [ownFits, List.all_eq_true] at hfit
    simp only [applyOwn] at happ
    simp only [recordable, List.all_eq_true, Bool.and_eq_true]
    intro w hw
    have hwf := hfit w hw
    simp only [writeFits, Bool.and_eq_true] at hwf
    exact ⟨hwf.1.1.1.1, (foldlM_applyWrite_isSome ws d d' happ).2 w hw⟩

private theorem find_moved_dst {sh d : Table} {src dst : Path} {m : Meta} (hnd : (keys sh).Nodup)
    (hs : find sh src = some m) :
    find ((sh.filter (fun e => below src e.1)).map (fun e =>
      if e.1 = src then (dst, restampWith recording d dst m) else (moveUnder src dst e.1, e.2))) dst =
      some (restampWith recording d dst m) := by
  have hmem : (src, m) ∈ sh.filter (fun e => below src e.1) :=
    List.mem_filter.2 ⟨find_some_mem hs, below_self src⟩
  have hnd' : (keys ((sh.filter (fun e => below src e.1)).map (fun e =>
      if e.1 = src then (dst, restampWith recording d dst m) else (moveUnder src dst e.1, e.2)))).Nodup := by
    have hkey_eq : keys ((sh.filter (fun e => below src e.1)).map (fun e =>
        if e.1 = src then (dst, restampWith recording d dst m) else (moveUnder src dst e.1, e.2))) =
        (sh.filter (fun e => below src e.1)).map (fun e => moveUnder src dst e.1) := by
      simp only [keys, List.map_map]
      congr 1; funext e
      by_cases he : e.1 = src
      · subst he; simp [moveUnder]
      · simp [he]
    rw [hkey_eq]
    apply nodup_map_on
    · intro e1 he1 e2 he2 heq
      have h1 := (List.mem_filter.1 he1).2
      have h2 := (List.mem_filter.1 he2).2
      obtain ⟨r1, hr1⟩ := (below_iff _ _).1 h1
      obtain ⟨r2, hr2⟩ := (below_iff _ _).1 h2
      rw [hr1, hr2, moveUnder_append, moveUnder_append] at heq
      have hr : r1 = r2 := List.append_cancel_left heq
      have hp : e1.1 = e2.1 := by rw [hr1, hr2, hr]
      have hm1 := (find_eq_some_iff hnd).2 (List.mem_filter.1 he1).1
      have hm2 := (find_eq_some_iff hnd).2 (List.mem_filter.1 he2).1
      rw [hp, hm2] at hm1
      exact Prod.ext hp (Option.some.inj hm1).symm
    · exact nodup_of_map (hnd.sublist (List.filter_sublist.map _))
  apply find_of_mem hnd'
  exact List.mem_map.2 ⟨(src, m), hmem, by simp⟩

private theorem find_moved_sub {sh d : Table} {src dst : Path} {m : Meta} {s : Path} (hs : s ≠ []) :
    find ((sh.filter (fun e => below src e.1)).map (fun e =>
      if e.1 = src then (dst, restampWith recording d dst m) else (moveUnder src dst e.1, e.2))) (dst ++ s) =
      find sh (src ++ s) := by
  have hne : dst ++ s ≠ dst := by
    intro h; apply hs
    have := congrArg List.length h; simp at this; exact this
  have h1 : ∀ l : Table, (∀ e ∈ l, below src e.1 = true) →
      find (l.map (fun e =>
        if e.1 = src then (dst, restampWith recording d dst m) else (moveUnder src dst e.1, e.2))) (dst ++ s) =
      find l (src ++ s) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons e es ih =>
      have he := hl e List.mem_cons_self
      have ih' := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
      simp only [List.map_cons]
      by_cases hes : e.1 = src
      · simp only [hes, ite_true, find_cons]
        have hne1 : dst ≠ dst ++ s := Ne.symm hne
        have hne2 : src ≠ src ++ s := by
          intro h; apply hs; have := congrArg List.length h; simp at this; exact this
        rw [ite_eq_right hne1, ite_eq_right hne2, ih']
      · simp only [hes, ite_false, find_cons]
        obtain ⟨r, hr⟩ := (below_iff _ _).1 he
        rw [hr, moveUnder_append]
        by_cases hrs : r = s
        · subst hrs; simp
        · have h1' : dst ++ r ≠ dst ++ s := fun h => hrs (List.append_cancel_left h)
          have h2' : src ++ r ≠ src ++ s := fun h => hrs (List.append_cancel_left h)
          rw [ite_eq_right h1', ite_eq_right h2', ih']
  rw [h1 _ (fun e he => (List.mem_filter.1 he).2), find_filter_key (g := below src)]
  simp [below_append]

private theorem wanted_append_left {a b s : Path} (ha : wanted a = true) (hb : wanted (b ++ s) = true) :
    wanted (a ++ s) = true := by
  rw [wanted_iff] at ha hb ⊢
  refine ⟨fun h => ha.1 (List.append_eq_nil_iff.1 h).1, fun h => ?_⟩
  rcases List.mem_append.1 h with h1 | h2
  · exact ha.2 h1
  · exact hb.2 (List.mem_append.2 (Or.inr h2))

private theorem contentAndFlagAt_record_eq_applyOwn {sh d0 d0' : Table} {op : Own} {c : Nat → Nat}
    (hsh : shadowWF sh = true)
    (hsame : SameTable (comparableTable sh) (comparableTable (view d0)))
    (hfit : ownFits d0 op = true) (happ : applyOwn op d0 c = some d0') :
    ∀ x, wanted x = true → contentAndFlagAt (record sh d0' op) x = contentAndFlagAt d0' x := by
  have hcf_same : ∀ y, wanted y = true → contentAndFlagAt sh y = contentAndFlagAt d0 y := by
    intro y hy
    have h := hsame y
    rw [comparableTable_compares_every_entry, comparableTable_compares_every_entry, find_view_wanted hy] at h
    unfold contentAndFlagAt contentAndFlagOf
    cases h1 : find sh y <;> cases h2 : find d0 y <;> simp [h1, h2] at h ⊢
    simp [h]
  have hrec : recordable d0' op = true := recordable_of_applyOwn hfit happ
  cases op with
  | wrote p m =>
    intro x hwx
    rw [record_eq_of_recordable hrec]
    simp only [applyOwn, applyWrite] at happ
    split at happ
    · simp only [Option.some.injEq] at happ
      subst happ
      by_cases hxp : x = p
      · subst hxp
        simp only [recordOnce, contentAndFlagAt, find_recordWrite_eq, (writeOn_writes_every_link d0 x m c).1,
          Option.map_some, contentAndFlagOf_restampWith, contentAndFlagOf_restamp]
      · simp only [recordOnce, contentAndFlagAt, find_recordWrite_ne _ _ _ _ hxp,
          (writeOn_writes_every_link d0 p m c).2 x hxp, Option.map_map]
        have hfx := hcf_same x hwx
        simp only [contentAndFlagAt] at hfx
        cases h1 : find sh x <;> cases h2 : find d0 x <;> simp [h1, h2] at hfx ⊢
        · next n1 n2 =>
          have hino : n1.ino = n2.ino := by
            have := congrArg Prod.fst hfx
            by_cases hk1 : n1.kind = .dir <;> by_cases hk2 : n2.kind = .dir <;>
              simp [contentAndFlagOf, comparable, hk1, hk2] at this <;> exact this
          simp only [hino]
          by_cases hnm : n2.ino = m.ino
          · simp [hnm, contentAndFlagOf_restampWith, contentAndFlagOf_restamp]
          · simp only [hnm, ite_false]
            split <;> split <;> simp [contentAndFlagOf_restampWith, contentAndFlagOf_restamp, hfx]
    · cases happ
  | removed p =>
    intro x hwx
    rw [record_eq_of_recordable hrec]
    simp only [applyOwn] at happ
    split at happ
    · simp only [Option.some.injEq] at happ
      subst happ
      simp only [recordOnce, contentAndFlagAt_relink]
      by_cases hbp : below p x = true
      · have h1 : find (sh.filter (fun e => !below p e.1)) x = none := by
          rw [find_filter_key (g := fun q => !below p q)]; simp [hbp]
        have h2 : find (removeOn d0 p c) x = none := (removeOn_removes_the_tree d0 p c x).1 hbp
        simp [contentAndFlagAt, h1, h2]
      · have hbp' : below p x = false := Bool.eq_false_iff.2 hbp
        have h1 : find (sh.filter (fun e => !below p e.1)) x = find sh x := by
          rw [find_filter_key (g := fun q => !below p q)]; simp [hbp']
        have h2 := (removeOn_removes_the_tree d0 p c x).2 hbp'
        have hcf2 : contentAndFlagAt (removeOn d0 p c) x = contentAndFlagAt d0 x := by
          simp only [contentAndFlagAt, h2, Option.map_map]
          cases find d0 x with
          | none => rfl
          | some n =>
            simp only [Option.map_some, Function.comp_def]
            split
            · simp [contentAndFlagOf_restamp]
            · rfl
        rw [hcf2, ← hcf_same x hwx]
        simp [contentAndFlagAt, h1]
    · cases happ
  | renamed src dst =>
    intro x hwx
    rw [record_eq_of_recordable hrec]
    simp only [ownFits, Bool.and_eq_true, Bool.not_eq_true'] at hfit
    obtain ⟨⟨⟨⟨⟨⟨hwsrc, _⟩, _⟩, _⟩, _⟩, _⟩, hmn⟩ := hfit
    simp only [applyOwn] at happ
    split at happ
    · cases happ
    · cases hs : find d0 src with
      | none => simp [hs] at happ
      | some m =>
        simp only [hs] at happ hmn
        have hino_ne : (inoAt d0 dst == some m.ino) = false := by
          cases hd : find d0 dst with
          | none => simp [inoAt, hd]
          | some n =>
            simp only [hd, Bool.and_eq_true, bne_iff_ne, ne_eq] at hmn
            simp [inoAt, hd, Ne.symm hmn.2]
        simp only [hino_ne, Bool.false_eq_true, ite_false, Option.some.injEq] at happ
        subst happ
        have hsh_src : ∃ m_sh, find sh src = some m_sh ∧ contentAndFlagOf m_sh = contentAndFlagOf m := by
          have hc := hcf_same src hwsrc
          simp only [contentAndFlagAt, hs, Option.map_some] at hc
          cases hss : find sh src with
          | none => simp [hss] at hc
          | some m_sh => exact ⟨m_sh, rfl, by simpa [hss] using hc⟩
        obtain ⟨m_sh, hss, hcfm⟩ := hsh_src
        simp only [recordOnce, hss]
        by_cases hbd : below dst x = true
        · obtain ⟨s, rfl⟩ := (below_iff _ _).1 hbd
          have hrest : find (relink recording (renameOn d0 src dst m c)
              (sh.filter (fun e => !below src e.1 && !below dst e.1))
              (m_sh.ino :: (sh.filter (fun e => below dst e.1 && !below src e.1)).map (·.2.ino)))
              (dst ++ s) = none := by
            rw [find_relink, find_filter_key (g := fun q => !below src q && !below dst q)]
            simp [below_append]
          simp only [contentAndFlagAt, find_append, hrest, Option.none_or]
          by_cases hs0 : s = []
          · subst hs0
            simp only [List.append_nil]
            rw [find_moved_dst (shadowWF_parts hsh).1 hss,
              (renameOn_moves_the_tree d0 src dst m c).1 hs]
            simp [contentAndFlagOf_restampWith, contentAndFlagOf_restamp, hcfm]
          · rw [find_moved_sub hs0, (renameOn_moves_the_tree d0 src dst m c).2.1 s hs0]
            have hws : wanted (src ++ s) = true := wanted_append_left hwsrc hwx
            have hcf' := hcf_same (src ++ s) hws
            simp only [contentAndFlagAt, Option.map_map] at hcf' ⊢
            rw [hcf']
            cases find d0 (src ++ s) with
            | none => rfl
            | some n =>
              simp only [Option.map_some, Function.comp_def]
              split
              · simp [contentAndFlagOf_restamp]
              · rfl
        · have hbd' : below dst x = false := Bool.eq_false_iff.2 hbd
          have hmov : find ((sh.filter (fun e => below src e.1)).map (fun e =>
              if e.1 = src then (dst, restampWith recording (renameOn d0 src dst m c) dst m_sh)
              else (moveUnder src dst e.1, e.2))) x = none := by
            apply find_none_iff.2
            simp only [keys, List.mem_map, List.mem_filter, not_exists, not_and]
            rintro _ ⟨e, ⟨_, hbs⟩, rfl⟩ hkey
            split at hkey
            · subst hkey; simp [below_self] at hbd'
            · obtain ⟨r, hr⟩ := (below_iff _ _).1 hbs
              rw [hr, moveUnder_append] at hkey
              subst hkey; simp [below_append] at hbd'
          by_cases hbs : below src x = true
          · have hrest : find (relink recording (renameOn d0 src dst m c)
                (sh.filter (fun e => !below src e.1 && !below dst e.1))
                (m_sh.ino :: (sh.filter (fun e => below dst e.1 && !below src e.1)).map (·.2.ino))) x = none := by
              rw [find_relink, find_filter_key (g := fun q => !below src q && !below dst q)]
              simp [hbs]
            rw [contentAndFlagAt, contentAndFlagAt, find_append, hrest, hmov,
              (renameOn_moves_the_tree d0 src dst m c).2.2.1 x hbs hbd']
            rfl
          · have hbs' : below src x = false := Bool.eq_false_iff.2 hbs
            have hcf_lhs : contentAndFlagAt (relink recording (renameOn d0 src dst m c)
                (sh.filter (fun e => !below src e.1 && !below dst e.1))
                (m_sh.ino :: (sh.filter (fun e => below dst e.1 && !below src e.1)).map (·.2.ino)) ++
                (sh.filter (fun e => below src e.1)).map (fun e =>
                  if e.1 = src then (dst, restampWith recording (renameOn d0 src dst m c) dst m_sh)
                  else (moveUnder src dst e.1, e.2))) x = contentAndFlagAt sh x := by
              rw [contentAndFlagAt, find_append, hmov, Option.or_none]
              change contentAndFlagAt (relink recording _ _ _) x = _
              rw [contentAndFlagAt_relink]
              simp only [contentAndFlagAt, find_filter_key (g := fun q => !below src q && !below dst q),
                hbs', hbd', Bool.not_false, Bool.and_self, ite_true]
            rw [hcf_lhs, hcf_same x hwx]
            simp only [contentAndFlagAt, (renameOn_moves_the_tree d0 src dst m c).2.2.2 x hbs' hbd', Option.map_map]
            cases find d0 x with
            | none => rfl
            | some n =>
              simp only [Option.map_some, Function.comp_def]
              split
              · simp [contentAndFlagOf_restamp]
              · rfl
  | wroteAll ws =>
    intro x hwx
    have hbatch := a_batch_of_own_writes_is_recorded_as_one_after_another sh d0' ws hrec x
    simp only [contentAndFlagAt, hbatch]
    have hrec_each : ∀ w ∈ ws, recordable d0' (.wrote w.1 w.2) = true := by
      simp only [recordable, List.all_eq_true] at hrec ⊢; exact hrec
    simp only [applyOwn] at happ
    suffices ∀ (rem : List (Path × Meta)) (t1 t2 t2' : Table),
        (∀ w ∈ rem, recordable d0' (.wrote w.1 w.2) = true) →
        (∀ y, wanted y = true → contentAndFlagAt t1 y = contentAndFlagAt t2 y) →
        rem.foldlM (applyWrite c) t2 = some t2' →
        ∀ y, wanted y = true →
          contentAndFlagAt (rem.foldl (fun t w => record t d0' (.wrote w.1 w.2)) t1) y = contentAndFlagAt t2' y by
      exact this ws sh d0 d0' hrec_each hcf_same happ x hwx
    intro rem
    induction rem with
    | nil =>
      intro t1 t2 t2' _ hcf hfl y hy
      simp only [List.foldlM_nil, pure, Option.some.injEq] at hfl
      subst hfl
      exact hcf y hy
    | cons w rem' ih =>
      intro t1 t2 t2' hre hcf hfl y hy
      simp only [List.foldlM_cons] at hfl
      cases hw1 : applyWrite c t2 w with
      | none => simp [hw1] at hfl
      | some t2_1 =>
        simp only [hw1, bind, Option.bind] at hfl
        have hrec_w := hre w List.mem_cons_self
        rw [List.foldl_cons, record_eq_of_recordable hrec_w]
        apply ih _ t2_1 t2' (fun u hu => hre u (List.mem_cons_of_mem _ hu)) _ hfl y hy
        intro z hzz
        simp only [applyWrite] at hw1
        split at hw1
        · simp only [Option.some.injEq] at hw1
          subst hw1
          by_cases hzw : z = w.1
          · subst hzw
            simp only [recordOnce, contentAndFlagAt, find_recordWrite_eq, (writeOn_writes_every_link t2 w.1 w.2 c).1,
              Option.map_some, contentAndFlagOf_restampWith, contentAndFlagOf_restamp]
          · simp only [recordOnce, contentAndFlagAt, find_recordWrite_ne _ _ _ _ hzw,
              (writeOn_writes_every_link t2 w.1 w.2 c).2 z hzw, Option.map_map]
            have hfz := hcf z hzz
            simp only [contentAndFlagAt] at hfz
            cases h1 : find t1 z <;> cases h2 : find t2 z <;> simp [h1, h2] at hfz ⊢
            · next n1 n2 =>
              have hino : n1.ino = n2.ino := by
                have := congrArg Prod.fst hfz
                by_cases hk1 : n1.kind = .dir <;> by_cases hk2 : n2.kind = .dir <;>
                  simp [contentAndFlagOf, comparable, hk1, hk2] at this <;> exact this
              simp only [hino]
              by_cases hnm : n2.ino = w.2.ino
              · simp [hnm, contentAndFlagOf_restampWith, contentAndFlagOf_restamp]
              · simp only [hnm, ite_false]
                split <;> split <;> simp [contentAndFlagOf_restampWith, contentAndFlagOf_restamp, hfz]
        · cases hw1

private theorem normalise_wholeVault_reports_diff {sh d : Table} {x : Path}
    (hwx : wanted x = true) (hdiff : contentAndFlagAt sh x ≠ contentAndFlagAt d x) :
    (normalise sh ⟨d, none, id⟩ wholeVault).events.any (fun e => eventNames e x) = true := by
  let fs : Fs := ⟨d, none, id⟩
  let s := scope correct sh fs wholeVault
  let mv := moves correct sh d s
  have hxs : x ∈ s := by
    have hk : x ∈ keys d ∨ x ∈ keys sh := by
      cases h1 : find sh x with
      | none =>
        cases h2 : find d x with
        | none => exfalso; apply hdiff; simp [contentAndFlagAt, h1, h2]
        | some n => exact Or.inl (mem_keys.2 ⟨n, find_some_mem h2⟩)
      | some o => exact Or.inr (mem_keys.2 ⟨o, find_some_mem h1⟩)
    exact rescan_mem_scope (r := []) (by simp [wholeVault]) (by simp) hwx hk
  have hmv_ev : ∀ m ∈ mv, ∃ k b, Event.renamed m.1 m.2 k b ∈ renameEvents sh d mv := by
    intro m hm
    have hcand : m ∈ candidates correct sh d s :=
      (accept_sublist sh ((candidates correct sh d s).length + 1) (candidates correct sh d s)).subset hm
    obtain ⟨i, hic⟩ := cand_spec hcand
    obtain ⟨o, ho, _⟩ := inoAt_eq_some.1 hic.psh
    obtain ⟨n, hn, _⟩ := inoAt_eq_some.1 hic.qd
    refine ⟨n.kind, (n.kind ≠ .dir && o.stamp != n.stamp), ?_⟩
    simp only [renameEvents, List.mem_filterMap]
    exact ⟨m, hm, by simp [ho, hn]⟩
  simp only [normalise, normaliseWith, List.any_eq_true, List.mem_append, List.mem_flatMap]
  by_cases hsrc : mv.any (fun m => m.1 == x) = true
  · obtain ⟨m, hm, hm1⟩ := List.any_eq_true.1 hsrc
    simp only [beq_iff_eq] at hm1
    obtain ⟨k, b, hev⟩ := hmv_ev m hm
    exact ⟨.renamed m.1 m.2 k b, Or.inl hev, by simp [eventNames, preSubject, hm1]⟩
  · by_cases hdst : mv.any (fun m => m.2 == x) = true
    · obtain ⟨m, hm, hm2⟩ := List.any_eq_true.1 hdst
      simp only [beq_iff_eq] at hm2
      obtain ⟨k, b, hev⟩ := hmv_ev m hm
      exact ⟨.renamed m.1 m.2 k b, Or.inl hev, by simp [eventNames, postSubject, hm2]⟩
    · have hsrc' : mv.any (fun m => m.1 == x) = false := Bool.eq_false_iff.2 hsrc
      have hdst' : mv.any (fun m => m.2 == x) = false := Bool.eq_false_iff.2 hdst
      cases h1 : find sh x with
      | none =>
        cases h2 : find d x with
        | none => exfalso; apply hdiff; simp [contentAndFlagAt, h1, h2]
        | some n =>
          refine ⟨.created x n.kind, Or.inr ⟨x, hxs, ?_⟩, by simp [eventNames, postSubject]⟩
          change Event.created x n.kind ∈ pathEvents correct sh d mv x
          simp [pathEvents, h1, h2, hdst']
      | some o =>
        cases h2 : find d x with
        | none =>
          refine ⟨.removed x o.kind, Or.inr ⟨x, hxs, ?_⟩, by simp [eventNames, preSubject]⟩
          change Event.removed x o.kind ∈ pathEvents correct sh d mv x
          simp [pathEvents, h1, h2, hsrc', correct_dropVanished]
        | some n =>
          by_cases hsm : sameMeta correct o n = true
          · have hmd : n.kind ≠ .dir ∧ metaDiffers correct o n = true := by
              simp only [sameMeta, correct_kindIdentity, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
                decide_eq_true_eq] at hsm
              obtain ⟨hi, hk⟩ := hsm
              by_cases hdir : n.kind = .dir
              · exfalso; apply hdiff
                simp [contentAndFlagAt, h1, h2, contentAndFlagOf, comparable, hi, hk, hdir]
              · refine ⟨hdir, ?_⟩
                simp only [metaDiffers, correct_ctimeCounts, Bool.true_and, Bool.or_eq_true, bne_iff_ne, ne_eq]
                by_cases hst : o.stamp = n.stamp
                · right
                  intro hcs
                  apply hdiff
                  simp [contentAndFlagAt, h1, h2, contentAndFlagOf, comparable, flagOf, hi, hk, hdir, hst, hcs]
                · exact Or.inl hst
            refine ⟨.changed x n.kind, Or.inr ⟨x, hxs, ?_⟩, by simp [eventNames, postSubject]⟩
            change Event.changed x n.kind ∈ pathEvents correct sh d mv x
            simp [pathEvents, h1, h2, hsm, hmd.1, hmd.2]
          · have hsm' : sameMeta correct o n = false := Bool.eq_false_iff.2 hsm
            refine ⟨.changed x n.kind, Or.inr ⟨x, hxs, ?_⟩, by simp [eventNames, postSubject]⟩
            change Event.changed x n.kind ∈ pathEvents correct sh d mv x
            simp [pathEvents, h1, h2, hsm', hsrc', hdst', correct_foldReplace]

theorem outside_changes_around_own_operations_are_reported_by_the_next_rescan :
    OwnLeavesOutsideChanges record := by
  intro sh d0 d1 d0' d1' d3 op c x hsh _ _ _ hsame hfit0 hfit1 happ0 happ1 hwx hdiff
  have hrec0 := recordable_of_applyOwn hfit0 happ0
  have hrec1 := recordable_of_applyOwn hfit1 happ1
  have h1 := own_operations_record_only_what_anthology_did sh d1' d0' op x hrec1 hrec0
  have h2 := contentAndFlagAt_record_eq_applyOwn hsh hsame hfit0 happ0 x hwx
  have hdiff' : contentAndFlagAt (record sh d1' op) x ≠ contentAndFlagAt d3 x := by
    rw [h1, h2]; exact hdiff
  exact normalise_wholeVault_reports_diff hwx hdiff'

private theorem restampWith_eq_of_find {d : Table} {p : Path} {o n : Meta}
    (hf : find d p = some n) (hi : n.ino = o.ino) (hk : n.kind = o.kind) :
    restampWith recording d p o = restamp o (n.cstamp / 2) := by
  simp [restampWith, hf, recording, hi, hk]

private theorem comparable_ino_eq {o n : Meta} (h : comparable o = comparable n) : o.ino = n.ino := by
  have := congrArg Meta.ino h
  by_cases hk1 : o.kind = .dir <;> by_cases hk2 : n.kind = .dir <;> simp [comparable, hk1, hk2] at this <;> exact this

private theorem comparable_kind_eq {o n : Meta} (h : comparable o = comparable n) : o.kind = n.kind := by
  have := congrArg Meta.kind h
  by_cases hk1 : o.kind = .dir <;> by_cases hk2 : n.kind = .dir <;>
    simp [comparable, hk1, hk2] at this <;> simp [hk1, hk2, this]

private theorem flagOf_restamp (m : Meta) (k : Nat) : flagOf (restamp m k) = flagOf m := by
  simp [restamp, flagOf]

private theorem comparable_restampWith_eq {d : Table} {p : Path} {o n' : Meta}
    (hf : find d p = some n') (hino : n'.ino = o.ino) (hk : n'.kind = o.kind)
    (hndir : o.kind ≠ .dir → o.stamp = n'.stamp ∧ flagOf o = flagOf n') :
    comparable (restampWith recording d p o) = comparable n' := by
  rw [restampWith_eq_of_find hf hino hk]
  by_cases hdir : o.kind = .dir
  · have hdir' : n'.kind = .dir := hk.trans hdir
    simp only [comparable, restamp_kind, hdir, hdir', ite_true, restamp_ino]
    cases o; cases n'; simp_all
  · have hdir' : n'.kind ≠ .dir := by rwa [hk]
    obtain ⟨hst, hfl⟩ := hndir hdir
    simp only [comparable, hdir, hdir', ite_false, restamp, flagOf]
    cases o; cases n'
    simp only [flagOf] at hfl
    simp only [Meta.mk.injEq] at hino hk hst ⊢
    exact ⟨hino.symm, hk.symm, hst, by omega⟩

private theorem comparable_restampWith_congr {d1 d2 : Table} {p : Path} {o : Meta}
    (hsame : (find d1 p).map comparable = (find d2 p).map comparable) :
    comparable (restampWith recording d1 p o) = comparable (restampWith recording d2 p o) := by
  unfold restampWith
  cases h1 : find d1 p <;> cases h2 : find d2 p <;> simp [h1, h2] at hsame ⊢
  · next n1 n2 =>
    have hino := comparable_ino_eq hsame
    have hk := comparable_kind_eq hsame
    simp only [recording, Bool.false_eq_true, ite_false, hino, hk]
    by_cases hc : n2.ino = o.ino ∧ n2.kind = o.kind
    · simp only [hc, and_self, ite_true]
      by_cases hdir : o.kind = .dir
      · simp [comparable, hdir]
      · have hdir1 : n1.kind ≠ .dir := by rw [hk, hc.2]; exact hdir
        have hdir2 : n2.kind ≠ .dir := by rw [hc.2]; exact hdir
        simp only [comparable, hdir1, hdir2, ite_false] at hsame
        rw [hsame]
    · simp [hc]

private theorem record_preserves_wanted {sh d : Table} {op : Own}
    (hsh : ∀ e ∈ sh, wanted e.1 = true) : ∀ e ∈ record sh d op, wanted e.1 = true := by
  by_cases hrec : recordable d op = true
  · rw [record_eq_of_recordable hrec]
    cases op with
    | wrote p m =>
      have hwp : wanted p = true := by simp only [recordable, Bool.and_eq_true] at hrec; exact hrec.1
      intro e he
      rw [recordOnce, recordWrite_recording] at he
      rcases List.mem_append.1 he with he | he
      · simp only [relink, List.mem_map, List.mem_filter] at he
        obtain ⟨_, ⟨g, ⟨hg, _⟩, rfl⟩, rfl⟩ := he
        split <;> split <;> exact hsh g hg
      · simp only [List.mem_singleton] at he
        subst he; exact hwp
    | removed p =>
      intro e he
      simp only [recordOnce, relink, List.mem_map, List.mem_filter] at he
      obtain ⟨g, ⟨hg, _⟩, rfl⟩ := he
      split <;> exact hsh g hg
    | renamed src dst =>
      have hwd : wanted dst = true := by
        simp only [recordable, Bool.and_eq_true] at hrec; exact hrec.1.1.2
      intro e he
      simp only [recordOnce] at he
      cases hs : find sh src with
      | none =>
        rw [hs] at he
        exact hsh e (List.mem_filter.1 he).1
      | some m =>
        rw [hs] at he
        rcases List.mem_append.1 he with he | he
        · simp only [relink, List.mem_map, List.mem_filter] at he
          obtain ⟨g, ⟨hg, _⟩, rfl⟩ := he
          split <;> exact hsh g hg
        · simp only [List.mem_map, List.mem_filter] at he
          obtain ⟨g, ⟨hg, hbg⟩, rfl⟩ := he
          split
          · exact hwd
          · obtain ⟨r, hr⟩ := (below_iff _ _).1 hbg
            rw [hr, moveUnder_append]
            exact wanted_append_left hwd (hr ▸ hsh g hg)
    | wroteAll ws =>
      have hws : ∀ w ∈ ws, wanted w.1 = true := by
        simp only [recordable, List.all_eq_true, Bool.and_eq_true] at hrec
        exact fun w hw => (hrec w hw).1
      change ∀ e ∈ ws.foldl (fun t w => recordWrite recording (snapshot d (batchFolders sh ws)) t w.1 w.2) sh,
        wanted e.1 = true
      let D := snapshot d (batchFolders sh ws)
      suffices ∀ (rem : List (Path × Meta)) (t : Table),
          (∀ w ∈ rem, wanted w.1 = true) → (∀ e ∈ t, wanted e.1 = true) →
          ∀ e ∈ rem.foldl (fun t w => recordWrite recording D t w.1 w.2) t, wanted e.1 = true by
        exact this ws sh hws hsh
      intro rem
      induction rem with
      | nil => intro t _ ht; exact ht
      | cons w rem' ih =>
        intro t hrem ht
        apply ih _ (fun u hu => hrem u (List.mem_cons_of_mem _ hu))
        intro e he
        dsimp only at he
        rw [recordWrite_recording] at he
        rcases List.mem_append.1 he with he | he
        · simp only [relink, List.mem_map, List.mem_filter] at he
          obtain ⟨_, ⟨g, ⟨hg, _⟩, rfl⟩, rfl⟩ := he
          split <;> split <;> exact ht g hg
        · simp only [List.mem_singleton] at he
          subst he; exact hrem w List.mem_cons_self
  · have hf : recordable d op = false := Bool.eq_false_iff.2 hrec
    rw [own_operations_the_disk_does_not_show_are_not_recorded sh d op hf]
    exact hsh

private theorem foldlM_applyWrite_cstamp_div {c : Nat → Nat} :
    ∀ (ws : List (Path × Meta)) (t d' : Table), ws.foldlM (applyWrite c) t = some d' →
      ∀ (i : Nat), (∀ y m, find t y = some m → m.ino = i → m.cstamp / 2 = c i) →
        ∀ y m, find d' y = some m → m.ino = i → m.cstamp / 2 = c i
  | [], t, d', h, i, hi => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h; subst h; exact hi
  | w :: ws', t, d', h, i, hi => by
    simp only [List.foldlM_cons] at h
    cases hw : applyWrite c t w with
    | none => simp [hw] at h
    | some t1 =>
      simp only [hw, bind, Option.bind] at h
      apply foldlM_applyWrite_cstamp_div ws' t1 d' h i
      intro y m hy hmi
      simp only [applyWrite] at hw
      split at hw
      · simp only [Option.some.injEq] at hw
        subst hw
        by_cases hyw : y = w.1
        · subst hyw
          rw [(writeOn_writes_every_link t w.1 w.2 c).1] at hy
          simp only [Option.some.injEq] at hy
          subst hy
          simp only [restamp_ino] at hmi
          subst hmi
          exact (restamp_sets_the_ctime_and_keeps_the_flag w.2 (c w.2.ino)).2.2.2.1
        · rw [(writeOn_writes_every_link t w.1 w.2 c).2 y hyw] at hy
          cases hty : find t y with
          | none => simp [hty] at hy
          | some n =>
            simp only [hty, Option.map_some, Option.some.injEq] at hy
            subst hy
            by_cases hnm : n.ino = w.2.ino
            · simp only [hnm, ite_true, restamp_ino] at hmi ⊢
              subst hmi
              exact (restamp_sets_the_ctime_and_keeps_the_flag w.2 (c w.2.ino)).2.2.2.1
            · simp only [hnm, ite_false] at hmi ⊢
              by_cases htp : inoAt t w.1 = some n.ino
              · simp only [htp, ite_true, restamp_ino] at hmi ⊢
                subst hmi
                exact (restamp_sets_the_ctime_and_keeps_the_flag n (c n.ino)).2.2.2.1
              · simp only [htp, ite_false] at hmi ⊢
                exact hi y n hty hmi
      · cases hw

private theorem wf_no_entry_below_none' {d : Table} (hd : WF d) {p : Path} (hp0 : p ≠ [])
    (hp : find d p = none) : ∀ e ∈ d, below p e.1 = false := by
  intro ⟨e1, e2⟩ he
  cases hb : below p e1
  · rfl
  · exfalso
    obtain ⟨s, hs⟩ := (below_iff _ _).1 hb
    cases s with
    | nil =>
      simp only [List.append_nil] at hs
      subst hs
      have hm := (wf_find hd).2 he
      rw [hp] at hm; cases hm
    | cons a as =>
      have hlt : p.length < e1.length := by rw [hs]; simp
      have hpos : 0 < p.length := List.length_pos_iff.2 hp0
      have htake : p = e1.take p.length := by rw [hs, List.take_left]
      have hanc := ancestor_mem_keys_any (diskWF_parts (diskWF_iff.2 hd)).2.1 (mem_keys_of_mem he)
        (mem_properAncestors.2 ⟨p.length, hpos, hlt, htake⟩)
      obtain ⟨m', hm', _⟩ := hanc
      rw [hp] at hm'; cases hm'

private theorem wf_no_strict_below_nondir {d : Table} (hd : WF d) {p : Path} {n : Meta}
    (hp0 : p ≠ []) (hp : find d p = some n) (hndir : n.kind ≠ .dir) :
    ∀ e ∈ d, below p e.1 = true → e.1 = p := by
  intro ⟨e1, e2⟩ he hb
  dsimp only at hb
  obtain ⟨s, hs⟩ := (below_iff _ _).1 hb
  cases s with
  | nil => simpa using hs
  | cons a as =>
    exfalso
    have hlt : p.length < e1.length := by rw [hs]; simp
    have hpos : 0 < p.length := List.length_pos_iff.2 hp0
    have htake : p = e1.take p.length := by rw [hs, List.take_left]
    have hanc := ancestor_mem_keys_any (diskWF_parts (diskWF_iff.2 hd)).2.1 (mem_keys_of_mem he)
      (mem_properAncestors.2 ⟨p.length, hpos, hlt, htake⟩)
    obtain ⟨m', hm', hdir⟩ := hanc
    rw [hp] at hm'
    cases hm'
    exact hndir hdir

theorem own_operations_alone_leave_nothing_to_report : OwnAloneIsQuiet record := by
  intro sh d d' op c hsh hd hsame hfit happ hd' x
  rw [comparableTable_compares_every_entry, comparableTable_compares_every_entry]
  have hwf_d : WF d := diskWF_iff.1 hd
  have hwf_d' : WF d' := diskWF_iff.1 hd'
  have hsh_w : ∀ e ∈ sh, wanted e.1 = true := (shadowWF_parts hsh).2.2
  by_cases hwx : wanted x = true
  · rw [find_view_wanted hwx]
    have hsame_w : ∀ y, wanted y = true → (find sh y).map comparable = (find d y).map comparable := by
      intro y hy
      have h := hsame y
      rw [comparableTable_compares_every_entry, comparableTable_compares_every_entry, find_view_wanted hy] at h
      exact h
    have hrec : recordable d' op = true := recordable_of_applyOwn hfit happ
    cases op with
    | wrote p m =>
      rw [record_eq_of_recordable hrec]
      have hwp : wanted p = true := by
        simp only [ownFits, writeFits, Bool.and_eq_true] at hfit; exact hfit.1.1.1.1
      simp only [applyOwn, applyWrite] at happ
      split at happ
      · simp only [Option.some.injEq] at happ
        subst happ
        by_cases hxp : x = p
        · subst hxp
          rw [recordOnce, find_recordWrite_eq, (writeOn_writes_every_link d x m c).1]
          simp only [Option.map_some, Option.some.injEq]
          exact comparable_restampWith_eq (writeOn_writes_every_link d x m c).1 rfl rfl
            (fun _ => ⟨rfl, (flagOf_restamp m (c m.ino)).symm⟩)
        · rw [recordOnce, find_recordWrite_ne _ _ _ _ hxp, (writeOn_writes_every_link d p m c).2 x hxp,
            Option.map_map, Option.map_map]
          have hfx := hsame_w x hwx
          have hfp := hsame_w p hwp
          have hinop : inoAt sh p = inoAt d p := by
            unfold inoAt
            cases h1 : find sh p <;> cases h2 : find d p <;> simp [h1, h2] at hfp ⊢
            · exact comparable_ino_eq hfp
          rw [hinop]
          cases h1 : find sh x <;> cases h2 : find d x <;> simp [h1, h2] at hfx ⊢
          · next o n =>
            have hino := comparable_ino_eq hfx
            have hk := comparable_kind_eq hfx
            rw [hino]
            by_cases hnm : n.ino = m.ino
            · simp only [hnm, ite_true]
              exact comparable_restampWith_eq (writeOn_writes_every_link d p m c).1 rfl rfl
                (fun _ => ⟨rfl, (flagOf_restamp m (c m.ino)).symm⟩)
            · simp only [hnm, ite_false]
              by_cases hdp : inoAt d p = some n.ino
              · simp only [hdp, ite_true]
                have hfx' : find (writeOn d p m c) x = some (restamp n (c n.ino)) := by
                  rw [(writeOn_writes_every_link d p m c).2 x hxp, h2]
                  simp [hnm, hdp]
                exact comparable_restampWith_eq hfx' hino.symm hk.symm (fun hnd => by
                  have hnd' : n.kind ≠ .dir := by rwa [← hk]
                  simp only [comparable, hnd, hnd', ite_false] at hfx
                  subst hfx
                  exact ⟨rfl, (flagOf_restamp o (c o.ino)).symm⟩)
              · simp only [hdp, ite_false]
                exact hfx
      · cases happ
    | removed p =>
      rw [record_eq_of_recordable hrec]
      simp only [ownFits, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        bne_iff_ne, ne_eq] at hfit
      obtain ⟨⟨hwp, hp_some⟩, hnoign⟩ := hfit
      simp only [applyOwn, hp_some, ite_true, Option.some.injEq] at happ
      subst happ
      by_cases hbp : below p x = true
      · rw [recordOnce, find_relink, find_filter_key (g := fun q => !below p q),
          (removeOn_removes_the_tree d p c x).1 hbp]
        simp [hbp]
      · have hbp' : below p x = false := Bool.eq_false_iff.2 hbp
        rw [recordOnce, find_relink, find_filter_key (g := fun q => !below p q),
          (removeOn_removes_the_tree d p c x).2 hbp']
        simp only [hbp', Bool.not_false, ite_true, Option.map_map]
        have hfx := hsame_w x hwx
        cases h1 : find sh x <;> cases h2 : find d x <;> simp [h1, h2] at hfx ⊢
        · next o n =>
          have hino := comparable_ino_eq hfx
          have hk := comparable_kind_eq hfx
          have hcond : (((sh.filter (fun e => below p e.1)).map (·.2.ino)).contains o.ino) =
              (d.any fun e => below p e.1 && e.2.ino == n.ino) := by
            apply Bool.eq_iff_iff.2
            simp only [List.contains_iff_mem, List.mem_map, List.mem_filter, List.any_eq_true,
              Bool.and_eq_true, beq_iff_eq]
            constructor
            · rintro ⟨e, ⟨he, hbe⟩, hei⟩
              have hwe : wanted e.1 = true := hsh_w e he
              have hfe := hsame_w e.1 hwe
              have hse : find sh e.1 = some e.2 := find_of_mem (shadowWF_parts hsh).1 he
              rw [hse] at hfe
              cases hde : find d e.1 with
              | none => simp [hde] at hfe
              | some ne =>
                simp only [hde, Option.map_some, Option.some.injEq] at hfe
                have hne_ino := comparable_ino_eq hfe
                exact ⟨(e.1, ne), find_some_mem hde, hbe, by rw [← hne_ino, hei, hino]⟩
            · rintro ⟨e, he, hbe, hei⟩
              have hwe : wanted e.1 = true := by
                rcases hnoign e he with (hnb | hwe) | hall
                · rw [hbe] at hnb; cases hnb
                · exact hwe
                · exfalso
                  rcases hall (x, n) (find_some_mem h2) with (hbx | hnx) | hne
                  · rw [hbp'] at hbx; cases hbx
                  · rw [hwx] at hnx; cases hnx
                  · exact hne hei.symm
              have hfe := hsame_w e.1 hwe
              have hde : find d e.1 = some e.2 := (wf_find hwf_d).2 he
              rw [hde] at hfe
              cases hse : find sh e.1 with
              | none => simp [hse] at hfe
              | some oe =>
                simp only [hse, Option.map_some, Option.some.injEq] at hfe
                have hoe_ino := comparable_ino_eq hfe
                exact ⟨(e.1, oe), ⟨find_some_mem hse, hbe⟩, by rw [hoe_ino, hei, hino]⟩
          by_cases hc : (d.any fun e => below p e.1 && e.2.ino == n.ino) = true
          · have hc' : (((sh.filter (fun e => below p e.1)).map (·.2.ino)).contains o.ino) = true := hcond.trans hc
            simp only [hc, ite_true]
            have hc'' : o.ino ∈ (sh.filter (fun e => below p e.1)).map (·.2.ino) := List.contains_iff_mem.1 hc'
            rw [ite_eq_left (by simpa [List.mem_map, List.mem_filter] using hc'')]
            have hfx' : find (removeOn d p c) x = some (restamp n (c n.ino)) := by
              rw [(removeOn_removes_the_tree d p c x).2 hbp', h2]; simp [hc]
            exact comparable_restampWith_eq hfx' hino.symm hk.symm (fun hnd => by
              have hnd' : n.kind ≠ .dir := by rwa [← hk]
              simp only [comparable, hnd, hnd', ite_false] at hfx
              subst hfx
              exact ⟨rfl, (flagOf_restamp o (c o.ino)).symm⟩)
          · have hc_f : (d.any fun e => below p e.1 && e.2.ino == n.ino) = false := Bool.eq_false_iff.2 hc
            have hc'_f : (((sh.filter (fun e => below p e.1)).map (·.2.ino)).contains o.ino) = false := hcond.trans hc_f
            simp only [hc_f, hc'_f, Bool.false_eq_true, ite_false]
            exact hfx
    | renamed src dst =>
      rw [record_eq_of_recordable hrec]
      simp only [ownFits, Bool.and_eq_true, Bool.not_eq_true'] at hfit
      obtain ⟨⟨⟨⟨⟨⟨hwsrc, hwdst⟩, _⟩, hnsd⟩, hnds⟩, _⟩, hmn⟩ := hfit
      simp only [applyOwn] at happ
      split at happ
      · cases happ
      · cases hs : find d src with
        | none => simp [hs] at happ
        | some m =>
          simp only [hs] at happ hmn
          have hino_ne : (inoAt d dst == some m.ino) = false := by
            cases hd_dst : find d dst with
            | none => simp [inoAt, hd_dst]
            | some n =>
              simp only [hd_dst, Bool.and_eq_true, bne_iff_ne, ne_eq] at hmn
              simp [inoAt, hd_dst, Ne.symm hmn.2]
          simp only [hino_ne, Bool.false_eq_true, ite_false, Option.some.injEq] at happ
          subst happ
          have hsrc_eq := hsame_w src hwsrc
          rw [hs] at hsrc_eq
          cases hss : find sh src with
          | none => simp [hss] at hsrc_eq
          | some m_sh =>
            simp only [hss, Option.map_some, Option.some.injEq] at hsrc_eq
            have hm_ino := comparable_ino_eq hsrc_eq
            have hm_k := comparable_kind_eq hsrc_eq
            simp only [recordOnce, hss]
            by_cases hbd : below dst x = true
            · obtain ⟨s, rfl⟩ := (below_iff _ _).1 hbd
              have hrest : find (relink recording (renameOn d src dst m c)
                  (sh.filter (fun e => !below src e.1 && !below dst e.1))
                  (m_sh.ino :: (sh.filter (fun e => below dst e.1 && !below src e.1)).map (·.2.ino)))
                  (dst ++ s) = none := by
                rw [find_relink, find_filter_key (g := fun q => !below src q && !below dst q)]
                simp [below_append]
              rw [find_append, hrest, Option.none_or]
              by_cases hs0 : s = []
              · subst hs0
                simp only [List.append_nil]
                rw [find_moved_dst (shadowWF_parts hsh).1 hss,
                  (renameOn_moves_the_tree d src dst m c).1 hs]
                simp only [Option.map_some, Option.some.injEq]
                exact comparable_restampWith_eq ((renameOn_moves_the_tree d src dst m c).1 hs)
                  hm_ino.symm hm_k.symm (fun hnd => by
                    have hnd' : m.kind ≠ .dir := by rwa [← hm_k]
                    simp only [comparable, hnd, hnd', ite_false] at hsrc_eq
                    subst hsrc_eq
                    exact ⟨rfl, (flagOf_restamp m_sh (c m_sh.ino)).symm⟩)
              · rw [find_moved_sub hs0, (renameOn_moves_the_tree d src dst m c).2.1 s hs0, Option.map_map]
                have hws : wanted (src ++ s) = true := wanted_append_left hwsrc hwx
                have hfs := hsame_w (src ++ s) hws
                cases hd_s : find d (src ++ s) with
                | none => simp [hd_s] at hfs ⊢; exact hfs
                | some ns =>
                  have hm_dir : m.kind = .dir := by
                    have hlt : src.length < (src ++ s).length := by
                      simp [Nat.lt_add_of_pos_right (List.length_pos_iff.2 hs0)]
                    have hpos : 0 < src.length := List.length_pos_iff.2 (wanted_ne_nil hwsrc)
                    obtain ⟨m', hm', hdir⟩ := ancestor_mem_keys_any (diskWF_parts hd).2.1
                      (mem_keys.2 ⟨ns, find_some_mem hd_s⟩)
                      (mem_properAncestors.2 ⟨src.length, hpos, hlt, List.take_left.symm⟩)
                    rw [hs] at hm'; cases hm'; exact hdir
                  have hns_ne : ns.ino ≠ m.ino := by
                    intro hi
                    have heq := (hwf_d.2.2.1 (src ++ s, ns) (find_some_mem hd_s) (src, m) (find_some_mem hs) hi).2
                      (by rw [(hwf_d.2.2.1 _ (find_some_mem hd_s) _ (find_some_mem hs) hi).1]; exact hm_dir)
                    apply hs0
                    have := congrArg List.length heq; simp at this; exact this
                  have hdst_none : find d dst = none := by
                    cases hdd : find d dst with
                    | none => rfl
                    | some nd =>
                      simp only [hdd, hm_dir, ne_eq, not_true_eq_false, decide_false, Bool.false_and] at hmn
                      cases hmn
                  have hno_disp : (d.any fun e => below dst e.1 && !below src e.1 && e.2.ino == ns.ino) = false := by
                    rw [List.any_eq_false]
                    intro e he
                    have hnb := wf_no_entry_below_none' hwf_d (wanted_ne_nil hwdst) hdst_none e he
                    simp [hnb]
                  simp only [Option.map_some, Function.comp_def, hns_ne, hno_disp, Bool.false_eq_true,
                    or_self, ite_false]
                  simpa [hd_s] using hfs
            · have hbd' : below dst x = false := Bool.eq_false_iff.2 hbd
              have hmov : find ((sh.filter (fun e => below src e.1)).map (fun e =>
                  if e.1 = src then (dst, restampWith recording (renameOn d src dst m c) dst m_sh)
                  else (moveUnder src dst e.1, e.2))) x = none := by
                apply find_none_iff.2
                simp only [keys, List.mem_map, List.mem_filter, not_exists, not_and]
                rintro _ ⟨e, ⟨_, hbs⟩, rfl⟩ hkey
                split at hkey
                · subst hkey; simp [below_self] at hbd'
                · obtain ⟨r, hr⟩ := (below_iff _ _).1 hbs
                  rw [hr, moveUnder_append] at hkey
                  subst hkey; simp [below_append] at hbd'
              by_cases hbs : below src x = true
              · have hrest : find (relink recording (renameOn d src dst m c)
                    (sh.filter (fun e => !below src e.1 && !below dst e.1))
                    (m_sh.ino :: (sh.filter (fun e => below dst e.1 && !below src e.1)).map (·.2.ino))) x = none := by
                  rw [find_relink, find_filter_key (g := fun q => !below src q && !below dst q)]
                  simp [hbs]
                rw [find_append, hrest, hmov, (renameOn_moves_the_tree d src dst m c).2.2.1 x hbs hbd']
                rfl
              · have hbs' : below src x = false := Bool.eq_false_iff.2 hbs
                rw [find_append, hmov, Option.or_none, find_relink,
                  find_filter_key (g := fun q => !below src q && !below dst q),
                  (renameOn_moves_the_tree d src dst m c).2.2.2 x hbs' hbd']
                simp only [hbs', hbd', Bool.not_false, Bool.and_self, ite_true, Option.map_map]
                have hfx := hsame_w x hwx
                cases h1 : find sh x <;> cases h2 : find d x <;> simp [h1, h2] at hfx ⊢
                · next o n =>
                  have hino := comparable_ino_eq hfx
                  have hk := comparable_kind_eq hfx
                  have hcond : ((m_sh.ino :: (sh.filter (fun e => below dst e.1 && !below src e.1)).map (·.2.ino)).contains o.ino) =
                      decide (n.ino = m.ino ∨ (d.any fun e => below dst e.1 && !below src e.1 && e.2.ino == n.ino) = true) := by
                    apply Bool.eq_iff_iff.2
                    simp only [List.contains_iff_mem, List.mem_cons, List.mem_map, List.mem_filter,
                      decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
                    rw [hino, hm_ino]
                    apply or_congr Iff.rfl
                    constructor
                    · rintro ⟨e, ⟨he, hbe, hns⟩, hei⟩
                      have hwe : wanted e.1 = true := hsh_w e he
                      have hfe := hsame_w e.1 hwe
                      rw [find_of_mem (shadowWF_parts hsh).1 he] at hfe
                      cases hde : find d e.1 with
                      | none => simp [hde] at hfe
                      | some ne =>
                        simp only [hde, Option.map_some, Option.some.injEq] at hfe
                        have hne_ino := comparable_ino_eq hfe
                        exact ⟨(e.1, ne), find_some_mem hde, ⟨hbe, hns⟩, by rw [← hne_ino, hei]⟩
                    · rintro ⟨e, he, ⟨hbe, hns⟩, hei⟩
                      cases hdd : find d dst with
                      | none =>
                        have := wf_no_entry_below_none' hwf_d (wanted_ne_nil hwdst) hdd e he
                        rw [hbe] at this; cases this
                      | some nd =>
                        simp only [hdd, Bool.and_eq_true, decide_eq_true_eq] at hmn
                        have he_eq : e.1 = dst := wf_no_strict_below_nondir hwf_d (wanted_ne_nil hwdst) hdd hmn.1.2 e he hbe
                        have hfe := hsame_w dst hwdst
                        rw [hdd] at hfe
                        cases hsd : find sh dst with
                        | none => simp [hsd] at hfe
                        | some od =>
                          simp only [hsd, Option.map_some, Option.some.injEq] at hfe
                          have hod_ino := comparable_ino_eq hfe
                          have he2 : e.2 = nd := by
                            have h1' := (wf_find hwf_d).2 he
                            rw [he_eq, hdd] at h1'; exact Option.some.inj h1'.symm
                          refine ⟨(dst, od), ⟨find_some_mem hsd, below_self dst, he_eq ▸ hns⟩, ?_⟩
                          rw [hod_ino, ← he2, hei]
                  by_cases hc : n.ino = m.ino ∨ (d.any fun e => below dst e.1 && !below src e.1 && e.2.ino == n.ino) = true
                  · have hc' : ((m_sh.ino :: (sh.filter (fun e => below dst e.1 && !below src e.1)).map (·.2.ino)).contains o.ino) = true := by
                      rw [hcond]; exact decide_eq_true hc
                    simp only [hc, ite_true]
                    have hc'' : o.ino ∈ m_sh.ino :: (sh.filter (fun e => below dst e.1 && !below src e.1)).map (·.2.ino) :=
                      List.contains_iff_mem.1 hc'
                    rw [ite_eq_left (by simpa [List.mem_cons, List.mem_map, List.mem_filter] using hc'')]
                    have hfx' : find (renameOn d src dst m c) x = some (restamp n (c n.ino)) := by
                      rw [(renameOn_moves_the_tree d src dst m c).2.2.2 x hbs' hbd', h2]
                      simp only [Option.map_some, hc, ite_true]
                    exact comparable_restampWith_eq hfx' hino.symm hk.symm (fun hnd => by
                      have hnd' : n.kind ≠ .dir := by rwa [← hk]
                      simp only [comparable, hnd, hnd', ite_false] at hfx
                      subst hfx
                      exact ⟨rfl, (flagOf_restamp o (c o.ino)).symm⟩)
                  · have hc' : ((m_sh.ino :: (sh.filter (fun e => below dst e.1 && !below src e.1)).map (·.2.ino)).contains o.ino) = false := by
                      rw [hcond]; exact decide_eq_false hc
                    simp only [hc, ite_false]
                    have hc'' : o.ino ∉ m_sh.ino :: (sh.filter (fun e => below dst e.1 && !below src e.1)).map (·.2.ino) := by
                      intro hm; have := List.contains_iff_mem.2 hm; rw [hc'] at this; cases this
                    rw [ite_eq_right (by simpa [List.mem_cons, List.mem_map, List.mem_filter] using hc'')]
                    exact hfx
    | wroteAll ws =>
      have hbatch := a_batch_of_own_writes_is_recorded_as_one_after_another sh d' ws hrec x
      rw [hbatch]
      have hrec_each : ∀ w ∈ ws, recordable d' (.wrote w.1 w.2) = true := by
        simp only [recordable, List.all_eq_true] at hrec ⊢; exact hrec
      have hws_w : ∀ w ∈ ws, wanted w.1 = true := by
        simp only [recordable, List.all_eq_true, Bool.and_eq_true] at hrec
        exact fun w hw => (hrec w hw).1
      simp only [applyOwn] at happ
      let Good (t1 t2 : Table) : Prop :=
        ∀ y, wanted y = true →
          ((find t1 y).map comparable = (find t2 y).map comparable) ∨
          (contentAndFlagAt t1 y = contentAndFlagAt t2 y ∧
            ∃ q, wanted q = true ∧ inoAt t2 q = inoAt t2 y ∧
              (find d' q).map (fun m => (m.ino, m.kind)) ≠ (find t2 y).map (fun m => (m.ino, m.kind)))
      have hgood_start : Good sh d := fun y hy => Or.inl (hsame_w y hy)
      have hgood_cf : ∀ {t1 t2}, Good t1 t2 → ∀ y, wanted y = true → contentAndFlagAt t1 y = contentAndFlagAt t2 y := by
        intro t1 t2 hg y hy
        rcases hg y hy with h1 | h2
        · unfold contentAndFlagAt contentAndFlagOf
          cases ha : find t1 y <;> cases hb : find t2 y <;> simp [ha, hb] at h1 ⊢
          simp [h1]
        · exact h2.1
      have hgood_ino : ∀ {t1 t2}, Good t1 t2 → ∀ y, wanted y = true → inoAt t1 y = inoAt t2 y := by
        intro t1 t2 hg y hy
        have hcf := hgood_cf hg y hy
        unfold inoAt; unfold contentAndFlagAt at hcf
        cases ha : find t1 y <;> cases hb : find t2 y <;> simp [ha, hb] at hcf ⊢
        · next o n =>
          have := congrArg Prod.fst hcf
          by_cases hk1 : o.kind = .dir <;> by_cases hk2 : n.kind = .dir <;>
            simp [contentAndFlagOf, comparable, hk1, hk2] at this <;> exact this
      suffices ∀ (rem : List (Path × Meta)) (t1 t2 : Table),
          (∀ w ∈ rem, recordable d' (.wrote w.1 w.2) = true) →
          (∀ w ∈ rem, wanted w.1 = true) →
          WF t2 →
          Good t1 t2 →
          rem.foldlM (applyWrite c) t2 = some d' →
          Good (rem.foldl (fun t w => record t d' (.wrote w.1 w.2)) t1) d' by
        have hfin := this ws sh d hrec_each hws_w hwf_d hgood_start happ x hwx
        rcases hfin with h1 | ⟨_, q, _, hq_ino, hq_ne⟩
        · exact h1
        · exfalso
          apply hq_ne
          cases h1 : find d' q <;> cases h2 : find d' x <;> simp [inoAt, h1, h2] at hq_ino ⊢
          · next mq mx =>
            have heq : mq = mx := (hwf_d'.2.2.1 (q, mq) (find_some_mem h1) (x, mx) (find_some_mem h2) hq_ino).1
            rw [heq]; exact ⟨rfl, rfl⟩
      intro rem
      induction rem with
      | nil =>
        intro t1 t2 _ _ _ hg hfl
        simp only [List.foldlM_nil, pure, Option.some.injEq] at hfl
        subst hfl; exact hg
      | cons w rem' ih =>
        intro t1 t2 hre hww hwt2 hg hfl
        simp only [List.foldlM_cons] at hfl
        cases hw1 : applyWrite c t2 w with
        | none => simp [hw1] at hfl
        | some t2_1 =>
          simp only [hw1, bind, Option.bind] at hfl
          have hrec_w := hre w List.mem_cons_self
          have hwp := hww w List.mem_cons_self
          rw [List.foldl_cons, record_eq_of_recordable hrec_w]
          apply ih _ t2_1 (fun u hu => hre u (List.mem_cons_of_mem _ hu))
            (fun u hu => hww u (List.mem_cons_of_mem _ hu)) (wf_apply_write hwt2 hw1) _ hfl
          have ht2_eq : t2_1 = writeOn t2 w.1 w.2 c := by
            simp only [applyWrite] at hw1
            split at hw1
            · exact (Option.some.inj hw1).symm
            · cases hw1
          have hcf_step : ∀ y, wanted y = true →
              contentAndFlagAt (recordWrite recording d' t1 w.1 w.2) y = contentAndFlagAt t2_1 y := by
            intro y hy
            rw [ht2_eq]
            by_cases hyw : y = w.1
            · subst hyw
              simp only [contentAndFlagAt, find_recordWrite_eq, (writeOn_writes_every_link t2 w.1 w.2 c).1,
                Option.map_some, contentAndFlagOf_restampWith, contentAndFlagOf_restamp]
            · simp only [contentAndFlagAt, find_recordWrite_ne _ _ _ _ hyw,
                (writeOn_writes_every_link t2 w.1 w.2 c).2 y hyw, Option.map_map]
              have hfy := hgood_cf hg y hy
              simp only [contentAndFlagAt] at hfy
              cases h1 : find t1 y <;> cases h2 : find t2 y <;> simp [h1, h2] at hfy ⊢
              · next n1 n2 =>
                have hino : n1.ino = n2.ino := by
                  have := congrArg Prod.fst hfy
                  by_cases hk1 : n1.kind = .dir <;> by_cases hk2 : n2.kind = .dir <;>
                    simp [contentAndFlagOf, comparable, hk1, hk2] at this <;> exact this
                simp only [hino]
                by_cases hnm : n2.ino = w.2.ino
                · simp [hnm, contentAndFlagOf_restampWith, contentAndFlagOf_restamp]
                · simp only [hnm, ite_false]
                  split <;> split <;> simp [contentAndFlagOf_restampWith, contentAndFlagOf_restamp, hfy]
          have hcdiv_w : ∀ z m, find d' z = some m → m.ino = w.2.ino → m.cstamp / 2 = c w.2.ino := by
            apply foldlM_applyWrite_cstamp_div rem' t2_1 d' hfl w.2.ino
            intro z m hz hmi
            rw [ht2_eq] at hz
            by_cases hzw : z = w.1
            · subst hzw
              rw [(writeOn_writes_every_link t2 w.1 w.2 c).1] at hz
              cases hz
              exact (restamp_sets_the_ctime_and_keeps_the_flag w.2 (c w.2.ino)).2.2.2.1
            · rw [(writeOn_writes_every_link t2 w.1 w.2 c).2 z hzw] at hz
              cases htz : find t2 z with
              | none => simp [htz] at hz
              | some n =>
                simp only [htz, Option.map_some, Option.some.injEq] at hz
                subst hz
                by_cases hnm : n.ino = w.2.ino
                · simp only [hnm, ite_true]
                  exact (restamp_sets_the_ctime_and_keeps_the_flag w.2 (c w.2.ino)).2.2.2.1
                · simp only [hnm, ite_false] at hmi ⊢
                  split at hmi
                  · simp only [restamp_ino] at hmi; exact absurd hmi hnm
                  · exact absurd hmi hnm
          intro y hy
          change ((find (recordWrite recording d' t1 w.1 w.2) y).map comparable = (find t2_1 y).map comparable) ∨ _
          by_cases hyw : y = w.1
          · subst hyw
            rw [ht2_eq, find_recordWrite_eq, (writeOn_writes_every_link t2 w.1 w.2 c).1]
            by_cases hdp : (find d' w.1).map (fun m => (m.ino, m.kind)) = some (w.2.ino, w.2.kind)
            · left
              cases hfdp : find d' w.1 with
              | none => simp [hfdp] at hdp
              | some nd =>
                simp only [hfdp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdp
                simp only [Option.map_some, Option.some.injEq]
                have hcd := hcdiv_w w.1 nd hfdp hdp.1
                rw [restampWith_eq_of_find hfdp hdp.1 hdp.2, hcd]
            · right
              refine ⟨by rw [← ht2_eq]; exact hcf_step w.1 hy, w.1, hwp, rfl, ?_⟩
              simpa [(writeOn_writes_every_link t2 w.1 w.2 c).1] using hdp
          · by_cases hy_ino : inoAt t2 y = some w.2.ino
            · obtain ⟨n, htn, hni⟩ := inoAt_eq_some.1 hy_ino
              have hso : ∃ o, find t1 y = some o ∧ o.ino = w.2.ino :=
                inoAt_eq_some.1 ((hgood_ino hg y hy).trans hy_ino)
              obtain ⟨o, hto, hoi⟩ := hso
              rw [ht2_eq, find_recordWrite_ne _ _ _ _ hyw, (writeOn_writes_every_link t2 w.1 w.2 c).2 y hyw,
                hto, htn]
              simp only [hoi, hni, ite_true, Option.map_some]
              by_cases hdp : (find d' w.1).map (fun m => (m.ino, m.kind)) = some (w.2.ino, w.2.kind)
              · left
                cases hfdp : find d' w.1 with
                | none => simp [hfdp] at hdp
                | some nd =>
                  simp only [hfdp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdp
                  have hcd := hcdiv_w w.1 nd hfdp hdp.1
                  simp only [Option.some.injEq]
                  rw [restampWith_eq_of_find hfdp hdp.1 hdp.2, hcd]
              · right
                refine ⟨by rw [← ht2_eq]; exact hcf_step y hy, w.1, hwp, ?_, ?_⟩
                · simp [inoAt, (writeOn_writes_every_link t2 w.1 w.2 c).1,
                    (writeOn_writes_every_link t2 w.1 w.2 c).2 y hyw, htn, hni]
                · simpa [(writeOn_writes_every_link t2 w.1 w.2 c).2 y hyw, htn, hni] using hdp
            · by_cases hsame_p : (inoAt t2 y).isSome = true ∧ inoAt t2 w.1 = inoAt t2 y
              · obtain ⟨his, hpw⟩ := hsame_p
                cases htn : find t2 y with
                | none => simp [inoAt, htn] at his
                | some n =>
                  have hni : n.ino ≠ w.2.ino := fun h => hy_ino (by simp [inoAt, htn, h])
                  have hso : ∃ o, find t1 y = some o ∧ contentAndFlagOf o = contentAndFlagOf n := by
                    have hcf := hgood_cf hg y hy
                    simp only [contentAndFlagAt, htn, Option.map_some] at hcf
                    cases hto : find t1 y with
                    | none => simp [hto] at hcf
                    | some o => exact ⟨o, rfl, by simpa [hto] using hcf⟩
                  obtain ⟨o, hto, hcfo⟩ := hso
                  have hoi : o.ino = n.ino := by
                    have := congrArg Prod.fst hcfo
                    by_cases hk1 : o.kind = .dir <;> by_cases hk2 : n.kind = .dir <;>
                      simp [contentAndFlagOf, comparable, hk1, hk2] at this <;> exact this
                  have hok : o.kind = n.kind := by
                    have := congrArg (fun p => p.2.1) hcfo
                    by_cases hk1 : o.kind = .dir <;> by_cases hk2 : n.kind = .dir <;>
                      simp [contentAndFlagOf, comparable, hk1, hk2] at this <;> simp [hk1, hk2, this]
                  have hino_p : inoAt t1 w.1 = some o.ino := by
                    rw [hgood_ino hg w.1 hwp, hpw, hoi]; simp [inoAt, htn]
                  have hino_p2 : inoAt t2 w.1 = some n.ino := by rw [hpw]; simp [inoAt, htn]
                  have hcdiv_n : ∀ z m, find d' z = some m → m.ino = n.ino → m.cstamp / 2 = c n.ino := by
                    apply foldlM_applyWrite_cstamp_div rem' t2_1 d' hfl n.ino
                    intro z m hz hmi
                    rw [ht2_eq] at hz
                    by_cases hzw : z = w.1
                    · subst hzw
                      rw [(writeOn_writes_every_link t2 w.1 w.2 c).1] at hz
                      cases hz
                      simp only [restamp_ino] at hmi
                      exact absurd hmi.symm hni
                    · rw [(writeOn_writes_every_link t2 w.1 w.2 c).2 z hzw] at hz
                      cases htz : find t2 z with
                      | none => simp [htz] at hz
                      | some k =>
                        simp only [htz, Option.map_some, Option.some.injEq] at hz
                        subst hz
                        by_cases hkm : k.ino = w.2.ino
                        · simp only [hkm, ite_true, restamp_ino] at hmi
                          exact absurd hmi.symm hni
                        · simp only [hkm, ite_false] at hmi ⊢
                          by_cases hkp : inoAt t2 w.1 = some k.ino
                          · simp only [hkp, ite_true, restamp_ino] at hmi ⊢
                            rw [hmi]
                            exact (restamp_sets_the_ctime_and_keeps_the_flag k (c n.ino)).2.2.2.1
                          · simp only [hkp, ite_false] at hmi
                            rw [hmi] at hkp; exact absurd hino_p2 hkp
                  by_cases hdy : (find d' y).map (fun m => (m.ino, m.kind)) = some (n.ino, n.kind)
                  · left
                    rw [ht2_eq, find_recordWrite_ne _ _ _ _ hyw, (writeOn_writes_every_link t2 w.1 w.2 c).2 y hyw,
                      hto, htn]
                    simp only [hoi, hni, ite_false, hino_p, hino_p2, ite_true, Option.map_some, Option.some.injEq]
                    cases hfdy : find d' y with
                    | none => simp [hfdy] at hdy
                    | some nd =>
                      simp only [hfdy, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdy
                      have hcd := hcdiv_n y nd hfdy hdy.1
                      rw [restampWith_eq_of_find hfdy (hdy.1.trans hoi.symm) (hdy.2.trans hok.symm), hcd]
                      by_cases hdir : n.kind = .dir
                      · have hdir' : o.kind = .dir := hok.trans hdir
                        simp only [comparable, restamp_kind, hdir, hdir', ite_true, restamp_ino]
                        cases o; cases n; simp_all
                      · have hdir' : o.kind ≠ .dir := by rwa [hok]
                        simp only [comparable, hdir, hdir', ite_false, restamp]
                        simp only [contentAndFlagOf, comparable, hdir, hdir', ite_false, Prod.mk.injEq] at hcfo
                        cases o; cases n
                        simp only [Meta.mk.injEq] at hoi hok hcfo ⊢
                        exact ⟨hoi, hok, hcfo.2.2.1, by rw [hcfo.2.2.2]⟩
                  · right
                    refine ⟨hcf_step y hy, y, hy, rfl, ?_⟩
                    simpa [ht2_eq, (writeOn_writes_every_link t2 w.1 w.2 c).2 y hyw, htn, hni, hino_p2] using hdy
              · have hrec_eq : find (recordWrite recording d' t1 w.1 w.2) y = find t1 y := by
                  rw [find_recordWrite_ne _ _ _ _ hyw]
                  cases hto : find t1 y with
                  | none => rfl
                  | some o =>
                    have htn_ino : inoAt t2 y = some o.ino := by
                      rw [← hgood_ino hg y hy]; simp [inoAt, hto]
                    have hoi : o.ino ≠ w.2.ino := fun h => hy_ino (h ▸ htn_ino)
                    have hnp : inoAt t1 w.1 ≠ some o.ino := by
                      intro h
                      apply hsame_p
                      refine ⟨by simp [htn_ino], ?_⟩
                      rw [← hgood_ino hg w.1 hwp, h, htn_ino]
                    simp [hoi, hnp]
                have ht2_unch : find t2_1 y = find t2 y := by
                  rw [ht2_eq, (writeOn_writes_every_link t2 w.1 w.2 c).2 y hyw]
                  cases htn : find t2 y with
                  | none => rfl
                  | some n =>
                    have hni : n.ino ≠ w.2.ino := fun h => hy_ino (by simp [inoAt, htn, h])
                    have hnp : inoAt t2 w.1 ≠ some n.ino := by
                      intro h
                      apply hsame_p
                      refine ⟨by simp [inoAt, htn], by rw [h]; simp [inoAt, htn]⟩
                    simp [hni, hnp]
                rw [hrec_eq, ht2_unch]
                rcases hg y hy with h1 | ⟨hcf, q, hqw, hq_ino, hq_ne⟩
                · exact Or.inl h1
                · cases hty : find t2 y with
                  | none =>
                    left
                    have h1 : find t1 y = none := by
                      cases hto : find t1 y with
                      | none => rfl
                      | some _ => simp [contentAndFlagAt, hto, hty] at hcf
                    simp [h1]
                  | some ny =>
                    right
                    refine ⟨hcf_step y hy, q, hqw, ?_, ?_⟩
                    · have hqw_ne : q ≠ w.1 := by
                        intro h; subst h
                        exact hsame_p ⟨by simp [inoAt, hty], hq_ino⟩
                      have hq_ino' : inoAt t2_1 q = inoAt t2 q := by
                        rw [ht2_eq, inoAt, (writeOn_writes_every_link t2 w.1 w.2 c).2 q hqw_ne]
                        cases hfq : find t2 q with
                        | none => simp [inoAt, hfq]
                        | some mq =>
                          have hmi : mq.ino ≠ w.2.ino := by
                            intro h; apply hy_ino; rw [← hq_ino]; simp [inoAt, hfq, h]
                          simp only [hmi, ite_false, Option.map_some]
                          by_cases hqp : Option.map (fun x => x.ino) (find t2 w.1) = some mq.ino <;>
                            simp only [hqp, ite_true, ite_false, restamp_ino, inoAt, hfq, Option.map_some]
                      rw [hq_ino', hq_ino]
                      simp only [inoAt, ht2_unch, hty]
                    · exact by simpa [hty] using hq_ne
  · have hwx' : wanted x = false := Bool.eq_false_iff.2 hwx
    have h1 : find (record sh d' op) x = none := by
      apply find_none_iff.2
      intro hm
      obtain ⟨m, hm⟩ := mem_keys.1 hm
      have := record_preserves_wanted hsh_w (x, m) hm
      rw [hwx'] at this; cases this
    rw [h1, view_find, hwx']
    rfl

private theorem restamp_self_of_div {n : Meta} {k : Nat} (h : n.cstamp / 2 = k) :
    restamp n k = n := by
  cases n
  simp only [restamp, flagOf, Meta.mk.injEq, true_and] at h ⊢
  omega

private theorem foldlM_applyWrite_written_eq {c : Nat → Nat} :
    ∀ (ws : List (Path × Meta)) (S : List Path) (t0 t1 d0' d1' : Table),
      (∀ y ∈ S, find t0 y = find t1 y ∧ ∀ n, find t0 y = some n → n.cstamp / 2 = c n.ino) →
      ws.foldlM (applyWrite c) t0 = some d0' →
      ws.foldlM (applyWrite c) t1 = some d1' →
      ∀ y ∈ S ++ ws.map (·.1), find d0' y = find d1' y
  | [], S, t0, t1, d0', d1', hS, h0, h1 => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h0 h1
    subst h0 h1
    intro y hy
    simp only [List.map_nil, List.append_nil] at hy
    exact (hS y hy).1
  | w :: ws', S, t0, t1, d0', d1', hS, h0, h1 => by
    simp only [List.foldlM_cons] at h0 h1
    cases hw0 : applyWrite c t0 w with
    | none => simp [hw0] at h0
    | some t0_1 =>
      cases hw1 : applyWrite c t1 w with
      | none => simp [hw1] at h1
      | some t1_1 =>
        simp only [hw0, hw1, bind, Option.bind] at h0 h1
        have ht0 : t0_1 = writeOn t0 w.1 w.2 c := by
          simp only [applyWrite] at hw0; split at hw0
          · exact (Option.some.inj hw0).symm
          · cases hw0
        have ht1 : t1_1 = writeOn t1 w.1 w.2 c := by
          simp only [applyWrite] at hw1; split at hw1
          · exact (Option.some.inj hw1).symm
          · cases hw1
        have hS' : ∀ y ∈ w.1 :: S,
            find t0_1 y = find t1_1 y ∧ ∀ n, find t0_1 y = some n → n.cstamp / 2 = c n.ino := by
          intro y hy
          rw [ht0, ht1]
          by_cases hyw : y = w.1
          · subst hyw
            rw [(writeOn_writes_every_link t0 w.1 w.2 c).1, (writeOn_writes_every_link t1 w.1 w.2 c).1]
            refine ⟨rfl, fun n hn => ?_⟩
            cases hn
            exact (restamp_sets_the_ctime_and_keeps_the_flag w.2 (c w.2.ino)).2.2.2.1
          · have hyS : y ∈ S := by
              rcases List.mem_cons.1 hy with rfl | hy'
              · exact absurd rfl hyw
              · exact hy'
            obtain ⟨heq, hdiv⟩ := hS y hyS
            rw [(writeOn_writes_every_link t0 w.1 w.2 c).2 y hyw,
                (writeOn_writes_every_link t1 w.1 w.2 c).2 y hyw, heq]
            cases hfy : find t1 y with
            | none => exact ⟨rfl, fun _ hn => by cases hn⟩
            | some n =>
              have hdn : n.cstamp / 2 = c n.ino := hdiv n (heq.trans hfy)
              have hrs : restamp n (c n.ino) = n := restamp_self_of_div hdn
              simp only [Option.map_some, hrs, ite_self]
              refine ⟨trivial, fun m hm => ?_⟩
              simp only [Option.some.injEq] at hm; subst hm
              by_cases hnm : n.ino = w.2.ino
              · simp only [hnm, ite_true]
                exact (restamp_sets_the_ctime_and_keeps_the_flag w.2 (c w.2.ino)).2.2.2.1
              · simp only [hnm, ite_false]; exact hdn
        have hres := foldlM_applyWrite_written_eq ws' (w.1 :: S) t0_1 t1_1 d0' d1' hS' h0 h1
        intro y hy
        apply hres y
        simp only [List.mem_append, List.map_cons, List.mem_cons] at hy ⊢
        rcases hy with hy | rfl | hy
        · exact Or.inl (Or.inr hy)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hy

private theorem normalise_event_diff {sh d : Table} {e : Event}
    (he : e ∈ (normalise sh ⟨d, none, id⟩ wholeVault).events) :
    ∃ x, eventNames e x = true ∧ wanted x = true ∧ (find sh x).map comparable ≠ (find d x).map comparable := by
  let fs : Fs := ⟨d, none, id⟩
  let s := scope correct sh fs wholeVault
  let mv := moves correct sh d s
  simp only [normalise, normaliseWith, List.mem_append, List.mem_flatMap] at he
  rcases he with hren | ⟨p, hp, hpe⟩
  · simp only [renameEvents, List.mem_filterMap] at hren
    obtain ⟨m, hm, hme⟩ := hren
    have hcand : m ∈ candidates correct sh d s :=
      (accept_sublist sh ((candidates correct sh d s).length + 1) (candidates correct sh d s)).subset hm
    obtain ⟨i, hic⟩ := cand_spec hcand
    cases h1 : find sh m.1 <;> cases h2 : find d m.2 <;> simp [h1, h2] at hme
    · next o n =>
      subst hme
      refine ⟨m.1, by simp [eventNames, preSubject], scope_wanted hic.ps, ?_⟩
      intro heq
      apply hic.pd
      rw [← hic.psh]
      unfold inoAt
      cases h3 : find d m.1 with
      | none => simp [h1, h3] at heq
      | some n1 =>
        simp only [h1, h3, Option.map_some, Option.some.injEq] at heq ⊢
        exact (comparable_ino_eq heq).symm
  · refine ⟨p, ?_, scope_wanted hp, ?_⟩
    · change e ∈ pathEvents correct sh d mv p at hpe
      unfold pathEvents at hpe
      cases h1 : find sh p <;> cases h2 : find d p <;> simp only [h1, h2] at hpe
      · simp at hpe
      · split at hpe <;> simp at hpe
        subst hpe; simp [eventNames, postSubject]
      · split at hpe <;> simp at hpe
        subst hpe; simp [eventNames, preSubject]
      · split at hpe
        · split at hpe <;> simp at hpe
          subst hpe; simp [eventNames, postSubject]
        · split at hpe
          · simp at hpe
          · split at hpe
            · simp at hpe; subst hpe; simp [eventNames, postSubject]
            · simp only [correct_foldReplace, ite_true, List.mem_singleton] at hpe
              subst hpe; simp [eventNames, postSubject]
    · change e ∈ pathEvents correct sh d mv p at hpe
      unfold pathEvents at hpe
      cases h1 : find sh p <;> cases h2 : find d p <;> simp [h1, h2] at hpe ⊢
      · next o n =>
        intro heq
        by_cases hsm : sameMeta correct o n = true
        · simp only [hsm, ite_true] at hpe
          split at hpe
          · next hcond =>
            obtain ⟨hndir, hmd⟩ := hcond
            have ho_ndir : o.kind ≠ .dir := by
              rw [comparable_kind_eq heq]; exact hndir
            simp only [comparable, ho_ndir, hndir, ite_false] at heq
            subst heq
            simp [metaDiffers] at hmd
          · simp at hpe
        · apply hsm
          simp [sameMeta, correct_kindIdentity, comparable_ino_eq heq, comparable_kind_eq heq]

private theorem record_comparable_congr_of_sameAt {sh d0 d1 d0' d1' : Table} {op : Own} {c : Nat → Nat} {x : Path}
    (hfit0 : ownFits d0 op = true) (hfit1 : ownFits d1 op = true)
    (happ0 : applyOwn op d0 c = some d0') (happ1 : applyOwn op d1 c = some d1')
    (hsame_x : (find d0' x).map comparable = (find d1' x).map comparable) :
    (find (record sh d1' op) x).map comparable = (find (record sh d0' op) x).map comparable := by
  have hrec0 := recordable_of_applyOwn hfit0 happ0
  have hrec1 := recordable_of_applyOwn hfit1 happ1
  rw [record_eq_of_recordable hrec0, record_eq_of_recordable hrec1]
  cases op with
  | wrote p m =>
    have hdp : find d0' p = find d1' p := by
      simp only [applyOwn, applyWrite] at happ0 happ1
      split at happ0 <;> split at happ1 <;> simp at happ0 happ1
      subst happ0 happ1
      rw [(writeOn_writes_every_link d0 p m c).1, (writeOn_writes_every_link d1 p m c).1]
    by_cases hxp : x = p
    · subst hxp
      simp only [recordOnce, find_recordWrite_eq, Option.map_some, Option.some.injEq]
      exact comparable_restampWith_congr (by rw [hdp])
    · simp only [recordOnce, find_recordWrite_ne _ _ _ _ hxp, Option.map_map]
      cases find sh x with
      | none => rfl
      | some n =>
        simp only [Option.map_some, Function.comp_def, Option.some.injEq]
        by_cases hnm : n.ino = m.ino
        · simp only [hnm, ite_true]
          exact comparable_restampWith_congr (by rw [hdp])
        · simp only [hnm, ite_false]
          by_cases hsp : inoAt sh p = some n.ino
          · simp only [hsp, ite_true]
            exact comparable_restampWith_congr hsame_x.symm
          · simp only [hsp, ite_false]
  | removed p =>
    simp only [recordOnce, find_relink, Option.map_map]
    cases find (sh.filter (fun e => !below p e.1)) x with
    | none => rfl
    | some n =>
      simp only [Option.map_some, Function.comp_def, Option.some.injEq]
      split
      · exact comparable_restampWith_congr hsame_x.symm
      · rfl
  | renamed src dst =>
    simp only [recordOnce]
    cases hs : find sh src with
    | none => rfl
    | some m =>
      simp only [find_append]
      have hrel_none : ∀ D, find (relink recording D (sh.filter (fun e => !below src e.1 && !below dst e.1))
          (m.ino :: (sh.filter (fun e => below dst e.1 && !below src e.1)).map (·.2.ino))) x = none ↔
          find (sh.filter (fun e => !below src e.1 && !below dst e.1)) x = none := by
        intro D; simp [find_relink]
      cases hfr : find (sh.filter (fun e => !below src e.1 && !below dst e.1)) x with
      | none =>
        rw [(hrel_none d1').2 hfr, (hrel_none d0').2 hfr, Option.none_or, Option.none_or]
        have hmov : ∀ l : Table,
            (find (l.map (fun e => if e.1 = src then (dst, restampWith recording d1' dst m) else (moveUnder src dst e.1, e.2))) x).map comparable =
            (find (l.map (fun e => if e.1 = src then (dst, restampWith recording d0' dst m) else (moveUnder src dst e.1, e.2))) x).map comparable := by
          intro l
          induction l with
          | nil => rfl
          | cons e es ih =>
            simp only [List.map_cons]
            by_cases he : e.1 = src
            · simp only [he, ite_true, find_cons]
              by_cases hdx : dst = x
              · subst hdx
                simp only [ite_true, Option.map_some, Option.some.injEq]
                exact comparable_restampWith_congr hsame_x.symm
              · rw [ite_eq_right hdx, ite_eq_right hdx, ih]
            · simp only [he, ite_false, find_cons]
              by_cases hmx : moveUnder src dst e.1 = x
              · simp [hmx]
              · rw [ite_eq_right hmx, ite_eq_right hmx, ih]
        exact hmov _
      | some n =>
        rw [find_relink, find_relink, hfr]
        simp only [Option.map_some, Option.some_or, Option.some.injEq]
        split
        · exact comparable_restampWith_congr hsame_x.symm
        · rfl
  | wroteAll ws =>
    rw [← record_eq_of_recordable hrec0, ← record_eq_of_recordable hrec1]
    rw [a_batch_of_own_writes_is_recorded_as_one_after_another sh d0' ws hrec0 x,
        a_batch_of_own_writes_is_recorded_as_one_after_another sh d1' ws hrec1 x]
    have hrec0_each : ∀ w ∈ ws, recordable d0' (.wrote w.1 w.2) = true := by
      simp only [recordable, List.all_eq_true] at hrec0 ⊢; exact hrec0
    have hrec1_each : ∀ w ∈ ws, recordable d1' (.wrote w.1 w.2) = true := by
      simp only [recordable, List.all_eq_true] at hrec1 ⊢; exact hrec1
    have hwritten : ∀ w ∈ ws, find d0' w.1 = find d1' w.1 := by
      intro w hw
      exact foldlM_applyWrite_written_eq ws [] d0 d1 d0' d1' (fun _ h => by cases h) happ0 happ1
        w.1 (by simp only [List.mem_append, List.mem_map]; exact Or.inr ⟨w, hw, rfl⟩)
    suffices ∀ (rem : List (Path × Meta)) (t0 t1 : Table),
        (∀ w ∈ rem, recordable d0' (.wrote w.1 w.2) = true) →
        (∀ w ∈ rem, recordable d1' (.wrote w.1 w.2) = true) →
        (∀ w ∈ rem, find d0' w.1 = find d1' w.1) →
        (∀ y, inoAt t0 y = inoAt t1 y) →
        (find t0 x).map comparable = (find t1 x).map comparable →
        (find (rem.foldl (fun t w => record t d1' (.wrote w.1 w.2)) t1) x).map comparable =
        (find (rem.foldl (fun t w => record t d0' (.wrote w.1 w.2)) t0) x).map comparable by
      exact this ws sh sh hrec0_each hrec1_each hwritten (fun _ => rfl) rfl
    intro rem
    induction rem with
    | nil => intro t0 t1 _ _ _ _ hx; exact hx.symm
    | cons w rem' ih =>
      intro t0 t1 hr0 hr1 hwr hino hx
      have h0w := hr0 w List.mem_cons_self
      have h1w := hr1 w List.mem_cons_self
      have hdw := hwr w List.mem_cons_self
      rw [List.foldl_cons, List.foldl_cons, record_eq_of_recordable h0w, record_eq_of_recordable h1w]
      apply ih _ _ (fun u hu => hr0 u (List.mem_cons_of_mem _ hu))
        (fun u hu => hr1 u (List.mem_cons_of_mem _ hu))
        (fun u hu => hwr u (List.mem_cons_of_mem _ hu))
      · intro y
        simp only [recordOnce, inoAt_recordWrite]
        split
        · rfl
        · exact hino y
      · by_cases hxw : x = w.1
        · subst hxw
          simp only [recordOnce, find_recordWrite_eq, Option.map_some, Option.some.injEq]
          exact comparable_restampWith_congr (by rw [hdw])
        · simp only [recordOnce, find_recordWrite_ne _ _ _ _ hxw, Option.map_map, hino w.1]
          cases h1 : find t0 x <;> cases h2 : find t1 x <;> simp [h1, h2] at hx ⊢
          · next n0 n1 =>
            have hni := comparable_ino_eq hx
            rw [hni]
            by_cases hnm : n1.ino = w.2.ino
            · simp only [hnm, ite_true]
              exact comparable_restampWith_congr (by rw [hdw])
            · simp only [hnm, ite_false]
              by_cases htp : inoAt t1 w.1 = some n1.ino
              · simp only [htp, ite_true]
                have hstep1 : comparable (restampWith recording d0' x n0) = comparable (restampWith recording d0' x n1) := by
                  unfold restampWith
                  cases hfd : find d0' x with
                  | none => exact hx
                  | some nd =>
                    have hnk := comparable_kind_eq hx
                    simp only [recording, Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and,
                      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hni, hnk]
                    by_cases hc : nd.ino = n1.ino ∧ nd.kind = n1.kind
                    · simp only [hc, and_self, ite_true]
                      by_cases hdir : n1.kind = .dir
                      · have hdir0 : n0.kind = .dir := hnk.trans hdir
                        simp only [comparable, restamp_kind, hdir, hdir0, ite_true, restamp_ino]
                        cases n0; cases n1; simp_all
                      · have hdir0 : n0.kind ≠ .dir := by rwa [hnk]
                        simp only [comparable, hdir, hdir0, ite_false] at hx
                        rw [hx]
                    · simp only [hc, ite_false]; exact hx
                exact hstep1.trans (comparable_restampWith_congr hsame_x)
              · simp only [htp, ite_false]; exact hx

theorem the_next_rescan_reports_only_outside_changes : OwnReportsOnlyOutsideChanges record := by
  intro sh d0 d1 d0' d1' d3 op c e hsh hd0 hd1 _ hsame hfit0 hfit1 happ0 happ1 he
  obtain ⟨x, hex, hwx, hdiff⟩ := normalise_event_diff he
  refine ⟨x, hex, ?_⟩
  cases h01 : sameAt d0' d1' x
  · exact Or.inl rfl
  · right
    cases h13 : sameAt d1' d3 x
    · rfl
    · exfalso
      simp only [sameAt, beq_iff_eq] at h01 h13
      have hd0' : diskWF d0' = true := own_operations_keep_the_disk_well_formed op d0 c d0' hd0 happ0
      have hquiet := own_operations_alone_leave_nothing_to_report sh d0 d0' op c hsh hd0 hsame hfit0 happ0 hd0' x
      rw [comparableTable_compares_every_entry, comparableTable_compares_every_entry, find_view_wanted hwx] at hquiet
      have hcongr := record_comparable_congr_of_sameAt (sh := sh) hfit0 hfit1 happ0 happ1 h01
      exact hdiff (hcongr.trans (hquiet.trans (h01.trans h13)))

private theorem scope_closed_of_diskWF {sh : Table} {fs : Fs} {b : Batch}
    (hd : diskWF fs.entries = true) (hloc : LocateSound fs) :
    grow correct sh fs (scope correct sh fs b) ⊆ scope correct sh fs b := by
  have hdt : treeClosed fs.entries = true := (diskWF_parts hd).2.1
  obtain ⟨s0, hs0⟩ : ∃ s0, s0 = seeds correct sh fs b := ⟨_, rfl⟩
  let U := s0 ++ s0.flatMap properAncestors ++ keys fs.entries ++ keys sh ++ (keys sh).flatMap properAncestors
  have hanc : ∀ y ∈ U, ∀ x ∈ properAncestors y, x ∈ U := by
    intro y hy x hx
    simp only [U, List.mem_append, List.mem_flatMap] at hy ⊢
    rcases hy with (((hy | ⟨z, hz, hy⟩) | hy) | hy) | ⟨z, hz, hy⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨y, hy, hx⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨z, hz, properAncestors_trans hx hy⟩)))
    · obtain ⟨m, hm, _⟩ := ancestor_mem_keys_any hdt hy hx
      exact Or.inl (Or.inl (Or.inr (mem_keys.2 ⟨m, find_some_mem hm⟩)))
    · exact Or.inr ⟨y, hy, hx⟩
    · exact Or.inr ⟨z, hz, properAncestors_trans hx hy⟩
  let Q : List Path → Prop := fun s => s.Nodup ∧ (∀ x ∈ s, wanted x = true) ∧ s ⊆ U
  have hQ : ∀ s, Q s → Q (grow correct sh fs s) := by
    rintro s ⟨h1, h2, h3⟩
    obtain ⟨g1, g2, _⟩ := grow_props (sh := sh) (fs := fs) (s := s)
    refine ⟨g1, g2, fun x hx => ?_⟩
    rcases grow_cases hx with h | ⟨y, hy, hxy⟩ | h | h | ⟨f, i, hf, hfi⟩
    · exact h3 h
    · exact hanc y (h3 hy) x hxy
    · simp [U, h]
    · simp [U, h]
    · simp [U, located_mem_keys hloc hf hfi]
  have hsub : ∀ s, Q s → s ⊆ grow correct sh fs s := fun s h => (grow_props).2.2 h.2.1
  have hB : ∀ s, Q s → s.length ≤ U.length := fun s h => List.Nodup.length_le_of_subset h.1 h.2.2
  have hQ0 : Q s0 := ⟨hs0 ▸ seeds_props.1, hs0 ▸ seeds_props.2, fun x hx => by simp [U, hx]⟩
  unfold scope
  dsimp only
  rw [← hs0]
  apply fixpoint_closed _ Q U.length hQ hsub (fun s h => h.1) hB _ _ hQ0
  simp only [fuel, U, keys, List.length_append, List.length_map]
  omega

private theorem normalise_shadow_find (sh : Table) (fs : Fs) (b : Batch) (p : Path) :
    find (normalise sh fs b).shadow p =
      if p ∈ scope correct sh fs b then find fs.entries p else find sh p := by
  simp only [normalise, normaliseWith, keepVanished, correct_dropVanished, ite_true, List.append_nil,
    find_append, find_filter_key (g := fun q => !(scope correct sh fs b).contains q), find_restrict]
  by_cases hp : p ∈ scope correct sh fs b
  · simp [hp]
  · simp [hp]

private theorem normalise_shadow_nodup {sh : Table} {fs : Fs} {b : Batch} (hnd : (keys sh).Nodup) :
    (keys (normalise sh fs b).shadow).Nodup := by
  simp only [normalise, normaliseWith, keepVanished, correct_dropVanished, ite_true, List.append_nil,
    keys, List.map_append, List.nodup_append]
  refine ⟨hnd.sublist (List.filter_sublist.map _), ?_, ?_⟩
  · have hnd_s : (scope correct sh fs b).Nodup := scope_nodup
    suffices ∀ l : List Path, l.Nodup →
        ((l.filterMap (fun p => (find fs.entries p).map (fun m => (p, m)))).map (·.1)).Nodup by
      exact this _ hnd_s
    intro l hl
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.nodup_cons] at hl
      rw [List.filterMap_cons]
      cases hfa : find fs.entries a with
      | none => exact ih hl.2
      | some m =>
        simp only [Option.map_some, List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hl.2⟩
        simp only [List.mem_map, List.mem_filterMap, not_exists, not_and]
        rintro _ ⟨q, hq, hqm⟩ rfl
        cases hfq : find fs.entries q <;> simp [hfq] at hqm
        subst hqm
        exact hl.1 hq
  · intro x hx y hy hxy
    subst hxy
    simp only [List.mem_map, List.mem_filter, Bool.not_eq_true'] at hx
    obtain ⟨e, ⟨_, hnot⟩, rfl⟩ := hx
    simp only [List.mem_map, List.mem_filterMap] at hy
    obtain ⟨f, ⟨q, hq, hqm⟩, hfe⟩ := hy
    cases hfq : find fs.entries q <;> simp [hfq] at hqm
    subst hqm
    simp only at hfe
    subst hfe
    have := List.contains_iff_mem.2 hq
    rw [hnot] at this; cases this

private theorem normalise_shadow_wanted {sh : Table} {fs : Fs} {b : Batch}
    (hw : ∀ e ∈ sh, wanted e.1 = true) : ∀ e ∈ (normalise sh fs b).shadow, wanted e.1 = true := by
  intro e he
  simp only [normalise, normaliseWith, keepVanished, correct_dropVanished, ite_true, List.append_nil,
    List.mem_append, List.mem_filter, List.mem_filterMap] at he
  rcases he with ⟨hes, _⟩ | ⟨p, hp, hpm⟩
  · exact hw e hes
  · cases hfp : find fs.entries p <;> simp [hfp] at hpm
    subst hpm
    exact scope_wanted hp

private theorem keys_relink (r : Recording) (d t : Table) (inos : List Nat) :
    keys (relink r d t inos) = keys t := by
  simp only [relink, keys, List.map_map, Function.comp_def]
  congr 1; funext e; split <;> rfl

private theorem recordWrite_preserves_nodup {d sh : Table} {p : Path} {m : Meta}
    (hnd : (keys sh).Nodup) : (keys (recordWrite recording d sh p m)).Nodup := by
  rw [recordWrite_recording, keys, List.map_append]
  have h1 : (relink recording d
      ((sh.filter (fun e => e.1 != p)).map (fun e => if e.2.ino == m.ino then (e.1, restampWith recording d p m) else e))
      (((find sh p).map (·.ino)).toList.filter (· != m.ino))).map (·.1) = keys (sh.filter (fun e => e.1 != p)) := by
    change keys (relink _ _ _ _) = _
    rw [keys_relink]
    simp only [keys, List.map_map, Function.comp_def]
    congr 1; funext e; split <;> rfl
  rw [h1, List.nodup_append]
  refine ⟨hnd.sublist (List.filter_sublist.map _), by simp, ?_⟩
  intro x hx y hy hxy
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
  subst hy hxy
  simp only [keys, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq] at hx
  obtain ⟨e, ⟨_, hne⟩, he⟩ := hx
  exact hne he

private theorem record_preserves_nodup {sh d : Table} {op : Own}
    (hnd : (keys sh).Nodup) : (keys (record sh d op)).Nodup := by
  by_cases hrec : recordable d op = true
  · rw [record_eq_of_recordable hrec]
    cases op with
    | wrote p m => exact recordWrite_preserves_nodup hnd
    | removed p =>
      simp only [recordOnce]
      rw [keys_relink]
      exact hnd.sublist (List.filter_sublist.map _)
    | renamed src dst =>
      simp only [recordOnce]
      cases hs : find sh src with
      | none => exact hnd.sublist (List.filter_sublist.map _)
      | some m =>
        rw [keys, List.map_append]
        have hrel_k : (relink recording d (sh.filter (fun e => !below src e.1 && !below dst e.1))
            (m.ino :: (sh.filter (fun e => below dst e.1 && !below src e.1)).map (·.2.ino))).map (·.1) =
            keys (sh.filter (fun e => !below src e.1 && !below dst e.1)) := keys_relink _ _ _ _
        rw [hrel_k, List.nodup_append]
        refine ⟨hnd.sublist (List.filter_sublist.map _), ?_, ?_⟩
        · have hkey_eq : ((sh.filter (fun e => below src e.1)).map (fun e =>
              if e.1 = src then (dst, restampWith recording d dst m) else (moveUnder src dst e.1, e.2))).map (·.1) =
              (sh.filter (fun e => below src e.1)).map (fun e => moveUnder src dst e.1) := by
            rw [List.map_map]; congr 1; funext e
            by_cases he : e.1 = src
            · subst he; simp [moveUnder]
            · simp [he]
          rw [hkey_eq]
          apply nodup_map_on
          · intro e1 he1 e2 he2 heq
            obtain ⟨r1, hr1⟩ := (below_iff _ _).1 (List.mem_filter.1 he1).2
            obtain ⟨r2, hr2⟩ := (below_iff _ _).1 (List.mem_filter.1 he2).2
            rw [hr1, hr2, moveUnder_append, moveUnder_append] at heq
            have hr : r1 = r2 := List.append_cancel_left heq
            have hp : e1.1 = e2.1 := by rw [hr1, hr2, hr]
            have hm1 := (find_eq_some_iff hnd).2 (List.mem_filter.1 he1).1
            have hm2 := (find_eq_some_iff hnd).2 (List.mem_filter.1 he2).1
            rw [hp, hm2] at hm1
            exact Prod.ext hp (Option.some.inj hm1).symm
          · exact nodup_of_map (hnd.sublist (List.filter_sublist.map _))
        · intro x hx y hy hxy
          subst hxy
          simp only [keys, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hx
          obtain ⟨e, ⟨_, _, hndst⟩, rfl⟩ := hx
          simp only [List.mem_map, List.mem_filter] at hy
          obtain ⟨_, ⟨g, ⟨_, hbs⟩, rfl⟩, hge⟩ := hy
          split at hge
          · subst hge; simp [below_self] at hndst
          · obtain ⟨r, hr⟩ := (below_iff _ _).1 hbs
            rw [hr, moveUnder_append] at hge
            dsimp only at hge
            rw [← hge] at hndst; simp [below_append] at hndst
    | wroteAll ws =>
      change (keys (ws.foldl (fun t w => recordWrite recording (snapshot d (batchFolders sh ws)) t w.1 w.2) sh)).Nodup
      let D := snapshot d (batchFolders sh ws)
      suffices ∀ (rem : List (Path × Meta)) (t : Table), (keys t).Nodup →
          (keys (rem.foldl (fun t w => recordWrite recording D t w.1 w.2) t)).Nodup by
        exact this ws sh hnd
      intro rem
      induction rem with
      | nil => intro t ht; exact ht
      | cons w rem' ih =>
        intro t ht
        exact ih _ (recordWrite_preserves_nodup ht)
  · have hf : recordable d op = false := Bool.eq_false_iff.2 hrec
    rw [own_operations_the_disk_does_not_show_are_not_recorded sh d op hf]
    exact hnd

private def PendingTouched (rem : List Moment) (t : Path) : Prop :=
  ∃ m ∈ rem, handles m (fun h => h.touched.contains t) = true

private def PendingRescan (rem : List Moment) (r : Path) : Prop :=
  ∃ m ∈ rem, handles m (fun h => h.rescan.contains r) = true

private def PendingHandle (rem : List Moment) : Prop :=
  ∃ m ∈ rem, isHandle m = true

private def PathDirectCovered (rem : List Moment) (p : Path) : Prop :=
  (∃ t, t.isPrefixOf p = true ∧ PendingTouched rem t) ∨
  (∃ r, r.isPrefixOf p = true ∧ PendingRescan rem r)

private def InoCovered (w : WatchState) (rem : List Moment) (i : Nat) : Prop :=
  (i ∈ w.doubted ∧ PendingHandle rem) ∨
  ∃ q m, (q, m) ∈ w.table ∧ m.ino = i ∧ PathDirectCovered rem q

private def PathCovered (w : WatchState) (rem : List Moment) (p : Path) : Prop :=
  PathDirectCovered rem p ∨
  ∃ m, (p, m) ∈ w.table ∧ InoCovered w rem m.ino

private def ConvInv (w : WatchState) (d : World) (rem : List Moment) : Prop :=
  (keys w.table).Nodup ∧
  (∀ e ∈ w.table, wanted e.1 = true) ∧
  (∀ p, wanted p = true →
    (find w.table p).map comparable ≠ (find d.fs.entries p).map comparable →
    PathCovered w rem p) ∧
  (∀ i, (∃ p m, (p, m) ∈ w.table ∧ m.ino = i ∧ m.kind ≠ .dir) →
    (holders w.table i).length < nlink d i →
    i ∈ w.doubted ∨ ∃ q m, (q, m) ∈ w.table ∧ m.ino = i ∧ PathDirectCovered rem q)

private theorem pendingHandle_of_direct {rem : List Moment} {p : Path}
    (h : PathDirectCovered rem p) : PendingHandle rem := by
  rcases h with ⟨t, _, m, hm, hh⟩ | ⟨r, _, m, hm, hh⟩
  · cases m with
    | handle b => exact ⟨.handle b, hm, rfl⟩
    | change _ _ _ => simp [handles] at hh
    | own _ _ _ _ => simp [handles] at hh
  · cases m with
    | handle b => exact ⟨.handle b, hm, rfl⟩
    | change _ _ _ => simp [handles] at hh
    | own _ _ _ _ => simp [handles] at hh

private theorem direct_of_prefix {rem : List Moment} {a b : Path}
    (hp : a.isPrefixOf b = true) (h : PathDirectCovered rem a) : PathDirectCovered rem b := by
  rw [List.isPrefixOf_iff_prefix] at hp
  rcases h with ⟨t, ht, hpt⟩ | ⟨r, hr, hpr⟩
  · rw [List.isPrefixOf_iff_prefix] at ht
    exact Or.inl ⟨t, List.isPrefixOf_iff_prefix.2 (ht.trans hp), hpt⟩
  · rw [List.isPrefixOf_iff_prefix] at hr
    exact Or.inr ⟨r, List.isPrefixOf_iff_prefix.2 (hr.trans hp), hpr⟩

private theorem direct_of_covers {m : Moment} {ms : List Moment} {ps : List Path} {p : Path}
    (hhl : handledLater (m :: ms) = true) (hcov : covers m.sent ps = true) (hp : p ∈ ps) :
    PathDirectCovered ms p := by
  simp only [handledLater, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hhl
  simp only [covers, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at hcov
  rcases hcov p hp with ht | ⟨r, hr, hrp⟩
  · obtain ⟨n, hn, hnh⟩ := hhl.1.1 p ht
    exact Or.inl ⟨p, by simp, n, hn, hnh⟩
  · obtain ⟨n, hn, hnh⟩ := hhl.1.2 r hr
    exact Or.inr ⟨r, hrp, n, hn, hnh⟩

private theorem nodup_holders {t : Table} {i : Nat} (hnd : (keys t).Nodup) : (holders t i).Nodup :=
  hnd.sublist (List.filter_sublist.map _)

private theorem inoCovered_of_disk_link {w : WatchState} {d : World} {rem : List Moment}
    {p x : Path} {mp ox : Meta} {i : Nat}
    (hinv : ConvInv w d rem) (hd : WF d.fs.entries)
    (hp : (p, mp) ∈ d.fs.entries) (hpi : mp.ino = i)
    (hx : (x, ox) ∈ w.table) (hxi : ox.ino = i) (hxnd : ox.kind ≠ .dir)
    (hcov : PathDirectCovered rem p) : InoCovered w rem i := by
  obtain ⟨hnd, hww, hstale, hdoubt⟩ := hinv
  by_cases hpw : p ∈ holders w.table i
  · obtain ⟨op, hop, hopi⟩ := (holders_are_the_paths_of_an_inode w.table i).2 p |>.1 hpw
    exact Or.inr ⟨p, op, hop, hopi, hcov⟩
  · by_cases hlt : (holders w.table i).length < nlink d i
    · rcases hdoubt i ⟨x, ox, hx, hxi, hxnd⟩ hlt with hd_in | hq
      · exact Or.inl ⟨hd_in, pendingHandle_of_direct hcov⟩
      · exact Or.inr hq
    · have hsub_not : ¬ (holders w.table i ⊆ (holders d.fs.entries i).filter (· != p)) := by
        intro hsub
        have h1 := List.Nodup.length_le_of_subset (nodup_holders hnd) hsub
        have hpm : p ∈ holders d.fs.entries i :=
          (holders_are_the_paths_of_an_inode d.fs.entries i).2 p |>.2 ⟨mp, hp, hpi⟩
        have hlt2 : ((holders d.fs.entries i).filter (· != p)).length < (holders d.fs.entries i).length := by
          have hnd_d : (holders d.fs.entries i).Nodup := nodup_holders hd.1
          have hnot_in : p ∉ (holders d.fs.entries i).filter (· != p) := by simp
          have hnd_p : (p :: (holders d.fs.entries i).filter (· != p)).Nodup :=
            List.nodup_cons.2 ⟨hnot_in, hnd_d.filter _⟩
          have hsub_p : p :: (holders d.fs.entries i).filter (· != p) ⊆ holders d.fs.entries i := by
            intro z hz
            rcases List.mem_cons.1 hz with rfl | hz
            · exact hpm
            · exact (List.mem_filter.1 hz).1
          have h2 := List.Nodup.length_le_of_subset hnd_p hsub_p
          simp only [List.length_cons] at h2
          omega
        have hnlink : (holders d.fs.entries i).length ≤ nlink d i := by simp [nlink]
        omega
      have hex : ∃ q ∈ holders w.table i, q ∉ holders d.fs.entries i := by
        by_cases hex' : ∃ q ∈ holders w.table i, q ∉ (holders d.fs.entries i).filter (· != p)
        · obtain ⟨q, hqw, hqn⟩ := hex'
          have hqp : q ≠ p := fun h => hpw (h ▸ hqw)
          refine ⟨q, hqw, fun hqd => hqn (List.mem_filter.2 ⟨hqd, by simp [hqp]⟩)⟩
        · exfalso; apply hsub_not
          intro q hqw
          by_cases hqm : q ∈ (holders d.fs.entries i).filter (· != p)
          · exact hqm
          · exact absurd ⟨q, hqw, hqm⟩ hex'
      obtain ⟨q, hqw, hqn⟩ := hex
      obtain ⟨mq, hq_mem, hqi⟩ := (holders_are_the_paths_of_an_inode w.table i).2 q |>.1 hqw
      have hdiff : (find w.table q).map comparable ≠ (find d.fs.entries q).map comparable := by
        rw [find_of_mem hnd hq_mem]
        intro heq
        cases hfd : find d.fs.entries q with
        | none => simp [hfd] at heq
        | some md =>
          simp only [hfd, Option.map_some, Option.some.injEq] at heq
          have hmdi : md.ino = i := (comparable_ino_eq heq).symm.trans hqi
          exact hqn ((holders_are_the_paths_of_an_inode d.fs.entries i).2 q |>.2 ⟨md, find_some_mem hfd, hmdi⟩)
      rcases hstale q (hww (q, mq) hq_mem) hdiff with hdir | ⟨mq', hq_mem', hino⟩
      · exact Or.inr ⟨q, mq, hq_mem, hqi, hdir⟩
      · have heq_m : mq' = mq := by
          have h1 := find_of_mem hnd hq_mem'
          rw [find_of_mem hnd hq_mem] at h1
          exact Option.some.inj h1.symm
        subst heq_m; rwa [hqi] at hino

private theorem inoCovered_of_outside {w : WatchState} {d : World} {rem : List Moment}
    {x : Path} {ox : Meta} {i : Nat}
    (hinv : ConvInv w d rem)
    (hout : 0 < d.outside i)
    (hx : (x, ox) ∈ w.table) (hxi : ox.ino = i) (hxnd : ox.kind ≠ .dir)
    (hph : PendingHandle rem) : InoCovered w rem i := by
  obtain ⟨hnd, hww, hstale, hdoubt⟩ := hinv
  by_cases hlt : (holders w.table i).length < nlink d i
  · rcases hdoubt i ⟨x, ox, hx, hxi, hxnd⟩ hlt with hd_in | hq
    · exact Or.inl ⟨hd_in, hph⟩
    · exact Or.inr hq
  · have hsub_not : ¬ (holders w.table i ⊆ holders d.fs.entries i) := by
      intro hsub
      have h1 := List.Nodup.length_le_of_subset (nodup_holders hnd) hsub
      simp only [nlink] at hlt
      omega
    have hex : ∃ q ∈ holders w.table i, q ∉ holders d.fs.entries i := by
      by_cases hex' : ∃ q ∈ holders w.table i, q ∉ holders d.fs.entries i
      · exact hex'
      · exfalso; apply hsub_not
        intro q hqw
        by_cases hqd : q ∈ holders d.fs.entries i
        · exact hqd
        · exact absurd ⟨q, hqw, hqd⟩ hex'
    obtain ⟨q, hqw, hqn⟩ := hex
    obtain ⟨mq, hq_mem, hqi⟩ := (holders_are_the_paths_of_an_inode w.table i).2 q |>.1 hqw
    have hdiff : (find w.table q).map comparable ≠ (find d.fs.entries q).map comparable := by
      rw [find_of_mem hnd hq_mem]
      intro heq
      cases hfd : find d.fs.entries q with
      | none => simp [hfd] at heq
      | some md =>
        simp only [hfd, Option.map_some, Option.some.injEq] at heq
        have hmdi : md.ino = i := (comparable_ino_eq heq).symm.trans hqi
        exact hqn ((holders_are_the_paths_of_an_inode d.fs.entries i).2 q |>.2 ⟨md, find_some_mem hfd, hmdi⟩)
    rcases hstale q (hww (q, mq) hq_mem) hdiff with hdir | ⟨mq', hq_mem', hino⟩
    · exact Or.inr ⟨q, mq, hq_mem, hqi, hdir⟩
    · have heq_m : mq' = mq := by
        have h1 := find_of_mem hnd hq_mem'
        rw [find_of_mem hnd hq_mem] at h1
        exact Option.some.inj h1.symm
      subst heq_m; rwa [hqi] at hino

private theorem inv_init {d0 : World} {ms : List Moment} :
    ConvInv (settle ⟨[], []⟩ d0 wholeVault) d0 ms := by
  have hsh_eq : (settle ⟨[], []⟩ d0 wholeVault).table = (normalise [] d0.fs (widen fixed ⟨[], []⟩ d0 wholeVault)).shadow := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsh_eq]; exact normalise_shadow_nodup List.nodup_nil
  · rw [hsh_eq]; exact normalise_shadow_wanted (fun _ h => by cases h)
  · intro p hwp hdiff
    exfalso; apply hdiff
    rw [hsh_eq, normalise_shadow_find]
    by_cases hp : p ∈ scope correct [] d0.fs (widen fixed ⟨[], []⟩ d0 wholeVault)
    · simp [hp]
    · cases hfd : find d0.fs.entries p with
      | none => simp [hp, find_nil]
      | some m =>
        exfalso; apply hp
        exact rescan_mem_scope (r := []) (by simp [widen, fixed, wholeVault]) (by simp) hwp
          (Or.inl (mem_keys.2 ⟨m, find_some_mem hfd⟩))
  · intro i ⟨p, m, hpm, hmi, hmnd⟩ hlt
    left
    have hnd_w : (keys (settle ⟨[], []⟩ d0 wholeVault).table).Nodup := by
      rw [hsh_eq]; exact normalise_shadow_nodup List.nodup_nil
    have hfp := find_of_mem hnd_w hpm
    rw [hsh_eq, normalise_shadow_find] at hfp
    split at hfp
    · next hps =>
      have hseen : i ∈ linkedFiles d0.fs.entries (scope correct [] d0.fs (widen fixed ⟨[], []⟩ d0 wholeVault)) := by
        simp only [linkedFiles, List.mem_filterMap]
        exact ⟨p, hps, by simp [hfp, hmnd, hmi]⟩
      have hne : (holders (settle ⟨[], []⟩ d0 wholeVault).table i).isEmpty = false := by
        cases hh : holders (settle ⟨[], []⟩ d0 wholeVault).table i with
        | nil =>
          have := (holders_are_the_paths_of_an_inode _ i).2 p |>.2 ⟨m, hpm, hmi⟩
          rw [hh] at this; cases this
        | cons _ _ => rfl
      simp only [settle, settleWith, fixed, ite_true, doubtWith, Bool.false_or, List.mem_filter,
        mem_dedupNat, List.mem_append, Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨Or.inr hseen, hne, decide_eq_true hlt⟩
    · simp [find_nil] at hfp

private theorem mem_scope_of_batch_direct {w : WatchState} {d : World} {b : Batch} {p : Path}
    (hwp : wanted p = true) (hk : p ∈ keys d.fs.entries ∨ p ∈ keys w.table)
    (hcov : (∃ t ∈ b.touched, t.isPrefixOf p = true) ∨ (∃ r ∈ b.rescan, r.isPrefixOf p = true)) :
    p ∈ scope correct w.table d.fs (widen fixed w d b) := by
  rcases hcov with ⟨t, ht, htp⟩ | ⟨r, hr, hrp⟩
  · cases t with
    | nil =>
      have hroot : [] ∈ (widen fixed w d b).rescan := by
        simp [widen, fixed, ht]
      exact rescan_mem_scope (r := []) hroot (by simp) hwp hk
    | cons a as =>
      have hwt : wanted (a :: as) = true := by
        rw [wanted_iff] at hwp ⊢
        refine ⟨by simp, fun hg => hwp.2 ?_⟩
        obtain ⟨s, hs⟩ := List.isPrefixOf_iff_prefix.1 htp
        rw [← hs]; exact List.mem_append.2 (Or.inl hg)
      have ht' : (a :: as) ∈ (widen fixed w d b).touched := by simp [widen, fixed, ht]
      exact walked_mem_scope ht' hwt htp hwp hk
  · have hr' : r ∈ (widen fixed w d b).rescan := by simp [widen, fixed, hr]
    exact rescan_mem_scope hr' hrp hwp hk

private theorem inv_step_handle {w : WatchState} {d : World} {b : Batch} {ms : List Moment}
    (hd : diskWF d.fs.entries = true) (hloc : LocateSound d.fs)
    (hinv : ConvInv w d (.handle b :: ms)) :
    ConvInv (settle w d b) d ms := by
  obtain ⟨hnd, hww, hstale, hdoubt⟩ := hinv
  let b' := widen fixed w d b
  let s := scope correct w.table d.fs b'
  have hcl : grow correct w.table d.fs s ⊆ s := scope_closed_of_diskWF hd hloc
  have hsh_eq : (settle w d b).table = (normalise w.table d.fs b').shadow := rfl
  have hnd' : (keys (settle w d b).table).Nodup := by rw [hsh_eq]; exact normalise_shadow_nodup hnd
  have hww' : ∀ e ∈ (settle w d b).table, wanted e.1 = true := by rw [hsh_eq]; exact normalise_shadow_wanted hww
  have hmem_not_s : ∀ q m, q ∉ s → ((q, m) ∈ (settle w d b).table ↔ (q, m) ∈ w.table) := by
    intro q m hqs
    rw [← find_eq_some_iff hnd', ← find_eq_some_iff hnd, hsh_eq, normalise_shadow_find]
    rw [ite_eq_right hqs]
  have hdirect_tail : ∀ q, wanted q = true → (q ∈ keys d.fs.entries ∨ q ∈ keys w.table) →
      q ∉ s → PathDirectCovered (.handle b :: ms) q → PathDirectCovered ms q := by
    intro q hwq hkq hqs hcov
    rcases hcov with ⟨t, htq, m, hm, hh⟩ | ⟨r, hrq, m, hm, hh⟩
    · rcases List.mem_cons.1 hm with rfl | hm'
      · exfalso; apply hqs
        simp only [handles, List.contains_iff_mem] at hh
        exact mem_scope_of_batch_direct hwq hkq (Or.inl ⟨t, hh, htq⟩)
      · exact Or.inl ⟨t, htq, m, hm', hh⟩
    · rcases List.mem_cons.1 hm with rfl | hm'
      · exfalso; apply hqs
        simp only [handles, List.contains_iff_mem] at hh
        exact mem_scope_of_batch_direct hwq hkq (Or.inr ⟨r, hh, hrq⟩)
      · exact Or.inr ⟨r, hrq, m, hm', hh⟩
  refine ⟨hnd', hww', ?_, ?_⟩
  · intro p hwp hdiff
    have hps : p ∉ s := by
      intro hp
      apply hdiff
      rw [hsh_eq, normalise_shadow_find, ite_eq_left hp]
    have hfp_eq : find (settle w d b).table p = find w.table p := by
      rw [hsh_eq, normalise_shadow_find, ite_eq_right hps]
    rw [hfp_eq] at hdiff
    have hkp : p ∈ keys d.fs.entries ∨ p ∈ keys w.table := by
      cases h1 : find w.table p with
      | none =>
        cases h2 : find d.fs.entries p with
        | none => exfalso; exact hdiff (by simp [h1, h2])
        | some m => exact Or.inl (mem_keys.2 ⟨m, find_some_mem h2⟩)
      | some m => exact Or.inr (mem_keys.2 ⟨m, find_some_mem h1⟩)
    rcases hstale p hwp hdiff with hdir | ⟨m, hpm, hino⟩
    · exact Or.inl (hdirect_tail p hwp hkp hps hdir)
    · right
      refine ⟨m, (hmem_not_s p m hps).2 hpm, ?_⟩
      rcases hino with ⟨hd_in, _⟩ | ⟨q, mq, hqm, hqi, hqdir⟩
      · exfalso; apply hps
        have hneq : find w.table p ≠ find d.fs.entries p := fun h => hdiff (by rw [h])
        have hbt : p ∈ b'.touched :=
          ((widen_adds_the_stale_links_of_doubted_inodes w d b).2 p).2 (Or.inr ⟨⟨m, hpm, hd_in⟩, hneq⟩)
        exact touched_mem_scope hbt hwp
      · have hqs : q ∉ s := by
          intro hq
          apply hps
          exact hcl (mem_grow_sib hq (Or.inl (find_of_mem hnd hqm)) hpm hqi.symm hwp)
        have hqdir' := hdirect_tail q (hww (q, mq) hqm) (Or.inr (mem_keys_of_mem hqm)) hqs hqdir
        exact Or.inr ⟨q, mq, (hmem_not_s q mq hqs).2 hqm, hqi, hqdir'⟩
  · intro i ⟨p, m, hpm, hmi, hmnd⟩ hlt
    have hne' : (holders (settle w d b).table i).isEmpty = false := by
      cases hh : holders (settle w d b).table i with
      | nil =>
        have := (holders_are_the_paths_of_an_inode _ i).2 p |>.2 ⟨m, hpm, hmi⟩
        rw [hh] at this; cases this
      | cons _ _ => rfl
    by_cases hdin : i ∈ w.doubted
    · left
      simp only [settle, settleWith, fixed, ite_true, doubtWith, Bool.false_or, List.mem_filter,
        mem_dedupNat, List.mem_append, Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨Or.inl hdin, hne', decide_eq_true hlt⟩
    · by_cases hseen : ∃ q ∈ s, ∃ mq, find d.fs.entries q = some mq ∧ mq.ino = i ∧ mq.kind ≠ .dir
      · left
        obtain ⟨q, hqs, mq, hfq, hqi, hqnd⟩ := hseen
        have hin_seen : i ∈ linkedFiles d.fs.entries s := by
          simp only [linkedFiles, List.mem_filterMap]
          exact ⟨q, hqs, by simp [hfq, hqnd, hqi]⟩
        simp only [settle, settleWith, fixed, ite_true, doubtWith, Bool.false_or, List.mem_filter,
          mem_dedupNat, List.mem_append, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨Or.inr hin_seen, hne', decide_eq_true hlt⟩
      · have hps : p ∉ s := by
          intro hp
          have hfp := find_of_mem hnd' hpm
          rw [hsh_eq, normalise_shadow_find, ite_eq_left hp] at hfp
          exact hseen ⟨p, hp, m, hfp, hmi, hmnd⟩
        have hpm_old : (p, m) ∈ w.table := (hmem_not_s p m hps).1 hpm
        have hno_s_w : ∀ q ∈ s, ∀ mq, (q, mq) ∈ w.table → mq.ino ≠ i := by
          intro q hqs mq hqm hqi
          exact hps (hcl (mem_grow_sib hqs (Or.inl (find_of_mem hnd hqm)) hpm_old (hmi.trans hqi.symm) (hww _ hpm_old)))
        have hno_s_d : ∀ q ∈ s, ∀ mq, find d.fs.entries q = some mq → mq.ino ≠ i := by
          intro q hqs mq hfq hqi
          exact hps (hcl (mem_grow_sib hqs (Or.inr hfq) hpm_old (hmi.trans hqi.symm) (hww _ hpm_old)))
        have hlen_eq : (holders w.table i).length = (holders (settle w d b).table i).length := by
          have hsub1 : holders w.table i ⊆ holders (settle w d b).table i := by
            intro q hq
            obtain ⟨mq, hqm, hqi⟩ := (holders_are_the_paths_of_an_inode w.table i).2 q |>.1 hq
            have hqs : q ∉ s := fun h => hno_s_w q h mq hqm hqi
            exact (holders_are_the_paths_of_an_inode _ i).2 q |>.2 ⟨mq, (hmem_not_s q mq hqs).2 hqm, hqi⟩
          have hsub2 : holders (settle w d b).table i ⊆ holders w.table i := by
            intro q hq
            obtain ⟨mq, hqm, hqi⟩ := (holders_are_the_paths_of_an_inode _ i).2 q |>.1 hq
            have hqs : q ∉ s := by
              intro h
              have hfq := find_of_mem hnd' hqm
              rw [hsh_eq, normalise_shadow_find, ite_eq_left h] at hfq
              exact hno_s_d q h mq hfq hqi
            exact (holders_are_the_paths_of_an_inode _ i).2 q |>.2 ⟨mq, (hmem_not_s q mq hqs).1 hqm, hqi⟩
          have h1 := List.Nodup.length_le_of_subset (nodup_holders hnd) hsub1
          have h2 := List.Nodup.length_le_of_subset (nodup_holders hnd') hsub2
          omega
        rcases hdoubt i ⟨p, m, hpm_old, hmi, hmnd⟩ (hlen_eq ▸ hlt) with hdin' | ⟨q, mq, hqm, hqi, hqdir⟩
        · exact absurd hdin' hdin
        · right
          have hqs : q ∉ s := fun h => hno_s_w q h mq hqm hqi
          exact ⟨q, mq, (hmem_not_s q mq hqs).2 hqm, hqi,
            hdirect_tail q (hww (q, mq) hqm) (Or.inr (mem_keys_of_mem hqm)) hqs hqdir⟩

private theorem convInv_tail_nonhandle {w : WatchState} {d : World} {m : Moment} {ms : List Moment}
    (hm : isHandle m = false) (hinv : ConvInv w d (m :: ms)) : ConvInv w d ms := by
  have hnh : ∀ b, handles m b = false := by
    cases m <;> simp [isHandle, handles] at hm ⊢
  have hdir_tail : ∀ q, PathDirectCovered (m :: ms) q → PathDirectCovered ms q := by
    intro q hq
    rcases hq with ⟨t, htq, n, hn, hnh'⟩ | ⟨r, hrq, n, hn, hnh'⟩
    · rcases List.mem_cons.1 hn with rfl | hn'
      · rw [hnh] at hnh'; cases hnh'
      · exact Or.inl ⟨t, htq, n, hn', hnh'⟩
    · rcases List.mem_cons.1 hn with rfl | hn'
      · rw [hnh] at hnh'; cases hnh'
      · exact Or.inr ⟨r, hrq, n, hn', hnh'⟩
  have hph_tail : PendingHandle (m :: ms) → PendingHandle ms := by
    rintro ⟨n, hn, hni⟩
    rcases List.mem_cons.1 hn with rfl | hn'
    · rw [hm] at hni; cases hni
    · exact ⟨n, hn', hni⟩
  obtain ⟨h1, h2, h3, h4⟩ := hinv
  refine ⟨h1, h2, fun p hwp hdiff => ?_, fun i hi hlt => ?_⟩
  · rcases h3 p hwp hdiff with hd | ⟨mp, hpm, hino⟩
    · exact Or.inl (hdir_tail p hd)
    · right
      refine ⟨mp, hpm, ?_⟩
      rcases hino with ⟨hd_in, hph⟩ | ⟨q, mq, hqm, hqi, hqdir⟩
      · exact Or.inl ⟨hd_in, hph_tail hph⟩
      · exact Or.inr ⟨q, mq, hqm, hqi, hdir_tail q hqdir⟩
  · rcases h4 i hi hlt with hd_in | ⟨q, mq, hqm, hqi, hqdir⟩
    · exact Or.inl hd_in
    · exact Or.inr ⟨q, mq, hqm, hqi, hdir_tail q hqdir⟩

private theorem inv_change_of_diff {w : WatchState} {d d' : World} {ms : List Moment}
    (hinv : ConvInv w d ms)
    (hdiff_p : ∀ p, wanted p = true →
      (find d.fs.entries p).map comparable ≠ (find d'.fs.entries p).map comparable →
      (find w.table p).map comparable = (find d.fs.entries p).map comparable →
      PathCovered w ms p)
    (hnlink : ∀ i, (∃ p m, (p, m) ∈ w.table ∧ m.ino = i ∧ m.kind ≠ .dir) →
      (holders w.table i).length < nlink d' i →
      nlink d' i ≤ nlink d i ∨
      i ∈ w.doubted ∨ ∃ q m, (q, m) ∈ w.table ∧ m.ino = i ∧ PathDirectCovered ms q) :
    ConvInv w d' ms := by
  obtain ⟨h1, h2, h3, h4⟩ := hinv
  refine ⟨h1, h2, fun p hwp hdiff => ?_, fun i hi hlt => ?_⟩
  · by_cases hsame : (find w.table p).map comparable = (find d.fs.entries p).map comparable
    · exact hdiff_p p hwp (fun h => hdiff (hsame.trans h)) hsame
    · exact h3 p hwp hsame
  · rcases hnlink i hi hlt with hle | hcov
    · exact h4 i hi (Nat.lt_of_lt_of_le hlt hle)
    · exact hcov

private theorem holders_len_map_ino {t : Table} {f : Path × Meta → Path × Meta} {i : Nat}
    (h : ∀ e ∈ t, (f e).2.ino = e.2.ino) :
    (holders (t.map f) i).length = (holders t i).length := by
  simp only [holders, keys, List.length_map]
  induction t with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.filter_cons, h e List.mem_cons_self]
    have ih' := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    split <;> simp [ih']

private theorem holders_len_stampAll (t : Table) (inos : List Nat) (c : Nat → Nat) (i : Nat) :
    (holders (stampAll t inos c) i).length = (holders t i).length := by
  rw [stampAll_as_map]
  exact holders_len_map_ino (fun e _ => by split <;> simp)

private theorem holders_len_filter_le (t : Table) (q : Path × Meta → Bool) (i : Nat) :
    (holders (t.filter q) i).length ≤ (holders t i).length := by
  simp only [holders, keys, List.length_map]
  exact List.Sublist.length_le (List.Sublist.filter _ List.filter_sublist)

private theorem holders_len_append (a b : Table) (i : Nat) :
    (holders (a ++ b) i).length = (holders a i).length + (holders b i).length := by
  simp [holders, keys, List.filter_append, List.length_append]

private theorem folderOf_isPrefixOf (p : Path) : (folderOf p).isPrefixOf p = true := by
  rw [folderOf, List.isPrefixOf_iff_prefix]
  exact List.dropLast_prefix p

private theorem comparable_restamp_dir {m : Meta} {k : Nat} (h : m.kind = .dir) :
    comparable (restamp m k) = comparable m := by
  simp [comparable, restamp, h]

private theorem comparable_flipped_dir {m : Meta} {k : Nat} (h : m.kind = .dir) :
    comparable (flipped m k) = comparable m := by
  simp [comparable, flipped, h]

private theorem stampAll_diff_ino {d : Table} {inos : List Nat} {c : Nat → Nat} {p : Path}
    (hdiff : (find d p).map comparable ≠ (find (stampAll d inos c) p).map comparable) :
    ∃ n, find d p = some n ∧ n.ino ∈ inos ∧ n.kind ≠ .dir := by
  rw [find_stampAll, Option.map_map] at hdiff
  cases hfd : find d p with
  | none => simp [hfd] at hdiff
  | some n =>
    simp only [hfd, Option.map_some, Function.comp_def] at hdiff
    by_cases hin : n.ino ∈ inos
    · by_cases hdir : n.kind = .dir
      · exfalso; apply hdiff
        simp [hin, comparable_restamp_dir hdir]
      · exact ⟨n, rfl, hin, hdir⟩
    · exfalso; apply hdiff; simp [hin]

private theorem inv_step_change {w : WatchState} {d : World} {op : DiskOp} {look : Lookup} {sent : Batch}
    {ms : List Moment} (hd : diskWF d.fs.entries = true)
    (hrep : reportedStep d (.change op look sent) = true)
    (hhl : handledLater (.change op look sent :: ms) = true)
    (hunseen : unseenHandledLater (.change op look sent :: ms) = true)
    (hinv : ConvInv w d (.change op look sent :: ms)) :
    ConvInv w ((Moment.change op look sent).world d) ms := by
  have hinv_ms : ConvInv w d ms := convInv_tail_nonhandle rfl hinv
  have hwf_d : WF d.fs.entries := diskWF_iff.1 hd
  cases happ : applyOp op d with
  | none =>
    simp only [Moment.world, happ]
    exact hinv_ms
  | some w' =>
    have hcov : covers sent (fsReports op d.fs.entries) = true := by
      simp only [reportedStep, happ, Option.isNone_some, Bool.false_or] at hrep
      exact hrep
    have hdir_rep : ∀ q ∈ fsReports op d.fs.entries, PathDirectCovered ms q :=
      fun q hq => direct_of_covers hhl hcov hq
    have hworld : (Moment.change op look sent).world d = { w' with fs := { w'.fs with locate := look } } := by
      simp [Moment.world, happ]
    rw [hworld]
    have h_entries : ({ w' with fs := { w'.fs with locate := look } } : World).fs.entries = w'.fs.entries := rfl
    have h_outside : ({ w' with fs := { w'.fs with locate := look } } : World).outside = w'.outside := rfl
    have h_nlink : ∀ i, nlink { w' with fs := { w'.fs with locate := look } } i = nlink w' i := fun _ => rfl
    cases op with
    | create p m =>
      simp only [applyOp, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at happ
      split at happ
      · next hcond =>
        simp only [Option.some.injEq] at happ; subst happ
        have hpcov : PathDirectCovered ms p := hdir_rep p (by simp [fsReports])
        apply inv_change_of_diff hinv_ms
        · intro x _ hdiff _
          by_cases hxp : x = p
          · subst hxp; exact Or.inl hpcov
          · exfalso; apply hdiff
            simp only [onDisk, find_append]
            have h1 : find [(p, m)] x = none := by rw [find_cons, ite_eq_right (Ne.symm hxp)]; rfl
            rw [h1, Option.or_none]
        · intro i ⟨q, mq, hqm, hqi, _⟩ hlt
          by_cases hi : i = m.ino
          · exfalso
            subst hi
            have hnot_d : (holders d.fs.entries m.ino).length = 0 := by
              have hnot : m.ino ∉ inosOf d.fs.entries := by
                intro hm; have := List.contains_iff_mem.2 hm; rw [hcond.1.2] at this; cases this
              simp only [holders, keys, List.length_map, List.length_eq_zero_iff, List.filter_eq_nil_iff, beq_iff_eq]
              intro e he hei
              exact hnot (List.mem_map.2 ⟨e, he, hei⟩)
            have hnl : nlink (onDisk d (d.fs.entries ++ [(p, m)]) d.outside) m.ino = 1 := by
              simp only [nlink, onDisk, holders_len_append, hnot_d, hcond.2, Nat.zero_add, Nat.add_zero]
              simp [holders, keys]
            have hpos : 0 < (holders w.table m.ino).length := by
              have hm := (holders_are_the_paths_of_an_inode w.table m.ino).2 q |>.2 ⟨mq, hqm, hqi⟩
              exact List.length_pos_of_mem hm
            rw [h_nlink, hnl] at hlt; omega
          · left
            rw [h_nlink]
            simp only [nlink, onDisk, holders_len_append]
            have h0 : (holders [(p, m)] i).length = 0 := by simp [holders, keys, Ne.symm hi]
            omega
      · cases happ
    | write i content k =>
      simp only [applyOp] at happ
      split at happ
      · cases happ
      · simp only [Option.some.injEq] at happ; subst happ
        apply inv_change_of_diff hinv_ms
        · intro x _ hdiff _
          change (find d.fs.entries x).map comparable ≠
            (find (stampAll (d.fs.entries.map (fun e => if e.2.ino == i then
              (e.1, { e.2 with stamp := if content then k else e.2.stamp }) else e)) [i] (fun _ => k)) x).map comparable at hdiff
          rw [find_stampAll] at hdiff
          have hg : (fun e : Path × Meta => if e.2.ino == i then (e.1, { e.2 with stamp := if content then k else e.2.stamp }) else e) =
              (fun e => (e.1, if e.2.ino = i then { e.2 with stamp := if content then k else e.2.stamp } else e.2)) := by
            funext e; by_cases h : e.2.ino = i <;> simp [h]
          rw [hg] at hdiff
          rw [find_map_meta (g := fun n => if n.ino = i then { n with stamp := if content then k else n.stamp } else n)] at hdiff
          cases hfx : find d.fs.entries x with
          | none => simp [hfx] at hdiff
          | some n =>
            by_cases hni : n.ino = i
            · exact Or.inl (hdir_rep x (by
                simp only [fsReports]
                exact (holders_are_the_paths_of_an_inode d.fs.entries i).2 x |>.2 ⟨n, find_some_mem hfx, hni⟩))
            · exfalso; apply hdiff; simp [hfx, hni]
        · intro j _ _
          left
          rw [h_nlink]
          simp only [nlink, onDisk, holders_len_stampAll]
          rw [holders_len_map_ino (fun e _ => by split <;> simp)]
          exact Nat.le_refl _
    | chmod p k =>
      simp only [applyOp] at happ
      cases hfp : find d.fs.entries p with
      | none => simp [hfp] at happ
      | some mp =>
        simp only [hfp, Option.map_some, Option.some.injEq] at happ; subst happ
        have hpcov : PathDirectCovered ms p := hdir_rep p (by simp [fsReports])
        apply inv_change_of_diff hinv_ms
        · intro x _ hdiff hsame
          change (find d.fs.entries x).map comparable ≠ (find (stampAll d.fs.entries [mp.ino] (fun _ => k)) x).map comparable at hdiff
          obtain ⟨nx, hfx, hni, hndir⟩ := stampAll_diff_ino hdiff
          simp only [List.mem_singleton] at hni
          cases hwx : find w.table x with
          | none => simp [hwx, hfx] at hsame
          | some ox =>
            simp only [hwx, hfx, Option.map_some, Option.some.injEq] at hsame
            have hoxi : ox.ino = mp.ino := (comparable_ino_eq hsame).trans hni
            have hoxnd : ox.kind ≠ .dir := by rw [comparable_kind_eq hsame]; exact hndir
            exact Or.inr ⟨ox, find_some_mem hwx, hoxi ▸ inoCovered_of_disk_link hinv_ms hwf_d
              (find_some_mem hfp) rfl (find_some_mem hwx) hoxi hoxnd hpcov⟩
        · intro j _ _
          left
          rw [h_nlink]; simp [nlink, onDisk, holders_len_stampAll]
    | flip p k =>
      simp only [applyOp] at happ
      cases hfp : find d.fs.entries p with
      | none => simp [hfp] at happ
      | some mp =>
        simp only [hfp, Option.map_some, Option.some.injEq] at happ; subst happ
        have hpcov : PathDirectCovered ms p := hdir_rep p (by simp [fsReports])
        apply inv_change_of_diff hinv_ms
        · intro x _ hdiff hsame
          have hg : (fun e : Path × Meta => if e.2.ino == mp.ino then (e.1, flipped e.2 k) else e) =
              (fun e => (e.1, if e.2.ino = mp.ino then flipped e.2 k else e.2)) := by
            funext e; by_cases h : e.2.ino = mp.ino <;> simp [h]
          change (find d.fs.entries x).map comparable ≠
            (find (d.fs.entries.map (fun e => if e.2.ino == mp.ino then (e.1, flipped e.2 k) else e)) x).map comparable at hdiff
          rw [hg] at hdiff
          rw [find_map_meta (g := fun n => if n.ino = mp.ino then flipped n k else n)] at hdiff
          cases hfx : find d.fs.entries x with
          | none => simp [hfx] at hdiff
          | some nx =>
            by_cases hni : nx.ino = mp.ino
            · by_cases hdir : nx.kind = .dir
              · exfalso; apply hdiff; simp [hfx, hni, comparable_flipped_dir hdir]
              · cases hwx : find w.table x with
                | none => simp [hwx, hfx] at hsame
                | some ox =>
                  simp only [hwx, hfx, Option.map_some, Option.some.injEq] at hsame
                  have hoxi : ox.ino = mp.ino := (comparable_ino_eq hsame).trans hni
                  have hoxnd : ox.kind ≠ .dir := by rw [comparable_kind_eq hsame]; exact hdir
                  exact Or.inr ⟨ox, find_some_mem hwx, hoxi ▸ inoCovered_of_disk_link hinv_ms hwf_d
                    (find_some_mem hfp) rfl (find_some_mem hwx) hoxi hoxnd hpcov⟩
            · exfalso; apply hdiff; simp [hfx, hni]
        · intro j _ _
          left
          rw [h_nlink]; simp only [nlink, onDisk]
          rw [holders_len_map_ino (fun e _ => by split <;> simp)]
          exact Nat.le_refl _
    | remove p k =>
      simp only [applyOp] at happ
      cases hfp : find d.fs.entries p with
      | none => simp [hfp] at happ
      | some mp =>
        simp only [hfp] at happ
        split at happ
        · cases happ
        · simp only [Option.some.injEq] at happ; subst happ
          have hpcov : PathDirectCovered ms p := hdir_rep p (by simp [fsReports])
          apply inv_change_of_diff hinv_ms
          · intro x _ hdiff hsame
            by_cases hxp : x = p
            · subst hxp; exact Or.inl hpcov
            · simp only [onDisk, find_stampAll, find_filter_ne hxp, Option.map_map] at hdiff
              cases hfx : find d.fs.entries x with
              | none => simp [hfx] at hdiff
              | some nx =>
                by_cases hni : nx.ino = mp.ino
                · by_cases hdir : nx.kind = .dir
                  · exfalso; apply hdiff; simp [hfx, hni, comparable_restamp_dir hdir]
                  · cases hwx : find w.table x with
                    | none => simp [hwx, hfx] at hsame
                    | some ox =>
                      simp only [hwx, hfx, Option.map_some, Option.some.injEq] at hsame
                      have hoxi : ox.ino = mp.ino := (comparable_ino_eq hsame).trans hni
                      have hoxnd : ox.kind ≠ .dir := by rw [comparable_kind_eq hsame]; exact hdir
                      exact Or.inr ⟨ox, find_some_mem hwx, hoxi ▸ inoCovered_of_disk_link hinv_ms hwf_d
                        (find_some_mem hfp) rfl (find_some_mem hwx) hoxi hoxnd hpcov⟩
                · exfalso; apply hdiff; simp [hfx, hni]
          · intro j _ _
            left
            rw [h_nlink]; simp only [nlink, onDisk, holders_len_stampAll]
            exact Nat.add_le_add_right (holders_len_filter_le _ _ _) _
    | link src dst k =>
      simp only [applyOp] at happ
      cases hfs : find d.fs.entries src with
      | none => simp [hfs] at happ
      | some m =>
        simp only [hfs] at happ
        split at happ
        · cases happ
        · simp only [Option.some.injEq] at happ; subst happ
          have hdst_cov : PathDirectCovered ms dst := hdir_rep dst (by simp [fsReports])
          have hsrc_cov : PathDirectCovered ms src :=
            direct_of_prefix (folderOf_isPrefixOf src) (hdir_rep (folderOf src) (by simp [fsReports]))
          apply inv_change_of_diff hinv_ms
          · intro x _ hdiff hsame
            by_cases hxd : x = dst
            · subst hxd; exact Or.inl hdst_cov
            · have hq : find [(dst, m)] x = none := by rw [find_cons, ite_eq_right (Ne.symm hxd)]; rfl
              simp only [onDisk, find_stampAll, find_append, hq, Option.or_none, Option.map_map] at hdiff
              cases hfx : find d.fs.entries x with
              | none => simp [hfx] at hdiff
              | some nx =>
                by_cases hni : nx.ino = m.ino
                · by_cases hdir : nx.kind = .dir
                  · exfalso; apply hdiff; simp [hfx, hni, comparable_restamp_dir hdir]
                  · cases hwx : find w.table x with
                    | none => simp [hwx, hfx] at hsame
                    | some ox =>
                      simp only [hwx, hfx, Option.map_some, Option.some.injEq] at hsame
                      have hoxi : ox.ino = m.ino := (comparable_ino_eq hsame).trans hni
                      have hoxnd : ox.kind ≠ .dir := by rw [comparable_kind_eq hsame]; exact hdir
                      exact Or.inr ⟨ox, find_some_mem hwx, hoxi ▸ inoCovered_of_disk_link hinv_ms hwf_d
                        (find_some_mem hfs) rfl (find_some_mem hwx) hoxi hoxnd hsrc_cov⟩
                · exfalso; apply hdiff; simp [hfx, hni]
          · intro j ⟨q, mq, hqm, hqi, hqnd⟩ _
            by_cases hj : j = m.ino
            · subst hj
              right
              rcases inoCovered_of_disk_link hinv_ms hwf_d (find_some_mem hfs) rfl hqm hqi hqnd hsrc_cov with ⟨h1, _⟩ | h2
              · exact Or.inl h1
              · exact Or.inr h2
            · left
              rw [h_nlink]; simp only [nlink, onDisk, holders_len_stampAll, holders_len_append]
              have h0 : (holders [(dst, m)] j).length = 0 := by simp [holders, keys, Ne.symm hj]
              omega
    | linkOut src k =>
      simp only [applyOp] at happ
      cases hfs : find d.fs.entries src with
      | none => simp [hfs] at happ
      | some m =>
        simp only [hfs] at happ
        split at happ
        · cases happ
        · simp only [Option.some.injEq] at happ; subst happ
          have hsrc_cov : PathDirectCovered ms src :=
            direct_of_prefix (folderOf_isPrefixOf src) (hdir_rep (folderOf src) (by simp [fsReports]))
          apply inv_change_of_diff hinv_ms
          · intro x _ hdiff hsame
            change (find d.fs.entries x).map comparable ≠ (find (stampAll d.fs.entries [m.ino] (fun _ => k)) x).map comparable at hdiff
            obtain ⟨nx, hfx, hni, hndir⟩ := stampAll_diff_ino hdiff
            simp only [List.mem_singleton] at hni
            cases hwx : find w.table x with
            | none => simp [hwx, hfx] at hsame
            | some ox =>
              simp only [hwx, hfx, Option.map_some, Option.some.injEq] at hsame
              have hoxi : ox.ino = m.ino := (comparable_ino_eq hsame).trans hni
              have hoxnd : ox.kind ≠ .dir := by rw [comparable_kind_eq hsame]; exact hndir
              exact Or.inr ⟨ox, find_some_mem hwx, hoxi ▸ inoCovered_of_disk_link hinv_ms hwf_d
                (find_some_mem hfs) rfl (find_some_mem hwx) hoxi hoxnd hsrc_cov⟩
          · intro j ⟨q, mq, hqm, hqi, hqnd⟩ _
            by_cases hj : j = m.ino
            · subst hj
              right
              rcases inoCovered_of_disk_link hinv_ms hwf_d (find_some_mem hfs) rfl hqm hqi hqnd hsrc_cov with ⟨h1, _⟩ | h2
              · exact Or.inl h1
              · exact Or.inr h2
            · left
              rw [h_nlink]; simp [nlink, onDisk, holders_len_stampAll, hj]
    | linkIn dst m k =>
      simp only [applyOp] at happ
      split at happ
      · cases happ
      · next hcond =>
        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hcond
        simp only [Option.some.injEq] at happ; subst happ
        have hdst_cov : PathDirectCovered ms dst := hdir_rep dst (by simp [fsReports])
        have hout_pos : 0 < d.outside m.ino := Nat.pos_of_ne_zero hcond.2
        apply inv_change_of_diff hinv_ms
        · intro x _ hdiff hsame
          by_cases hxd : x = dst
          · subst hxd; exact Or.inl hdst_cov
          · have hq : find [(dst, metaOf d.fs.entries m.ino m)] x = none := by
              rw [find_cons, ite_eq_right (Ne.symm hxd)]; rfl
            simp only [onDisk, find_stampAll, find_append, hq, Option.or_none, Option.map_map] at hdiff
            cases hfx : find d.fs.entries x with
            | none => simp [hfx] at hdiff
            | some nx =>
              by_cases hni : nx.ino = m.ino
              · by_cases hdir : nx.kind = .dir
                · exfalso; apply hdiff; simp [hfx, hni, comparable_restamp_dir hdir]
                · cases hwx : find w.table x with
                  | none => simp [hwx, hfx] at hsame
                  | some ox =>
                    simp only [hwx, hfx, Option.map_some, Option.some.injEq] at hsame
                    have hoxi : ox.ino = m.ino := (comparable_ino_eq hsame).trans hni
                    have hoxnd : ox.kind ≠ .dir := by rw [comparable_kind_eq hsame]; exact hdir
                    exact Or.inr ⟨ox, find_some_mem hwx, hoxi ▸ inoCovered_of_outside hinv_ms hout_pos
                      (find_some_mem hwx) hoxi hoxnd (pendingHandle_of_direct hdst_cov)⟩
              · exfalso; apply hdiff; simp [hfx, hni]
        · intro j ⟨q, mq, hqm, hqi, hqnd⟩ _
          by_cases hj : j = m.ino
          · subst hj
            right
            rcases inoCovered_of_outside hinv_ms hout_pos hqm hqi hqnd (pendingHandle_of_direct hdst_cov) with ⟨h1, _⟩ | h2
            · exact Or.inl h1
            · exact Or.inr h2
          · left
            rw [h_nlink]; simp only [nlink, onDisk, holders_len_stampAll, holders_len_append]
            have h0 : (holders [(dst, metaOf d.fs.entries m.ino m)] j).length = 0 := by
              simp [holders, keys, metaOf_ino, Ne.symm hj]
            omega
    | move src dst k =>
      simp only [applyOp] at happ
      cases hmov : applyOwn (.renamed src dst) d.fs.entries (fun _ => k) with
      | none => simp [hmov] at happ
      | some t =>
        simp only [hmov, Option.map_some, Option.some.injEq] at happ; subst happ
        simp only [applyOwn] at hmov
        split at hmov
        · cases hmov
        · cases hfs : find d.fs.entries src with
          | none => simp [hfs] at hmov
          | some m =>
            simp only [hfs] at hmov
            by_cases hsame_ino : (inoAt d.fs.entries dst == some m.ino) = true
            · simp only [hsame_ino, ite_true, Option.some.injEq] at hmov; subst hmov
              exact hinv_ms
            · simp only [hsame_ino, Bool.false_eq_true, ite_false, Option.some.injEq] at hmov; subst hmov
              have hrep_ne : ((inoAt d.fs.entries src).isSome && (inoAt d.fs.entries src == inoAt d.fs.entries dst)) = false := by
                have hs1 : inoAt d.fs.entries src = some m.ino := by simp [inoAt, hfs]
                rw [hs1]; simp only [Option.isSome_some, Bool.true_and]
                cases hfd : find d.fs.entries dst with
                | none => simp [inoAt, hfd]
                | some nd =>
                  simp only [inoAt, hfd, Option.map_some, beq_iff_eq] at hsame_ino ⊢
                  exact beq_false_of_ne (Ne.symm hsame_ino)
              have hsrc_cov : PathDirectCovered ms src := hdir_rep src (by simp [fsReports, hrep_ne])
              have hdst_cov : PathDirectCovered ms dst := hdir_rep dst (by simp [fsReports, hrep_ne])
              apply inv_change_of_diff hinv_ms
              · intro x _ hdiff hsame
                by_cases hbs : below src x = true
                · exact Or.inl (direct_of_prefix hbs hsrc_cov)
                · by_cases hbd : below dst x = true
                  · exact Or.inl (direct_of_prefix hbd hdst_cov)
                  · have hbs' : below src x = false := Bool.eq_false_iff.2 hbs
                    have hbd' : below dst x = false := Bool.eq_false_iff.2 hbd
                    simp only [onDisk, (renameOn_moves_the_tree d.fs.entries src dst m (fun _ => k)).2.2.2 x hbs' hbd',
                      Option.map_map] at hdiff
                    cases hfx : find d.fs.entries x with
                    | none => simp [hfx] at hdiff
                    | some nx =>
                      by_cases hdir : nx.kind = .dir
                      · exfalso; apply hdiff
                        simp only [hfx, Option.map_some, Function.comp_def]
                        split
                        · exact congrArg some (comparable_restamp_dir hdir).symm
                        · rfl
                      · cases hwx : find w.table x with
                        | none => simp [hwx, hfx] at hsame
                        | some ox =>
                          simp only [hwx, hfx, Option.map_some, Option.some.injEq] at hsame
                          have hoxi : ox.ino = nx.ino := comparable_ino_eq hsame
                          have hoxnd : ox.kind ≠ .dir := by rw [comparable_kind_eq hsame]; exact hdir
                          by_cases hc : nx.ino = m.ino ∨ (d.fs.entries.any fun e => below dst e.1 && !below src e.1 && e.2.ino == nx.ino) = true
                          · rcases hc with hnm | hdisp
                            · exact Or.inr ⟨ox, find_some_mem hwx, hoxi ▸ hnm ▸ inoCovered_of_disk_link hinv_ms hwf_d
                                (find_some_mem hfs) rfl (find_some_mem hwx) (hoxi.trans hnm) hoxnd hsrc_cov⟩
                            · obtain ⟨e, he, hcond⟩ := List.any_eq_true.1 hdisp
                              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                              exact Or.inr ⟨ox, find_some_mem hwx, hoxi ▸ inoCovered_of_disk_link hinv_ms hwf_d
                                he hcond.2 (find_some_mem hwx) hoxi hoxnd (direct_of_prefix hcond.1.1 hdst_cov)⟩
                          · exfalso; apply hdiff
                            simp only [hfx, Option.map_some, Function.comp_def, hc, ite_false]
              · intro j _ _
                left
                rw [h_nlink]; simp only [nlink, onDisk, renameOn, holders_len_stampAll]
                rw [holders_len_map_ino (f := fun e => (if below src e.1 = true then moveUnder src dst e.1 else e.1, e.2)) (fun _ _ => rfl)]
                exact Nat.add_le_add_right (holders_len_filter_le _ _ _) _
    | moveOut p k =>
      simp only [applyOp] at happ
      cases hfp : find d.fs.entries p with
      | none => simp [hfp] at happ
      | some m =>
        simp only [hfp, Option.some.injEq] at happ; subst happ
        have hpcov : PathDirectCovered ms p := hdir_rep p (by simp [fsReports])
        apply inv_change_of_diff hinv_ms
        · intro x _ hdiff hsame
          by_cases hbp : below p x = true
          · exact Or.inl (direct_of_prefix hbp hpcov)
          · have hbp' : below p x = false := Bool.eq_false_iff.2 hbp
            simp only [onDisk, find_stampAll, find_filter_key (g := fun q => !below p q), hbp',
              Bool.not_false, ite_true, Option.map_map] at hdiff
            cases hfx : find d.fs.entries x with
            | none => simp [hfx] at hdiff
            | some nx =>
              by_cases hni : nx.ino = m.ino
              · by_cases hdir : nx.kind = .dir
                · exfalso; apply hdiff; simp [hfx, hni, comparable_restamp_dir hdir]
                · cases hwx : find w.table x with
                  | none => simp [hwx, hfx] at hsame
                  | some ox =>
                    simp only [hwx, hfx, Option.map_some, Option.some.injEq] at hsame
                    have hoxi : ox.ino = m.ino := (comparable_ino_eq hsame).trans hni
                    have hoxnd : ox.kind ≠ .dir := by rw [comparable_kind_eq hsame]; exact hdir
                    exact Or.inr ⟨ox, find_some_mem hwx, hoxi ▸ inoCovered_of_disk_link hinv_ms hwf_d
                      (find_some_mem hfp) rfl (find_some_mem hwx) hoxi hoxnd hpcov⟩
              · exfalso; apply hdiff; simp [hfx, hni]
        · intro j _ _
          left
          rw [h_nlink]; simp only [nlink, onDisk, holders_len_stampAll]
          have hsum : (holders (d.fs.entries.filter (fun e => !below p e.1)) j).length +
              countIn (d.fs.entries.filter (fun e => below p e.1)) j ≤ (holders d.fs.entries j).length := by
            simp only [holders, keys, countIn, List.length_map]
            suffices ∀ l : Table, (l.filter (fun e => !below p e.1) |>.filter (fun e => e.2.ino == j)).length +
                ((l.filter (fun e => below p e.1)).filter (fun e => e.2.kind != .dir && e.2.ino == j)).length ≤
                (l.filter (fun e => e.2.ino == j)).length from this d.fs.entries
            intro l
            induction l with
            | nil => simp
            | cons e es ih =>
              cases hb : below p e.1 <;> cases hi : (e.2.ino == j) <;> cases hk : (e.2.kind != .dir) <;>
                simp only [List.filter_cons, hb, hi, hk, Bool.not_true, Bool.not_false, Bool.false_eq_true,
                  Bool.and_true, Bool.and_false, ite_true, ite_false, List.length_cons] <;> omega
          omega
    | moveIn dst t k =>
      simp only [applyOp] at happ
      cases hft : find t [] with
      | none => simp [hft] at happ
      | some m =>
        simp only [hft] at happ
        split at happ
        · cases happ
        · next hcond =>
          simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq,
            not_or, not_exists, not_and] at hcond
          obtain ⟨⟨hfree, hfit_ne⟩, hout_ge⟩ := hcond
          have hfit : fitsIn d.fs.entries t = true := by cases h : fitsIn d.fs.entries t <;> simp_all
          simp only [Option.some.injEq] at happ; subst happ
          have hdst_cov : PathDirectCovered ms dst := hdir_rep dst (by simp [fsReports])
          apply inv_change_of_diff hinv_ms
          · intro x _ hdiff hsame
            by_cases hbd : below dst x = true
            · exact Or.inl (direct_of_prefix hbd hdst_cov)
            · have hbd' : below dst x = false := Bool.eq_false_iff.2 hbd
              have hq : find (t.map (fun e => (dst ++ e.1, metaOf d.fs.entries e.2.ino e.2))) x = none := by
                apply find_none_iff.2
                simp only [keys, List.mem_map, not_exists, not_and]
                rintro _ ⟨e, _, rfl⟩ hkey
                subst hkey; simp [below_append] at hbd'
              simp only [onDisk, find_stampAll, find_append, hq, Option.or_none, Option.map_map] at hdiff
              cases hfx : find d.fs.entries x with
              | none => simp [hfx] at hdiff
              | some nx =>
                by_cases hni : nx.ino = m.ino
                · by_cases hdir : nx.kind = .dir
                  · exfalso; apply hdiff; simp [hfx, hni, comparable_restamp_dir hdir]
                  · have hm_ndir : m.kind ≠ .dir := by
                      have hfit' := (fitsIn_is_a_tree_of_new_or_file_inodes d.fs.entries t).1 hfit |>.2
                      exact (hfit' ([], m) (find_some_mem hft) (x, nx) (find_some_mem hfx) hni).1
                    have hcnt_pos : 0 < countIn t m.ino := by
                      simp only [countIn]
                      exact List.length_pos_of_mem (List.mem_filter.2 ⟨find_some_mem hft, by simp [hm_ndir]⟩)
                    have hout_pos : 0 < d.outside m.ino := by
                      have hge : ¬ d.outside m.ino < countIn t m.ino := hout_ge ([], m) (find_some_mem hft)
                      omega
                    cases hwx : find w.table x with
                    | none => simp [hwx, hfx] at hsame
                    | some ox =>
                      simp only [hwx, hfx, Option.map_some, Option.some.injEq] at hsame
                      have hoxi : ox.ino = m.ino := (comparable_ino_eq hsame).trans hni
                      have hoxnd : ox.kind ≠ .dir := by rw [comparable_kind_eq hsame]; exact hdir
                      exact Or.inr ⟨ox, find_some_mem hwx, hoxi ▸ inoCovered_of_outside hinv_ms hout_pos
                        (find_some_mem hwx) hoxi hoxnd (pendingHandle_of_direct hdst_cov)⟩
                · exfalso; apply hdiff; simp [hfx, hni]
          · intro j ⟨q, mq, hqm, hqi, hqnd⟩ hlt
            by_cases hex_t : ∃ e ∈ t, e.2.ino = j
            · obtain ⟨e, he, hei⟩ := hex_t
              have hfit_parts := (fitsIn_is_a_tree_of_new_or_file_inodes d.fs.entries t).1 hfit
              by_cases he_dir : e.2.kind = .dir
              · by_cases hout0 : 0 < d.outside j
                · right
                  rcases inoCovered_of_outside hinv_ms hout0 hqm hqi hqnd (pendingHandle_of_direct hdst_cov) with ⟨h1, _⟩ | h2
                  · exact Or.inl h1
                  · exact Or.inr h2
                · exfalso
                  have hwf_t : WF (t.map (fun e => (1 :: e.1, e.2))) := diskWF_iff.1 hfit_parts.1
                  have h0_d : (holders d.fs.entries j).length = 0 := by
                    simp only [holders, keys, List.length_map, List.length_eq_zero_iff, List.filter_eq_nil_iff, beq_iff_eq]
                    intro g hg hgj
                    exact (hfit_parts.2 e he g hg (hgj.trans hei.symm)).1 he_dir
                  have h1_t : (holders (t.map (fun e => (dst ++ e.1, metaOf d.fs.entries e.2.ino e.2))) j).length ≤ 1 := by
                    rw [holders_len_map_ino (fun f _ => metaOf_ino d.fs.entries f.2)]
                    have hsub : holders t j ⊆ [e.1] := by
                      intro z hz
                      obtain ⟨mz, hzm, hzi⟩ := (holders_are_the_paths_of_an_inode t j).2 z |>.1 hz
                      have h1 := hwf_t.2.2.1 (1 :: e.1, e.2) (List.mem_map.2 ⟨e, he, rfl⟩)
                        (1 :: z, mz) (List.mem_map.2 ⟨(z, mz), hzm, rfl⟩) (hei.trans hzi.symm)
                      have heq_p := List.cons.inj (h1.2 he_dir) |>.2
                      simp [heq_p]
                    have hnd_t : (holders t j).Nodup := by
                      have hnd_map : (keys (t.map (fun e => (1 :: e.1, e.2)))).Nodup := hwf_t.1
                      have hnd_k : (keys t).Nodup := by
                        have hmap_eq : keys (t.map (fun e => (1 :: e.1, e.2))) = (keys t).map (1 :: ·) := by
                          simp [keys, List.map_map, Function.comp_def]
                        rw [hmap_eq] at hnd_map
                        exact nodup_of_map hnd_map
                      exact nodup_holders hnd_k
                    have := List.Nodup.length_le_of_subset hnd_t hsub
                    simpa using this
                  have hpos : 0 < (holders w.table j).length :=
                    List.length_pos_of_mem ((holders_are_the_paths_of_an_inode w.table j).2 q |>.2 ⟨mq, hqm, hqi⟩)
                  rw [h_nlink] at hlt
                  simp only [nlink, onDisk, holders_len_stampAll, holders_len_append, h0_d] at hlt
                  omega
              · have hcnt_eq : (holders (t.map (fun e => (dst ++ e.1, metaOf d.fs.entries e.2.ino e.2))) j).length = countIn t j := by
                  rw [holders_len_map_ino (fun f _ => metaOf_ino d.fs.entries f.2)]
                  have hwf_t : WF (t.map (fun e => (1 :: e.1, e.2))) := diskWF_iff.1 hfit_parts.1
                  have hall_nd : ∀ f ∈ t, f.2.ino = j → f.2.kind ≠ .dir := by
                    intro f hf hfi
                    have h1 := (hwf_t.2.2.1 (1 :: e.1, e.2) (List.mem_map.2 ⟨e, he, rfl⟩)
                      (1 :: f.1, f.2) (List.mem_map.2 ⟨f, hf, rfl⟩) (hei.trans hfi.symm)).1
                    rw [← h1]; exact he_dir
                  simp only [holders, keys, countIn, List.length_map]
                  congr 1
                  apply List.filter_congr
                  intro f hf
                  by_cases hfi : f.2.ino = j
                  · simp [hfi, hall_nd f hf hfi]
                  · simp [hfi]
                have hge := hout_ge e he
                rw [hei] at hge
                left
                rw [h_nlink]
                simp only [nlink, onDisk, holders_len_stampAll, holders_len_append, hcnt_eq]
                omega
            · left
              have h0_t : (holders (t.map (fun e => (dst ++ e.1, metaOf d.fs.entries e.2.ino e.2))) j).length = 0 := by
                rw [holders_len_map_ino (fun f _ => metaOf_ino d.fs.entries f.2)]
                simp only [holders, keys, List.length_map, List.length_eq_zero_iff, List.filter_eq_nil_iff, beq_iff_eq]
                intro f hf hfj; exact hex_t ⟨f, hf, hfj⟩
              rw [h_nlink]
              simp only [nlink, onDisk, holders_len_stampAll, holders_len_append, h0_t]
              omega
    | swap a b k =>
      simp only [applyOp] at happ
      cases hfa : find d.fs.entries a with
      | none => simp [hfa] at happ
      | some ma =>
        cases hfb : find d.fs.entries b with
        | none => simp [hfa, hfb] at happ
        | some mb =>
          simp only [hfa, hfb] at happ
          split at happ
          · cases happ
          · next hdisj =>
            simp only [Bool.or_eq_true, not_or] at hdisj
            have hab : below a b = false := Bool.eq_false_iff.2 hdisj.1
            have hba : below b a = false := Bool.eq_false_iff.2 hdisj.2
            simp only [Option.some.injEq] at happ; subst happ
            have ha_cov : PathDirectCovered ms a := hdir_rep a (by simp [fsReports])
            have hb_cov : PathDirectCovered ms b := hdir_rep b (by simp [fsReports])
            apply inv_change_of_diff hinv_ms
            · intro x _ hdiff hsame
              by_cases hba_x : below a x = true
              · exact Or.inl (direct_of_prefix hba_x ha_cov)
              · by_cases hbb_x : below b x = true
                · exact Or.inl (direct_of_prefix hbb_x hb_cov)
                · have ha' : below a x = false := Bool.eq_false_iff.2 hba_x
                  have hb' : below b x = false := Bool.eq_false_iff.2 hbb_x
                  have hmap_x : find (d.fs.entries.map (fun e => (swapPath a b e.1, e.2))) x = find d.fs.entries x := by
                    apply find_map_key
                    intro e _
                    constructor
                    · intro h
                      have := congrArg (swapPath a b) h
                      rw [swapPath_twice hab hba, swapPath_other ha' hb'] at this
                      exact this
                    · intro h; rw [h, swapPath_other ha' hb']
                  simp only [onDisk, find_stampAll, hmap_x, Option.map_map] at hdiff
                  cases hfx : find d.fs.entries x with
                  | none => simp [hfx] at hdiff
                  | some nx =>
                    by_cases hdir : nx.kind = .dir
                    · exfalso; apply hdiff
                      simp only [hfx, Option.map_some, Function.comp_def]
                      split
                      · exact congrArg some (comparable_restamp_dir hdir).symm
                      · rfl
                    · by_cases hin : nx.ino ∈ [ma.ino, mb.ino]
                      · cases hwx : find w.table x with
                        | none => simp [hwx, hfx] at hsame
                        | some ox =>
                          simp only [hwx, hfx, Option.map_some, Option.some.injEq] at hsame
                          have hoxi : ox.ino = nx.ino := comparable_ino_eq hsame
                          have hoxnd : ox.kind ≠ .dir := by rw [comparable_kind_eq hsame]; exact hdir
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
                          rcases hin with h1 | h2
                          · exact Or.inr ⟨ox, find_some_mem hwx, hoxi ▸ h1 ▸ inoCovered_of_disk_link hinv_ms hwf_d
                              (find_some_mem hfa) rfl (find_some_mem hwx) (hoxi.trans h1) hoxnd ha_cov⟩
                          · exact Or.inr ⟨ox, find_some_mem hwx, hoxi ▸ h2 ▸ inoCovered_of_disk_link hinv_ms hwf_d
                              (find_some_mem hfb) rfl (find_some_mem hwx) (hoxi.trans h2) hoxnd hb_cov⟩
                      · exfalso; apply hdiff
                        simp only [hfx, Option.map_some, Function.comp_def, hin, ite_false]
            · intro j _ _
              left
              rw [h_nlink]; simp only [nlink, onDisk, holders_len_stampAll]
              rw [holders_len_map_ino (f := fun e => (swapPath a b e.1, e.2)) (fun _ _ => rfl)]
              exact Nat.le_refl _
    | touchRoot =>
      simp only [applyOp, Option.some.injEq] at happ; subst happ
      exact hinv_ms
    | unseen i n k =>
      simp only [applyOp, beq_iff_eq] at happ
      split at happ
      · cases happ
      · next hout_ne =>
        simp only [Option.some.injEq] at happ; subst happ
        have hout_pos : 0 < d.outside i := Nat.pos_of_ne_zero hout_ne
        have hph : PendingHandle ms := by
          simp only [unseenHandledLater, DiskOp.seen, Bool.false_or, Bool.and_eq_true, List.any_eq_true] at hunseen
          exact hunseen.1
        apply inv_change_of_diff hinv_ms
        · intro x _ hdiff hsame
          change (find d.fs.entries x).map comparable ≠ (find (stampAll d.fs.entries [i] (fun _ => k)) x).map comparable at hdiff
          obtain ⟨nx, hfx, hni, hndir⟩ := stampAll_diff_ino hdiff
          simp only [List.mem_singleton] at hni
          cases hwx : find w.table x with
          | none => simp [hwx, hfx] at hsame
          | some ox =>
            simp only [hwx, hfx, Option.map_some, Option.some.injEq] at hsame
            have hoxi : ox.ino = i := (comparable_ino_eq hsame).trans hni
            have hoxnd : ox.kind ≠ .dir := by rw [comparable_kind_eq hsame]; exact hndir
            exact Or.inr ⟨ox, find_some_mem hwx, hoxi ▸ inoCovered_of_outside hinv_ms hout_pos
              (find_some_mem hwx) hoxi hoxnd hph⟩
        · intro j ⟨q, mq, hqm, hqi, hqnd⟩ _
          by_cases hj : j = i
          · subst hj
            right
            rcases inoCovered_of_outside hinv_ms hout_pos hqm hqi hqnd hph with ⟨h1, _⟩ | h2
            · exact Or.inl h1
            · exact Or.inr h2
          · left
            rw [h_nlink]; simp [nlink, onDisk, holders_len_stampAll, hj]

private theorem untouched_of_not_in_ownInos {sh : Table} {op : Own} {x : Path} {m : Meta}
    (hnd : (keys sh).Nodup) (hxm : (x, m) ∈ sh) (hnot : m.ino ∉ ownInos sh op) :
    touchedBy sh op x = false := by
  have hfx : find sh x = some m := find_of_mem hnd hxm
  cases op with
  | wrote p mw =>
    simp only [ownInos, List.mem_cons, Option.mem_toList, not_or] at hnot
    simp only [touchedBy, touchedByWrite, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      beq_eq_false_iff_ne, ne_eq]
    refine ⟨⟨?_, by simp [inoAt, hfx, hnot.1]⟩, Or.inr ?_⟩
    · intro hxp; subst hxp; exact hnot.2 (by simp [inoAt, hfx])
    · intro heq; exact hnot.2 (by rw [← heq]; simp [inoAt, hfx])
  | removed p =>
    simp only [ownInos, List.mem_map, List.mem_filter, not_exists, not_and] at hnot
    simp only [touchedBy, Bool.or_eq_false_iff, inoAt, hfx, Option.map_some, Option.any_some,
      List.any_eq_false, List.mem_filter, beq_iff_eq]
    refine ⟨?_, fun e ⟨he, hb⟩ hei => hnot e ⟨he, hb⟩ hei⟩
    cases hb : below p x
    · rfl
    · exfalso; exact hnot (x, m) ⟨hxm, hb⟩ rfl
  | renamed src dst =>
    simp only [ownInos, List.mem_map, List.mem_filter, Bool.or_eq_true, not_exists, not_and] at hnot
    simp only [touchedBy, Bool.or_eq_false_iff, inoAt, hfx, Option.map_some, Option.any_some,
      List.any_eq_false, List.mem_filter, Bool.or_eq_true, beq_iff_eq]
    refine ⟨⟨?_, ?_⟩, fun e ⟨he, hb⟩ hei => hnot e ⟨he, hb⟩ hei⟩
    · cases hb : below src x
      · rfl
      · exfalso; exact hnot (x, m) ⟨hxm, Or.inl hb⟩ rfl
    · cases hb : below dst x
      · rfl
      · exfalso; exact hnot (x, m) ⟨hxm, Or.inr hb⟩ rfl
  | wroteAll ws =>
    simp only [ownInos, List.mem_flatMap, List.mem_cons, Option.mem_toList, not_exists, not_and, not_or] at hnot
    simp only [touchedBy, List.any_eq_false]
    intro w hw ht
    have hnw := hnot w hw
    simp only [touchedByWrite, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
    rcases ht with (rfl | hi) | ⟨_, heq⟩
    · exact hnw.2 (by simp [inoAt, hfx])
    · simp only [inoAt, hfx, Option.map_some, Option.some.injEq] at hi
      exact hnw.1 hi
    · exact hnw.2 (by rw [← heq]; simp [inoAt, hfx])

private theorem record_mem_of_not_in_ownInos {sh t : Table} {op : Own} {x : Path} {m : Meta}
    (_hnd : (keys sh).Nodup) (hxm : (x, m) ∈ record sh t op) (hnot : m.ino ∉ ownInos sh op) :
    (x, m) ∈ sh := by
  by_cases hrec : recordable t op = true
  · rw [record_eq_of_recordable hrec] at hxm
    cases op with
    | wrote p mw =>
      simp only [ownInos, List.mem_cons, Option.mem_toList, not_or] at hnot
      rw [recordOnce, recordWrite_recording] at hxm
      rcases List.mem_append.1 hxm with h1 | h2
      · simp only [relink, List.mem_map, List.mem_filter] at h1
        obtain ⟨_, ⟨g, ⟨hg, hgp⟩, rfl⟩, heq⟩ := h1
        by_cases hgi : g.2.ino = mw.ino
        · simp only [hgi, beq_self_eq_true, ite_true] at heq
          split at heq <;> cases heq <;> simp at hnot
        · have hgb : (g.2.ino == mw.ino) = false := beq_false_of_ne hgi
          simp only [hgb, Bool.false_eq_true, ite_false] at heq
          by_cases hgo : (((find sh p).map (·.ino)).toList.filter (· != mw.ino)).contains g.2.ino = true
          · simp only [hgo, ite_true] at heq
            cases heq
            simp only [restampWith_ino] at hnot
            simp only [List.contains_iff_mem, List.mem_filter, Option.mem_toList] at hgo
            exact absurd hgo.1 hnot.2
          · simp only [hgo] at heq
            cases heq; exact hg
      · simp only [List.mem_singleton] at h2
        cases h2; simp at hnot
    | removed p =>
      simp only [ownInos, List.mem_map, List.mem_filter, not_exists, not_and] at hnot
      simp only [recordOnce, relink, List.mem_map, List.mem_filter] at hxm
      obtain ⟨g, ⟨hg, _⟩, heq⟩ := hxm
      by_cases hgo : ((sh.filter (fun e => below p e.1)).map (·.2.ino)).contains g.2.ino = true
      · simp only [hgo, ite_true] at heq
        cases heq
        simp only [restampWith_ino] at hnot
        simp only [List.contains_iff_mem, List.mem_map, List.mem_filter] at hgo
        obtain ⟨e, he, hei⟩ := hgo
        exact absurd hei (hnot e he)
      · simp only [hgo] at heq
        cases heq; exact hg
    | renamed src dst =>
      simp only [ownInos, List.mem_map, List.mem_filter, Bool.or_eq_true, not_exists, not_and] at hnot
      simp only [recordOnce] at hxm
      cases hs : find sh src with
      | none =>
        rw [hs] at hxm
        exact (List.mem_filter.1 hxm).1
      | some ms =>
        rw [hs] at hxm
        rcases List.mem_append.1 hxm with h1 | h2
        · simp only [relink, List.mem_map, List.mem_filter] at h1
          obtain ⟨g, ⟨hg, _⟩, heq⟩ := h1
          by_cases hgo : (ms.ino :: (sh.filter (fun e => below dst e.1 && !below src e.1)).map (·.2.ino)).contains g.2.ino = true
          · simp only [hgo, ite_true] at heq
            cases heq
            simp only [restampWith_ino] at hnot
            simp only [List.contains_iff_mem, List.mem_cons, List.mem_map, List.mem_filter, Bool.and_eq_true] at hgo
            rcases hgo with hgi | ⟨e, ⟨he, hbd, _⟩, hei⟩
            · exact absurd hgi.symm (hnot (src, ms) ⟨find_some_mem hs, Or.inl (below_self src)⟩)
            · exact absurd hei (hnot e ⟨he, Or.inr hbd⟩)
          · simp only [hgo] at heq
            cases heq; exact hg
        · exfalso
          simp only [List.mem_map, List.mem_filter] at h2
          obtain ⟨g, ⟨hg, hbs⟩, heq⟩ := h2
          by_cases hgs : g.1 = src
          · simp only [hgs, ite_true] at heq
            cases heq
            simp only [restampWith_ino] at hnot
            exact hnot (src, ms) ⟨find_some_mem hs, Or.inl (below_self src)⟩ rfl
          · simp only [hgs, ite_false] at heq
            cases heq
            exact hnot g ⟨hg, Or.inl hbs⟩ rfl
    | wroteAll ws =>
      simp only [ownInos, List.mem_flatMap, List.mem_cons, Option.mem_toList, not_exists, not_and, not_or] at hnot
      change (x, m) ∈ ws.foldl (fun t1 w => recordWrite recording (snapshot t (batchFolders sh ws)) t1 w.1 w.2) sh at hxm
      let D := snapshot t (batchFolders sh ws)
      suffices ∀ (rem : List (Path × Meta)) (t1 : Table),
          (∀ w ∈ rem, w ∈ ws) →
          (∀ y i, inoAt t1 y = some i → (∃ w ∈ ws, w.2.ino = i) ∨ inoAt sh y = some i) →
          (x, m) ∈ rem.foldl (fun t1 w => recordWrite recording D t1 w.1 w.2) t1 →
          (x, m) ∈ t1 by
        exact this ws sh (fun _ h => h) (fun _ _ h => Or.inr h) hxm
      intro rem
      induction rem with
      | nil => intro t1 _ _ hm; exact hm
      | cons w rem' ih =>
        intro t1 hsub hino_t1 hm
        have hw : w ∈ ws := hsub w List.mem_cons_self
        have hm1 : (x, m) ∈ recordWrite recording D t1 w.1 w.2 := by
          apply ih _ (fun u hu => hsub u (List.mem_cons_of_mem _ hu)) _ hm
          intro y i hy
          rw [inoAt_recordWrite] at hy
          split at hy
          · simp only [Option.some.injEq] at hy
            exact Or.inl ⟨w, hw, hy⟩
          · exact hino_t1 y i hy
        rw [recordWrite_recording] at hm1
        rcases List.mem_append.1 hm1 with h1 | h2
        · simp only [relink, List.mem_map, List.mem_filter] at h1
          obtain ⟨_, ⟨g, ⟨hg, _⟩, rfl⟩, heq⟩ := h1
          by_cases hgi : g.2.ino = w.2.ino
          · simp only [hgi, beq_self_eq_true, ite_true] at heq
            split at heq <;> cases heq <;> (have := (hnot w hw).1; simp at this)
          · have hgb : (g.2.ino == w.2.ino) = false := beq_false_of_ne hgi
            simp only [hgb, Bool.false_eq_true, ite_false] at heq
            by_cases hgo : (((find t1 w.1).map (·.ino)).toList.filter (· != w.2.ino)).contains g.2.ino = true
            · simp only [hgo, ite_true] at heq
              cases heq
              simp only [restampWith_ino] at hnot
              simp only [List.contains_iff_mem, List.mem_filter, Option.mem_toList] at hgo
              rcases hino_t1 w.1 g.2.ino hgo.1 with ⟨u, hu, hui⟩ | hshw
              · exact absurd hui.symm (hnot u hu).1
              · exact absurd hshw (hnot w hw).2
            · simp only [hgo] at heq
              cases heq; exact hg
        · simp only [List.mem_singleton] at h2
          cases h2; simp only [restampWith_ino] at hnot
          exact absurd rfl (hnot w hw).1
  · have hf : recordable t op = false := Bool.eq_false_iff.2 hrec
    rw [own_operations_the_disk_does_not_show_are_not_recorded sh t op hf] at hxm
    exact hxm

private theorem foldlM_applyWrite_reports_mem {c : Nat → Nat} :
    ∀ (ws : List (Path × Meta)) (d t : Table) (acc : List Path),
      ws.foldlM (applyWrite c) d = some t →
      (∀ w ∈ ws, w.1 ∈ (ws.foldl (fun (a : Table × List Path) u =>
        ((applyWrite c a.1 u).getD a.1, a.2 ++ ownWriteReports a.1 u)) (d, acc)).2) ∧
      (∀ p ∈ acc, p ∈ (ws.foldl (fun (a : Table × List Path) u =>
        ((applyWrite c a.1 u).getD a.1, a.2 ++ ownWriteReports a.1 u)) (d, acc)).2)
  | [], d, t, acc, _ => ⟨(fun _ h => by cases h), (fun _ h => h)⟩
  | w :: ws', d, t, acc, h => by
    simp only [List.foldlM_cons] at h
    cases hw : applyWrite c d w with
    | none => simp [hw] at h
    | some d1 =>
      simp only [hw, bind, Option.bind] at h
      simp only [List.foldl_cons, hw, Option.getD_some]
      have ⟨h1, h2⟩ := foldlM_applyWrite_reports_mem ws' d1 t (acc ++ ownWriteReports d w) h
      have hw_rep : w.1 ∈ ownWriteReports d w := by
        unfold ownWriteReports
        split
        · next hi =>
          simp only [beq_iff_eq] at hi
          obtain ⟨m, hm, hmi⟩ := inoAt_eq_some.1 hi
          exact (holders_are_the_paths_of_an_inode d w.2.ino).2 w.1 |>.2 ⟨m, find_some_mem hm, hmi⟩
        · simp
      refine ⟨fun u hu => ?_, fun p hp => h2 p (List.mem_append.2 (Or.inl hp))⟩
      rcases List.mem_cons.1 hu with rfl | hu'
      · exact h2 u.1 (List.mem_append.2 (Or.inr hw_rep))
      · exact h1 u hu'

private theorem foldlM_applyWrite_diff_or_ino {c : Nat → Nat} :
    ∀ (ws : List (Path × Meta)) (d t : Table),
      ws.foldlM (applyWrite c) d = some t →
      ∀ x, find t x ≠ find d x →
        (∃ w ∈ ws, w.1 = x) ∨
        ∃ nx, find d x = some nx ∧
          ((∃ w ∈ ws, w.2.ino = nx.ino) ∨ ∃ w ∈ ws, inoAt d w.1 = some nx.ino)
  | [], d, t, h, x, hdiff => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h; exact absurd rfl hdiff
  | w :: ws', d, t, h, x, hdiff => by
    simp only [List.foldlM_cons] at h
    cases hw : applyWrite c d w with
    | none => simp [hw] at h
    | some d1 =>
      simp only [hw, bind, Option.bind] at h
      have hd1_eq : d1 = writeOn d w.1 w.2 c := by
        simp only [applyWrite] at hw; split at hw
        · exact (Option.some.inj hw).symm
        · cases hw
      by_cases hxw : x = w.1
      · exact Or.inl ⟨w, List.mem_cons_self, hxw.symm⟩
      · by_cases h1 : find d1 x = find d x
        · rcases foldlM_applyWrite_diff_or_ino ws' d1 t h x (h1 ▸ hdiff) with ⟨u, hu, hux⟩ | ⟨nx, hfx1, hu⟩
          · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, hux⟩
          · right
            refine ⟨nx, h1 ▸ hfx1, ?_⟩
            rcases hu with ⟨u, hu, hui⟩ | ⟨u, hu, hui⟩
            · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, hui⟩
            · rw [hd1_eq] at hui
              by_cases huw : u.1 = w.1
              · rw [huw, inoAt, (writeOn_writes_every_link d w.1 w.2 c).1] at hui
                simp only [Option.map_some, restamp_ino, Option.some.injEq] at hui
                exact Or.inl ⟨w, List.mem_cons_self, hui⟩
              · rw [inoAt, (writeOn_writes_every_link d w.1 w.2 c).2 u.1 huw] at hui
                cases hdu : find d u.1 with
                | none => simp [hdu] at hui
                | some nu =>
                  simp only [hdu, Option.map_some, Option.some.injEq] at hui
                  by_cases hnu : nu.ino = w.2.ino
                  · simp only [hnu, ite_true, restamp_ino] at hui
                    exact Or.inl ⟨w, List.mem_cons_self, hui⟩
                  · simp only [hnu, ite_false] at hui
                    by_cases hdp : inoAt d w.1 = some nu.ino
                    · simp only [hdp, ite_true, restamp_ino] at hui
                      exact Or.inr ⟨w, List.mem_cons_self, hui ▸ hdp⟩
                    · simp only [hdp, ite_false] at hui
                      exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, by simp [inoAt, hdu, hui]⟩
        · rw [hd1_eq, (writeOn_writes_every_link d w.1 w.2 c).2 x hxw] at h1
          cases hfx : find d x with
          | none => simp [hfx] at h1
          | some nx =>
            right
            refine ⟨nx, rfl, ?_⟩
            by_cases hni : nx.ino = w.2.ino
            · exact Or.inl ⟨w, List.mem_cons_self, hni.symm⟩
            · by_cases hdp : inoAt d w.1 = some nx.ino
              · exact Or.inr ⟨w, List.mem_cons_self, hdp⟩
              · exfalso; apply h1; simp [hfx, hni, hdp]

private theorem foldlM_applyWrite_holders_le {c : Nat → Nat} :
    ∀ (ws : List (Path × Meta)) (d t : Table),
      ws.foldlM (applyWrite c) d = some t →
      ∀ i, (∀ w ∈ ws, w.2.ino ≠ i) → (holders t i).length ≤ (holders d i).length
  | [], d, t, h, i, _ => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h; subst h; exact Nat.le_refl _
  | w :: ws', d, t, h, i, hni => by
    simp only [List.foldlM_cons] at h
    cases hw : applyWrite c d w with
    | none => simp [hw] at h
    | some d1 =>
      simp only [hw, bind, Option.bind] at h
      have hd1_eq : d1 = writeOn d w.1 w.2 c := by
        simp only [applyWrite] at hw; split at hw
        · exact (Option.some.inj hw).symm
        · cases hw
      have hstep : (holders d1 i).length ≤ (holders d i).length := by
        rw [hd1_eq, writeOn, holders_len_append, holders_len_stampAll]
        have h0 : (holders [(w.1, restamp w.2 (c w.2.ino))] i).length = 0 := by
          simp [holders, keys, hni w List.mem_cons_self]
        rw [h0, Nat.add_zero]
        rw [holders_len_map_ino (f := fun e => if (e.2.ino == w.2.ino) = true then (e.1, restamp w.2 (c w.2.ino)) else e)
          (fun e _ => by
            by_cases he : e.2.ino = w.2.ino
            · simp [he]
            · simp [he])]
        exact holders_len_filter_le _ _ _
      exact Nat.le_trans (foldlM_applyWrite_holders_le ws' d1 t h i (fun u hu => hni u (List.mem_cons_of_mem _ hu))) hstep

private theorem inv_step_own {w : WatchState} {d : World} {op : Own} {c : Nat → Nat} {look : Lookup}
    {sent : Batch} {ms : List Moment} (hd : diskWF d.fs.entries = true)
    (hrep : reportedStep d (.own op c look sent) = true)
    (hhl : handledLater (.own op c look sent :: ms) = true)
    (hinv : ConvInv w d (.own op c look sent :: ms)) :
    ConvInv (stepWith settle record (w, d) (.own op c look sent)).1
      ((Moment.own op c look sent).world d) ms := by
  have hinv_ms : ConvInv w d ms := convInv_tail_nonhandle rfl hinv
  have hwf_d : WF d.fs.entries := diskWF_iff.1 hd
  cases happ : applyOwn op d.fs.entries c with
  | none =>
    simp only [stepWith, Moment.world, happ]
    exact hinv_ms
  | some t =>
    have hcov : covers sent (ownReports c op d.fs.entries) = true := by
      simp only [reportedStep, happ, Option.isNone_some, Bool.false_or] at hrep
      exact hrep
    have hdir_rep : ∀ q ∈ ownReports c op d.fs.entries, PathDirectCovered ms q :=
      fun q hq => direct_of_covers hhl hcov hq
    simp only [stepWith, Moment.world, happ]
    let w' : WatchState := ⟨record w.table t op, w.doubted ++ ownInos w.table op⟩
    let d' : World := { d with fs := { d.fs with entries := t, locate := look } }
    change ConvInv w' d' ms
    have ⟨hnd, hww, hstale, hdoubt⟩ := hinv_ms
    have hnd' : (keys w'.table).Nodup := record_preserves_nodup hnd
    have hww' : ∀ e ∈ w'.table, wanted e.1 = true := record_preserves_wanted hww
    have hmem_untouched : ∀ x m, (x, m) ∈ w.table → m.ino ∉ ownInos w.table op → (x, m) ∈ w'.table := by
      intro x m hxm hnot
      have hnt := untouched_of_not_in_ownInos hnd hxm hnot
      have hfeq := own_operations_leave_other_entries_alone w.table t op x hnt
      exact (find_eq_some_iff hnd').1 (hfeq.trans (find_of_mem hnd hxm))
    have hino_transfer : ∀ i, PendingHandle ms → InoCovered w ms i → InoCovered w' ms i := by
      intro i hph hino
      rcases hino with ⟨hd_in, _⟩ | ⟨q, mq, hqm, hqi, hqdir⟩
      · exact Or.inl ⟨List.mem_append.2 (Or.inl hd_in), hph⟩
      · by_cases hin : i ∈ ownInos w.table op
        · exact Or.inl ⟨List.mem_append.2 (Or.inr hin), hph⟩
        · exact Or.inr ⟨q, mq, hmem_untouched q mq hqm (hqi.symm ▸ hin), hqi, hqdir⟩
    have hdoubt_own : ∀ i, i ∈ ownInos w.table op → i ∈ w'.doubted :=
      fun i hi => List.mem_append.2 (Or.inr hi)
    have hholders_unch : ∀ i, i ∉ ownInos w.table op → (holders w.table i).length ≤ (holders w'.table i).length := by
      intro i hnot
      apply List.Nodup.length_le_of_subset (nodup_holders hnd)
      intro q hq
      obtain ⟨mq, hqm, hqi⟩ := (holders_are_the_paths_of_an_inode w.table i).2 q |>.1 hq
      exact (holders_are_the_paths_of_an_inode w'.table i).2 q |>.2 ⟨mq, hmem_untouched q mq hqm (hqi.symm ▸ hnot), hqi⟩
    have hdoubt_preserve : (∀ i, i ∉ ownInos w.table op → nlink d' i ≤ nlink d i) →
        ∀ i, (∃ p m, (p, m) ∈ w'.table ∧ m.ino = i ∧ m.kind ≠ .dir) →
          (holders w'.table i).length < nlink d' i →
          i ∈ w'.doubted ∨ ∃ q m, (q, m) ∈ w'.table ∧ m.ino = i ∧ PathDirectCovered ms q := by
      intro hnl_le i ⟨p, m, hpm', hmi, hmnd⟩ hlt
      by_cases hin : i ∈ ownInos w.table op
      · exact Or.inl (hdoubt_own i hin)
      · have hpm : (p, m) ∈ w.table := record_mem_of_not_in_ownInos hnd hpm' (hmi.symm ▸ hin)
        have hlt_old : (holders w.table i).length < nlink d i :=
          Nat.lt_of_le_of_lt (hholders_unch i hin) (Nat.lt_of_lt_of_le hlt (hnl_le i hin))
        rcases hdoubt i ⟨p, m, hpm, hmi, hmnd⟩ hlt_old with hd_in | ⟨q, mq, hqm, hqi, hqdir⟩
        · exact Or.inl (List.mem_append.2 (Or.inl hd_in))
        · exact Or.inr ⟨q, mq, hmem_untouched q mq hqm (hqi.symm ▸ hin), hqi, hqdir⟩
    have hstale_step : ∀ (hph : PendingHandle ms)
        (hd_diff : ∀ x, wanted x = true → find w'.table x = find w.table x →
          (find w.table x).map comparable = (find d.fs.entries x).map comparable →
          (find d.fs.entries x).map comparable ≠ (find t x).map comparable → PathCovered w' ms x)
        (hw_drop : ∀ x, wanted x = true → find w'.table x = none → find w.table x ≠ none → PathDirectCovered ms x),
        ∀ x, wanted x = true →
          (find w'.table x).map comparable ≠ (find d'.fs.entries x).map comparable → PathCovered w' ms x := by
      intro hph hd_diff hw_drop x hwx hdiff
      by_cases hfeq : find w'.table x = find w.table x
      · by_cases hsame : (find w.table x).map comparable = (find d.fs.entries x).map comparable
        · exact hd_diff x hwx hfeq hsame (fun h => hdiff (by rw [hfeq, hsame, h]))
        · rcases hstale x hwx hsame with hdir | ⟨m, hxm, hino⟩
          · exact Or.inl hdir
          · exact Or.inr ⟨m, (find_eq_some_iff hnd').1 (hfeq.trans (find_of_mem hnd hxm)), hino_transfer m.ino hph hino⟩
      · cases hfx' : find w'.table x with
        | none =>
          have hne : find w.table x ≠ none := fun h => hfeq (hfx'.trans h.symm)
          exact Or.inl (hw_drop x hwx hfx' hne)
        | some m =>
          by_cases hin : m.ino ∈ ownInos w.table op
          · exact Or.inr ⟨m, find_some_mem hfx', Or.inl ⟨hdoubt_own m.ino hin, hph⟩⟩
          · exfalso; apply hfeq
            have hxm : (x, m) ∈ w.table := record_mem_of_not_in_ownInos hnd (find_some_mem hfx') hin
            rw [hfx', find_of_mem hnd hxm]
    cases op with
    | wrote p m =>
      have hp_rep : p ∈ ownReports c (.wrote p m) d.fs.entries := by
        simp only [ownReports, ownWriteReports]
        split
        · next hi =>
          simp only [beq_iff_eq] at hi
          obtain ⟨mp, hmp, hmpi⟩ := inoAt_eq_some.1 hi
          exact (holders_are_the_paths_of_an_inode d.fs.entries m.ino).2 p |>.2 ⟨mp, find_some_mem hmp, hmpi⟩
        · simp
      have hpcov : PathDirectCovered ms p := hdir_rep p hp_rep
      have hph : PendingHandle ms := pendingHandle_of_direct hpcov
      simp only [applyOwn, applyWrite] at happ
      split at happ
      · next hww_ok =>
        simp only [Option.some.injEq] at happ; subst happ
        refine ⟨hnd', hww', ?_, hdoubt_preserve ?_⟩
        · apply hstale_step hph
          · intro x _ hfeq hsame hdiff
            by_cases hxp : x = p
            · subst hxp; exact Or.inl hpcov
            · rw [(writeOn_writes_every_link d.fs.entries p m c).2 x hxp, Option.map_map] at hdiff
              cases hfx : find d.fs.entries x with
              | none => simp [hfx] at hdiff
              | some nx =>
                by_cases hdir : nx.kind = .dir
                · exfalso; apply hdiff
                  simp only [hfx, Option.map_some, Function.comp_def]
                  by_cases hnm : nx.ino = m.ino
                  · have hm_ndir : m.kind ≠ .dir := by
                      simp only [writeWorks, Bool.and_eq_true, decide_eq_true_eq] at hww_ok; exact hww_ok.1.2
                    have hnew : newInode d.fs.entries p m = true := by
                      simp only [writeWorks, Bool.and_eq_true] at hww_ok; exact hww_ok.2
                    rcases (newInode_is_fresh_or_in_place d.fs.entries p m).1 hnew with hdp | hfresh
                    · obtain ⟨mp, hmp, hmpi⟩ := inoAt_eq_some.1 hdp
                      have hmp_ndir : mp.kind ≠ .dir := by
                        simp only [writeWorks, Bool.and_eq_true, Bool.not_eq_true'] at hww_ok
                        intro hd_mp
                        have h1 := (isKind_reads_the_kind .dir (find d.fs.entries p)).2 ⟨mp, hmp, hd_mp⟩
                        rw [hww_ok.1.1.2] at h1; cases h1
                      have heq : mp = nx := (hwf_d.2.2.1 (p, mp) (find_some_mem hmp) (x, nx) (find_some_mem hfx) (hmpi.trans hnm.symm)).1
                      exact absurd (heq ▸ hdir) hmp_ndir
                    · exact absurd hnm (hfresh (x, nx) (find_some_mem hfx))
                  · simp only [hnm, ite_false]
                    split
                    · exact congrArg some (comparable_restamp_dir hdir).symm
                    · rfl
                · cases hwx : find w.table x with
                  | none => simp [hwx, hfx] at hsame
                  | some ox =>
                    simp only [hwx, hfx, Option.map_some, Option.some.injEq] at hsame
                    have hoxi : ox.ino = nx.ino := comparable_ino_eq hsame
                    have hoxnd : ox.kind ≠ .dir := by rw [comparable_kind_eq hsame]; exact hdir
                    by_cases hnm : nx.ino = m.ino
                    · have hox_in : ox.ino ∈ ownInos w.table (.wrote p m) := by simp [ownInos, hoxi, hnm]
                      exact Or.inr ⟨ox, (find_eq_some_iff hnd').1 (hfeq.trans hwx), Or.inl ⟨hdoubt_own _ hox_in, hph⟩⟩
                    · by_cases hdp : inoAt d.fs.entries p = some nx.ino
                      · obtain ⟨mp, hmp, hmpi⟩ := inoAt_eq_some.1 hdp
                        have hino := inoCovered_of_disk_link hinv_ms hwf_d (find_some_mem hmp) hmpi
                          (find_some_mem hwx) hoxi hoxnd hpcov
                        exact Or.inr ⟨ox, (find_eq_some_iff hnd').1 (hfeq.trans hwx), hoxi ▸ hino_transfer nx.ino hph hino⟩
                      · exfalso; apply hdiff; simp [hfx, hnm, hdp]
          · intro x _ hfx' hne
            exfalso
            by_cases hrec : recordable (writeOn d.fs.entries p m c) (.wrote p m) = true
            · change find (record w.table (writeOn d.fs.entries p m c) (.wrote p m)) x = none at hfx'
              rw [record_eq_of_recordable hrec, recordOnce] at hfx'
              by_cases hxp : x = p
              · subst hxp; rw [find_recordWrite_eq] at hfx'; cases hfx'
              · rw [find_recordWrite_ne _ _ _ _ hxp] at hfx'
                cases h1 : find w.table x with
                | none => exact hne h1
                | some _ => simp [h1] at hfx'
            · have hf : recordable (writeOn d.fs.entries p m c) (.wrote p m) = false := Bool.eq_false_iff.2 hrec
              change find (record w.table (writeOn d.fs.entries p m c) (.wrote p m)) x = none at hfx'
              rw [own_operations_the_disk_does_not_show_are_not_recorded _ _ _ hf] at hfx'
              exact hne hfx'
        · intro i hnot
          have hne : m.ino ≠ i := fun h => hnot (by simp [ownInos, h])
          have hstep : (holders (writeOn d.fs.entries p m c) i).length ≤ (holders d.fs.entries i).length := by
            rw [writeOn, holders_len_append, holders_len_stampAll]
            have h0 : (holders [(p, restamp m (c m.ino))] i).length = 0 := by simp [holders, keys, hne]
            rw [h0, Nat.add_zero]
            rw [holders_len_map_ino (f := fun e => if (e.2.ino == m.ino) = true then (e.1, restamp m (c m.ino)) else e)
              (fun e _ => by by_cases h : e.2.ino = m.ino <;> simp [h])]
            exact holders_len_filter_le _ _ _
          simp only [nlink, d']; omega
      · cases happ
    | removed p =>
      simp only [applyOwn] at happ
      split at happ
      · next hp_some =>
        simp only [Option.some.injEq] at happ; subst happ
        obtain ⟨mp, hmp⟩ := Option.isSome_iff_exists.1 hp_some
        have hpcov : PathDirectCovered ms p := hdir_rep p (by simp [ownReports, fsReports])
        have hph : PendingHandle ms := pendingHandle_of_direct hpcov
        refine ⟨hnd', hww', ?_, hdoubt_preserve ?_⟩
        · apply hstale_step hph
          · intro x _ hfeq hsame hdiff
            by_cases hbp : below p x = true
            · exact Or.inl (direct_of_prefix hbp hpcov)
            · have hbp' : below p x = false := Bool.eq_false_iff.2 hbp
              rw [(removeOn_removes_the_tree d.fs.entries p c x).2 hbp', Option.map_map] at hdiff
              cases hfx : find d.fs.entries x with
              | none => simp [hfx] at hdiff
              | some nx =>
                by_cases hdir : nx.kind = .dir
                · exfalso; apply hdiff
                  simp only [hfx, Option.map_some, Function.comp_def]
                  split
                  · exact congrArg some (comparable_restamp_dir hdir).symm
                  · rfl
                · by_cases hrem : (d.fs.entries.any fun e => below p e.1 && e.2.ino == nx.ino) = true
                  · obtain ⟨e, he, hcond⟩ := List.any_eq_true.1 hrem
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                    cases hwx : find w.table x with
                    | none => simp [hwx, hfx] at hsame
                    | some ox =>
                      simp only [hwx, hfx, Option.map_some, Option.some.injEq] at hsame
                      have hoxi : ox.ino = nx.ino := comparable_ino_eq hsame
                      have hoxnd : ox.kind ≠ .dir := by rw [comparable_kind_eq hsame]; exact hdir
                      have hino := inoCovered_of_disk_link hinv_ms hwf_d he hcond.2 (find_some_mem hwx) hoxi hoxnd
                        (direct_of_prefix hcond.1 hpcov)
                      exact Or.inr ⟨ox, (find_eq_some_iff hnd').1 (hfeq.trans hwx), hoxi ▸ hino_transfer nx.ino hph hino⟩
                  · exfalso; apply hdiff; simp [hfx, hrem]
          · intro x _ hfx' hne
            by_cases hbp : below p x = true
            · exact direct_of_prefix hbp hpcov
            · exfalso
              have hbp' : below p x = false := Bool.eq_false_iff.2 hbp
              by_cases hrec : recordable (removeOn d.fs.entries p c) (.removed p) = true
              · change find (record w.table (removeOn d.fs.entries p c) (.removed p)) x = none at hfx'
                rw [record_eq_of_recordable hrec, recordOnce, find_relink,
                  find_filter_key (g := fun q => !below p q)] at hfx'
                simp only [hbp', Bool.not_false, ite_true] at hfx'
                cases h1 : find w.table x with
                | none => exact hne h1
                | some _ => simp [h1] at hfx'
              · have hf : recordable (removeOn d.fs.entries p c) (.removed p) = false := Bool.eq_false_iff.2 hrec
                change find (record w.table (removeOn d.fs.entries p c) (.removed p)) x = none at hfx'
                rw [own_operations_the_disk_does_not_show_are_not_recorded _ _ _ hf] at hfx'
                exact hne hfx'
        · intro i _
          simp only [nlink, d', removeOn, holders_len_stampAll]
          exact Nat.add_le_add_right (holders_len_filter_le _ _ _) _
      · cases happ
    | renamed src dst =>
      simp only [applyOwn] at happ
      split at happ
      · cases happ
      · cases hfs : find d.fs.entries src with
        | none => simp [hfs] at happ
        | some m =>
          simp only [hfs] at happ
          by_cases hsame_ino : (inoAt d.fs.entries dst == some m.ino) = true
          · simp only [hsame_ino, ite_true, Option.some.injEq] at happ; subst happ
            have hnot_rec : recordable d.fs.entries (.renamed src dst) = false := by
              simp [recordable, hfs]
            have hw_eq : record w.table d.fs.entries (.renamed src dst) = w.table :=
              own_operations_the_disk_does_not_show_are_not_recorded _ _ _ hnot_rec
            refine ⟨by simpa [w', hw_eq] using hnd, by simpa [w', hw_eq] using hww, ?_, ?_⟩
            · intro x hwx hdiff
              simp only [w', d', hw_eq] at hdiff ⊢
              rcases hstale x hwx hdiff with hdir | ⟨mx, hxm, hino⟩
              · exact Or.inl hdir
              · right
                refine ⟨mx, hxm, ?_⟩
                rcases hino with ⟨hd_in, hph⟩ | hq
                · exact Or.inl ⟨List.mem_append.2 (Or.inl hd_in), hph⟩
                · exact Or.inr hq
            · intro i hi hlt
              simp only [w', d', hw_eq] at hi hlt ⊢
              rcases hdoubt i hi hlt with hd_in | hq
              · exact Or.inl (List.mem_append.2 (Or.inl hd_in))
              · exact Or.inr hq
          · simp only [hsame_ino, Bool.false_eq_true, ite_false, Option.some.injEq] at happ; subst happ
            have hrep_ne : ((inoAt d.fs.entries src).isSome && (inoAt d.fs.entries src == inoAt d.fs.entries dst)) = false := by
              have hs1 : inoAt d.fs.entries src = some m.ino := by simp [inoAt, hfs]
              rw [hs1]; simp only [Option.isSome_some, Bool.true_and]
              cases hfd : find d.fs.entries dst with
              | none => simp [inoAt, hfd]
              | some nd =>
                simp only [inoAt, hfd, Option.map_some, beq_iff_eq] at hsame_ino ⊢
                exact beq_false_of_ne (Ne.symm hsame_ino)
            have hsrc_cov : PathDirectCovered ms src := hdir_rep src (by simp [ownReports, fsReports, hrep_ne])
            have hdst_cov : PathDirectCovered ms dst := hdir_rep dst (by simp [ownReports, fsReports, hrep_ne])
            have hph : PendingHandle ms := pendingHandle_of_direct hsrc_cov
            refine ⟨hnd', hww', ?_, hdoubt_preserve ?_⟩
            · apply hstale_step hph
              · intro x _ hfeq hsame hdiff
                by_cases hbs : below src x = true
                · exact Or.inl (direct_of_prefix hbs hsrc_cov)
                · by_cases hbd : below dst x = true
                  · exact Or.inl (direct_of_prefix hbd hdst_cov)
                  · have hbs' : below src x = false := Bool.eq_false_iff.2 hbs
                    have hbd' : below dst x = false := Bool.eq_false_iff.2 hbd
                    rw [(renameOn_moves_the_tree d.fs.entries src dst m c).2.2.2 x hbs' hbd', Option.map_map] at hdiff
                    cases hfx : find d.fs.entries x with
                    | none => simp [hfx] at hdiff
                    | some nx =>
                      by_cases hdir : nx.kind = .dir
                      · exfalso; apply hdiff
                        simp only [hfx, Option.map_some, Function.comp_def]
                        split
                        · exact congrArg some (comparable_restamp_dir hdir).symm
                        · rfl
                      · cases hwx : find w.table x with
                        | none => simp [hwx, hfx] at hsame
                        | some ox =>
                          simp only [hwx, hfx, Option.map_some, Option.some.injEq] at hsame
                          have hoxi : ox.ino = nx.ino := comparable_ino_eq hsame
                          have hoxnd : ox.kind ≠ .dir := by rw [comparable_kind_eq hsame]; exact hdir
                          by_cases hc : nx.ino = m.ino ∨ (d.fs.entries.any fun e => below dst e.1 && !below src e.1 && e.2.ino == nx.ino) = true
                          · rcases hc with hnm | hdisp
                            · have hino := inoCovered_of_disk_link hinv_ms hwf_d (find_some_mem hfs) rfl
                                (find_some_mem hwx) (hoxi.trans hnm) hoxnd hsrc_cov
                              exact Or.inr ⟨ox, (find_eq_some_iff hnd').1 (hfeq.trans hwx), hoxi ▸ hnm ▸ hino_transfer m.ino hph hino⟩
                            · obtain ⟨e, he, hcond⟩ := List.any_eq_true.1 hdisp
                              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                              have hino := inoCovered_of_disk_link hinv_ms hwf_d he hcond.2
                                (find_some_mem hwx) hoxi hoxnd (direct_of_prefix hcond.1.1 hdst_cov)
                              exact Or.inr ⟨ox, (find_eq_some_iff hnd').1 (hfeq.trans hwx), hoxi ▸ hino_transfer nx.ino hph hino⟩
                          · exfalso; apply hdiff
                            simp only [hfx, Option.map_some, Function.comp_def, hc, ite_false]
              · intro x _ hfx' hne
                by_cases hbs : below src x = true
                · exact direct_of_prefix hbs hsrc_cov
                · by_cases hbd : below dst x = true
                  · exact direct_of_prefix hbd hdst_cov
                  · exfalso
                    have hbs' : below src x = false := Bool.eq_false_iff.2 hbs
                    have hbd' : below dst x = false := Bool.eq_false_iff.2 hbd
                    by_cases hrec : recordable (renameOn d.fs.entries src dst m c) (.renamed src dst) = true
                    · change find (record w.table (renameOn d.fs.entries src dst m c) (.renamed src dst)) x = none at hfx'
                      rw [record_eq_of_recordable hrec, recordOnce] at hfx'
                      cases hss : find w.table src with
                      | none =>
                        rw [hss, find_filter_key (g := fun q => !below src q && !below dst q)] at hfx'
                        simp only [hbs', hbd', Bool.not_false, Bool.and_self, ite_true] at hfx'
                        exact hne hfx'
                      | some ms' =>
                        rw [hss, find_append, find_relink, find_filter_key (g := fun q => !below src q && !below dst q)] at hfx'
                        simp only [hbs', hbd', Bool.not_false, Bool.and_self, ite_true] at hfx'
                        cases h1 : find w.table x with
                        | none => exact hne h1
                        | some _ => simp [h1] at hfx'
                    · have hf : recordable (renameOn d.fs.entries src dst m c) (.renamed src dst) = false := Bool.eq_false_iff.2 hrec
                      change find (record w.table (renameOn d.fs.entries src dst m c) (.renamed src dst)) x = none at hfx'
                      rw [own_operations_the_disk_does_not_show_are_not_recorded _ _ _ hf] at hfx'
                      exact hne hfx'
            · intro i _
              simp only [nlink, d', renameOn, holders_len_stampAll]
              rw [holders_len_map_ino (f := fun e => (if below src e.1 = true then moveUnder src dst e.1 else e.1, e.2)) (fun _ _ => rfl)]
              exact Nat.add_le_add_right (holders_len_filter_le _ _ _) _
    | wroteAll ws =>
      cases ws with
      | nil =>
        simp only [applyOwn, List.foldlM_nil, pure, Option.some.injEq] at happ; subst happ
        have hw_eq : record w.table d.fs.entries (.wroteAll []) = w.table := by
          simp [record, recordWith, recording, recordable, recordOnce, recordAllWith]
        refine ⟨by simpa [w', hw_eq] using hnd, by simpa [w', hw_eq] using hww, ?_, ?_⟩
        · simpa [w', d', ownInos, hw_eq] using hstale
        · simpa [w', d', ownInos, hw_eq, nlink] using hdoubt
      | cons w0 ws' =>
        have hw0_rep : w0.1 ∈ ownReports c (.wroteAll (w0 :: ws')) d.fs.entries :=
          (foldlM_applyWrite_reports_mem (w0 :: ws') d.fs.entries t [] happ).1 w0 List.mem_cons_self
        have hph : PendingHandle ms := pendingHandle_of_direct (hdir_rep w0.1 hw0_rep)
        have hws_cov : ∀ u ∈ (w0 :: ws'), PathDirectCovered ms u.1 :=
          fun u hu => hdir_rep u.1 ((foldlM_applyWrite_reports_mem (w0 :: ws') d.fs.entries t [] happ).1 u hu)
        refine ⟨hnd', hww', ?_, hdoubt_preserve ?_⟩
        · apply hstale_step hph
          · intro x _ hfeq hsame hdiff
            have hne_d : find t x ≠ find d.fs.entries x := fun h => hdiff (by rw [h])
            rcases foldlM_applyWrite_diff_or_ino (w0 :: ws') d.fs.entries t happ x hne_d with
              ⟨u, hu, rfl⟩ | ⟨nx, hfx, hu⟩
            · exact Or.inl (hws_cov u hu)
            · cases hwx : find w.table x with
              | none => simp [hwx, hfx] at hsame
              | some ox =>
                simp only [hwx, hfx, Option.map_some, Option.some.injEq] at hsame
                have hoxi : ox.ino = nx.ino := comparable_ino_eq hsame
                rcases hu with ⟨u, hu, hui⟩ | ⟨u, hu, hui⟩
                · have hox_in : ox.ino ∈ ownInos w.table (.wroteAll (w0 :: ws')) := by
                    simp only [ownInos, List.mem_flatMap, List.mem_cons]
                    exact ⟨u, List.mem_cons.1 hu, Or.inl (hoxi.trans hui.symm)⟩
                  exact Or.inr ⟨ox, (find_eq_some_iff hnd').1 (hfeq.trans hwx), Or.inl ⟨hdoubt_own _ hox_in, hph⟩⟩
                · by_cases hdir : nx.kind = .dir
                  · obtain ⟨mu, hmu, hmui⟩ := inoAt_eq_some.1 hui
                    have heq_p : x = u.1 :=
                      (hwf_d.2.2.1 (x, nx) (find_some_mem hfx) (u.1, mu) (find_some_mem hmu) hmui.symm).2 hdir
                    exact Or.inl (heq_p ▸ hws_cov u hu)
                  · obtain ⟨mu, hmu, hmui⟩ := inoAt_eq_some.1 hui
                    have hoxnd : ox.kind ≠ .dir := by rw [comparable_kind_eq hsame]; exact hdir
                    have hino := inoCovered_of_disk_link hinv_ms hwf_d (find_some_mem hmu) hmui
                      (find_some_mem hwx) hoxi hoxnd (hws_cov u hu)
                    exact Or.inr ⟨ox, (find_eq_some_iff hnd').1 (hfeq.trans hwx), hoxi ▸ hino_transfer nx.ino hph hino⟩
          · intro x _ hfx' hne
            exfalso
            by_cases hrec : recordable t (.wroteAll (w0 :: ws')) = true
            · change find (record w.table t (.wroteAll (w0 :: ws'))) x = none at hfx'
              rw [record_eq_of_recordable hrec] at hfx'
              change find ((w0 :: ws').foldl (fun t1 u => recordWrite recording (snapshot t (batchFolders w.table (w0 :: ws'))) t1 u.1 u.2) w.table) x = none at hfx'
              suffices ∀ (rem : List (Path × Meta)) (t1 : Table),
                  find t1 x ≠ none →
                  find (rem.foldl (fun t1 u => recordWrite recording (snapshot t (batchFolders w.table (w0 :: ws'))) t1 u.1 u.2) t1) x ≠ none by
                exact this (w0 :: ws') w.table hne hfx'
              intro rem
              induction rem with
              | nil => intro t1 ht1; exact ht1
              | cons u rem' ih =>
                intro t1 ht1
                apply ih
                by_cases hxu : x = u.1
                · subst hxu; rw [find_recordWrite_eq]; simp
                · rw [find_recordWrite_ne _ _ _ _ hxu]
                  cases h1 : find t1 x with
                  | none => exact absurd h1 ht1
                  | some _ => simp
            · have hf : recordable t (.wroteAll (w0 :: ws')) = false := Bool.eq_false_iff.2 hrec
              change find (record w.table t (.wroteAll (w0 :: ws'))) x = none at hfx'
              rw [own_operations_the_disk_does_not_show_are_not_recorded _ _ _ hf] at hfx'
              exact hne hfx'
        · intro i hnot
          have hni : ∀ u ∈ (w0 :: ws'), u.2.ino ≠ i := by
            intro u hu hei
            apply hnot
            simp only [ownInos, List.mem_flatMap, List.mem_cons]
            exact ⟨u, List.mem_cons.1 hu, Or.inl hei.symm⟩
          have hle := foldlM_applyWrite_holders_le (w0 :: ws') d.fs.entries t happ i hni
          simp only [nlink, d']; omega

theorem table_matches_the_disk_once_every_report_has_arrived : Converges settle record := by
  intro d0 ms hok hrep hhl hunseen
  suffices ∀ (rem : List Moment) (w : WatchState) (d : World),
      (∀ d' ∈ worlds d rem, WorldOK d0 d') →
      reportedSteps d rem = true →
      handledLater rem = true →
      unseenHandledLater rem = true →
      ConvInv w d rem →
      ConvInv (runWith settle record (w, d) rem).1 (runWith settle record (w, d) rem).2 [] by
    have hfin := this ms (settle ⟨[], []⟩ d0 wholeVault) d0 hok hrep hhl hunseen inv_init
    obtain ⟨hnd, hww, hstale, _⟩ := hfin
    intro p
    rw [comparableTable_compares_every_entry, comparableTable_compares_every_entry]
    by_cases hwp : wanted p = true
    · rw [find_view_wanted hwp]
      by_cases heq : (find (runWith settle record (settle ⟨[], []⟩ d0 wholeVault, d0) ms).1.table p).map comparable =
          (find (runWith settle record (settle ⟨[], []⟩ d0 wholeVault, d0) ms).2.fs.entries p).map comparable
      · exact heq
      · exfalso
        rcases hstale p hwp heq with (⟨_, _, _, hm, _⟩ | ⟨_, _, _, hm, _⟩) | ⟨_, _, ⟨_, _, hm, _⟩ | ⟨_, _, _, _, ⟨_, _, _, hm, _⟩ | ⟨_, _, _, hm, _⟩⟩⟩ <;>
          cases hm
    · have hwp' : wanted p = false := Bool.eq_false_iff.2 hwp
      have h1 : find (runWith settle record (settle ⟨[], []⟩ d0 wholeVault, d0) ms).1.table p = none := by
        apply find_none_iff.2
        intro hm
        obtain ⟨m, hm⟩ := mem_keys.1 hm
        have := hww (p, m) hm
        rw [hwp'] at this; cases this
      rw [h1, view_find, hwp']; rfl
  intro rem
  induction rem with
  | nil => intro w d _ _ _ _ hinv; exact hinv
  | cons m rem' ih =>
    intro w d hok' hrep' hhl' hunseen' hinv
    have hd_ok : WorldOK d0 d := hok' d List.mem_cons_self
    have hok_tail : ∀ d' ∈ worlds (m.world d) rem', WorldOK d0 d' :=
      fun d' hd' => hok' d' (List.mem_cons_of_mem _ hd')
    simp only [reportedSteps, Bool.and_eq_true] at hrep'
    have hhl_tail : handledLater rem' = true := by
      simp only [handledLater, Bool.and_eq_true] at hhl'; exact hhl'.2
    have hunseen_tail : unseenHandledLater rem' = true := by
      simp only [unseenHandledLater, Bool.and_eq_true] at hunseen'; exact hunseen'.2
    rw [runWith, List.foldl_cons]
    cases m with
    | handle b =>
      exact ih (settle w d b) d hok_tail hrep'.2 hhl_tail hunseen_tail
        (inv_step_handle hd_ok.1 hd_ok.2.1 hinv)
    | change op look sent =>
      exact ih w ((Moment.change op look sent).world d) hok_tail hrep'.2 hhl_tail hunseen_tail
        (inv_step_change hd_ok.1 hrep'.1 hhl' hunseen' hinv)
    | own op c look sent =>
      have hstep_world : (stepWith settle record (w, d) (.own op c look sent)).2 =
          (Moment.own op c look sent).world d := by
        simp only [stepWith, Moment.world]
        cases applyOwn op d.fs.entries c <;> rfl
      have hpair : stepWith settle record (w, d) (.own op c look sent) =
          ((stepWith settle record (w, d) (.own op c look sent)).1, (Moment.own op c look sent).world d) :=
        Prod.ext rfl hstep_world
      rw [hpair]
      exact ih _ _ hok_tail hrep'.2 hhl_tail hunseen_tail
        (inv_step_own hd_ok.1 hrep'.1 hhl' hinv)

end AnthologyWatch
