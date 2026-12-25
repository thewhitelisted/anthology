import AnthologyIndex.Lemmas

namespace AnthologyIndex

open AnthologyWatch (Path Meta Table find keys inoAt wanted dedup find_none_iff find_some_mem
  find_of_mem find_cons find_append find_filter_key mem_dedup nodup_dedup)

theorem keys_filterMap_tagged {l : List Path} {g : Path → Option Meta} :
    keys (l.filterMap (fun q => (g q).map (fun m => (q, m)))) =
      l.filter (fun q => (g q).isSome) := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    rw [List.filterMap_cons, List.filter_cons]
    cases hg : g q with
    | none => simp [ih]
    | some m => simp only [Option.map_some, Option.isSome_some, keys, List.map_cons]; exact congrArg (q :: ·) ih

theorem keys_files_nodup (t : Table) : (keys (files t)).Nodup := by
  rw [files_eq, keys_filterMap_tagged]
  exact (nodup_dedup (keys t)).filter _

theorem find_files_some_iff {t : Table} {p : Path} {m : Meta} :
    find (files t) p = some m ↔ find t p = some m ∧ keepFile p m = true := by
  rw [find_files, Option.filter_eq_some_iff]

theorem mem_files_iff {t : Table} {e : Path × Meta} :
    e ∈ files t ↔ find t e.1 = some e.2 ∧ keepFile e.1 e.2 = true := by
  rw [← AnthologyWatch.find_eq_some_iff (keys_files_nodup t), find_files_some_iff]

def keepDir (p : Path) (m : Meta) : Bool := wanted p && decide (m.kind = .dir)

theorem foldersIn_eq (t : Table) : foldersIn t =
    (dedup (keys t)).filterMap (fun p =>
      ((find t p).filter (keepDir p)).map (fun m => (p, m.ino))) := by
  unfold foldersIn
  congr 1
  funext p
  cases find t p with
  | none => rfl
  | some m =>
    simp only [Option.bind_some, Option.filter_some, keepDir]
    split <;> simp_all

theorem foldersIn_map_fst {t : Table} :
    (foldersIn t).map (·.1) = (dedup (keys t)).filter (fun p => ((find t p).filter (keepDir p)).isSome) := by
  rw [foldersIn_eq]
  induction dedup (keys t) with
  | nil => rfl
  | cons q qs ih =>
    rw [List.filterMap_cons, List.filter_cons]
    cases hg : (find t q).filter (keepDir q) with
    | none => simp [ih]
    | some m => simp [ih]

theorem foldersIn_nodup (t : Table) : ((foldersIn t).map (·.1)).Nodup := by
  rw [foldersIn_map_fst]
  exact (nodup_dedup (keys t)).filter _

def findFolder (fs : List (Path × Nat)) (p : Path) : Option Nat :=
  (fs.find? (fun f => f.1 == p)).map (·.2)

theorem findFolder_tagged {l : List Path} {g : Path → Option Nat} {p : Path} :
    findFolder (l.filterMap (fun q => (g q).map (fun n => (q, n)))) p =
      if p ∈ l then g p else none := by
  induction l with
  | nil => simp [findFolder]
  | cons q qs ih =>
    rw [List.filterMap_cons]
    cases hg : g q with
    | none =>
      simp only [Option.map_none]
      rw [ih]
      by_cases hp : p = q
      · subst hp; simp [hg]
      · simp [hp]
    | some n =>
      simp only [Option.map_some]
      have hcons : findFolder ((q, n) :: qs.filterMap (fun q => (g q).map (fun n => (q, n)))) p =
          if q = p then some n else findFolder (qs.filterMap (fun q => (g q).map (fun n => (q, n)))) p := by
        unfold findFolder
        rw [List.find?_cons]
        by_cases hqp : q = p
        · subst hqp; simp
        · simp [hqp, beq_false_of_ne hqp]
      rw [hcons, ih]
      by_cases hqp : q = p
      · subst hqp; simp [hg]
      · simp [hqp, Ne.symm hqp]

theorem findFolder_foldersIn (t : Table) (p : Path) :
    findFolder (foldersIn t) p = ((find t p).filter (keepDir p)).map (·.ino) := by
  rw [foldersIn_eq]
  have h : (dedup (keys t)).filterMap (fun q => ((find t q).filter (keepDir q)).map (fun m => (q, m.ino))) =
      (dedup (keys t)).filterMap (fun q => (((find t q).filter (keepDir q)).map (·.ino)).map (fun n => (q, n))) := by
    congr 1; funext q; cases (find t q).filter (keepDir q) <;> rfl
  rw [h, findFolder_tagged]
  split <;> rename_i hp
  · rfl
  · rw [mem_dedup, ← find_none_iff] at hp
    simp [hp]

theorem mem_foldersIn_wanted {t : Table} {f : Path × Nat} (h : f ∈ foldersIn t) : wanted f.1 = true := by
  rw [foldersIn_eq, List.mem_filterMap] at h
  obtain ⟨p, _, hp⟩ := h
  rw [Option.map_eq_some_iff] at hp
  obtain ⟨m, hm, rfl⟩ := hp
  have hk := (Option.filter_eq_some_iff.1 hm).2
  exact (Bool.and_eq_true_iff.1 hk).1

theorem find_folderMap (fs : List (Path × Nat)) (p : Path) :
    find (fs.map (fun f => (f.1, folderStat f.2))) p = (findFolder fs p).map folderStat := by
  induction fs with
  | nil => simp [find, findFolder]
  | cons f fs ih =>
    rw [List.map_cons, find_cons]
    have hcons : findFolder (f :: fs) p = if f.1 = p then some f.2 else findFolder fs p := by
      unfold findFolder
      rw [List.find?_cons]
      by_cases h : f.1 = p
      · subst h; simp
      · simp [h, beq_false_of_ne h]
    rw [hcons]
    by_cases h : f.1 = p
    · subst h; simp
    · simp [h, ih]

theorem find_saved_of_wf {i : Index}
    (hfiles : ∀ e ∈ i.table, keepFile e.1 e.2 = true)
    (hfw : ∀ f ∈ i.folders, wanted f.1 = true)
    (hdisj : ∀ p, (find i.table p).isSome → (i.folderInoAt p).isSome → False) (p : Path) :
    (find i.saved p).filter (keepFile p) = find i.table p ∧
    ((find i.saved p).filter (keepDir p)).map (·.ino) = i.folderInoAt p := by
  unfold Index.saved
  rw [find_append, find_folderMap]
  cases ht : find i.table p with
  | none =>
    simp only [Option.none_or]
    cases hf : findFolder i.folders p with
    | none =>
      exact ⟨rfl, by simp [Index.folderInoAt]; exact hf.symm⟩
    | some n =>
      have hkf : keepFile p (folderStat n) = false := by simp [keepFile, folderStat]
      have hkd : keepDir p (folderStat n) = wanted p := by simp [keepDir, folderStat]
      constructor
      · simp [Option.filter, hkf]
      · unfold Index.folderInoAt
        unfold findFolder at hf
        rw [Option.map_eq_some_iff] at hf
        obtain ⟨f, hf1, hf2⟩ := hf
        have hfp : f.1 = p := by
          have := List.find?_some hf1
          simpa using this
        have hfm : f ∈ i.folders := List.mem_of_find?_eq_some hf1
        have hw : wanted p = true := hfp ▸ hfw f hfm
        simp [hf1, hf2, Option.filter_some, keepDir, hw, folderStat]
  | some m =>
    have hkf : keepFile p m = true := hfiles (p, m) (find_some_mem ht)
    have hkd : keepDir p m = false := by
      have hm := (Bool.and_eq_true_iff.1 hkf).2
      simp only [decide_eq_true_eq] at hm
      simp [keepDir, hm]
    have hfn : i.folderInoAt p = none := by
      cases hf : i.folderInoAt p with
      | none => rfl
      | some n => exact absurd (by simp [hf]) (hdisj p (by simp [ht]))
    simp [Option.some_or, Option.filter_some, hkf, hkd, hfn]

theorem find_arrivals (rs : List Report) (p : Path) :
    find (arrivals rs) p =
      rs.findSome? (fun r => if AnthologyWatch.postSubject r.event = some p then r.stat else none) := by
  induction rs with
  | nil => simp [arrivals, find]
  | cons r rs ih =>
    have hcons : arrivals (r :: rs) =
        match (AnthologyWatch.postSubject r.event).bind (fun p => r.stat.map (fun m => (p, m))) with
        | none => arrivals rs
        | some e => e :: arrivals rs := by
      unfold arrivals; rw [List.filterMap_cons]
      cases (AnthologyWatch.postSubject r.event).bind (fun p => r.stat.map (fun m => (p, m))) <;> rfl
    rw [hcons, List.findSome?_cons]
    cases hp : AnthologyWatch.postSubject r.event with
    | none => simp [ih]
    | some q =>
      cases hs : r.stat with
      | none => simp [ih]
      | some m =>
        simp only [Option.bind_some, Option.map_some]
        rw [find_cons, ih]
        by_cases hqp : q = p
        · subst hqp; simp
        · simp [hqp]

theorem find_follow_correct (t : Table) (rs : List Report) (view : Disk) (p : Path) :
    find (follow correct t rs view) p = (toldBy rs p).elim (find t p) id := by
  unfold follow toldBy
  simp only [correct, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.not_false]
  rw [filter_all, find_append, find_arrivals, find_filter_key (g := fun q => !leaves rs q)]
  cases ha : rs.findSome? (fun r => if AnthologyWatch.postSubject r.event = some p then r.stat else none) with
  | some m => simp
  | none =>
    simp only [Option.none_or]
    unfold leaves
    cases hl : rs.any (fun r => match r.event with
        | .removed q _ => q == p
        | .renamed q _ _ _ => q == p
        | _ => false) <;> simp

theorem prune_correct (env : Env) (u : List Path) (view : Disk) (t : Table) :
    prune correct env u view t = t := by
  unfold prune
  simp only [correct, Bool.false_and, Bool.not_false, Bool.and_self]
  exact filter_all t

theorem filesWith_correct (t : Table) : filesWith correct t = files t := rfl

theorem nextEntries_find_correct {i : Index}
    (hfiles : ∀ e ∈ i.table, keepFile e.1 e.2 = true)
    (hfw : ∀ f ∈ i.folders, wanted f.1 = true)
    (hdisj : ∀ p, (find i.table p).isSome → (i.folderInoAt p).isSome → False)
    (s : Step) (p : Path) :
    find (files (nextEntries correct i s)) p =
      (told s.msg p).elim (find i.table p) (·.filter (keepFile p)) ∧
    findFolder (foldersIn (nextEntries correct i s)) p =
      (told s.msg p).elim (i.folderInoAt p) (fun m => (m.filter (keepDir p)).map (·.ino)) := by
  have hs := find_saved_of_wf hfiles hfw hdisj p
  rw [find_files, findFolder_foldersIn]
  rcases s with ⟨msg, view, now⟩
  cases msg with
  | startup t u =>
    simp [nextEntries, correct, told]
  | batch rs rescanned u listed =>
    simp only [nextEntries, told]
    rw [find_follow_correct]
    cases ht : toldBy rs p with
    | none => simpa using hs
    | some o => simp
  | own rs w =>
    simp only [nextEntries, told]
    have hor : ownReports correct rs w = rs := by
      cases w <;> simp [ownReports, correct]
    rw [hor, find_follow_correct]
    cases ht : toldBy rs p with
    | none => simpa using hs
    | some o => simp
  | tick =>
    simpa [nextEntries, told] using hs
  | rootLost =>
    simpa [nextEntries, told] using hs

theorem coveredBy_eq_covers (env : Env) (rs : List Report) (rescanned u listed : List Path) (x : Path) :
    (u.contains x || coveredBy correct env rs rescanned listed x) =
      covers env rs rescanned u listed x := by
  unfold coveredBy covers under subjects
  simp only [correct, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  have hsub : (rs.flatMap (fun r => [AnthologyWatch.preSubject r.event, AnthologyWatch.postSubject r.event].filterMap id)).any
      (fun q => (env.foldPath q).isPrefixOf (env.foldPath x)) =
      rs.any (fun r => [AnthologyWatch.preSubject r.event, AnthologyWatch.postSubject r.event].any
        (fun q => q.any (fun q => (env.foldPath q).isPrefixOf (env.foldPath x)))) := by
    rw [List.any_flatMap]
    congr 1
    funext r
    cases AnthologyWatch.preSubject r.event <;> cases AnthologyWatch.postSubject r.event <;> simp
  rw [hsub]
  cases u.contains x <;> cases rescanned.any (fun r => (env.foldPath r).isPrefixOf (env.foldPath x)) <;>
    cases listed.any (fun l => (env.foldPath l).isPrefixOf (env.foldPath x)) <;> simp

theorem nextUnreadable_correct (env : Env) (i : Index) (msg : Msg) :
    nextUnreadable correct env i msg =
      match msg with
      | .startup _ u => u
      | .batch rs rescanned u listed =>
        i.unreadable.filter (fun x => !covers env rs rescanned u listed x) ++ u
      | _ => i.unreadable := by
  cases msg with
  | startup t u => rfl
  | batch rs rescanned u listed =>
    have h : nextUnreadable correct env i (.batch rs rescanned u listed) =
        i.unreadable.filter (fun x => !(u.contains x || coveredBy correct env rs rescanned listed x)) ++
          u.filter (fun _ => true) := by
      simp [nextUnreadable, correct]
    rw [h, filter_all]
    congr 1
    apply List.filter_congr
    intro x _
    rw [coveredBy_eq_covers]
  | own rs w => rfl
  | tick => rfl
  | rootLost => rfl

theorem files_folders_disjoint (t : Table) (p : Path) :
    (find (files t) p).isSome → (findFolder (foldersIn t) p).isSome → False := by
  rw [find_files, findFolder_foldersIn]
  cases find t p with
  | none => simp
  | some m =>
    simp only [Option.filter_some, Option.isSome_map]
    by_cases h : m.kind = .file
    · simp [keepDir, h]
    · simp [keepFile, h]

end AnthologyIndex
