import StrataAgenda.IndexCore

namespace StrataAgenda

open Strata

theorem locNe_symm {a b : Task} (h : LocNe a b) : LocNe b a := fun e => h e.symm

theorem fileWF_facts {f : Nat} {ts : List Task} (h : fileWF f ts = true) :
    (∀ x ∈ ts, x.loc.path = f) ∧ ts.Pairwise LocNe := by
  unfold fileWF at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact ⟨h.1, pairwise_loc_of_nodupLocs h.2⟩

theorem pairwise_split_paths {S ts : List Task} {f : Nat} (hS : S.Pairwise LocNe)
    (hts : ts.Pairwise LocNe) (hp : ∀ x ∈ ts, x.loc.path = f) :
    (S.filter (fun x => x.loc.path != f) ++ ts).Pairwise LocNe := by
  rw [List.pairwise_append]
  refine ⟨hS.filter _, hts, fun a ha b hb e => ?_⟩
  have h1 := (List.mem_filter.mp ha).2
  rw [e, hp b hb] at h1
  simp at h1

theorem perm_of_sub_nodup {L S : List Task} (hL : L.Nodup) (hS : S.Nodup) (hsub : ∀ x ∈ L, x ∈ S) :
    S.Perm (L ++ S.filter (fun x => !L.contains x)) := by
  refine (List.perm_ext_iff_of_nodup hS ?_).mpr ?_
  · rw [List.nodup_append]
    refine ⟨hL, hS.filter _, fun a ha b hb e => ?_⟩
    subst e
    simp [List.mem_filter, ha] at hb
  · intro x
    constructor
    · intro hx
      by_cases h : x ∈ L
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx, by simpa using h⟩)
    · intro hx
      rcases List.mem_append.mp hx with h | h
      · exact hsub x h
      · exact (List.mem_filter.mp h).1

theorem applyFile_spec {i : Index} {f : Nat} {new : List Task} (h : Core i i.store)
    (hl : i.store.Pairwise LocNe) (hw : fileWF f new = true) :
    Core (i.applyFile Cfg0 f new) (i.applyFile Cfg0 f new).store ∧
      (i.applyFile Cfg0 f new).store.Pairwise LocNe ∧
      (i.applyFile Cfg0 f new).store = i.store.filter (fun x => x.loc.path != f) ++ new ∧
      (i.applyFile Cfg0 f new).today = i.today ∧
      (i.applyFile Cfg0 f new).pending = i.pending.filter (fun p => p.row.loc.path != f) ∧
      (i.applyFile Cfg0 f new).nextId = i.nextId := by
  obtain ⟨hpath, hnew⟩ := fileWF_facts hw
  let S := i.store
  let old := S.filter (fun x => x.loc.path == f)
  let removed := old.filter (fun x => !new.contains x)
  let kept := old.filter (fun x => new.contains x)
  let added := new.filter (fun x => !old.contains x)
  let others := S.filter (fun x => x.loc.path != f)
  have pa : (old ++ others).Perm S := List.filter_append_perm _ S
  have pb : (removed ++ kept).Perm old := by
    have := List.filter_append_perm (fun x => !new.contains x) old
    simpa only [Bool.not_not] using this
  have h1 : (removed ++ (others ++ kept)).Perm S := by
    have c1 : (removed ++ (others ++ kept)).Perm (removed ++ kept ++ others) := by
      rw [List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    have c3 : ((removed ++ kept) ++ others).Perm (old ++ others) := List.Perm.append_right _ pb
    exact (c1.trans c3).trans pa
  have hp1 : (removed ++ (others ++ kept)).Pairwise LocNe :=
    (h1.pairwise_iff (fun e => locNe_symm e)).mpr hl
  have hc1 := core_removeAll removed (others ++ kept) (core_perm h h1.symm) hp1
  have hR : (others ++ kept).Pairwise LocNe := (List.pairwise_append.mp hp1).2.1
  have hSnd : S.Nodup := nodup_of_locs hl
  have hNnd : new.Nodup := nodup_of_locs hnew
  have hadd : (added ++ (others ++ kept)).Pairwise LocNe := by
    rw [List.pairwise_append]
    refine ⟨hnew.filter _, hR, fun a ha b hb => ?_⟩
    have ha' := List.mem_filter.mp ha
    rcases List.mem_append.mp hb with hb | hb
    · intro e
      have h2 := (List.mem_filter.mp hb).2
      rw [← e, hpath a ha'.1] at h2
      simp at h2
    · have hb' := List.mem_filter.mp hb
      have hbn : b ∈ new := by simpa using hb'.2
      have hne : a ≠ b := fun e => by
        subst e
        simp [hb'.1] at ha'
      exact loc_ne_of_mem hnew ha'.1 hbn hne
  have hc2 := core_addAll added hc1 hadd
  have hk : (new.filter (fun x => old.contains x)).Perm kept := by
    refine (List.perm_ext_iff_of_nodup (hNnd.filter _) ((hSnd.filter _).filter _)).mpr ?_
    intro x
    simp only [List.mem_filter, List.contains_iff_mem, old]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1⟩
  have hnp : (new.filter (fun x => old.contains x) ++ added).Perm new :=
    List.filter_append_perm _ new
  have hfin : (added.reverse ++ (others ++ kept)).Perm (others ++ new) := by
    have p1 : (added.reverse ++ (others ++ kept)).Perm (added ++ (others ++ kept)) :=
      List.Perm.append_right _ (List.reverse_perm _)
    have p2 : (added ++ (others ++ kept)).Perm ((others ++ kept) ++ added) := List.perm_append_comm
    have p4 : (others ++ (kept ++ added)).Perm (others ++ new) :=
      List.Perm.append_left _ ((List.Perm.append_right _ hk.symm).trans hnp)
    rw [List.append_assoc] at p2
    exact (p1.trans p2).trans p4
  have r1 := removeAll_rest removed i
  have r2 := addAll_rest added (removed.foldl Index.removeTask i)
  have hstore : (added.foldl (Index.addTask Cfg0) (removed.foldl Index.removeTask i)).store = S := by
    rw [r2.2.1, r1.2.1]
  have hj : i.applyFile Cfg0 f new =
      { added.foldl (Index.addTask Cfg0) (removed.foldl Index.removeTask i) with
        store := (added.foldl (Index.addTask Cfg0) (removed.foldl Index.removeTask i)).store.filter
          (fun x => x.loc.path != f) ++ new
        pending := (added.foldl (Index.addTask Cfg0) (removed.foldl Index.removeTask i)).pending.filter
          (fun p => p.row.loc.path != f) } := rfl
  rw [hj, hstore]
  refine ⟨core_store_pending (core_perm hc2 hfin) _ _, pairwise_split_paths hl hnew hpath, rfl, ?_, ?_,
    ?_⟩
  · exact r2.1.trans r1.1
  · rw [r2.2.2.1, r1.2.2.1]
  · exact r2.2.2.2.trans r1.2.2.2

theorem secR_unplaceAll (l : List Task) {i : Index} {R : List Task} (h : SecR i (l ++ R))
    (hl : (l ++ R).Pairwise LocNe) : SecR (l.foldl Index.unplaceSection i) R := by
  induction l generalizing i with
  | nil => simpa using h
  | cons t l ih =>
    simp only [List.foldl_cons]
    have hl' : (t :: (l ++ R)).Pairwise LocNe := hl
    exact ih (secR_unplace h (pairwise_cons_locs hl')) (List.pairwise_cons.mp hl').2

theorem secR_placeAll (l : List Task) {i : Index} {S : List Task} (h : SecR i S)
    (hl : (l ++ S).Pairwise LocNe) : SecR (l.foldl (Index.placeSection Cfg0) i) (l.reverse ++ S) := by
  induction l generalizing i S with
  | nil => simpa using h
  | cons t l ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append]
    have hl' : (t :: (l ++ S)).Pairwise LocNe := hl
    have hfresh : ∀ y ∈ S, y.loc ≠ t.loc := fun y hy =>
      pairwise_cons_locs hl' y (List.mem_append_right _ hy)
    have hperm : (l ++ t :: S).Perm (t :: (l ++ S)) := List.perm_middle
    exact ih (secR_place h hfresh) ((hperm.pairwise_iff (fun e => locNe_symm e)).mpr hl')

theorem unplaceAll_rest (l : List Task) (i : Index) :
    (l.foldl Index.unplaceSection i).today = i.today ∧
      (l.foldl Index.unplaceSection i).dueAux = i.dueAux ∧
      (l.foldl Index.unplaceSection i).store = i.store ∧
      (l.foldl Index.unplaceSection i).pending = i.pending ∧
      (l.foldl Index.unplaceSection i).nextId = i.nextId := by
  induction l generalizing i with
  | nil => simp
  | cons t l ih =>
    simp only [List.foldl_cons]
    have := ih (i.unplaceSection t)
    have h2 := unplace_rest i t
    exact ⟨this.1.trans h2.1, this.2.1.trans h2.2.1, this.2.2.1.trans h2.2.2.1,
      this.2.2.2.1.trans h2.2.2.2.1, this.2.2.2.2.trans h2.2.2.2.2⟩

theorem placeAll_rest (l : List Task) (i : Index) :
    (l.foldl (Index.placeSection Cfg0) i).today = i.today ∧
      (l.foldl (Index.placeSection Cfg0) i).dueAux = i.dueAux ∧
      (l.foldl (Index.placeSection Cfg0) i).store = i.store ∧
      (l.foldl (Index.placeSection Cfg0) i).pending = i.pending ∧
      (l.foldl (Index.placeSection Cfg0) i).nextId = i.nextId := by
  induction l generalizing i with
  | nil => simp
  | cons t l ih =>
    simp only [List.foldl_cons]
    have := ih (i.placeSection Cfg0 t)
    have h2 := place_rest i t
    exact ⟨this.1.trans h2.1, this.2.1.trans h2.2.1, this.2.2.1.trans h2.2.2.1,
      this.2.2.2.1.trans h2.2.2.2.1, this.2.2.2.2.trans h2.2.2.2.2⟩

theorem secR_retoday {i : Index} {R : List Task} (h : SecR i R) (d : Date)
    (hc : ∀ x ∈ R, classify i.today x = classify d x) : SecR { i with today := d } R := by
  refine ⟨fun s p x => ?_, h.sorted, fun s => ?_⟩
  · show x ∈ i.slot s p ↔ x ∈ R ∧ InSlot d s p x
    rw [h.mem]
    constructor
    · rintro ⟨hx, hs⟩
      exact ⟨hx, by unfold InSlot at *; rw [← hc x hx]; exact hs⟩
    · rintro ⟨hx, hs⟩
      exact ⟨hx, by unfold InSlot at *; rw [hc x hx]; exact hs⟩
  · have e : R.filter (inSection i.today s) = R.filter (inSection d s) :=
      List.filter_congr (fun x hx => by simp only [inSection, hc x hx])
    show i.flags s = flaggedIn R d s
    rw [h.flags]
    unfold flaggedIn pick
    rw [e]

theorem classify_cross (a b : Date) (x : Task) (hne : classify a x ≠ classify b x)
    (hd : dueBetween (earlier a b) (later a b) x = false) :
    classify a x = some .today ∨ classify a x = some .upcoming := by
  obtain ⟨hle, e⟩ := earlier_later a b
  have hs : x.status = .open_ := by
    by_cases hs : x.status = .open_
    · exact hs
    · exact absurd (((classify_none_iff a x).mpr hs).trans ((classify_none_iff b x).mpr hs).symm) hne
  have hne' : classify (earlier a b) x ≠ classify (later a b) x := by
    rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact hne
    · exact fun h => hne h.symm
  rcases classify_ordered _ _ x hle hne' with h | ⟨p1, p2, r1, r2, hp⟩
  · rw [hd] at h
    cases h
  · have hpl : x.placement.isSome = true := by
      unfold placedBetween at hp
      cases h : x.placement <;> simp_all
    rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1] at p1 r1
      right
      rw [classify_open_eq a x hs]
      simp [p1, r1, hpl]
    · rw [e2] at p2 r2
      left
      rw [classify_open_eq a x hs]
      simp [p2, r2]

theorem dueHit_eq (lo hi : Date) (x : Task) : dueHit Cfg0 lo hi x = dueBetween lo hi x := by
  unfold dueHit dueBetween
  cases x.due <;> rfl

theorem placementHit_eq (lo hi : Date) (x : Task) : placementHit lo hi x = placedBetween lo hi x := by
  unfold placementHit placedBetween
  cases x.placement <;> rfl

theorem nodup_today_upcoming {i : Index} {S : List Task} (h : SecR i S) (hl : S.Pairwise LocNe) :
    (rankOrder.flatMap i.todaySet ++ i.upcoming).Nodup := by
  have hv := view_eq h hl
  have ht : rankOrder.flatMap i.todaySet = (agenda S i.today).today := congrArg Agenda.today hv
  have hu : i.upcoming = (agenda S i.today).upcoming := congrArg Agenda.upcoming hv
  have hn := nodupLocs_of_pairwise hl
  have hSn := nodup_of_locs hl
  rw [ht, hu, List.nodup_append]
  refine ⟨((agenda_perm hn i.today .today).nodup_iff).mpr (hSn.filter _),
    ((agenda_perm hn i.today .upcoming).nodup_iff).mpr (hSn.filter _), fun a ha b hb e => ?_⟩
  subst e
  have h1 := ((mem_agenda hn i.today .today a).mp ha).2
  have h2 := ((mem_agenda hn i.today .upcoming a).mp hb).2
  rw [h1] at h2
  cases h2

theorem locs_of_nodup_sub {L S : List Task} (hn : L.Nodup) (hsub : ∀ x ∈ L, x ∈ S)
    (hl : S.Pairwise LocNe) : L.Pairwise LocNe :=
  hn.imp_of_mem fun ha hb hab => loc_ne_of_mem hl (hsub _ ha) (hsub _ hb) hab

theorem movers_facts {i : Index} (h : Core i i.store) (hl : i.store.Pairwise LocNe) (d : Date) :
    (∀ x ∈ i.movers Cfg0 d, x ∈ i.store) ∧ (i.movers Cfg0 d).Pairwise LocNe ∧
      ∀ x ∈ i.store, classify i.today x ≠ classify d x → x ∈ i.movers Cfg0 d := by
  have hlo : (if before d i.today then d else i.today) = earlier i.today d := rfl
  have hhi : (if before d i.today then i.today else d) = later i.today d := rfl
  have hsubP : ∀ x ∈ rankOrder.flatMap i.todaySet ++ i.upcoming, x ∈ i.store := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hx
      exact ((h.sec.mem .today p x).mp hp).1
    · exact ((h.sec.mem .upcoming .high x).mp hx).1
  have hsubA : ∀ x ∈ i.dueAux, x ∈ i.store := fun x hx => ((h.aux.mem x).mp hx).1
  unfold Index.movers
  simp only [hlo, hhi]
  refine ⟨fun x hx => ?_, ?_, fun x hx hne => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hsubA x (List.mem_filter.mp hx).1
    · simp only [Cfg0, ite_true] at hx
      exact hsubP x (List.mem_filter.mp (List.mem_filter.mp hx).1).1
  · rw [List.pairwise_append]
    refine ⟨(pairwise_locs_of_sorted h.aux.sorted hsubA hl).filter _, ?_, ?_⟩
    · simp only [Cfg0, ite_true]
      exact ((locs_of_nodup_sub (nodup_today_upcoming h.sec hl) hsubP hl).filter _).filter _
    · intro a ha b hb
      simp only [Cfg0, ite_true] at hb
      have ha' := List.mem_filter.mp ha
      have hb' := List.mem_filter.mp hb
      have hb'' := List.mem_filter.mp hb'.1
      refine loc_ne_of_mem hl (hsubA a ha'.1) (hsubP b hb''.1) (fun e => ?_)
      subst e
      rw [ha'.2] at hb'
      simp at hb'
  · have hm := classify_moves i.today d x hne
    by_cases hd : dueBetween (earlier i.today d) (later i.today d) x = true
    · apply List.mem_append_left
      refine List.mem_filter.mpr ⟨(h.aux.mem x).mpr ⟨hx, ?_⟩, by rw [dueHit_eq]; exact hd⟩
      have ho : x.status = .open_ := by
        by_cases hs : x.status = .open_
        · exact hs
        · exact absurd (((classify_none_iff i.today x).mpr hs).trans
            ((classify_none_iff d x).mpr hs).symm) hne
      unfold hasAux
      unfold dueBetween at hd
      cases hdue : x.due <;> simp_all
    · have hd' : dueBetween (earlier i.today d) (later i.today d) x = false := by simpa using hd
      have hp : placedBetween (earlier i.today d) (later i.today d) x = true := by
        rcases hm with hm | hm
        · exact absurd hm hd
        · exact hm
      apply List.mem_append_right
      simp only [Cfg0, ite_true]
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨?_, by rw [placementHit_eq]; exact hp⟩,
        by rw [dueHit_eq, hd']; rfl⟩
      rcases classify_cross i.today d x hne hd' with hc | hc
      · apply List.mem_append_left
        exact List.mem_flatMap.mpr ⟨x.prio, mem_rankOrder _,
          (h.sec.mem .today x.prio x).mpr ⟨hx, hc, fun _ => rfl⟩⟩
      · apply List.mem_append_right
        exact (h.sec.mem .upcoming .high x).mpr ⟨hx, hc, fun e => by cases e⟩

theorem setToday_spec {i : Index} (h : Core i i.store) (hl : i.store.Pairwise LocNe) (d : Date) :
    Core (i.setToday Cfg0 d) (i.setToday Cfg0 d).store ∧ (i.setToday Cfg0 d).store = i.store ∧
      (i.setToday Cfg0 d).today = d ∧ (i.setToday Cfg0 d).pending = i.pending ∧
      (i.setToday Cfg0 d).nextId = i.nextId := by
  obtain ⟨m1, m2, m3⟩ := movers_facts h hl d
  generalize hms : i.movers Cfg0 d = ms at m1 m2 m3
  have hj : i.setToday Cfg0 d = ms.foldl (Index.placeSection Cfg0)
      { ms.foldl Index.unplaceSection i with today := d } := by
    unfold Index.setToday
    simp [hms]
  rw [hj]
  let R := i.store.filter (fun x => !ms.contains x)
  have hSn := nodup_of_locs hl
  have hp : i.store.Perm (ms ++ R) :=
    perm_of_sub_nodup (nodup_of_locs m2) hSn m1
  have hpl : (ms ++ R).Pairwise LocNe := (hp.pairwise_iff (fun e => locNe_symm e)).mp hl
  have u := unplaceAll_rest ms i
  have s1 := secR_unplaceAll ms (secR_perm h.sec hp) hpl
  have hR : ∀ x ∈ R, classify (ms.foldl Index.unplaceSection i).today x = classify d x := by
    intro x hx
    rw [u.1]
    have hx' := List.mem_filter.mp hx
    by_cases hne : classify i.today x = classify d x
    · exact hne
    · have := m3 x hx'.1 hne
      simp [this] at hx'
  have s2 := secR_retoday s1 d hR
  have hRl : (ms ++ R).Pairwise LocNe := hpl
  have s3 := secR_placeAll ms s2 hRl
  have pl := placeAll_rest ms { ms.foldl Index.unplaceSection i with today := d }
  have hperm : (ms.reverse ++ R).Perm i.store :=
    (List.Perm.append_right _ (List.reverse_perm _)).trans hp.symm
  refine ⟨⟨secR_perm s3 (by rw [pl.2.2.1]; exact hperm.trans (by rw [u.2.2.1])), ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [pl.2.2.1]
    show AuxR _ (ms.foldl Index.unplaceSection i).store
    rw [u.2.2.1]
    refine ⟨fun x => ?_, ?_⟩
    · rw [pl.2.1]
      show x ∈ (ms.foldl Index.unplaceSection i).dueAux ↔ _
      rw [u.2.1]
      exact h.aux.mem x
    · rw [pl.2.1]
      show (ms.foldl Index.unplaceSection i).dueAux.Pairwise _
      rw [u.2.1]
      exact h.aux.sorted
  · rw [pl.2.2.1]
    exact u.2.2.1
  · exact pl.1
  · rw [pl.2.2.2.1]
    exact u.2.2.2.1
  · rw [pl.2.2.2.2]
    exact u.2.2.2.2

theorem replaceRow_spec {i : Index} (h : Core i i.store) (hl : i.store.Pairwise LocNe)
    {old new : Task} (ho : old ∈ i.store) (hloc : new.loc = old.loc) :
    Core (i.replaceRow Cfg0 old new) (i.replaceRow Cfg0 old new).store ∧
      (i.replaceRow Cfg0 old new).store.Pairwise LocNe ∧
      (i.replaceRow Cfg0 old new).store = replaceLoc i.store new ∧
      (i.replaceRow Cfg0 old new).today = i.today ∧
      (i.replaceRow Cfg0 old new).pending = i.pending ∧
      (i.replaceRow Cfg0 old new).nextId = i.nextId := by
  let R := i.store.filter (fun x => !(x.loc == old.loc))
  have hSn := nodup_of_locs hl
  have hsing : (i.store.filter (fun x => x.loc == old.loc)).Perm [old] := by
    refine (List.perm_ext_iff_of_nodup (hSn.filter _) (List.pairwise_singleton (· ≠ ·) old)).mpr ?_
    intro x
    simp only [List.mem_filter, beq_iff_eq, List.mem_singleton]
    constructor
    · rintro ⟨hx, e⟩
      exact eq_of_loc hl hx ho e
    · rintro rfl
      exact ⟨ho, rfl⟩
  have hp : i.store.Perm (old :: R) :=
    ((List.filter_append_perm (fun x => x.loc == old.loc) i.store).symm).trans
      (List.Perm.append_right _ hsing)
  have hpl : (old :: R).Pairwise LocNe := (hp.pairwise_iff (fun e => locNe_symm e)).mp hl
  have hfresh := pairwise_cons_locs hpl
  have c1 := core_remove (core_perm h hp) hfresh
  have hfresh' : ∀ y ∈ R, y.loc ≠ new.loc := by rw [hloc]; exact hfresh
  have c2 := core_add c1 hfresh'
  have r1 := remove_rest i old
  have r2 := add_rest (i.removeTask old) new
  have hrep : (replaceLoc i.store new).Perm (new :: R) := by
    have hm := hp.map (fun x => if x.loc = new.loc then new else x)
    have e1 : (if old.loc = new.loc then new else old) = new := by simp [hloc]
    have e2 : R.map (fun x => if x.loc = new.loc then new else x) = R :=
      (List.map_congr_left (fun y hy => by simp [hloc, hfresh y hy])).trans (List.map_id R)
    rw [List.map_cons, e1, e2] at hm
    exact hm
  have hj : i.replaceRow Cfg0 old new =
      { (i.removeTask old).addTask Cfg0 new with
        store := replaceLoc ((i.removeTask old).addTask Cfg0 new).store new } := rfl
  rw [hj, r2.2.1, r1.2.1]
  refine ⟨core_store (core_perm c2 hrep.symm) _, ?_, rfl, r2.1.trans r1.1, r2.2.2.1.trans r1.2.2.1,
    r2.2.2.2.trans r1.2.2.2⟩
  exact (hrep.pairwise_iff (fun e => locNe_symm e)).mpr (List.Pairwise.cons (fun y hy e => hfresh' y hy e.symm) (List.pairwise_cons.mp hpl).2)

end StrataAgenda
