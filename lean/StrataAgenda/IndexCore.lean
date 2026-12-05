import StrataAgenda.Pure

namespace StrataAgenda

open Strata

abbrev Cfg0 : Config := {}

def LocNe (a b : Task) : Prop := a.loc ≠ b.loc

def Index.slot (i : Index) : Section → Priority → List Task
  | .overdue, _ => i.overdue
  | .today, p => i.todaySet p
  | .upcoming, _ => i.upcoming
  | .inbox, _ => i.inbox

def Index.flags (i : Index) : Section → Nat
  | .overdue => i.overdueFlagged
  | .today => i.todayFlagged
  | .upcoming => i.upcomingFlagged
  | .inbox => i.inboxFlagged

def slotKey : Section → Task → List Int
  | .overdue => overdueKey
  | .today => todayRankKey
  | .upcoming => upcomingKey
  | .inbox => inboxKey

theorem slotKey_loc (s : Section) : LocSuffix (slotKey s) := by
  cases s
  · exact overdueKey_loc
  · exact todayRankKey_loc
  · exact upcomingKey_loc
  · exact inboxKey_loc

def InSlot (today : Date) (s : Section) (p : Priority) (x : Task) : Prop :=
  classify today x = some s ∧ (s = .today → x.prio = p)

instance (today : Date) (s : Section) (p : Priority) (x : Task) : Decidable (InSlot today s p x) := by
  unfold InSlot
  infer_instance

structure SecR (i : Index) (S : List Task) : Prop where
  mem : ∀ s p x, x ∈ i.slot s p ↔ x ∈ S ∧ InSlot i.today s p x
  sorted : ∀ s p, (i.slot s p).Pairwise (KeyLt (slotKey s))
  flags : ∀ s, i.flags s = flaggedIn S i.today s

structure AuxR (i : Index) (S : List Task) : Prop where
  mem : ∀ x, x ∈ i.dueAux ↔ x ∈ S ∧ hasAux x = true
  sorted : i.dueAux.Pairwise (KeyLt dueAuxKey)

structure Core (i : Index) (S : List Task) : Prop where
  sec : SecR i S
  aux : AuxR i S

theorem secR_dueAux {i : Index} {S : List Task} (h : SecR i S) (x : List Task) :
    SecR { i with dueAux := x } S :=
  ⟨h.mem, h.sorted, h.flags⟩

theorem core_store {i : Index} {S : List Task} (h : Core i S) (st : List Task) :
    Core { i with store := st } S :=
  ⟨⟨h.sec.mem, h.sec.sorted, h.sec.flags⟩, ⟨h.aux.mem, h.aux.sorted⟩⟩

theorem core_pending {i : Index} {S : List Task} (h : Core i S) (pd : List PendingRow) (n : Nat) :
    Core { i with pending := pd, nextId := n } S :=
  ⟨⟨h.sec.mem, h.sec.sorted, h.sec.flags⟩, ⟨h.aux.mem, h.aux.sorted⟩⟩

theorem core_store_pending {i : Index} {S : List Task} (h : Core i S) (st : List Task)
    (pd : List PendingRow) : Core { i with store := st, pending := pd } S :=
  ⟨⟨h.sec.mem, h.sec.sorted, h.sec.flags⟩, ⟨h.aux.mem, h.aux.sorted⟩⟩

theorem cfg0_upcomingKey : Cfg0.upcomingKey = upcomingKey := rfl

theorem place_slot (i : Index) (t : Task) (s : Section) (p : Priority) :
    (i.placeSection Cfg0 t).slot s p =
      if InSlot i.today s p t then insertBy (slotKey s) t (i.slot s p) else i.slot s p := by
  unfold InSlot Index.placeSection
  split <;> rename_i hc <;> simp only [hc] <;> cases s <;> cases p <;> cases t.prio <;>
    simp [Index.slot, Index.setTodaySet, Index.todaySet, slotKey, cfg0_upcomingKey]

theorem place_flags (i : Index) (t : Task) (s : Section) :
    (i.placeSection Cfg0 t).flags s =
      i.flags s + (if classify i.today t = some s then flagCount t else 0) := by
  unfold Index.placeSection
  split <;> rename_i hc <;> simp only [hc] <;> cases s <;> cases t.prio <;>
    simp [Index.flags, Index.setTodaySet]

theorem place_rest (i : Index) (t : Task) :
    (i.placeSection Cfg0 t).today = i.today ∧ (i.placeSection Cfg0 t).dueAux = i.dueAux ∧
      (i.placeSection Cfg0 t).store = i.store ∧ (i.placeSection Cfg0 t).pending = i.pending ∧
      (i.placeSection Cfg0 t).nextId = i.nextId := by
  unfold Index.placeSection
  split <;> (try cases t.prio) <;> simp [Index.setTodaySet]

theorem unplace_slot (i : Index) (t : Task) (s : Section) (p : Priority) :
    (i.unplaceSection t).slot s p =
      if InSlot i.today s p t then eraseLoc t.loc (i.slot s p) else i.slot s p := by
  unfold InSlot Index.unplaceSection
  split <;> rename_i hc <;> simp only [hc] <;> cases s <;> cases p <;> cases t.prio <;>
    simp [Index.slot, Index.setTodaySet, Index.todaySet]

theorem unplace_flags (i : Index) (t : Task) (s : Section) :
    (i.unplaceSection t).flags s =
      i.flags s - (if classify i.today t = some s then flagCount t else 0) := by
  unfold Index.unplaceSection
  split <;> rename_i hc <;> simp only [hc] <;> cases s <;> cases t.prio <;>
    simp [Index.flags, Index.setTodaySet]

theorem unplace_rest (i : Index) (t : Task) :
    (i.unplaceSection t).today = i.today ∧ (i.unplaceSection t).dueAux = i.dueAux ∧
      (i.unplaceSection t).store = i.store ∧ (i.unplaceSection t).pending = i.pending ∧
      (i.unplaceSection t).nextId = i.nextId := by
  unfold Index.unplaceSection
  split <;> (try cases t.prio) <;> simp [Index.setTodaySet]

theorem flaggedIn_cons (t : Task) (S : List Task) (today : Date) (s : Section) :
    flaggedIn (t :: S) today s =
      flaggedIn S today s + (if classify today t = some s then flagCount t else 0) := by
  unfold flaggedIn pick flagCount
  by_cases h1 : classify today t = some s <;> by_cases h2 : t.flagged = true <;>
    simp [inSection, h1, h2]

theorem flaggedIn_perm {S S' : List Task} (hp : S.Perm S') (today : Date) (s : Section) :
    flaggedIn S today s = flaggedIn S' today s :=
  ((hp.filter _).filter _).length_eq

theorem secR_perm {i : Index} {S S' : List Task} (h : SecR i S) (hp : S.Perm S') : SecR i S' :=
  ⟨fun s p x => by rw [h.mem, hp.mem_iff], h.sorted,
    fun s => by rw [h.flags, flaggedIn_perm hp]⟩

theorem auxR_perm {i : Index} {S S' : List Task} (h : AuxR i S) (hp : S.Perm S') : AuxR i S' :=
  ⟨fun x => by rw [h.mem, hp.mem_iff], h.sorted⟩

theorem core_perm {i : Index} {S S' : List Task} (h : Core i S) (hp : S.Perm S') : Core i S' :=
  ⟨secR_perm h.sec hp, auxR_perm h.aux hp⟩

theorem secR_place {i : Index} {S : List Task} {t : Task} (h : SecR i S)
    (hf : ∀ y ∈ S, y.loc ≠ t.loc) : SecR (i.placeSection Cfg0 t) (t :: S) := by
  have ht := (place_rest i t).1
  constructor
  · intro s p x
    rw [place_slot, ht]
    split
    · rename_i hc
      have hk : ∀ y ∈ i.slot s p, slotKey s y ≠ slotKey s t := fun y hy e =>
        hf y ((h.mem s p y).mp hy).1 (slotKey_loc s y t e)
      rw [mem_insertBy hk, h.mem]
      constructor
      · rintro (rfl | ⟨hx, hs⟩)
        · exact ⟨List.mem_cons_self, hc⟩
        · exact ⟨List.mem_cons_of_mem _ hx, hs⟩
      · rintro ⟨hx, hs⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hs⟩
    · rename_i hc
      rw [h.mem]
      constructor
      · rintro ⟨hx, hs⟩
        exact ⟨List.mem_cons_of_mem _ hx, hs⟩
      · rintro ⟨hx, hs⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd hs hc
        · exact ⟨hx, hs⟩
  · intro s p
    rw [place_slot]
    split
    · exact insertBy_sorted t (h.sorted s p)
    · exact h.sorted s p
  · intro s
    rw [place_flags, ht, h.flags, flaggedIn_cons]

theorem secR_unplace {i : Index} {S : List Task} {t : Task} (h : SecR i (t :: S))
    (hf : ∀ y ∈ S, y.loc ≠ t.loc) : SecR (i.unplaceSection t) S := by
  have ht := (unplace_rest i t).1
  constructor
  · intro s p x
    rw [unplace_slot, ht]
    split
    · rw [mem_eraseLoc, h.mem]
      constructor
      · rintro ⟨⟨hx, hs⟩, hl⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd rfl hl
        · exact ⟨hx, hs⟩
      · rintro ⟨hx, hs⟩
        exact ⟨⟨List.mem_cons_of_mem _ hx, hs⟩, hf x hx⟩
    · rename_i hc
      rw [h.mem]
      constructor
      · rintro ⟨hx, hs⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd hs hc
        · exact ⟨hx, hs⟩
      · rintro ⟨hx, hs⟩
        exact ⟨List.mem_cons_of_mem _ hx, hs⟩
  · intro s p
    rw [unplace_slot]
    split
    · exact eraseLoc_sorted _ (h.sorted s p)
    · exact h.sorted s p
  · intro s
    rw [unplace_flags, ht, h.flags, flaggedIn_cons]
    exact Nat.add_sub_cancel _ _

theorem core_add {i : Index} {S : List Task} {t : Task} (h : Core i S)
    (hf : ∀ y ∈ S, y.loc ≠ t.loc) : Core (i.addTask Cfg0 t) (t :: S) := by
  have hs := secR_place h.sec hf
  have hr := place_rest i t
  unfold Index.addTask
  split
  · rename_i ha
    refine ⟨secR_dueAux hs _, ?_, ?_⟩
    · intro x
      have hk : ∀ y ∈ (i.placeSection Cfg0 t).dueAux, dueAuxKey y ≠ dueAuxKey t := fun y hy e => by
        rw [hr.2.1] at hy
        exact hf y ((h.aux.mem y).mp hy).1 (dueAuxKey_loc y t e)
      show x ∈ insertBy dueAuxKey t (i.placeSection Cfg0 t).dueAux ↔ _
      rw [mem_insertBy hk, hr.2.1, h.aux.mem]
      constructor
      · rintro (rfl | ⟨hx, hx'⟩)
        · exact ⟨List.mem_cons_self, ha⟩
        · exact ⟨List.mem_cons_of_mem _ hx, hx'⟩
      · rintro ⟨hx, hx'⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hx'⟩
    · show (insertBy dueAuxKey t (i.placeSection Cfg0 t).dueAux).Pairwise _
      rw [hr.2.1]
      exact insertBy_sorted t h.aux.sorted
  · rename_i ha
    refine ⟨hs, ?_, ?_⟩
    · intro x
      rw [hr.2.1, h.aux.mem]
      constructor
      · rintro ⟨hx, hx'⟩
        exact ⟨List.mem_cons_of_mem _ hx, hx'⟩
      · rintro ⟨hx, hx'⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd hx' ha
        · exact ⟨hx, hx'⟩
    · rw [hr.2.1]
      exact h.aux.sorted

theorem core_remove {i : Index} {S : List Task} {t : Task} (h : Core i (t :: S))
    (hf : ∀ y ∈ S, y.loc ≠ t.loc) : Core (i.removeTask t) S := by
  have hs := secR_unplace h.sec hf
  have hr := unplace_rest i t
  unfold Index.removeTask
  split
  · refine ⟨secR_dueAux hs _, ?_, ?_⟩
    · intro x
      show x ∈ eraseLoc t.loc (i.unplaceSection t).dueAux ↔ _
      rw [mem_eraseLoc, hr.2.1, h.aux.mem]
      constructor
      · rintro ⟨⟨hx, hx'⟩, hl⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd rfl hl
        · exact ⟨hx, hx'⟩
      · rintro ⟨hx, hx'⟩
        exact ⟨⟨List.mem_cons_of_mem _ hx, hx'⟩, hf x hx⟩
    · show (eraseLoc t.loc (i.unplaceSection t).dueAux).Pairwise _
      rw [hr.2.1]
      exact eraseLoc_sorted _ h.aux.sorted
  · rename_i ha
    refine ⟨hs, ?_, ?_⟩
    · intro x
      rw [hr.2.1, h.aux.mem]
      constructor
      · rintro ⟨hx, hx'⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd hx' ha
        · exact ⟨hx, hx'⟩
      · rintro ⟨hx, hx'⟩
        exact ⟨List.mem_cons_of_mem _ hx, hx'⟩
    · rw [hr.2.1]
      exact h.aux.sorted

theorem add_rest (i : Index) (t : Task) :
    (i.addTask Cfg0 t).today = i.today ∧ (i.addTask Cfg0 t).store = i.store ∧
      (i.addTask Cfg0 t).pending = i.pending ∧ (i.addTask Cfg0 t).nextId = i.nextId := by
  have hr := place_rest i t
  unfold Index.addTask
  split <;> simp [hr]

theorem remove_rest (i : Index) (t : Task) :
    (i.removeTask t).today = i.today ∧ (i.removeTask t).store = i.store ∧
      (i.removeTask t).pending = i.pending ∧ (i.removeTask t).nextId = i.nextId := by
  have hr := unplace_rest i t
  unfold Index.removeTask
  split <;> simp [hr]

theorem addAll_rest (l : List Task) (i : Index) :
    (l.foldl (Index.addTask Cfg0) i).today = i.today ∧
      (l.foldl (Index.addTask Cfg0) i).store = i.store ∧
      (l.foldl (Index.addTask Cfg0) i).pending = i.pending ∧
      (l.foldl (Index.addTask Cfg0) i).nextId = i.nextId := by
  induction l generalizing i with
  | nil => simp
  | cons t l ih =>
    simp only [List.foldl_cons]
    have := ih (i.addTask Cfg0 t)
    have h2 := add_rest i t
    exact ⟨this.1.trans h2.1, this.2.1.trans h2.2.1, this.2.2.1.trans h2.2.2.1,
      this.2.2.2.trans h2.2.2.2⟩

theorem removeAll_rest (l : List Task) (i : Index) :
    (l.foldl Index.removeTask i).today = i.today ∧
      (l.foldl Index.removeTask i).store = i.store ∧
      (l.foldl Index.removeTask i).pending = i.pending ∧
      (l.foldl Index.removeTask i).nextId = i.nextId := by
  induction l generalizing i with
  | nil => simp
  | cons t l ih =>
    simp only [List.foldl_cons]
    have := ih (i.removeTask t)
    have h2 := remove_rest i t
    exact ⟨this.1.trans h2.1, this.2.1.trans h2.2.1, this.2.2.1.trans h2.2.2.1,
      this.2.2.2.trans h2.2.2.2⟩

theorem pairwise_cons_locs {t : Task} {S : List Task} (h : (t :: S).Pairwise LocNe) :
    ∀ y ∈ S, y.loc ≠ t.loc :=
  fun y hy e => (List.pairwise_cons.mp h).1 y hy e.symm

theorem core_addAll (l : List Task) {i : Index} {S : List Task} (h : Core i S)
    (hl : (l ++ S).Pairwise LocNe) : Core (l.foldl (Index.addTask Cfg0) i) (l.reverse ++ S) := by
  induction l generalizing i S with
  | nil => simpa using h
  | cons t l ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append]
    have hl' : (t :: (l ++ S)).Pairwise LocNe := hl
    have hfresh : ∀ y ∈ S, y.loc ≠ t.loc := fun y hy =>
      pairwise_cons_locs hl' y (List.mem_append_right _ hy)
    have hperm : (l ++ t :: S).Perm (t :: (l ++ S)) := List.perm_middle
    exact ih (core_add h hfresh) ((hperm.pairwise_iff (fun e => fun e' => e e'.symm)).mpr hl')

theorem core_removeAll (l R : List Task) {i : Index} (h : Core i (l ++ R))
    (hl : (l ++ R).Pairwise LocNe) : Core (l.foldl Index.removeTask i) R := by
  induction l generalizing i with
  | nil => simpa using h
  | cons t l ih =>
    simp only [List.foldl_cons]
    have hl' : (t :: (l ++ R)).Pairwise LocNe := hl
    exact ih (core_remove h (pairwise_cons_locs hl')) (List.pairwise_cons.mp hl').2

theorem loc_ne_of_mem {l : List Task} (hl : l.Pairwise LocNe) {a b : Task} (ha : a ∈ l)
    (hb : b ∈ l) (hne : a ≠ b) : a.loc ≠ b.loc := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.mp ha with h1 | ha <;> rcases List.mem_cons.mp hb with h2 | hb
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1]
      exact hl.1 b hb
    · rw [h2]
      exact fun e => hl.1 a ha e.symm
    · exact ih hl.2 ha hb

theorem eq_of_loc {l : List Task} (hl : l.Pairwise LocNe) {a b : Task} (ha : a ∈ l)
    (hb : b ∈ l) (e : a.loc = b.loc) : a = b :=
  Classical.byContradiction fun hne => loc_ne_of_mem hl ha hb hne e

theorem pairwise_locs_of_sorted {key : Task → List Int} {L S : List Task}
    (hs : L.Pairwise (KeyLt key)) (hsub : ∀ x ∈ L, x ∈ S) (hl : S.Pairwise LocNe) :
    L.Pairwise LocNe :=
  hs.imp_of_mem fun ha hb hab e => by
    have := eq_of_loc hl (hsub _ ha) (hsub _ hb) e
    subst this
    unfold KeyLt at hab
    rw [lexLt_irrefl] at hab
    cases hab

theorem todayFullKey_split (t : Task) : todayFullKey t = rankKey t ++ todayRankKey t := by
  simp [todayFullKey, todayRankKey]

theorem flat_sorted (ps : List Priority) (f : Priority → List Task)
    (hr : ps.Pairwise (fun a b => a.rank < b.rank))
    (hs : ∀ p, (f p).Pairwise (KeyLt todayRankKey)) (hp : ∀ p x, x ∈ f p → x.prio = p) :
    (ps.flatMap f).Pairwise (KeyLt todayFullKey) := by
  induction ps with
  | nil => simp
  | cons q qs ih =>
    rw [List.pairwise_cons] at hr
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨(hs q).imp_of_mem fun ha hb hab => ?_, ih hr.2, fun a ha b hb => ?_⟩
    · unfold KeyLt at *
      rw [todayFullKey_split, todayFullKey_split, rankKey, rankKey, hp q _ ha, hp q _ hb,
        lexLt_append_same]
      exact hab
    · obtain ⟨r, hr', hb'⟩ := List.mem_flatMap.mp hb
      have hlt := hr.1 r hr'
      unfold KeyLt
      rw [todayFullKey_split, todayFullKey_split, rankKey, rankKey, hp q _ ha, hp r _ hb']
      simp only [List.cons_append, List.nil_append, lexLt_cons]
      simp [hlt]

theorem rankOrder_sorted : rankOrder.Pairwise (fun a b => a.rank < b.rank) := by decide

theorem mem_rankOrder (p : Priority) : p ∈ rankOrder := by cases p <;> decide

theorem view_eq {i : Index} {S : List Task} (h : SecR i S) (hl : S.Pairwise LocNe) :
    i.view = agenda S i.today := by
  have hn : nodupLocs S = true := nodupLocs_of_pairwise hl
  have mo := h.mem .overdue .high
  have mu := h.mem .upcoming .high
  have mi := h.mem .inbox .high
  have md := h.mem .today
  have eqd : ∀ (s : Section) (L : List Task), L.Pairwise (KeyLt (secKey s)) →
      (∀ x, x ∈ L ↔ x ∈ S ∧ classify i.today x = some s) → L = secList (agenda S i.today) s :=
    fun s L hL hm => eq_of_sorted_mem hL (agenda_sorted_keys S i.today s)
      (fun z => by rw [hm, mem_agenda hn])
  show Agenda.mk _ _ _ _ _ _ _ _ = Agenda.mk _ _ _ _ _ _ _ _
  congr 1
  · exact eqd .overdue _ (h.sorted .overdue .high)
      (fun x => (mo x).trans (and_congr_right fun _ => by simp [InSlot]))
  · refine eqd .today _ (flat_sorted rankOrder i.todaySet rankOrder_sorted
      (fun p => h.sorted .today p) (fun p x hx => ((md p x).mp hx).2.2 rfl)) (fun x => ?_)
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨p, _, hx⟩
      exact ⟨((md p x).mp hx).1, ((md p x).mp hx).2.1⟩
    · rintro ⟨hx, hc⟩
      exact ⟨x.prio, mem_rankOrder _, (md x.prio x).mpr ⟨hx, hc, fun _ => rfl⟩⟩
  · exact eqd .upcoming _ (h.sorted .upcoming .high)
      (fun x => (mu x).trans (and_congr_right fun _ => by simp [InSlot]))
  · exact eqd .inbox _ (h.sorted .inbox .high)
      (fun x => (mi x).trans (and_congr_right fun _ => by simp [InSlot]))
  · exact h.flags .overdue
  · exact h.flags .today
  · exact h.flags .upcoming
  · exact h.flags .inbox

theorem core_empty (today : Date) : Core (Index.empty today) [] := by
  refine ⟨⟨fun s p x => ?_, fun s p => ?_, fun s => ?_⟩, ⟨fun x => by simp [Index.empty], by simp [Index.empty]⟩⟩
  · cases s <;> cases p <;> simp [Index.slot, Index.empty, Index.todaySet]
  · cases s <;> cases p <;> simp [Index.slot, Index.empty, Index.todaySet]
  · cases s <;> simp [Index.flags, Index.empty, flaggedIn, pick]

end StrataAgenda
