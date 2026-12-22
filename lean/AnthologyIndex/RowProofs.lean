import AnthologyIndex.TableProofs

namespace AnthologyIndex

open AnthologyWatch (Path Meta Table find keys inoAt wanted dedup dedupNat
  find_none_iff find_some_mem find_of_mem find_cons find_append find_filter_key
  mem_dedup nodup_dedup mem_dedupNat nodup_dedupNat)

theorem listedWith_correct (env : Env) (view : Disk) (p : Path) :
    listedWith correct env view p = eligible env p := by
  simp [listedWith, eligibleWith, gitignored, correct]

theorem shownFilesWith_correct (env : Env) (view : Disk) (t : Table) :
    shownFilesWith correct env view t = visibleFiles env t := by
  simp only [shownFilesWith, visibleFilesWith, gitignored, correct, Bool.false_and, Bool.not_false,
    ↓reduceIte]
  exact filter_all _

theorem mapIdx_eq_modify {α : Type} (l : List α) (n : Nat) (f : α → α) :
    l.mapIdx (fun k x => if k = n then f x else x) = l.modify n f := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_mapIdx, List.getElem_modify]
    by_cases h : i = n
    · subst h; simp
    · simp [h, Ne.symm h]

theorem rowIn_cons (r : FileRow) (rs : List FileRow) (p : Path) :
    rowIn (r :: rs) p = if r.path = p then some r else rowIn rs p := by
  unfold rowIn
  rw [List.find?_cons]
  by_cases h : r.path = p
  · subst h; simp
  · simp [h, beq_false_of_ne h]

theorem rowIn_append (a b : List FileRow) (p : Path) :
    rowIn (a ++ b) p = (rowIn a p).or (rowIn b p) := by
  unfold rowIn
  rw [List.find?_append]

theorem rowIn_none_iff {rs : List FileRow} {p : Path} :
    rowIn rs p = none ↔ p ∉ rs.map (·.path) := by
  unfold rowIn
  simp only [List.find?_eq_none, beq_iff_eq, List.mem_map]
  constructor
  · rintro h ⟨r, hr, rfl⟩
    exact h r hr rfl
  · intro h r hr hp
    exact h ⟨r, hr, hp⟩

theorem rowIn_isSome_iff {rs : List FileRow} {p : Path} :
    (rowIn rs p).isSome = true ↔ p ∈ rs.map (·.path) := by
  rw [← Decidable.not_iff_not]
  simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, rowIn_none_iff]

theorem rowIn_some_mem {rs : List FileRow} {p : Path} {r : FileRow} (h : rowIn rs p = some r) :
    r ∈ rs ∧ r.path = p := by
  unfold rowIn at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem rowIn_of_mem {rs : List FileRow} {r : FileRow} (hn : (rs.map (·.path)).Nodup) (h : r ∈ rs) :
    rowIn rs r.path = some r := by
  induction rs with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [rowIn_cons]
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have hne : a.path ≠ r.path := fun he => hn.1 (List.mem_map.2 ⟨r, h, he.symm⟩)
      simp [hne, ih hn.2 h]

theorem modify_map_path (rs : List FileRow) (p : Path) (f : FileRow → FileRow)
    (hf : ∀ r, r.path = p → (f r).path = p) :
    (modify rs p f).map (·.path) = rs.map (·.path) := by
  induction rs with
  | nil => rfl
  | cons a as ih =>
    unfold modify
    simp only [List.map_cons]
    congr 1
    · by_cases h : a.path = p
      · simp [h, hf a h]
      · simp [h]

theorem rowIn_modify {rs : List FileRow} {p q : Path} {f : FileRow → FileRow}
    (hf : ∀ r, r.path = p → (f r).path = p) :
    rowIn (modify rs p f) q = if q = p then (rowIn rs q).map f else rowIn rs q := by
  induction rs with
  | nil => simp [modify, rowIn]
  | cons a as ih =>
    have hmod : modify (a :: as) p f = (if a.path = p then f a else a) :: modify as p f := rfl
    rw [hmod, rowIn_cons, rowIn_cons]
    by_cases hap : a.path = p
    · subst hap
      simp only [↓reduceIte, hf a rfl]
      by_cases haq : a.path = q
      · subst haq; simp
      · have hqa : q ≠ a.path := Ne.symm haq
        simp [haq, hqa]
        simpa [hqa] using ih
    · simp only [hap, ↓reduceIte]
      by_cases haq : a.path = q
      · subst haq; simp [hap]
      · simp [haq]; exact ih

theorem rowIn_filter_ne (rs : List FileRow) (p q : Path) :
    rowIn (rs.filter (fun r => r.path != p)) q = if q = p then none else rowIn rs q := by
  induction rs with
  | nil => simp [rowIn]
  | cons a as ih =>
    rw [List.filter_cons, rowIn_cons]
    by_cases hap : a.path = p
    · subst hap
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases hqa : q = a.path
      · subst hqa; simp
      · simp [hqa, Ne.symm hqa]
    · have hbne : (a.path != p) = true := bne_iff_ne.2 hap
      simp only [hbne, ↓reduceIte, rowIn_cons]
      rw [ih]
      by_cases haq : a.path = q
      · subst haq; simp [hap]
      · simp [haq]

theorem applyWrite_paths_nodup {rs : List FileRow} (hn : (rs.map (·.path)).Nodup) (w : Write) :
    ((applyWrite correct rs w).map (·.path)).Nodup := by
  cases w with
  | put r =>
    simp only [applyWrite, correct, Bool.false_eq_true, ↓reduceIte]
    split <;> rename_i h
    · rw [modify_map_path rs r.path (fun _ => r) (fun _ _ => rfl)]
      exact hn
    · simp only [List.map_append, List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨hn, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, ?_⟩
      intro x hx y hy
      rw [List.mem_singleton] at hy
      subst hy
      intro hxy
      subst hxy
      exact h (rowIn_isSome_iff.2 hx)
  | stale p b =>
    simp only [applyWrite]
    rw [modify_map_path rs p (fun r => { r with stale := b }) (fun r hr => hr)]
    exact hn
  | link p n t =>
    simp only [applyWrite]
    rw [modify_map_path rs p (fun r => { r with links := r.links.mapIdx (fun k l => if k = n then (l.1, t) else l) }) (fun r hr => hr)]
    exact hn
  | drop p =>
    simp only [applyWrite]
    have hmap : ∀ (xs : List FileRow), (xs.filter (fun r => r.path != p)).map (·.path) =
        (xs.map (·.path)).filter (fun q => q != p) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons a as ih =>
        rw [List.filter_cons, List.map_cons, List.filter_cons]
        by_cases h : (a.path != p) = true
        · simp [h, ih]
        · simp [h, ih]
    rw [hmap rs]
    exact hn.filter _

theorem applyWrite_rowIn {rs : List FileRow} (w : Write) (p : Path) :
    rowIn (applyWrite correct rs w) p = stored (rowIn rs) w p := by
  cases w with
  | put r =>
    simp only [applyWrite, correct, Bool.false_eq_true, ↓reduceIte, stored]
    split <;> rename_i h
    · rw [rowIn_modify (fun _ _ => rfl)]
      by_cases hp : p = r.path
      · subst hp
        cases hr : rowIn rs r.path with
        | none => simp [hr] at h
        | some o => simp
      · simp [hp]
    · rw [rowIn_append, rowIn_cons]
      by_cases hp : p = r.path
      · subst hp
        have hnone : rowIn rs r.path = none := by
          cases hr : rowIn rs r.path with
          | none => rfl
          | some o => exact absurd (by simp [hr]) h
        simp [hnone]
      · simp [Ne.symm hp, hp, rowIn]
  | stale q b =>
    simp only [applyWrite, stored]
    exact rowIn_modify (fun r hr => hr)
  | link q n t =>
    simp only [applyWrite, stored]
    rw [rowIn_modify (f := fun r => { r with links := r.links.mapIdx (fun k l => if k = n then (l.1, t) else l) }) (fun r hr => hr)]
    by_cases hp : p = q
    · subst hp
      simp only [↓reduceIte]
      cases rowIn rs p with
      | none => rfl
      | some r => simp [mapIdx_eq_modify]
    · simp [hp]
  | drop q =>
    simp only [applyWrite, stored]
    exact rowIn_filter_ne rs q p

theorem foldl_applyWrite_paths_nodup {rs : List FileRow} (hn : (rs.map (·.path)).Nodup)
    (ws : List Write) : ((ws.foldl (applyWrite correct) rs).map (·.path)).Nodup := by
  induction ws generalizing rs with
  | nil => exact hn
  | cons w ws ih => exact ih (applyWrite_paths_nodup hn w)

theorem foldl_applyWrite_rowIn (rs : List FileRow) (ws : List Write) (p : Path) :
    rowIn (ws.foldl (applyWrite correct) rs) p = ws.foldl stored (rowIn rs) p := by
  induction ws generalizing rs with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldl_cons]
    rw [ih]
    have h : rowIn (applyWrite correct rs w) = stored (rowIn rs) w := by
      funext q; exact applyWrite_rowIn w q
    rw [h]

theorem stored_ne {rows : Path → Option FileRow} {w : Write} {p : Path} (h : p ≠ w.path) :
    stored rows w p = rows p := by
  cases w <;> simp [stored, Write.path] at h ⊢ <;> simp [h]

theorem foldl_stored_congr {ws : List Write} {r1 r2 : Path → Option FileRow} {p : Path}
    (he : r1 p = r2 p) : ws.foldl stored r1 p = ws.foldl stored r2 p := by
  induction ws generalizing r1 r2 with
  | nil => exact he
  | cons u us ih =>
    simp only [List.foldl_cons]
    apply ih
    cases u <;> simp [stored, he]

theorem foldl_stored_filter_path (rows : Path → Option FileRow) (ws : List Write) (p : Path) :
    ws.foldl stored rows p = (ws.filter (fun w => w.path == p)).foldl stored rows p := by
  induction ws generalizing rows with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons, List.filter_cons]
    by_cases h : w.path = p
    · subst h
      simp only [beq_self_eq_true, ↓reduceIte, List.foldl_cons]
      exact ih (stored rows w)
    · have hb : (w.path == p) = false := beq_false_of_ne h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [ih (stored rows w)]
      exact foldl_stored_congr (stored_ne (Ne.symm h))

theorem knownOf_learn (mem : Memory) (ino : Nat) (k : Known) (n : Nat) :
    knownOf (learn mem ino k) n = if ino = n then some k else knownOf mem n := by
  unfold knownOf learn
  rw [List.find?_cons]
  by_cases h : ino = n
  · subst h; simp
  · simp only [beq_false_of_ne h, ↓reduceIte, h]
    congr 1
    induction mem with
    | nil => rfl
    | cons e es ih =>
      rw [List.filter_cons, List.find?_cons]
      by_cases he : e.1 = ino
      · subst he
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne h]
        exact ih
      · have hne : (e.1 != ino) = true := bne_iff_ne.2 he
        simp only [hne, ↓reduceIte, List.find?_cons]
        cases e.1 == n <;> simp [ih]

theorem mem_learn_nodup {mem : Memory} (hn : (mem.map (·.1)).Nodup) (ino : Nat) (k : Known) :
    ((learn mem ino k).map (·.1)).Nodup := by
  unfold learn
  simp only [List.map_cons, List.nodup_cons]
  have hmap : ∀ (xs : Memory), (xs.filter (fun e => e.1 != ino)).map (·.1) =
      (xs.map (·.1)).filter (fun n => n != ino) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons e es ih =>
      rw [List.filter_cons, List.map_cons, List.filter_cons]
      by_cases h : (e.1 != ino) = true
      · simp [h, ih]
      · simp [h, ih]
  rw [hmap mem]
  exact ⟨by simp, hn.filter _⟩

theorem carryAll_nodup (cfg : Config) (env : Env) (old new : Table) (mem : Memory) :
    ((carryAll cfg env old new mem).map (·.1)).Nodup := by
  unfold carryAll
  have h : ∀ (ns : List Nat) (g : Nat → Option Known),
      ns.Nodup → ((ns.filterMap (fun n => (g n).map (fun k => (n, k)))).map (·.1)).Nodup := by
    intro ns g hn
    have hmap : (ns.filterMap (fun n => (g n).map (fun k => (n, k)))).map (·.1) =
        ns.filter (fun n => (g n).isSome) := by
      clear hn
      induction ns with
      | nil => rfl
      | cons n ns ih =>
        rw [List.filterMap_cons, List.filter_cons]
        cases g n
        · simp [ih]
        · simp [ih]
    rw [hmap]
    exact hn.filter _
  exact h _ _ (nodup_dedupNat _)

theorem knownOf_carryAll (cfg : Config) (env : Env) (old new : Table) (mem : Memory) (ino : Nat) :
    knownOf (carryAll cfg env old new mem) ino =
      if holds new ino then carriedWith cfg env old new mem ino else none := by
  unfold carryAll
  have htag : ∀ (ns : List Nat) (g : Nat → Option Known) (n : Nat),
      knownOf (ns.filterMap (fun m => (g m).map (fun k => (m, k)))) n =
        if n ∈ ns then g n else none := by
    intro ns g n
    induction ns with
    | nil => simp [knownOf]
    | cons m ms ih =>
      rw [List.filterMap_cons]
      cases hg : g m with
      | none =>
        simp only [Option.map_none]
        rw [ih]
        by_cases hmn : n = m
        · subst hmn; simp [hg]
        · simp [hmn]
      | some k =>
        simp only [Option.map_some]
        have hcons : knownOf ((m, k) :: ms.filterMap (fun m => (g m).map (fun k => (m, k)))) n =
            if m = n then some k else knownOf (ms.filterMap (fun m => (g m).map (fun k => (m, k)))) n := by
          unfold knownOf
          rw [List.find?_cons]
          by_cases hmn : m = n
          · subst hmn; simp
          · simp [hmn, beq_false_of_ne hmn]
        rw [hcons, ih]
        by_cases hmn : m = n
        · subst hmn; simp [hg]
        · simp [hmn, Ne.symm hmn]
  rw [htag]
  have hmem : (ino ∈ dedupNat (new.map (·.2.ino))) ↔ holds new ino = true := by
    rw [mem_dedupNat, List.mem_map]
    unfold holds
    rw [List.any_eq_true]
    simp only [beq_iff_eq]
  by_cases h : holds new ino = true
  · simp [h, hmem.2 h]
  · have hnot : ino ∉ dedupNat (new.map (·.2.ino)) := fun hm => h (hmem.1 hm)
    simp [h, hnot]

theorem knownOf_doubtNamed (cfg : Config) (env : Env) (msg : Msg) (new : Table) (mem : Memory) (ino : Nat) :
    knownOf (doubtNamed cfg env msg new mem) ino =
      (knownOf mem ino).map (fun k =>
        if new.any (fun f => f.2.ino == ino && namesWith cfg env msg f.1) then unlessRacy cfg env k else k) := by
  unfold doubtNamed knownOf
  induction mem with
  | nil => simp
  | cons e es ih =>
    rw [List.map_cons, List.find?_cons, List.find?_cons]
    by_cases h1 : e.1 = ino
    · subst h1
      by_cases h2 : new.any (fun f => f.2.ino == e.1 && namesWith cfg env msg f.1) = true
      · simp [h2]
      · simp [h2]
    · have hb : (e.1 == ino) = false := beq_false_of_ne h1
      by_cases h2 : new.any (fun f => f.2.ino == e.1 && namesWith cfg env msg f.1) = true
      · simp only [h2, ↓reduceIte, hb]; exact ih
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, hb]; exact ih

theorem doubtNamed_nodup (cfg : Config) (env : Env) (msg : Msg) (new : Table) {mem : Memory}
    (hn : (mem.map (·.1)).Nodup) : ((doubtNamed cfg env msg new mem).map (·.1)).Nodup := by
  have hmap : ∀ (xs : Memory), (doubtNamed cfg env msg new xs).map (·.1) = xs.map (·.1) := by
    intro xs
    unfold doubtNamed
    induction xs with
    | nil => rfl
    | cons e es ih =>
      simp only [List.map_cons]
      congr 1
      · split <;> rfl
  rw [hmap mem]
  exact hn

theorem recordWritten_nodup (cfg : Config) (env : Env) (new : Table) {mem : Memory}
    (hn : (mem.map (·.1)).Nodup) (msg : Msg) :
    ((recordWritten cfg env new mem msg).map (·.1)).Nodup := by
  cases msg with
  | own rs w =>
    cases w with
    | none => exact hn
    | some w =>
      unfold recordWritten
      cases hf : find new w.path with
      | none => simp [hf]; exact hn
      | some m =>
        cases hw : w.what <;> cases cfg.stoppedIsSilent <;> simp [hf, hw] <;>
          first | exact hn | exact mem_learn_nodup hn _ _
  | _ => exact hn

theorem look_nodup (cfg : Config) (env : Env) (u : List Path) (s : Step) {acc : Looked}
    (hn : (acc.memory.map (·.1)).Nodup) (e : Path × Meta) :
    ((look cfg env u s acc e).memory.map (·.1)).Nodup := by
  unfold look
  split
  · exact hn
  · split
    · exact hn
    · split
      · exact mem_learn_nodup hn _ _
      · exact hn

theorem foldl_look_nodup (cfg : Config) (env : Env) (u : List Path) (s : Step) (es : Table)
    (acc : Looked) (hn : (acc.memory.map (·.1)).Nodup) :
    ((es.foldl (look cfg env u s) acc).memory.map (·.1)).Nodup := by
  induction es generalizing acc with
  | nil => exact hn
  | cons e es ih => exact ih _ (look_nodup cfg env u s hn e)

theorem gather_nodup (env : Env) (i : Index) (new : Table) (u : List Path) (s : Step) :
    ((gather correct env i new u s).memory.map (·.1)).Nodup := by
  unfold gather restoreDoubted
  simp only [correct, ↓reduceIte, Bool.false_eq_true]
  exact foldl_look_nodup correct env u s _ _
    (recordWritten_nodup correct env new (doubtNamed_nodup correct env s.msg new (carryAll_nodup correct env i.table new i.memory)) s.msg)

theorem gather_holds {env : Env} {i : Index} {new : Table} {u : List Path} {s : Step} {ino : Nat}
    (h : holds new ino = false) :
    knownOf (gather correct env i new u s).memory ino = none := by
  have h1 : knownOf (carryAll correct env i.table new i.memory) ino = none := by
    rw [knownOf_carryAll, h]; rfl
  have h2 : knownOf (doubtNamed correct env s.msg new (carryAll correct env i.table new i.memory)) ino = none := by
    rw [knownOf_doubtNamed, h1]; rfl
  have h3 : knownOf (recordWritten correct env new (doubtNamed correct env s.msg new (carryAll correct env i.table new i.memory)) s.msg) ino = none := by
    cases hm : s.msg with
    | own rs w =>
      rw [hm] at h2
      cases w with
      | none => exact h2
      | some w =>
        unfold recordWritten
        cases hf : find new w.path with
        | none => simp [hf]; exact h2
        | some m =>
          have hne : m.ino ≠ ino := by
            intro he
            have hmem := find_some_mem hf
            have hh : holds new ino = true := List.any_eq_true.2 ⟨(w.path, m), hmem, by simp [he]⟩
            rw [hh] at h; cases h
          have hl : knownOf (learn (doubtNamed correct env (.own rs (some w)) new
              (carryAll correct env i.table new i.memory)) m.ino
              (unlessRacy correct env ⟨some m, w.content, w.since, false⟩)) ino = none := by
            rw [knownOf_learn]; simp [hne, h2]
          cases hw : w.what <;> simp only [hf, hw, correct] <;> exact hl
    | _ => rw [hm] at h2; exact h2
  have hlook : ∀ (es : Table) (acc : Looked),
      (∀ e ∈ es, e ∈ new) → knownOf acc.memory ino = none →
      knownOf (es.foldl (look correct env u s) acc).memory ino = none := by
    intro es
    induction es with
    | nil => intro acc _ ha; exact ha
    | cons e es ih =>
      intro acc hsub ha
      simp only [List.foldl_cons]
      apply ih _ (fun x hx => hsub x (List.mem_cons_of_mem e hx))
      unfold look
      split
      · exact ha
      · split
        · exact ha
        · split
          · have hne : e.2.ino ≠ ino := by
              intro he
              have hh : holds new ino = true := List.any_eq_true.2 ⟨e, hsub e (List.mem_cons_self ..), by simp [he]⟩
              rw [hh] at h; cases h
            simp [knownOf_learn, hne, ha]
          · exact ha
  unfold gather restoreDoubted
  simp only [correct, ↓reduceIte, Bool.false_eq_true]
  exact hlook _ _ (fun e he => (List.mem_filter.1 he).1) h3

theorem mem_of_newest_eq_some {xs : List (Path × Known)} {x : Path × Known}
    (h : newest correct xs = some x) : x ∈ xs := by
  induction xs with
  | nil => cases h
  | cons a as ih =>
    unfold newest at h
    cases hn : newest correct as with
    | none => rw [hn] at h; cases h; exact List.mem_cons_self ..
    | some y =>
      simp only [hn] at h
      split at h
      · cases h; exact List.mem_cons_self ..
      · cases h; exact List.mem_cons_of_mem a (ih hn)

theorem gather_not_borrowed_online {env : Env} {i : Index} {new : Table} {u : List Path} {s : Step}
    {ino : Nat} {k : Known} (hk : knownOf (gather correct env i new u s).memory ino = some k)
    (hb : k.borrowed = true) : onlineOnlyIn env new ino = false := by
  have hcarry : ∀ k0, knownOf (carryAll correct env i.table new i.memory) ino = some k0 →
      k0.borrowed = true → onlineOnlyIn env new ino = false := by
    intro k0 hk0 hb0
    rw [knownOf_carryAll] at hk0
    split at hk0
    · have hc : carriedWith correct env i.table new i.memory ino =
          (ownKnown correct env new i.memory ino).or (inheritedWith correct env i.table new i.memory ino) := rfl
      rw [hc] at hk0
      cases hown : ownKnown correct env new i.memory ino with
      | some k1 =>
        rw [hown, Option.some_or] at hk0
        cases hk0
        unfold ownKnown at hown
        have hf := (Option.filter_eq_some_iff.1 hown).2
        simp only [correct, Bool.not_false, Bool.and_true, Bool.not_eq_true',
          Bool.and_eq_false_iff] at hf
        rcases hf with hf | hf
        · rw [hb0] at hf; cases hf
        · exact hf
      | none =>
        rw [hown, Option.none_or] at hk0
        unfold inheritedWith at hk0
        rw [Option.map_eq_some_iff] at hk0
        obtain ⟨x, hx, rfl⟩ := hk0
        have hxmem := mem_of_newest_eq_some hx
        rw [List.mem_filterMap] at hxmem
        obtain ⟨e, _, he⟩ := hxmem
        split at he
        · cases he
        · rw [Option.bind_eq_some_iff] at he
          obtain ⟨o, _, ho⟩ := he
          rw [Option.map_eq_some_iff] at ho
          obtain ⟨k1, hk1, hkx⟩ := ho
          cases hkx
          unfold handedOver at hk1
          split at hk1
          · rw [hown] at hk1; cases hk1
          · rw [Option.bind_eq_some_iff] at hk1
            obtain ⟨k2, _, hk2⟩ := hk1
            have hto : correct.takeOver = .careful := rfl
            simp only [hto] at hk2
            split at hk2
            · cases hk2
            · rename_i href
              cases hk2
              simp only at hb0
              cases hon : onlineOnlyIn env new ino with
              | false => rfl
              | true => simp [hon, hb0] at href
    · cases hk0
  have hdoubt : ∀ k0, knownOf (doubtNamed correct env s.msg new (carryAll correct env i.table new i.memory)) ino = some k0 →
      k0.borrowed = true → onlineOnlyIn env new ino = false := by
    intro k0 hk0 hb0
    rw [knownOf_doubtNamed, Option.map_eq_some_iff] at hk0
    obtain ⟨k1, hk1, hk10⟩ := hk0
    have hb1 : k1.borrowed = true := by
      split at hk10
      · subst hk10; unfold unlessRacy at hb0; split at hb0 <;> exact hb0
      · subst hk10; exact hb0
    exact hcarry k1 hk1 hb1
  have hrec : ∀ k0, knownOf (recordWritten correct env new
      (doubtNamed correct env s.msg new (carryAll correct env i.table new i.memory)) s.msg) ino = some k0 →
      k0.borrowed = true → onlineOnlyIn env new ino = false := by
    intro k0 hk0 hb0
    cases hm : s.msg with
    | own rs w =>
      rw [hm] at hk0 hdoubt
      cases w with
      | none => exact hdoubt k0 hk0 hb0
      | some w =>
        unfold recordWritten at hk0
        cases hf : find new w.path with
        | none => simp only [hf] at hk0; exact hdoubt k0 hk0 hb0
        | some m =>
          have hrw : knownOf (learn (doubtNamed correct env (.own rs (some w)) new
              (carryAll correct env i.table new i.memory)) m.ino
              (unlessRacy correct env ⟨some m, w.content, w.since, false⟩)) ino = some k0 := by
            cases hw : w.what <;> simpa [hf, hw, correct] using hk0
          rw [knownOf_learn] at hrw
          split at hrw
          · cases hrw
            unfold unlessRacy at hb0
            split at hb0 <;> cases hb0
          · exact hdoubt k0 hrw hb0
    | _ => rw [hm] at hk0 hdoubt; exact hdoubt k0 hk0 hb0
  have hlook : ∀ (es : Table) (acc : Looked),
      (∀ k0, knownOf acc.memory ino = some k0 → k0.borrowed = true → onlineOnlyIn env new ino = false) →
      ∀ k0, knownOf (es.foldl (look correct env u s) acc).memory ino = some k0 →
      k0.borrowed = true → onlineOnlyIn env new ino = false := by
    intro es
    induction es with
    | nil => intro acc ha k0 hk0 hb0; exact ha k0 hk0 hb0
    | cons e es ih =>
      intro acc ha
      simp only [List.foldl_cons]
      apply ih
      intro k0 hk0 hb0
      unfold look at hk0
      split at hk0
      · exact ha k0 hk0 hb0
      · split at hk0
        · exact ha k0 hk0 hb0
        · split at hk0
          · simp only at hk0
            rw [knownOf_learn] at hk0
            split at hk0
            · cases hk0; cases hb0
            · exact ha k0 hk0 hb0
          · exact ha k0 hk0 hb0
  unfold gather restoreDoubted at hk
  simp only [correct, ↓reduceIte, Bool.false_eq_true] at hk
  exact hlook _ _ hrec k hk hb

theorem settle_correct_view_indep (env : Env) (v1 v2 : Disk) (st : State) (p : Path) :
    settle correct env v1 st p = settle correct env v2 st p := by
  unfold settle
  cases find st.table p <;> simp [listedWith_correct]

theorem settle_path {env : Env} {view : Disk} {st : State} {p : Path} {r : FileRow}
    (h : settle correct env view st p = some r) : r.path = p := by
  unfold settle at h
  cases hf : find st.table p with
  | none => rw [hf] at h; cases h
  | some m =>
    simp only [hf] at h
    split at h
    · cases h
    · cases h; rfl

theorem settle_stale_of_blocked {env : Env} {view : Disk} {st : State} {p : Path} {r : FileRow}
    (h : settle correct env view st p = some r) (hb : blocked st.unreadable p = true) :
    r.stale = true := by
  unfold settle at h
  cases hf : find st.table p with
  | none => simp only [hf] at h; cases h
  | some m =>
    simp only [hf] at h
    split at h
    · cases h
    · cases h; simp [correct, hb]

theorem settle_isSome_iff (env : Env) (st : State) (p : Path) :
    (settle correct env [] st p).isSome = true ↔
      (find st.table p).isSome = true ∧ eligible env p = true := by
  unfold settle
  cases hf : find st.table p with
  | none => simp
  | some m =>
    rw [listedWith_correct]
    by_cases he : eligible env p = true <;> simp [he]

theorem mem_visibleFiles_iff {env : Env} {t : Table} {p : Path} :
    p ∈ visibleFiles env t ↔ (find t p).isSome = true ∧ visible env p = true := by
  unfold visibleFiles
  rw [List.mem_filter, AnthologyWatch.find_isSome_iff]

theorem rowWrites_path {env : Env} {ts : Targets} {q : Path} {o n : Option FileRow} {w : Write}
    (h : w ∈ rowWrites correct env ts q o n) (hn : ∀ r, n = some r → r.path = q) : w.path = q := by
  cases o with
  | none =>
    cases n with
    | none => simp [rowWrites] at h
    | some r => simp [rowWrites] at h; subst h; simp [Write.path, linked, hn r rfl]
  | some o =>
    cases n with
    | none => simp [rowWrites] at h; subst h; rfl
    | some r =>
      simp only [rowWrites, correct, Bool.not_false, Bool.and_true] at h
      split at h
      · split at h
        · simp at h
        · rw [List.mem_singleton] at h; subst h; rfl
      · rw [List.mem_singleton] at h; subst h; simp [Write.path, linked, hn r rfl]

theorem rowPart_filter_path {env : Env} {ts : Targets} {rows : Path → Option FileRow}
    {settleFn : Path → Option FileRow} (hsp : ∀ q r, settleFn q = some r → r.path = q)
    {scope : List Path} (hnd : scope.Nodup) (p : Path) :
    ((scope.map (fun q => (q, settleFn q))).flatMap (fun x => rowWrites correct env ts x.1 (rows x.1) x.2)).filter
      (fun w => w.path == p) =
      if p ∈ scope then rowWrites correct env ts p (rows p) (settleFn p) else [] := by
  rw [List.flatMap_map]
  induction scope with
  | nil => simp
  | cons q qs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.filter_append, ih hnd.2]
    by_cases hqp : q = p
    · subst hqp
      have h1 : (rowWrites correct env ts q (rows q) (settleFn q)).filter (fun w => w.path == q) =
          rowWrites correct env ts q (rows q) (settleFn q) :=
        List.filter_eq_self.2 (fun w hw => beq_iff_eq.2 (rowWrites_path hw (hsp q)))
      simp [h1, hnd.1]
    · have h1 : (rowWrites correct env ts q (rows q) (settleFn q)).filter (fun w => w.path == p) = [] :=
        List.filter_eq_nil_iff.2 (fun w hw => by
          simp only [beq_iff_eq]
          rw [rowWrites_path hw (hsp q)]
          exact hqp)
      simp [h1, Ne.symm hqp]

theorem linkWrites_path {env : Env} {was now : Targets} {moved : List Path} {r : FileRow} {w : Write}
    (h : w ∈ linkWrites correct env was now moved r) : w.path = r.path := by
  unfold linkWrites at h
  rw [List.mem_flatten] at h
  obtain ⟨l, hl, hwl⟩ := h
  rw [List.mem_map] at hl
  obtain ⟨x, _, rfl⟩ := hl
  dsimp only at hwl
  split at hwl
  · simp at hwl
  · rw [List.mem_singleton] at hwl; subst hwl; rfl

theorem linkPart_filter_path {env : Env} {was now : Targets} {moved : List Path}
    {skip : List Path} {rs : List FileRow} (hnd : (rs.map (·.path)).Nodup) (p : Path) :
    ((rs.filter (fun r => !skip.contains r.path)).flatMap (linkWrites correct env was now moved)).filter
      (fun w => w.path == p) =
      match rowIn rs p with
      | some r => if !skip.contains p then linkWrites correct env was now moved r else []
      | none => [] := by
  induction rs with
  | nil => simp [rowIn]
  | cons r rs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.filter_cons, rowIn_cons]
    by_cases hrp : r.path = p
    · subst hrp
      have hnone : rowIn rs r.path = none := rowIn_none_iff.2 hnd.1
      by_cases hcont : (!skip.contains r.path) = true
      · simp only [hcont, ↓reduceIte, List.flatMap_cons, List.filter_append]
        rw [ih hnd.2, hnone]
        have h1 : (linkWrites correct env was now moved r).filter (fun w => w.path == r.path) =
            linkWrites correct env was now moved r :=
          List.filter_eq_self.2 (fun w hw => beq_iff_eq.2 (linkWrites_path hw))
        simp [h1]
      · simp only [hcont, Bool.false_eq_true, ↓reduceIte]
        rw [ih hnd.2, hnone]
    · by_cases hcont : (!skip.contains r.path) = true
      · simp only [hcont, ↓reduceIte, List.flatMap_cons, List.filter_append, hrp]
        have h1 : (linkWrites correct env was now moved r).filter (fun w => w.path == p) = [] :=
          List.filter_eq_nil_iff.2 (fun w hw => by
            simp only [beq_iff_eq]; rw [linkWrites_path hw]; exact hrp)
        rw [h1, List.nil_append, ih hnd.2]
      · simp only [hcont, Bool.false_eq_true, ↓reduceIte, hrp]
        exact ih hnd.2

theorem rowsWritten_contains_iff {ws : List Write} {p : Path} :
    (rowsWritten ws).contains p = true ↔
      ∃ w ∈ ws.filter (fun w => w.path == p), match w with | .put _ => true | .drop _ => true | _ => false := by
  simp only [List.contains_iff_mem, rowsWritten, List.mem_filterMap, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨w, hw1, hw2⟩
    cases w with
    | put r => simp only [Option.some.injEq] at hw2; exact ⟨.put r, ⟨hw1, hw2⟩, trivial⟩
    | drop q => simp only [Option.some.injEq] at hw2; exact ⟨.drop q, ⟨hw1, hw2⟩, trivial⟩
    | stale _ _ => simp at hw2
    | link _ _ _ => simp at hw2
  · rintro ⟨w, ⟨hw1, hw2⟩, hw3⟩
    cases w with
    | put r => exact ⟨.put r, hw1, by simp [Write.path] at hw2; simp [hw2]⟩
    | drop q => exact ⟨.drop q, hw1, by simp [Write.path] at hw2; simp [hw2]⟩
    | stale _ _ => cases hw3
    | link _ _ _ => cases hw3

theorem linkWrites_preserves_stale {env : Env} {was now : Targets} {moved : List Path}
    {r : FileRow} {f : Path → Option FileRow} {p : Path} {o : FileRow}
    (hf : f p = some o) :
    ∃ o', (linkWrites correct env was now moved r).foldl stored f p = some o' ∧ o'.stale = o.stale := by
  have hgen : ∀ (ws : List Write) (f : Path → Option FileRow) (o : FileRow),
      (∀ w ∈ ws, ∃ q n t, w = .link q n t) → f p = some o →
      ∃ o', ws.foldl stored f p = some o' ∧ o'.stale = o.stale := by
    intro ws
    induction ws with
    | nil => intro f o _ hf; exact ⟨o, hf, rfl⟩
    | cons w ws ih =>
      intro f o hall hf
      simp only [List.foldl_cons]
      obtain ⟨q, n, t, rfl⟩ := hall w (List.mem_cons_self ..)
      have h1 : ∃ o1, stored f (.link q n t) p = some o1 ∧ o1.stale = o.stale := by
        simp only [stored]
        by_cases hpq : p = q
        · subst hpq; simp [hf]
        · simp [hpq, hf]
      obtain ⟨o1, ho1, hs1⟩ := h1
      obtain ⟨o', ho', hs'⟩ := ih _ o1 (fun w' hw' => hall w' (List.mem_cons_of_mem _ hw')) ho1
      exact ⟨o', ho', hs'.trans hs1⟩
  apply hgen _ f o _ hf
  intro w hw
  unfold linkWrites at hw
  rw [List.mem_flatten] at hw
  obtain ⟨l, hl, hwl⟩ := hw
  rw [List.mem_map] at hl
  obtain ⟨x, _, rfl⟩ := hl
  dsimp only at hwl
  split at hwl
  · simp at hwl
  · rw [List.mem_singleton] at hwl; subst hwl; exact ⟨r.path, x.2, _, rfl⟩

structure CoreWF (env : Env) (i : Index) : Prop where
  table_nodup : (keys i.table).Nodup
  table_files : ∀ e ∈ i.table, keepFile e.1 e.2 = true
  folders_nodup : (i.folders.map (·.1)).Nodup
  folders_wanted : ∀ f ∈ i.folders, wanted f.1 = true
  disjoint : ∀ p, (find i.table p).isSome → (i.folderInoAt p).isSome → False
  mem_nodup : (i.memory.map (·.1)).Nodup
  mem_holds : ∀ ino, holds i.table ino = false → knownOf i.memory ino = none
  mem_not_borrowed_online : ∀ ino k, knownOf i.memory ino = some k →
    k.borrowed = true → onlineOnlyIn env i.table ino = false
  paths_nodup : i.paths.Nodup
  blocked_stale : ∀ p r, i.rowAt p = some r → blocked i.unreadable p = true → r.stale = true

theorem coreWF_empty (env : Env) : CoreWF env .empty where
  table_nodup := List.nodup_nil
  table_files := fun _ h => nomatch h
  folders_nodup := List.nodup_nil
  folders_wanted := fun _ h => nomatch h
  disjoint := fun _ h _ => by simp [Index.empty, find] at h
  mem_nodup := List.nodup_nil
  mem_holds := fun _ _ => rfl
  mem_not_borrowed_online := fun _ _ h => by simp [Index.empty, knownOf] at h
  paths_nodup := List.nodup_nil
  blocked_stale := fun _ _ h _ => by simp [Index.empty, Index.rowAt, rowIn] at h

theorem coreWF_blocked_stale_step {env : Env} {i : Index} (hw : CoreWF env i) (s : Step) :
    ∀ p r, (refresh correct env i s).index.rowAt p = some r →
      blocked (refresh correct env i s).index.unreadable p = true → r.stale = true := by
  intro p r hr hb
  unfold refresh at hr hb
  dsimp only at hr hb
  rw [prune_correct, filesWith_correct] at hr
  change rowIn _ p = some r at hr
  rw [foldl_applyWrite_rowIn, foldl_stored_filter_path, List.filter_append, List.foldl_append] at hr
  let u := nextUnreadable correct env i s.msg
  let tbl := files (nextEntries correct i s)
  let got := gather correct env i tbl u s
  let after : State := ⟨tbl, u, got.memory⟩
  let scope := (dedup (keys tbl ++ i.paths)).filter (fun p =>
    touched i.state after p || (correct.rewritesTouched && namesWith correct env s.msg p))
  let settled := scope.map (fun p => (p, settle correct env s.view after p))
  let indexed := i.paths.filter (fun p => !scope.contains p) ++ (settled.filter (·.2.isSome)).map (·.1)
  let was : Targets := ⟨shownFilesWith correct env s.view i.table, i.paths⟩
  let now : Targets := ⟨shownFilesWith correct env s.view tbl, indexed⟩
  let rowPart := settled.flatMap (fun x => rowWrites correct env now x.1 (i.rowAt x.1) x.2)
  let moved := shifted correct was now
  have hscope_nd : scope.Nodup := (nodup_dedup _).filter _
  have hrp : rowPart.filter (fun w => w.path == p) =
      if p ∈ scope then rowWrites correct env now p (i.rowAt p) (settle correct env s.view after p) else [] :=
    rowPart_filter_path (fun _ _ hs => settle_path hs) hscope_nd p
  have hlp := linkPart_filter_path (env := env) (was := was) (now := now) (moved := moved)
    (skip := rowsWritten rowPart) hw.paths_nodup p
  change (((rowPart.filter (fun w => w.path == p)).foldl stored i.rowAt) |>
    fun f => ((i.rows.filter (fun r => !(rowsWritten rowPart).contains r.path)).flatMap
      (linkWrites correct env was now moved)).filter (fun w => w.path == p) |>.foldl stored f) p = some r at hr
  rw [hrp, hlp] at hr
  have hafter_row : ∀ o1, (if p ∈ scope then rowWrites correct env now p (i.rowAt p) (settle correct env s.view after p) else []).foldl stored i.rowAt p = some o1 → o1.stale = true := by
    intro o1 ho1
    by_cases hsc : p ∈ scope
    · simp only [hsc, ↓reduceIte] at ho1
      cases hi : i.rowAt p with
      | none =>
        cases hs : settle correct env s.view after p with
        | none => simp [rowWrites, hi, hs] at ho1
        | some n =>
          have hns := settle_stale_of_blocked hs hb
          simp only [rowWrites, hi, hs, List.foldl_cons, List.foldl_nil, stored, linked] at ho1
          have hnp := settle_path hs
          simp only [hnp, ↓reduceIte, Option.some.injEq] at ho1
          subst ho1
          exact hns
      | some o =>
        cases hs : settle correct env s.view after p with
        | none => simp [rowWrites, hi, hs, stored] at ho1
        | some n =>
          have hns := settle_stale_of_blocked hs hb
          have hnp := settle_path hs
          have hrw : rowWrites correct env now p (some o) (some n) =
              if o.content = n.content then (if o.stale = n.stale then [] else [.stale p n.stale])
              else [.put (linked correct env now n)] := by
            simp [rowWrites, correct]
          rw [hi, hs, hrw] at ho1
          by_cases hce : o.content = n.content
          · simp only [hce, ↓reduceIte] at ho1
            by_cases hse : o.stale = n.stale
            · simp only [hse, ↓reduceIte, List.foldl_nil, hi, Option.some.injEq] at ho1
              subst ho1; exact hse.trans hns
            · simp only [hse, ↓reduceIte, List.foldl_cons, List.foldl_nil, stored, hi, Option.map_some, Option.some.injEq] at ho1
              subst ho1; exact hns
          · simp only [hce, ↓reduceIte, List.foldl_cons, List.foldl_nil, stored, linked, hnp, Option.some.injEq] at ho1
            subst ho1; exact hns
    · simp only [hsc, ↓reduceIte, List.foldl_nil] at ho1
      have hmem : p ∈ keys tbl ++ i.paths :=
        List.mem_append_right _ (rowIn_isSome_iff.1 (by change (i.rowAt p).isSome = true; rw [ho1]; rfl))
      have hnt : touched i.state after p = false := by
        cases ht : touched i.state after p with
        | false => rfl
        | true => exact absurd (List.mem_filter.2 ⟨mem_dedup.2 hmem, by simp [ht]⟩) hsc
      unfold touched at hnt
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hnt
      have hbl : blocked i.unreadable p = true := hnt.2.trans hb
      exact hw.blocked_stale p o1 ho1 hbl
  cases hi : i.rowAt p with
  | none =>
    have hi' : rowIn i.rows p = none := hi
    simp only [hi, hi', List.foldl_nil] at hr
    exact hafter_row r (by simpa [hi] using hr)
  | some o =>
    have hi' : rowIn i.rows p = some o := hi
    simp only [hi, hi'] at hr
    by_cases hcont : (!(rowsWritten rowPart).contains p) = true
    · simp only [hcont, ↓reduceIte] at hr
      cases hmid : (if p ∈ scope then rowWrites correct env now p (some o) (settle correct env s.view after p) else []).foldl stored i.rowAt p with
      | none =>
        have hnone : ∀ (ws : List Write) (f : Path → Option FileRow),
            (∀ w ∈ ws, ∃ q n t, w = .link q n t) → f p = none → ws.foldl stored f p = none := by
          intro ws
          induction ws with
          | nil => intro f _ hf; exact hf
          | cons w ws ihw =>
            intro f hall hf
            simp only [List.foldl_cons]
            apply ihw _ (fun w' hw' => hall w' (List.mem_cons_of_mem _ hw'))
            obtain ⟨q, n, t, rfl⟩ := hall w (List.mem_cons_self ..)
            simp [stored, hf]
        have heq := hnone (linkWrites correct env was now moved o) _ (fun w hw => by
          unfold linkWrites at hw
          rw [List.mem_flatten] at hw
          obtain ⟨l, hl, hwl⟩ := hw
          rw [List.mem_map] at hl
          obtain ⟨x, _, rfl⟩ := hl
          dsimp only at hwl
          split at hwl
          · simp at hwl
          · rw [List.mem_singleton] at hwl; subst hwl; exact ⟨o.path, x.2, _, rfl⟩) hmid
        rw [heq] at hr; cases hr
      | some o1 =>
        obtain ⟨o', ho', hs'⟩ := linkWrites_preserves_stale (r := o) hmid
        rw [ho'] at hr
        cases hr
        exact hs'.trans (hafter_row o1 (by simpa [hi] using hmid))
    · simp only [hcont, Bool.false_eq_true, ↓reduceIte, List.foldl_nil] at hr
      exact hafter_row r (by simpa [hi] using hr)

theorem coreWF_step {env : Env} {i : Index} (hw : CoreWF env i) (s : Step) :
    CoreWF env (stepWith correct env i s).index := by
  cases hm : s.msg with
  | rootLost =>
    simp [stepWith, hm, correct, quiet]
    exact hw
  | _ =>
    have hstep : stepWith correct env i s = refresh correct env i s := by
      unfold stepWith; rw [hm]
    rw [hstep]
    refine {
      table_nodup := by unfold refresh; dsimp only; rw [prune_correct, filesWith_correct]; exact keys_files_nodup _
      table_files := by unfold refresh; dsimp only; rw [prune_correct, filesWith_correct]; exact fun e he => (mem_files he).2
      folders_nodup := by unfold refresh; simp only [correct, Bool.false_eq_true, ↓reduceIte]; exact foldersIn_nodup _
      folders_wanted := by unfold refresh; simp only [correct, Bool.false_eq_true, ↓reduceIte]; exact fun f hf => mem_foldersIn_wanted hf
      disjoint := by
        unfold refresh
        dsimp only
        rw [prune_correct, filesWith_correct]
        have hdf : correct.dropsFolders = false := rfl
        simp only [hdf, Bool.false_eq_true, ↓reduceIte]
        exact fun p h1 h2 => files_folders_disjoint _ p h1 h2
      mem_nodup := by unfold refresh; exact gather_nodup ..
      mem_holds := by unfold refresh; dsimp only; rw [prune_correct, filesWith_correct]; exact fun ino h => gather_holds h
      mem_not_borrowed_online := by unfold refresh; dsimp only; rw [prune_correct, filesWith_correct]; exact fun ino k hk hb => gather_not_borrowed_online hk hb
      paths_nodup := by unfold refresh; exact foldl_applyWrite_paths_nodup hw.paths_nodup _
      blocked_stale := coreWF_blocked_stale_step hw s
    }

theorem coreWF_run (env : Env) (steps : List Step) : CoreWF env (run correct env steps) := by
  have h : ∀ (steps : List Step) (i : Index), CoreWF env i → CoreWF env (runFrom correct env i steps) := by
    intro steps
    induction steps with
    | nil => intro i hw; exact hw
    | cons s rest ih => intro i hw; exact ih _ (coreWF_step hw s)
  exact h steps .empty (coreWF_empty env)

theorem follows_messages_proof : FollowsMessages correct := by
  intro env steps s p
  rw [run_snoc]
  have hwi := coreWF_run env steps
  have hwj := coreWF_step hwi s
  refine ⟨hwj.table_nodup, hwj.folders_nodup, ?_, ?_, ?_, ?_⟩
  · cases hm : s.msg with
    | rootLost => simp [stepWith, hm, correct, quiet, told]
    | _ =>
      have hstep : stepWith correct env (run correct env steps) s = refresh correct env (run correct env steps) s := by
        unfold stepWith; rw [hm]
      rw [hstep]
      unfold refresh; dsimp only; rw [prune_correct, filesWith_correct]
      have h := (nextEntries_find_correct hwi.table_files hwi.folders_wanted hwi.disjoint s p).1
      rw [hm] at h
      exact h
  · cases hm : s.msg with
    | rootLost => simp [stepWith, hm, correct, quiet, told]
    | _ =>
      have hstep : stepWith correct env (run correct env steps) s = refresh correct env (run correct env steps) s := by
        unfold stepWith; rw [hm]
      rw [hstep]
      unfold refresh; dsimp only
      have hdf : correct.dropsFolders = false := rfl
      simp only [hdf, Bool.false_eq_true, ↓reduceIte]
      have h := (nextEntries_find_correct hwi.table_files hwi.folders_wanted hwi.disjoint s p).2
      rw [hm] at h
      exact h
  · cases hm : s.msg with
    | rootLost => simp [stepWith, hm, correct, quiet]
    | _ =>
      have hstep : stepWith correct env (run correct env steps) s = refresh correct env (run correct env steps) s := by
        unfold stepWith; rw [hm]
      rw [hstep]
      unfold refresh; dsimp only
      have hnu := nextUnreadable_correct env (run correct env steps) s.msg
      rw [hnu, hm]
  · intro u hu hpre
    have hb : blocked (stepWith correct env (run correct env steps) s).index.unreadable p = true :=
      List.any_eq_true.2 ⟨u, hu, List.isPrefixOf_iff_prefix.2 hpre⟩
    cases hr : (stepWith correct env (run correct env steps) s).index.rowAt p with
    | none => rfl
    | some r => simp [hwj.blocked_stale p r hr hb]

end AnthologyIndex
