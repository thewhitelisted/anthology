import AnthologyIndex.IndexWFProofs

namespace AnthologyIndex

open AnthologyWatch (Path Meta Table find keys inoAt wanted dedup
  find_none_iff find_some_mem find_of_mem find_cons find_append find_filter_key
  mem_dedup nodup_dedup)

def toRecalled (k : Known) : Recalled := ⟨k.since, k.content, k.borrowed⟩

def betterRec (x y : Path × Recalled) : Bool :=
  decide (y.2.since < x.2.since) || (y.2.since == x.2.since && decide (x.1 ≤ y.1))

theorem path_le_refl (p : Path) : p ≤ p := by
  intro h
  induction p with
  | nil => cases h
  | cons a as ih =>
    cases h with
    | rel hlt => exact Nat.lt_irrefl a hlt
    | cons htail => exact ih htail

theorem path_lt_irrefl (p : Path) : ¬ (p < p) := path_le_refl p

theorem list_snoc_ind {α : Type} {P : List α → Prop} (h0 : P [])
    (hs : ∀ (xs : List α) (x : α), P xs → P (xs ++ [x])) (l : List α) : P l := by
  have h : ∀ (r : List α), P r.reverse := by
    intro r
    induction r with
    | nil => exact h0
    | cons x xs ih => rw [List.reverse_cons]; exact hs xs.reverse x ih
  simpa using h l.reverse

theorem path_lt_trans {a b c : Path} (h1 : a < b) (h2 : b < c) : a < c := by
  induction a generalizing b c with
  | nil =>
    cases h1
    cases h2 with
    | rel _ => exact List.Lex.nil
    | cons _ => exact List.Lex.nil
  | cons x xs ih =>
    cases h1 with
    | rel hxy =>
      cases h2 with
      | rel hyz => exact List.Lex.rel (Nat.lt_trans hxy hyz)
      | cons _ => exact List.Lex.rel hxy
    | cons hxt =>
      cases h2 with
      | rel hyz => exact List.Lex.rel hyz
      | cons hyt => exact List.Lex.cons (ih hxt hyt)

theorem path_lt_trichotomy (a b : Path) : a < b ∨ a = b ∨ b < a := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inl List.Lex.nil
  | cons x xs ih =>
    cases b with
    | nil => exact Or.inr (Or.inr List.Lex.nil)
    | cons y ys =>
      rcases Nat.lt_trichotomy x y with hxy | rfl | hyx
      · exact Or.inl (List.Lex.rel hxy)
      · rcases ih ys with h1 | rfl | h2
        · exact Or.inl (List.Lex.cons h1)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (List.Lex.cons h2))
      · exact Or.inr (Or.inr (List.Lex.rel hyx))

theorem path_le_total (a b : Path) : a ≤ b ∨ b ≤ a := by
  rcases path_lt_trichotomy a b with h1 | rfl | h2
  · left; intro h; exact path_lt_irrefl a (path_lt_trans h1 h)
  · left; exact path_le_refl a
  · right; intro h; exact path_lt_irrefl b (path_lt_trans h2 h)

theorem path_le_trans {a b c : Path} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  intro hca
  rcases path_lt_trichotomy a b with hab | rfl | hba
  · exact h2 (path_lt_trans hca hab)
  · exact h2 hca
  · exact h1 hba

theorem path_le_antisymm {a b : Path} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rcases path_lt_trichotomy a b with hab | rfl | hba
  · exact absurd hab h2
  · rfl
  · exact absurd hba h1

theorem betterRec_refl (x : Path × Recalled) : betterRec x x = true := by
  simp [betterRec]

theorem betterRec_total (x y : Path × Recalled) : betterRec x y = true ∨ betterRec y x = true := by
  unfold betterRec
  rcases Nat.lt_trichotomy x.2.since y.2.since with h | h | h
  · right; simp [h]
  · rcases path_le_total x.1 y.1 with hp | hp
    · left; simp [h, hp]
    · right; simp [h, hp]
  · left; simp [h]

theorem betterRec_trans {x y z : Path × Recalled} (h1 : betterRec x y = true)
    (h2 : betterRec y z = true) : betterRec x z = true := by
  unfold betterRec at h1 h2 ⊢
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
  rcases h1 with h1 | ⟨h1s, h1p⟩ <;> rcases h2 with h2 | ⟨h2s, h2p⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨by omega, path_le_trans h1p h2p⟩

theorem betterRec_antisymm {x y : Path × Recalled} (h1 : betterRec x y = true)
    (h2 : betterRec y x = true) : x.1 = y.1 := by
  unfold betterRec at h1 h2
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h1 h2
  rcases h1 with h1 | ⟨h1s, h1p⟩ <;> rcases h2 with h2 | ⟨h2s, h2p⟩
  · omega
  · omega
  · omega
  · exact path_le_antisymm h1p h2p

theorem newest_map_toRecalled (xs : List (Path × Known)) :
    (newest correct xs).map (fun x => (x.1, toRecalled x.2)) =
      (xs.map (fun x => (x.1, toRecalled x.2))).foldr (fun x acc =>
        match acc with
        | none => some x
        | some y => if betterRec x y then some x else some y) none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold newest
    rw [List.map_cons, List.foldr_cons, ← ih]
    cases newest correct xs with
    | none => rfl
    | some y =>
      simp only [Option.map_some, correct, Bool.true_and, Bool.not_true, Bool.false_or, betterRec, toRecalled]
      by_cases h1 : y.2.since < x.2.since
      · simp [h1]
      · by_cases h2 : x.2.since = y.2.since
        · have hlt : ¬ y.2.since < x.2.since := h1
          have hbe1 : (x.2.since == y.2.since) = true := beq_iff_eq.2 h2
          have hbe2 : (y.2.since == x.2.since) = true := beq_iff_eq.2 h2.symm
          simp only [hlt, decide_false, Bool.false_or, hbe1, hbe2, Bool.true_and]
          by_cases h3 : x.1 ≤ y.1 <;> simp [h3]
        · have h2' : y.2.since ≠ x.2.since := Ne.symm h2
          simp [h1, h2, h2']

theorem newest_eq_latest {xs : List (Path × Known)} (hnd : (xs.map (·.1)).Nodup) :
    ((newest correct xs).map (·.2)).map toRecalled =
      latest (xs.map (fun x => (x.1, toRecalled x.2))) := by
  have hfold : ∀ (ys : List (Path × Recalled)), (ys.map (·.1)).Nodup →
      (ys.foldr (fun x acc => match acc with
        | none => some x
        | some y => if betterRec x y then some x else some y) none).map (·.2) = latest ys := by
    intro ys hynd
    let pick := ys.foldr (fun x acc => match acc with
      | none => some x
      | some y => if betterRec x y then some x else some y) none
    have hprop : ∀ (zs : List (Path × Recalled)),
        match zs.foldr (fun x acc => match acc with
          | none => some x
          | some y => if betterRec x y then some x else some y) none with
        | none => zs = []
        | some m => m ∈ zs ∧ ∀ y ∈ zs, betterRec m y = true := by
      intro zs
      induction zs with
      | nil => rfl
      | cons a as ih =>
        rw [List.foldr_cons]
        cases hrec : as.foldr (fun x acc => match acc with
          | none => some x
          | some y => if betterRec x y then some x else some y) none with
        | none =>
          rw [hrec] at ih
          have has : as = [] := ih
          subst has
          refine ⟨List.mem_cons_self .., fun y hy => ?_⟩
          rw [List.mem_singleton] at hy; rw [hy]; exact betterRec_refl a
        | some m =>
          rw [hrec] at ih
          by_cases hb : betterRec a m = true
          · simp only [hb, ↓reduceIte]
            refine ⟨List.mem_cons_self .., fun y hy => ?_⟩
            rcases List.mem_cons.1 hy with hy | hy
            · rw [hy]; exact betterRec_refl a
            · exact betterRec_trans hb (ih.2 y hy)
          · simp only [hb, Bool.false_eq_true, ↓reduceIte]
            refine ⟨List.mem_cons_of_mem a ih.1, fun y hy => ?_⟩
            rcases List.mem_cons.1 hy with hy | hy
            · rw [hy]
              rcases betterRec_total a m with h1 | h2
              · exact absurd h1 hb
              · exact h2
            · exact ih.2 y hy
    have hp := hprop ys
    unfold latest
    cases hpick : ys.foldr (fun x acc => match acc with
        | none => some x
        | some y => if betterRec x y then some x else some y) none with
    | none =>
      rw [hpick] at hp; subst hp; rfl
    | some m =>
      rw [hpick] at hp
      have hm_all : ys.all (fun y => betterRec m y) = true := List.all_eq_true.2 hp.2
      cases hf : ys.find? (fun x => ys.all (fun y =>
          decide (y.2.since < x.2.since) || (y.2.since == x.2.since && decide (x.1 ≤ y.1)))) with
      | none =>
        have hbad := List.find?_eq_none.1 hf m hp.1
        exact absurd hm_all hbad
      | some w =>
        have hwm := List.mem_of_find?_eq_some hf
        have hwa : ∀ y ∈ ys, betterRec w y = true := by
          have := List.find?_some hf
          exact List.all_eq_true.1 this
        have hp_eq : w.1 = m.1 := betterRec_antisymm (hwa m hp.1) (hp.2 w hwm)
        have hwm_eq : w = m := by
          have h1 : ∀ (zs : List (Path × Recalled)) (a b : Path × Recalled),
              (zs.map (·.1)).Nodup → a ∈ zs → b ∈ zs → a.1 = b.1 → a = b := by
            intro zs
            induction zs with
            | nil => intro _ _ _ h; cases h
            | cons z zs ih =>
              intro a b hnd' ha hb hab
              simp only [List.map_cons, List.nodup_cons] at hnd'
              rcases List.mem_cons.1 ha with hza | ha'
              · subst hza
                rcases List.mem_cons.1 hb with hzb | hb'
                · exact hzb.symm
                · exact absurd (List.mem_map.2 ⟨b, hb', hab.symm⟩) hnd'.1
              · rcases List.mem_cons.1 hb with hzb | hb'
                · subst hzb
                  exact absurd (List.mem_map.2 ⟨a, ha', hab⟩) hnd'.1
                · exact ih a b hnd'.2 ha' hb' hab
          exact h1 ys w m hynd hwm hp.1 hp_eq
        rw [hwm_eq]
  have hmap_nd : ((xs.map (fun x => (x.1, toRecalled x.2))).map (·.1)).Nodup := by
    have heq : (xs.map (fun x => (x.1, toRecalled x.2))).map (·.1) = xs.map (·.1) := by
      rw [List.map_map]; rfl
    rw [heq]; exact hnd
  have h1 := hfold (xs.map (fun x => (x.1, toRecalled x.2))) hmap_nd
  rw [← newest_map_toRecalled] at h1
  rw [← h1]
  cases newest correct xs <;> rfl

theorem nodup_fst_filterMap_table {t : Table} (hnd : (keys t).Nodup) {α : Type}
    (g : Path × Meta → Option α) :
    ((t.filterMap (fun e => (g e).map (fun v => (e.1, v)))).map (·.1)).Nodup := by
  have hmap : (t.filterMap (fun e => (g e).map (fun v => (e.1, v)))).map (·.1) =
      (t.filter (fun e => (g e).isSome)).map (·.1) := by
    clear hnd
    induction t with
    | nil => rfl
    | cons e es ih =>
      rw [List.filterMap_cons, List.filter_cons]
      cases g e
      · simp [ih]
      · simp [ih]
  rw [hmap]
  have hsub : ((t.filter (fun e => (g e).isSome)).map (·.1)).Sublist (keys t) := by
    clear hnd hmap
    induction t with
    | nil => exact List.Sublist.slnil
    | cons e es ih =>
      rw [List.filter_cons]
      by_cases hg : (g e).isSome = true
      · simp only [hg, ↓reduceIte, List.map_cons, keys]; exact List.Sublist.cons_cons _ ih
      · simp only [hg, Bool.false_eq_true, ↓reduceIte, keys]; exact List.Sublist.cons _ ih
  exact hnd.sublist hsub

def readSights (s : Step) (rs : List Path) : List Sight :=
  rs.filterMap (fun p => (lookup s.view p).map (fun e => ⟨s.now, e.stat, e.content⟩))

theorem foldl_look_recalled (env : Env) (u : List Path) (s : Step) (es : Table) (acc : Looked) (ino : Nat) :
    match (readSights s (es.foldl (look correct env u s) acc).reads).reverse.find? (fun l => l.stat.ino == ino) with
    | some l =>
      match (readSights s acc.reads).reverse.find? (fun l => l.stat.ino == ino) with
      | some _ =>
        ((readSights s (es.foldl (look correct env u s) acc).reads).reverse.find? (fun l => l.stat.ino == ino) =
          (readSights s acc.reads).reverse.find? (fun l => l.stat.ino == ino) ∧
          knownOf (es.foldl (look correct env u s) acc).memory ino = knownOf acc.memory ino) ∨
        (knownOf (es.foldl (look correct env u s) acc).memory ino).map toRecalled = some ⟨l.since, l.content, false⟩
      | none =>
        (knownOf (es.foldl (look correct env u s) acc).memory ino).map toRecalled = some ⟨l.since, l.content, false⟩
    | none =>
      (readSights s acc.reads).reverse.find? (fun l => l.stat.ino == ino) = none ∧
      knownOf (es.foldl (look correct env u s) acc).memory ino = knownOf acc.memory ino := by
  have hgen : ∀ (es : Table) (acc : Looked),
      ∃ extra : List Sight,
        readSights s (es.foldl (look correct env u s) acc).reads = readSights s acc.reads ++ extra ∧
        match extra.reverse.find? (fun l => l.stat.ino == ino) with
        | some l => (knownOf (es.foldl (look correct env u s) acc).memory ino).map toRecalled =
            some ⟨l.since, l.content, false⟩
        | none => knownOf (es.foldl (look correct env u s) acc).memory ino = knownOf acc.memory ino := by
    intro es
    induction es with
    | nil =>
      intro acc
      exact ⟨[], by simp, rfl⟩
    | cons e es ih =>
      intro acc
      simp only [List.foldl_cons]
      have h1 : ∃ step : List Sight,
          readSights s (look correct env u s acc e).reads = readSights s acc.reads ++ step ∧
          match step.reverse.find? (fun l => l.stat.ino == ino) with
          | some l => (knownOf (look correct env u s acc e).memory ino).map toRecalled =
              some ⟨l.since, l.content, false⟩
          | none => knownOf (look correct env u s acc e).memory ino = knownOf acc.memory ino := by
        unfold look
        split
        · exact ⟨[], by simp, rfl⟩
        · cases hl : lookup s.view e.1 with
          | none => exact ⟨[], by simp, rfl⟩
          | some f =>
            simp only
            split <;> rename_i hfit
            · have hfstat : f.stat = e.2 := by simpa [correct] using hfit
              refine ⟨[⟨s.now, f.stat, f.content⟩], ?_, ?_⟩
              · unfold readSights
                rw [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hl]
                rfl
              · simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.find?_cons, hfstat]
                by_cases he : e.2.ino = ino
                · subst he; simp [knownOf_learn, toRecalled]
                · simp [beq_false_of_ne he, knownOf_learn, he]
            · exact ⟨[], by simp, rfl⟩
      obtain ⟨step, hstep_rs, hstep_mem⟩ := h1
      obtain ⟨extra, hextra_rs, hextra_mem⟩ := ih (look correct env u s acc e)
      refine ⟨step ++ extra, by rw [hextra_rs, hstep_rs, List.append_assoc], ?_⟩
      rw [List.reverse_append, List.find?_append]
      cases he : extra.reverse.find? (fun l => l.stat.ino == ino) with
      | some l =>
        rw [he] at hextra_mem
        simpa using hextra_mem
      | none =>
        rw [he] at hextra_mem
        simp only [Option.none_or]
        cases hs : step.reverse.find? (fun l => l.stat.ino == ino) with
        | some l =>
          rw [hs] at hstep_mem
          rw [hextra_mem]
          exact hstep_mem
        | none =>
          rw [hs] at hstep_mem
          exact hextra_mem.trans hstep_mem
  obtain ⟨extra, hrs, hmem⟩ := hgen es acc
  rw [hrs, List.reverse_append, List.find?_append]
  cases he : extra.reverse.find? (fun l => l.stat.ino == ino) with
  | some l =>
    rw [he] at hmem
    simp only [Option.some_or]
    cases (readSights s acc.reads).reverse.find? (fun l => l.stat.ino == ino) with
    | none => exact hmem
    | some _ => exact Or.inr hmem
  | none =>
    rw [he] at hmem
    simp only [Option.none_or]
    cases hf : (readSights s acc.reads).reverse.find? (fun l => l.stat.ino == ino) with
    | none => exact ⟨rfl, hmem⟩
    | some l => exact Or.inl ⟨trivial, hmem⟩

theorem gather_recalled {env : Env} {i : Index} {new : Table} {u : List Path} {s : Step}
    (ino : Nat) :
    let out := refresh correct env i s
    new = out.index.table →
    u = out.index.unreadable →
    if holds new ino = false then
      knownOf out.index.memory ino = none
    else
      match (learnedIn s out).reverse.find? (fun l => l.stat.ino == ino) with
      | some l => (knownOf out.index.memory ino).map toRecalled = some ⟨l.since, l.content, false⟩
      | none => (knownOf out.index.memory ino).map toRecalled =
          (carriedWith correct env i.table new i.memory ino).map toRecalled := by
  intro out hnew hu
  subst hnew hu
  by_cases hh : holds out.index.table ino = false
  · simp only [hh, ↓reduceIte]
    have htbl : out.index.table = files (nextEntries correct i s) := by
      unfold out refresh; dsimp only; rw [prune_correct, filesWith_correct]
    rw [htbl] at hh
    unfold out refresh; dsimp only; rw [prune_correct, filesWith_correct]
    exact gather_holds hh
  · have hht : holds out.index.table ino = true := by
      cases h' : holds out.index.table ino <;> simp_all
    simp only [hht, Bool.true_eq_false, ↓reduceIte]
    have hout_mem : out.index.memory = (gather correct env i out.index.table out.index.unreadable s).memory := rfl
    have hout_reads : out.reads = (gather correct env i out.index.table out.index.unreadable s).reads := rfl
    let carried := carryAll correct env i.table out.index.table i.memory
    let doubted := doubtNamed correct env s.msg out.index.table carried
    let start := recordWritten correct env out.index.table doubted s.msg
    let es := out.index.table.filter (fun e => listedWith correct env s.view e.1)
    have hmem_eq : out.index.memory = (es.foldl (look correct env out.index.unreadable s) ⟨start, []⟩).memory := by
      rw [hout_mem]; unfold gather restoreDoubted; simp [correct, carried, doubted, start, es]
    have hreads_eq : out.reads = (es.foldl (look correct env out.index.unreadable s) ⟨start, []⟩).reads := by
      rw [hout_reads]; unfold gather; rfl
    have hfl := foldl_look_recalled env out.index.unreadable s es ⟨start, []⟩ ino
    have hacc_empty : (readSights s []).reverse.find? (fun l => l.stat.ino == ino) = none := rfl
    rw [hacc_empty] at hfl
    have hlearned : learnedIn s out = ownSight out.index s.msg ++ readSights s out.reads := rfl
    rw [hlearned, List.reverse_append, List.find?_append, hreads_eq]
    cases hrf : (readSights s (es.foldl (look correct env out.index.unreadable s) ⟨start, []⟩).reads).reverse.find?
        (fun l => l.stat.ino == ino) with
    | some l =>
      rw [hrf] at hfl
      rw [hmem_eq]
      exact hfl
    | none =>
      rw [hrf] at hfl
      simp only [Option.none_or]
      rw [hmem_eq, hfl.2]
      have hdoubted_rec : (knownOf doubted ino).map toRecalled =
          (carriedWith correct env i.table out.index.table i.memory ino).map toRecalled := by
        simp only [doubted, knownOf_doubtNamed, carried, knownOf_carryAll, hht, ↓reduceIte]
        cases carriedWith correct env i.table out.index.table i.memory ino with
        | none => rfl
        | some k =>
          simp only [Option.map_some]
          split
          · unfold unlessRacy; split <;> rfl
          · rfl
      cases hm : s.msg with
      | own rs w =>
        cases w with
        | none =>
          simp only [ownSight, List.reverse_nil, List.find?_nil]
          simpa [start, hm, recordWritten] using hdoubted_rec
        | some w =>
          simp only [ownSight]
          cases hf : find out.index.table w.path with
          | none =>
            simp only [Option.map_none, Option.toList_none, List.reverse_nil, List.find?_nil]
            have hstart : start = doubted := by simp [start, hm, recordWritten, hf]
            rw [hstart]; exact hdoubted_rec
          | some m =>
            simp only [Option.map_some, Option.toList_some, List.reverse_cons, List.reverse_nil,
              List.nil_append, List.find?_cons]
            have hstart : start = learn doubted m.ino (unlessRacy correct env ⟨some m, w.content, w.since, false⟩) := by
              simp only [start, hm, recordWritten, hf]
              cases w.what <;> rfl
            rw [hstart, knownOf_learn]
            by_cases hmi : m.ino = ino
            · subst hmi
              simp only [beq_self_eq_true, ↓reduceIte, Option.map_some]
              unfold unlessRacy
              by_cases hr : (correct.racyClean && racy env ⟨some m, w.content, w.since, false⟩) = true
              · simp [hr, toRecalled]
              · simp [hr, toRecalled]
            · simp only [beq_false_of_ne hmi, ↓reduceIte, hmi, List.find?_nil]
              exact hdoubted_rec
      | _ =>
        simp only [ownSight, List.reverse_nil, List.find?_nil]
        have hstart : start = doubted := by simp [start, hm, recordWritten]
        rw [hstart]; exact hdoubted_rec

theorem moments_append (cfg : Config) (env : Env) (i : Index) (a b : List Step) :
    moments cfg env i (a ++ b) = moments cfg env i a ++ moments cfg env (runFrom cfg env i a) b := by
  induction a generalizing i with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.cons_append, moments]
    rw [ih]
    rfl

theorem moments_snoc (cfg : Config) (env : Env) (steps : List Step) (s : Step) :
    (moments cfg env .empty (steps ++ [s])).reverse =
      ⟨(stepWith cfg env (run cfg env steps) s).index.table,
        learnedIn s (stepWith cfg env (run cfg env steps) s)⟩ ::
      (moments cfg env .empty steps).reverse := by
  rw [moments_append]
  simp [moments, run]

theorem moments_head_table (cfg : Config) (env : Env) (steps : List Step) :
    (((moments cfg env .empty steps).reverse.head?).map (·.table)).getD [] =
      (run cfg env steps).table := by
  refine list_snoc_ind (P := fun st => (((moments cfg env .empty st).reverse.head?).map (·.table)).getD [] = (run cfg env st).table)
    rfl (fun steps s _ => ?_) steps
  rw [moments_snoc, run_snoc]
  rfl

theorem memory_eq_remembered (env : Env) (steps : List Step) (ino : Nat) :
    (knownOf (run correct env steps).memory ino).map toRecalled =
      remembered env (moments correct env .empty steps).reverse ino := by
  revert ino
  refine list_snoc_ind (P := fun st => ∀ ino, (knownOf (run correct env st).memory ino).map toRecalled =
      remembered env (moments correct env .empty st).reverse ino)
    (fun _ => rfl) (fun steps s ih ino => ?_) steps
  · rw [run_snoc, moments_snoc]
    have hwi := coreWF_run env steps
    have hwj := coreWF_step hwi s
    let i := run correct env steps
    let out := stepWith correct env i s
    let j := out.index
    have hbefore : (((moments correct env .empty steps).reverse.head?).map (·.table)).getD [] = i.table :=
      moments_head_table correct env steps
    cases hm : s.msg with
    | rootLost =>
      have hout : out = quiet i := by simp [out, stepWith, hm, correct]
      have hj : j = i := by simp [j, hout, quiet]
      have hlearned : learnedIn s out = [] := by simp [learnedIn, ownSight, hm, hout, quiet]
      change (knownOf j.memory ino).map toRecalled = remembered env (⟨j.table, learnedIn s out⟩ :: _) ino
      rw [hj, hlearned]
      unfold remembered
      simp only [hbefore, List.reverse_nil, List.find?_nil]
      by_cases hh : holds i.table ino = true
      · simp only [hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [← ih ino]
        have hself : i.table.filterMap (fun e =>
            if e.2.ino != ino then none
            else (inoAt i.table e.1).bind (fun o =>
              if o = ino then none else
                (((remembered env (moments correct env .empty steps).reverse o).map (fun r =>
                  { r with borrowed := r.borrowed || holds i.table o || true })).filter
                  (fun r => !r.borrowed || !onlineOnlyIn env i.table ino)).map (fun r => (e.1, r)))) = [] := by
          apply List.filterMap_eq_nil_iff.2
          intro e he
          by_cases hei : e.2.ino = ino
          · have hino : inoAt i.table e.1 = some ino := by
              unfold inoAt
              rw [find_of_mem hwi.table_nodup he]
              simp [hei]
            simp [hei, hino]
          · simp [bne_iff_ne.2 hei]
        rw [hself]
        simp only [latest, List.find?_nil, Option.map_none]
        cases hk : knownOf i.memory ino with
        | none => rfl
        | some k =>
          simp only [Option.map_some, Option.filter_some, toRecalled]
          have hall : (!k.borrowed || !onlineOnlyIn env i.table ino) = true := by
            cases hb : k.borrowed with
            | false => rfl
            | true =>
              have hon : onlineOnlyIn env i.table ino = false := hwi.mem_not_borrowed_online ino k hk hb
              simp [hon]
          simp [hall]
      · have hhf : holds i.table ino = false := by cases h' : holds i.table ino <;> simp_all
        simp only [hhf, Bool.not_false, ↓reduceIte]
        rw [hwi.mem_holds ino hhf]; rfl
    | _ =>
      have hmsg : s.msg ≠ .rootLost := by rw [hm]; intro h; cases h
      have hstep : out = refresh correct env i s := by unfold out stepWith; rw [hm]
      have hgr := gather_recalled (i := i) (new := j.table) (u := j.unreadable) (s := s) ino
        (by change j.table = (refresh correct env i s).index.table; rw [← hstep])
        (by change j.unreadable = (refresh correct env i s).index.unreadable; rw [← hstep])
      rw [← hstep] at hgr
      change (knownOf j.memory ino).map toRecalled = remembered env (⟨j.table, learnedIn s out⟩ :: _) ino
      unfold remembered
      simp only [hbefore]
      by_cases hh : holds j.table ino = false
      · simp only [hh, ↓reduceIte] at hgr
        simp only [hh, Bool.not_false, ↓reduceIte]
        rw [hgr]; rfl
      · have hht : holds j.table ino = true := by cases h' : holds j.table ino <;> simp_all
        simp only [hht, Bool.true_eq_false, ↓reduceIte] at hgr
        simp only [hht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hfind : (learnedIn s out).reverse.find? (fun l => l.stat.ino == ino) with
        | some l =>
          rw [hfind] at hgr
          exact hgr
        | none =>
          rw [hfind] at hgr
          rw [hgr]
          have hcarry : carriedWith correct env i.table j.table i.memory ino =
              (ownKnown correct env j.table i.memory ino).or
                (inheritedWith correct env i.table j.table i.memory ino) := rfl
          rw [hcarry]
          have hown : (ownKnown correct env j.table i.memory ino).map toRecalled =
              (remembered env (moments correct env .empty steps).reverse ino).filter
                (fun r => !r.borrowed || !onlineOnlyIn env j.table ino) := by
            rw [← ih ino]
            unfold ownKnown
            cases knownOf i.memory ino with
            | none => rfl
            | some k =>
              simp only [Option.filter_some, Option.map_some, correct, Bool.not_false, Bool.and_true,
                toRecalled]
              cases hb : k.borrowed <;> cases onlineOnlyIn env j.table ino <;> simp [hb, toRecalled]
          cases hok : ownKnown correct env j.table i.memory ino with
          | some k =>
            rw [hok] at hown
            simp only [Option.some_or, Option.map_some] at hown ⊢
            rw [← hown]; rfl
          | none =>
            rw [hok] at hown
            simp only [Option.none_or, Option.map_none] at hown ⊢
            rw [← hown, Option.none_or]
            unfold inheritedWith
            let xs := j.table.filterMap (fun e =>
              if e.2.ino != ino then none
              else (inoAt i.table e.1).bind (fun o =>
                (handedOver correct env i.table j.table i.memory o ino).map (fun k => (e.1, k))))
            have hxs_nd : (xs.map (·.1)).Nodup := by
              have hfm : xs = j.table.filterMap (fun e =>
                  ((if e.2.ino != ino then none
                    else (inoAt i.table e.1).bind (fun o =>
                      handedOver correct env i.table j.table i.memory o ino)).map (fun k => (e.1, k)))) := by
                apply congrFun (congrArg List.filterMap ?_) j.table
                funext e
                by_cases hei : e.2.ino = ino
                · simp only [hei, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                  cases inoAt i.table e.1 <;> rfl
                · simp [bne_iff_ne.2 hei]
              rw [hfm]
              exact nodup_fst_filterMap_table hwj.table_nodup _
            rw [newest_eq_latest hxs_nd]
            congr 1
            have hmap_xs : xs.map (fun x => (x.1, toRecalled x.2)) =
                j.table.filterMap (fun e =>
                  if e.2.ino != ino then none
                  else (inoAt i.table e.1).bind (fun o =>
                    if o = ino then none
                    else (((remembered env (moments correct env .empty steps).reverse o).map (fun r =>
                      { r with borrowed := r.borrowed || holds j.table o || holds i.table ino })).filter
                      (fun r => !r.borrowed || !onlineOnlyIn env j.table ino)).map (fun r => (e.1, r)))) := by
              simp only [xs, List.map_filterMap]
              apply congrFun (congrArg List.filterMap ?_) j.table
              funext e
              by_cases hei : e.2.ino = ino
              · simp only [hei, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                cases inoAt i.table e.1 with
                | none => rfl
                | some o =>
                  simp only [Option.bind_some]
                  by_cases hoi : o = ino
                  · subst hoi
                    simp only [↓reduceIte, handedOver, hok, Option.map_none]
                  · simp only [hoi, ↓reduceIte, handedOver, ← ih o]
                    cases knownOf i.memory o with
                    | none => rfl
                    | some k =>
                      have hto : correct.takeOver = .careful := rfl
                      simp only [Option.bind_some, Option.map_some, hto, toRecalled]
                      cases k.borrowed <;> cases holds j.table o <;>
                        cases holds i.table ino <;> cases onlineOnlyIn env j.table ino <;>
                        simp [Option.filter]
              · simp [bne_iff_ne.2 hei]
            exact hmap_xs

theorem remembers_last_read_proof : RemembersLastRead correct := by
  intro env steps ino
  unfold contentOf lastKnown
  rw [← memory_eq_remembered env steps ino]
  cases knownOf (run correct env steps).memory ino <;> rfl

theorem known_content_follows_file_proof : KnownContentFollowsFile correct := by
  intro env steps later ino c hl hc hlat p r hino hr
  obtain ⟨m, hf, hrc, _⟩ := rows_show_last_known_proof env (steps ++ later) p r hl hr
  have hm_ino : m.ino = ino := by
    unfold inoAt at hino
    rw [hf] at hino
    exact Option.some.inj hino
  rw [hrc, hm_ino, remembers_last_read_proof]
  unfold lastKnown
  have hbase : ∃ rec, remembered env (moments correct env .empty steps).reverse ino = some rec ∧
      rec.content = c ∧ (rec.borrowed = false ∨ borrowedBy (run correct env steps) ino = true) := by
    unfold contentOf at hc
    cases hk : knownOf (run correct env steps).memory ino with
    | none => simp [hk] at hc
    | some k =>
      simp only [hk, Option.map_some, Option.some.injEq] at hc
      have hrem := memory_eq_remembered env steps ino
      rw [hk] at hrem
      refine ⟨toRecalled k, hrem.symm, hc, ?_⟩
      cases hb : k.borrowed with
      | false => exact Or.inl hb
      | true => exact Or.inr (by simp [borrowedBy, hk, hb])
  obtain ⟨rec, hrec, hrecc, hrecb⟩ := hbase
  have hstep : ∀ (ms : List Moment) (earlier : List Moment),
      remembered env earlier ino = some rec →
      (∀ m ∈ ms, holds m.table ino = true ∧ (∀ l ∈ m.learned, l.stat.ino ≠ ino) ∧
        (borrowedBy (run correct env steps) ino = false ∨ onlineOnlyIn env m.table ino = false)) →
      remembered env (ms.reverse ++ earlier) ino = some rec := by
    intro ms
    refine list_snoc_ind (P := fun ms => ∀ earlier, remembered env earlier ino = some rec →
      (∀ m ∈ ms, holds m.table ino = true ∧ (∀ l ∈ m.learned, l.stat.ino ≠ ino) ∧
        (borrowedBy (run correct env steps) ino = false ∨ onlineOnlyIn env m.table ino = false)) →
      remembered env (ms.reverse ++ earlier) ino = some rec)
      (fun earlier hr0 _ => hr0) (fun ms m ih earlier hr0 hall => ?_) ms
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append]
    have hih := ih earlier hr0 (fun x hx => hall x (List.mem_append_left _ hx))
    have hm := hall m (List.mem_append_right _ (List.mem_singleton_self _))
    unfold remembered
    simp only [hm.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hnf : m.learned.reverse.find? (fun l => l.stat.ino == ino) = none := by
      rw [List.find?_eq_none]
      intro l hl
      rw [List.mem_reverse] at hl
      simp [hm.2.1 l hl]
    rw [hnf, hih]
    have hall_rec : (!rec.borrowed || !onlineOnlyIn env m.table ino) = true := by
      rcases hrecb with hb | hb
      · simp [hb]
      · rcases hm.2.2 with hf' | hon
        · rw [hb] at hf'; cases hf'
        · simp [hon]
    simp [hall_rec]
  rw [moments_append, List.reverse_append]
  have hrf : runFrom correct env .empty steps = run correct env steps := rfl
  rw [hrf, hstep (moments correct env (run correct env steps) later) (moments correct env .empty steps).reverse hrec hlat]
  simp [hrecc]

theorem replacement_inherits_proof : ReplacementInherits correct := by
  intro env steps s q old ino c
  dsimp only
  intro hiq hold hjq hunique htake hbrings hnotlearns
  have hwi := coreWF_run env steps
  have hwj := coreWF_step hwi s
  have hrem := memory_eq_remembered env (steps ++ [s]) ino
  rw [moments_snoc] at hrem
  have hbefore : (((moments correct env .empty steps).reverse.head?).map (·.table)).getD [] =
      (run correct env steps).table := moments_head_table correct env steps
  have hholds : holds (run correct env (steps ++ [s])).table ino = true := by
    unfold inoAt at hjq
    cases hf : find (run correct env (steps ++ [s])).table q with
    | none => simp [hf] at hjq
    | some m =>
      rw [hf] at hjq; cases hjq
      exact List.any_eq_true.2 ⟨(q, m), find_some_mem hf, by simp⟩
  have hnf : (learnedIn s (stepWith correct env (run correct env steps) s)).reverse.find?
      (fun l => l.stat.ino == ino) = none := by
    rw [List.find?_eq_none]
    intro l hl
    rw [List.mem_reverse] at hl
    unfold learns at hnotlearns
    rw [List.any_eq_false] at hnotlearns
    exact hnotlearns l hl
  have hown_none : ((remembered env (moments correct env .empty steps).reverse ino).filter
      (fun r => !r.borrowed || !onlineOnlyIn env (run correct env (steps ++ [s])).table ino)) = none := by
    rw [← memory_eq_remembered env steps ino]
    unfold bringsNothing contentOf borrowedBy at hbrings
    cases hk : knownOf (run correct env steps).memory ino with
    | none => rfl
    | some k =>
      simp only [hk, Option.map_some, Option.isNone_some, Bool.false_or, Option.any_some,
        Bool.and_eq_true] at hbrings
      simp [Option.filter_some, toRecalled, hbrings.1, hbrings.2]
  have hold_some : ∃ k, knownOf (run correct env steps).memory old = some k ∧ k.content = c := by
    unfold contentOf at hold
    cases hk : knownOf (run correct env steps).memory old with
    | none => simp [hk] at hold
    | some k => simp only [hk, Option.map_some, Option.some.injEq] at hold; exact ⟨k, rfl, hold⟩
  obtain ⟨kold, hkold, hkoldc⟩ := hold_some
  have hrem_old : remembered env (moments correct env .empty steps).reverse old = some (toRecalled kold) := by
    rw [← memory_eq_remembered env steps old, hkold]; rfl
  unfold mayTakeOver borrowedBy at htake
  simp only [hkold, Option.any_some, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at htake
  obtain ⟨hne, htake2⟩ := htake
  unfold remembered at hrem
  rw [run_snoc] at hholds hown_none htake2 ⊢
  simp only [hbefore, hholds, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnf, hown_none,
    Option.none_or] at hrem
  have hq_mem : ∃ m, (q, m) ∈ (stepWith correct env (run correct env steps) s).index.table ∧ m.ino = ino := by
    rw [run_snoc] at hjq
    unfold inoAt at hjq
    cases hf : find (stepWith correct env (run correct env steps) s).index.table q with
    | none => simp [hf] at hjq
    | some m => rw [hf] at hjq; cases hjq; exact ⟨m, find_some_mem hf, rfl⟩
  obtain ⟨mq, hqmem, hqm_ino⟩ := hq_mem
  let allowed (r : Recalled) : Bool := !r.borrowed || !onlineOnlyIn env (stepWith correct env (run correct env steps) s).index.table ino
  let rnew : Recalled := { toRecalled kold with borrowed := (toRecalled kold).borrowed || holds (stepWith correct env (run correct env steps) s).index.table old || holds (run correct env steps).table ino }
  have hallow : allowed rnew = true := by
    unfold allowed rnew toRecalled
    rcases htake2 with hon | ⟨⟨h1, h2⟩, h3⟩
    · simp [hon]
    · simp [h1, h2, h3]
  have hmem_cand : (q, rnew) ∈ (stepWith correct env (run correct env steps) s).index.table.filterMap (fun e =>
      if e.2.ino != ino then none
      else (inoAt (run correct env steps).table e.1).bind (fun o =>
        if o = ino then none
        else (((remembered env (moments correct env .empty steps).reverse o).map (fun r =>
          { r with borrowed := r.borrowed || holds (stepWith correct env (run correct env steps) s).index.table o || holds (run correct env steps).table ino })).filter
          allowed).map (fun r => (e.1, r)))) := by
    rw [List.mem_filterMap]
    refine ⟨(q, mq), hqmem, ?_⟩
    simp [hqm_ino, hiq, hne, hrem_old, hallow, rnew]
  have hall_eq : ∀ x ∈ (stepWith correct env (run correct env steps) s).index.table.filterMap (fun e =>
      if e.2.ino != ino then none
      else (inoAt (run correct env steps).table e.1).bind (fun o =>
        if o = ino then none
        else (((remembered env (moments correct env .empty steps).reverse o).map (fun r =>
          { r with borrowed := r.borrowed || holds (stepWith correct env (run correct env steps) s).index.table o || holds (run correct env steps).table ino })).filter
          allowed).map (fun r => (e.1, r)))), x = (q, rnew) := by
    intro x hx
    rw [List.mem_filterMap] at hx
    obtain ⟨e, he, hex⟩ := hx
    by_cases hei : e.2.ino = ino
    · have heq : e.1 = q := hunique e (by rw [run_snoc]; exact he) hei
      simp only [hei, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, heq, hiq, Option.bind_some,
        hne, hrem_old, Option.map_some, Option.filter_some] at hex
      have hallow' : allowed rnew = true := hallow
      change Option.map (fun r => (q, r)) (if allowed rnew = true then some rnew else none) = some x at hex
      rw [hallow'] at hex
      exact (Option.some.inj hex).symm
    · simp [bne_iff_ne.2 hei] at hex
  have hlat_eq : latest ((stepWith correct env (run correct env steps) s).index.table.filterMap (fun e =>
      if e.2.ino != ino then none
      else (inoAt (run correct env steps).table e.1).bind (fun o =>
        if o = ino then none
        else (((remembered env (moments correct env .empty steps).reverse o).map (fun r =>
          { r with borrowed := r.borrowed || holds (stepWith correct env (run correct env steps) s).index.table o || holds (run correct env steps).table ino })).filter
          allowed).map (fun r => (e.1, r))))) = some rnew := by
    unfold latest
    cases hf : List.find? _ _ with
    | none =>
      have hbad := List.find?_eq_none.1 hf (q, rnew) hmem_cand
      have hall_true : List.all _ _ = true := List.all_eq_true.2 (fun y hy => by
        rw [hall_eq y hy]; exact betterRec_refl (q, rnew))
      exact absurd hall_true hbad
    | some x =>
      have hx := hall_eq x (List.mem_of_find?_eq_some hf)
      simp [hx]
  rw [hlat_eq, run_snoc] at hrem
  unfold contentOf
  cases hk : knownOf (stepWith correct env (run correct env steps) s).index.memory ino with
  | none => rw [hk] at hrem; cases hrem
  | some k =>
    rw [hk] at hrem
    simp only [Option.map_some, Option.some.injEq] at hrem ⊢
    have := congrArg Recalled.content hrem
    simpa [toRecalled, rnew, hkoldc] using this

theorem never_indexed_is_name_only_proof : NeverIndexedIsNameOnly correct := by
  intro env steps s q ino r hl
  dsimp only
  intro hjq hbrings hnotlearns hall hr
  have hrem := memory_eq_remembered env (steps ++ [s]) ino
  rw [moments_snoc] at hrem
  have hbefore : (((moments correct env .empty steps).reverse.head?).map (·.table)).getD [] =
      (run correct env steps).table := moments_head_table correct env steps
  have hnf : (learnedIn s (stepWith correct env (run correct env steps) s)).reverse.find?
      (fun l => l.stat.ino == ino) = none := by
    rw [List.find?_eq_none]
    intro l hl
    rw [List.mem_reverse] at hl
    unfold learns at hnotlearns
    rw [List.any_eq_false] at hnotlearns
    exact hnotlearns l hl
  have hown_none : ((remembered env (moments correct env .empty steps).reverse ino).filter
      (fun r => !r.borrowed || !onlineOnlyIn env (run correct env (steps ++ [s])).table ino)) = none := by
    rw [← memory_eq_remembered env steps ino]
    unfold bringsNothing contentOf borrowedBy at hbrings
    cases hk : knownOf (run correct env steps).memory ino with
    | none => rfl
    | some k =>
      simp only [hk, Option.map_some, Option.isNone_some, Bool.false_or, Option.any_some,
        Bool.and_eq_true] at hbrings
      simp [Option.filter_some, toRecalled, hbrings.1, hbrings.2]
  have hnone_mem : knownOf (run correct env (steps ++ [s])).memory ino = none := by
    cases hk : knownOf (run correct env (steps ++ [s])).memory ino with
    | none => rfl
    | some k =>
      exfalso
      rw [hk] at hrem
      unfold remembered at hrem
      rw [run_snoc] at hown_none
      simp only [hbefore, hnf, hown_none, Option.none_or] at hrem
      split at hrem
      · cases hrem
      · have hnil : (stepWith correct env (run correct env steps) s).index.table.filterMap (fun e =>
            if e.2.ino != ino then none
            else (inoAt (run correct env steps).table e.1).bind (fun o =>
              if o = ino then none
              else (((remembered env (moments correct env .empty steps).reverse o).map (fun r =>
                { r with borrowed := r.borrowed || holds (stepWith correct env (run correct env steps) s).index.table o || holds (run correct env steps).table ino })).filter
                (fun r => !r.borrowed || !onlineOnlyIn env (stepWith correct env (run correct env steps) s).index.table ino)).map (fun r => (e.1, r)))) = [] := by
          apply List.filterMap_eq_nil_iff.2
          intro e he
          by_cases hei : e.2.ino = ino
          · simp only [hei, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            have ha := hall e (by rw [run_snoc]; exact he) hei
            cases ho : inoAt (run correct env steps).table e.1 with
            | none => rfl
            | some o =>
              simp only [ho, Option.all_some, Bool.or_eq_true, Bool.not_eq_true'] at ha
              simp only [Option.bind_some]
              by_cases hoi : o = ino
              · simp [hoi]
              · simp only [hoi, ↓reduceIte, ← memory_eq_remembered env steps o]
                cases hko : knownOf (run correct env steps).memory o with
                | none => rfl
                | some ko =>
                  simp only [Option.map_some, Option.filter_some, toRecalled]
                  rcases ha with hnt | hnc
                  · unfold mayTakeOver borrowedBy at hnt
                    simp only [run_snoc, hko, Option.any_some, bne_iff_ne.2 hoi, Bool.true_and,
                      Bool.or_eq_false_iff, Bool.not_eq_false'] at hnt
                    have ⟨hon, hbad⟩ := hnt
                    simp only [hon, Bool.not_true, Bool.or_false, Bool.not_eq_true']
                    cases hb1 : ko.borrowed <;> cases hb2 : holds (stepWith correct env (run correct env steps) s).index.table o <;>
                      cases hb3 : holds (run correct env steps).table ino <;> simp_all
                  · simp [contentOf, hko] at hnc
          · simp [bne_iff_ne.2 hei]
        rw [hnil] at hrem
        simp [latest] at hrem
  obtain ⟨m, hfm, hrc, hrst⟩ := rows_show_last_known_proof env (steps ++ [s]) q r hl hr
  have hlinks := links_match_vault_proof env (steps ++ [s]) q r hl hr
  have hm_ino : m.ino = ino := by
    unfold inoAt at hjq; rw [hfm] at hjq; exact Option.some.inj hjq
  have hrc_none : r.content = none := by
    rw [hrc, hm_ino, contentOf, hnone_mem]; rfl
  have hrst_true : r.stale = true := by
    cases hs : r.stale with
    | true => rfl
    | false =>
      obtain ⟨_, _, k, hk, _⟩ := hrst.1 hs
      rw [hm_ino, hnone_mem] at hk; cases hk
  have hrl_nil : r.links = [] := by
    rw [hlinks, hrc_none]; rfl
  have hrp : r.path = q := (rowIn_some_mem hr).2
  cases r
  simp only at hrp hrc_none hrst_true hrl_nil
  subst hrp hrc_none hrst_true hrl_nil
  rfl

theorem unreadable_is_kept_proof : UnreadableIsKept correct := by
  intro env steps s p m hl
  dsimp only
  intro hfp hleave
  have hfm := follows_messages_proof env steps s p
  have htold_keep : find (run correct env (steps ++ [s])).table p = some m := by
    rw [hfm.2.2.1]
    cases hm : s.msg with
    | startup t u =>
      simp only [leavesAlone, hm, beq_iff_eq] at hleave
      simp only [told, Option.elim_some]
      change (find t p).filter (keepFile p) = some m
      rw [← find_files, hleave]
    | batch rs rescanned u listed =>
      simp only [leavesAlone, hm, Bool.not_eq_true', List.any_eq_false] at hleave
      have htn : toldBy rs p = none := by
        unfold toldBy
        have h1 : rs.findSome? (fun r => if AnthologyWatch.postSubject r.event = some p then r.stat else none) = none := by
          rw [List.findSome?_eq_none_iff]
          intro r hr
          have hna := hleave r hr
          unfold about at hna
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hna
          by_cases hps : AnthologyWatch.postSubject r.event = some p
          · exact absurd hps hna.2
          · simp [hps]
        rw [h1]
        dsimp only
        rw [ite_eq_right]
        intro hany
        obtain ⟨r, hr, hrm⟩ := List.any_eq_true.1 hany
        have hna := hleave r hr
        unfold about AnthologyWatch.preSubject AnthologyWatch.postSubject at hna
        cases hre : r.event <;> simp [hre] at hna hrm
        · exact hna hrm
        · exact hna.1 hrm
      simp [told, htn, hfp]
    | own rs w =>
      simp only [leavesAlone, hm, Bool.not_eq_true', List.any_eq_false] at hleave
      have htn : toldBy rs p = none := by
        unfold toldBy
        have h1 : rs.findSome? (fun r => if AnthologyWatch.postSubject r.event = some p then r.stat else none) = none := by
          rw [List.findSome?_eq_none_iff]
          intro r hr
          have hna := hleave r hr
          unfold about at hna
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hna
          by_cases hps : AnthologyWatch.postSubject r.event = some p
          · exact absurd hps hna.2
          · simp [hps]
        rw [h1]
        dsimp only
        rw [ite_eq_right]
        intro hany
        obtain ⟨r, hr, hrm⟩ := List.any_eq_true.1 hany
        have hna := hleave r hr
        unfold about AnthologyWatch.preSubject AnthologyWatch.postSubject at hna
        cases hre : r.event <;> simp [hre] at hna hrm
        · exact hna hrm
        · exact hna.1 hrm
      simp [told, htn, hfp]
    | tick => simp [told, hfp]
    | rootLost => simp [told, hfp]
  refine ⟨htold_keep, ?_, ?_⟩
  · intro hbrings hnotlearns
    have hrem := memory_eq_remembered env (steps ++ [s]) m.ino
    rw [moments_snoc] at hrem
    have hholds : holds (run correct env (steps ++ [s])).table m.ino = true :=
      List.any_eq_true.2 ⟨(p, m), find_some_mem htold_keep, by simp⟩
    have hnf : (learnedIn s (stepWith correct env (run correct env steps) s)).reverse.find?
        (fun l => l.stat.ino == m.ino) = none := by
      rw [List.find?_eq_none]
      intro l hl
      rw [List.mem_reverse] at hl
      unfold learns at hnotlearns
      rw [List.any_eq_false] at hnotlearns
      exact hnotlearns l hl
    unfold bringsNothing contentOf borrowedBy at hbrings
    simp only [Bool.or_eq_false_iff, Option.isNone_eq_false_iff, Bool.and_eq_false_iff] at hbrings
    cases hk : knownOf (run correct env steps).memory m.ino with
    | none => simp [hk] at hbrings
    | some k =>
      have hall : (!k.borrowed || !onlineOnlyIn env (run correct env (steps ++ [s])).table m.ino) = true := by
        simp only [hk, Option.any_some] at hbrings
        rcases hbrings.2 with h1 | h2
        · simp [h1]
        · simp [h2]
      have hremi := memory_eq_remembered env steps m.ino
      rw [hk] at hremi
      unfold remembered at hrem
      rw [run_snoc] at hholds hall hrem ⊢
      simp only [hholds, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnf, ← hremi,
        Option.map_some, Option.filter_some, toRecalled] at hrem
      rw [hall] at hrem
      simp only [↓reduceIte, Option.some_or] at hrem
      unfold contentOf
      rw [hk]
      cases hk' : knownOf (stepWith correct env (run correct env steps) s).index.memory m.ino with
      | none => rw [hk'] at hrem; simp at hrem
      | some k' =>
        rw [hk'] at hrem
        simp only [Option.map_some, Option.some.injEq] at hrem
        have hce : k'.content = k.content := congrArg Recalled.content hrem
        simp [hce]
  · intro hb
    have hbl := (coreWF_run env (steps ++ [s])).blocked_stale
    cases hr : (run correct env (steps ++ [s])).rowAt p with
    | none => rfl
    | some r => simp [hbl p r hr hb]

theorem own_write_reaches_links_proof : OwnWriteReachesLinks correct := by
  intro env steps rs w view now m q r hl
  dsimp only
  intro hiw hmk hrs hall_rs hview hiq hr
  let i := run correct env steps
  let s : Step := ⟨.own rs (some w), view, now⟩
  let out := stepWith correct env i s
  let j := out.index
  have hstep : out = refresh correct env i s := rfl
  have hwi := coreWF_run env steps
  have hwj := coreWF_step hwi s
  have hfind_all : ∀ p0, inoAt i.table p0 = some m.ino → find j.table p0 = some m := by
    intro p0 hp0
    unfold inoAt at hp0
    cases hfp0 : find i.table p0 with
    | none => simp [hfp0] at hp0
    | some m0 =>
      rw [hfp0] at hp0
      have hino : m0.ino = m.ino := Option.some.inj hp0
      have hmem := find_some_mem hfp0
      have hrin : ⟨.changed p0 .file, some m⟩ ∈ rs := hall_rs (p0, m0) hmem hino
      have hfm := follows_messages_proof env steps s p0
      rw [run_snoc] at hfm
      rw [hfm.2.2.1]
      have htb : toldBy rs p0 = some (some m) := by
        unfold toldBy
        cases hfs : rs.findSome? (fun r => if AnthologyWatch.postSubject r.event = some p0 then r.stat else none) with
        | none =>
          have hbad := List.findSome?_eq_none_iff.1 hfs _ hrin
          simp [AnthologyWatch.postSubject] at hbad
        | some m' =>
          obtain ⟨l₁, r', l₂, hrs_eq, hrm', _⟩ := List.findSome?_eq_some_iff.1 hfs
          have hr' : r' ∈ rs := hrs_eq ▸ List.mem_append_right _ (List.mem_cons_self ..)
          have hr_all := List.all_eq_true.1 hrs r' hr'
          simp only [Bool.and_eq_true, beq_iff_eq] at hr_all
          split at hrm'
          · rw [hr_all.1] at hrm'; cases hrm'; rfl
          · cases hrm'
      have hwp0 : wanted p0 = true := (Bool.and_eq_true_iff.1 (hwi.table_files (p0, m0) hmem)).1
      simp [told, s, htb, hwp0, hmk]
  have hfw : find j.table w.path = some m := hfind_all w.path hiw
  have hfq : find j.table q = some m := hfind_all q hiq
  have hstart_k : knownOf (recordWritten correct env j.table
      (doubtNamed correct env s.msg j.table (carryAll correct env i.table j.table i.memory)) s.msg) m.ino =
      some (unlessRacy correct env ⟨some m, w.content, w.since, false⟩) := by
    have h1 : recordWritten correct env j.table
        (doubtNamed correct env s.msg j.table (carryAll correct env i.table j.table i.memory)) s.msg =
        learn (doubtNamed correct env s.msg j.table (carryAll correct env i.table j.table i.memory))
          m.ino (unlessRacy correct env ⟨some m, w.content, w.since, false⟩) := by
      simp only [recordWritten, s, hfw]
      cases w.what <;> rfl
    rw [h1, knownOf_learn]
    simp
  have htbl_m : ∀ e ∈ j.table, e.2.ino = m.ino → e.2 = m := by
    intro e he hei
    have hfm := follows_messages_proof env steps s e.1
    rw [run_snoc] at hfm
    have hfe : find j.table e.1 = some e.2 := find_of_mem hwj.table_nodup he
    rw [hfm.2.2.1] at hfe
    cases ht : told s.msg e.1 with
    | none =>
      rw [ht] at hfe
      simp only [Option.elim_none] at hfe
      have hi_ino : inoAt i.table e.1 = some m.ino := by
        unfold inoAt; rw [hfe]; simp [hei]
      have hj_m := hfind_all e.1 hi_ino
      rw [hfm.2.2.1, ht] at hj_m
      simp only [Option.elim_none] at hj_m
      rw [hj_m] at hfe; exact Option.some.inj hfe.symm
    | some o =>
      rw [ht] at hfe
      simp only [Option.elim_some] at hfe
      cases o with
      | none => simp at hfe
      | some m' =>
        simp only [Option.filter_some] at hfe
        split at hfe
        · have hm'eq : m' = e.2 := Option.some.inj hfe
          simp only [told, s, toldBy] at ht
          cases hfs : rs.findSome? (fun r => if AnthologyWatch.postSubject r.event = some e.1 then r.stat else none) with
          | none =>
            simp only [hfs] at ht
            split at ht <;> simp at ht
          | some m'' =>
            rw [hfs] at ht
            have hmeq' : m'' = m' := Option.some.inj (Option.some.inj ht)
            obtain ⟨l₁, r', l₂, hrs_eq, hrm', _⟩ := List.findSome?_eq_some_iff.1 hfs
            have hr' : r' ∈ rs := hrs_eq ▸ List.mem_append_right _ (List.mem_cons_self ..)
            have hr_all := List.all_eq_true.1 hrs r' hr'
            simp only [Bool.and_eq_true, beq_iff_eq] at hr_all
            split at hrm'
            · rw [hr_all.1] at hrm'
              rw [← hm'eq, ← hmeq']; exact Option.some.inj hrm'.symm
            · cases hrm'
        · cases hfe
  have hlook_pres : ∀ (es : Table) (acc : Looked),
      (∀ e ∈ es, e ∈ j.table) →
      (∃ k, knownOf acc.memory m.ino = some k ∧ k.content = w.content ∧
        (env.mtime m < w.since → k.stat = some m)) →
      ∃ k, knownOf (es.foldl (look correct env j.unreadable s) acc).memory m.ino = some k ∧
        k.content = w.content ∧ (env.mtime m < w.since → k.stat = some m) := by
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
      · cases hl' : lookup s.view e.1 with
        | none => exact ha
        | some f =>
          simp only
          split <;> rename_i hfit
          · have hfstat : f.stat = e.2 := by simpa [correct] using hfit
            by_cases hei : e.2.ino = m.ino
            · have hem : e.2 = m := htbl_m e (hsub e (List.mem_cons_self ..)) hei
              have hfc : f.content = w.content := hview (e.1, f) (lookup_mem hl') (hfstat.trans hem)
              refine ⟨⟨some e.2, f.content, s.now, false⟩, ?_, hfc, fun _ => by simp [hem]⟩
              rw [knownOf_learn]; simp [hei]
            · obtain ⟨k, hk, hkc, hks⟩ := ha
              refine ⟨k, ?_, hkc, hks⟩
              rw [knownOf_learn]; simp [hei, hk]
          · exact ha
  have hmem_eq : j.memory =
      ((j.table.filter (fun e => listedWith correct env s.view e.1)).foldl
        (look correct env j.unreadable s)
        ⟨recordWritten correct env j.table
          (doubtNamed correct env s.msg j.table (carryAll correct env i.table j.table i.memory)) s.msg, []⟩).memory := by
    change (refresh correct env i s).index.memory = _
    unfold refresh gather restoreDoubted
    have hds : correct.doubtSticks = true := rfl
    have hfu : correct.forgetsUnindexed = false := rfl
    simp only [hds, hfu, ↓reduceIte, Bool.false_eq_true]
    rfl
  have hinit : ∃ k, knownOf (recordWritten correct env j.table
      (doubtNamed correct env s.msg j.table (carryAll correct env i.table j.table i.memory)) s.msg) m.ino = some k ∧
      k.content = w.content ∧ (env.mtime m < w.since → k.stat = some m) := by
    refine ⟨unlessRacy correct env ⟨some m, w.content, w.since, false⟩, hstart_k, ?_, ?_⟩
    · unfold unlessRacy; split <;> rfl
    · intro hlt
      unfold unlessRacy racy
      have hnr : ¬ (w.since ≤ env.mtime m) := by omega
      simp [hnr]
  have hlook_all := hlook_pres (j.table.filter (fun e => listedWith correct env s.view e.1))
    ⟨recordWritten correct env j.table
      (doubtNamed correct env s.msg j.table (carryAll correct env i.table j.table i.memory)) s.msg, []⟩
    (fun e he => (List.mem_filter.1 he).1) hinit
  obtain ⟨k, hk, hkc, hks⟩ := hlook_all
  rw [← hmem_eq] at hk
  obtain ⟨m', hfm', hrc, hrst⟩ := rows_show_last_known_proof env (steps ++ [s]) q r hl hr
  rw [run_snoc] at hfm' hrc hrst
  have hm'eq : m = m' := by rw [hfq] at hfm'; exact Option.some.inj hfm'
  rcases hm'eq with rfl
  refine ⟨by rw [hrc, contentOf, hk]; exact congrArg some hkc, ?_⟩
  intro hon hbl hcond
  rw [run_snoc] at hbl
  apply hrst.2
  refine ⟨hon, hbl, ?_⟩
  rcases hcond with hlt | hread
  · exact ⟨k, hk, hks hlt⟩
  · have hq_el : eligible env q = true := by
      have hra := rows_are_eligible_files_proof env (steps ++ [s]) q hl
      rw [hr] at hra
      simp only [Option.isSome_some] at hra
      exact (Bool.and_eq_true_iff.1 hra.symm).2
    have hq_in : (q, m) ∈ j.table.filter (fun e => listedWith correct env s.view e.1) :=
      List.mem_filter.2 ⟨find_some_mem hfq, by rw [listedWith_correct]; exact hq_el⟩
    have hlook_fits : ∀ (es : Table) (acc : Looked),
        (∀ e ∈ es, e ∈ j.table) →
        ((q, m) ∈ es ∨ ∃ k0, knownOf acc.memory m.ino = some k0 ∧ k0.stat = some m) →
        ∃ k0, knownOf (es.foldl (look correct env j.unreadable s) acc).memory m.ino = some k0 ∧ k0.stat = some m := by
      intro es
      induction es with
      | nil =>
        intro acc _ hor
        rcases hor with h | h
        · cases h
        · exact h
      | cons e es ih =>
        intro acc hsub hor
        simp only [List.foldl_cons]
        apply ih _ (fun x hx => hsub x (List.mem_cons_of_mem e hx))
        rcases hor with hmem | hhas
        · rcases List.mem_cons.1 hmem with rfl | htail
          · right
            unfold look
            by_cases hskip : ((env.onlineOnly m && !correct.readsOnlineOnly) || blocked j.unreadable q ||
                (fits correct acc.memory m && correct.skip != .never) ||
                (!correct.retries && !namesWith correct env s.msg q)) = true
            · simp only [hskip, ↓reduceIte]
              have hfit : fits correct acc.memory m = true := by
                have hbl' : blocked j.unreadable q = false := hbl
                have hro : correct.readsOnlineOnly = false := rfl
                have hrt : correct.retries = true := rfl
                have hsk : (correct.skip != .never) = true := by decide
                simp only [hon, hbl', hro, hrt, hsk, Bool.false_and, Bool.false_or, Bool.or_false,
                  Bool.not_true, Bool.and_true] at hskip
                exact hskip
              unfold fits at hfit
              cases hk0 : knownOf acc.memory m.ino with
              | none => simp [hk0] at hfit
              | some k0 =>
                simp only [hk0, Option.any_some] at hfit
                cases hs0 : k0.stat with
                | none => simp [hs0] at hfit
                | some o0 =>
                  simp only [hs0, Option.any_some, correct, reduceCtorEq, ↓reduceIte, beq_iff_eq] at hfit
                  exact ⟨k0, rfl, by rw [hs0, hfit]⟩
            · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
              unfold readableAs at hread
              cases hlu : lookup view q with
              | none => simp [hlu] at hread
              | some f =>
                simp only [hlu, Option.any_some, beq_iff_eq] at hread
                simp only [s, hread, decide_true, Bool.true_or, ↓reduceIte]
                refine ⟨⟨some m, f.content, now, false⟩, ?_, rfl⟩
                rw [knownOf_learn]; simp
          · exact Or.inl htail
        · right
          obtain ⟨k0, hk0, hs0⟩ := hhas
          unfold look
          split
          · exact ⟨k0, hk0, hs0⟩
          · cases hlu : lookup s.view e.1 with
            | none => exact ⟨k0, hk0, hs0⟩
            | some f =>
              simp only
              split
              · by_cases hei : e.2.ino = m.ino
                · have hem : e.2 = m := htbl_m e (hsub e (List.mem_cons_self ..)) hei
                  refine ⟨⟨some e.2, f.content, s.now, false⟩, ?_, by simp [hem]⟩
                  rw [knownOf_learn]; simp [hei]
                · refine ⟨k0, ?_, hs0⟩
                  rw [knownOf_learn]; simp [hei, hk0]
              · exact ⟨k0, hk0, hs0⟩
    obtain ⟨k0, hk0, hs0⟩ := hlook_fits _ _ (fun e he => (List.mem_filter.1 he).1) (Or.inl hq_in)
    rw [← hmem_eq] at hk0
    exact ⟨k0, hk0, hs0⟩

theorem inherited_stat_none {env : Env} {old new : Table} {mem : Memory} {ino : Nat} {k : Known}
    (hown : ownKnown correct env new mem ino = none)
    (h : inheritedWith correct env old new mem ino = some k) : k.stat = none := by
  unfold inheritedWith at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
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
      · cases hk2; rfl

theorem borrowed_stat_none (env : Env) (steps : List Step) (ino : Nat) (k : Known)
    (hk : knownOf (run correct env steps).memory ino = some k) (hb : k.borrowed = true) :
    k.stat = none := by
  revert ino k
  refine list_snoc_ind (P := fun st => ∀ ino k, knownOf (run correct env st).memory ino = some k →
      k.borrowed = true → k.stat = none)
    (fun _ _ hk _ => by simp [run, runFrom, Index.empty, knownOf] at hk)
    (fun st s ih ino k hk hb => ?_) steps
  · rw [run_snoc] at hk
    cases hm : s.msg with
    | rootLost =>
      simp [stepWith, hm, correct, quiet] at hk
      exact ih ino k hk hb
    | _ =>
      have hst : stepWith correct env (run correct env st) s = refresh correct env (run correct env st) s := by
        unfold stepWith; rw [hm]
      rw [hst] at hk
      unfold refresh gather restoreDoubted at hk
      simp only [correct, ↓reduceIte, Bool.false_eq_true] at hk
      let tbl := prune correct env (nextUnreadable correct env (run correct env st) s.msg) s.view
        (filesWith correct (nextEntries correct (run correct env st) s))
      have hdoubt : ∀ k0, knownOf (doubtNamed correct env s.msg tbl
          (carryAll correct env (run correct env st).table tbl (run correct env st).memory)) ino = some k0 →
          k0.borrowed = true → k0.stat = none := by
        intro k0 hk0 hb0
        rw [knownOf_doubtNamed, Option.map_eq_some_iff] at hk0
        obtain ⟨k1, hk1, hk10⟩ := hk0
        have hb1 : k1.borrowed = true := by
          split at hk10
          · subst hk10; unfold unlessRacy at hb0; split at hb0 <;> exact hb0
          · subst hk10; exact hb0
        have hs1 : k1.stat = none := by
          rw [knownOf_carryAll] at hk1
          split at hk1
          · have hcar : carriedWith correct env (run correct env st).table tbl (run correct env st).memory ino =
                (ownKnown correct env tbl (run correct env st).memory ino).or
                  (inheritedWith correct env (run correct env st).table tbl (run correct env st).memory ino) := rfl
            rw [hcar] at hk1
            cases hok : ownKnown correct env tbl (run correct env st).memory ino with
            | some k2 =>
              rw [hok, Option.some_or] at hk1; cases hk1
              exact ih ino k1 (Option.filter_eq_some_iff.1 hok).1 hb1
            | none =>
              rw [hok, Option.none_or] at hk1
              exact inherited_stat_none hok hk1
          · cases hk1
        split at hk10
        · subst hk10; unfold unlessRacy; split <;> simp [hs1]
        · subst hk10; exact hs1
      have hrec : ∀ k0, knownOf (recordWritten correct env tbl
          (doubtNamed correct env s.msg tbl (carryAll correct env (run correct env st).table tbl (run correct env st).memory)) s.msg) ino = some k0 →
          k0.borrowed = true → k0.stat = none := by
        intro k0 hk0 hb0
        cases hm' : s.msg with
        | own rs w =>
          rw [hm'] at hk0 hdoubt
          cases w with
          | none => exact hdoubt k0 hk0 hb0
          | some w =>
            unfold recordWritten at hk0
            cases hf : find tbl w.path with
            | none => simp only [hf] at hk0; exact hdoubt k0 hk0 hb0
            | some m =>
              have hrw : knownOf (learn (doubtNamed correct env (.own rs (some w)) tbl
                  (carryAll correct env (run correct env st).table tbl (run correct env st).memory)) m.ino
                  (unlessRacy correct env ⟨some m, w.content, w.since, false⟩)) ino = some k0 := by
                cases hw : w.what <;> simpa [hf, hw, correct] using hk0
              rw [knownOf_learn] at hrw
              split at hrw
              · cases hrw; unfold unlessRacy at hb0; split at hb0 <;> cases hb0
              · exact hdoubt k0 hrw hb0
        | _ => rw [hm'] at hk0 hdoubt; exact hdoubt k0 hk0 hb0
      have hlook : ∀ (es : Table) (acc : Looked),
          (∀ k0, knownOf acc.memory ino = some k0 → k0.borrowed = true → k0.stat = none) →
          ∀ k0, knownOf (es.foldl (look correct env (nextUnreadable correct env (run correct env st) s.msg) s) acc).memory ino = some k0 →
          k0.borrowed = true → k0.stat = none := by
        intro es
        induction es with
        | nil => intro acc ha k0 hk0 hb0; exact ha k0 hk0 hb0
        | cons e es ihe =>
          intro acc ha
          simp only [List.foldl_cons]
          apply ihe
          intro k0 hk0 hb0
          unfold look at hk0
          split at hk0
          · exact ha k0 hk0 hb0
          · split at hk0
            · exact ha k0 hk0 hb0
            · split at hk0
              · simp only at hk0; rw [knownOf_learn] at hk0
                split at hk0
                · cases hk0; cases hb0
                · exact ha k0 hk0 hb0
              · exact ha k0 hk0 hb0
      exact hlook _ _ hrec k hk hb

theorem fits_doubted_iff_unsettledBefore {env : Env} {steps : List Step} {tbl : Table} {msg : Msg} {m : Meta}
    (hh : holds tbl m.ino = true) :
    let i := run correct env steps
    fits correct (doubtNamed correct env msg tbl (carryAll correct env i.table tbl i.memory)) m = false ↔
      (knownOf i.memory m.ino).all (fun k =>
        k.stat != some m || (racy env k && namesFile env msg tbl m.ino)) = true := by
  intro i
  unfold fits
  rw [knownOf_doubtNamed, knownOf_carryAll]
  simp only [hh, ↓reduceIte]
  have hsk : correct.skip = .sameStat := rfl
  have hrc : correct.racyClean = true := rfl
  have hcar : carriedWith correct env i.table tbl i.memory m.ino =
      (ownKnown correct env tbl i.memory m.ino).or (inheritedWith correct env i.table tbl i.memory m.ino) := rfl
  rw [hcar]
  have hnf_eq : tbl.any (fun f => f.2.ino == m.ino && namesWith correct env msg f.1) =
      namesFile env msg tbl m.ino := rfl
  rw [hnf_eq]
  cases hown : ownKnown correct env tbl i.memory m.ino with
  | some k =>
    simp only [Option.some_or, Option.map_some, Option.any_some]
    have hk : knownOf i.memory m.ino = some k := (Option.filter_eq_some_iff.1 hown).1
    simp only [hk, Option.all_some]
    by_cases hnf : namesFile env msg tbl m.ino = true
    · simp only [hnf, ↓reduceIte, unlessRacy, hrc, Bool.true_and, Bool.and_true]
      by_cases hr : racy env k = true
      · simp [hr]
      · simp only [hr]
        cases ks : k.stat with
        | none => simp [ks]
        | some o => simp [ks, hsk, bne_iff_ne]
    · simp only [hnf, Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.or_false]
      cases ks : k.stat with
      | none => simp
      | some o => simp [hsk, bne_iff_ne]
  | none =>
    simp only [Option.none_or]
    have hfit_f : ((inheritedWith correct env i.table tbl i.memory m.ino).map (fun k =>
        if namesFile env msg tbl m.ino then unlessRacy correct env k else k)).any
        (fun k => k.stat.any (fun o => if correct.skip = .sameStamp then o.stamp == m.stamp else o == m)) = false := by
      cases hi' : inheritedWith correct env i.table tbl i.memory m.ino with
      | none => rfl
      | some k =>
        have hks := inherited_stat_none hown hi'
        simp only [Option.map_some, Option.any_some]
        by_cases hnf : namesFile env msg tbl m.ino = true
        · simp only [hnf, ↓reduceIte, unlessRacy]
          by_cases hr : (correct.racyClean && racy env k) = true <;> simp [hr, hks]
        · simp only [hnf, Bool.false_eq_true, ↓reduceIte, hks, Option.any_none]
    rw [hfit_f]
    simp only [true_iff]
    cases hk : knownOf i.memory m.ino with
    | none => rfl
    | some k =>
      unfold ownKnown at hown
      rw [hk, Option.filter_some] at hown
      split at hown
      · cases hown
      · rename_i hfilt
        have hbr : k.borrowed = true := by
          cases hb' : k.borrowed with
          | true => rfl
          | false => exfalso; apply hfilt; simp [hb', correct]
        have hks := borrowed_stat_none env steps m.ino k hk hbr
        simp [hks]

theorem fits_start_iff_unsettled {env : Env} {steps : List Step} {s : Step} {m : Meta}
    (hh : holds (stepWith correct env (run correct env steps) s).index.table m.ino = true) :
    let i := run correct env steps
    let j := (stepWith correct env i s).index
    let start := recordWritten correct env j.table
      (doubtNamed correct env s.msg j.table (carryAll correct env i.table j.table i.memory)) s.msg
    fits correct start m = false ↔ unsettled env i j s.msg m = true := by
  intro i j start
  have hdb := fits_doubted_iff_unsettledBefore (env := env) (steps := steps) (tbl := j.table) (msg := s.msg) (m := m) hh
  unfold unsettled
  cases hm : s.msg with
  | own rs w =>
    cases w with
    | none =>
      simp only [ownSight, start, hm, recordWritten]
      rw [← hm]; exact hdb
    | some w =>
      simp only [ownSight]
      cases hf : find j.table w.path with
      | none =>
        simp only [Option.map_none, Option.toList_none]
        have hst : start = doubtNamed correct env s.msg j.table (carryAll correct env i.table j.table i.memory) := by
          simp [start, hm, recordWritten, hf]
        rw [hst, ← hm]; exact hdb
      | some m0 =>
        simp only [Option.map_some, Option.toList_some]
        have hst : start = learn (doubtNamed correct env s.msg j.table (carryAll correct env i.table j.table i.memory))
            m0.ino (unlessRacy correct env ⟨some m0, w.content, w.since, false⟩) := by
          simp only [start, hm, recordWritten, hf]
          cases w.what <;> rfl
        by_cases heq : m0.ino = m.ino
        · simp only [heq, ↓reduceIte]
          unfold fits
          rw [hst, knownOf_learn]
          simp only [heq, ↓reduceIte, Option.any_some]
          have hsk : correct.skip = .sameStat := rfl
          have hrc : correct.racyClean = true := rfl
          unfold unlessRacy racy
          simp only [hrc, Bool.true_and, Option.any_some]
          by_cases hle : w.since ≤ env.mtime m0
          · by_cases hmm : m0 = m
            · subst hmm; simp [hle]
            · simp [hle, bne_iff_ne.2 hmm]
          · by_cases hmm : m0 = m
            · subst hmm; simp [hle, hsk]
            · simp [hle, hsk, bne_iff_ne.2 hmm, beq_false_of_ne hmm]
        · simp only [heq, ↓reduceIte]
          have hfit_eq : fits correct start m =
              fits correct (doubtNamed correct env s.msg j.table (carryAll correct env i.table j.table i.memory)) m := by
            unfold fits; rw [hst, knownOf_learn]; simp [heq]
          rw [hfit_eq, ← hm]; exact hdb
  | _ =>
    simp only [ownSight]
    have hst : start = doubtNamed correct env s.msg j.table (carryAll correct env i.table j.table i.memory) := by
      simp [start, hm, recordWritten]
    rw [hst, ← hm]; exact hdb

theorem reads_only_needed_proof : ReadsOnlyNeeded correct := by
  intro env steps s hl
  dsimp only
  let i := run correct env steps
  let out := stepWith correct env i s
  change out.reads.Nodup ∧ (linksAgree out.index.table = true → (out.reads.map (inoAt out.index.table)).Nodup) ∧
    (∀ p ∈ out.reads, ∃ m, find out.index.table p = some m ∧ mustKnow env out.index (p, m) = true ∧
      readableAs s.view (p, m) = true ∧ (linksAgree out.index.table = true → unsettled env i out.index s.msg m = true)) ∧
    (s.msg ≠ .rootLost → ∀ e ∈ out.index.table, mustKnow env out.index e = true →
      readableAs s.view e = true → unsettled env i out.index s.msg e.2 = true → learns s out e.2.ino = true)
  by_cases hm : s.msg = .rootLost
  · have hout : out = quiet i := by simp [out, stepWith, hm, correct]
    simp [hout, quiet, hm]
  · have hstep : out = refresh correct env i s := by
      unfold out stepWith
      cases hm' : s.msg with
      | rootLost => exact absurd hm' hm
      | _ => rfl
    have hwi := coreWF_run env steps
    have hwj := coreWF_step hwi s
    let tbl := out.index.table
    let u := out.index.unreadable
    let start := recordWritten correct env tbl
      (doubtNamed correct env s.msg tbl (carryAll correct env i.table tbl i.memory)) s.msg
    let es := tbl.filter (fun e => listedWith correct env s.view e.1)
    have hreads_eq : out.reads = (es.foldl (look correct env u s) ⟨start, []⟩).reads := by
      have h1 : out.reads = (refresh correct env i s).reads := by rw [hstep]
      have h2 : tbl = (refresh correct env i s).index.table := by simp only [tbl, hstep]
      have h3 : u = (refresh correct env i s).index.unreadable := by simp only [u, hstep]
      rw [h1]
      simp only [es, start, h2, h3]
      rfl
    have hes_sub : ∀ e ∈ es, e ∈ tbl := fun e he => (List.mem_filter.1 he).1
    have hes_el : ∀ e ∈ es, eligible env e.1 = true := fun e he => by
      have := (List.mem_filter.1 he).2; rwa [listedWith_correct] at this
    have hes_nd : (keys es).Nodup := by
      have hsub : (keys es).Sublist (keys tbl) := by
        have h : ∀ (t : Table) (f : Path × Meta → Bool), (keys (t.filter f)).Sublist (keys t) := by
          intro t f
          induction t with
          | nil => exact List.Sublist.slnil
          | cons e rest ih =>
            rw [List.filter_cons]
            by_cases hf : f e = true
            · simp only [hf, ↓reduceIte, keys, List.map_cons]; exact List.Sublist.cons_cons _ ih
            · simp only [hf, Bool.false_eq_true, ↓reduceIte, keys, List.map_cons]; exact List.Sublist.cons _ ih
        exact h tbl _
      exact hwj.table_nodup.sublist hsub
    have hfold_reads : ∀ (xs : Table) (acc : Looked),
        (keys xs).Nodup → (∀ e ∈ xs, e ∈ tbl ∧ eligible env e.1 = true) →
        acc.reads.Nodup → (∀ p ∈ acc.reads, p ∉ keys xs) →
        (linksAgree tbl = true → (acc.reads.map (inoAt tbl)).Nodup ∧
          (∀ p ∈ acc.reads, ∀ m, find tbl p = some m → fits correct acc.memory m = true) ∧
          (∀ e ∈ tbl, fits correct start e.2 = true → fits correct acc.memory e.2 = true)) →
        (∀ p ∈ acc.reads, ∃ m, find tbl p = some m ∧ mustKnow env out.index (p, m) = true ∧
          readableAs s.view (p, m) = true ∧
          (linksAgree tbl = true → unsettled env i out.index s.msg m = true)) →
        let res := xs.foldl (look correct env u s) acc
        res.reads.Nodup ∧
        (linksAgree tbl = true → (res.reads.map (inoAt tbl)).Nodup) ∧
        (∀ p ∈ res.reads, ∃ m, find tbl p = some m ∧ mustKnow env out.index (p, m) = true ∧
          readableAs s.view (p, m) = true ∧
          (linksAgree tbl = true → unsettled env i out.index s.msg m = true)) := by
      intro xs
      induction xs with
      | nil =>
        intro acc _ _ hnd _ hagree hinfo
        exact ⟨hnd, fun ha => (hagree ha).1, hinfo⟩
      | cons e xs ih =>
        intro acc hxs_nd hxs_sub hnd hdisj hagree hinfo
        simp only [keys, List.map_cons, List.nodup_cons] at hxs_nd
        have he_tbl : e ∈ tbl := (hxs_sub e (List.mem_cons_self ..)).1
        have he_el : eligible env e.1 = true := (hxs_sub e (List.mem_cons_self ..)).2
        have hfe : find tbl e.1 = some e.2 := find_of_mem hwj.table_nodup he_tbl
        have hxs_sub' : ∀ x ∈ xs, x ∈ tbl ∧ eligible env x.1 = true :=
          fun x hx => hxs_sub x (List.mem_cons_of_mem e hx)
        simp only [List.foldl_cons]
        have hstep_look :
            let acc1 := look correct env u s acc e
            acc1.reads.Nodup ∧ (∀ p ∈ acc1.reads, p ∉ keys xs) ∧
            (linksAgree tbl = true → (acc1.reads.map (inoAt tbl)).Nodup ∧
              (∀ p ∈ acc1.reads, ∀ m, find tbl p = some m → fits correct acc1.memory m = true) ∧
              (∀ e0 ∈ tbl, fits correct start e0.2 = true → fits correct acc1.memory e0.2 = true)) ∧
            (∀ p ∈ acc1.reads, ∃ m, find tbl p = some m ∧ mustKnow env out.index (p, m) = true ∧
              readableAs s.view (p, m) = true ∧
              (linksAgree tbl = true → unsettled env i out.index s.msg m = true)) := by
          unfold look
          by_cases hskip : ((env.onlineOnly e.2 && !correct.readsOnlineOnly) || blocked u e.1 ||
              (fits correct acc.memory e.2 && correct.skip != .never) ||
              (!correct.retries && !namesWith correct env s.msg e.1)) = true
          · simp only [hskip, ↓reduceIte]
            exact ⟨hnd, fun p hp hm => hdisj p hp (List.mem_cons_of_mem _ hm), hagree, hinfo⟩
          · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
            cases hlu : lookup s.view e.1 with
            | none =>
              exact ⟨hnd, fun p hp hm => hdisj p hp (List.mem_cons_of_mem _ hm), hagree, hinfo⟩
            | some f =>
              simp only
              by_cases hfit : (decide (f.stat = e.2) || correct.trustsView) = true
              · simp only [hfit, ↓reduceIte]
                have hfstat : f.stat = e.2 := by simpa [correct] using hfit
                have hsk_f : env.onlineOnly e.2 = false ∧ blocked u e.1 = false ∧ fits correct acc.memory e.2 = false := by
                  have hne1 : env.onlineOnly e.2 = false := by
                    cases ho : env.onlineOnly e.2 with
                    | false => rfl
                    | true => exact absurd (by simp [correct, ho]) hskip
                  have hne2 : blocked u e.1 = false := by
                    cases hb : blocked u e.1 with
                    | false => rfl
                    | true => exact absurd (by simp [correct, hb]) hskip
                  have hne3 : fits correct acc.memory e.2 = false := by
                    cases hf' : fits correct acc.memory e.2 with
                    | false => rfl
                    | true =>
                      exfalso; apply hskip
                      have hsk : (correct.skip != .never) = true := by decide
                      simp [hf', hsk]
                  exact ⟨hne1, hne2, hne3⟩
                have he1_nmem : e.1 ∉ acc.reads := fun hm => hdisj e.1 hm (List.mem_cons_self ..)
                have hnd1 : (acc.reads ++ [e.1]).Nodup := by
                  rw [List.nodup_append]
                  refine ⟨hnd, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, ?_⟩
                  intro a ha b hb hab
                  rw [List.mem_singleton] at hb; subst hb; subst hab; exact he1_nmem ha
                have hdisj1 : ∀ p ∈ acc.reads ++ [e.1], p ∉ keys xs := by
                  intro p hp
                  rcases List.mem_append.1 hp with hp | hp
                  · intro hm; exact hdisj p hp (List.mem_cons_of_mem _ hm)
                  · rw [List.mem_singleton] at hp; subst hp; exact hxs_nd.1
                have hagree1 : linksAgree tbl = true →
                    ((acc.reads ++ [e.1]).map (inoAt tbl)).Nodup ∧
                    (∀ p ∈ acc.reads ++ [e.1], ∀ m, find tbl p = some m →
                      fits correct (learn acc.memory e.2.ino ⟨some e.2, f.content, s.now, false⟩) m = true) ∧
                    (∀ e0 ∈ tbl, fits correct start e0.2 = true →
                      fits correct (learn acc.memory e.2.ino ⟨some e.2, f.content, s.now, false⟩) e0.2 = true) := by
                  intro hlag
                  obtain ⟨hand, hafit, hamono⟩ := hagree hlag
                  have hne_ino : inoAt tbl e.1 ∉ acc.reads.map (inoAt tbl) := by
                    intro hmem
                    rw [List.mem_map] at hmem
                    obtain ⟨p, hp, hpi⟩ := hmem
                    obtain ⟨m, hfm, _⟩ := hinfo p hp
                    have hmino : m.ino = e.2.ino := by
                      unfold inoAt at hpi; rw [hfm, hfe] at hpi; exact Option.some.inj hpi
                    have hmeq : m = e.2 := by
                      unfold linksAgree at hlag
                      have h1 := List.all_eq_true.1 (List.all_eq_true.1 hlag (p, m) (find_some_mem hfm)) e he_tbl
                      simp [hmino] at h1; exact h1
                    have hfm_fit := hafit p hp m hfm
                    rw [hmeq] at hfm_fit
                    rw [hsk_f.2.2] at hfm_fit; cases hfm_fit
                  refine ⟨?_, ?_, ?_⟩
                  · rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
                    refine ⟨hand, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, ?_⟩
                    intro a ha b hb hab
                    rw [List.mem_singleton] at hb; subst hb; subst hab; exact hne_ino ha
                  · intro p hp m hfm
                    rcases List.mem_append.1 hp with hp | hp
                    · by_cases hmi : e.2.ino = m.ino
                      · have hmeq : m = e.2 := by
                          unfold linksAgree at hlag
                          have h1 := List.all_eq_true.1 (List.all_eq_true.1 hlag (p, m) (find_some_mem hfm)) e he_tbl
                          simp [hmi] at h1; exact h1
                        unfold fits; rw [knownOf_learn]; simp [hmi, hmeq, correct]
                      · unfold fits; rw [knownOf_learn]; simp only [hmi, ↓reduceIte]
                        exact hafit p hp m hfm
                    · rw [List.mem_singleton] at hp; subst hp
                      rw [hfe] at hfm; cases hfm
                      unfold fits; rw [knownOf_learn]; simp [correct]
                  · intro e0 he0 hfs
                    by_cases hmi : e.2.ino = e0.2.ino
                    · have hmeq : e0.2 = e.2 := by
                        unfold linksAgree at hlag
                        have h1 := List.all_eq_true.1 (List.all_eq_true.1 hlag e0 he0) e he_tbl
                        simp [hmi] at h1; exact h1
                      unfold fits; rw [knownOf_learn]; simp [hmi, hmeq, correct]
                    · unfold fits; rw [knownOf_learn]; simp only [hmi, ↓reduceIte]
                      exact hamono e0 he0 hfs
                have hinfo1 : ∀ p ∈ acc.reads ++ [e.1], ∃ m, find tbl p = some m ∧
                    mustKnow env out.index (p, m) = true ∧ readableAs s.view (p, m) = true ∧
                    (linksAgree tbl = true → unsettled env i out.index s.msg m = true) := by
                  intro p hp
                  rcases List.mem_append.1 hp with hp | hp
                  · exact hinfo p hp
                  · rw [List.mem_singleton] at hp; subst hp
                    refine ⟨e.2, hfe, ?_, by simp [readableAs, hlu, hfstat], fun hlag => ?_⟩
                    · have hbu : blocked out.index.unreadable e.1 = false := hsk_f.2.1
                      simp [mustKnow, he_el, hsk_f.1, hbu]
                    have hhh : holds tbl e.2.ino = true := List.any_eq_true.2 ⟨e, he_tbl, by simp⟩
                    have hfu : fits correct start e.2 = false ↔ unsettled env i out.index s.msg e.2 = true :=
                      fits_start_iff_unsettled hhh
                    rw [← hfu]
                    cases hfs : fits correct start e.2 with
                    | false => rfl
                    | true =>
                      have := (hagree hlag).2.2 e he_tbl hfs
                      rw [hsk_f.2.2] at this; cases this
                exact ⟨hnd1, hdisj1, hagree1, hinfo1⟩
              · simp only [hfit, Bool.false_eq_true, ↓reduceIte]
                exact ⟨hnd, fun p hp hm => hdisj p hp (List.mem_cons_of_mem _ hm), hagree, hinfo⟩
        exact ih _ hxs_nd.2 hxs_sub' hstep_look.1 hstep_look.2.1 hstep_look.2.2.1 hstep_look.2.2.2
    have hres := hfold_reads es ⟨start, []⟩ hes_nd (fun e he => ⟨hes_sub e he, hes_el e he⟩)
      List.nodup_nil (fun _ h => by simp at h)
      (fun _ => ⟨List.nodup_nil, fun _ h => by simp at h, fun _ _ hf => hf⟩)
      (fun _ h => by simp at h)
    dsimp only at hres
    rw [← hreads_eq] at hres
    refine ⟨hres.1, hres.2.1, hres.2.2, ?_⟩
    intro _ e he hmk hread huns
    have hhh : holds tbl e.2.ino = true := List.any_eq_true.2 ⟨e, he, by simp⟩
    have hfu : fits correct start e.2 = false ↔ unsettled env i out.index s.msg e.2 = true :=
      fits_start_iff_unsettled hhh
    have hsf : fits correct start e.2 = false := hfu.2 huns
    have hmk' : eligible env e.1 = true ∧ env.onlineOnly e.2 = false ∧ blocked u e.1 = false := by
      unfold mustKnow at hmk
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmk
      exact ⟨hmk.1.1, hmk.1.2, hmk.2⟩
    have he_es : e ∈ es := List.mem_filter.2 ⟨he, by rw [listedWith_correct]; exact hmk'.1⟩
    have hlearn_es : ∀ (xs : Table) (acc : Looked),
        (e ∈ xs → fits correct acc.memory e.2 = false ∨
          (readSights s acc.reads).any (fun l => l.stat.ino == e.2.ino) = true) →
        e ∈ xs →
        (readSights s (xs.foldl (look correct env u s) acc).reads).any (fun l => l.stat.ino == e.2.ino) = true := by
      intro xs
      induction xs with
      | nil => intro _ _ h; cases h
      | cons x xs ih =>
        intro acc hpre hmem
        simp only [List.foldl_cons]
        have hstep_pres : ∀ (acc1 : Looked),
            (readSights s acc.reads).any (fun l => l.stat.ino == e.2.ino) = true →
            (readSights s (xs.foldl (look correct env u s) (look correct env u s acc x)).reads).any
              (fun l => l.stat.ino == e.2.ino) = true := by
          intro _ hany
          have hsub_rs : ∀ (ys : Table) (a : Looked),
              (readSights s a.reads).any (fun l => l.stat.ino == e.2.ino) = true →
              (readSights s (ys.foldl (look correct env u s) a).reads).any (fun l => l.stat.ino == e.2.ino) = true := by
            intro ys
            induction ys with
            | nil => intro a ha; exact ha
            | cons y ys ihy =>
              intro a ha
              simp only [List.foldl_cons]
              apply ihy
              unfold look
              split
              · exact ha
              · cases hlu : lookup s.view y.1 with
                | none => exact ha
                | some f =>
                  simp only
                  split
                  · unfold readSights at ha ⊢; rw [List.filterMap_append, List.any_append, ha]; rfl
                  · exact ha
          apply hsub_rs xs
          unfold look
          split
          · exact hany
          · cases hlu : lookup s.view x.1 with
            | none => exact hany
            | some f =>
              simp only
              split
              · unfold readSights at hany ⊢; rw [List.filterMap_append, List.any_append, hany]; rfl
              · exact hany
        rcases hpre hmem with hnf | hany
        · rcases List.mem_cons.1 hmem with hxe | htail
          · subst hxe
            have hread_e : (readSights s (look correct env u s acc e).reads).any (fun l => l.stat.ino == e.2.ino) = true := by
              unfold look
              have hnsk : ((env.onlineOnly e.2 && !correct.readsOnlineOnly) || blocked u e.1 ||
                  (fits correct acc.memory e.2 && correct.skip != .never) ||
                  (!correct.retries && !namesWith correct env s.msg e.1)) = false := by
                have hro : correct.readsOnlineOnly = false := rfl
                have hrt : correct.retries = true := rfl
                simp [hro, hrt, hmk'.2.1, hmk'.2.2, hnf]
              simp only [hnsk, Bool.false_eq_true, ↓reduceIte]
              unfold readableAs at hread
              cases hlu : lookup s.view e.1 with
              | none => simp [hlu] at hread
              | some f =>
                simp only [hlu, Option.any_some, beq_iff_eq] at hread
                simp only [hread, decide_true, Bool.true_or, ↓reduceIte, readSights,
                  List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hlu,
                  Option.map_some, List.any_append, List.any_cons, beq_self_eq_true, Bool.true_or,
                  Bool.or_true]
            have hsub_rs : ∀ (ys : Table) (a : Looked),
                (readSights s a.reads).any (fun l => l.stat.ino == e.2.ino) = true →
                (readSights s (ys.foldl (look correct env u s) a).reads).any (fun l => l.stat.ino == e.2.ino) = true := by
              intro ys
              induction ys with
              | nil => intro a ha; exact ha
              | cons y ys ihy =>
                intro a ha
                simp only [List.foldl_cons]
                apply ihy
                unfold look
                split
                · exact ha
                · cases hlu : lookup s.view y.1 with
                  | none => exact ha
                  | some f =>
                    simp only
                    split
                    · unfold readSights at ha ⊢; rw [List.filterMap_append, List.any_append, ha]; rfl
                    · exact ha
            exact hsub_rs xs _ hread_e
          · apply ih _ _ htail
            intro _
            unfold look
            split
            · exact Or.inl hnf
            · cases hlu : lookup s.view x.1 with
              | none => exact Or.inl hnf
              | some f =>
                simp only
                split <;> rename_i hfit
                · have hfstat : f.stat = x.2 := by simpa [correct] using hfit
                  by_cases hxi : x.2.ino = e.2.ino
                  · right
                    simp only [readSights, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
                      hlu, Option.map_some, List.any_append, List.any_cons, hfstat, hxi,
                      beq_self_eq_true, Bool.true_or, Bool.or_true]
                  · left
                    unfold fits; rw [knownOf_learn]; simp only [hxi, ↓reduceIte]; exact hnf
                · exact Or.inl hnf
        · exact hstep_pres acc hany
    have hrl := hlearn_es es ⟨start, []⟩ (fun _ => Or.inl hsf) he_es
    rw [← hreads_eq] at hrl
    unfold learns learnedIn
    change (ownSight out.index s.msg ++ readSights s out.reads).any (fun l => l.stat.ino == e.2.ino) = true
    rw [List.any_append, hrl, Bool.or_true]

end AnthologyIndex

