import AnthologyIndex.MemoryProofs

namespace AnthologyIndex

open AnthologyWatch (Path Meta Table find keys inoAt wanted dedup
  find_none_iff find_some_mem find_of_mem find_cons find_append find_filter_key
  mem_dedup nodup_dedup)

theorem sights_append (cfg : Config) (env : Env) (i : Index) (a b : List Step) :
    sights cfg env i (a ++ b) = sights cfg env i a ++ sights cfg env (runFrom cfg env i a) b := by
  induction a generalizing i with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.cons_append, sights, List.append_assoc]
    rw [ih]
    rfl

theorem sights_snoc (cfg : Config) (env : Env) (steps : List Step) (s : Step) :
    sights cfg env .empty (steps ++ [s]) =
      sights cfg env .empty steps ++ sightsIn env s (run cfg env (steps ++ [s])) := by
  rw [sights_append, run_snoc]
  simp [sights, run]

theorem mem_from_sights (env : Env) (steps : List Step) (ino : Nat) (k : Known) (m : Meta)
    (hk : knownOf (run correct env steps).memory ino = some k) (hs : k.stat = some m) :
    ⟨k.since, m, k.content⟩ ∈ sights correct env .empty steps := by
  revert ino k m
  refine list_snoc_ind (P := fun st => ∀ ino k m, knownOf (run correct env st).memory ino = some k →
      k.stat = some m → ⟨k.since, m, k.content⟩ ∈ sights correct env .empty st)
    (fun _ _ _ hk _ => by simp [run, runFrom, Index.empty, knownOf] at hk)
    (fun st s ih ino k m hk hs => ?_) steps
  · rw [sights_snoc]
    rw [run_snoc] at hk
    cases hm : s.msg with
    | rootLost =>
      simp [stepWith, hm, correct, quiet] at hk
      exact List.mem_append_left _ (ih ino k m hk hs)
    | _ =>
      have hst : stepWith correct env (run correct env st) s = refresh correct env (run correct env st) s := by
        unfold stepWith; rw [hm]
      have hwj := coreWF_step (coreWF_run env st) s
      let j := (stepWith correct env (run correct env st) s).index
      have htbl_j : j.table = prune correct env (nextUnreadable correct env (run correct env st) s.msg) s.view
          (filesWith correct (nextEntries correct (run correct env st) s)) := by
        change (stepWith correct env (run correct env st) s).index.table = _
        rw [hst]; rfl
      have hunr_j : j.unreadable = nextUnreadable correct env (run correct env st) s.msg := by
        change (stepWith correct env (run correct env st) s).index.unreadable = _
        rw [hst]; rfl
      have hmem_eq : j.memory = ((j.table.filter (fun e => listedWith correct env s.view e.1)).foldl
          (look correct env j.unreadable s)
          ⟨recordWritten correct env j.table
            (doubtNamed correct env s.msg j.table (carryAll correct env (run correct env st).table j.table (run correct env st).memory))
            s.msg, []⟩).memory := by
        change (stepWith correct env (run correct env st) s).index.memory = _
        rw [hst, htbl_j, hunr_j]; unfold refresh gather restoreDoubted
        have hds : correct.doubtSticks = true := rfl
        have hfu : correct.forgetsUnindexed = false := rfl
        simp only [hds, hfu, ↓reduceIte, Bool.false_eq_true]
      have hdoubt : ∀ k0, knownOf (doubtNamed correct env s.msg j.table
          (carryAll correct env (run correct env st).table j.table (run correct env st).memory)) ino = some k0 →
          k0.stat = some m → ⟨k0.since, m, k0.content⟩ ∈ sights correct env .empty st := by
        intro k0 hk0 hs0
        rw [knownOf_doubtNamed, Option.map_eq_some_iff] at hk0
        obtain ⟨k1, hk1, hk10⟩ := hk0
        have hk1_eq : k1.stat = some m ∧ k1.since = k0.since ∧ k1.content = k0.content := by
          split at hk10
          · subst hk10; unfold unlessRacy at hs0 ⊢; split at hs0
            · cases hs0
            · rename_i hnr; simp only [hnr]; exact ⟨hs0, rfl, rfl⟩
          · subst hk10; exact ⟨hs0, rfl, rfl⟩
        rw [knownOf_carryAll] at hk1
        split at hk1
        · have hcar : carriedWith correct env (run correct env st).table j.table (run correct env st).memory ino =
              (ownKnown correct env j.table (run correct env st).memory ino).or
                (inheritedWith correct env (run correct env st).table j.table (run correct env st).memory ino) := rfl
          rw [hcar] at hk1
          cases hok : ownKnown correct env j.table (run correct env st).memory ino with
          | some k2 =>
            rw [hok, Option.some_or] at hk1; cases hk1
            have hk2 := (Option.filter_eq_some_iff.1 hok).1
            rw [← hk1_eq.2.1, ← hk1_eq.2.2]
            exact ih ino k1 m hk2 hk1_eq.1
          | none =>
            rw [hok, Option.none_or] at hk1
            have hnone := inherited_stat_none hok hk1
            rw [hnone] at hk1_eq; cases hk1_eq.1
        · cases hk1
      have hrec : ∀ k0, knownOf (recordWritten correct env j.table
          (doubtNamed correct env s.msg j.table (carryAll correct env (run correct env st).table j.table (run correct env st).memory)) s.msg)
          ino = some k0 → k0.stat = some m →
          ⟨k0.since, m, k0.content⟩ ∈ sights correct env .empty st ++ sightsIn env s (run correct env (st ++ [s])) := by
        intro k0 hk0 hs0
        cases hm' : s.msg with
        | own rs w =>
          rw [hm'] at hk0 hdoubt
          cases w with
          | none => exact List.mem_append_left _ (hdoubt k0 hk0 hs0)
          | some w =>
            unfold recordWritten at hk0
            cases hf : find j.table w.path with
            | none => simp only [hf] at hk0; exact List.mem_append_left _ (hdoubt k0 hk0 hs0)
            | some m0 =>
              have hrw : knownOf (learn (doubtNamed correct env (.own rs (some w)) j.table
                  (carryAll correct env (run correct env st).table j.table (run correct env st).memory)) m0.ino
                  (unlessRacy correct env ⟨some m0, w.content, w.since, false⟩)) ino = some k0 := by
                cases hw' : w.what <;> simpa [hf, hw', correct] using hk0
              rw [knownOf_learn] at hrw
              split at hrw
              · cases hrw
                unfold unlessRacy at hs0
                split at hs0
                · cases hs0
                · rename_i hnr
                  have hlt : env.mtime m0 < w.since := by
                    simp only [correct, Bool.true_and, racy, Option.any_some, decide_eq_true_eq] at hnr
                    omega
                  have hm0e : m0 = m := Option.some.inj hs0
                  subst hm0e
                  have hur : unlessRacy correct env ⟨some m0, w.content, w.since, false⟩ =
                      ⟨some m0, w.content, w.since, false⟩ := by
                    unfold unlessRacy; split
                    · exact absurd ‹_› hnr
                    · rfl
                  rw [hur]
                  apply List.mem_append_right
                  unfold sightsIn ownSight
                  rw [run_snoc]
                  simp only [hm', List.mem_append, List.mem_filter]
                  left
                  exact ⟨by change ({ since := w.since, stat := m0, content := w.content } : Sight) ∈
                      ((find j.table w.path).map _).toList; rw [hf]; simp, by simp [hlt]⟩
              · exact List.mem_append_left _ (hdoubt k0 hrw hs0)
        | _ => rw [hm'] at hk0 hdoubt; exact List.mem_append_left _ (hdoubt k0 hk0 hs0)
      have hlook : ∀ (es : Table) (acc : Looked),
          (∀ e ∈ es, e ∈ j.table) →
          (∀ k0, knownOf acc.memory ino = some k0 → k0.stat = some m →
            ⟨k0.since, m, k0.content⟩ ∈ sights correct env .empty st ++ sightsIn env s (run correct env (st ++ [s]))) →
          ∀ k0, knownOf (es.foldl (look correct env j.unreadable s) acc).memory ino = some k0 →
          k0.stat = some m →
          ⟨k0.since, m, k0.content⟩ ∈ sights correct env .empty st ++ sightsIn env s (run correct env (st ++ [s])) := by
        intro es
        induction es with
        | nil => intro acc _ ha k0 hk0 hs0; exact ha k0 hk0 hs0
        | cons e es ihe =>
          intro acc hsub ha
          simp only [List.foldl_cons]
          apply ihe _ (fun x hx => hsub x (List.mem_cons_of_mem e hx))
          intro k0 hk0 hs0
          unfold look at hk0
          split at hk0
          · exact ha k0 hk0 hs0
          · rename_i hnsk
            cases hlu : lookup s.view e.1 with
            | none => simp only [hlu] at hk0; exact ha k0 hk0 hs0
            | some f =>
              simp only [hlu] at hk0
              split at hk0
              · rename_i hfit
                have hfstat : f.stat = e.2 := by simpa [correct] using hfit
                simp only at hk0
                rw [knownOf_learn] at hk0
                split at hk0
                · cases hk0
                  cases hs0
                  have hon : env.onlineOnly e.2 = false := by
                    cases ho : env.onlineOnly e.2 with
                    | false => rfl
                    | true => exact absurd (by simp [correct, ho]) hnsk
                  have hkf := hwj.table_files e (hsub e (List.mem_cons_self ..))
                  have hkind : e.2.kind = .file := of_decide_eq_true (Bool.and_eq_true_iff.1 hkf).2
                  apply List.mem_append_right
                  unfold sightsIn sightsOf
                  apply List.mem_append_right
                  rw [List.mem_filterMap]
                  refine ⟨(e.1, f), lookup_mem hlu, ?_⟩
                  simp [hfstat, hkind, hon]
                · exact ha k0 hk0 hs0
              · exact ha k0 hk0 hs0
      change knownOf j.memory ino = some k at hk
      rw [hmem_eq] at hk
      exact hlook _ _ (fun e he => (List.mem_filter.1 he).1) hrec k hk hs

theorem steadySinceNamed_inv (env : Env) (m : Meta) (c : Content) (rest : List Step)
    (named : Bool) (i : Index)
    (hst : steadySinceNamed correct env m c named i rest = true)
    (hpre : named = true → ∀ k, knownOf i.memory m.ino = some k → k.stat = some m →
      racy env k = false ∨ k.content = c) :
    ∀ k, knownOf (runFrom correct env i rest).memory m.ino = some k → k.stat = some m →
      racy env k = false ∨ k.content = c := by
  induction rest generalizing named i with
  | nil =>
    simp only [steadySinceNamed] at hst
    exact hpre hst
  | cons s rest ih =>
    simp only [steadySinceNamed, runFrom, List.foldl_cons] at hst ⊢
    apply ih _ _ hst
    intro hcond k hk hs
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Bool.or_eq_true,
      bne_iff_ne, ne_eq, beq_iff_eq] at hcond
    obtain ⟨hn_or, hsights⟩ := hcond
    let j := (stepWith correct env i s).index
    cases hm : s.msg with
    | rootLost =>
      simp only [stepWith, hm, correct, quiet] at hk hn_or
      rcases hn_or with hnamed | hnf
      · exact hpre hnamed k hk hs
      · exfalso
        unfold namesFile at hnf
        rw [List.any_eq_true] at hnf
        obtain ⟨f, _, hf⟩ := hnf
        simp [names, namesWith] at hf
    | _ =>
      have hst' : stepWith correct env i s = refresh correct env i s := by unfold stepWith; rw [hm]
      have hwj_files : ∀ e ∈ j.table, keepFile e.1 e.2 = true := by
        change ∀ e ∈ (stepWith correct env i s).index.table, _
        rw [hst']; unfold refresh; dsimp only; rw [prune_correct, filesWith_correct]
        exact fun e he => (mem_files he).2
      have htbl_j : j.table = prune correct env (nextUnreadable correct env i s.msg) s.view
          (filesWith correct (nextEntries correct i s)) := by
        change (stepWith correct env i s).index.table = _
        rw [hst']; rfl
      have hunr_j : j.unreadable = nextUnreadable correct env i s.msg := by
        change (stepWith correct env i s).index.unreadable = _
        rw [hst']; rfl
      have hmem_eq : j.memory = ((j.table.filter (fun e => listedWith correct env s.view e.1)).foldl
          (look correct env j.unreadable s)
          ⟨recordWritten correct env j.table
            (doubtNamed correct env s.msg j.table (carryAll correct env i.table j.table i.memory)) s.msg, []⟩).memory := by
        change (stepWith correct env i s).index.memory = _
        rw [hst', htbl_j, hunr_j]; unfold refresh gather restoreDoubted
        have hds : correct.doubtSticks = true := rfl
        have hfu : correct.forgetsUnindexed = false := rfl
        simp only [hds, hfu, ↓reduceIte, Bool.false_eq_true]
      have hdoubt : ∀ k0, knownOf (doubtNamed correct env s.msg j.table
          (carryAll correct env i.table j.table i.memory)) m.ino = some k0 →
          k0.stat = some m → racy env k0 = false ∨ k0.content = c := by
        intro k0 hk0 hs0
        rw [knownOf_doubtNamed, Option.map_eq_some_iff] at hk0
        obtain ⟨k1, hk1, hk10⟩ := hk0
        have hnf_eq : j.table.any (fun f => f.2.ino == m.ino && namesWith correct env s.msg f.1) =
            namesFile env s.msg j.table m.ino := rfl
        rw [hnf_eq] at hk10
        rcases hn_or with hnamed | hnf
        · have hk1_eq : k1.stat = some m ∧ (racy env k1 = false → racy env k0 = false) ∧ k1.content = k0.content := by
            split at hk10
            · subst hk10; unfold unlessRacy at hs0 ⊢; split at hs0
              · cases hs0
              · rename_i hnr; simp only [hnr]; exact ⟨hs0, id, rfl⟩
            · subst hk10; exact ⟨hs0, id, rfl⟩
          rw [knownOf_carryAll] at hk1
          split at hk1
          · have hcar : carriedWith correct env i.table j.table i.memory m.ino =
                (ownKnown correct env j.table i.memory m.ino).or
                  (inheritedWith correct env i.table j.table i.memory m.ino) := rfl
            rw [hcar] at hk1
            cases hok : ownKnown correct env j.table i.memory m.ino with
            | some k2 =>
              rw [hok, Option.some_or] at hk1; cases hk1
              have hk2 := (Option.filter_eq_some_iff.1 hok).1
              rcases hpre hnamed k1 hk2 hk1_eq.1 with hr | hc
              · exact Or.inl (hk1_eq.2.1 hr)
              · exact Or.inr (hk1_eq.2.2 ▸ hc)
            | none =>
              rw [hok, Option.none_or] at hk1
              rw [inherited_stat_none hok hk1] at hk1_eq; cases hk1_eq.1
          · cases hk1
        · rw [hnf] at hk10
          simp only [↓reduceIte] at hk10
          subst hk10
          unfold unlessRacy at hs0 ⊢
          split at hs0
          · cases hs0
          · rename_i hnr
            left
            cases hr : racy env k1 with
            | false => simp [hr]
            | true => exact absurd (by simp [correct, hr]) hnr
      have hrec : ∀ k0, knownOf (recordWritten correct env j.table
          (doubtNamed correct env s.msg j.table (carryAll correct env i.table j.table i.memory)) s.msg) m.ino = some k0 →
          k0.stat = some m → racy env k0 = false ∨ k0.content = c := by
        intro k0 hk0 hs0
        cases hm' : s.msg with
        | own rs w =>
          rw [hm'] at hk0 hdoubt
          cases w with
          | none => exact hdoubt k0 hk0 hs0
          | some w =>
            unfold recordWritten at hk0
            cases hf : find j.table w.path with
            | none => simp only [hf] at hk0; exact hdoubt k0 hk0 hs0
            | some m0 =>
              have hrw : knownOf (learn (doubtNamed correct env (.own rs (some w)) j.table
                  (carryAll correct env i.table j.table i.memory)) m0.ino
                  (unlessRacy correct env ⟨some m0, w.content, w.since, false⟩)) m.ino = some k0 := by
                cases hw' : w.what <;> simpa [hf, hw', correct] using hk0
              rw [knownOf_learn] at hrw
              split at hrw
              · cases hrw
                unfold unlessRacy at hs0 ⊢
                split at hs0
                · cases hs0
                · rename_i hnr
                  left
                  cases hr : racy env ⟨some m0, w.content, w.since, false⟩ with
                  | false => simp [hr]
                  | true => exact absurd (by simp [correct, hr]) hnr
              · exact hdoubt k0 hrw hs0
        | _ => rw [hm'] at hk0 hdoubt; exact hdoubt k0 hk0 hs0
      have hlook : ∀ (es : Table) (acc : Looked),
          (∀ e ∈ es, e ∈ j.table) →
          (∀ k0, knownOf acc.memory m.ino = some k0 → k0.stat = some m → racy env k0 = false ∨ k0.content = c) →
          ∀ k0, knownOf (es.foldl (look correct env j.unreadable s) acc).memory m.ino = some k0 →
          k0.stat = some m → racy env k0 = false ∨ k0.content = c := by
        intro es
        induction es with
        | nil => intro acc _ ha k0 hk0 hs0; exact ha k0 hk0 hs0
        | cons e es ihe =>
          intro acc hsub ha
          simp only [List.foldl_cons]
          apply ihe _ (fun x hx => hsub x (List.mem_cons_of_mem e hx))
          intro k0 hk0 hs0
          unfold look at hk0
          split at hk0
          · exact ha k0 hk0 hs0
          · rename_i hnsk
            cases hlu : lookup s.view e.1 with
            | none => simp only [hlu] at hk0; exact ha k0 hk0 hs0
            | some f =>
              simp only [hlu] at hk0
              split at hk0
              · rename_i hfit
                have hfstat : f.stat = e.2 := by simpa [correct] using hfit
                simp only at hk0
                rw [knownOf_learn] at hk0
                split at hk0
                · cases hk0
                  cases hs0
                  have hon : env.onlineOnly e.2 = false := by
                    cases ho : env.onlineOnly e.2 with
                    | false => rfl
                    | true => exact absurd (by simp [correct, ho]) hnsk
                  have hkf := hwj_files e (hsub e (List.mem_cons_self ..))
                  have hkind : e.2.kind = .file := of_decide_eq_true (Bool.and_eq_true_iff.1 hkf).2
                  have hmem_s : ⟨s.now, e.2, f.content⟩ ∈ sightsIn env s j := by
                    unfold sightsIn sightsOf
                    apply List.mem_append_right
                    rw [List.mem_filterMap]
                    exact ⟨(e.1, f), lookup_mem hlu, by simp [hfstat, hkind, hon]⟩
                  have hsc := hsights ⟨s.now, e.2, f.content⟩ hmem_s
                  rcases hsc with hne | hce
                  · exact absurd rfl hne
                  · exact Or.inr hce
                · exact ha k0 hk0 hs0
              · exact ha k0 hk0 hs0
      change knownOf j.memory m.ino = some k at hk
      rw [hmem_eq] at hk
      exact hlook _ _ (fun e he => (List.mem_filter.1 he).1) hrec k hk hs

theorem editsShow_pair {env : Env} {xs ys : List Sight} (he : editsShow env (xs ++ ys))
    {a b : Sight} (ha : a ∈ xs) (hb : b ∈ ys) (hstat : a.stat = b.stat)
    (hnr : ¬ a.since ≤ env.mtime a.stat) : a.content = b.content := by
  unfold editsShow at he
  rw [List.pairwise_append] at he
  rcases he.2.2 a ha b hb hstat with hc | hle
  · exact hc
  · exact absurd hle hnr

theorem readable_file_is_current_proof : ReadableFileIsCurrent correct := by
  intro env steps s p e hl hmsg hedits hnosil hfp hlu hview_agree htbl_agree hon hbl hel
  let i := run correct env steps
  let out := stepWith correct env i s
  let j := out.index
  have hstep : out = refresh correct env i s := by
    unfold out stepWith
    cases hm : s.msg with
    | rootLost => exact absurd hm hmsg
    | _ => rfl
  have hwj := indexWF_run hl (steps ++ [s])
  rw [run_snoc] at hfp htbl_agree hbl hwj
  have hkind : e.stat.kind = .file :=
    of_decide_eq_true (Bool.and_eq_true_iff.1 (hwj.table_files (p, e.stat) (find_some_mem hfp))).2
  have htbl_j : j.table = prune correct env (nextUnreadable correct env i s.msg) s.view
      (filesWith correct (nextEntries correct i s)) := by
    change out.index.table = _
    rw [hstep]; rfl
  have hunr_j : j.unreadable = nextUnreadable correct env i s.msg := by
    change out.index.unreadable = _
    rw [hstep]; rfl
  have hmem_eq : j.memory = ((j.table.filter (fun x => listedWith correct env s.view x.1)).foldl
      (look correct env j.unreadable s)
      ⟨recordWritten correct env j.table
        (doubtNamed correct env s.msg j.table (carryAll correct env i.table j.table i.memory)) s.msg, []⟩).memory := by
    change out.index.memory = _
    rw [hstep, htbl_j, hunr_j]; unfold refresh gather restoreDoubted
    have hds : correct.doubtSticks = true := rfl
    have hfu : correct.forgetsUnindexed = false := rfl
    simp only [hds, hfu, ↓reduceIte, Bool.false_eq_true]
  have hp_es : (p, e.stat) ∈ j.table.filter (fun x => listedWith correct env s.view x.1) :=
    List.mem_filter.2 ⟨find_some_mem hfp, by rw [listedWith_correct]; exact hel⟩
  have hhas_stat : ∃ k, knownOf j.memory e.stat.ino = some k ∧ k.stat = some e.stat := by
    have hlook : ∀ (es : Table) (acc : Looked),
        (∀ x ∈ es, x ∈ j.table) →
        ((p, e.stat) ∈ es ∨ ∃ k, knownOf acc.memory e.stat.ino = some k ∧ k.stat = some e.stat) →
        ∃ k, knownOf (es.foldl (look correct env j.unreadable s) acc).memory e.stat.ino = some k ∧
          k.stat = some e.stat := by
      intro es
      induction es with
      | nil =>
        intro acc _ hor
        rcases hor with h | h
        · cases h
        · exact h
      | cons x xs ih =>
        intro acc hsub hor
        simp only [List.foldl_cons]
        apply ih _ (fun y hy => hsub y (List.mem_cons_of_mem x hy))
        rcases hor with hmem | hhas
        · rcases List.mem_cons.1 hmem with rfl | htail
          · right
            unfold look
            by_cases hskip : ((env.onlineOnly e.stat && !correct.readsOnlineOnly) || blocked j.unreadable p ||
                (fits correct acc.memory e.stat && correct.skip != .never) ||
                (!correct.retries && !namesWith correct env s.msg p)) = true
            · simp only [hskip, ↓reduceIte]
              have hfit : fits correct acc.memory e.stat = true := by
                have hro : correct.readsOnlineOnly = false := rfl
                have hrt : correct.retries = true := rfl
                have hsk : (correct.skip != .never) = true := by decide
                have hbl' : blocked j.unreadable p = false := hbl
                simp only [hon, hbl', hro, hrt, hsk, Bool.false_and, Bool.false_or, Bool.or_false,
                  Bool.not_true, Bool.and_true] at hskip
                exact hskip
              unfold fits at hfit
              cases hk0 : knownOf acc.memory e.stat.ino with
              | none => simp [hk0] at hfit
              | some k0 =>
                simp only [hk0, Option.any_some] at hfit
                cases hs0 : k0.stat with
                | none => simp [hs0] at hfit
                | some o0 =>
                  have hsk : correct.skip = .sameStat := rfl
                  simp only [hs0, Option.any_some, hsk, reduceCtorEq, ↓reduceIte, beq_iff_eq] at hfit
                  exact ⟨k0, rfl, by rw [hs0, hfit]⟩
            · simp only [hskip, Bool.false_eq_true, ↓reduceIte, hlu, decide_true, Bool.true_or]
              refine ⟨⟨some e.stat, e.content, s.now, false⟩, ?_, rfl⟩
              rw [knownOf_learn]; simp
          · exact Or.inl htail
        · right
          obtain ⟨k0, hk0, hs0⟩ := hhas
          unfold look
          split
          · exact ⟨k0, hk0, hs0⟩
          · rename_i hnsk
            cases hlu' : lookup s.view x.1 with
            | none => exact ⟨k0, hk0, hs0⟩
            | some f =>
              simp only
              split
              · by_cases hxi : x.2.ino = e.stat.ino
                · have hxbl : blocked j.unreadable x.1 = false := by
                    cases hb : blocked j.unreadable x.1 with
                    | false => rfl
                    | true => exact absurd (by simp [hb]) hnsk
                  have hxeq : x.2 = e.stat := by
                    rcases htbl_agree x (hsub x (List.mem_cons_self ..)) hxi with h1 | h2
                    · exact h1
                    · rw [hxbl] at h2; cases h2
                  refine ⟨⟨some x.2, f.content, s.now, false⟩, ?_, by simp [hxeq]⟩
                  rw [knownOf_learn]; simp [hxi]
                · refine ⟨k0, ?_, hs0⟩
                  rw [knownOf_learn]; simp [hxi, hk0]
              · exact ⟨k0, hk0, hs0⟩
    rw [hmem_eq]
    exact hlook _ _ (fun x hx => (List.mem_filter.1 hx).1) (Or.inl hp_es)
  obtain ⟨k, hk, hks⟩ := hhas_stat
  have hb_sight : ⟨s.now, e.stat, e.content⟩ ∈ sightsOf env s.now s.view := by
    unfold sightsOf
    rw [List.mem_filterMap]
    exact ⟨(p, e), lookup_mem hlu, by simp [hkind, hon]⟩
  have hkc : k.content = e.content := by
    unfold noSilentEdit at hnosil
    rcases Bool.or_eq_true_iff.1 hnosil with hrecheck | hsteady
    · have hlook_cont : ∀ (es : Table) (acc : Looked),
          (∀ x ∈ es, x ∈ j.table) →
          (∀ k0, knownOf acc.memory e.stat.ino = some k0 → k0.stat = some e.stat → k0.content = e.content) →
          ∀ k0, knownOf (es.foldl (look correct env j.unreadable s) acc).memory e.stat.ino = some k0 →
          k0.stat = some e.stat → k0.content = e.content := by
        intro es
        induction es with
        | nil => intro acc _ ha k0 hk0 hs0; exact ha k0 hk0 hs0
        | cons x xs ih =>
          intro acc hsub ha
          simp only [List.foldl_cons]
          apply ih _ (fun y hy => hsub y (List.mem_cons_of_mem x hy))
          intro k0 hk0 hs0
          unfold look at hk0
          split at hk0
          · exact ha k0 hk0 hs0
          · cases hlu' : lookup s.view x.1 with
            | none => simp only [hlu'] at hk0; exact ha k0 hk0 hs0
            | some f =>
              simp only [hlu'] at hk0
              split at hk0
              · rename_i hfit
                have hfstat : f.stat = x.2 := by simpa [correct] using hfit
                simp only at hk0; rw [knownOf_learn] at hk0
                split at hk0
                · cases hk0
                  have hxeq : x.2 = e.stat := Option.some.inj hs0
                  exact hview_agree (x.1, f) (lookup_mem hlu') (hfstat.trans hxeq)
                · exact ha k0 hk0 hs0
              · exact ha k0 hk0 hs0
      have hdoubt_cont : ∀ k0, knownOf (doubtNamed correct env s.msg j.table
          (carryAll correct env i.table j.table i.memory)) e.stat.ino = some k0 →
          k0.stat = some e.stat → k0.content = e.content := by
        intro k0 hk0 hs0
        rw [knownOf_doubtNamed, Option.map_eq_some_iff] at hk0
        obtain ⟨k1, hk1, hk10⟩ := hk0
        have hnf_eq : j.table.any (fun f => f.2.ino == e.stat.ino && namesWith correct env s.msg f.1) =
            namesFile env s.msg j.table e.stat.ino := rfl
        rw [hnf_eq] at hk10
        have hk1_info : k1.stat = some e.stat ∧ k1.content = k0.content ∧
            (namesFile env s.msg j.table e.stat.ino = true → racy env k1 = false) := by
          by_cases hnf : namesFile env s.msg j.table e.stat.ino = true
          · simp only [hnf, ↓reduceIte] at hk10
            subst hk10; unfold unlessRacy at hs0
            split at hs0
            · cases hs0
            · rename_i hnr
              have hnr : racy env k1 = false := by
                cases hr' : racy env k1 with
                | false => rfl
                | true => exact absurd (by simp [correct, hr']) hnr
              exact ⟨hs0, by unfold unlessRacy; split <;> rfl, fun _ => hnr⟩
          · simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hk10
            subst hk10; exact ⟨hs0, rfl, fun h => absurd h hnf⟩
        rw [knownOf_carryAll] at hk1
        split at hk1
        · have hcar : carriedWith correct env i.table j.table i.memory e.stat.ino =
              (ownKnown correct env j.table i.memory e.stat.ino).or
                (inheritedWith correct env i.table j.table i.memory e.stat.ino) := rfl
          rw [hcar] at hk1
          cases hok : ownKnown correct env j.table i.memory e.stat.ino with
          | some k2 =>
            rw [hok, Option.some_or] at hk1; cases hk1
            have hk2 := (Option.filter_eq_some_iff.1 hok).1
            unfold recheckedFile at hrecheck
            rw [run_snoc] at hrecheck
            have hrc := hrecheck
            rw [hk2] at hrc
            simp only [Option.all_some, hk1_info.1, bne_self_eq_false, Bool.false_or,
              Bool.or_eq_true, Bool.not_eq_true'] at hrc
            have hnr : racy env k1 = false := by
              rcases hrc with hr | hnf
              · exact hr
              · exact hk1_info.2.2 hnf
            have hle_neg : ¬ k1.since ≤ env.mtime e.stat := by
              unfold racy at hnr
              simp only [hk1_info.1, Option.any_some, decide_eq_false_iff_not] at hnr
              exact hnr
            have ha_mem : ⟨k1.since, e.stat, k1.content⟩ ∈ sights correct env .empty steps :=
              mem_from_sights env steps e.stat.ino k1 e.stat hk2 hk1_info.1
            rw [sights_snoc] at hedits
            have heq := editsShow_pair hedits ha_mem (List.mem_append_right _ hb_sight) rfl hle_neg
            exact hk1_info.2.1 ▸ heq
          | none =>
            rw [hok, Option.none_or] at hk1
            rw [inherited_stat_none hok hk1] at hk1_info; cases hk1_info.1
        · cases hk1
      have hrec_cont : ∀ k0, knownOf (recordWritten correct env j.table
          (doubtNamed correct env s.msg j.table (carryAll correct env i.table j.table i.memory)) s.msg)
          e.stat.ino = some k0 → k0.stat = some e.stat → k0.content = e.content := by
        intro k0 hk0 hs0
        cases hm' : s.msg with
        | own rs w =>
          rw [hm'] at hk0 hdoubt_cont
          cases w with
          | none => exact hdoubt_cont k0 hk0 hs0
          | some w =>
            unfold recordWritten at hk0
            cases hf : find j.table w.path with
            | none => simp only [hf] at hk0; exact hdoubt_cont k0 hk0 hs0
            | some m0 =>
              have hrw : knownOf (learn (doubtNamed correct env (.own rs (some w)) j.table
                  (carryAll correct env i.table j.table i.memory)) m0.ino
                  (unlessRacy correct env ⟨some m0, w.content, w.since, false⟩)) e.stat.ino = some k0 := by
                cases hw' : w.what <;> simpa [hf, hw', correct] using hk0
              rw [knownOf_learn] at hrw
              split at hrw
              · cases hrw
                unfold unlessRacy at hs0
                split at hs0
                · cases hs0
                · rename_i hnr
                  have hlt : env.mtime m0 < w.since := by
                    simp only [correct, Bool.true_and, racy, Option.any_some, decide_eq_true_eq] at hnr
                    omega
                  have hm0e : m0 = e.stat := Option.some.inj hs0
                  have hlt' : env.mtime e.stat < w.since := by rw [← hm0e]; exact hlt
                  have ha_mem : ({ since := w.since, stat := e.stat, content := w.content } : Sight) ∈
                      (ownSight j s.msg).filter (fun x => decide (env.mtime x.stat < x.since)) := by
                    rw [List.mem_filter]
                    exact ⟨by simp [ownSight, hm', hf, hm0e], by simp [hlt']⟩
                  rw [sights_snoc] at hedits
                  have hed2 : editsShow env (sightsIn env s j) := by
                    unfold editsShow at hedits ⊢
                    rw [run_snoc] at hedits
                    exact (List.pairwise_append.1 hedits).2.1
                  have huc : (unlessRacy correct env ⟨some m0, w.content, w.since, false⟩).content = w.content := by
                    unfold unlessRacy; split <;> rfl
                  rw [huc]
                  exact editsShow_pair hed2 ha_mem hb_sight rfl (fun h => Nat.not_le.2 hlt' h)
              · exact hdoubt_cont k0 hrw hs0
        | _ => rw [hm'] at hk0 hdoubt_cont; exact hdoubt_cont k0 hk0 hs0
      rw [hmem_eq] at hk
      exact hlook_cont _ _ (fun x hx => (List.mem_filter.1 hx).1) hrec_cont k hk hks
    · have hst_inv := steadySinceNamed_inv env e.stat e.content (steps ++ [s]) false .empty hsteady
        (fun h => by cases h)
      have hrf : runFrom correct env .empty (steps ++ [s]) = j := by rw [← run, run_snoc]
      rw [hrf] at hst_inv
      rcases hst_inv k hk hks with hnr | hce
      · have hle_neg : ¬ k.since ≤ env.mtime e.stat := by
          unfold racy at hnr
          simp only [hks, Option.any_some, decide_eq_false_iff_not] at hnr
          exact hnr
        have ha_mem : ⟨k.since, e.stat, k.content⟩ ∈ sights correct env .empty (steps ++ [s]) :=
          mem_from_sights env (steps ++ [s]) e.stat.ino k e.stat (by rw [run_snoc]; exact hk) hks
        rw [sights_snoc] at ha_mem hedits
        rcases List.mem_append.1 ha_mem with ha_old | ha_new
        · exact editsShow_pair hedits ha_old (List.mem_append_right _ hb_sight) rfl hle_neg
        · unfold sightsIn at ha_new
          rcases List.mem_append.1 ha_new with ha_own | ha_view
          · have hed2 : editsShow env (sightsIn env s (run correct env (steps ++ [s]))) := by
              unfold editsShow at hedits ⊢
              exact (List.pairwise_append.1 hedits).2.1
            exact editsShow_pair hed2 ha_own hb_sight rfl hle_neg
          · unfold sightsOf at ha_view
            rw [List.mem_filterMap] at ha_view
            obtain ⟨f, hfmem, hfeq⟩ := ha_view
            split at hfeq
            · have hs_eq := Option.some.inj hfeq
              have hfst : f.2.stat = e.stat := congrArg Sight.stat hs_eq
              have hfc : f.2.content = k.content := congrArg Sight.content hs_eq
              rw [← hfc]; exact hview_agree f hfmem hfst
            · cases hfeq
      · exact hce
  have hra := rows_are_eligible_files_proof env (steps ++ [s]) p hl
  rw [run_snoc, hfp] at hra
  simp only [Option.any_some, hkind, decide_true, hel, Bool.and_self] at hra
  cases hr : j.rowAt p with
  | none => rw [hr] at hra; cases hra
  | some r =>
    obtain ⟨m', hfm', hrc, hrst⟩ := rows_show_last_known_proof env (steps ++ [s]) p r hl (by rw [run_snoc]; exact hr)
    rw [run_snoc] at hfm' hrc hrst
    have hmeq : m' = e.stat := by rw [hfp] at hfm'; exact Option.some.inj hfm'.symm
    subst hmeq
    refine ⟨r, by rw [run_snoc]; exact hr, by rw [hrc, contentOf, hk]; exact congrArg some hkc, ?_⟩
    exact hrst.2 ⟨hon, hbl, k, hk, hks⟩

theorem rowIn_rebuild (env : Env) (last : Nat → Option Content) (d : Disk) (p : Path) :
    rowIn (rebuild env last d) p =
      (find (files (stats d)) p).bind (fun m =>
        if eligible env p then
          some (linked correct env ⟨visibleFiles env (files (stats d)),
              keys ((files (stats d)).filter (fun e => eligible env e.1))⟩
            ⟨p, if env.onlineOnly m then last m.ino else (lookup d p).map (·.content),
              env.onlineOnly m, []⟩)
        else none) := by
  unfold rebuild rebuildWith
  dsimp only
  have hel_eq : ∀ q, eligibleWith correct env q = eligible env q := fun _ => rfl
  have hvis_eq : visibleFilesWith correct env (files (stats d)) = visibleFiles env (files (stats d)) := rfl
  simp only [hel_eq, hvis_eq]
  have hnd : (keys (files (stats d))).Nodup := keys_files_nodup (stats d)
  have hgen : ∀ (t : Table) (ts : Targets), (keys t).Nodup →
      rowIn ((t.filter (fun e => eligible env e.1)).map (fun e =>
        linked correct env ts ⟨e.1, if env.onlineOnly e.2 then last e.2.ino else (lookup d e.1).map (·.content),
          env.onlineOnly e.2, []⟩)) p =
      (find t p).bind (fun m => if eligible env p then
        some (linked correct env ts ⟨p, if env.onlineOnly m then last m.ino else (lookup d p).map (·.content),
          env.onlineOnly m, []⟩) else none) := by
    intro t ts htnd
    induction t with
    | nil => simp [rowIn, find]
    | cons e es ih =>
      simp only [keys, List.map_cons, List.nodup_cons] at htnd
      rw [List.filter_cons, find_cons]
      by_cases hep : e.1 = p
      · subst hep
        by_cases hel : eligible env e.1 = true
        · simp [hel, rowIn_cons, linked]
        · simp only [hel, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
          rw [ih htnd.2, find_none_iff.2 htnd.1]; rfl
      · by_cases hel : eligible env e.1 = true
        · simp only [hel, ↓reduceIte, List.map_cons, rowIn_cons, linked, hep]
          exact ih htnd.2
        · simp only [hel, Bool.false_eq_true, ↓reduceIte, hep]
          exact ih htnd.2
  exact hgen (files (stats d)) _ hnd

theorem sameRows_of_current {env : Env} (hl : Laws env) {steps : List Step} {d : Disk}
    (htbl : sameFiles (run correct env steps).table (stats d) = true)
    (hunr : (run correct env steps).unreadable = [])
    (hcur : ∀ p m f, find (run correct env steps).table p = some m → lookup d p = some f →
      eligible env p = true → env.onlineOnly m = false →
      ∃ k, knownOf (run correct env steps).memory m.ino = some k ∧ k.stat = some m ∧ k.content = f.content) :
    SameRows (run correct env steps) (rebuild env (lastKnown correct env steps) d) := by
  intro p
  let j := run correct env steps
  have hw : IndexWF env j := indexWF_run hl steps
  have hfind_eq : ∀ q, find j.table q = find (files (stats d)) q := by
    intro q
    have h1 := sameFiles_iff.1 htbl q
    have h2 : find (files j.table) q = find j.table q := by
      rw [find_files]
      cases hf : find j.table q with
      | none => rfl
      | some m => simp [hw.table_files (q, m) (find_some_mem hf)]
    rw [← h2, h1]
  have hvis_iff : ∀ q, q ∈ visibleFiles env j.table ↔ q ∈ visibleFiles env (files (stats d)) := by
    intro q; simp [mem_visibleFiles_iff, hfind_eq q]
  have hidx_iff : ∀ q, q ∈ j.paths ↔ q ∈ keys ((files (stats d)).filter (fun e => eligible env e.1)) := by
    intro q
    rw [indexWF_mem_paths_iff hw q, mem_visibleFiles_iff, hfind_eq q]
    simp only [keys, List.mem_map, List.mem_filter, Prod.exists]
    constructor
    · rintro ⟨⟨hs, hv⟩, hn⟩
      cases hf : find (files (stats d)) q with
      | none => simp [hf] at hs
      | some m =>
        refine ⟨q, m, ⟨find_some_mem hf, ?_⟩, rfl⟩
        unfold eligible; simp [hv, hn]
    · rintro ⟨_, m, ⟨hm, hel⟩, rfl⟩
      have hf := find_of_mem (keys_files_nodup (stats d)) hm
      unfold eligible at hel
      have ⟨hv, hn⟩ := Bool.and_eq_true_iff.1 hel
      exact ⟨⟨by simp [hf], hv⟩, hn⟩
  have htarget_eq : ∀ src l,
      targetWith correct env ⟨visibleFiles env j.table, j.paths⟩ src l =
      targetWith correct env ⟨visibleFiles env (files (stats d)),
        keys ((files (stats d)).filter (fun e => eligible env e.1))⟩ src l := by
    intro src l
    unfold targetWith
    have ham : correct.among = .visible := rfl
    have hlc : correct.linkChoice = .resolver := rfl
    have hku : correct.keepsUnindexedTargets = false := rfl
    simp only [ham, hlc, hku, Bool.false_or]
    rw [hl.resolve_by_key (visibleFiles env j.table) (visibleFiles env (files (stats d))) src l
      (fun x _ => hvis_iff x)]
    cases env.resolve (visibleFiles env (files (stats d))) src l with
    | none => rfl
    | some q =>
      simp only [Option.filter_some, List.contains_eq_mem]
      by_cases hq : q ∈ j.paths
      · simp [hq, (hidx_iff q).1 hq]
      · have hq' : q ∉ keys ((files (stats d)).filter (fun e => eligible env e.1)) :=
          fun h => hq ((hidx_iff q).2 h)
        simp [hq, hq']
  rw [hw.rows_exact p, rowIn_rebuild, ← hfind_eq p]
  cases hf : find j.table p with
  | none => simp [settle, Index.state, hf]
  | some m =>
    unfold settle
    simp only [Index.state, hf, listedWith_correct, Option.bind_some]
    by_cases hel : eligible env p = true
    · simp only [hel, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq]
      have hbl : blocked j.unreadable p = false := by simp [j, blocked, hunr]
      have huf : correct.unreadableIsFresh = false := rfl
      have hno : correct.nameOnlyAsEmpty = false := rfl
      have hcont : (knownOf j.memory m.ino).map (·.content) =
          if env.onlineOnly m then lastKnown correct env steps m.ino else (lookup d p).map (·.content) := by
        by_cases hon : env.onlineOnly m = true
        · simp only [hon, ↓reduceIte]
          exact remembers_last_read_proof env steps m.ino
        · have honf : env.onlineOnly m = false := by cases h' : env.onlineOnly m <;> simp_all
          simp only [honf, Bool.false_eq_true, ↓reduceIte]
          have hfs : find (stats d) p = some m := (find_files_some_iff.1 (hfind_eq p ▸ hf)).1
          rw [find_stats] at hfs
          cases hlu : lookup d p with
          | none => simp [hlu] at hfs
          | some f =>
            obtain ⟨k, hk, _, hkc⟩ := hcur p m f hf hlu hel honf
            change (knownOf j.memory m.ino).map (·.content) = some f.content
            rw [hk]; simp [hkc]
      have hstale : (env.onlineOnly m || blocked j.unreadable p && !correct.unreadableIsFresh ||
          !fits correct j.memory m) = env.onlineOnly m := by
        by_cases hon : env.onlineOnly m = true
        · simp [hon]
        · have honf : env.onlineOnly m = false := by cases h' : env.onlineOnly m <;> simp_all
          have hfs : find (stats d) p = some m := (find_files_some_iff.1 (hfind_eq p ▸ hf)).1
          rw [find_stats] at hfs
          cases hlu : lookup d p with
          | none => simp [hlu] at hfs
          | some f =>
            obtain ⟨k, hk, hks, _⟩ := hcur p m f hf hlu hel honf
            have hfit : fits correct j.memory m = true := by
              unfold fits
              change (knownOf j.memory m.ino).any _ = true
              rw [hk]; simp [hks, correct]
            simp [honf, hbl, hfit]
      simp only [hno, Bool.false_eq_true, ↓reduceIte, Option.or_none, hcont, hstale, linked,
        FileRow.mk.injEq, true_and]
      apply List.map_congr_left
      intro l _
      exact congrArg (l, ·) (htarget_eq p l)
    · simp [hel]

theorem settled_is_current_proof : SettledIsCurrent correct := by
  intro env steps d now hl hdok hedits htbl hunr hset
  apply sameRows_of_current hl htbl hunr
  intro p m f hf hlu hel hon
  have hmk : mustKnow env (run correct env steps) (p, m) = true := by
    simp [mustKnow, hel, hon, blocked, hunr]
  have hs := hset (p, m) (find_some_mem hf) hmk
  unfold settledAs at hs
  cases hk : knownOf (run correct env steps).memory m.ino with
  | none => simp [hk] at hs
  | some k =>
    simp only [hk, Option.any_some, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hs
    have hnr : ¬ k.since ≤ env.mtime m := by
      unfold racy at hs
      simp only [hs.1, Option.any_some, decide_eq_false_iff_not] at hs
      exact hs.2
    have ha : ⟨k.since, m, k.content⟩ ∈ sights correct env .empty steps :=
      mem_from_sights env steps m.ino k m hk hs.1
    have hkf := (indexWF_run hl steps).table_files (p, m) (find_some_mem hf)
    have hkind : m.kind = .file := of_decide_eq_true (Bool.and_eq_true_iff.1 hkf).2
    have hfs : find (stats d) p = some m := by
      have h1 := sameFiles_iff.1 htbl p
      have h2 : find (files (run correct env steps).table) p = some m := by
        rw [find_files, hf]; simp [hkf]
      rw [h2] at h1
      exact (find_files_some_iff.1 h1.symm).1
    rw [find_stats, hlu] at hfs
    have hfst : f.stat = m := Option.some.inj hfs
    have hb : ⟨now, f.stat, f.content⟩ ∈ sightsOf env now d := by
      unfold sightsOf; rw [List.mem_filterMap]
      exact ⟨(p, f), lookup_mem hlu, by simp [hfst, hkind, hon]⟩
    exact ⟨k, rfl, hs.1, editsShow_pair hedits ha hb hfst.symm hnr⟩

theorem tracks_vault_proof : TracksVault correct := by
  intro env steps s hl hc
  apply sameRows_of_current hl hc.table_current hc.all_readable
  intro p m f hf hlu hel hon
  have hfs : find (stats s.view) p = some m := by
    have h1 := sameFiles_iff.1 hc.table_current p
    have hkf := (indexWF_run hl (steps ++ [s])).table_files (p, m) (find_some_mem hf)
    have h2 : find (files (run correct env (steps ++ [s])).table) p = some m := by
      rw [find_files, hf]; simp [hkf]
    rw [h2] at h1
    exact (find_files_some_iff.1 h1.symm).1
  rw [find_stats, hlu] at hfs
  have hfst : f.stat = m := Option.some.inj hfs
  have hnosil : noSilentEdit correct env steps s f = true := by
    have h1 := List.all_eq_true.1 hc.no_silent_edits (p, f) (lookup_mem hlu)
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, hf, hfst] at h1
    rcases h1 with hne | hns
    · exact absurd trivial hne
    · exact hns
  have hdok := hc.disk_ok
  unfold diskOK at hdok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdok
  have hview_ag : ∀ x ∈ s.view, x.2.stat = f.stat → x.2.content = f.content := by
    intro x hx hxs
    have h1 := List.all_eq_true.1 (List.all_eq_true.1 hdok.2 x hx) (p, f) (lookup_mem hlu)
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h1
    rcases h1 with hne | heq
    · exact absurd (congrArg Meta.ino hxs) hne
    · exact congrArg Entry.content heq
  have htbl_ag : ∀ x ∈ (run correct env (steps ++ [s])).table, x.2.ino = f.stat.ino →
      x.2 = f.stat ∨ blocked (run correct env (steps ++ [s])).unreadable x.1 = true := by
    intro x hx hxi
    left
    have hxf : find (run correct env (steps ++ [s])).table x.1 = some x.2 :=
      find_of_mem (indexWF_run hl (steps ++ [s])).table_nodup hx
    have hxkf := (indexWF_run hl (steps ++ [s])).table_files x hx
    have hxfs : find (stats s.view) x.1 = some x.2 := by
      have h1 := sameFiles_iff.1 hc.table_current x.1
      have h2 : find (files (run correct env (steps ++ [s])).table) x.1 = some x.2 := by
        rw [find_files, hxf]; simp [hxkf]
      rw [h2] at h1
      exact (find_files_some_iff.1 h1.symm).1
    rw [find_stats] at hxfs
    cases hxlu : lookup s.view x.1 with
    | none => simp [hxlu] at hxfs
    | some fx =>
      rw [hxlu] at hxfs
      have hfxst : fx.stat = x.2 := Option.some.inj hxfs
      have h1 := List.all_eq_true.1 (List.all_eq_true.1 hdok.2 (x.1, fx) (lookup_mem hxlu)) (p, f) (lookup_mem hlu)
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h1
      rcases h1 with hne | heq
      · exact absurd (by rw [hfxst, hxi]) hne
      · rw [← hfxst]; exact congrArg Entry.stat heq
  have hbl : blocked (run correct env (steps ++ [s])).unreadable p = false := by
    simp [blocked, hc.all_readable]
  obtain ⟨r, hr, hrc, hrst⟩ := readable_file_is_current_proof env steps s p f hl hc.awake
    hc.edits_show hnosil (hfst ▸ hf) hlu hview_ag htbl_ag (hfst ▸ hon) hbl hel
  obtain ⟨m', hfm', hrc', hrst'⟩ := rows_show_last_known_proof env (steps ++ [s]) p r hl hr
  have hm'eq : m' = m := by rw [hf] at hfm'; exact Option.some.inj hfm'.symm
  subst hm'eq
  obtain ⟨_, _, k, hk, hks⟩ := hrst'.1 hrst
  have hkc : k.content = f.content := by
    rw [hrc, contentOf, hk] at hrc'
    exact Option.some.inj hrc'.symm
  exact ⟨k, hk, hks, hkc⟩

theorem lookup_of_perm {d d' : Disk} (hd : (d.map (·.1)).Nodup) (hp : d.Perm d') (p : Path) :
    lookup d p = lookup d' p := by
  have hd' : (d'.map (·.1)).Nodup := (hp.map (·.1)).nodup_iff.1 hd
  cases h1 : lookup d p with
  | none =>
    cases h2 : lookup d' p with
    | none => rfl
    | some e =>
      have hm : (p, e) ∈ d := hp.mem_iff.2 (lookup_mem h2)
      unfold lookup at h1
      rw [Option.map_eq_none_iff, List.find?_eq_none] at h1
      exact absurd (by simp) (h1 (p, e) hm)
  | some e =>
    have hm' : (p, e) ∈ d' := hp.mem_iff.1 (lookup_mem h1)
    unfold lookup
    have hf : d'.find? (fun x => decide (x.1 = p)) = some (p, e) := by
      clear h1 hp hd
      induction d' with
      | nil => cases hm'
      | cons a as ih =>
        simp only [List.map_cons, List.nodup_cons] at hd'
        rw [List.find?_cons]
        rcases List.mem_cons.1 hm' with rfl | hm'
        · simp
        · have hne : a.1 ≠ p := fun he => hd'.1 (List.mem_map.2 ⟨(p, e), hm', he.symm⟩)
          simp [hne, ih hd'.2 hm']
    rw [hf]; rfl

theorem walk_order_free_proof : WalkOrderFree rebuild := by
  intro env last d d' hl hdok hp p
  have hnd : (d.map (·.1)).Nodup := by
    unfold diskOK at hdok
    exact of_decide_eq_true (Bool.and_eq_true_iff.1 hdok).1
  have hlu_eq : ∀ q, lookup d q = lookup d' q := lookup_of_perm hnd hp
  have hfind_eq : ∀ q, find (files (stats d)) q = find (files (stats d')) q := by
    intro q; simp [find_files, find_stats, hlu_eq q]
  have hvis_iff : ∀ q, q ∈ visibleFiles env (files (stats d)) ↔ q ∈ visibleFiles env (files (stats d')) := by
    intro q; simp [mem_visibleFiles_iff, hfind_eq q]
  have hidx_iff : ∀ q, q ∈ keys ((files (stats d)).filter (fun e => eligible env e.1)) ↔
      q ∈ keys ((files (stats d')).filter (fun e => eligible env e.1)) := by
    intro q
    simp only [keys, List.mem_map, List.mem_filter, Prod.exists]
    constructor <;> rintro ⟨_, m, ⟨hm, hel⟩, rfl⟩
    · have hf := find_of_mem (keys_files_nodup (stats d)) hm
      rw [hfind_eq] at hf
      exact ⟨_, m, ⟨find_some_mem hf, hel⟩, rfl⟩
    · have hf := find_of_mem (keys_files_nodup (stats d')) hm
      rw [← hfind_eq] at hf
      exact ⟨_, m, ⟨find_some_mem hf, hel⟩, rfl⟩
  rw [rowIn_rebuild, rowIn_rebuild, hfind_eq p, hlu_eq p]
  cases find (files (stats d')) p with
  | none => rfl
  | some m =>
    simp only [Option.bind_some]
    by_cases hel : eligible env p = true
    · simp only [hel, ↓reduceIte, Option.some.injEq]
      unfold linked
      congr 1
      apply List.map_congr_left
      intro l _
      congr 1
      unfold targetWith
      have ham : correct.among = .visible := rfl
      have hlc : correct.linkChoice = .resolver := rfl
      have hku : correct.keepsUnindexedTargets = false := rfl
      simp only [ham, hlc, hku, Bool.false_or]
      rw [hl.resolve_by_key _ _ p l (fun x _ => hvis_iff x)]
      cases env.resolve (visibleFiles env (files (stats d'))) p l with
      | none => rfl
      | some q =>
        simp only [Option.filter_some, List.contains_eq_mem]
        by_cases hq : q ∈ keys ((files (stats d)).filter (fun e => eligible env e.1))
        · simp [hq, (hidx_iff q).1 hq]
        · have hq' : q ∉ keys ((files (stats d')).filter (fun e => eligible env e.1)) :=
            fun h => hq ((hidx_iff q).2 h)
          simp [hq, hq']
    · simp [hel]

theorem named_note_is_current_proof : NamedNoteIsCurrent correct := by
  intro env steps s p e hl
  dsimp only
  intro hedits hnamed hfp hlu hview_ag htbl_ag hon hnunr hel
  have hmsg : s.msg ≠ .rootLost := by
    intro hrl
    rcases hnamed with ht | ⟨f, hf, _⟩
    · simp [hrl, told] at ht
    · simp [hrl, rescannedBy] at hf
  have hnames_p : names env s.msg p = true := by
    rcases hnamed with ht | ⟨f, hf, hpre⟩
    · cases hm : s.msg with
      | startup t u => simp [names, namesWith]
      | batch rs rescanned u listed =>
        simp only [hm, told, toldBy] at ht
        unfold names namesWith
        apply Bool.or_eq_true_iff.2; left
        cases hfs : rs.findSome? (fun r => if AnthologyWatch.postSubject r.event = some p then r.stat else none) with
        | some m =>
          obtain ⟨l₁, r', l₂, hrs_eq, hrm', _⟩ := List.findSome?_eq_some_iff.1 hfs
          have hr' : r' ∈ rs := hrs_eq ▸ List.mem_append_right _ (List.mem_cons_self ..)
          split at hrm'
          · rename_i hps
            exact List.any_eq_true.2 ⟨r', hr', by simp [about, hps]⟩
          · cases hrm'
        | none =>
          rw [hfs] at ht
          dsimp only at ht
          split at ht
          · rename_i hany
            obtain ⟨r', hr', hrm'⟩ := List.any_eq_true.1 hany
            apply List.any_eq_true.2
            refine ⟨r', hr', ?_⟩
            unfold about AnthologyWatch.preSubject
            cases hre : r'.event with
            | removed q _ => simp [hre] at hrm' ⊢; exact Or.inl hrm'
            | renamed q _ _ _ => simp [hre] at hrm' ⊢; exact Or.inl hrm'
            | _ => simp [hre] at hrm'
          · cases ht
      | own rs w =>
        simp only [hm, told, toldBy] at ht
        unfold names namesWith
        cases hfs : rs.findSome? (fun r => if AnthologyWatch.postSubject r.event = some p then r.stat else none) with
        | some m =>
          obtain ⟨l₁, r', l₂, hrs_eq, hrm', _⟩ := List.findSome?_eq_some_iff.1 hfs
          have hr' : r' ∈ rs := hrs_eq ▸ List.mem_append_right _ (List.mem_cons_self ..)
          split at hrm'
          · rename_i hps
            exact List.any_eq_true.2 ⟨r', hr', by simp [about, hps]⟩
          · cases hrm'
        | none =>
          rw [hfs] at ht
          dsimp only at ht
          split at ht
          · rename_i hany
            obtain ⟨r', hr', hrm'⟩ := List.any_eq_true.1 hany
            apply List.any_eq_true.2
            refine ⟨r', hr', ?_⟩
            unfold about AnthologyWatch.preSubject
            cases hre : r'.event with
            | removed q _ => simp [hre] at hrm' ⊢; exact Or.inl hrm'
            | renamed q _ _ _ => simp [hre] at hrm' ⊢; exact Or.inl hrm'
            | _ => simp [hre] at hrm'
          · cases ht
      | tick => simp [hm, told] at ht
      | rootLost => simp [hm, told] at ht
    · cases hm : s.msg with
      | batch rs rescanned u listed =>
        simp only [hm, rescannedBy] at hf
        unfold names namesWith under
        simp only [correct, ↓reduceIte]
        apply Bool.or_eq_true_iff.2; right
        exact List.any_eq_true.2 ⟨f, hf, List.isPrefixOf_iff_prefix.2 hpre⟩
      | _ => simp [hm, rescannedBy] at hf
  have hnf : namesFile env s.msg (run correct env (steps ++ [s])).table e.stat.ino = true :=
    List.any_eq_true.2 ⟨(p, e.stat), find_some_mem hfp, by simp [hnames_p]⟩
  have hnosil : noSilentEdit correct env steps s e = true := by
    unfold noSilentEdit recheckedFile
    apply Bool.or_eq_true_iff.2; left
    cases knownOf (run correct env steps).memory e.stat.ino <;> simp [hnf]
  have hbl : blocked (run correct env (steps ++ [s])).unreadable p = false := by
    unfold blocked
    rw [List.any_eq_false]
    intro u hu hp
    exact hnunr u hu (List.isPrefixOf_iff_prefix.1 hp)
  exact readable_file_is_current_proof env steps s p e hl hmsg hedits hnosil hfp hlu hview_ag
    (fun f hf hfi => Or.inl (htbl_ag f hf hfi)) hon hbl hel

private theorem mem_of_mem_zipIdx {α : Type} : ∀ (l : List α) (k : Nat) (y : α × Nat),
    y ∈ l.zipIdx k → y.1 ∈ l
  | [], _, _, hy => by simp at hy
  | a :: as, k, y, hy => by
    simp only [List.zipIdx_cons, List.mem_cons] at hy ⊢
    rcases hy with rfl | hy
    · exact Or.inl rfl
    · exact Or.inr (mem_of_mem_zipIdx as (k + 1) y hy)

private theorem linkWrites_nil_of_same_targets {env : Env} (hl : Laws env)
    {t1 t2 : Table} {idx1 idx2 : List Path}
    (h1 : ∀ x, x ∈ idx1 ↔ x ∈ visibleFiles env t1 ∧ x.getLast?.any env.note = true)
    (h2 : ∀ x, x ∈ idx2 ↔ x ∈ visibleFiles env t2 ∧ x.getLast?.any env.note = true)
    (ht : ∀ src l, targetWith correct env ⟨visibleFiles env t1, idx1⟩ src l =
      targetWith correct env ⟨visibleFiles env t2, idx2⟩ src l)
    (r : FileRow) (hr : ∀ x ∈ r.links, x.2 = targetWith correct env ⟨visibleFiles env t1, idx1⟩ r.path x.1) :
    linkWrites correct env ⟨visibleFiles env t1, idx1⟩ ⟨visibleFiles env t2, idx2⟩
      (shifted correct ⟨visibleFiles env t1, idx1⟩ ⟨visibleFiles env t2, idx2⟩) r = [] := by
  unfold linkWrites
  rw [List.flatten_eq_nil_iff]
  intro xs hxs
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hxs
  have hy1 : y.1 ∈ r.links := mem_of_mem_zipIdx r.links 0 y hy
  have hret : retarget correct env ⟨visibleFiles env t1, idx1⟩ ⟨visibleFiles env t2, idx2⟩
      (shifted correct ⟨visibleFiles env t1, idx1⟩ ⟨visibleFiles env t2, idx2⟩) r.path y.1.1 y.1.2 = y.1.2 := by
    rw [hr y.1 hy1, retarget_correct hl h1 h2 r.path y.1.1, ← ht r.path y.1.1]
  have hrl : (correct.relink != .everything) = true := by decide
  simp [hret, hrl]

private theorem rowWrites_cases (env : Env) (now : Targets) (p : Path)
    (old : Option FileRow) (st : Option FileRow)
    (hst : ∀ r, st = some r → r.path = p) :
    rowWrites correct env now p old st = [] ∨
      ∃ w, rowWrites correct env now p old st = [w] ∧ w.path = p := by
  unfold rowWrites
  cases st with
  | none =>
    cases old with
    | none => exact Or.inl rfl
    | some _ => exact Or.inr ⟨.drop p, rfl, rfl⟩
  | some r =>
    have hrp := hst r rfl
    cases old with
    | none => exact Or.inr ⟨.put (linked correct env now r), rfl, by simp [Write.path, linked, hrp]⟩
    | some o =>
      dsimp only
      split
      · split
        · exact Or.inl rfl
        · exact Or.inr ⟨.stale p r.stale, rfl, rfl⟩
      · exact Or.inr ⟨.put (linked correct env now r), rfl, by simp [Write.path, linked, hrp]⟩

theorem quiet_startup_proof : QuietStartup correct := by
  intro env steps t view now hl
  dsimp only
  intro hsame hall
  let i := run correct env steps
  let s : Step := ⟨.startup t i.unreadable, view, now⟩
  let out := stepWith correct env i s
  have hwi : IndexWF env i := indexWF_run hl steps
  have hstep : out = refresh correct env i s := rfl
  have htbl_eq : ∀ p, find out.index.table p = find i.table p := by
    intro p
    have hfm := follows_messages_proof env steps s p
    rw [run_snoc] at hfm
    rw [hfm.2.2.1]
    simp only [told, s, Option.elim_some]
    change (find t p).filter (keepFile p) = find i.table p
    rw [← find_files, sameFiles_iff.1 hsame p, find_files]
    cases hf : find i.table p with
    | none => rfl
    | some m => simp [hwi.table_files (p, m) (find_some_mem hf)]
  have htbl_holds : ∀ ino, holds out.index.table ino = holds i.table ino := by
    intro ino
    unfold holds
    cases h1 : i.table.any (fun e => e.2.ino == ino) with
    | true =>
      obtain ⟨e, he, hei⟩ := List.any_eq_true.1 h1
      have hf := find_of_mem hwi.table_nodup he
      rw [← htbl_eq] at hf
      exact List.any_eq_true.2 ⟨e, find_some_mem hf, hei⟩
    | false =>
      rw [List.any_eq_false] at h1 ⊢
      intro e he
      have hf := find_of_mem (coreWF_step hwi.toCoreWF s).table_nodup he
      rw [htbl_eq] at hf
      exact h1 e (find_some_mem hf)
  have htbl_online : ∀ ino, onlineOnlyIn env out.index.table ino = onlineOnlyIn env i.table ino := by
    intro ino
    unfold onlineOnlyIn
    cases h1 : i.table.any (fun e => e.2.ino == ino && env.onlineOnly e.2) with
    | true =>
      obtain ⟨e, he, hei⟩ := List.any_eq_true.1 h1
      have hf := find_of_mem hwi.table_nodup he
      rw [← htbl_eq] at hf
      exact List.any_eq_true.2 ⟨e, find_some_mem hf, hei⟩
    | false =>
      rw [List.any_eq_false] at h1 ⊢
      intro e he
      have hf := find_of_mem (coreWF_step hwi.toCoreWF s).table_nodup he
      rw [htbl_eq] at hf
      exact h1 e (find_some_mem hf)
  have hunr_eq : out.index.unreadable = i.unreadable := rfl
  let start := recordWritten correct env out.index.table
    (doubtNamed correct env s.msg out.index.table (carryAll correct env i.table out.index.table i.memory)) s.msg
  have hstart_eq : ∀ ino, knownOf start ino = knownOf i.memory ino := by
    intro ino
    have hrec : start = doubtNamed correct env s.msg out.index.table
        (carryAll correct env i.table out.index.table i.memory) := rfl
    rw [hrec, knownOf_doubtNamed, knownOf_carryAll, htbl_holds ino]
    cases hh : holds i.table ino with
    | false =>
      rw [hwi.mem_holds ino hh]; rfl
    | true =>
      have hcar : carriedWith correct env i.table out.index.table i.memory ino =
          (ownKnown correct env out.index.table i.memory ino).or
            (inheritedWith correct env i.table out.index.table i.memory ino) := rfl
      rw [hcar]
      cases hk : knownOf i.memory ino with
      | none =>
        have hown : ownKnown correct env out.index.table i.memory ino = none := by
          simp [ownKnown, hk]
        have hinh : inheritedWith correct env i.table out.index.table i.memory ino = none := by
          unfold inheritedWith
          have hnil : out.index.table.filterMap (fun e =>
              if e.2.ino != ino then none
              else (inoAt i.table e.1).bind (fun o =>
                (handedOver correct env i.table out.index.table i.memory o ino).map (fun k => (e.1, k)))) = [] := by
            apply List.filterMap_eq_nil_iff.2
            intro e he
            by_cases hei : e.2.ino = ino
            · have hf := find_of_mem (coreWF_step hwi.toCoreWF s).table_nodup he
              rw [htbl_eq] at hf
              have hino : inoAt i.table e.1 = some ino := by simp [inoAt, hf, hei]
              simp [hei, hino, handedOver, hown]
            · simp [bne_iff_ne.2 hei]
          rw [hnil]; rfl
        simp [hown, hinh]
      | some k =>
        have hown : ownKnown correct env out.index.table i.memory ino = some k := by
          unfold ownKnown
          rw [hk, Option.filter_some, htbl_online]
          cases hb : k.borrowed with
          | false => simp [correct]
          | true =>
            have hno := hwi.mem_not_borrowed_online ino k hk hb
            simp [hno, correct]
        simp only [hown, Option.some_or, ↓reduceIte, Option.map_some]
        obtain ⟨e, he, hei⟩ := List.any_eq_true.1 hh
        have he_ino : e.2.ino = ino := eq_of_beq hei
        have hnr := (hall e he).1
        rw [he_ino, hk] at hnr
        simp only [Option.all_some, Bool.not_eq_true'] at hnr
        split
        · unfold unlessRacy; simp [hnr]
        · rfl
  have hlook_noop : ∀ (es : Table) (acc : Looked),
      (∀ e ∈ es, e ∈ out.index.table ∧ eligible env e.1 = true) → acc.memory = start → acc.reads = [] →
      es.foldl (look correct env out.index.unreadable s) acc = acc := by
    intro es
    induction es with
    | nil => intro acc _ _ _; rfl
    | cons e es ih =>
      intro acc hsub hm hr
      simp only [List.foldl_cons]
      have h1 : look correct env out.index.unreadable s acc e = acc := by
        unfold look
        by_cases hon : env.onlineOnly e.2 = true
        · simp [hon, correct]
        · have honf : env.onlineOnly e.2 = false := by cases h' : env.onlineOnly e.2 <;> simp_all
          by_cases hbl : blocked out.index.unreadable e.1 = true
          · simp [hbl]
          · have hblf : blocked i.unreadable e.1 = false := by
              rw [← hunr_eq]; cases h' : blocked out.index.unreadable e.1 <;> simp_all
            have ⟨he_out, hel⟩ := hsub e (List.mem_cons_self ..)
            have hfe := find_of_mem (coreWF_step hwi.toCoreWF s).table_nodup he_out
            rw [htbl_eq] at hfe
            have he_i : e ∈ i.table := find_some_mem hfe
            have hmk : mustKnow env i e = true := by simp [mustKnow, hel, honf, hblf]
            have hset : (knownOf i.memory e.2.ino).any (fun k => k.stat == some e.2 && !racy env k) = true :=
              (hall e he_i).2 hmk
            have hfit : fits correct acc.memory e.2 = true := by
              unfold fits
              rw [hm, hstart_eq e.2.ino]
              cases hk : knownOf i.memory e.2.ino with
              | none => simp [hk] at hset
              | some k =>
                have hst1 : k.stat = some e.2 := by
                  simp only [hk, Option.any_some, Bool.and_eq_true, beq_iff_eq] at hset
                  exact hset.1
                have hsk : correct.skip = .sameStat := rfl
                simp [Option.any_some, hsk, hst1]
            have hsk' : (correct.skip != .never) = true := by decide
            rw [hfit, hsk']; simp
      rw [h1]
      exact ih acc (fun x hx => hsub x (List.mem_cons_of_mem e hx)) hm hr
  have hgot : (out.index.table.filter (fun e => listedWith correct env s.view e.1)).foldl
      (look correct env out.index.unreadable s) ⟨start, []⟩ = ⟨start, []⟩ := by
    apply hlook_noop
    · intro e he
      rw [List.mem_filter] at he
      exact ⟨he.1, by simpa [listedWith_correct] using he.2⟩
    · rfl
    · rfl
  have hreads : out.reads = [] := by
    change ((out.index.table.filter (fun e => listedWith correct env s.view e.1)).foldl
      (look correct env out.index.unreadable s) ⟨start, []⟩).reads = []
    rw [hgot]
  have hmem : out.index.memory = start := by
    change ((out.index.table.filter (fun e => listedWith correct env s.view e.1)).foldl
      (look correct env out.index.unreadable s) ⟨start, []⟩).memory = start
    rw [hgot]
  have hmem_eq : ∀ ino, knownOf out.index.memory ino = knownOf i.memory ino := by
    intro ino; rw [hmem]; exact hstart_eq ino
  let after : State := ⟨out.index.table, out.index.unreadable, out.index.memory⟩
  have hntouch : ∀ p, touched i.state after p = false := by
    intro p
    unfold touched
    simp only [Index.state, after, htbl_eq p, hunr_eq, knownAt, bne_self_eq_false, Bool.false_or,
      Bool.or_false]
    cases find i.table p with
    | none => rfl
    | some m => simp [hmem_eq m.ino]
  let sc := (dedup (keys out.index.table ++ i.paths)).filter (fun p =>
    touched i.state after p || (correct.rewritesTouched && namesWith correct env s.msg p))
  have hscope : sc = [] := by
    apply List.filter_eq_nil_iff.2
    intro p _
    have hrt : correct.rewritesTouched = false := rfl
    simp [hrt, hntouch p]
  have hvis_iff : ∀ q, q ∈ visibleFiles env i.table ↔ q ∈ visibleFiles env out.index.table := by
    intro q; simp [mem_visibleFiles_iff, htbl_eq q]
  let was : Targets := ⟨shownFilesWith correct env s.view i.table, i.paths⟩
  let now : Targets := ⟨shownFilesWith correct env s.view out.index.table,
    i.paths.filter (fun p => !sc.contains p) ++
      ((sc.map (fun p => (p, settle correct env s.view after p))).filter (·.2.isSome)).map (·.1)⟩
  have hnow_eq : now = ⟨visibleFiles env out.index.table, i.paths⟩ := by
    have hft : i.paths.filter (fun _ => true) = i.paths := List.filter_eq_self.2 (fun _ _ => rfl)
    simp only [now, hscope, List.contains_nil, Bool.not_false, hft, List.map_nil,
      List.filter_nil, List.append_nil, shownFilesWith_correct]
  have hwas_eq : was = ⟨visibleFiles env i.table, i.paths⟩ := by
    simp only [was, shownFilesWith_correct]
  have htarget_eq : ∀ src l, targetWith correct env was src l = targetWith correct env now src l := by
    intro src l
    rw [hwas_eq, hnow_eq]
    unfold targetWith
    have ham : correct.among = .visible := rfl
    have hlc : correct.linkChoice = .resolver := rfl
    have hku : correct.keepsUnindexedTargets = false := rfl
    simp only [ham, hlc, hku, Bool.false_or]
    rw [hl.resolve_by_key (visibleFiles env i.table) (visibleFiles env out.index.table) src l
      (fun x _ => hvis_iff x)]
  have hlink_nil : ∀ r ∈ i.rows, linkWrites correct env was now (shifted correct was now) r = [] := by
    intro r hr
    rw [hwas_eq, hnow_eq]
    apply linkWrites_nil_of_same_targets hl
      (fun q => indexWF_mem_paths_iff hwi q)
      (fun q => by rw [indexWF_mem_paths_iff hwi q, hvis_iff q])
      (fun src l => by rw [← hwas_eq, ← hnow_eq]; exact htarget_eq src l) r
    intro x hx
    have hrow : i.rowAt r.path = some r := rowIn_of_mem hwi.paths_nodup hr
    rw [hwi.rows_exact r.path, Option.map_eq_some_iff] at hrow
    obtain ⟨r0, _, hr0⟩ := hrow
    rw [← hr0] at hx
    obtain ⟨l, _, rfl⟩ := List.mem_map.1 hx
    have hr0p : r0.path = r.path := by simpa [linked] using congrArg FileRow.path hr0
    rw [hr0p]
  have hwrites : out.writes = [] := by
    have hweq : out.writes = (sc.map (fun p => (p, settle correct env s.view after p))).flatMap
        (fun x => rowWrites correct env now x.1 (i.rowAt x.1) x.2) ++
        (i.rows.filter (fun r => !(rowsWritten ((sc.map (fun p => (p, settle correct env s.view after p))).flatMap
          (fun x => rowWrites correct env now x.1 (i.rowAt x.1) x.2))).contains r.path)).flatMap
          (linkWrites correct env was now (shifted correct was now)) := by
      change (refresh correct env i s).writes = _
      unfold refresh
      dsimp only
      have hlo : ∀ w, (correct.leavesOut != some (kindOf i w)) = true := fun w => by cases kindOf i w <;> rfl
      exact List.filter_eq_self.2 (fun w _ => hlo w)
    rw [hweq, hscope]
    simp only [List.map_nil, List.flatMap_nil, List.nil_append]
    rw [List.flatMap_eq_nil_iff]
    intro r hr
    exact hlink_nil r (List.mem_filter.1 hr).1
  have hrows : out.index.rows = i.rows := by
    have hweq : out.index.rows = out.writes.foldl (applyWrite correct) i.rows := by
      change (refresh correct env i s).index.rows =
        ((refresh correct env i s).writes).foldl (applyWrite correct) i.rows
      unfold refresh
      dsimp only
      have hlo : ∀ w, (correct.leavesOut != some (kindOf i w)) = true := fun w => by cases kindOf i w <;> rfl
      rw [List.filter_eq_self.2 (fun w _ => hlo w)]
    rw [hweq, hwrites]; rfl
  have hagenda : out.agenda = [] := by
    change feedWith correct env s.msg sc i out.index = []
    rw [hscope]
    simp [feedWith, writeBackWith, s]
  exact ⟨hreads, hwrites, hagenda, hrows, fun e _ => hmem_eq e.2.ino⟩

private theorem toldBy_changed_ne (rs : List Report) (p q : Path)
    (hall : rs.all (fun r => r.event == .changed p .file) = true) (hne : q ≠ p) :
    toldBy rs q = none := by
  unfold toldBy
  have h1 : rs.findSome? (fun r => if AnthologyWatch.postSubject r.event = some q then r.stat else none) = none := by
    rw [List.findSome?_eq_none_iff]
    intro r hr
    have hre : r.event = .changed p .file := eq_of_beq (List.all_eq_true.1 hall r hr)
    simp [hre, AnthologyWatch.postSubject, hne.symm]
  rw [h1]; dsimp only
  split
  · rename_i h
    obtain ⟨r, hr, hrm⟩ := List.any_eq_true.1 h
    have hre : r.event = .changed p .file := eq_of_beq (List.all_eq_true.1 hall r hr)
    simp [hre] at hrm
  · rfl

theorem one_file_update_proof : OneFileUpdate correct := by
  intro env steps s p hl
  dsimp only
  intro hsaves hirow hjrow hdino hfit_other
  let i := run correct env steps
  let out := stepWith correct env i s
  have hwi : IndexWF env i := indexWF_run hl steps
  have hwj : IndexWF env out.index := by
    have h := indexWF_run hl (steps ++ [s])
    rw [run_snoc] at h
    exact h
  have hmsg_ne : s.msg ≠ .rootLost := by
    intro h; simp [h, savesOnly] at hsaves
  have hstep : out = refresh correct env i s := by
    unfold out stepWith; split
    · rename_i h; exfalso; exact hmsg_ne (by simpa [correct] using h)
    · rfl
  have htold_ne : ∀ q, q ≠ p → told s.msg q = none := by
    intro q hne
    cases hm : s.msg with
    | batch rs rescanned u' listed =>
      rw [hm] at hsaves
      cases rescanned with
      | cons _ _ => simp [savesOnly] at hsaves
      | nil =>
        cases listed with
        | cons _ _ => simp [savesOnly] at hsaves
        | nil =>
          simp only [savesOnly, Bool.and_eq_true] at hsaves
          exact toldBy_changed_ne rs p q hsaves.1.1.1 hne
    | own rs w =>
      rw [hm] at hsaves
      simp only [savesOnly, Bool.and_eq_true] at hsaves
      exact toldBy_changed_ne rs p q hsaves.1 hne
    | startup _ _ => simp [hm, savesOnly] at hsaves
    | tick => simp [hm, savesOnly] at hsaves
    | rootLost => simp [hm, savesOnly] at hsaves
  have htbl_eq : ∀ q, q ≠ p → find out.index.table q = find i.table q := by
    intro q hne
    have hfm := follows_messages_proof env steps s q
    rw [run_snoc] at hfm
    rw [hfm.2.2.1, htold_ne q hne]; rfl
  have hnames_ne : ∀ q, q ≠ p → namesWith correct env s.msg q = false := by
    intro q hne
    cases hm : s.msg with
    | batch rs rescanned u' listed =>
      rw [hm] at hsaves
      cases rescanned with
      | cons _ _ => simp [savesOnly] at hsaves
      | nil =>
        cases listed with
        | cons _ _ => simp [savesOnly] at hsaves
        | nil =>
          simp only [savesOnly, Bool.and_eq_true] at hsaves
          unfold namesWith
          simp only [Bool.or_eq_false_iff, List.any_nil, and_true]
          rw [List.any_eq_false]
          intro r hr
          have hre : r.event = .changed p .file := eq_of_beq (List.all_eq_true.1 hsaves.1.1.1 r hr)
          simp [hre, about, AnthologyWatch.preSubject, AnthologyWatch.postSubject, hne.symm]
    | own rs w =>
      rw [hm] at hsaves
      simp only [savesOnly, Bool.and_eq_true] at hsaves
      unfold namesWith
      rw [List.any_eq_false]
      intro r hr
      have hre : r.event = .changed p .file := eq_of_beq (List.all_eq_true.1 hsaves.1 r hr)
      simp [hre, about, AnthologyWatch.preSubject, AnthologyWatch.postSubject, hne.symm]
    | startup _ _ => simp [hm, savesOnly] at hsaves
    | tick => simp [hm, savesOnly] at hsaves
    | rootLost => simp [hm, savesOnly] at hsaves
  have hunr_iff : ∀ x, x ∈ out.index.unreadable ↔ x ∈ i.unreadable := by
    intro x
    have hfm := (follows_messages_proof env steps s p).2.2.2.2.1
    rw [run_snoc] at hfm
    rw [hfm]
    cases hm : s.msg with
    | own rs w => rfl
    | batch rs rescanned u' listed =>
      rw [hm] at hsaves
      cases rescanned with
      | cons _ _ => simp [savesOnly] at hsaves
      | nil =>
        cases listed with
        | cons _ _ => simp [savesOnly] at hsaves
        | nil =>
          simp only [savesOnly, Bool.and_eq_true, Bool.not_eq_true'] at hsaves
          obtain ⟨⟨⟨hrs, hu'sub⟩, _⟩, hpre⟩ := hsaves
          constructor
          · intro hx
            rcases List.mem_append.1 hx with h1 | h2
            · exact (List.mem_filter.1 h1).1
            · exact List.contains_iff_mem.1 (List.all_eq_true.1 hu'sub x h2)
          · intro hx
            by_cases hxu : x ∈ u'
            · exact List.mem_append_right _ hxu
            · apply List.mem_append_left
              rw [List.mem_filter]
              refine ⟨hx, ?_⟩
              have hpx := List.all_eq_true.1 hpre x hx
              have huc : u'.contains x = false := by
                cases hc : u'.contains x with
                | false => rfl
                | true => exact absurd (List.contains_iff_mem.1 hc) hxu
              simp only [huc, Bool.or_false, Bool.not_eq_true'] at hpx
              have hcov : covers env rs [] u' [] x = false := by
                unfold covers
                simp only [huc, List.any_nil, Bool.or_false, Bool.false_or]
                rw [List.any_eq_false]
                intro r hr
                have hre : r.event = .changed p .file := eq_of_beq (List.all_eq_true.1 hrs r hr)
                simp [hre, AnthologyWatch.preSubject, AnthologyWatch.postSubject, hpx]
              simp [hcov]
    | startup _ _ => simp [hm, savesOnly] at hsaves
    | tick => simp [hm, savesOnly] at hsaves
    | rootLost => simp [hm, savesOnly] at hsaves
  have hbl_eq : ∀ q, blocked out.index.unreadable q = blocked i.unreadable q := by
    intro q
    unfold blocked
    cases h1 : i.unreadable.any (fun u => u.isPrefixOf q) with
    | true =>
      obtain ⟨u, hu, hup⟩ := List.any_eq_true.1 h1
      exact List.any_eq_true.2 ⟨u, (hunr_iff u).2 hu, hup⟩
    | false =>
      rw [List.any_eq_false] at h1 ⊢
      intro u hu
      exact h1 u ((hunr_iff u).1 hu)
  have hwb_path : ∀ b, writeBackWith correct s.msg = some b → b.path = p := by
    intro b hb
    cases hm : s.msg with
    | own rs w =>
      rw [hm] at hsaves hb
      simp only [savesOnly, Bool.and_eq_true] at hsaves
      cases w with
      | none => simp [writeBackWith] at hb
      | some w0 =>
        have hwp : w0.path = p := eq_of_beq (by simpa using hsaves.2)
        unfold writeBackWith at hb
        cases hw0 : w0.what with
        | saved _ => simp [hw0] at hb
        | edited _ _ _ _ => simp [hw0, correct] at hb; subst hb; exact hwp
        | stopped _ _ => simp [hw0] at hb; subst hb; exact hwp
    | _ => rw [hm] at hb; simp [writeBackWith] at hb
  let start := recordWritten correct env out.index.table
    (doubtNamed correct env s.msg out.index.table (carryAll correct env i.table out.index.table i.memory)) s.msg
  have hstart_other : ∀ e ∈ i.table, e.1 ≠ p → knownOf start e.2.ino = knownOf i.memory e.2.ino := by
    intro e he_i hne
    have hfe_i := find_of_mem hwi.table_nodup he_i
    have hfe_j : find out.index.table e.1 = some e.2 := by rw [htbl_eq e.1 hne]; exact hfe_i
    have he_j : e ∈ out.index.table := find_some_mem hfe_j
    have ⟨hino_i, hino_j⟩ := hdino e (List.mem_append_left _ he_i) hne
    have hrec_eq : knownOf start e.2.ino = knownOf (doubtNamed correct env s.msg out.index.table
        (carryAll correct env i.table out.index.table i.memory)) e.2.ino := by
      cases hm : s.msg with
      | own rs w =>
        rw [hm] at hsaves
        simp only [savesOnly, Bool.and_eq_true] at hsaves
        cases w with
        | none => simp [start, hm, recordWritten]
        | some w0 =>
          have hwp : w0.path = p := eq_of_beq (by simpa using hsaves.2)
          unfold start
          rw [hm]
          unfold recordWritten
          dsimp only
          rw [hwp]
          cases hfp : find out.index.table p with
          | none => rfl
          | some m0 =>
            have hne_ino : m0.ino ≠ e.2.ino := by
              intro heq; exact hino_j (by unfold inoAt; rw [hfp]; simp [heq])
            cases hw0 : w0.what <;> simp [correct, knownOf_learn, hne_ino]
      | _ => simp [start, hm, recordWritten]
    rw [hrec_eq, knownOf_doubtNamed, knownOf_carryAll]
    have hhold : holds out.index.table e.2.ino = true :=
      List.any_eq_true.2 ⟨e, he_j, by simp⟩
    have hnf : out.index.table.any (fun f => f.2.ino == e.2.ino && namesWith correct env s.msg f.1) = false := by
      rw [List.any_eq_false]
      intro f hf
      by_cases hfp : f.1 = p
      · have hff := find_of_mem hwj.table_nodup hf
        rw [hfp] at hff
        have hne_ino : f.2.ino ≠ e.2.ino := by
          intro heq; exact hino_j (by unfold inoAt; rw [hff]; simp [heq])
        simp [hne_ino]
      · simp [hnames_ne f.1 hfp]
    rw [hhold, hnf]
    simp only [↓reduceIte, Bool.false_eq_true]
    have hmap_id : ∀ (o : Option Known), o.map (fun k => k) = o := fun o => by cases o <;> rfl
    rw [hmap_id]
    have honl_eq : onlineOnlyIn env out.index.table e.2.ino = onlineOnlyIn env i.table e.2.ino := by
      unfold onlineOnlyIn
      cases h1 : i.table.any (fun f => f.2.ino == e.2.ino && env.onlineOnly f.2) with
      | true =>
        obtain ⟨f, hf, hfi⟩ := List.any_eq_true.1 h1
        have hfp : f.1 ≠ p := by
          intro heq
          have hff := find_of_mem hwi.table_nodup hf
          rw [heq] at hff
          exact hino_i (by unfold inoAt; rw [hff]; simp [eq_of_beq (Bool.and_eq_true_iff.1 hfi).1])
        have hff := find_of_mem hwi.table_nodup hf
        rw [← htbl_eq f.1 hfp] at hff
        exact List.any_eq_true.2 ⟨f, find_some_mem hff, hfi⟩
      | false =>
        rw [List.any_eq_false] at h1 ⊢
        intro f hf
        by_cases hfp : f.1 = p
        · have hff := find_of_mem hwj.table_nodup hf
          rw [hfp] at hff
          have hne_ino : f.2.ino ≠ e.2.ino := by
            intro heq; exact hino_j (by unfold inoAt; rw [hff]; simp [heq])
          simp [hne_ino]
        · have hff := find_of_mem hwj.table_nodup hf
          rw [htbl_eq f.1 hfp] at hff
          exact h1 f (find_some_mem hff)
    have hcar : carriedWith correct env i.table out.index.table i.memory e.2.ino =
        (ownKnown correct env out.index.table i.memory e.2.ino).or
          (inheritedWith correct env i.table out.index.table i.memory e.2.ino) := rfl
    rw [hcar]
    cases hk : knownOf i.memory e.2.ino with
    | none =>
      have hown : ownKnown correct env out.index.table i.memory e.2.ino = none := by
        simp [ownKnown, hk]
      have hinh : inheritedWith correct env i.table out.index.table i.memory e.2.ino = none := by
        unfold inheritedWith
        have hnil : out.index.table.filterMap (fun f =>
            if f.2.ino != e.2.ino then none
            else (inoAt i.table f.1).bind (fun o =>
              (handedOver correct env i.table out.index.table i.memory o e.2.ino).map (fun k => (f.1, k)))) = [] := by
          apply List.filterMap_eq_nil_iff.2
          intro f hf
          by_cases hfi : f.2.ino = e.2.ino
          · have hfp : f.1 ≠ p := by
              intro heq
              have hff := find_of_mem hwj.table_nodup hf
              rw [heq] at hff
              exact hino_j (by unfold inoAt; rw [hff]; simp [hfi])
            have hff := find_of_mem hwj.table_nodup hf
            rw [htbl_eq f.1 hfp] at hff
            have hino : inoAt i.table f.1 = some e.2.ino := by unfold inoAt; rw [hff]; simp [hfi]
            simp [hfi, hino, handedOver, hown]
          · simp [bne_iff_ne.2 hfi]
        rw [hnil]; rfl
      simp [hown, hinh]
    | some k =>
      have hown : ownKnown correct env out.index.table i.memory e.2.ino = some k := by
        unfold ownKnown
        rw [hk, Option.filter_some, honl_eq]
        cases hb : k.borrowed with
        | false => simp [correct]
        | true =>
          have hno := hwi.mem_not_borrowed_online e.2.ino k hk hb
          simp [hno, correct]
      rw [hown, Option.some_or]
  have hlook_inv : ∀ (es : Table) (acc : Looked),
      (keys es).Nodup →
      (∀ f ∈ es, f ∈ out.index.table ∧ eligible env f.1 = true) →
      (acc.reads = [] ∨ (acc.reads = [p] ∧ p ∉ keys es)) →
      (∀ e ∈ i.table, e.1 ≠ p → knownOf acc.memory e.2.ino = knownOf i.memory e.2.ino) →
      ((es.foldl (look correct env out.index.unreadable s) acc).reads = [] ∨
        (es.foldl (look correct env out.index.unreadable s) acc).reads = [p]) ∧
      (∀ e ∈ i.table, e.1 ≠ p →
        knownOf (es.foldl (look correct env out.index.unreadable s) acc).memory e.2.ino = knownOf i.memory e.2.ino) := by
    intro es
    induction es with
    | nil =>
      intro acc _ _ hreads hmem
      exact ⟨by rcases hreads with h | ⟨h, _⟩ <;> simp [h], hmem⟩
    | cons f fs ih =>
      intro acc hnd hsub hreads hmem
      simp only [keys, List.map_cons, List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      have ⟨hf_out, hf_el⟩ := hsub f (List.mem_cons_self ..)
      by_cases hfp : f.1 = p
      · have hnot_mem : p ∉ keys fs := by rw [← hfp]; exact hnd.1
        have hreads_nil : acc.reads = [] := by
          rcases hreads with h | ⟨_, hnm⟩
          · exact h
          · exact absurd (by simp [keys, hfp]) hnm
        have h1 : ((look correct env out.index.unreadable s acc f).reads = [] ∨
            ((look correct env out.index.unreadable s acc f).reads = [p] ∧ p ∉ keys fs)) ∧
            ∀ e ∈ i.table, e.1 ≠ p →
              knownOf (look correct env out.index.unreadable s acc f).memory e.2.ino = knownOf i.memory e.2.ino := by
          unfold look
          split
          · exact ⟨Or.inl hreads_nil, hmem⟩
          · cases hlu : lookup s.view f.1 with
            | none => simp only; exact ⟨Or.inl hreads_nil, hmem⟩
            | some ent =>
              simp only
              split
              · refine ⟨Or.inr ⟨by simp [hreads_nil, hfp], hnot_mem⟩, ?_⟩
                intro e he_i hne
                have hff := find_of_mem hwj.table_nodup hf_out
                rw [hfp] at hff
                have hne_ino : f.2.ino ≠ e.2.ino := by
                  intro heq
                  exact (hdino e (List.mem_append_left _ he_i) hne).2 (by unfold inoAt; rw [hff]; simp [heq])
                simp [knownOf_learn, hne_ino, hmem e he_i hne]
              · exact ⟨Or.inl hreads_nil, hmem⟩
        exact ih _ hnd.2 (fun x hx => hsub x (List.mem_cons_of_mem f hx)) h1.1 h1.2
      · have hnoop : look correct env out.index.unreadable s acc f = acc := by
          unfold look
          by_cases hon : env.onlineOnly f.2 = true
          · simp [hon, correct]
          · have honf : env.onlineOnly f.2 = false := by cases h' : env.onlineOnly f.2 <;> simp_all
            by_cases hbl : blocked out.index.unreadable f.1 = true
            · simp [hbl]
            · have hblf : blocked i.unreadable f.1 = false := by
                rw [← hbl_eq]; cases h' : blocked out.index.unreadable f.1 <;> simp_all
              have hff := find_of_mem hwj.table_nodup hf_out
              rw [htbl_eq f.1 hfp] at hff
              have hf_i : f ∈ i.table := find_some_mem hff
              have hmk : mustKnow env i f = true := by simp [mustKnow, hf_el, honf, hblf]
              have hfit : fits correct acc.memory f.2 = true := by
                unfold fits
                rw [hmem f hf_i hfp]
                have hf0 : (knownOf i.memory f.2.ino).any (fun k => k.stat == some f.2) = true :=
                  hfit_other f hf_i hfp hmk
                cases hk0 : knownOf i.memory f.2.ino with
                | none => simp [hk0] at hf0
                | some k0 =>
                  simp only [hk0, Option.any_some, beq_iff_eq] at hf0
                  have hsk : correct.skip = .sameStat := rfl
                  simp [Option.any_some, hsk, hf0]
              have hsk' : (correct.skip != .never) = true := by decide
              rw [hfit, hsk']; simp
        rw [hnoop]
        have hreads' : acc.reads = [] ∨ (acc.reads = [p] ∧ p ∉ keys fs) := by
          rcases hreads with h | ⟨h, hnm⟩
          · exact Or.inl h
          · exact Or.inr ⟨h, fun hm => hnm (List.mem_cons_of_mem f.1 hm)⟩
        exact ih _ hnd.2 (fun x hx => hsub x (List.mem_cons_of_mem f hx)) hreads' hmem
  have hkeys_sub : (keys (out.index.table.filter (fun e => listedWith correct env s.view e.1))).Nodup :=
    (List.Sublist.map (fun e : Path × Meta => e.1) (List.filter_sublist)).nodup hwj.table_nodup
  have hgot := hlook_inv (out.index.table.filter (fun e => listedWith correct env s.view e.1)) ⟨start, []⟩
    hkeys_sub
    (fun f hf => by rw [List.mem_filter] at hf; exact ⟨hf.1, by simpa [listedWith_correct] using hf.2⟩)
    (Or.inl rfl) hstart_other
  have htbl_r : out.index.table = prune correct env (nextUnreadable correct env i s.msg) s.view
      (filesWith correct (nextEntries correct i s)) := by
    change out.index.table = _; rw [hstep]; rfl
  have hunr_r : out.index.unreadable = nextUnreadable correct env i s.msg := by
    change out.index.unreadable = _; rw [hstep]; rfl
  have hreads : out.reads = [] ∨ out.reads = [p] := by
    have hreq : out.reads = ((out.index.table.filter (fun e => listedWith correct env s.view e.1)).foldl
        (look correct env out.index.unreadable s) ⟨start, []⟩).reads := by
      rw [htbl_r, hunr_r]
      have h1 : out.reads = (refresh correct env i s).reads := by rw [hstep]
      rw [h1]; unfold refresh gather restoreDoubted
      have hds : correct.doubtSticks = true := rfl
      have hfu : correct.forgetsUnindexed = false := rfl
      simp only [start, htbl_r]
    rw [hreq]; exact hgot.1
  have hmem_other : ∀ e ∈ i.table, e.1 ≠ p → knownOf out.index.memory e.2.ino = knownOf i.memory e.2.ino := by
    have hmeq : out.index.memory = ((out.index.table.filter (fun e => listedWith correct env s.view e.1)).foldl
        (look correct env out.index.unreadable s) ⟨start, []⟩).memory := by
      rw [htbl_r, hunr_r]
      have h1 : out.index.memory = (refresh correct env i s).index.memory := by rw [hstep]
      rw [h1]; unfold refresh gather restoreDoubted
      have hds : correct.doubtSticks = true := rfl
      have hfu : correct.forgetsUnindexed = false := rfl
      simp only [hds, hfu, ↓reduceIte, Bool.false_eq_true, start, htbl_r]
    rw [hmeq]; exact hgot.2
  let after : State := ⟨out.index.table, out.index.unreadable, out.index.memory⟩
  have hntouch : ∀ q, q ≠ p → touched i.state after q = false := by
    intro q hne
    unfold touched
    simp only [Index.state, after, htbl_eq q hne, hbl_eq q, knownAt, bne_self_eq_false,
      Bool.false_or, Bool.or_false]
    cases hf : find i.table q with
    | none => rfl
    | some m => simp [hmem_other (q, m) (find_some_mem hf) hne]
  let sc := (dedup (keys out.index.table ++ i.paths)).filter (fun q =>
    touched i.state after q || (correct.rewritesTouched && namesWith correct env s.msg q))
  have hscope_sub : ∀ q ∈ sc, q = p := by
    intro q hq
    rw [List.mem_filter] at hq
    have hrt : correct.rewritesTouched = false := rfl
    simp only [hrt, Bool.false_and, Bool.or_false] at hq
    by_cases hne : q = p
    · exact hne
    · rw [hntouch q hne] at hq; cases hq.2
  have hscope_nd : sc.Nodup := (List.filter_sublist).nodup (nodup_dedup _)
  have hscope_cases : sc = [] ∨ sc = [p] := by
    cases hsc : sc with
    | nil => exact Or.inl rfl
    | cons a as =>
      have hap : a = p := hscope_sub a (by rw [hsc]; exact List.mem_cons_self ..)
      subst a
      cases as with
      | nil => exact Or.inr rfl
      | cons b bs =>
        have hbp : b = p := hscope_sub b (by rw [hsc]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
        subst b
        rw [hsc, List.nodup_cons] at hscope_nd
        exact absurd (List.mem_cons_self ..) hscope_nd.1
  have hip_some : (find i.table p).isSome = true ∧ eligible env p = true := by
    have hra : (i.rowAt p).isSome =
        ((find i.table p).any (fun m => decide (m.kind = .file)) && eligible env p) :=
      rows_are_eligible_files_proof env steps p hl
    rw [hirow] at hra
    have ⟨hf_any, hel⟩ := Bool.and_eq_true_iff.1 hra.symm
    cases hf : find i.table p with
    | none => simp [hf] at hf_any
    | some m => exact ⟨rfl, hel⟩
  have hjp_some : (find out.index.table p).isSome = true := by
    have hra : (out.index.rowAt p).isSome =
        ((find out.index.table p).any (fun m => decide (m.kind = .file)) && eligible env p) := by
      have h := rows_are_eligible_files_proof env (steps ++ [s]) p hl
      rw [run_snoc] at h
      exact h
    rw [hjrow] at hra
    have ⟨hf_any, _⟩ := Bool.and_eq_true_iff.1 hra.symm
    cases hf : find out.index.table p with
    | none => simp [hf] at hf_any
    | some m => rfl
  have hvis_iff : ∀ q, q ∈ visibleFiles env i.table ↔ q ∈ visibleFiles env out.index.table := by
    intro q
    simp only [mem_visibleFiles_iff]
    by_cases hqp : q = p
    · subst hqp; simp [hip_some.1, hjp_some]
    · rw [htbl_eq q hqp]
  let settled := sc.map (fun q => (q, settle correct env s.view after q))
  let indexed := i.paths.filter (fun q => !sc.contains q) ++ (settled.filter (·.2.isSome)).map (·.1)
  have hidx_iff : ∀ q, q ∈ i.paths ↔ q ∈ indexed := by
    intro q
    simp only [indexed, settled, List.mem_append, List.mem_filter, List.mem_map, Prod.exists,
      Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    by_cases hqs : q ∈ sc
    · have hqp : q = p := hscope_sub q hqs
      subst hqp
      have hip : q ∈ i.paths := rowIn_isSome_iff.1 hirow
      have hset_some : (settle correct env s.view after q).isSome = true := by
        unfold settle
        cases hf : find after.table q with
        | none => simp [after, hf] at hjp_some
        | some m => simp [listedWith_correct, hip_some.2]
      constructor
      · intro _
        right
        exact ⟨q, settle correct env s.view after q, ⟨⟨q, hqs, rfl⟩, hset_some⟩, rfl⟩
      · intro _; exact hip
    · constructor
      · intro hq; exact Or.inl ⟨hq, hqs⟩
      · rintro (⟨hq, _⟩ | ⟨a, b, ⟨⟨c, hc, hce⟩, _⟩, rfl⟩)
        · exact hq
        · cases hce; exact absurd hc hqs
  let was : Targets := ⟨shownFilesWith correct env s.view i.table, i.paths⟩
  let now : Targets := ⟨shownFilesWith correct env s.view out.index.table, indexed⟩
  have htarget_eq : ∀ src l, targetWith correct env was src l = targetWith correct env now src l := by
    intro src l
    simp only [was, now, shownFilesWith_correct]
    unfold targetWith
    have ham : correct.among = .visible := rfl
    have hlc : correct.linkChoice = .resolver := rfl
    have hku : correct.keepsUnindexedTargets = false := rfl
    simp only [ham, hlc, hku, Bool.false_or]
    rw [hl.resolve_by_key (visibleFiles env i.table) (visibleFiles env out.index.table) src l
      (fun x _ => hvis_iff x)]
    cases env.resolve (visibleFiles env out.index.table) src l with
    | none => rfl
    | some q =>
      simp only [Option.filter_some, List.contains_eq_mem]
      by_cases hq : q ∈ i.paths
      · simp [hq, (hidx_iff q).1 hq]
      · have hq' : q ∉ indexed := fun h => hq ((hidx_iff q).2 h)
        simp [hq, hq']
  have hlink_nil : ∀ r ∈ i.rows, linkWrites correct env was now (shifted correct was now) r = [] := by
    intro r hr
    have hwas_eq : was = ⟨visibleFiles env i.table, i.paths⟩ := by simp [was, shownFilesWith_correct]
    have hnow_eq : now = ⟨visibleFiles env out.index.table, indexed⟩ := by simp [now, shownFilesWith_correct]
    rw [hwas_eq, hnow_eq]
    apply linkWrites_nil_of_same_targets hl
      (fun q => indexWF_mem_paths_iff hwi q)
      (fun q => by rw [← hidx_iff q, indexWF_mem_paths_iff hwi q, hvis_iff q])
      (fun src l => by rw [← hwas_eq, ← hnow_eq]; exact htarget_eq src l) r
    intro x hx
    have hrow : i.rowAt r.path = some r := rowIn_of_mem hwi.paths_nodup hr
    rw [hwi.rows_exact r.path, Option.map_eq_some_iff] at hrow
    obtain ⟨r0, _, hr0⟩ := hrow
    rw [← hr0] at hx
    obtain ⟨l, _, rfl⟩ := List.mem_map.1 hx
    have hr0p : r0.path = r.path := by simpa [linked] using congrArg FileRow.path hr0
    rw [hr0p]
  have hmem_r : out.index.memory = (gather correct env i (prune correct env (nextUnreadable correct env i s.msg) s.view
      (filesWith correct (nextEntries correct i s))) (nextUnreadable correct env i s.msg) s).memory := by
    change out.index.memory = _; rw [hstep]; rfl
  have hwrites : out.writes = [] ∨ ∃ w, out.writes = [w] ∧ w.path = p := by
    have hweq : out.writes = settled.flatMap (fun x => rowWrites correct env now x.1 (i.rowAt x.1) x.2) ++
        (i.rows.filter (fun r => !(rowsWritten (settled.flatMap (fun x => rowWrites correct env now x.1 (i.rowAt x.1) x.2))).contains r.path)).flatMap
          (linkWrites correct env was now (shifted correct was now)) := by
      have h1 : out.writes = (refresh correct env i s).writes := by rw [hstep]
      rw [h1]; unfold refresh; dsimp only
      have hlo : ∀ w, (correct.leavesOut != some (kindOf i w)) = true := fun w => by cases kindOf i w <;> rfl
      rw [List.filter_eq_self.2 (fun w _ => hlo w)]
      simp only [settled, now, was, indexed, sc, after, htbl_r, hunr_r, hmem_r]
    have hlp : (i.rows.filter (fun r => !(rowsWritten (settled.flatMap (fun x => rowWrites correct env now x.1 (i.rowAt x.1) x.2))).contains r.path)).flatMap
        (linkWrites correct env was now (shifted correct was now)) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro r hr
      exact hlink_nil r (List.mem_filter.1 hr).1
    rw [hweq, hlp, List.append_nil]
    simp only [settled]
    rcases hscope_cases with hsc | hsc
    · rw [hsc]; exact Or.inl rfl
    · rw [hsc, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      apply rowWrites_cases
      intro r hr
      unfold settle at hr
      cases hf : find after.table p with
      | none => simp [hf] at hr
      | some m =>
        simp only [hf] at hr
        split at hr
        · cases hr
        · cases hr; rfl
  have hrow_other : ∀ q, q ≠ p → out.index.rowAt q = i.rowAt q := by
    intro q hne
    have hwe := (writes_are_enough_proof env steps s hl).2 q
    rw [← hwe]
    rcases hwrites with hw | ⟨w, hw, hwp⟩
    · rw [hw]; rfl
    · rw [hw, List.foldl_cons, List.foldl_nil]
      cases w with
      | put r =>
        have hne' : q ≠ r.path := by rw [show r.path = p from hwp]; exact hne
        simp [stored, hne']; rfl
      | stale q' b =>
        have hne' : q ≠ q' := by rw [show q' = p from hwp]; exact hne
        simp [stored, hne']; rfl
      | link q' n t =>
        have hne' : q ≠ q' := by rw [show q' = p from hwp]; exact hne
        simp [stored, hne']; rfl
      | drop q' =>
        have hne' : q ≠ q' := by rw [show q' = p from hwp]; exact hne
        simp [stored, hne']; rfl
  have hagenda_p : ∀ c ∈ out.agenda, c.path = p := by
    intro c hc
    have haeq : out.agenda = feedWith correct env s.msg sc i out.index := by
      have h1 : out.agenda = (refresh correct env i s).agenda := by rw [hstep]
      have h2 : out.index = (refresh correct env i s).index := by rw [hstep]
      rw [h1]; unfold refresh; dsimp only
      simp only [sc, after, htbl_r, hunr_r, hmem_r]
      exact congrArg (feedWith correct env s.msg _ i) h2.symm
    rw [haeq] at hc
    unfold feedWith at hc
    have hout_path : ∀ (q : Path) (a b : Option Content) (x : Change), x ∈ outside env q a b → x.path = q := by
      intro q a b x hx
      unfold outside at hx
      split at hx
      · cases hx
      · cases hx with
        | head => rfl
        | tail _ h => cases h
    rcases List.mem_append.1 hc with hback | hsc_mem
    · obtain ⟨b, hb, hcb⟩ := List.mem_flatMap.1 hback
      have hwb : writeBackWith correct s.msg = some b := Option.mem_toList.1 hb
      have hbp := hwb_path b hwb
      unfold feedBack at hcb
      rcases List.mem_append.1 hcb with h1 | h2
      · rcases List.mem_append.1 h1 with h1a | h1b
        · rw [hout_path b.path _ _ c h1a, hbp]
        · rw [List.mem_singleton] at h1b; subst h1b
          unfold resultOf
          cases b.edit <;> simpa [Change.path] using hbp
      · rw [hout_path b.path _ _ c h2, hbp]
    · obtain ⟨q, hq, hcq⟩ := List.mem_flatMap.1 hsc_mem
      rw [List.mem_filter] at hq
      have hfd : correct.feed = .changed := rfl
      simp only [hfd] at hcq
      rw [hout_path q _ _ c hcq, hscope_sub q hq.1]
  exact ⟨hreads, hwrites, hagenda_p, hrow_other, hmem_other⟩

end AnthologyIndex
