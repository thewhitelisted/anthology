import StrataIndex.Spec
import StrataWatch.Lemmas

namespace StrataIndex

open StrataWatch (Path Meta Table find keys wanted find_none_iff)

def keepFile (p : Path) (m : Meta) : Bool := wanted p && decide (m.kind = .file)

theorem files_eq (t : Table) : files t =
    (StrataWatch.dedup (keys t)).filterMap (fun p =>
      ((find t p).filter (keepFile p)).map (fun m => (p, m))) := by
  unfold files filesWith
  congr 1
  funext p
  cases find t p with
  | none => rfl
  | some m =>
    simp only [Option.bind_some, Option.filter_some, isFile, correct, keepFile, Bool.false_and,
      Bool.or_false]
    split <;> simp_all

theorem find_tagged {l : List Path} {g : Path → Option Meta} {p : Path} :
    find (l.filterMap (fun q => (g q).map (fun m => (q, m)))) p = if p ∈ l then g p else none := by
  induction l with
  | nil => simp [find]
  | cons q qs ih =>
    rw [List.filterMap_cons]
    cases hg : g q with
    | none =>
      simp only [Option.map_none]
      rw [ih]
      by_cases hp : p = q
      · subst hp
        simp [hg]
      · simp [hp]
    | some m =>
      simp only [Option.map_some]
      rw [StrataWatch.find_cons, ih]
      by_cases hp : q = p
      · subst hp
        simp [hg]
      · have : p ≠ q := fun h => hp h.symm
        simp [hp, this]

theorem find_files (t : Table) (p : Path) : find (files t) p = (find t p).filter (keepFile p) := by
  rw [files_eq, find_tagged]
  split <;> rename_i hp
  · rfl
  · rw [StrataWatch.mem_dedup, ← find_none_iff] at hp
    rw [hp]
    rfl

theorem find_files_idem (t : Table) (p : Path) : find (files (files t)) p = find (files t) p := by
  rw [find_files (files t), find_files t]
  cases find t p with
  | none => rfl
  | some m => by_cases h : keepFile p m = true <;> simp [Option.filter, h]

theorem sameFiles_iff {t t' : Table} :
    sameFiles t t' = true ↔ ∀ p, find (files t) p = find (files t') p := by
  unfold sameFiles
  rw [List.all_eq_true]
  constructor
  · intro h p
    by_cases hp : p ∈ keys (files t) ++ keys (files t')
    · exact eq_of_beq (h p hp)
    · rw [List.mem_append, not_or] at hp
      rw [find_none_iff.2 hp.1, find_none_iff.2 hp.2]
  · intro h p _
    rw [h p]
    exact beq_self_eq_true _

theorem find_stats (d : Disk) (p : Path) : find (stats d) p = (lookup d p).map (·.stat) := by
  unfold find stats lookup
  rw [List.find?_map]
  cases h : d.find? (fun e => decide (e.1 = p)) with
  | none =>
    have : List.find? ((fun e : Path × Meta => decide (e.1 = p)) ∘ fun e => (e.1, e.2.stat)) d = none := h
    simp [this]
  | some x =>
    have : List.find? ((fun e : Path × Meta => decide (e.1 = p)) ∘ fun e => (e.1, e.2.stat)) d = some x := h
    simp [this]

theorem lookup_mem {d : Disk} {p : Path} {e : Entry} (h : lookup d p = some e) : (p, e) ∈ d := by
  unfold lookup at h
  cases hf : d.find? (fun e => decide (e.1 = p)) with
  | none => rw [hf] at h; cases h
  | some x =>
    rw [hf] at h
    cases h
    have hx := List.find?_some hf
    simp only [decide_eq_true_eq] at hx
    subst hx
    exact List.mem_of_find?_eq_some hf

theorem mem_files {t : Table} {e : Path × Meta} (h : e ∈ files t) :
    find t e.1 = some e.2 ∧ keepFile e.1 e.2 = true := by
  rw [files_eq, List.mem_filterMap] at h
  obtain ⟨p, _, hp⟩ := h
  rw [Option.map_eq_some_iff] at hp
  obtain ⟨m, hm, rfl⟩ := hp
  exact Option.filter_eq_some_iff.1 hm

theorem visible_iff {env : Env} {rs : Rules} {p : Path} : visible env rs p = true ↔
    p ≠ [] ∧ StrataWatch.gitName ∉ p ∧ (∀ n ∈ p, env.hidden n = false) ∧ env.ignored rs p = false := by
  simp [visible, visibleWith, correct, wanted, StrataWatch.ignored, inTheOpen, and_assoc]

theorem eligible_iff {env : Env} {rs : Rules} {p : Path} : eligible env rs p = true ↔
    visible env rs p = true ∧ ∃ d n, p = d ++ [n] ∧ env.note n = true := by
  unfold eligible
  rw [Bool.and_eq_true, Option.any_eq_true]
  simp only [List.getLast?_eq_some_iff]
  constructor
  · rintro ⟨h, n, ⟨d, rfl⟩, hn⟩
    exact ⟨h, d, n, rfl, hn⟩
  · rintro ⟨h, d, n, rfl, hn⟩
    exact ⟨h, n, ⟨d, rfl⟩, hn⟩

theorem ignoreFile_iff{env : Env} {p : Path} : ignoreFile env p = true ↔
    ∃ d, p = d ++ [env.ignoreName] ∧ ∀ n ∈ d, env.hidden n = false := by
  unfold ignoreFile inTheOpen
  rw [Bool.and_eq_true, beq_iff_eq, List.getLast?_eq_some_iff]
  constructor
  · rintro ⟨⟨d, rfl⟩, h⟩
    exact ⟨d, rfl, by simpa using h⟩
  · rintro ⟨d, rfl, h⟩
    exact ⟨⟨d, rfl⟩, by simpa using h⟩

theorem mem_folders {f p : Path} : f ∈ folders p ↔ StrataWatch.strictUnder f p = true := by
  unfold folders StrataWatch.strictUnder
  rw [List.mem_map, Bool.and_eq_true, decide_eq_true_eq, List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨n, hn, rfl⟩
    rw [List.mem_range] at hn
    exact ⟨by rw [List.length_take]; omega, List.take_prefix _ _⟩
  · rintro ⟨hl, hp⟩
    exact ⟨f.length, List.mem_range.2 hl, (List.prefix_iff_eq_take.1 hp).symm⟩

theorem blocked_iff {unreadable : List Path} {p : Path} :
    blocked unreadable p = true ↔ ∃ u ∈ unreadable, u <+: p := by
  simp [blocked]

theorem holds_iff {t : Table} {ino : Nat} : holds t ino = true ↔ ∃ e ∈ t, e.2.ino = ino := by
  simp [holds]

theorem onlineOnlyIn_iff {env : Env} {t : Table} {ino : Nat} :
    onlineOnlyIn env t ino = true ↔ ∃ e ∈ t, e.2.ino = ino ∧ env.onlineOnly e.2 = true := by
  simp [onlineOnlyIn]

def reportedOn (rs : List Report) (p : Path) : Prop :=
  ∃ r ∈ rs, StrataWatch.preSubject r.event = some p ∨ StrataWatch.postSubject r.event = some p

theorem names_batch {env : Env} {rs : List Report} {rescanned unreadable : List Path} {p : Path} :
    names env (.batch rs rescanned unreadable) p = true ↔
      reportedOn rs p ∨ ∃ f ∈ rescanned, env.foldPath f <+: env.foldPath p := by
  simp [names, namesWith, correct, about, under, reportedOn]

theorem names_own {env : Env} {rs : List Report} {w : Option Written} {p : Path} :
    names env (.own rs w) p = true ↔ reportedOn rs p := by
  simp [names, namesWith, about, reportedOn]

theorem mem_ruleFiles {env : Env} {t : Table} {e : Path × Meta} (h : e ∈ ruleFiles env t) : e ∈ t := by
  unfold ruleFiles at h
  obtain ⟨_, _, h⟩ := List.mem_flatMap.1 h
  exact (List.mem_filter.1 h).1

theorem foldl_congr_mem {α β : Type} {l : List β} {f g : α → β → α}
    (h : ∀ a, ∀ x ∈ l, f a x = g a x) (a : α) : l.foldl f a = l.foldl g a := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, h a x List.mem_cons_self]
    exact ih (fun b y hy => h b y (List.mem_cons_of_mem _ hy)) _

theorem rulesFrom_congr {cfg : Config} {env : Env} {f g : Path × Meta → Option Content} {t : Table}
    (h : ∀ e ∈ t, f e = g e) : rulesFrom cfg env f t = rulesFrom cfg env g t := by
  unfold rulesFrom
  apply foldl_congr_mem
  intro rs e he
  rw [h e (mem_ruleFiles he)]

theorem rebuild_ignores_last {env : Env} {f g : Nat → Option Content} {d : Disk}
    (h : nothingOnlineOnly env d = true) : rebuild env f d = rebuild env g d := by
  have hoff : ∀ e ∈ files (stats d), env.onlineOnly e.2 = false := by
    intro e he
    have hf := (mem_files he).1
    rw [find_stats, Option.map_eq_some_iff] at hf
    obtain ⟨x, hx, hxs⟩ := hf
    have := List.all_eq_true.1 h _ (lookup_mem hx)
    rw [← hxs]
    simpa using this
  have hsame : ∀ e ∈ files (stats d),
      (if env.onlineOnly e.2 then f e.2.ino else (lookup d e.1).map (·.content)) =
        (if env.onlineOnly e.2 then g e.2.ino else (lookup d e.1).map (·.content)) := by
    intro e he
    simp only [hoff e he, Bool.false_eq_true, ↓reduceIte]
  unfold rebuild rebuildWith
  dsimp only
  rw [rulesFrom_congr (f := fun e => if env.onlineOnly e.2 then f e.2.ino else
      (lookup d e.1).map (·.content)) (g := fun e => if env.onlineOnly e.2 then g e.2.ino else
      (lookup d e.1).map (·.content)) hsame]
  apply List.map_congr_left
  intro e he
  rw [hsame e (List.mem_filter.1 he).1]

theorem run_snoc (cfg : Config) (env : Env) (steps : List Step) (s : Step) :
    run cfg env (steps ++ [s]) = (stepWith cfg env (run cfg env steps) s).index := by
  simp [run, runFrom]

theorem filter_all {α : Type} (l : List α) : l.filter (fun _ => true) = l :=
  List.filter_eq_self.2 (by simp)

theorem startup_table (env : Env) (i : Index) (t : Table) (u : List Path) (d : Disk) (now : Nat) :
    (stepWith correct env i ⟨.startup t u, d, now⟩).index.table = files t := by
  simp only [stepWith, refresh, nextEntries, prune, correct, files, Bool.false_and, Bool.not_false,
    Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  rw [filter_all]

def soundRead (env : Env) (unreadable : List Path) (s : Step) (p : Path) : Prop :=
  blocked unreadable p = false ∧ ∃ e, lookup s.view p = some e ∧ env.onlineOnly e.stat = false

theorem look_sound {env : Env} {unreadable : List Path} {s : Step} {acc : Looked} {e : Path × Meta}
    (h : ∀ p ∈ acc.reads, soundRead env unreadable s p) :
    ∀ p ∈ (look correct env unreadable s acc e).reads, soundRead env unreadable s p := by
  intro p hp
  unfold look at hp
  split at hp
  · exact h p hp
  · rename_i hskip
    split at hp
    · exact h p hp
    · rename_i f hf
      split at hp
      · rename_i hfit
        rcases List.mem_append.1 hp with hp | hp
        · exact h p hp
        · rw [List.mem_singleton] at hp
          subst hp
          simp only [correct, Bool.not_false, Bool.and_true, Bool.or_eq_true, not_or,
            Bool.not_eq_true] at hskip
          simp only [correct, Bool.or_false, decide_eq_true_eq] at hfit
          exact ⟨hskip.1.1.2, f, hf, hfit ▸ hskip.1.1.1⟩
      · exact h p hp

theorem look_all_sound {env : Env} {unreadable : List Path} {s : Step} (es : Table) (acc : Looked)
    (h : ∀ p ∈ acc.reads, soundRead env unreadable s p) :
    ∀ p ∈ (es.foldl (look correct env unreadable s) acc).reads, soundRead env unreadable s p := by
  induction es generalizing acc with
  | nil => exact h
  | cons e es ih => exact ih _ (look_sound h)

theorem descend_all_sound {env : Env} {table : Table} {unreadable : List Path} {s : Step}
    (es : Table) (acc : Descent) (h : ∀ p ∈ acc.looked.reads, soundRead env unreadable s p) :
    ∀ p ∈ (es.foldl (descend correct env table unreadable s) acc).looked.reads,
      soundRead env unreadable s p := by
  induction es generalizing acc with
  | nil => exact h
  | cons e es ih =>
    apply ih
    unfold descend
    split
    · exact h
    · dsimp only
      split
      · exact h
      · exact look_all_sound _ _ h

theorem refresh_reads_sound {env : Env} {i : Index} {s : Step} :
    ∀ p ∈ (refresh correct env i s).reads,
      soundRead env (refresh correct env i s).index.unreadable s p := by
  unfold refresh gather
  exact look_all_sound _ _ (descend_all_sound _ _ (by simp))

end StrataIndex
