import StrataIndex.Spec
import StrataWatch.Theorems

namespace StrataIndex

open StrataWatch (Path Meta Table find keys wanted find_some_mem mem_keys find_none_iff)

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

theorem filterMap_congr_mem {α β : Type} {l : List α} {f g : α → Option β}
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons, List.filterMap_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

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
  unfold rebuild rebuildWith
  have hrules : ((files (stats d)).filterMap (fun e =>
        if ignoreFile env e.1 then
          (if env.onlineOnly e.2 then f e.2.ino else (lookup d e.1).map (·.content)).map
            (fun c => (e.1.dropLast, c)) else none)) =
      ((files (stats d)).filterMap (fun e =>
        if ignoreFile env e.1 then
          (if env.onlineOnly e.2 then g e.2.ino else (lookup d e.1).map (·.content)).map
            (fun c => (e.1.dropLast, c)) else none)) := by
    apply filterMap_congr_mem
    intro e he
    simp only [hoff e he, Bool.false_eq_true, ↓reduceIte]
  simp only [hrules]
  apply List.map_congr_left
  intro e he
  simp only [hoff e (List.mem_filter.1 he).1, Bool.false_eq_true, ↓reduceIte]

theorem run_append (cfg : Config) (env : Env) (steps later : List Step) :
    run cfg env (steps ++ later) = runFrom cfg env (run cfg env steps) later := by
  simp [run, runFrom]

theorem run_snoc (cfg : Config) (env : Env) (steps : List Step) (s : Step) :
    run cfg env (steps ++ [s]) = (stepWith cfg env (run cfg env steps) s).index := by
  simp [run, runFrom]

theorem filter_all {α : Type} (l : List α) : l.filter (fun _ => true) = l :=
  List.filter_eq_self.2 (by simp)

theorem filter_none {α : Type} (l : List α) : l.filter (fun _ => false) = [] :=
  List.filter_eq_nil_iff.2 (by simp)

theorem startup_table (env : Env) (i : Index) (t : Table) (d : Disk) (now : Nat) :
    (stepWith correct env i ⟨.startup t [], d, now⟩).index.table = files t := by
  simp only [stepWith, refresh, nextTable, prune, correct, blocked, files, List.any_nil,
    Bool.false_and, Bool.and_false, Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  rw [filter_none, filter_all, List.append_nil]

open StrataWatch in
theorem table_sound_mixed {sh : Table} {fs : Fs} {b : Batch} (hsh : shadowWF sh = true)
    (hd : diskWF fs.entries = true) (hloc : LocateSound fs)
    (hr : reportedOrRescanned sh fs.entries b = true) :
    SameTable (normalise sh fs b).shadow (view fs.entries) := by
  intro p
  rw [find_normalise_shadow]
  split <;> rename_i hp
  · rw [find_view_wanted (scope_wanted hp)]
  · refine Classical.byContradiction (fun hne => hp ?_)
    have hwp := wanted_of_diff hsh hne
    have hkey : p ∈ keys sh ∨ p ∈ keys fs.entries := by
      cases hs : find sh p with
      | some m => exact Or.inl (mem_keys.2 ⟨m, find_some_mem hs⟩)
      | none =>
        rw [hs, find_view_wanted hwp] at hne
        cases hdp : find fs.entries p with
        | none => rw [hdp] at hne; exact absurd rfl hne
        | some m => exact Or.inr (mem_keys.2 ⟨m, find_some_mem hdp⟩)
    have h := List.all_eq_true.1 hr p (mem_diffPaths hne)
    simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with (h | ⟨r, hr, hpre⟩) | ⟨t, ht, hwt, hm⟩
    · exact touched_mem_scope h hwp
    · exact rescan_mem_scope hr hpre hwp hkey.symm
    · rcases hm with hsu | hino
      · simp only [strictUnder, Bool.and_eq_true] at hsu
        exact walked_mem_scope ht hwt hsu.2 hwp hkey.symm
      · have htS := touched_mem_scope (sh := sh) (fs := fs) ht hwt
        apply scope_closed hsh hd hloc
        cases hs : find sh p with
        | none => simp [inoAt, hs] at hino
        | some m =>
          simp only [inoAt_of_find hs, Option.any_some, Bool.or_eq_true, beq_iff_eq] at hino
          rcases hino with hi | hi
          · obtain ⟨mt, hmt, hti⟩ := inoAt_eq_some.1 hi
            exact mem_grow_sib htS (Or.inl hmt) (find_some_mem hs) hti.symm hwp
          · obtain ⟨mt, hmt, hti⟩ := inoAt_eq_some.1 hi
            exact mem_grow_sib htS (Or.inr hmt) (find_some_mem hs) hti.symm hwp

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

theorem refresh_reads_sound {env : Env} {i : Index} {s : Step} :
    ∀ p ∈ (refresh correct env i s).reads,
      soundRead env (refresh correct env i s).index.unreadable s p := by
  unfold refresh gather
  exact look_all_sound _ _ (look_all_sound _ _ (by simp))

end StrataIndex
