import StrataIndex.Lemmas

namespace StrataIndex

open StrataWatch (Path Meta Table Event find keys inoAt wanted gitName dedup strictUnder preSubject
  postSubject)

def FindsTheFirst {α β κ : Type} (key : α → κ) (value : α → β) (get : List α → κ → Option β) : Prop :=
  (∀ l k, (∀ x ∈ l, key x ≠ k) → get l k = none) ∧
    ∀ earlier x later, (∀ y ∈ earlier, key y ≠ key x) →
      get (earlier ++ x :: later) (key x) = some (value x)

theorem find?_first {α β κ : Type} [DecidableEq κ] {key : α → κ} {value : α → β}
    {same : κ → α → Bool} (h : ∀ k x, same k x = decide (key x = k)) :
    FindsTheFirst key value (fun l k => (l.find? (same k)).map value) := by
  refine ⟨fun l k missing => ?_, fun earlier x later missing => ?_⟩
  · dsimp only
    rw [List.find?_eq_none.2 (fun x hx => by simpa [h] using missing x hx), Option.map_none]
  · have skip : earlier.find? (same (key x)) = none :=
      List.find?_eq_none.2 (fun y hy => by simpa [h] using missing y hy)
    dsimp only
    rw [List.find?_append, skip, Option.none_or, List.find?_cons_of_pos (by simp [h])]
    rfl

theorem find_finds_the_first : FindsTheFirst (·.1) (·.2) find := find?_first (fun _ _ => rfl)

theorem lookup_finds_the_first : FindsTheFirst (·.1) (·.2) lookup := find?_first (fun _ _ => rfl)

theorem knownOf_finds_the_first : FindsTheFirst (·.1) (·.2) knownOf :=
  find?_first (same := fun ino (e : Nat × Known) => e.1 == ino) (fun _ _ => rfl)

theorem rowIn_finds_the_first : FindsTheFirst (·.path) id rowIn := by
  have := find?_first (key := FileRow.path) (value := id) (same := fun p r => r.path == p)
    (fun _ _ => Bool.eq_iff_iff.2 (by simp))
  simp only [Option.map_id, id] at this
  exact this

theorem rowAt_finds_the_first (i : Index) :
    FindsTheFirst (·.path) id (fun rows => Index.rowAt { i with rows }) := rowIn_finds_the_first

def ListsEach {α β : Type} (what : α → β) (list : List α → List β) : Prop :=
  list [] = [] ∧ ∀ x rest, list (x :: rest) = what x :: list rest

theorem keys_lists_each_path : ListsEach (·.1) keys := ⟨rfl, fun _ _ => rfl⟩

theorem stats_lists_each_stat : ListsEach (fun e => (e.1, e.2.stat)) stats := ⟨rfl, fun _ _ => rfl⟩

theorem paths_lists_each_row (i : Index) :
    ListsEach (·.path) (fun rows => Index.paths { i with rows }) := ⟨rfl, fun _ _ => rfl⟩

theorem foldPath_folds_each_name (env : Env) : ListsEach env.fold env.foldPath := ⟨rfl, fun _ _ => rfl⟩

def KeepsTheParsedTasks (tasks : Env → Path → Option Content → List Task) : Prop :=
  ∀ (env : Env) (p : Path), tasks env p none = [] ∧
    ∀ c, (tasks env p (some c)).length = (env.parse c).tasks.length ∧
      ∀ (n : Nat) (t : Task), (env.parse c).tasks[n]? = some t → ∃ shown : Task,
        (tasks env p (some c))[n]? = some shown ∧ shown.loc.path = env.pathId p ∧
          shown.loc.offset = t.loc.offset ∧ { shown with loc := t.loc } = t

theorem tasks_are_the_parsed_tasks : KeepsTheParsedTasks tasksOf := by
  refine fun env p => ⟨rfl, fun c => ⟨by simp [tasksOf], fun n t h => ?_⟩⟩
  exact ⟨{ t with loc := ⟨env.pathId p, t.loc.offset⟩ }, by simp [tasksOf, h], rfl, rfl, rfl⟩

def KeepsTheParsedLinks (links : Env → Option Content → List Link) : Prop :=
  ∀ env : Env, links env none = [] ∧ ∀ c, links env (some c) = (env.parse c).links

theorem links_are_the_parsed_links : KeepsTheParsedLinks parsedLinks := fun _ => ⟨rfl, fun _ => rfl⟩

def ReadsTheRow {β : Type} (absent : β) (present : FileRow → β) (read : Index → Path → β) : Prop :=
  ∀ (i : Index) (p : Path), (i.rowAt p = none → read i p = absent) ∧
    ∀ r, i.rowAt p = some r → read i p = present r

theorem contentAt_reads_the_row : ReadsTheRow none (·.content) Index.contentAt :=
  fun i p => ⟨fun h => by simp [Index.contentAt, h], fun r h => by simp [Index.contentAt, h]⟩

theorem shownAs_reads_the_row (c : Content) :
    ReadsTheRow none (fun _ => some c) (fun i p => shownAs i p c) :=
  fun i p => ⟨fun h => by simp [shownAs, h], fun r h => by simp [shownAs, h]⟩

theorem tasksAt_reads_the_row (env : Env) :
    ReadsTheRow [] (fun r => tasksOf env r.path r.content) (fun i p => i.tasksAt env p) := by
  refine fun i p => ⟨fun h => by simp [Index.tasksAt, Index.contentAt, h, tasksOf], fun r h => ?_⟩
  have : r.path = p := by simpa using List.find?_some h
  simp [Index.tasksAt, Index.contentAt, h, this]

def IsWhatTheWriteLeft (content : Written → Content) : Prop :=
  ∀ (p : Path) (since : Nat) (c : Content), content ⟨p, .saved c, since⟩ = c ∧
    (∀ id base edit, content ⟨p, .edited id base c edit, since⟩ = c) ∧
    ∀ id, content ⟨p, .stopped id c, since⟩ = c

theorem written_content_is_what_the_write_left : IsWhatTheWriteLeft Written.content :=
  fun _ _ _ => ⟨rfl, fun _ _ _ => rfl, fun _ => rfl⟩

def ReportsAgendaWrites (back : Msg → Option WriteBack) : Prop :=
  ∀ (msg : Msg) (b : WriteBack), back msg = some b ↔ ∃ rs since,
    (∃ e, b.edit = some e ∧ msg = .own rs (some ⟨b.path, .edited b.id b.base b.content e, since⟩)) ∨
    (b.edit = none ∧ b.content = b.base ∧ msg = .own rs (some ⟨b.path, .stopped b.id b.base, since⟩))

theorem writeBack_reports_agenda_writes : ReportsAgendaWrites writeBack := by
  rintro msg ⟨path, id, base, content, edit⟩
  cases msg with
  | own rs w =>
    rcases w with _ | ⟨p, what, since⟩
    · simp [writeBack, writeBackWith]
    · cases what <;> cases edit <;> simp [writeBack, writeBackWith, correct] <;> grind
  | _ => simp [writeBack, writeBackWith]

def TellsTheAgenda (op : Env → Change → StrataAgenda.Op) : Prop :=
  ∀ (env : Env) (c : Change) (ts : List Task) (id : Nat),
    (∀ f, op env c = .file f ts ↔ ∃ p, c = .external p ts ∧ f = env.pathId p) ∧
    (∀ f e, op env c = .resolve id (.ok f ts e) ↔ ∃ p, c = .ours p ts id e ∧ f = env.pathId p) ∧
    (op env c = .resolve id .fail ↔ ∃ p, c = .failed p id)

theorem change_tells_the_agenda : TellsTheAgenda Change.op := by
  intro env c ts id
  cases c <;> simp [Change.op] <;> grind

def ReportsDifferentContent (outside : Env → Path → Option Content → Option Content → List Change) :
    Prop :=
  ∀ (env : Env) (p : Path) (old new : Option Content), (old = new → outside env p old new = []) ∧
    (old ≠ new → outside env p old new = [.external p (tasksOf env p new)])

theorem outside_reports_different_content : ReportsDifferentContent outside :=
  fun _ _ _ _ => ⟨fun h => by simp [outside, h], fun h => by simp [outside, h]⟩

def BlocksBelow (blocked : List Path → Path → Bool) : Prop :=
  ∀ (unreadable : List Path) (p : Path), blocked unreadable p = true ↔ ∃ u ∈ unreadable, u <+: p

theorem blocked_below : BlocksBelow blocked := fun _ _ => by simp [blocked]

def HoldsAFile (which : Env → Meta → Prop) (held : Env → Table → Nat → Bool) : Prop :=
  ∀ (env : Env) (t : Table) (ino : Nat), held env t ino = true ↔
    ∃ p m, (p, m) ∈ t ∧ m.ino = ino ∧ which env m

theorem holds_any_file : HoldsAFile (fun _ _ => True) (fun _ => holds) :=
  fun _ _ _ => by simp [holds]

theorem onlineOnlyIn_holds_an_online_only_file :
    HoldsAFile (fun env m => env.onlineOnly m = true) onlineOnlyIn :=
  fun _ _ _ => by simp [onlineOnlyIn]

def ReadsTheInode (inode : Table → Path → Option Nat) : Prop :=
  ∀ (t : Table) (p : Path) (n : Nat), inode t p = some n ↔ ∃ m, find t p = some m ∧ m.ino = n

theorem inoAt_reads_the_inode : ReadsTheInode inoAt := fun _ _ _ => by simp [inoAt]

def KeepsLastCopies (dedup : List Path → List Path) : Prop :=
  dedup [] = [] ∧ ∀ p rest, (p ∈ rest → dedup (p :: rest) = dedup rest) ∧
    (p ∉ rest → dedup (p :: rest) = p :: dedup rest)

theorem dedup_keeps_last_copies : KeepsLastCopies dedup :=
  ⟨rfl, fun _ _ => ⟨fun h => by simp [dedup, StrataWatch.mem_dedup, h],
    fun h => by simp [dedup, StrataWatch.mem_dedup, h]⟩⟩

def IsInsideGit (ignored : Path → Bool) : Prop := ∀ p : Path, ignored p = true ↔ gitName ∈ p

theorem ignored_is_inside_git : IsInsideGit StrataWatch.ignored :=
  fun _ => by simp [StrataWatch.ignored]

def IsOutsideGit (wanted : Path → Bool) : Prop := ∀ p : Path, wanted p = true ↔ p ≠ [] ∧ gitName ∉ p

theorem wanted_is_outside_git : IsOutsideGit wanted :=
  fun _ => by simp [wanted, StrataWatch.ignored]

def IsARegularFile (isFile : Meta → Bool) : Prop := ∀ m : Meta, isFile m = true ↔ m.kind = .file

theorem isFile_is_a_regular_file : IsARegularFile (isFile correct) :=
  fun _ => by simp [isFile, correct]

def KeepsRegularFiles (files : Table → Table) : Prop :=
  ∀ t : Table, (keys (files t)).Sublist (dedup (keys t)) ∧ ∀ p m, (p, m) ∈ files t ↔
    find t p = some m ∧ p ≠ [] ∧ gitName ∉ p ∧ m.kind = .file

theorem files_keeps_regular_files : KeepsRegularFiles files := by
  refine fun t => ⟨?_, fun p m => ?_⟩
  · rw [files_eq]
    induction dedup (keys t) with
    | nil => exact List.Sublist.refl _
    | cons p ps ih =>
      rw [List.filterMap_cons]
      cases (find t p).filter (keepFile p) with
      | none => exact ih.cons p
      | some m => exact ih.cons_cons p
  · have kept : keepFile p m = true ↔ p ≠ [] ∧ gitName ∉ p ∧ m.kind = .file := by
      simp [keepFile, wanted_is_outside_git p, and_assoc]
    rw [← kept]
    refine ⟨mem_files, fun h => ?_⟩
    rw [files_eq, List.mem_filterMap]
    refine ⟨p, StrataWatch.mem_dedup.2 (StrataWatch.find_isSome_iff.1 (by simp [h.1])), ?_⟩
    simp [h.1, h.2]

def Names (ev : Event) (p : Path) : Prop :=
  (∃ k, ev = .created p k ∨ ev = .changed p k ∨ ev = .removed p k) ∨
    ∃ q k edited, ev = .renamed p q k edited ∨ ev = .renamed q p k edited

def NamesOldAndNew (before after : Event → Option Path) : Prop :=
  ∀ (ev : Event) (p : Path),
    (before ev = some p ↔ (∃ k, ev = .removed p k ∨ ev = .changed p k) ∨
      ∃ q k edited, ev = .renamed p q k edited) ∧
    (after ev = some p ↔ (∃ k, ev = .created p k ∨ ev = .changed p k) ∨
      ∃ q k edited, ev = .renamed q p k edited)

theorem subjects_name_old_and_new : NamesOldAndNew preSubject postSubject := by
  intro ev p
  cases ev <;> simp [preSubject, postSubject]

def IsAboutThePath (about : Report → Path → Bool) : Prop :=
  ∀ (r : Report) (p : Path), about r p = true ↔ Names r.event p

theorem about_is_about_the_path : IsAboutThePath about := by
  rintro ⟨ev, stat⟩ p
  cases ev <;> simp [about, Names, preSubject, postSubject, -Bool.exists_bool] <;> grind

def IsUnderAnySpelling (under : Env → Path → Path → Bool) : Prop :=
  ∀ (env : Env) (root p : Path), under env root p = true ↔
    ∃ head rest, p = head ++ rest ∧ env.foldPath head = env.foldPath root

theorem under_is_under_any_spelling : IsUnderAnySpelling under := by
  intro env root p
  simp only [under, Env.foldPath, List.isPrefixOf_iff_prefix]
  constructor
  · intro h
    refine ⟨p.take root.length, p.drop root.length, (List.take_append_drop _ _).symm, ?_⟩
    rw [List.map_take, List.prefix_iff_eq_take.1 h, List.length_map]
  · rintro ⟨head, rest, rfl, h⟩
    rw [← h, List.map_append]
    exact List.prefix_append _ _

def NamesWhatWasReported (names : Env → Msg → Path → Bool) : Prop :=
  ∀ (env : Env) (p : Path) (rs : List Report) (rescanned unreadable : List Path),
    (∀ t, names env (.startup t unreadable) p = true) ∧
    (names env (.batch rs rescanned unreadable) p = true ↔
      (∃ r ∈ rs, Names r.event p) ∨ ∃ root ∈ rescanned, under env root p = true) ∧
    (∀ w, names env (.own rs w) p = true ↔ ∃ r ∈ rs, Names r.event p) ∧
    names env .tick p = false ∧ names env .rootLost p = false

theorem names_what_was_reported : NamesWhatWasReported names := by
  intro env p rs rescanned unreadable
  have each (r : Report) := about_is_about_the_path r p
  simp [names, namesWith, correct, each]

def DoubtsUnlessReadLater (racy : Env → Known → Bool) : Prop :=
  ∀ (env : Env) (k : Known), racy env k = false ↔ ∀ m, k.stat = some m → env.mtime m < k.since

theorem racy_doubts_unless_read_later : DoubtsUnlessReadLater racy := by
  rintro env ⟨stat, content, since, borrowed⟩
  cases stat <;> simp [racy]

def FitsWhatWasRead (fits : Memory → Meta → Bool) : Prop :=
  ∀ (mem : Memory) (m : Meta), fits mem m = true ↔ ∃ k, knownOf mem m.ino = some k ∧ k.stat = some m

theorem fits_what_was_read : FitsWhatWasRead (fits correct) := by
  intro mem m
  simp [fits, correct, Option.any_eq_true]

def HasNoHiddenName (inTheOpen : Env → Path → Bool) : Prop :=
  ∀ (env : Env) (p : Path), inTheOpen env p = true ↔ ∀ n ∈ p, env.hidden n = false

theorem inTheOpen_has_no_hidden_name : HasNoHiddenName inTheOpen := fun _ _ => by simp [inTheOpen]

def IsVisible (visible : Env → Rules → Path → Bool) : Prop :=
  ∀ (env : Env) (rs : Rules) (p : Path), visible env rs p = true ↔
    p ≠ [] ∧ gitName ∉ p ∧ (∀ n ∈ p, env.hidden n = false) ∧ env.ignored rs p = false

theorem visible_is_visible : IsVisible visible := by
  intro env rs p
  simp [visible, visibleWith, correct, wanted, StrataWatch.ignored, inTheOpen, and_assoc]

def IsAVisibleNote (eligible : Env → Rules → Path → Bool) : Prop :=
  ∀ (env : Env) (rs : Rules) (p : Path), eligible env rs p = true ↔
    visible env rs p = true ∧ ∃ d n, p = d ++ [n] ∧ env.note n = true

theorem eligible_is_a_visible_note : IsAVisibleNote eligible := by
  intro env rs p
  unfold eligible
  rw [Bool.and_eq_true, Option.any_eq_true]
  simp only [List.getLast?_eq_some_iff]
  constructor
  · rintro ⟨h, n, ⟨d, rfl⟩, hn⟩
    exact ⟨h, d, n, rfl, hn⟩
  · rintro ⟨h, d, n, rfl, hn⟩
    exact ⟨h, n, ⟨d, rfl⟩, hn⟩

def ListsVisibleFiles (list : Env → Rules → Table → List Path) : Prop :=
  ∀ (env : Env) (rs : Rules), list env rs [] = [] ∧ ∀ p m rest,
    (visible env rs p = true → list env rs ((p, m) :: rest) = p :: list env rs rest) ∧
    (visible env rs p = false → list env rs ((p, m) :: rest) = list env rs rest)

theorem visibleFiles_lists_visible_files : ListsVisibleFiles visibleFiles :=
  fun _ _ => ⟨rfl, fun _ _ _ => ⟨fun h => List.filter_cons_of_pos h,
    fun h => List.filter_cons_of_neg (Bool.eq_false_iff.1 h)⟩⟩

def ListsFoldersAbove (folders : Path → List Path) : Prop :=
  folders [] = [] ∧ ∀ p n, folders (p ++ [n]) = folders p ++ [p]

theorem folders_lists_folders_above : ListsFoldersAbove folders := by
  refine ⟨rfl, fun p n => ?_⟩
  simp only [folders, List.length_append, List.length_singleton, List.range_succ, List.map_append,
    List.map_cons, List.map_nil, List.take_left]
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  rw [List.take_append_of_le_length (by omega)]

def IsStrictlyInside (inside : Path → Path → Bool) : Prop :=
  ∀ folder p : Path, inside folder p = true ↔ ∃ n rest, p = folder ++ n :: rest

theorem strictUnder_is_strictly_inside : IsStrictlyInside strictUnder := by
  intro folder p
  rw [strictUnder, Bool.and_eq_true, decide_eq_true_eq, List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨longer, rest, rfl⟩
    cases rest with
    | nil => simp at longer
    | cons n rest => exact ⟨n, rest, rfl⟩
  · rintro ⟨n, rest, rfl⟩
    exact ⟨by simp, List.prefix_append _ _⟩

def IsAnIgnoreFile (ignoreFile : Env → Path → Bool) : Prop :=
  ∀ (env : Env) (p : Path), ignoreFile env p = true ↔
    ∃ folder, p = folder ++ [env.ignoreName] ∧ ∀ n ∈ folder, env.hidden n = false

theorem ignoreFile_is_an_ignore_file : IsAnIgnoreFile ignoreFile := by
  intro env p
  unfold ignoreFile inTheOpen
  rw [Bool.and_eq_true, beq_iff_eq, List.getLast?_eq_some_iff]
  constructor
  · rintro ⟨⟨d, rfl⟩, h⟩
    exact ⟨d, rfl, by simpa using h⟩
  · rintro ⟨d, rfl, h⟩
    exact ⟨⟨d, rfl⟩, by simpa using h⟩

def IsTheGreatestDepth (deepest : Table → Nat) : Prop :=
  deepest [] = 0 ∧ ∀ e rest, (∀ f ∈ e :: rest, f.1.length ≤ deepest (e :: rest)) ∧
    ∃ f ∈ e :: rest, f.1.length = deepest (e :: rest)

theorem foldl_max_length (t : Table) : ∀ n : Nat,
    (n ≤ t.foldl (fun n e => max n e.1.length) n ∧
      ∀ f ∈ t, f.1.length ≤ t.foldl (fun n e => max n e.1.length) n) ∧
    (t.foldl (fun n e => max n e.1.length) n = n ∨
      ∃ f ∈ t, f.1.length = t.foldl (fun n e => max n e.1.length) n) := by
  induction t with
  | nil => simp
  | cons e t ih =>
    intro n
    obtain ⟨⟨low, all⟩, reached⟩ := ih (max n e.1.length)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
    refine ⟨⟨by omega, by omega, all⟩, ?_⟩
    rcases reached with same | found
    · omega
    · exact .inr (.inr found)

theorem deepest_is_the_greatest_depth : IsTheGreatestDepth deepest := by
  refine ⟨rfl, fun e rest => ?_⟩
  obtain ⟨⟨_, all⟩, reached⟩ := foldl_max_length (e :: rest) 0
  refine ⟨all, reached.elim (fun zero => ⟨e, List.mem_cons_self, ?_⟩) id⟩
  have := all e List.mem_cons_self
  unfold deepest
  omega

def ListsIgnoreFilesFromTheTop (list : Env → Table → Table) : Prop :=
  ∀ (env : Env) (t : Table), (list env t).Pairwise (fun e f => e.1.length ≤ f.1.length) ∧
    ∀ depth, (list env t).filter (fun e => e.1.length == depth) =
      (t.filter (fun e => e.1.length == depth)).filter (fun e => ignoreFile env e.1)

theorem flatMap_by_depth {g : Nat → Table} (h : ∀ n, ∀ e ∈ g n, e.1.length = n) (k : Nat) :
    ((List.range k).flatMap g).Pairwise (fun e f => e.1.length ≤ f.1.length) ∧
    ∀ depth, ((List.range k).flatMap g).filter (fun e => e.1.length == depth) =
      if depth < k then g depth else [] := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.filter_append]
    refine ⟨List.pairwise_append.2 ⟨ih.1, ?_, fun e he f hf => ?_⟩, fun depth => ?_⟩
    · exact List.Pairwise.imp_of_mem (fun he hf _ => by rw [h k _ he, h k _ hf]; exact Nat.le_refl k)
        (List.pairwise_of_forall (R := fun _ _ => True) (fun _ _ => trivial))
    · obtain ⟨n, hn, he⟩ := List.mem_flatMap.1 he
      rw [h n e he, h k f hf]
      exact Nat.le_of_lt (List.mem_range.1 hn)
    · rw [ih.2 depth]
      by_cases here : depth = k
      · subst here
        have : (g depth).filter (fun e => e.1.length == depth) = g depth :=
          List.filter_eq_self.2 (fun e he => by simpa using h depth e he)
        simp [this]
      · have : (g k).filter (fun e => e.1.length == depth) = [] :=
          List.filter_eq_nil_iff.2 (fun e he => by simpa [h k e he] using Ne.symm here)
        rw [this, List.append_nil]
        have : depth < k ↔ depth < k + 1 := by omega
        simp [this]

theorem ruleFiles_from_the_top : ListsIgnoreFilesFromTheTop ruleFiles := by
  intro env t
  have sorted := flatMap_by_depth (g := fun n => t.filter (fun e => ignoreFile env e.1 && e.1.length == n))
    (fun n e he => eq_of_beq (Bool.and_eq_true_iff.1 (List.mem_filter.1 he).2).2) (deepest t + 1)
  refine ⟨sorted.1, fun depth => (sorted.2 depth).trans ?_⟩
  rw [List.filter_filter]
  split
  · rfl
  · rename_i deeper
    refine (List.filter_eq_nil_iff.2 (fun e he => ?_)).symm
    have : e.1.length ≤ deepest t := by
      cases t with
      | nil => cases he
      | cons f t => exact (deepest_is_the_greatest_depth.2 f t).1 e he
    simp only [Bool.and_eq_true, beq_iff_eq, not_and]
    omega

def IsFolderOf (folder p : Path) : Prop := folder <+: p ∧ folder.length = p.length - 1

theorem IsFolderOf.dropLast {folder p : Path} (h : IsFolderOf folder p) : p.dropLast = folder := by
  rw [List.prefix_iff_eq_take.1 h.1, h.2, List.dropLast_eq_take]

def CountsOutsideIgnoredFolders (counts : Env → Rules → Path → Bool) : Prop :=
  ∀ (env : Env) (rs : Rules) (folder p : Path), IsFolderOf folder p →
    (counts env rs p = true ↔ env.ignoredFolder rs folder = false)

theorem counts_outside_ignored_folders : CountsOutsideIgnoredFolders (counts correct) := by
  intro env rs folder p h
  simp [counts, correct, h.dropLast]

def AddsKnownRules (add : Rules → Path → Option Content → Rules) : Prop :=
  ∀ (rs : Rules) (folder p : Path), IsFolderOf folder p →
    add rs p none = rs ∧ ∀ c, add rs p (some c) = rs ++ [(folder, c)]

theorem addRule_adds_known_rules : AddsKnownRules addRule := by
  intro rs folder p h
  simp [addRule, h.dropLast]

def ReadsRulesFromTheTop (rules : Env → (Path × Meta → Option Content) → Table → Rules) : Prop :=
  ∀ (env : Env) (contentOf : Path × Meta → Option Content) (t : Table), ∃ added : List Rules,
    rules env contentOf t = added.flatten ∧ added.length = (ruleFiles env t).length ∧
    ∀ n folder m, (ruleFiles env t)[n]? = some (folder ++ [env.ignoreName], m) →
      let above := (added.take n).flatten
      (env.ignoredFolder above folder = true → added[n]? = some []) ∧
      (env.ignoredFolder above folder = false → added[n]? =
        some ((contentOf (folder ++ [env.ignoreName], m)).toList.map (fun c => (folder, c))))

theorem foldl_rules (env : Env) (contentOf : Path × Meta → Option Content) (t : Table) : ∀ rs : Rules,
    ∃ added : List Rules, t.foldl (fun rs e =>
        if counts correct env rs e.1 then addRule rs e.1 (contentOf e) else rs) rs = rs ++ added.flatten ∧
      added.length = t.length ∧ ∀ (n : Nat) (e : Path × Meta), t[n]? = some e →
        added[n]? = some (if counts correct env (rs ++ (added.take n).flatten) e.1 then
          addRule [] e.1 (contentOf e) else []) := by
  induction t with
  | nil => exact fun rs => ⟨[], by simp⟩
  | cons e t ih =>
    intro rs
    let first := if counts correct env rs e.1 then addRule [] e.1 (contentOf e) else []
    obtain ⟨added, rules, len, each⟩ := ih (rs ++ first)
    refine ⟨first :: added, ?_, by simp [len], fun n f h => ?_⟩
    · rw [List.foldl_cons, List.flatten_cons, ← List.append_assoc, ← rules]
      congr 1
      simp only [first, addRule]
      split <;> simp
    · cases n with
      | zero =>
        cases h
        simp [first]
      | succ n =>
        rw [List.take_succ_cons, List.flatten_cons, ← List.append_assoc]
        exact each n f h

theorem rulesFrom_reads_from_the_top : ReadsRulesFromTheTop (rulesFrom correct) := by
  intro env contentOf t
  obtain ⟨added, rules, len, each⟩ := foldl_rules env contentOf (ruleFiles env t) []
  refine ⟨added, rules.trans (List.nil_append _), len, fun n folder m h => ?_⟩
  have := each n _ h
  rw [this]
  constructor <;> intro ignored <;> simp [counts, correct, ignored, addRule]
  cases contentOf (folder ++ [env.ignoreName], m) <;> rfl

def KeepsLastKnownRules (content : Env → Memory → List Path → Path × Meta → Option Content) : Prop :=
  ∀ (env : Env) (mem : Memory) (unreadable : List Path) (p : Path) (m : Meta),
    (knownOf mem m.ino = none → content env mem unreadable (p, m) = none) ∧
    ∀ k, knownOf mem m.ino = some k → content env mem unreadable (p, m) = some k.content

theorem ruleContent_keeps_last_known_rules : KeepsLastKnownRules (ruleContent correct) :=
  fun _ _ _ _ _ => ⟨fun h => by simp [ruleContent, correct, h],
    fun _ h => by simp [ruleContent, correct, h]⟩

def ReadsRulesFromMemory (rules : Env → Table → Memory → List Path → Rules) : Prop :=
  ∀ (env : Env) (t : Table) (mem : Memory) (unreadable : List Path)
    (contentOf : Path × Meta → Option Content),
    (∀ e ∈ t, contentOf e = ruleContent correct env mem unreadable e) →
    rules env t mem unreadable = rulesFrom correct env contentOf t

theorem rulesWith_reads_from_memory : ReadsRulesFromMemory (rulesWith correct) :=
  fun _ _ _ _ _ h => rulesFrom_congr (fun e he => (h e he).symm)

def HasALinkThatCounts (forRules : Env → Table → Rules → Meta → Bool) : Prop :=
  ∀ (env : Env) (t : Table) (rs : Rules) (m : Meta), forRules env t rs m = true ↔
    ∃ folder link, (folder ++ [env.ignoreName], link) ∈ t ∧ link.ino = m.ino ∧
      (∀ n ∈ folder, env.hidden n = false) ∧ env.ignoredFolder rs folder = false

theorem forRules_has_a_link_that_counts : HasALinkThatCounts (forRules correct) := by
  intro env t rs m
  simp only [forRules, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, ignoreFile_is_an_ignore_file env _]
  constructor
  · rintro ⟨⟨_, link⟩, held, ⟨⟨folder, rfl, shown⟩, counted⟩, same⟩
    exact ⟨folder, link, held, same, shown, by simpa [counts, correct] using counted⟩
  · rintro ⟨folder, link, held, same, shown, counted⟩
    exact ⟨_, held, ⟨⟨folder, rfl, shown⟩, by simpa [counts, correct] using counted⟩, same⟩

def LinksToIndexedNotes (target : Env → Targets → Path → Link → Option Path) : Prop :=
  ∀ (env : Env) (ts : Targets) (src : Path) (l : Link) (q : Path), target env ts src l = some q ↔
    env.resolve ts.visible src l = some q ∧ q ∈ ts.indexed

theorem target_is_an_indexed_note : LinksToIndexedNotes (targetWith correct) := by
  intro env ts src l q
  simp [targetWith, correct]

def ChangesOnlyTheLinks (linked : Env → Targets → FileRow → FileRow) : Prop :=
  ∀ (env : Env) (ts : Targets) (r : FileRow), { linked env ts r with links := r.links } = r ∧
    (linked env ts r).links.map (·.1) = parsedLinks env r.content ∧
    ∀ l t, (l, t) ∈ (linked env ts r).links → t = targetWith correct env ts r.path l

theorem linked_changes_only_the_links : ChangesOnlyTheLinks (linked correct) := by
  refine fun env ts r => ⟨rfl, by simp [linked, Function.comp_def], fun l t h => ?_⟩
  obtain ⟨_, _, same⟩ := List.mem_map.1 h
  cases same
  rfl

def TakesEveryStep (cfg : Config) (run : Env → List Step → Index) : Prop :=
  ∀ env : Env, run env [] = ⟨[], [], [], [], []⟩ ∧
    ∀ steps s, run env (steps ++ [s]) = (stepWith cfg env (run env steps) s).index

theorem run_takes_every_step (cfg : Config) : TakesEveryStep cfg (run cfg) :=
  fun env => ⟨rfl, run_snoc cfg env⟩

end StrataIndex
