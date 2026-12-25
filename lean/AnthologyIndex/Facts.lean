import AnthologyIndex.Lemmas

namespace AnthologyIndex

open AnthologyWatch (Path Meta Table Event find keys inoAt wanted dedup preSubject postSubject)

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

def ReadsOnlyTheRows {β : Type} (how : (List FileRow → β) → Prop) (read : Index → β) : Prop :=
  ∀ i : Index, how (fun rows => read { i with rows })

theorem rowAt_finds_the_first : ReadsOnlyTheRows (FindsTheFirst (·.path) id) Index.rowAt :=
  fun _ => rowIn_finds_the_first

def ListsEach {α β : Type} (what : α → β) (list : List α → List β) : Prop :=
  list [] = [] ∧ ∀ x rest, list (x :: rest) = what x :: list rest

theorem keys_lists_each_path : ListsEach (·.1) keys := ⟨rfl, fun _ _ => rfl⟩

theorem stats_lists_each_stat : ListsEach (fun e => (e.1, e.2.stat)) stats := ⟨rfl, fun _ _ => rfl⟩

theorem paths_lists_each_row : ReadsOnlyTheRows (ListsEach (·.path)) Index.paths :=
  fun _ => ⟨rfl, fun _ _ => rfl⟩

def FoldsEachName (fold : Env → Path → Path) : Prop := ∀ env : Env, ListsEach env.fold (fold env)

theorem foldPath_folds_each_name : FoldsEachName Env.foldPath := fun _ => ⟨rfl, fun _ _ => rfl⟩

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

def ShowsTheContentOfARow (shown : Index → Path → Content → Option Content) : Prop :=
  ∀ c : Content, ReadsTheRow none (fun _ => some c) (fun i p => shown i p c)

theorem shownAs_reads_the_row : ShowsTheContentOfARow shownAs :=
  fun _ i p => ⟨fun h => by simp [shownAs, h], fun r h => by simp [shownAs, h]⟩

def ShowsTheTasksOfARow (tasks : Env → Index → Path → List Task) : Prop :=
  ∀ env : Env, ReadsTheRow [] (fun r => tasksOf env r.path r.content) (tasks env)

theorem tasksAt_reads_the_row : ShowsTheTasksOfARow Index.tasksAt := by
  refine fun env i p => ⟨fun h => by simp [Index.tasksAt, Index.contentAt, h, tasksOf], fun r h => ?_⟩
  have : r.path = p := by simpa using List.find?_some h
  simp [Index.tasksAt, Index.contentAt, h, this]

def ListsTheTasksOfEveryRow (tasks : Env → Index → List Task) : Prop :=
  ∀ env : Env, ReadsOnlyTheRows (fun list => list [] = [] ∧
    ∀ r rest, list (r :: rest) = tasksOf env r.path r.content ++ list rest) (tasks env)

theorem tasks_lists_the_tasks_of_every_row : ListsTheTasksOfEveryRow Index.tasks :=
  fun _ _ => ⟨rfl, fun _ _ => by simp [Index.tasks]⟩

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

theorem writeBack_reports_agenda_writes : ReportsAgendaWrites (writeBackWith correct) := by
  rintro msg ⟨path, id, base, content, edit⟩
  cases msg with
  | own rs w =>
    rcases w with _ | ⟨p, what, since⟩
    · simp [writeBackWith]
    · cases what <;> cases edit <;> simp [writeBackWith, correct] <;> grind
  | _ => simp [writeBackWith]

def TellsTheAgenda (op : Env → Change → AnthologyAgenda.Op) : Prop :=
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
  ⟨rfl, fun _ _ => ⟨fun h => by simp [dedup, AnthologyWatch.mem_dedup, h],
    fun h => by simp [dedup, AnthologyWatch.mem_dedup, h]⟩⟩

def IsInsideNameZero (ignored : Path → Bool) : Prop := ∀ p : Path, ignored p = true ↔ 0 ∈ p

theorem ignored_is_inside_name_zero : IsInsideNameZero AnthologyWatch.ignored :=
  fun _ => by simp [AnthologyWatch.ignored, AnthologyWatch.gitName]

def IsOutsideGit (wanted : Path → Bool) : Prop :=
  ∀ p : Path, wanted p = true ↔ p ≠ [] ∧ AnthologyWatch.ignored p = false

theorem wanted_is_outside_git : IsOutsideGit wanted := fun _ => by simp [wanted]

def IsARegularFile (isFile : Meta → Bool) : Prop := ∀ m : Meta, isFile m = true ↔ m.kind = .file

theorem isFile_is_a_regular_file : IsARegularFile (isFile correct) :=
  fun _ => by simp [isFile, correct]

def KeepsRegularFiles (files : Table → Table) : Prop :=
  ∀ t : Table, (keys (files t)).Sublist (dedup (keys t)) ∧ ∀ p m, (p, m) ∈ files t ↔
    find t p = some m ∧ wanted p = true ∧ m.kind = .file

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
  · have kept : keepFile p m = true ↔ wanted p = true ∧ m.kind = .file := by simp [keepFile]
    rw [← kept]
    refine ⟨mem_files, fun h => ?_⟩
    rw [files_eq, List.mem_filterMap]
    refine ⟨p, AnthologyWatch.mem_dedup.2 (AnthologyWatch.find_isSome_iff.1 (by simp [h.1])), ?_⟩
    simp [h.1, h.2]

theorem filesWith_keeps_regular_files : KeepsRegularFiles (filesWith correct) :=
  files_keeps_regular_files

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
  ∀ (env : Env) (p : Path) (rs : List Report) (rescanned unreadable listed : List Path),
    (∀ t, names env (.startup t unreadable) p = true) ∧
    (names env (.batch rs rescanned unreadable listed) p = true ↔
      (∃ r ∈ rs, Names r.event p) ∨ ∃ root ∈ rescanned, under env root p = true) ∧
    (∀ w, names env (.own rs w) p = true ↔ ∃ r ∈ rs, Names r.event p) ∧
    names env .tick p = false ∧ names env .rootLost p = false

theorem names_what_was_reported : NamesWhatWasReported (namesWith correct) := by
  intro env p rs rescanned unreadable listed
  have each (r : Report) := about_is_about_the_path r p
  simp [namesWith, correct, each]

def DoubtsUnlessReadLater (racy : Env → Known → Bool) : Prop :=
  ∀ (env : Env) (k : Known), racy env k = false ↔ ∀ m, k.stat = some m → env.mtime m < k.since

theorem racy_doubts_unless_read_later : DoubtsUnlessReadLater racy := by
  rintro env ⟨stat, content, since, borrowed⟩
  cases stat <;> simp [racy]

def HasNoHiddenName (inTheOpen : Env → Path → Bool) : Prop :=
  ∀ (env : Env) (p : Path), inTheOpen env p = true ↔ ∀ n ∈ p, env.hidden n = false

theorem inTheOpen_has_no_hidden_name : HasNoHiddenName inTheOpen := fun _ _ => by simp [inTheOpen]

def IsVisible (visible : Env → Path → Bool) : Prop :=
  ∀ (env : Env) (p : Path), visible env p = true ↔ wanted p = true ∧ ∀ n ∈ p, env.hidden n = false

theorem visible_is_visible : IsVisible visible := by
  intro env p
  simp [visible, inTheOpen]

def IsAVisibleNote (eligible : Env → Path → Bool) : Prop :=
  ∀ (env : Env) (p : Path), eligible env p = true ↔
    visible env p = true ∧ ∃ d n, p = d ++ [n] ∧ env.note n = true

theorem eligible_is_a_visible_note : IsAVisibleNote eligible := by
  intro env p
  unfold eligible
  rw [Bool.and_eq_true, Option.any_eq_true]
  simp only [List.getLast?_eq_some_iff]
  constructor
  · rintro ⟨h, n, ⟨d, rfl⟩, hn⟩
    exact ⟨h, d, n, rfl, hn⟩
  · rintro ⟨h, d, n, rfl, hn⟩
    exact ⟨h, n, ⟨d, rfl⟩, hn⟩

theorem eligibleWith_is_a_visible_note : IsAVisibleNote (eligibleWith correct) :=
  eligible_is_a_visible_note

def ListsVisibleFiles (list : Env → Table → List Path) : Prop :=
  ∀ env : Env, list env [] = [] ∧ ∀ p m rest,
    (visible env p = true → list env ((p, m) :: rest) = p :: list env rest) ∧
    (visible env p = false → list env ((p, m) :: rest) = list env rest)

theorem visibleFiles_lists_visible_files : ListsVisibleFiles visibleFiles :=
  fun _ => ⟨rfl, fun _ _ _ => ⟨fun h => List.filter_cons_of_pos h,
    fun h => List.filter_cons_of_neg (Bool.eq_false_iff.1 h)⟩⟩

theorem visibleFilesWith_lists_visible_files : ListsVisibleFiles (visibleFilesWith correct) :=
  visibleFiles_lists_visible_files

def LinksToIndexedNotes (target : Env → Targets → Path → Link → Option Path) : Prop :=
  ∀ (env : Env) (ts : Targets) (src : Path) (l : Link) (q : Path), target env ts src l = some q ↔
    env.resolve ts.visible src l = some q ∧ q ∈ ts.indexed

theorem target_is_an_indexed_note : LinksToIndexedNotes (targetWith correct) := by
  intro env ts src l q
  simp [targetWith, correct]

def TakesEveryStep (cfg : Config) (run : Env → List Step → Index) : Prop :=
  ∀ env : Env, run env [] = ⟨[], [], [], [], []⟩ ∧
    ∀ steps s, run env (steps ++ [s]) = (stepWith cfg env (run env steps) s).index

theorem run_takes_every_step (cfg : Config) : TakesEveryStep cfg (run cfg) :=
  fun env => ⟨rfl, run_snoc cfg env⟩

end AnthologyIndex
