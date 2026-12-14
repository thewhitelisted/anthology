import AnthologyIndex.Examples
import AnthologyIndex.SharedFacts

namespace AnthologyIndex.Examples

open AnthologyWatch (Path Meta Table Event find keys inoAt wanted gitName dedup preSubject postSubject)

theorem agree_at {α β : Type} {right wrong : α} (input : α → β) (same : wrong = right) :
    input wrong = input right := same ▸ rfl

def deep : Path := [d, e, l, c]
def tree : Table := stats ignoredInside
def twice (k : Nat) : Table := tree ++ tree.map (fun y => (y.1, { y.2 with ino := k }))
def metaEdits : List (Meta → Meta) :=
  [({ · with ino := 0 }), ({ · with kind := .dir }), ({ · with stamp := 0 }), ({ · with cstamp := 0 })]

theorem wrong_table_takes_the_last_entry : ¬ FindsTheFirst (·.1) (·.2) (fun t p => find t.reverse p) :=
  fun h => absurd (agree_at (fun f => f (twice 70) deep) (h.only find_finds_the_first)) (by decide +kernel)

theorem wrong_table_changes_a_field (f : Meta → Meta) (hf : f ∈ metaEdits) :
    ¬ FindsTheFirst (·.1) (·.2) (fun t p => (find t p).map f) := fun h =>
  (by decide +kernel : ∀ f ∈ metaEdits, (find tree deep).map f ≠ find tree deep) f hf
    (agree_at (fun g => g tree deep) (h.only find_finds_the_first))

theorem wrong_disk_stops_after_four_files :
    ¬ FindsTheFirst (·.1) (·.2) (fun disk p => lookup (disk.take 4) p) := fun h =>
  absurd (agree_at (fun f => f ignoredInside deep) (h.only lookup_finds_the_first)) (by decide +kernel)

theorem wrong_disk_changes_a_field (f : Entry → Entry)
    (hf : f ∈ [({ · with content := 0 }), (fun y : Entry => { y with stat := (folder 3).stat })]) :
    ¬ FindsTheFirst (·.1) (·.2) (fun disk p => (lookup disk p).map f) := fun h =>
  (by decide +kernel : ∀ f ∈ _, (lookup ignoredInside deep).map f ≠ lookup ignoredInside deep) f hf
    (agree_at (fun g => g ignoredInside deep) (h.only lookup_finds_the_first))

def memories : Memory :=
  [(1, ⟨none, plain, 3, false⟩), (2, ⟨none, toA, 4, false⟩), (21, ⟨some (file 21 5 toB).stat, toB, 6, true⟩),
    (21, ⟨none, toA, 7, false⟩)]
def knownEdits : List (Known → Known) :=
  [({ · with stat := none }), ({ · with content := 0 }), ({ · with since := 0 }), ({ · with borrowed := false })]

theorem wrong_memory_takes_the_last_entry :
    ¬ FindsTheFirst (·.1) (·.2) (fun mem ino => knownOf mem.reverse ino) := fun h =>
  absurd (agree_at (fun f => f memories 21) (h.only knownOf_finds_the_first)) (by decide +kernel)

theorem wrong_memory_changes_a_field (f : Known → Known) (hf : f ∈ knownEdits) :
    ¬ FindsTheFirst (·.1) (·.2) (fun mem ino => (knownOf mem ino).map f) := fun h =>
  (by decide +kernel : ∀ f ∈ knownEdits, (knownOf memories 21).map f ≠ knownOf memories 21) f hf
    (agree_at (fun g => g memories 21) (h.only knownOf_finds_the_first))

def threeRows : List FileRow :=
  [⟨[a], some plain, false, []⟩, ⟨[d, b], some toA, false, []⟩,
    ⟨deep, some toB, true, [([b], none), ([b], some [a])]⟩]
def indexed : Index := ⟨tree, [([d], 3)], [[e]], memories, threeRows⟩
def rowEdits : List (FileRow → FileRow) :=
  [({ · with path := [] }), ({ · with content := none }), ({ · with stale := false }), ({ · with links := [] })]

theorem wrong_rows_stop_after_two : ¬ FindsTheFirst (·.path) id (fun rows p => rowIn (rows.take 2) p) :=
  fun h => absurd (agree_at (fun f => f threeRows deep) (h.only rowIn_finds_the_first)) (by decide +kernel)

theorem wrong_rows_change_a_field (f : FileRow → FileRow) (hf : f ∈ rowEdits) :
    ¬ FindsTheFirst (·.path) id (fun rows p => (rowIn rows p).map f) := fun h =>
  (by decide +kernel : ∀ f ∈ rowEdits, (rowIn threeRows deep).map f ≠ rowIn threeRows deep) f hf
    (agree_at (fun g => g threeRows deep) (h.only rowIn_finds_the_first))

theorem wrong_index_hides_unreadable_rows : ¬ ReadsOnlyTheRows (FindsTheFirst (·.path) id)
    (fun i p => if blocked i.unreadable p then none else i.rowAt p) := fun h =>
  absurd (agree_at (fun f => f { indexed with rows := [⟨[e, l, c], none, true, []⟩] } [e, l, c])
    (h.only FindsTheFirst.only rowAt_finds_the_first)) (by decide +kernel)

theorem wrong_keys_skip_repeats : ¬ ListsEach (·.1) (fun t => dedup (keys t)) := fun h =>
  absurd (agree_at (fun f => f (twice 70)) (h.only keys_lists_each_path)) (by decide +kernel)

theorem wrong_stats_skip_folders : ¬ ListsEach (fun y => (y.1, y.2.stat))
    (fun disk => (stats disk).filter (fun y => decide (y.2.kind = .file))) := fun h =>
  absurd (agree_at (fun f => f ignoredInside) (h.only stats_lists_each_stat)) (by decide +kernel)

theorem wrong_stats_change_a_field (f : Meta → Meta) (hf : f ∈ metaEdits) :
    ¬ ListsEach (fun y => (y.1, y.2.stat)) (fun disk => (stats disk).map (fun y => (y.1, f y.2))) :=
  fun h => (by decide +kernel :
    ∀ f ∈ metaEdits, (stats ignoredInside).map (fun y => (y.1, f y.2)) ≠ stats ignoredInside) f hf
      (agree_at (fun g => g ignoredInside) (h.only stats_lists_each_stat))

theorem wrong_paths_stop_after_two :
    ¬ ReadsOnlyTheRows (ListsEach (·.path)) (fun i => i.paths.take 2) := fun h =>
  absurd (agree_at (fun f => f indexed) (h.only ListsEach.only paths_lists_each_row)) (by decide +kernel)

theorem wrong_folding_only_the_file_name :
    ¬ FoldsEachName (fun env p => p.dropLast ++ env.foldPath (p.drop (p.length - 1))) := fun h =>
  absurd (agree_at (fun f => f toy [d, D, A]) h.only) (by decide +kernel)

def fullTask : Task :=
  ⟨⟨9, 90⟩, .done, .high, some ⟨2026, 12, 1⟩, some ⟨2026, 12, 3⟩, some (.every ⟨2, .week⟩), 2, true, 5⟩

def many : Env :=
  { toy with parse := fun _ => ⟨[[a], [b], [a], [c], [s], [d, e, ss]],
      [taskAt 0 1, taskAt 10 1, taskAt 20 2, taskAt 30 3, taskAt 40 4, fullTask]⟩ }

def taskEdits : List (Task → Task) :=
  [({ · with status := .open_ }), ({ · with prio := .none_ }), ({ · with sched := none }),
    ({ · with due := none }), ({ · with rule := none }), ({ · with invalid := 0 }),
    ({ · with pastMax := false }), ({ · with text := 0 }), (fun t => { t with loc := ⟨t.loc.path, 0⟩ }),
    (fun t => { t with loc := ⟨0, t.loc.offset⟩ }),
    ({ · with due := none, sched := none, rule := none, prio := .none_, invalid := 0, pastMax := false })]

theorem wrong_tasks_change_a_field (f : Task → Task) (hf : f ∈ taskEdits) :
    ¬ KeepsTheParsedTasks (fun env p n => (tasksOf env p n).map f) := fun h =>
  (by decide +kernel : ∀ f ∈ taskEdits,
    (tasksOf many deep (some plain)).map f ≠ tasksOf many deep (some plain)) f hf
      (agree_at (fun g => g many deep (some plain)) h.only)

theorem wrong_tasks_stop_after_four : ¬ KeepsTheParsedTasks (fun env p n => (tasksOf env p n).take 4) :=
  fun h => absurd (agree_at (fun f => f many deep (some plain)) h.only) (by decide +kernel)

theorem wrong_tasks_of_unknown_content :
    ¬ KeepsTheParsedTasks (fun env p n => tasksOf env p (some (n.getD 0))) := fun h =>
  absurd (agree_at (fun f => f many deep none) h.only) (by decide +kernel)

theorem wrong_links_stop_after_five : ¬ KeepsTheParsedLinks (fun env n => (parsedLinks env n).take 5) :=
  fun h => absurd (agree_at (fun f => f many (some plain)) h.only) (by decide +kernel)

theorem wrong_links_skip_repeats : ¬ KeepsTheParsedLinks (fun env n => (parsedLinks env n).eraseDups) :=
  fun h => absurd (agree_at (fun f => f many (some plain)) h.only) (by decide +kernel)

theorem wrong_links_of_unknown_content :
    ¬ KeepsTheParsedLinks (fun env n => parsedLinks env (some (n.getD 0))) := fun h =>
  absurd (agree_at (fun f => f many none) h.only) (by decide +kernel)

theorem wrong_content_only_if_current : ¬ ReadsTheRow none (·.content)
    (fun i p => (i.rowAt p).bind (fun r => if r.stale then none else r.content)) := fun h =>
  absurd (agree_at (fun f => f indexed deep) (h.only contentAt_reads_the_row)) (by decide +kernel)

theorem wrong_shown_without_a_row : ¬ ShowsTheContentOfARow (fun _ _ n => some n) := fun h =>
  absurd (agree_at (fun f => f indexed [x] toB) h.only) (by decide +kernel)

theorem wrong_shown_only_with_content :
    ¬ ShowsTheContentOfARow (fun i p n => (i.contentAt p).map (fun _ => n)) := fun h =>
  absurd (agree_at (fun f => f { indexed with rows := [⟨[a], none, true, []⟩] } [a] toB) h.only)
    (by decide +kernel)

theorem wrong_tasks_under_the_folder :
    ¬ ShowsTheTasksOfARow (fun env i p => tasksOf env p.dropLast (i.contentAt p)) := fun h =>
  absurd (agree_at (fun f => f many indexed deep) h.only) (by decide +kernel)

theorem wrong_stale_notes_have_no_tasks : ¬ ListsTheTasksOfEveryRow (fun env i =>
    Index.tasks env { i with rows := i.rows.filter (fun r => !r.stale) }) := fun h =>
  absurd (agree_at (fun f => f many indexed) h.only) (by decide +kernel)

theorem wrong_edit_left_the_base : ¬ IsWhatTheWriteLeft (fun w =>
    match w.what with
    | .edited _ base _ _ => base
    | _ => w.content) := fun h =>
  absurd (agree_at (fun f => f ⟨deep, .edited 3 toA toB ⟨1, 2, 3⟩, 4⟩) h.only) (by decide +kernel)

def backEdits : List (WriteBack → WriteBack) :=
  [({ · with path := [] }), ({ · with id := 0 }), ({ · with base := 0 }), ({ · with content := 0 }),
    ({ · with edit := none }), (fun w => { w with edit := w.edit.map ({ · with newLen := 0 }) })]

def agendaWrite : Msg := .own [] (some ⟨deep, .edited 3 toA toB ⟨1, 2, 3⟩, 4⟩)

theorem wrong_write_back_changes_a_field (f : WriteBack → WriteBack) (hf : f ∈ backEdits) :
    ¬ ReportsAgendaWrites (fun msg => (writeBack msg).map f) := fun h =>
  (by decide +kernel : ∀ f ∈ backEdits, (writeBack agendaWrite).map f ≠ writeBack agendaWrite) f hf
    (agree_at (fun g => g agendaWrite) h.only)

theorem wrong_autosave_is_a_write_back : ¬ ReportsAgendaWrites (fun msg =>
    match msg with
    | .own _ (some ⟨p, .saved n, _⟩) => some ⟨p, 0, n, n, none⟩
    | _ => writeBack msg) := fun h =>
  absurd (agree_at (fun f => f (.own [] (some ⟨deep, .saved toB, 4⟩))) h.only) (by decide +kernel)

theorem wrong_stopped_write_is_silent : ¬ ReportsAgendaWrites (fun msg =>
    (writeBack msg).filter (·.edit.isSome)) := fun h =>
  absurd (agree_at (fun f => f (.own [] (some ⟨deep, .stopped 3 toA, 4⟩))) h.only) (by decide +kernel)

theorem wrong_ticket_is_always_the_first : ¬ TellsTheAgenda (fun env change =>
    match change with
    | .failed p _ => Change.op env (.failed p 0)
    | _ => Change.op env change) := fun h => by
  simpa [Change.op] using agree_at (fun f => f toy (.failed deep 3)) h.only

theorem wrong_result_without_later_tasks : ¬ TellsTheAgenda (fun env change =>
    match change with
    | .ours p ts id edit => Change.op env (.ours p (ts.take 2) id edit)
    | _ => Change.op env change) := fun h => by
  simpa [Change.op] using
    agree_at (fun f => f toy (.ours deep [fullTask, fullTask, fullTask] 3 ⟨1, 2, 3⟩)) h.only

theorem wrong_outside_change_under_another_path : ¬ TellsTheAgenda (fun env change =>
    match change with
    | .external p ts => Change.op env (.external (p.take 1) ts)
    | _ => Change.op env change) := fun h => by
  have := agree_at (fun f => f toy (.external [d, c] [])) h.only
  simp only [Change.op, AnthologyAgenda.Op.file.injEq, and_true] at this
  exact absurd this (by decide +kernel)

theorem wrong_lost_content_is_not_reported : ¬ ReportsDifferentContent (fun env p old new =>
    if new.isNone then [] else outside env p old new) := fun h =>
  absurd (agree_at (fun f => f many deep (some toA) none) h.only) (by decide +kernel)

theorem wrong_equal_content_is_reported : ¬ ReportsDifferentContent (fun env p _ new =>
    [.external p (tasksOf env p new)]) := fun h =>
  absurd (agree_at (fun f => f many deep (some toA) (some toA)) h.only) (by decide +kernel)

theorem wrong_unreadable_folder_blocks_one_level : ¬ BlocksBelow (fun unreadable p =>
    unreadable.contains p || unreadable.contains p.dropLast) := fun h =>
  absurd (agree_at (fun f => f [[a], [d]] deep) h.only) (by decide +kernel)

theorem wrong_holds_looks_at_two_files : ¬ HoldsAFile (fun _ _ => True) (fun _ t => holds (t.take 2)) :=
  fun h => absurd (agree_at (fun f => f toy tree 21) (h.only holds_any_file)) (by decide +kernel)

theorem wrong_any_online_only_file_counts : ¬ HoldsAFile (fun env m => env.onlineOnly m = true)
    (fun env t _ => t.any (fun y => env.onlineOnly y.2)) := fun h =>
  absurd (agree_at (fun f => f toy (stats readAB) 1) (h.only onlineOnlyIn_holds_an_online_only_file))
    (by decide +kernel)

theorem wrong_inode_of_files_only : ¬ ReadsTheInode (fun t p =>
    ((find t p).filter (fun m => decide (m.kind = .file))).map (·.ino)) := fun h =>
  absurd (agree_at (fun f => f tree [d, e]) h.only) (by decide +kernel)

theorem wrong_dedup_keeps_first_copies : ¬ KeepsLastCopies (fun ps => (dedup ps.reverse).reverse) :=
  fun h => absurd (agree_at (fun f => f [[a], deep, [a]]) h.only) (by decide +kernel)

theorem wrong_git_only_at_the_top : ¬ IsInsideNameZero (fun p => p.head? == some gitName) := fun h =>
  absurd (agree_at (fun f => f [d, e, gitName, a]) h.only) (by decide +kernel)

theorem wrong_vault_folder_is_wanted : ¬ IsOutsideGit (fun p => !AnthologyWatch.ignored p) := fun h =>
  absurd (agree_at (fun f => f []) h.only) (by decide +kernel)

theorem wrong_symlink_is_a_file : ¬ IsARegularFile (isFile { indexesSymlinks := true }) := fun h =>
  absurd (agree_at (fun f => f ⟨5, .symlink, 1, 2⟩) h.only) (by decide +kernel)

theorem wrong_files_three_folders_down_are_skipped :
    ¬ KeepsRegularFiles (fun t => (files t).filter (fun y => decide (y.1.length < 4))) := fun h =>
  absurd (agree_at (fun f => f tree) h.only) (by decide +kernel)

theorem wrong_files_in_another_order : ¬ KeepsRegularFiles (fun t => (files t).reverse) := fun h =>
  absurd (agree_at (fun f => f tree) h.only) (by decide +kernel)

theorem wrong_rename_names_only_its_new_path : ¬ NamesOldAndNew (fun ev =>
    match ev with
    | .renamed _ _ _ _ => none
    | _ => preSubject ev) postSubject := fun h =>
  absurd (agree_at (fun f => f (.renamed deep [a] .file false)) h.only.1) (by decide +kernel)

theorem wrong_created_is_not_named : ¬ NamesOldAndNew preSubject (fun ev =>
    match ev with
    | .created _ _ => none
    | _ => postSubject ev) := fun h =>
  absurd (agree_at (fun f => f (.created deep .file)) h.only.2) (by decide +kernel)

theorem wrong_about_only_the_new_path :
    ¬ IsAboutThePath (fun r p => postSubject r.event == some p) := fun h =>
  absurd (agree_at (fun f => f ⟨.removed deep .file, none⟩ deep) h.only) (by decide +kernel)

theorem wrong_under_the_exact_spelling : ¬ IsUnderAnySpelling (fun _ root p => root.isPrefixOf p) :=
  fun h => absurd (agree_at (fun f => f toy [e, D] [e, d, c]) h.only) (by decide +kernel)

theorem wrong_names_only_the_first_report : ¬ NamesWhatWasReported (fun env msg p =>
    match msg with
    | .own rs w => names env (.own (rs.take 1) w) p
    | _ => names env msg p) := fun h =>
  absurd (agree_at (fun f => f toy
    (.own [⟨.changed [a] .file, none⟩, ⟨.renamed deep [b] .file false, none⟩] none) deep) h.only)
    (by decide +kernel)

theorem wrong_rescan_names_nothing : ¬ NamesWhatWasReported (fun env msg p =>
    match msg with
    | .batch rs _ u => names env (.batch rs [] u) p
    | _ => names env msg p) := fun h =>
  absurd (agree_at (fun f => f toy (.batch [] [[a], [D]] []) deep) h.only) (by decide +kernel)

theorem wrong_same_tick_is_safe :
    ¬ DoubtsUnlessReadLater (fun env k => k.stat.any (fun m => decide (k.since < env.mtime m))) := fun h =>
  absurd (agree_at (fun f => f toy ⟨some ⟨21, .file, 10, 20⟩, toB, 10, false⟩) h.only) (by decide +kernel)

theorem wrong_fits_by_size_and_time : ¬ FitsWhatWasRead (fits { skip := .sameStamp }) := fun h =>
  absurd (agree_at (fun f => f memories ⟨21, .file, 5, 99⟩) h.only) (by decide +kernel)

theorem wrong_hidden_only_by_its_own_name :
    ¬ HasNoHiddenName (fun env p => p.getLast?.all (fun n => !env.hidden n)) := fun wrong =>
  absurd (agree_at (fun f => f toy [d, h, l, c]) wrong.only) (by decide +kernel)

theorem wrong_ignored_is_visible : ¬ IsVisible (visibleWith { countsIgnored := true }) := fun h =>
  absurd (agree_at (fun f => f toy [([d, e], c)] deep) h.only) (by decide +kernel)

theorem wrong_note_by_its_folder : ¬ IsAVisibleNote (fun env rs p => visible env rs p && p.any env.note) :=
  fun h => absurd (agree_at (fun f => f toy [] [a, x]) h.only) (by decide +kernel)

theorem wrong_only_notes_are_visible :
    ¬ ListsVisibleFiles (fun env rs t => (visibleFiles env rs t).filter (eligible env rs)) := fun h =>
  absurd (agree_at (fun f => f toy [] [([a], ⟨1, .file, 1, 2⟩), ([d, x], ⟨2, .file, 1, 2⟩)]) h.only)
    (by decide +kernel)

theorem wrong_vault_folder_is_not_above : ¬ ListsFoldersAbove (fun p => (folders p).drop 1) := fun h =>
  absurd (agree_at (fun f => f deep) h.only) (by decide +kernel)

theorem wrong_inside_one_level : ¬ IsStrictlyInside (fun folder p => p != [] && p.dropLast == folder) :=
  fun h => absurd (agree_at (fun f => f [d] deep) h.only) (by decide +kernel)

theorem wrong_ignore_file_only_at_the_top : ¬ IsAnIgnoreFile (fun env p => p == [env.ignoreName]) :=
  fun h => absurd (agree_at (fun f => f toy [d, e, l, gi]) h.only) (by decide +kernel)

theorem wrong_depth_of_the_last_file :
    ¬ IsTheGreatestDepth (fun t => (t.getLast?.map (·.1.length)).getD 0) := fun h =>
  absurd (agree_at (fun f => f tree) h.only) (by decide +kernel)

def nested : Table :=
  [([d, e, l, gi], ⟨24, .file, 1, 2⟩), ([d, gi], ⟨22, .file, 1, 2⟩), ([a], ⟨1, .file, 1, 2⟩),
    ([e, gi], ⟨23, .file, 1, 2⟩), ([gi], ⟨21, .file, 1, 2⟩)]

theorem wrong_ignore_files_as_listed :
    ¬ ListsIgnoreFilesFromTheTop (fun env t => t.filter (fun y => ignoreFile env y.1)) := fun h =>
  absurd (agree_at (fun f => f toy nested) h.only) (by decide +kernel)

theorem wrong_ignore_files_two_folders_down :
    ¬ ListsIgnoreFilesFromTheTop (fun env t => (ruleFiles env t).filter (fun y => decide (y.1.length < 4))) :=
  fun h => absurd (agree_at (fun f => f toy nested) h.only) (by decide +kernel)

theorem wrong_ignored_folder_counts : ¬ CountsOutsideIgnoredFolders (counts { ruleSkip := .nothing }) :=
  fun h => absurd (agree_at (fun f => f toy [([d], e)] [d, e, l, gi]) h.only) (by decide +kernel)

theorem wrong_rules_belong_to_the_file :
    ¬ AddsKnownRules (fun rs p n => rs ++ (n.map (fun y => (p, y))).toList) := fun h =>
  absurd (agree_at (fun f => f [([], a)] [d, e, gi] (some c)) h.only) (by decide +kernel)

theorem wrong_rules_replace_earlier_ones :
    ¬ AddsKnownRules (fun rs p n => if n.isSome then addRule [] p n else rs) := fun h =>
  absurd (agree_at (fun f => f [([], a)] [d, e, gi] (some c)) h.only) (by decide +kernel)

def nestedRules (y : Path × Meta) : Option Content :=
  if y.2.ino = 21 then some l else if y.2.ino = 24 then some a else if y.2.ino = 22 then none else some b

theorem wrong_rules_in_ignored_folders :
    ¬ ReadsRulesFromTheTop (rulesFrom { ruleSkip := .nothing }) := fun h =>
  absurd (agree_at (fun f => f toy nestedRules nested) h.only) (by decide +kernel)

theorem wrong_rules_from_two_files : ¬ ReadsRulesFromTheTop (fun env contentOf t =>
    (rulesFrom correct env contentOf t).take 2) := fun h =>
  absurd (agree_at (fun f => f toy (fun _ => some b) nested) h.only) (by decide +kernel)

theorem wrong_rules_lapse_when_evicted :
    ¬ KeepsLastKnownRules (ruleContent { rulesLastKnown := false }) := fun h =>
  absurd (agree_at (fun f => f toy memories [] ([d, gi], ⟨21, .file, 5, 11⟩)) h.only) (by decide +kernel)

theorem wrong_rules_lapse_when_unreadable : ¬ ReadsRulesFromMemory (fun env t mem unreadable =>
    rulesWith correct env (t.filter (fun y => !blocked unreadable y.1)) mem unreadable) := fun h =>
  absurd (agree_at (fun f => f toy nested memories [[gi]]) h.only) (by decide +kernel)

theorem wrong_ignore_file_by_this_link_only : ¬ HasALinkThatCounts (fun env t rs m =>
    (t.find? (fun y => y.2.ino == m.ino)).any (fun y => forRules correct env [y] rs m)) := fun h =>
  absurd (agree_at (fun f => f toy [([x], ⟨21, .file, 1, 2⟩), ([d, e, gi], ⟨21, .file, 1, 2⟩)] []
    ⟨21, .file, 1, 2⟩) h.only) (by decide +kernel)

theorem wrong_ignore_file_in_an_ignored_folder :
    ¬ HasALinkThatCounts (forRules { ruleSkip := .nothing }) := fun h =>
  absurd (agree_at (fun f => f toy nested [([], l)] ⟨24, .file, 1, 2⟩) h.only) (by decide +kernel)

theorem wrong_links_to_attachments :
    ¬ LinksToIndexedNotes (targetWith { keepsUnindexedTargets := true }) := fun h =>
  absurd (agree_at (fun f => f toy ⟨[[a], [d, x]], [[a]]⟩ [d, c] [x]) h.only) (by decide +kernel)

theorem wrong_links_among_notes_only : ¬ LinksToIndexedNotes (targetWith { among := .indexed }) :=
  fun h => absurd (agree_at (fun f => f toy ⟨[[ss], [lookalike]], [[ss]]⟩ [a] [lookalike]) h.only)
    (by decide +kernel)

def unlinked : FileRow := ⟨[d, c], some plain, true, []⟩

theorem wrong_linking_clears_the_stale_mark :
    ¬ ChangesOnlyTheLinks (fun env ts r => { linked correct env ts r with stale := false }) := fun h =>
  absurd (agree_at (fun f => f many ⟨[[d, a]], [[d, a]]⟩ unlinked) h.only) (by decide +kernel)

theorem wrong_linking_changes_a_field (f : FileRow → FileRow)
    (hf : f ∈ [({ · with path := [] }), ({ · with content := none }), ({ · with stale := false }),
      (fun r => { r with links := r.links.take 5 }),
      (fun r => { r with links := r.links.map (fun y => (y.1, none)) })]) :
    ¬ ChangesOnlyTheLinks (fun env ts r => f (linked correct env ts r)) := fun h =>
  (by decide +kernel : ∀ f ∈ _, f (linked correct many ⟨[[d, a]], [[d, a]]⟩ unlinked) ≠
    linked correct many ⟨[[d, a]], [[d, a]]⟩ unlinked) f hf
      (agree_at (fun g => g many ⟨[[d, a]], [[d, a]]⟩ unlinked) h.only)

theorem wrong_online_only_notes_are_current : ¬ ListsTheVaultFromScratch (fun env last disk =>
    (rebuild env last disk).map (fun r => { r with stale := false })) := fun h =>
  absurd (agree_at (fun f => f toy (fun _ => none) evictedA) h.only) (by decide +kernel)

theorem wrong_symlinks_are_notes : ¬ SetsTheSharedParts { indexesSymlinks := true } := fun h =>
  wrong_symlink_is_a_file h.1

theorem wrong_run_stops_after_two_steps :
    ¬ TakesEveryStep correct (fun env steps => run correct env (steps.take 2)) := fun h =>
  absurd (agree_at (fun f => f toy [scan readA 10, scan editedA 20, scan [] 30]) h.only) (by decide +kernel)

theorem wrong_run_starts_with_a_file : ¬ TakesEveryStep correct (fun env steps =>
    if steps.isEmpty then { Index.empty with table := stats readA } else run correct env steps) := fun h =>
  absurd (agree_at (fun f => f toy []) h.only) (by decide +kernel)

end AnthologyIndex.Examples
