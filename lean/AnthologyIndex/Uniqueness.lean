import AnthologyIndex.Facts

namespace AnthologyIndex

open AnthologyWatch (Path Meta Table find keys inoAt wanted dedup strictUnder preSubject postSubject)

theorem same_answer {b c : Bool} {P : Prop} (hb : b = true ↔ P) (hc : c = true ↔ P) : b = c :=
  Bool.eq_iff_iff.2 (hb.trans hc.symm)

theorem same_option {α : Type} {a b : Option α} {P : α → Prop} (ha : ∀ x, a = some x ↔ P x)
    (hb : ∀ x, b = some x ↔ P x) : a = b :=
  Option.ext (fun x => (ha x).trans (hb x).symm)

theorem snoc_induction {α : Type} {P : List α → Prop} (empty : P [])
    (snoc : ∀ l x, P l → P (l ++ [x])) (l : List α) : P l := by
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact empty
  | cons x l ih => rw [List.reverse_cons]; exact snoc _ _ ih

theorem split_at_first {α κ : Type} (key : α → κ) (k : κ) (l : List α) : (∀ x ∈ l, key x ≠ k) ∨
    ∃ earlier x later, l = earlier ++ x :: later ∧ key x = k ∧ ∀ y ∈ earlier, key y ≠ k := by
  induction l with
  | nil => exact .inl (by simp)
  | cons x l ih =>
    by_cases here : key x = k
    · exact .inr ⟨[], x, l, rfl, here, by simp⟩
    · rcases ih with missing | ⟨earlier, y, later, rfl, same, missing⟩
      · exact .inl (by simpa using ⟨here, missing⟩)
      · exact .inr ⟨x :: earlier, y, later, rfl, same, by simpa using ⟨here, missing⟩⟩

theorem FindsTheFirst.only {α β κ : Type} {key : α → κ} {value : α → β} {f g : List α → κ → Option β}
    (hf : FindsTheFirst key value f) (hg : FindsTheFirst key value g) : f = g := by
  funext l k
  rcases split_at_first key k l with missing | ⟨earlier, x, later, rfl, rfl, missing⟩
  · rw [hf.1 l k missing, hg.1 l k missing]
  · rw [hf.2 _ _ _ missing, hg.2 _ _ _ missing]

theorem ListsEach.only {α β : Type} {what : α → β} {f g : List α → List β} (hf : ListsEach what f)
    (hg : ListsEach what g) : f = g := by
  funext l
  induction l with
  | nil => rw [hf.1, hg.1]
  | cons x l ih => rw [hf.2, hg.2, ih]

theorem ReadsOnlyTheRows.only {β : Type} {how : (List FileRow → β) → Prop} {f g : Index → β}
    (one : ∀ {r s : List FileRow → β}, how r → how s → r = s) (hf : ReadsOnlyTheRows how f)
    (hg : ReadsOnlyTheRows how g) : f = g :=
  funext (fun i => congrFun (one (hf i) (hg i)) i.rows)

theorem FoldsEachName.only {f : Env → Path → Path} (h : FoldsEachName f) : f = Env.foldPath :=
  funext (fun env => (h env).only (foldPath_folds_each_name env))

theorem KeepsTheParsedTasks.only {f : Env → Path → Option Content → List Task}
    (h : KeepsTheParsedTasks f) : f = tasksOf := by
  funext env p c
  cases c with
  | none => exact (h env p).1
  | some c =>
    obtain ⟨len_f, each_f⟩ := (h env p).2 c
    have len_g := ((tasks_are_the_parsed_tasks env p).2 c).1
    refine List.ext_getElem? (fun n => ?_)
    cases at_n : (env.parse c).tasks[n]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at at_n
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    | some t =>
      obtain ⟨shown, at_f, path, offset, rest⟩ := each_f n t at_n
      have at_g : (tasksOf env p (some c))[n]? = some { t with loc := ⟨env.pathId p, t.loc.offset⟩ } := by
        simp [tasksOf, at_n]
      rw [at_f, at_g, ← path, ← offset]
      exact congrArg (fun x : Task => some { x with loc := shown.loc }) rest

theorem KeepsTheParsedLinks.only {f : Env → Option Content → List Link} (h : KeepsTheParsedLinks f) :
    f = parsedLinks := by
  funext env c
  cases c with
  | none => exact (h env).1
  | some c => exact (h env).2 c

theorem ReadsTheRow.only {β : Type} {absent : β} {present : FileRow → β} {f g : Index → Path → β}
    (hf : ReadsTheRow absent present f) (hg : ReadsTheRow absent present g) : f = g := by
  funext i p
  cases h : i.rowAt p with
  | none => rw [(hf i p).1 h, (hg i p).1 h]
  | some r => rw [(hf i p).2 r h, (hg i p).2 r h]

theorem ShowsTheContentOfARow.only {f : Index → Path → Content → Option Content}
    (h : ShowsTheContentOfARow f) : f = shownAs :=
  funext (fun i => funext (fun p => funext (fun c =>
    congrFun (congrFun ((h c).only (shownAs_reads_the_row c)) i) p)))

theorem ShowsTheTasksOfARow.only {f : Env → Index → Path → List Task} (h : ShowsTheTasksOfARow f) :
    f = Index.tasksAt :=
  funext (fun env => (h env).only (tasksAt_reads_the_row env))

theorem ListsTheTasksOfEveryRow.only {f : Env → Index → List Task} (h : ListsTheTasksOfEveryRow f) :
    f = Index.tasks := by
  funext env i
  have all : ∀ rows, f env { i with rows } = Index.tasks env { i with rows } := by
    intro rows
    induction rows with
    | nil => exact (h env i).1
    | cons r rest ih =>
      exact ((h env i).2 r rest).trans ((congrArg _ ih).trans
        ((tasks_lists_the_tasks_of_every_row env i).2 r rest).symm)
  exact all i.rows

theorem IsWhatTheWriteLeft.only {f : Written → Content} (h : IsWhatTheWriteLeft f) :
    f = Written.content := by
  funext ⟨p, what, since⟩
  cases what with
  | saved c => exact (h p since c).1
  | edited id base c edit => exact (h p since c).2.1 id base edit
  | stopped id base => exact (h p since base).2.2 id

theorem ReportsAgendaWrites.only {f : Msg → Option WriteBack} (h : ReportsAgendaWrites f) :
    f = writeBackWith correct :=
  funext (fun msg => same_option (h msg) (writeBack_reports_agenda_writes msg))

theorem TellsTheAgenda.only {f : Env → Change → AnthologyAgenda.Op} (h : TellsTheAgenda f) :
    f = Change.op := by
  funext env c
  cases c with
  | external p ts => exact ((h env _ ts 0).1 _).2 ⟨p, rfl, rfl⟩
  | ours p ts id e => exact ((h env _ ts id).2.1 _ e).2 ⟨p, rfl, rfl⟩
  | failed p id => exact (h env _ [] id).2.2.2 ⟨p, rfl⟩

theorem ReportsDifferentContent.only {f : Env → Path → Option Content → Option Content → List Change}
    (h : ReportsDifferentContent f) : f = outside := by
  funext env p old new
  by_cases same : old = new
  · rw [(h env p old new).1 same, (outside_reports_different_content env p old new).1 same]
  · rw [(h env p old new).2 same, (outside_reports_different_content env p old new).2 same]

theorem BlocksBelow.only {f : List Path → Path → Bool} (h : BlocksBelow f) : f = blocked :=
  funext (fun u => funext (fun p => same_answer (h u p) (blocked_below u p)))

theorem HoldsAFile.only {which : Env → Meta → Prop} {f g : Env → Table → Nat → Bool}
    (hf : HoldsAFile which f) (hg : HoldsAFile which g) : f = g :=
  funext (fun env => funext (fun t => funext (fun ino => same_answer (hf env t ino) (hg env t ino))))

theorem ReadsTheInode.only {f : Table → Path → Option Nat} (h : ReadsTheInode f) : f = inoAt :=
  funext (fun t => funext (fun p => same_option (h t p) (inoAt_reads_the_inode t p)))

theorem KeepsLastCopies.only {f : List Path → List Path} (h : KeepsLastCopies f) : f = dedup := by
  funext l
  induction l with
  | nil => exact h.1
  | cons p l ih =>
    by_cases again : p ∈ l
    · rw [(h.2 p l).1 again, (dedup_keeps_last_copies.2 p l).1 again, ih]
    · rw [(h.2 p l).2 again, (dedup_keeps_last_copies.2 p l).2 again, ih]

theorem IsInsideNameZero.only {f : Path → Bool} (h : IsInsideNameZero f) : f = AnthologyWatch.ignored :=
  funext (fun p => same_answer (h p) (ignored_is_inside_name_zero p))

theorem IsOutsideGit.only {f : Path → Bool} (h : IsOutsideGit f) : f = wanted :=
  funext (fun p => same_answer (h p) (wanted_is_outside_git p))

theorem IsARegularFile.only {f : Meta → Bool} (h : IsARegularFile f) : f = isFile correct :=
  funext (fun m => same_answer (h m) (isFile_is_a_regular_file m))

theorem sublists_of_nodup {α : Type} {l : List α} (once : l.Nodup) : ∀ {a b : List α}, a.Sublist l →
    b.Sublist l → (∀ x, x ∈ a ↔ x ∈ b) → a = b := by
  induction l with
  | nil =>
    intro a b ha hb _
    rw [List.sublist_nil.1 ha, List.sublist_nil.1 hb]
  | cons x l ih =>
    obtain ⟨new, once⟩ := List.nodup_cons.1 once
    intro a b ha hb same
    cases ha with
    | cons _ ha =>
      cases hb with
      | cons _ hb => exact ih once ha hb same
      | cons_cons _ hb => exact absurd (ha.subset ((same x).2 List.mem_cons_self)) new
    | cons_cons _ ha =>
      cases hb with
      | cons _ hb => exact absurd (hb.subset ((same x).1 List.mem_cons_self)) new
      | cons_cons _ hb =>
        refine congrArg _ (ih once ha hb (fun y => ?_))
        have := same y
        simp only [List.mem_cons] at this
        by_cases hy : y = x
        · subst hy
          exact ⟨fun h => absurd (ha.subset h) new, fun h => absurd (hb.subset h) new⟩
        · simpa [hy] using this

theorem same_pairs {α β : Type} {R : α → β → Prop} (one : ∀ {x y z}, R x y → R x z → y = z)
    {a b : List (α × β)} (same : a.map (·.1) = b.map (·.1)) (ha : ∀ x y, (x, y) ∈ a → R x y)
    (hb : ∀ x y, (x, y) ∈ b → R x y) : a = b := by
  induction a generalizing b with
  | nil => exact (List.map_eq_nil_iff.1 same.symm).symm
  | cons e a ih =>
    cases b with
    | nil => cases same
    | cons f b =>
      obtain ⟨x, y⟩ := e
      obtain ⟨x', z⟩ := f
      simp only [List.map_cons, List.cons.injEq] at same
      obtain ⟨rfl, same⟩ := same
      rw [one (ha x y List.mem_cons_self) (hb x z List.mem_cons_self),
        ih same (fun _ _ h => ha _ _ (List.mem_cons_of_mem _ h))
          (fun _ _ h => hb _ _ (List.mem_cons_of_mem _ h))]

theorem KeepsRegularFiles.only {f : Table → Table} (h : KeepsRegularFiles f) : f = files := by
  funext t
  obtain ⟨sub_f, mem_f⟩ := h t
  obtain ⟨sub_g, mem_g⟩ := files_keeps_regular_files t
  refine same_pairs (R := fun p m => find t p = some m) (fun h h' => Option.some.inj (h.symm.trans h'))
    (sublists_of_nodup (AnthologyWatch.nodup_dedup _) sub_f sub_g (fun p => ?_))
    (fun p m held => ((mem_f p m).1 held).1) (fun p m held => ((mem_g p m).1 held).1)
  show p ∈ keys (f t) ↔ p ∈ keys (files t)
  simp only [AnthologyWatch.mem_keys, mem_f, mem_g]

theorem NamesOldAndNew.only {f g : AnthologyWatch.Event → Option Path} (h : NamesOldAndNew f g) :
    f = preSubject ∧ g = postSubject :=
  ⟨funext (fun ev => same_option (fun p => (h ev p).1) (fun p => (subjects_name_old_and_new ev p).1)),
    funext (fun ev => same_option (fun p => (h ev p).2) (fun p => (subjects_name_old_and_new ev p).2))⟩

theorem IsAboutThePath.only {f : Report → Path → Bool} (h : IsAboutThePath f) : f = about :=
  funext (fun r => funext (fun p => same_answer (h r p) (about_is_about_the_path r p)))

theorem IsUnderAnySpelling.only {f : Env → Path → Path → Bool} (h : IsUnderAnySpelling f) : f = under :=
  funext (fun env => funext (fun root => funext (fun p =>
    same_answer (h env root p) (under_is_under_any_spelling env root p))))

theorem NamesWhatWasReported.only {f : Env → Msg → Path → Bool} (h : NamesWhatWasReported f) :
    f = namesWith correct := by
  funext env msg p
  have hf := h env p
  have hg := names_what_was_reported env p
  cases msg with
  | startup t u => rw [(hf [] [] u).1 t, (hg [] [] u).1 t]
  | batch rs rescanned u => exact same_answer (hf rs rescanned u).2.1 (hg rs rescanned u).2.1
  | own rs w => exact same_answer ((hf rs [] []).2.2.1 w) ((hg rs [] []).2.2.1 w)
  | tick => rw [(hf [] [] []).2.2.2.1, (hg [] [] []).2.2.2.1]
  | rootLost => rw [(hf [] [] []).2.2.2.2, (hg [] [] []).2.2.2.2]

theorem DoubtsUnlessReadLater.only {f : Env → Known → Bool} (h : DoubtsUnlessReadLater f) : f = racy := by
  funext env k
  have := (h env k).trans (racy_doubts_unless_read_later env k).symm
  cases hf : f env k <;> cases hg : racy env k <;> simp_all

theorem FitsWhatWasRead.only {f : Memory → Meta → Bool} (h : FitsWhatWasRead f) : f = fits correct :=
  funext (fun mem => funext (fun m => same_answer (h mem m) (fits_what_was_read mem m)))

theorem HasNoHiddenName.only {f : Env → Path → Bool} (h : HasNoHiddenName f) : f = inTheOpen :=
  funext (fun env => funext (fun p => same_answer (h env p) (inTheOpen_has_no_hidden_name env p)))

theorem IsVisible.only {f : Env → Rules → Path → Bool} (h : IsVisible f) : f = visible :=
  funext (fun env => funext (fun rs => funext (fun p =>
    same_answer (h env rs p) (visible_is_visible env rs p))))

theorem IsAVisibleNote.only {f : Env → Rules → Path → Bool} (h : IsAVisibleNote f) : f = eligible :=
  funext (fun env => funext (fun rs => funext (fun p =>
    same_answer (h env rs p) (eligible_is_a_visible_note env rs p))))

theorem ListsVisibleFiles.only {f : Env → Rules → Table → List Path} (h : ListsVisibleFiles f) :
    f = visibleFilesWith correct := by
  funext env rs t
  obtain ⟨empty_f, cons_f⟩ := h env rs
  obtain ⟨empty_g, cons_g⟩ := visibleFiles_lists_visible_files env rs
  induction t with
  | nil => rw [empty_f, empty_g]
  | cons e t ih =>
    cases shown : visible env rs e.1 with
    | true => rw [(cons_f e.1 e.2 t).1 shown, (cons_g e.1 e.2 t).1 shown, ih]
    | false => rw [(cons_f e.1 e.2 t).2 shown, (cons_g e.1 e.2 t).2 shown, ih]

theorem ListsFoldersAbove.only {f : Path → List Path} (h : ListsFoldersAbove f) : f = folders := by
  funext p
  induction p using snoc_induction with
  | empty => exact h.1
  | snoc p n ih => rw [h.2, folders_lists_folders_above.2, ih]

theorem IsStrictlyInside.only {f : Path → Path → Bool} (h : IsStrictlyInside f) : f = strictUnder :=
  funext (fun a => funext (fun p => same_answer (h a p) (strictUnder_is_strictly_inside a p)))

theorem IsAnIgnoreFile.only {f : Env → Path → Bool} (h : IsAnIgnoreFile f) : f = ignoreFile :=
  funext (fun env => funext (fun p => same_answer (h env p) (ignoreFile_is_an_ignore_file env p)))

theorem IsTheGreatestDepth.only {f : Table → Nat} (h : IsTheGreatestDepth f) : f = deepest := by
  funext t
  cases t with
  | nil => exact h.1
  | cons e t =>
    obtain ⟨low_f, x, hx, at_f⟩ := h.2 e t
    obtain ⟨low_g, y, hy, at_g⟩ := deepest_is_the_greatest_depth.2 e t
    have := low_f y hy
    have := low_g x hx
    omega

theorem sorted_by_depth : ∀ {a b : Table}, a.Pairwise (fun e f => e.1.length ≤ f.1.length) →
    b.Pairwise (fun e f => e.1.length ≤ f.1.length) →
    (∀ depth, a.filter (fun e => e.1.length == depth) = b.filter (fun e => e.1.length == depth)) → a = b
  | [], [], _, _, _ => rfl
  | [], e :: b, _, _, same => by simpa using same e.1.length
  | e :: a, [], _, _, same => by simpa using same e.1.length
  | e :: a, f :: b, ha, hb, same => by
    have low {x y : Path × Meta} {l m : Table} (hm : (y :: m).Pairwise (fun e f => e.1.length ≤ f.1.length))
        (same : (x :: l).filter (fun e => e.1.length == x.1.length) =
          (y :: m).filter (fun e => e.1.length == x.1.length)) : y.1.length ≤ x.1.length := by
      have held : x ∈ (y :: m).filter (fun e => e.1.length == x.1.length) := same ▸ by simp
      rcases List.mem_cons.1 (List.mem_filter.1 held).1 with rfl | held
      · exact Nat.le_refl _
      · exact (List.pairwise_cons.1 hm).1 x held
    have level : e.1.length = f.1.length :=
      Nat.le_antisymm (low ha (same f.1.length).symm) (low hb (same e.1.length))
    have first : e = f := by
      have := same e.1.length
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, level] at this
      exact (List.cons.inj this).1
    subst first
    refine congrArg _ (sorted_by_depth (List.pairwise_cons.1 ha).2 (List.pairwise_cons.1 hb).2
      (fun depth => ?_))
    have := same depth
    simp only [List.filter_cons] at this
    split at this
    · exact (List.cons.inj this).2
    · exact this

theorem ListsIgnoreFilesFromTheTop.only {f : Env → Table → Table} (h : ListsIgnoreFilesFromTheTop f) :
    f = ruleFiles :=
  funext (fun env => funext (fun t => sorted_by_depth (h env t).1 (ruleFiles_from_the_top env t).1
    (fun depth => ((h env t).2 depth).trans ((ruleFiles_from_the_top env t).2 depth).symm)))

theorem folder_of (p : Path) : IsFolderOf p.dropLast p := ⟨List.dropLast_prefix p, List.length_dropLast⟩

theorem CountsOutsideIgnoredFolders.only {f : Env → Rules → Path → Bool}
    (h : CountsOutsideIgnoredFolders f) : f = counts correct :=
  funext (fun env => funext (fun rs => funext (fun p => same_answer (h env rs _ p (folder_of p))
    (counts_outside_ignored_folders env rs _ p (folder_of p)))))

theorem AddsKnownRules.only {f : Rules → Path → Option Content → Rules} (h : AddsKnownRules f) :
    f = addRule := by
  funext rs p c
  have hf := h rs _ p (folder_of p)
  have hg := addRule_adds_known_rules rs _ p (folder_of p)
  cases c with
  | none => rw [hf.1, hg.1]
  | some c => rw [hf.2, hg.2]

theorem ReadsRulesFromTheTop.only {f : Env → (Path × Meta → Option Content) → Table → Rules}
    (h : ReadsRulesFromTheTop f) : f = rulesFrom correct := by
  funext env contentOf t
  obtain ⟨a, rules_a, len_a, each_a⟩ := h env contentOf t
  obtain ⟨b, rules_b, len_b, each_b⟩ := rulesFrom_reads_from_the_top env contentOf t
  have same (n : Nat) : a.take n = b.take n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.take_add_one, List.take_add_one, ih]
      congr 2
      cases at_n : (ruleFiles env t)[n]? with
      | none =>
        rw [List.getElem?_eq_none_iff] at at_n
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      | some e =>
        obtain ⟨p, m⟩ := e
        have listed : (p, m) ∈ (ruleFiles env t).filter (fun e => e.1.length == p.length) :=
          List.mem_filter.2 ⟨List.mem_of_getElem? at_n, by simp⟩
        rw [(ruleFiles_from_the_top env t).2] at listed
        obtain ⟨folder, rfl, _⟩ := (ignoreFile_is_an_ignore_file env p).1 (List.mem_filter.1 listed).2
        have hf := each_a n folder m at_n
        have hg := each_b n folder m at_n
        rw [ih] at hf
        cases counted : env.ignoredFolder (b.take n).flatten folder with
        | true => rw [hf.1 counted, hg.1 counted]
        | false => rw [hf.2 counted, hg.2 counted]
  have := same (ruleFiles env t).length
  rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at this
  rw [rules_a, rules_b, this]

theorem KeepsLastKnownRules.only {f : Env → Memory → List Path → Path × Meta → Option Content}
    (h : KeepsLastKnownRules f) : f = ruleContent correct := by
  funext env mem unreadable ⟨p, m⟩
  have hf := h env mem unreadable p m
  have hg := ruleContent_keeps_last_known_rules env mem unreadable p m
  cases known : knownOf mem m.ino with
  | none => rw [hf.1 known, hg.1 known]
  | some k => rw [hf.2 k known, hg.2 k known]

theorem HasALinkThatCounts.only {f : Env → Table → Rules → Meta → Bool} (h : HasALinkThatCounts f) :
    f = forRules correct :=
  funext (fun env => funext (fun t => funext (fun rs => funext (fun m =>
    same_answer (h env t rs m) (forRules_has_a_link_that_counts env t rs m)))))

theorem LinksToIndexedNotes.only {f : Env → Targets → Path → Link → Option Path}
    (h : LinksToIndexedNotes f) : f = targetWith correct :=
  funext (fun env => funext (fun ts => funext (fun src => funext (fun l =>
    same_option (h env ts src l) (target_is_an_indexed_note env ts src l)))))

theorem TakesEveryStep.only {cfg : Config} {f : Env → List Step → Index} (h : TakesEveryStep cfg f) :
    f = run cfg := by
  funext env steps
  induction steps using snoc_induction with
  | empty => exact (h env).1
  | snoc steps s ih => rw [(h env).2, (run_takes_every_step cfg env).2, ih]

end AnthologyIndex
