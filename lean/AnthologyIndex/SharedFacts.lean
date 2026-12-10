import AnthologyIndex.Uniqueness

namespace AnthologyIndex

open AnthologyWatch (Path Meta Table find keys)

def ReadsRulesFromMemory (rules : Env → Table → Memory → List Path → Rules) : Prop :=
  ∀ read : RuleReader, ReadsRulesFromTheTop read →
    ∀ (env : Env) (t : Table) (mem : Memory) (unreadable : List Path)
      (contentOf : Path × Meta → Option Content),
      (∀ e ∈ t, contentOf e = (knownOf mem e.2.ino).map (·.content)) →
      rules env t mem unreadable = read env contentOf t

theorem rulesWith_reads_from_memory : ReadsRulesFromMemory (rulesWith correct) := by
  intro read same env t mem unreadable contentOf h
  rw [same.only]
  exact rulesFrom_congr (fun e he => (h e he).symm)

theorem ReadsRulesFromMemory.only {f : Env → Table → Memory → List Path → Rules}
    (h : ReadsRulesFromMemory f) : f = rulesWith correct :=
  funext (fun env => funext (fun t => funext (fun mem => funext (fun unreadable =>
    h _ rulesFrom_reads_from_the_top env t mem unreadable _ (fun _ _ => rfl)))))

def ChangesOnlyTheLinks (linked : Env → Targets → FileRow → FileRow) : Prop :=
  ∀ target, LinksToIndexedNotes target → ∀ (env : Env) (ts : Targets) (r : FileRow),
    { linked env ts r with links := r.links } = r ∧
    (linked env ts r).links.map (·.1) = parsedLinks env r.content ∧
    ∀ l t, (l, t) ∈ (linked env ts r).links → t = target env ts r.path l

theorem linked_changes_only_the_links : ChangesOnlyTheLinks (linked correct) := by
  refine fun target same env ts r => ⟨rfl, by simp [linked, Function.comp_def], fun l t h => ?_⟩
  obtain ⟨_, _, pair⟩ := List.mem_map.1 h
  cases pair
  rw [same.only]

theorem ChangesOnlyTheLinks.only {f : Env → Targets → FileRow → FileRow} (h : ChangesOnlyTheLinks f) :
    f = linked correct := by
  funext env ts r
  obtain ⟨rest_f, links_f, targets_f⟩ := h _ target_is_an_indexed_note env ts r
  obtain ⟨_, links_g, targets_g⟩ := linked_changes_only_the_links _ target_is_an_indexed_note env ts r
  have links := same_pairs (R := fun l t => t = targetWith correct env ts r.path l)
    (fun h h' => h.trans h'.symm) (links_f.trans links_g.symm) targets_f targets_g
  show f env ts r = { r with links := (linked correct env ts r).links }
  rw [← links]
  generalize f env ts r = shown at rest_f
  obtain ⟨_, _, _, _⟩ := r
  obtain ⟨_, _, _, _⟩ := shown
  simpa using rest_f

def ListsTheVaultFromScratch (rebuild : Rebuilder) : Prop :=
  ∀ read : RuleReader, ReadsRulesFromTheTop read →
    ∀ (env : Env) (last : Nat → Option Content) (d : Disk) (contentOf : Path × Meta → Option Content),
      (∀ p e, lookup d p = some e →
        contentOf (p, e.stat) = if env.onlineOnly e.stat then last e.stat.ino else some e.content) →
      let files := keys (files (stats d))
      let rules := read env contentOf (AnthologyIndex.files (stats d))
      let rows := rebuild env last d
      rows.map (·.path) = files.filter (eligible env rules) ∧
      ∀ r ∈ rows, ∃ e, lookup d r.path = some e ∧ r.content = contentOf (r.path, e.stat) ∧
        r.stale = env.onlineOnly e.stat ∧ r.links.map (·.1) = parsedLinks env r.content ∧
        ∀ l t, (l, t) ∈ r.links → ∀ q, t = some q ↔
          env.resolve (files.filter (visible env rules)) r.path l = some q ∧ q ∈ rows.map (·.path)

theorem mem_files_stats {d : Disk} {e : Path × Meta} (h : e ∈ files (stats d)) :
    ∃ x, lookup d e.1 = some x ∧ x.stat = e.2 := by
  have found := (mem_files h).1
  rwa [find_stats, Option.map_eq_some_iff] at found

theorem rebuild_lists_the_vault : ListsTheVaultFromScratch rebuild := by
  intro read same env last d contentOf given
  have agrees : ∀ e ∈ files (stats d), contentOf e =
      if env.onlineOnly e.2 then last e.2.ino else (lookup d e.1).map (·.content) := by
    rintro ⟨p, m⟩ he
    obtain ⟨x, found, rfl⟩ := mem_files_stats he
    rw [given p x found]
    simp [found]
  have rules := rulesFrom_congr (cfg := correct) (env := env) agrees
  rw [same.only]
  dsimp only
  rw [rules]
  unfold rebuild rebuildWith
  dsimp only
  have paths : ∀ (rs : Rules) (f : Path × Meta → FileRow), (∀ e, (f e).path = e.1) →
      (((files (stats d)).filter (fun e => eligible env rs e.1)).map f).map (·.path) =
        (keys (files (stats d))).filter (eligible env rs) := by
    intro rs f hf
    simp [keys, List.filter_map, Function.comp_def, hf]
  refine ⟨paths _ _ (fun _ => rfl), fun r hr => ?_⟩
  rw [paths _ _ (fun _ => rfl)]
  obtain ⟨⟨p, m⟩, listed, rfl⟩ := List.mem_map.1 hr
  have held := (List.mem_filter.1 listed).1
  obtain ⟨x, found, rfl⟩ := mem_files_stats held
  obtain ⟨_, links, targets⟩ := linked_changes_only_the_links _ target_is_an_indexed_note env
    ⟨visibleFilesWith correct env (rulesFrom correct env (fun e => if env.onlineOnly e.2 then
        last e.2.ino else (lookup d e.1).map (·.content)) (files (stats d))) (files (stats d)),
      keys ((files (stats d)).filter (fun e => eligible env (rulesFrom correct env (fun e =>
        if env.onlineOnly e.2 then last e.2.ino else (lookup d e.1).map (·.content))
        (files (stats d))) e.1))⟩
    ⟨p, if env.onlineOnly x.stat then last x.stat.ino else (lookup d p).map (·.content),
      env.onlineOnly x.stat, []⟩
  refine ⟨x, found, (agrees _ held).symm, rfl, links, fun l t ht q => ?_⟩
  rw [targets l t ht, target_is_an_indexed_note env _ p l q]
  simp [keys, List.filter_map, Function.comp_def, visibleFilesWith, visible, linked]

theorem rebuildWith_lists_the_vault : ListsTheVaultFromScratch (rebuildWith correct) :=
  rebuild_lists_the_vault

theorem same_rows {a b : List FileRow} (paths : a.map (·.path) = b.map (·.path))
    (one : ∀ r ∈ a, ∀ s ∈ b, r.path = s.path → r = s) : a = b := by
  induction a generalizing b with
  | nil => exact (List.map_eq_nil_iff.1 paths.symm).symm
  | cons r a ih =>
    cases b with
    | nil => cases paths
    | cons s b =>
      simp only [List.map_cons, List.cons.injEq] at paths
      rw [one r List.mem_cons_self s List.mem_cons_self paths.1, ih paths.2 (fun r hr s hs =>
        one r (List.mem_cons_of_mem _ hr) s (List.mem_cons_of_mem _ hs))]

theorem ListsTheVaultFromScratch.only {f : Rebuilder} (h : ListsTheVaultFromScratch f) :
    f = rebuild := by
  funext env last d
  let contentOf (e : Path × Meta) : Option Content :=
    if env.onlineOnly e.2 then last e.2.ino else (lookup d e.1).map (·.content)
  have given : ∀ p e, lookup d p = some e →
      contentOf (p, e.stat) = if env.onlineOnly e.stat then last e.stat.ino else some e.content :=
    fun p e found => by simp [contentOf, found]
  obtain ⟨paths_f, rows_f⟩ := h _ rulesFrom_reads_from_the_top env last d contentOf given
  obtain ⟨paths_g, rows_g⟩ := rebuild_lists_the_vault _ rulesFrom_reads_from_the_top env last d contentOf given
  have paths := paths_f.trans paths_g.symm
  refine same_rows paths (fun r hr s hs at_p => ?_)
  obtain ⟨x, found, content, stale, links, targets⟩ := rows_f r hr
  obtain ⟨y, found', content', stale', links', targets'⟩ := rows_g s hs
  obtain ⟨p, c, b, ls⟩ := r
  obtain ⟨p', c', b', ls'⟩ := s
  dsimp only at *
  subst at_p
  cases found.symm.trans found'
  subst content content' stale stale'
  rw [paths] at targets
  congr 1
  exact same_pairs (R := fun l t => ∀ q, t = some q ↔
      env.resolve ((keys (files (stats d))).filter (visible env (rulesFrom correct env contentOf
        (files (stats d))))) p l = some q ∧ q ∈ (rebuild env last d).map FileRow.path)
    (fun hx hy => same_option hx hy) (links.trans links'.symm) targets targets'

def SetsTheSharedParts (cfg : Config) : Prop :=
  IsARegularFile (isFile cfg) ∧ KeepsRegularFiles (filesWith cfg) ∧
  NamesWhatWasReported (namesWith cfg) ∧ FitsWhatWasRead (fits cfg) ∧ IsVisible (visibleWith cfg) ∧
  ListsVisibleFiles (visibleFilesWith cfg) ∧ CountsOutsideIgnoredFolders (counts cfg) ∧
  ReadsRulesFromTheTop (rulesFrom cfg) ∧ KeepsLastKnownRules (ruleContent cfg) ∧
  ReadsRulesFromMemory (rulesWith cfg) ∧ HasALinkThatCounts (forRules cfg) ∧
  LinksToIndexedNotes (targetWith cfg) ∧ ChangesOnlyTheLinks (linked cfg) ∧
  ReportsAgendaWrites (writeBackWith cfg) ∧ ListsTheVaultFromScratch (rebuildWith cfg)

theorem correct_sets_the_shared_parts : SetsTheSharedParts correct :=
  ⟨isFile_is_a_regular_file, filesWith_keeps_regular_files, names_what_was_reported,
    fits_what_was_read, visibleWith_is_visible, visibleFiles_lists_visible_files,
    counts_outside_ignored_folders, rulesFrom_reads_from_the_top, ruleContent_keeps_last_known_rules,
    rulesWith_reads_from_memory, forRules_has_a_link_that_counts, target_is_an_indexed_note,
    linked_changes_only_the_links, writeBack_reports_agenda_writes, rebuildWith_lists_the_vault⟩

end AnthologyIndex
