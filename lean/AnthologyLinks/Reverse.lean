import AnthologyLinks.Plan

namespace AnthologyLinks

inductive Returnable (v : Volume) (c : Change) (src : Path) (d : Dest) : Prop
  | file (dst : Path) (hr : resolve v c.before src d.raw = some dst)
      (hc : canonical src (here dst) d = true)
  | nowhere (hl : locate src d.raw = none)
  | kept (hm : c.move src = src) (hb : resolve v c.before src d.raw = none)
      (ha : resolve v c.after src d.raw = none)
  | carried (l : Location) (hm : c.move src ≠ src) (hb : resolve v c.before src d.raw = none)
      (hl : locate src d.raw = some l) (hc : canonical src l d = true)
      (ha : l.above = 0 → ∀ q ∈ c.after, v.key q ≠ v.key (carry v c l).path)
      (hback : carry v c.reverse (carry v c l) = l)

theorem rewrite_canonical {v : Volume} {c : Change} {src : Path} {d : Dest} {was now : Location}
    {still : Bool} (h : Aim v c src d.raw was now still) (hc : canonical src was d = true) :
    rewriteDest v c src d = written (c.move src) now d := by
  simp [rewrite_of_aim h, revise, hc]

theorem written_twice {src src' : Path} {was now : Location} {d : Dest}
    (hc : canonical src was d = true)
    (hf : closeFragment (splitFragment d.raw).2 = (splitFragment d.raw).2) :
    written src was (written src' now d) = d := by
  have he := canonical_iff.1 hc
  rw [written, split_of_written, hf, hf]
  exact he.symm

theorem closed_of_settled {src : Path} {l : Location} {d : Dest} (h : written src l d = d) :
    closeFragment (splitFragment d.raw).2 = (splitFragment d.raw).2 := by
  have := congrArg Prod.snd (split_of_written src l d)
  rw [h] at this
  exact this.symm

theorem closed_of {v : Volume} {c : Change} {src src' : Path} {was now : Location} {d : Dest}
    (hc : canonical src was d = true) (hw : rewriteDest v c src d = written src' now d)
    (h : destOk d = true ∨ rewriteDest v c src d = d) :
    closeFragment (splitFragment d.raw).2 = (splitFragment d.raw).2 := by
  rcases h with h | h
  · exact destOk_close h (by rw [canonical_iff.1 hc])
  · exact closed_of_settled (hw.symm.trans h)

theorem rewrite_returns {v : Volume} {c : Change} {src : Path} {d : Dest} (ok : RenameOk v c)
    (hs : src ∈ c.before) (hr : Returnable v c src d)
    (hd : destOk d = true ∨ rewriteDest v c src d = d) :
    rewriteDest v c.reverse (c.move src) (rewriteDest v c src d) = d := by
  cases hr with
  | nowhere hl =>
    rw [rewrite_unlocated hl]
    exact rewrite_unlocated (locate_none_congr hl _)
  | kept hm hb ha =>
    have h1 : rewriteDest v c src d = d := leaves_vacant_links v c src d hm (by simp [followed, hb])
    have h2 : c.reverse.move src = src := by
      have := ok.reverse_move hs
      rwa [hm] at this
    have h3 : resolve v c.reverse.before src d.raw = none := ha
    rw [h1, hm]
    exact leaves_vacant_links v c.reverse src d h2 (by simp [followed, h3])
  | file dst hr hc =>
    obtain ⟨w, _, hp⟩ := resolve_eq_some.1 hr
    have hdst : dst ∈ c.before := pick_mem hp
    have h1 := rewrite_canonical (Aim.file dst _ hr (ok.follow_eq hdst)) hc
    have hf := closed_of hc h1 hd
    have h2 : resolve v c.reverse.before (c.move src)
        (written (c.move src) (here (c.move dst)) d).raw = some (c.move dst) :=
      resolve_written (ok.afterPaths _ (ok.move_mem hdst)) (ok.move_mem hdst)
    rw [h1, rewrite_canonical (Aim.file _ _ h2 (ok.reverse_follow hdst)) (canonical_written _ _ d),
      ok.reverse_move hs]
    exact written_twice hc hf
  | carried l hm hb hl hc ha hback =>
    have h1 := rewrite_canonical (Aim.location l hm ((vacant_of_unresolved hb).trans hl)) hc
    have hf := closed_of hc h1 hd
    have hlo : locationOk (carry v c l) = true :=
      carry_ok (fun g hg => (ok.folderPaths g hg).2) (locate_ok (ok.beforePaths src hs) hl)
    have h2 : locate (c.move src) (written (c.move src) (carry v c l) d).raw = some (carry v c l) :=
      locate_written hlo
    have h3 : resolve v c.reverse.before (c.move src)
        (written (c.move src) (carry v c l) d).raw = none := by
      by_cases h0 : l.above = 0
      · have h0' : (carry v c l).above = 0 := (carry_above_eq v c l).trans h0
        exact (resolve_none_iff (h2.trans (congrArg some (eq_here h0')))).2 (ha h0)
      · exact resolve_above h2 (by rwa [carry_above_eq])
    have h4 : c.reverse.move (c.move src) ≠ c.move src := by
      rw [ok.reverse_move hs]
      exact Ne.symm hm
    rw [h1, rewrite_canonical (Aim.location _ h4 ((vacant_of_unresolved h3).trans h2))
      (canonical_written _ _ d), ok.reverse_move hs, hback]
    exact written_twice hc hf

theorem rebuild_settled {scan : Scan} {v : Volume} {c : Change} {n : Note}
    (hs : spansOk n.text 0 (linksOf scan n.text) = true) (h : EveryLinkSettled scan v c n) :
    newText scan v c n = n.text := by
  have : newDests scan v c n = (linksOf scan n.text).map (fun s => (s, destAt n.text s)) :=
    List.map_congr_left fun s hm => by rw [h s hm]
  rw [newText, this, rebuild_self hs, List.drop_zero]

theorem reverse_plan {scan : Scan} {v : Volume} {c : Change} {n : Note} (ok : RenameOk v c)
    (hn : n.path ∈ c.before) (hi : n.indexed ≠ none)
    (hr : ∀ s ∈ linksOf scan n.text, Returnable v c n.path (destAt n.text s))
    (hk : isSkip (plan scan v c n) = false) :
    plan scan v c.reverse (renamed plan scan v c n) = .unchanged ∧
        (renamed plan scan v c n).text = n.text ∨
      plan scan v c.reverse (renamed plan scan v c n) = .rewritten n.text := by
  have hsc := ok.scope (n := n) hn hi
  rw [renamed_eq]
  cases h : plan scan v c n with
  | skipped why => simp [h, isSkip] at hk
  | unchanged =>
    have hset := ((outcome_justified scan v c n).1.1 h).resolve_left (fun hn => hn hsc)
    rw [renamedNote_other (by simp [h])]
    refine Or.inl ⟨(outcome_justified scan v c.reverse _).1.2 (Or.inr fun s hs => ?_), rfl⟩
    have := rewrite_returns ok hn (hr s hs) (Or.inr (hset s hs))
    rwa [hset s hs] at this
  | rewritten text =>
    obtain ⟨ht, hrb⟩ := rewritten_reads_back h
    obtain ⟨b1, b2, b3, b4⟩ := hrb
    rw [← ht] at b2 b3 b4
    have hsc' := ok.reverse_scope (scan := scan) hn hi
    rw [renamedNote_rewritten h] at hsc' ⊢
    generalize hn1 : ({ n with path := c.move n.path, text := text, indexed := some text } : Note) =
      n1 at hsc'
    have e1 : n1.text = text := by rw [← hn1]
    have e2 : n1.path = c.move n.path := by rw [← hn1]
    have e3 : n1.indexed = some n1.text := by rw [← hn1]
    have e4 : n1.onlineOnly = false := by
      rw [← hn1]
      exact (plan_rewritten h).2.2.1
    have hd : (linksOf scan n1.text).map (fun s => rewriteDest v c.reverse n1.path
        (destAt n1.text s)) = (linksOf scan n.text).map (destAt n.text) := by
      have := congrArg (List.map (rewriteDest v c.reverse n1.path)) b4
      rw [List.map_map, List.map_map] at this
      rw [e1]
      refine this.trans (List.map_congr_left fun s hs => ?_)
      simp only [Function.comp_apply, e2]
      exact rewrite_returns ok hn (hr s hs) (Or.inl (spansOk_destOk b1 s hs))
    have hnew : newText scan v c.reverse n1 = n.text := by
      have hself := rebuild_self b1
      rw [List.drop_zero, rebuild_eq_weave] at hself
      rw [newText, rebuild_eq_weave, newDests_spans, e1, b3]
      have hr1 : (newDests scan v c.reverse n1).map (fun e => e.2.render) =
          (linksOf scan n.text).map (fun s => (destAt n.text s).render) := by
        have := congrArg (List.map Dest.render) ((newDests_dests scan v c.reverse n1).trans hd)
        simpa only [List.map_map, Function.comp_def] using this
      rw [hr1]
      simpa only [List.map_map, Function.comp_def, List.map_id'] using hself
    by_cases hset : EveryLinkSettled scan v c.reverse n1
    · refine Or.inl ⟨(outcome_justified scan v c.reverse n1).1.2 (Or.inr hset), ?_⟩
      rw [← hnew, rebuild_settled (e1 ▸ b2) hset]
    · have hrb : LinksReadBack scan v c.reverse n1 := by
        refine ⟨e1 ▸ b2, ?_⟩
        rw [hnew, hd]
        exact ⟨b1, by rw [e1, b3], rfl⟩
      refine Or.inr ?_
      rw [plan_eq]
      simp [hsc', hset, e3, e4, hrb, hnew]

theorem restores_bytes {scan : Scan} {v : Volume} {c : Change} {n : Note} (ok : RenameOk v c)
    (hn : n.path ∈ c.before)
    (hr : ∀ s ∈ linksOf scan n.text, Returnable v c n.path (destAt n.text s))
    (hk : isSkip (plan scan v c n) = false) :
    isSkip (plan scan v c.reverse (renamed plan scan v c n)) = false ∧
      (thereAndBack plan scan v c n).path = n.path ∧
      (thereAndBack plan scan v c n).text = n.text := by
  by_cases hi : n.indexed = none
  · obtain ⟨_, h1, h2⟩ := unindexed_round_trip (scan := scan) (v := v) (c := c) hi
    exact ⟨h1 ▸ rfl, round_trip_path ok hn, h2⟩
  · rcases reverse_plan ok hn hi hr hk with ⟨h, h'⟩ | h
    · refine ⟨h ▸ rfl, round_trip_path ok hn, ?_⟩
      rw [thereAndBack, renamed, h]
      exact h'
    · refine ⟨h ▸ rfl, round_trip_path ok hn, ?_⟩
      rw [thereAndBack, renamed, h]
      rfl

theorem not_captured {v : Volume} {c : Change} {src w : Path} {raw : Bytes} (ok : RenameOk v c)
    (hb : resolve v c.before src raw = none) (hl : locate src raw = some (here w))
    (hm : ∀ m ∈ c.moves, v.key m.new ≠ v.key (carry v c (here w)).path) :
    ∀ q ∈ c.after, v.key q ≠ v.key (carry v c (here w)).path := by
  intro q hq hk
  obtain ⟨p, hp, rfl⟩ := ok.of_mem_after hq
  rcases ok.moved_or_kept hp with ⟨m, hm', _, hn⟩ | ⟨h1, _, _⟩
  · exact hm m hm' (hn ▸ hk)
  · rw [h1] at hk
    rcases carried_key hk with h | ⟨g, hg, h⟩
    · exact (resolve_none_iff hl).1 hb p hp h
    · rw [ok.foldersFresh g hg p hp (by rw [ok.follow_eq hp, h1])] at h
      cases h

theorem not_captured_in_place {v : Volume} {c : Change} {src : Path} {l : Location} {raw : Bytes}
    (ok : RenameOk v c) (hb : resolve v c.before src raw = none) (hl : locate src raw = some l)
    (hm : l.above = 0 → ∀ m ∈ c.moves, v.key m.new ≠ v.key l.path) :
    resolve v c.after src raw = none := by
  by_cases h0 : l.above = 0
  · have hm := hm h0
    rw [eq_here h0] at hl
    refine (resolve_none_iff hl).2 fun q hq hk => ?_
    obtain ⟨p, hp, rfl⟩ := ok.of_mem_after hq
    rcases ok.moved_or_kept hp with ⟨m, hm', _, hn⟩ | ⟨h1, _, _⟩
    · exact hm m hm' (hn ▸ hk)
    · rw [h1] at hk
      exact (resolve_none_iff hl).1 hb p hp hk
  · exact resolve_above hl h0

theorem mem_known_old {c : Change} {g : Move} (h : g ∈ c.folders) : g.old ∈ c.knownFolders :=
  List.mem_append_left _ (List.mem_map_of_mem h)

theorem carry_back {v : Volume} {c : Change} {w w' : Path} (ok : RenameOk v c)
    (hw : carry v c (here w) = here w')
    (h : ∀ g ∈ c.folders, ∀ k, k ≤ w'.length →
      pick v c.reverse.knownFolders (w'.take k) = some g.new → g.old ++ w'.drop k = w) :
    carry v c.reverse (here w') = here w := by
  rcases carry_cases v c.reverse w' with ⟨h1, h2⟩ | ⟨g, hg, k, _, hk, hp, _, h5⟩
  · rw [h1]
    rcases carry_cases v c w with ⟨h3, _⟩ | ⟨g, hg, k, _, _, _, _, h3⟩
    · exact hw.symm.trans h3
    · exfalso
      rw [hw] at h3
      have hw' : w' = g.new ++ w.drop k := congrArg Location.path h3
      have hg' : (⟨g.new, g.old⟩ : Move) ∈ c.reverse.folders := mem_reverse_folders.2 hg
      refine h2 g.new.length (List.length_pos_iff.2 (pathOk_iff.1 (ok.folderPaths g hg).2).1) ?_ _ hg'
        ?_
      · rw [hw']
        simp
      · rw [hw', List.take_left]
        exact pick_self (mem_known_old hg')
  · rw [h5, h _ (mem_reverse_folders.1 hg) k hk hp]

theorem returnable_of_restorable {v : Volume} {c : Change} {src : Path} {d : Dest}
    (ok : RenameOk v c) (h : restorable v c src d = true) : Returnable v c src d := by
  unfold restorable at h
  split at h
  · rename_i dst hr
    exact .file dst hr h
  · rename_i _ hl
    exact .nowhere hl
  · rename_i l hb hl
    split at h
    · rename_i hm
      refine .kept (by simpa using hm) hb (not_captured_in_place ok hb hl fun h0 => ?_)
      simpa [h0] using h
    · rename_i hm
      have hm : c.move src ≠ src := by simpa using hm
      simp only [Bool.and_eq_true] at h
      obtain ⟨hc, ha⟩ := h
      by_cases h0 : l.above = 0
      · have h0' : (carry v c l).above = 0 := (carry_above_eq v c l).trans h0
        simp only [arrivesWithIt, h0, bne_self_eq_false, Bool.false_or, Bool.and_eq_true,
          List.all_eq_true, bne_iff_ne, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at ha
        obtain ⟨a1, a2⟩ := ha
        have e := eq_here h0
        have hcar : carry v c (here l.path) = here (carry v c l).path := by
          rw [← e]
          exact eq_here h0'
        refine .carried l hm hb hl hc (fun _ => ?_) ?_
        · rw [e] at a1 hl ⊢
          exact not_captured ok hb hl a1
        · refine (congrArg _ (eq_here h0')).trans ((carry_back ok hcar fun g hg k hk hp => ?_).trans
            e.symm)
          have hlen := length_eq_of_key (pick_key hp)
          rw [List.length_take, Nat.min_eq_left hk] at hlen
          have := (a2 g hg).resolve_left (by
            rw [under_of_key_take (pick_key hp)]
            simp)
          rw [← hlen]
          exact this
      · refine .carried l hm hb hl hc (fun h => absurd h h0) ?_
        rw [carry_above h0, carry_above h0]

theorem reverse_restores : ReverseRenameRestoresBytes plan :=
  fun _ _ _ _ ok hn hr hk =>
    restores_bytes ok hn (fun s hs => returnable_of_restorable ok (hr s hs)) hk

theorem renameFile_move {files : List Path} {old new p : Path} :
    (renameFile files old new).move p = if p = old then new else p := by
  by_cases h : old = p
  · simp [renameFile, renames, Change.move, moveAll, h]
  · simp [renameFile, renames, Change.move, moveAll, h, Ne.symm h]

theorem renameFile_ok (v : Volume) {files : List Path} {old new : Path} (hn : files.Nodup)
    (hp : ∀ p ∈ files, pathOk p = true) (hnew : pathOk new = true) (ho : old ∈ files)
    (hf : new ∉ files) : RenameOk v (renameFile files old new) where
  beforeNodup := hn
  afterNodup := by
    refine nodup_map_of_inj hn fun p h1 q h2 h => ?_
    have h : (renameFile files old new).move p = (renameFile files old new).move q := h
    rw [renameFile_move, renameFile_move] at h
    split at h <;> split at h
    · simp_all
    · exact absurd (h ▸ h2) hf
    · exact absurd (h ▸ h1) hf
    · exact h
  oldsNodup := by simp [renameFile, renames]
  oldsExist := by simp [renameFile, renames, ho]
  afterIsMoved := .refl _
  beforePaths := hp
  afterPaths := by
    intro q hq
    obtain ⟨p, h1, rfl⟩ := List.mem_map.1 hq
    change pathOk ((renameFile files old new).move p) = true
    rw [renameFile_move]
    split
    · exact hnew
    · exact hp p h1
  folderOldsNodup := by simp [renameFile, renames]
  folderNewsNodup := by simp [renameFile, renames]
  folderPaths := by simp [renameFile, renames]
  foldersFresh := by simp [renameFile, renames]

theorem reverse_file_restores : ReverseFileRenameRestoresBytes plan := by
  intro scan v files old new n hn hp hnew ho hf hpath hlinks hk
  have ok := renameFile_ok v hn hp hnew ho hf
  refine restores_bytes ok hpath (fun s hs => returnable_of_restorable ok ?_) hk
  obtain ⟨hc, hd⟩ := hlinks s hs
  unfold canonicalLink at hc
  unfold danglingAt at hd
  have hb : (renameFile files old new).before = files := rfl
  have hcar : ∀ l, carry v (renameFile files old new) l = l := fun l => by
    by_cases h0 : l.above = 0
    · rw [eq_here h0]
      exact carry_of_not_under (by simp [renameFile, renames])
    · exact carry_above h0
  unfold restorable
  rw [hb]
  cases hr : resolve v files n.path (destAt n.text s).raw with
  | some dst =>
    simp only [hr] at hc
    exact hc
  | none =>
    cases hl : locate n.path (destAt n.text s).raw with
    | none => rfl
    | some l =>
      simp only [hr, hl, Bool.and_eq_true] at hc hd
      have hk : l.above ≠ 0 ∨ v.key new ≠ v.key l.path := by
        by_cases h0 : l.above = 0
        · refine Or.inr fun h => ?_
          simp [h0, h] at hd
        · exact Or.inl h0
      simp only [arrivesWithIt, hcar, hc.1, Bool.true_and]
      split <;> simpa [renameFile, renames] using hk

end AnthologyLinks
