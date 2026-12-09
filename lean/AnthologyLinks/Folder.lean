import AnthologyLinks.Reverse

namespace AnthologyLinks

theorem inside_iff {folder p : Path} :
    inside folder p = true ↔ ∃ t, t ≠ [] ∧ p = folder ++ t := by
  simp only [inside, Bool.and_eq_true, List.isPrefixOf_iff_prefix, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨t, rfl⟩, h⟩
    refine ⟨t, fun ht => ?_, rfl⟩
    simp [ht] at h
  · rintro ⟨t, ht, rfl⟩
    have := List.length_pos_iff.2 ht
    exact ⟨List.prefix_append _ _, by simp; omega⟩

theorem nodup_eraseDups {l : List Path} : l.eraseDups.Nodup := by
  generalize hn : l.length = n
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨fun h => ?_, ih _ ?_ rfl⟩
      · rw [List.mem_eraseDups, List.mem_filter] at h
        simp at h
      · have := List.length_filter_le (fun b => !b == a) as
        simp only [List.length_cons] at hn
        omega

section

variable {files : List Path} {old new : Path}

theorem mem_folderMoves {m : Move} : m ∈ (renameFolder files old new).moves ↔
    ∃ t, t ≠ [] ∧ old ++ t ∈ files ∧ m = ⟨old ++ t, new ++ t⟩ := by
  simp only [renameFolder, renames, folderMoves, List.mem_map, List.mem_filter, inside_iff, intoFolder]
  constructor
  · rintro ⟨_, ⟨h1, t, h2, rfl⟩, rfl⟩
    exact ⟨t, h2, h1, by simp⟩
  · rintro ⟨t, h1, h2, rfl⟩
    exact ⟨old ++ t, ⟨h2, t, h1, rfl⟩, by simp⟩

theorem mem_folders {g : Move} : g ∈ (renameFolder files old new).folders ↔
    ∃ t, (t = [] ∨ old ++ t ∈ files.flatMap ancestors) ∧ g = ⟨old ++ t, new ++ t⟩ := by
  simp only [renameFolder, renames, List.mem_map, List.mem_cons, List.mem_eraseDups, List.mem_filter,
    inside_iff, intoFolder]
  constructor
  · rintro ⟨_, rfl | ⟨h1, t, h2, rfl⟩, rfl⟩
    · exact ⟨[], Or.inl rfl, by simp⟩
    · exact ⟨t, Or.inr h1, by simp⟩
  · rintro ⟨t, h, rfl⟩
    by_cases ht : t = []
    · exact ⟨old, Or.inl rfl, by simp [ht]⟩
    · exact ⟨old ++ t, Or.inr ⟨h.resolve_left ht, t, ht, rfl⟩, by simp⟩

theorem folderMoves_olds : (renameFolder files old new).moves.map (·.old) =
    files.filter (inside old) := by
  simp [renameFolder, renames, folderMoves, intoFolder, Function.comp_def]

theorem renameFolder_move (hn : files.Nodup) {p : Path} (hp : p ∈ files) :
    (renameFolder files old new).move p =
      if inside old p then new ++ p.drop old.length else p := by
  have hd : ((renameFolder files old new).moves.map (·.old)).Nodup := by
    rw [folderMoves_olds]
    exact hn.filter _
  split
  · rename_i h
    obtain ⟨t, ht, rfl⟩ := inside_iff.1 h
    have := moveAll_of_mem hd (mem_folderMoves.2 ⟨t, ht, hp, rfl⟩)
    rw [List.drop_left]
    exact this
  · rename_i h
    refine moveAll_of_not_mem fun m hm he => h ?_
    obtain ⟨t, ht, _, rfl⟩ := mem_folderMoves.1 hm
    exact inside_iff.2 ⟨t, ht, he.symm⟩

theorem mem_before_known {p : Path} (h : p ∈ files.flatMap ancestors) :
    p ∈ (renameFolder files old new).knownFolders := List.mem_append_right _ h

theorem ancestor_ok (hp : ∀ p ∈ files, pathOk p = true) {g : Path}
    (hg : g ∈ files.flatMap ancestors) : pathOk g = true := by
  obtain ⟨p, hm, hg⟩ := List.mem_flatMap.1 hg
  obtain ⟨k, h1, h2, rfl⟩ := mem_ancestors.1 hg
  have hp := pathOk_iff.1 (hp p hm)
  refine pathOk_iff.2 ⟨?_, fun n hn => hp.2 n (List.mem_of_mem_take hn)⟩
  refine List.length_pos_iff.1 ?_
  rw [List.length_take]
  omega

theorem pathOk_replace {t : Path} (hnew : pathOk new = true) (h : pathOk (old ++ t) = true) :
    pathOk (new ++ t) = true := by
  have h1 := pathOk_iff.1 hnew
  have h2 := pathOk_iff.1 h
  refine pathOk_iff.2 ⟨by simp [h1.1], fun n hn => ?_⟩
  rcases List.mem_append.1 hn with hn | hn
  · exact h1.2 n hn
  · exact h2.2 n (List.mem_append_right _ hn)

variable {v : Volume}

theorem FolderRenameOk.renameOk (ok : FolderRenameOk v files old new) :
    RenameOk v (renameFolder files old new) where
  beforeNodup := ok.filesNodup
  afterNodup := by
    refine nodup_map_of_inj ok.filesNodup fun p hp q hq h => ?_
    have h : (renameFolder files old new).move p = (renameFolder files old new).move q := h
    rw [renameFolder_move ok.filesNodup hp, renameFolder_move ok.filesNodup hq] at h
    have arrives : ∀ x y : Path, y ∈ files → new ++ x = y → ¬ inside old y = true → False :=
      fun x y hy he hi => hi (ok.fresh y hy (he ▸ under_self_append v new x))
    split at h <;> split at h <;> rename_i h1 h2
    · obtain ⟨t, _, rfl⟩ := inside_iff.1 h1
      obtain ⟨u, _, rfl⟩ := inside_iff.1 h2
      simpa using h
    · exact (arrives _ q hq h h2).elim
    · exact (arrives _ p hp h.symm h1).elim
    · exact h
  oldsNodup := by
    rw [folderMoves_olds]
    exact ok.filesNodup.filter _
  oldsExist := by
    intro m hm
    obtain ⟨t, _, h, rfl⟩ := mem_folderMoves.1 hm
    exact h
  afterIsMoved := .refl _
  beforePaths := ok.filePaths
  afterPaths := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    change pathOk ((renameFolder files old new).move p) = true
    rw [renameFolder_move ok.filesNodup hp]
    split
    · rename_i h
      obtain ⟨t, _, rfl⟩ := inside_iff.1 h
      rw [List.drop_left]
      exact pathOk_replace ok.newPath (ok.filePaths _ hp)
    · exact ok.filePaths p hp
  folderOldsNodup := by
    have : (renameFolder files old new).folders.map (·.old) =
        old :: ((files.flatMap ancestors).filter (inside old)).eraseDups := by
      simp [renameFolder, renames, intoFolder, Function.comp_def]
    rw [this, List.nodup_cons]
    refine ⟨fun h => ?_, nodup_eraseDups⟩
    rw [List.mem_eraseDups, List.mem_filter, inside_iff] at h
    obtain ⟨_, t, ht, he⟩ := h
    exact ht (by simpa using he)
  folderNewsNodup := by
    have : (renameFolder files old new).folders.map (·.new) =
        (old :: ((files.flatMap ancestors).filter (inside old)).eraseDups).map
          (fun p => new ++ p.drop old.length) := by
      simp [renameFolder, renames, intoFolder, Function.comp_def]
    rw [this]
    have shape : ∀ p ∈ old :: ((files.flatMap ancestors).filter (inside old)).eraseDups,
        ∃ t, p = old ++ t := by
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨[], by simp⟩
      · rw [List.mem_eraseDups, List.mem_filter, inside_iff] at hp
        obtain ⟨_, t, _, he⟩ := hp
        exact ⟨t, he⟩
    refine nodup_map_of_inj ?_ fun p hp q hq h => ?_
    · rw [List.nodup_cons]
      refine ⟨fun h => ?_, nodup_eraseDups⟩
      rw [List.mem_eraseDups, List.mem_filter, inside_iff] at h
      obtain ⟨_, t, ht, he⟩ := h
      exact ht (by simpa using he)
    · obtain ⟨t, rfl⟩ := shape p hp
      obtain ⟨u, rfl⟩ := shape q hq
      simpa using h
  folderPaths := by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := mem_folders.1 hg
    have : pathOk (old ++ t) = true := by
      rcases ht with rfl | ht
      · simpa using ok.oldPath
      · exact ancestor_ok ok.filePaths ht
    exact ⟨this, pathOk_replace ok.newPath this⟩
  foldersFresh := by
    intro g hg p hp hf
    obtain ⟨t, _, rfl⟩ := mem_folders.1 hg
    refine Bool.eq_false_iff.2 fun hu => ?_
    have hi := ok.fresh p hp (under_append hu)
    have hm := follow_move hf
    rw [renameFolder_move ok.filesNodup hp, ite_eq_left hi] at hm
    obtain ⟨u, _, rfl⟩ := inside_iff.1 hi
    rw [List.drop_left] at hm
    exact ok.differ (List.append_cancel_right hm).symm

theorem carry_inside {g : Move} {k : Nat} {rest : Path}
    (hg : g ∈ (renameFolder files old new).folders) (hk : k ≤ (old ++ rest).length)
    (hp : v.key g.old = v.key ((old ++ rest).take k)) :
    ∃ t, g = ⟨old ++ t, new ++ t⟩ ∧ k = old.length + t.length ∧
      v.key t = v.key (rest.take t.length) ∧ (old ++ rest).drop k = rest.drop t.length := by
  obtain ⟨t, _, rfl⟩ := mem_folders.1 hg
  have hl := length_eq_of_key hp
  rw [List.length_take, Nat.min_eq_left hk, List.length_append] at hl
  refine ⟨t, rfl, hl.symm, ?_, ?_⟩
  · rw [← hl, List.take_length_add_append, key_append, key_append] at hp
    exact List.append_cancel_left hp
  · rw [← hl, List.drop_length_add_append]

theorem folder_moves_files : FolderRenameMovesEveryFile renameFolder := by
  intro v files old new ok
  have hold := (pathOk_iff.1 ok.oldPath).1
  refine ⟨ok.renameOk, .refl _, fun p hp => renameFolder_move ok.filesNodup hp,
    fun rest => ⟨carry_above_eq _ _ _, ?_⟩, fun w hw => carry_of_not_under fun g hg => ?_⟩
  · rcases carry_cases v (renameFolder files old new) (old ++ rest) with
      ⟨_, h2⟩ | ⟨g, hg, k, _, h2, h3, _, h5⟩
    · exfalso
      have hg : (⟨old, new⟩ : Move) ∈ (renameFolder files old new).folders :=
        mem_folders.2 ⟨[], Or.inl rfl, by simp⟩
      refine h2 old.length (List.length_pos_iff.2 hold) (by simp) _ hg ?_
      rw [List.take_left]
      exact pick_self (mem_known_old hg)
    · obtain ⟨t, rfl, rfl, ht, hd⟩ := carry_inside hg h2 (pick_key h3)
      rw [h5, hd]
      simp only [here]
      rw [List.append_assoc, key_append, key_append, ht, ← key_append, List.take_append_drop,
        ← key_append]
  · obtain ⟨t, _, rfl⟩ := mem_folders.1 hg
    refine Bool.eq_false_iff.2 fun hu => ?_
    rw [under_append hu] at hw
    cases hw

theorem spelled_exactly {l : Location} (h : folderSpelling v files l = true) (h0 : l.above = 0)
    {k : Nat} (hk : k ≤ l.path.length) {g : Path} (hg : g ∈ files.flatMap ancestors)
    (he : v.key g = v.key (l.path.take k)) : l.path.take k ∈ files.flatMap ancestors := by
  simp only [folderSpelling, h0, bne_self_eq_false, Bool.false_or, List.all_eq_true,
    List.mem_range] at h
  have h := h k (by omega)
  cases hp : pick v (files.flatMap ancestors) (l.path.take k) with
  | none => exact absurd he (pick_eq_none.1 hp g hg)
  | some g' =>
    rw [hp] at h
    have : g' = l.path.take k := by simpa using h
    exact this ▸ pick_mem hp

theorem folder_old_key {t w : Path} {k : Nat} (hk : v.key old = v.key new)
    (h : v.key (new ++ t) = v.key (w.take k)) : v.key (old ++ t) = v.key (w.take k) := by
  rw [key_append, hk, ← key_append, h]

theorem no_move_captures {src w w' : Path} {raw : Bytes}
    (hb : resolve v files src raw = none) (hl : locate src raw = some (here w))
    (hw : (∃ r, w = old ++ r ∧ w' = new ++ r) ∨ w' = w)
    (hd : under v new w = true → v.key old = v.key new) :
    ∀ m ∈ (renameFolder files old new).moves, v.key m.new ≠ v.key w' := by
  intro m hm hk
  obtain ⟨t, _, hf, rfl⟩ := mem_folderMoves.1 hm
  refine (resolve_none_iff hl).1 hb _ hf ?_
  rcases hw with ⟨r, rfl, rfl⟩ | rfl
  · rw [key_append, key_append] at hk ⊢
    rw [List.append_cancel_left hk]
  · have hu : under v new w' = true := by
      rw [← under_congr hk]
      exact under_self_append v new t
    rw [key_append, hd hu, ← key_append, hk]

theorem carry_exact {w : Path} (ok : FolderRenameOk v files old new)
    (hold : old ∈ files.flatMap ancestors) (hs : folderSpelling v files (here w) = true) :
    (∃ r, w = old ++ r ∧ carry v (renameFolder files old new) (here w) = here (new ++ r)) ∨
      ((∀ r, w ≠ old ++ r) ∧ carry v (renameFolder files old new) (here w) = here w) := by
  rcases carry_cases v (renameFolder files old new) w with ⟨h1, h2⟩ | ⟨g, hg, k, _, hk, hp, _, h5⟩
  · refine Or.inr ⟨fun r hr => ?_, h1⟩
    have hg : (⟨old, new⟩ : Move) ∈ (renameFolder files old new).folders :=
      mem_folders.2 ⟨[], Or.inl rfl, by simp⟩
    refine h2 old.length (List.length_pos_iff.2 (pathOk_iff.1 ok.oldPath).1) (by simp [hr]) _ hg ?_
    rw [hr, List.take_left]
    exact pick_self (mem_known_old hg)
  · obtain ⟨t, ht, rfl⟩ := mem_folders.1 hg
    have hm : old ++ t ∈ files.flatMap ancestors := by
      rcases ht with rfl | ht
      · simpa using hold
      · exact ht
    have hx := spelled_exactly hs rfl hk hm (pick_key hp)
    have he : w.take k = old ++ t := by
      rw [show (here w).path = w from rfl] at hx
      rw [pick_self (mem_before_known hx)] at hp
      exact Option.some.inj hp
    refine Or.inl ⟨t ++ w.drop k, ?_, ?_⟩
    · rw [← List.append_assoc, ← he, List.take_append_drop]
    · rw [h5]
      simp

theorem carry_back_renamed {r : Path} (ok : FolderRenameOk v files old new)
    (hs : folderSpelling v files (here (old ++ r)) = true)
    (hc : carry v (renameFolder files old new) (here (old ++ r)) = here (new ++ r)) :
    carry v (renameFolder files old new).reverse (here (new ++ r)) = here (old ++ r) := by
  refine carry_back ok.renameOk hc fun g hg k hk hp => ?_
  obtain ⟨t, ht, rfl⟩ := mem_folders.1 hg
  have hkey := pick_key hp
  have hl := length_eq_of_key hkey
  rw [List.length_take, Nat.min_eq_left hk, List.length_append] at hl
  have hkt : v.key t = v.key (r.take t.length) := by
    rw [← hl, List.take_length_add_append, key_append, key_append] at hkey
    exact List.append_cancel_left hkey
  have he : r.take t.length = t := by
    by_cases ht0 : t = []
    · simp [ht0]
    have hlen : t.length ≤ r.length := by
      rw [List.length_append] at hk
      omega
    have hx := spelled_exactly (k := old.length + t.length) hs rfl (by simp [here]; omega)
      (ht.resolve_left ht0) (by
        simp only [here]
        rw [List.take_length_add_append, key_append, key_append, hkt])
    simp only [here] at hx
    rw [List.take_length_add_append] at hx
    have hg' : (⟨new ++ r.take t.length, old ++ r.take t.length⟩ : Move) ∈
        (renameFolder files old new).reverse.folders :=
      mem_reverse_folders.2 (mem_folders.2 ⟨r.take t.length, Or.inr hx, rfl⟩)
    have hself := pick_self (v := v) (mem_known_old hg')
    rw [← hl, List.take_length_add_append, hself] at hp
    exact List.append_cancel_left (Option.some.inj hp)
  rw [← hl, List.drop_length_add_append]
  simp only
  rw [List.append_assoc]
  congr 1
  have := List.take_append_drop t.length r
  rw [he] at this
  exact this

theorem carry_back_elsewhere {w : Path} (ok : FolderRenameOk v files old new)
    (hold : old ∈ files.flatMap ancestors) (hs : folderSpelling v files (here w) = true)
    (hd : under v new w = true → v.key old = v.key new) (hw : ∀ r, w ≠ old ++ r)
    (hc : carry v (renameFolder files old new) (here w) = here w) :
    carry v (renameFolder files old new).reverse (here w) = here w := by
  refine carry_back ok.renameOk hc fun g hg k hk hp => ?_
  exfalso
  obtain ⟨t, ht, rfl⟩ := mem_folders.1 hg
  have hkey := pick_key hp
  have hon := hd (under_append (under_of_key_take hkey))
  have hl := length_eq_of_key (folder_old_key hon hkey)
  rw [List.length_take, Nat.min_eq_left hk, List.length_append] at hl
  have hm : old ++ t ∈ files.flatMap ancestors := by
    rcases ht with rfl | ht
    · simpa using hold
    · exact ht
  have hx := spelled_exactly hs rfl hk hm (folder_old_key hon hkey)
  rw [show (here w).path = w from rfl] at hx
  obtain ⟨f, hf, ha⟩ := List.mem_flatMap.1 hx
  obtain ⟨j, hj, hjf, htake⟩ := mem_ancestors.1 ha
  have hjk : j = k := by
    have := congrArg List.length htake
    rw [List.length_take, List.length_take] at this
    omega
  subst hjk
  have hnot : ¬ inside old f = true := by
    intro hi
    obtain ⟨u, _, rfl⟩ := inside_iff.1 hi
    rw [← hl, List.take_length_add_append] at htake
    refine hw (u.take t.length ++ w.drop (old.length + t.length)) ?_
    rw [← List.append_assoc, ← htake, List.take_append_drop]
  have hafter : f ∈ (renameFolder files old new).after := by
    have := ok.renameOk.move_mem hf
    rwa [renameFolder_move ok.filesNodup hf, ite_eq_right hnot] at this
  have hknown : w.take j ∈ (renameFolder files old new).reverse.knownFolders :=
    List.mem_append_right _ (List.mem_flatMap.2 ⟨f, hafter, ha⟩)
  rw [pick_self hknown] at hp
  have he : f.take j = new ++ t := htake.symm.trans (Option.some.inj hp)
  refine hnot (ok.fresh f hf (under_append (t := t) (under_of_key_take (n := j) ?_)))
  rw [he]

theorem reverse_folder_restores : ReverseFolderRenameRestoresBytes plan := by
  intro scan v files old new n ok hpath hlinks hk
  have rok := ok.renameOk
  refine restores_bytes rok hpath (fun s hs => ?_) hk
  obtain ⟨hc, hd⟩ := hlinks s hs
  generalize destAt n.text s = d at hc hd
  unfold canonicalLink at hc
  unfold danglingAt at hd
  cases hr : resolve v files n.path d.raw with
  | some dst =>
    simp only [hr] at hc
    exact .file dst hr hc
  | none =>
    cases hl : locate n.path d.raw with
    | none => exact .nowhere hl
    | some l =>
      simp only [hr, hl, Bool.and_eq_true] at hc hd
      obtain ⟨hc, hspell⟩ := hc
      have hdang : l.above = 0 → under v new l.path = true → v.key old = v.key new := by
        intro h0 hu
        simpa [h0, hu] using hd
      by_cases hm : (renameFolder files old new).move n.path = n.path
      · refine .kept hm hr (not_captured_in_place rok hr hl fun h0 => ?_)
        rw [eq_here h0] at hl
        exact no_move_captures hr hl (Or.inr rfl) (hdang h0)
      · by_cases h0 : l.above = 0
        · have hold : old ∈ files.flatMap ancestors := by
            have hi : inside old n.path = true := Classical.byContradiction fun hi => hm (by
              rw [renameFolder_move ok.filesNodup hpath, ite_eq_right hi])
            obtain ⟨t, ht, he⟩ := inside_iff.1 hi
            refine List.mem_flatMap.2 ⟨n.path, hpath, mem_ancestors.2 ⟨old.length, ?_, ?_, ?_⟩⟩
            · exact List.length_pos_iff.2 (pathOk_iff.1 ok.oldPath).1
            · have := List.length_pos_iff.2 ht
              rw [he, List.length_append]
              omega
            · rw [he, List.take_left]
          have hdang := hdang h0
          have hlh := eq_here h0
          rw [hlh] at hl hspell hc
          generalize hw : l.path = w at *
          rcases carry_exact ok hold hspell with ⟨r, rfl, hcar⟩ | ⟨hne, hcar⟩
          · refine .carried (here (old ++ r)) hm hr hl hc (fun _ => ?_) ?_
            · refine not_captured rok hr hl ?_
              rw [hcar]
              exact no_move_captures hr hl (Or.inl ⟨r, rfl, rfl⟩) hdang
            · rw [hcar]
              exact carry_back_renamed ok hspell hcar
          · refine .carried (here w) hm hr hl hc (fun _ => ?_) ?_
            · refine not_captured rok hr hl ?_
              rw [hcar]
              exact no_move_captures hr hl (Or.inr rfl) hdang
            · rw [hcar]
              exact carry_back_elsewhere ok hold hspell hdang hne hcar
        · refine .carried l hm hr hl hc (fun h => absurd h h0) ?_
          rw [carry_above h0, carry_above h0]

end

end AnthologyLinks
