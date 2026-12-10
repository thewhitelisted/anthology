import AnthologyLinks.Fragment
import AnthologyLinks.Moves

namespace AnthologyLinks

theorem pathOk_iff {p : Path} : pathOk p = true ↔ p ≠ [] ∧ ∀ n ∈ p, nameOk n = true := by
  simp [pathOk]

theorem carry_ok {v : Volume} {c : Change} {l : Location} (hf : ∀ g ∈ c.folders, pathOk g.new = true)
    (h : locationOk l = true) : locationOk (carry v c l) = true := by
  by_cases hl : l.above = 0
  · rw [eq_here hl]
    rcases carry_cases v c l.path with ⟨h1, _⟩ | ⟨g, hg, k, _, _, _, _, h5⟩
    · rw [h1]
      exact h
    · rw [h5]
      have hn := pathOk_iff.1 (hf g hg)
      have hp := pathOk_iff.1 h
      refine pathOk_iff.2 ⟨by simp [here, hn.1], fun n hm => ?_⟩
      rcases List.mem_append.1 hm with hm | hm
      · exact hn.2 n hm
      · exact hp.2 n (List.mem_of_mem_drop hm)
  · rw [carry_above hl]
    exact h

theorem followed_eq_some {v : Volume} {c : Change} {src dst dst' : Path} {raw : Bytes} :
    followed v c src raw = some (dst, dst') ↔
      resolve v c.before src raw = some dst ∧ c.follow dst = some dst' := by
  simp only [followed, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨a, h1, b, h2, rfl, rfl⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨dst, h1, dst', h2, rfl, rfl⟩

theorem followed_of_vacant {v : Volume} {c : Change} {src : Path} {raw : Bytes} {l : Location}
    (h : vacant v c src raw = some l) : followed v c src raw = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun ⟨dst, dst'⟩ hf => ?_
  obtain ⟨h1, h2⟩ := followed_eq_some.1 hf
  simp [vacant, h1, h2] at h

theorem vacant_of_unresolved {v : Volume} {c : Change} {src : Path} {raw : Bytes}
    (h : resolve v c.before src raw = none) : vacant v c src raw = locate src raw := by
  simp [vacant, h]

theorem rewrite_of_aim {v : Volume} {c : Change} {src : Path} {d : Dest} {was now : Location}
    {still : Bool} (h : Aim v c src d.raw was now still) :
    rewriteDest v c src d = revise src was now still (c.move src) d := by
  cases h with
  | file dst dst' hr hf => simp [rewriteDest, followed_eq_some.2 ⟨hr, hf⟩]
  | location _ hm hl => simp [rewriteDest, followed_of_vacant hl, hl, hm]

theorem rewrite_of_no_aim {v : Volume} {c : Change} {src : Path} {d : Dest}
    (h : ∀ was now still, ¬ Aim v c src d.raw was now still) : rewriteDest v c src d = d := by
  unfold rewriteDest
  split
  · rename_i dst dst' hf
    obtain ⟨h1, h2⟩ := followed_eq_some.1 hf
    exact absurd (Aim.file dst dst' h1 h2) (h _ _ _)
  · split
    · rfl
    · rename_i l hl
      split
      · rfl
      · rename_i hm
        exact absurd (Aim.location l (by simpa using hm) hl) (h _ _ _)

theorem revise_cases (src : Path) (was now : Location) (still : Bool) (src' : Path) (d : Dest) :
    (canonical src was d = false ∧ still = true ∧ revise src was now still src' d = d) ∨
      ((canonical src was d = true ∨ still = false) ∧
        revise src was now still src' d = written src' now d) := by
  unfold revise
  cases canonical src was d <;> cases still <;> simp

theorem rewrite_cases (v : Volume) (c : Change) (src : Path) (d : Dest) :
    rewriteDest v c src d = d ∨ ∃ l, rewriteDest v c src d = written (c.move src) l d := by
  by_cases h : ∃ was now still, Aim v c src d.raw was now still
  · obtain ⟨was, now, still, h⟩ := h
    rw [rewrite_of_aim h]
    rcases revise_cases src was now still (c.move src) d with ⟨_, _, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨now, h⟩
  · simp only [not_exists] at h
    exact Or.inl (rewrite_of_no_aim h)

theorem keeps_target : RenameKeepsTarget rewriteDest := by
  intro v c src d dst dst' wf hr hf
  rw [rewrite_of_aim (Aim.file dst dst' hr hf)]
  rcases revise_cases src (here dst) (here dst') (resolve v c.after (c.move src) d.raw == some dst')
    (c.move src) d with ⟨_, hs, h⟩ | ⟨_, h⟩
  · rw [h]
    simpa using hs
  · rw [h]
    exact resolve_written (wf.afterPaths dst' (follow_mem hf)) (follow_mem hf)

theorem vacant_ok {v : Volume} {c : Change} {src : Path} {raw : Bytes} {l : Location}
    (hb : ∀ p ∈ c.before, pathOk p = true) (hs : pathOk src = true)
    (h : vacant v c src raw = some l) : locationOk l = true := by
  unfold vacant at h
  split at h
  · rename_i dst hr
    split at h
    · cases h
    · cases h
      obtain ⟨w, _, hp⟩ := resolve_eq_some.1 hr
      exact hb dst (pick_mem hp)
  · exact locate_ok hs h

theorem names_iff {v : Volume} {src : Path} {raw : Bytes} {l : Location} :
    names v src raw l = true ↔
      ∃ m, locate src raw = some m ∧ m.above = l.above ∧ v.key m.path = v.key l.path := by
  unfold names
  split
  · rename_i m h
    simp [h]
  · rename_i h
    simp [h]

theorem names_of_locate {v : Volume} {src : Path} {raw : Bytes} {l : Location}
    (h : locate src raw = some l) : names v src raw l = true :=
  names_iff.2 ⟨l, h, rfl, rfl⟩

theorem keeps_vacant_location : MovedNoteKeepsVacantLocation rewriteDest := by
  intro v c src d l wf hs hm hl
  rw [rewrite_of_aim (Aim.location l hm hl)]
  rcases revise_cases src l (carry v c l) (names v (c.move src) d.raw (carry v c l))
    (c.move src) d with ⟨_, hn, h⟩ | ⟨_, h⟩
  · rw [h]
    exact hn
  · rw [h]
    exact names_of_locate (locate_written
      (carry_ok (fun g hg => (wf.folderPaths g hg).2) (vacant_ok wf.beforePaths hs hl)))

theorem leaves_vacant_links : UnmovedNoteLeavesVacantLinks rewriteDest := by
  intro v c src d hm hf
  refine rewrite_of_no_aim fun was now still h => ?_
  cases h with
  | file dst dst' hr hf' => simp [followed_eq_some.2 ⟨hr, hf'⟩] at hf
  | location _ hm' _ => exact hm' hm

theorem rewrite_unlocated {v : Volume} {c : Change} {src : Path} {d : Dest}
    (h : locate src d.raw = none) : rewriteDest v c src d = d := by
  refine rewrite_of_no_aim fun was now still ha => ?_
  cases ha with
  | file dst dst' hr _ => simp [resolve_of_locate_none h] at hr
  | location _ _ hl => simp [vacant_of_unresolved (resolve_of_locate_none h), h] at hl

theorem non_files_kept : NonFilesUntouched rewriteDest :=
  fun _ _ src d h => rewrite_unlocated ((other_targets_are_paths src d.raw).2 h)

theorem resolve_none_iff {v : Volume} {files : List Path} {src w : Path} {raw : Bytes}
    (h : locate src raw = some (here w)) :
    resolve v files src raw = none ↔ ∀ q ∈ files, v.key q ≠ v.key w := by
  rw [resolve_here h, pick_eq_none]

theorem carried_key {v : Volume} {c : Change} {w q : Path}
    (hk : v.key q = v.key (carry v c (here w)).path) :
    v.key q = v.key w ∨ ∃ g ∈ c.folders, under v g.new q = true := by
  rcases carry_cases v c w with ⟨h1, _⟩ | ⟨g, hg, k, _, _, _, _, h5⟩
  · rw [h1] at hk
    exact Or.inl hk
  · rw [h5] at hk
    refine Or.inr ⟨g, hg, ?_⟩
    rw [under_congr hk]
    exact under_self_append v g.new _

theorem captured_only_by_arrival : DanglingCapturedOnlyByArrival rewriteDest := by
  intro v c src d dst wf hs hfresh hb ha ⟨hd, hf⟩
  by_cases hm : c.move src = src
  · have hn : followed v c src d.raw = none := by simp [followed, hb]
    rw [leaves_vacant_links v c src d hm hn, hm] at ha
    obtain ⟨w, hw, hp⟩ := resolve_eq_some.1 ha
    exact (resolve_none_iff hw).1 hb dst hd (pick_key hp)
  · cases hl : locate src d.raw with
    | none =>
      rw [rewrite_unlocated hl, resolve_of_locate_none (locate_none_congr hl _)] at ha
      cases ha
    | some l =>
      obtain ⟨w, hw, hp⟩ := resolve_eq_some.1 ha
      obtain ⟨m, hm1, hm2, hm3⟩ := names_iff.1 (keeps_vacant_location v c src d l wf hs hm
        ((vacant_of_unresolved hb).trans hl))
      rw [hw, Option.some.injEq] at hm1
      subst hm1
      have hl0 : l.above = 0 := (carry_above_eq v c l).symm.trans hm2.symm
      rw [eq_here hl0] at hm3 hl
      rcases carried_key ((pick_key hp).trans hm3) with h | ⟨g, hg, h⟩
      · exact (resolve_none_iff hl).1 hb dst hd h
      · rw [hfresh g hg dst hd hf] at h
        cases h

theorem still_aims {v : Volume} {c : Change} {src : Path} {d : Dest} {was now : Location}
    {still : Bool} (wf : WellFormed c) (hs : pathOk src = true) (h : Aim v c src d.raw was now still)
    (he : written (c.move src) now d = d) : still = true := by
  have hr : d.raw = (written (c.move src) now d).raw := by rw [he]
  cases h with
  | file dst dst' _ hf =>
    rw [beq_iff_eq, hr]
    exact resolve_written (wf.afterPaths dst' (follow_mem hf)) (follow_mem hf)
  | location _ _ hl =>
    rw [hr]
    exact names_of_locate (locate_written
      (carry_ok (fun g hg => (wf.folderPaths g hg).2) (vacant_ok wf.beforePaths hs hl)))

theorem written_eq_self {src src' : Path} {was now : Location} {d : Dest} (hd : destOk d = true)
    (hc : canonical src was d = true) :
    written src' now d = d ↔ writeTarget src' now = writeTarget src was := by
  have he := canonical_iff.1 hc
  have ha : d.angle = true := by rw [he]
  have hw : written src' now d = ⟨true, writeTarget src' now ++ (splitFragment d.raw).2⟩ := by
    rw [written, destOk_close hd ha]
  constructor
  · intro h
    rw [hw] at h
    have := h.trans he
    simpa using this
  · intro h
    rw [hw, h]
    exact he.symm

theorem edited_when_needed : EditedOnlyWhenNeeded rewriteDest := by
  intro v c src d wf hs hd
  have key : ∀ was now still, Aim v c src d.raw was now still → (rewriteDest v c src d ≠ d ↔
      if canonical src was d then writeTarget (c.move src) now ≠ writeTarget src was
      else still = false) := by
    intro was now still h
    rw [rewrite_of_aim h]
    cases hc : canonical src was d with
    | true =>
      have hr : revise src was now still (c.move src) d = written (c.move src) now d := by
        simp [revise, hc]
      rw [hr, ne_eq, written_eq_self hd hc]
      simp
    | false =>
      cases still with
      | true => simp [revise, hc]
      | false =>
        have hr : revise src was now false (c.move src) d = written (c.move src) now d := by
          simp [revise]
        rw [hr]
        simp only [Bool.false_eq_true, ite_false, iff_true]
        exact fun he => absurd (still_aims wf hs h he) (by simp)
  constructor
  · intro h
    refine Classical.byContradiction fun hn => h (rewrite_of_no_aim fun was now still ha => hn ?_)
    exact ⟨was, now, still, ha, (key was now still ha).1 h⟩
  · rintro ⟨was, now, still, ha, h⟩
    exact (key was now still ha).2 h

theorem edited_is_canonical : EditedLinkIsCanonical rewriteDest := by
  intro v c src d was now still _ ha h
  rw [rewrite_of_aim ha] at h ⊢
  rcases revise_cases src was now still (c.move src) d with ⟨h1, _, h2⟩ | ⟨_, h2⟩
  · rcases h with h | h
    · rw [h1] at h
      cases h
    · exact absurd h2 h
  · rw [h2]
    exact canonical_written (c.move src) now d

theorem keeps_fragment : FragmentKept rewriteDest := by
  intro v c src d hd
  rcases rewrite_cases v c src d with h | ⟨l, h⟩
  · rw [h]
    exact ⟨fun _ => rfl, fun _ => rfl, rfl⟩
  · rw [h, split_of_written]
    exact ⟨fun hs => close_of_safe hs, fun ha => destOk_close hd ha, unescape_close _⟩

theorem destination_reads_back : RewrittenDestinationReadsBack rewriteDest := by
  intro v c src d hd
  rcases rewrite_cases v c src d with h | ⟨l, h⟩
  · rw [h]
    exact hd
  · rw [h]
    exact destOk_written hd _ l

theorem unaffected_kept : UnaffectedUntouched rewriteDest := by
  intro v c src d hd hm hset
  cases hf : followed v c src d.raw with
  | none => exact leaves_vacant_links v c src d hm hf
  | some x =>
    obtain ⟨dst, dst'⟩ := x
    obtain ⟨hr, hf⟩ := followed_eq_some.1 hf
    obtain ⟨w, hw, hp⟩ := resolve_eq_some.1 hr
    have hbest := best_iff.1 (pick_eq_some.1 hp)
    have hs := hset w hw dst (Or.inl hbest.1) hbest.2.1
    have : dst' = dst := by
      rw [hs.2] at hf
      exact (Option.some.inj hf).symm
    subst this
    have ha : resolve v c.after src d.raw = some dst' := by
      rw [resolve_here hw, pick_eq_some, best_iff]
      refine ⟨follow_mem hf, hbest.2.1, fun h => ?_, fun h q hq hk => ?_⟩
      · exact hbest.2.2.1 (hset w hw w (Or.inr h) rfl).1
      · refine hbest.2.2.2 (fun hb => h ?_) q (hset w hw q (Or.inr hq) hk).1 hk
        exact follow_mem (hset w hw w (Or.inl hb) rfl).2
    rw [rewrite_of_aim (Aim.file dst' dst' hr hf)]
    rcases revise_cases src (here dst') (here dst')
      (resolve v c.after (c.move src) d.raw == some dst') (c.move src) d with ⟨_, _, h⟩ | ⟨h1, h⟩
    · exact h
    · rw [h, hm]
      rcases h1 with h1 | h1
      · exact (written_eq_self hd h1).2 rfl
      · simp [hm, ha] at h1

end AnthologyLinks
