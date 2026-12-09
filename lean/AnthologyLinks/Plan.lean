import AnthologyLinks.Spans
import AnthologyLinks.Vault

namespace AnthologyLinks

section

variable (scan : Scan) (v : Volume) (c : Change) (n : Note)

theorem newDests_spans : (newDests scan v c n).map (·.1) = linksOf scan n.text := by
  simp [newDests, List.map_map, Function.comp_def]

theorem newDests_dests : (newDests scan v c n).map (·.2) =
    (linksOf scan n.text).map (fun s => rewriteDest v c n.path (destAt n.text s)) := by
  simp [newDests, List.map_map, Function.comp_def]

theorem needsEdit_iff : needsEdit scan v c n = true ↔ ¬ EveryLinkSettled scan v c n := by
  simp [needsEdit, newDests, EveryLinkSettled]

theorem newDests_ok (h : spansOk n.text 0 (linksOf scan n.text) = true) :
    ∀ e ∈ newDests scan v c n, destOk e.2 = true := by
  intro e he
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 he
  exact destination_reads_back v c n.path _ (spansOk_destOk h s hs)

theorem linksSurvive_iff : linksSurvive scan v c n = true ↔ LinksReadBack scan v c n := by
  simp only [linksSurvive, Bool.and_eq_true, beq_iff_eq, LinksReadBack]
  have hs := newDests_spans scan v c n
  have hd := newDests_dests scan v c n
  constructor
  · rintro ⟨h1, h2⟩
    have := respan_reads_back (newDests scan v c n) 0 [] (hs.symm ▸ h1) (newDests_ok scan v c n h1)
    rw [List.nil_append, List.length_nil, hs, hd] at this
    rw [h2]
    exact ⟨h1, this⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, respan_unique (newDests scan v c n) 0 0 _ (hs.symm ▸ h1) h2 (hs.symm ▸ h3)
      (hd.symm ▸ h4)⟩

end

theorem rewritten_reads_back {scan : Scan} {v : Volume} {c : Change} {n : Note} {text : Bytes}
    (h : plan scan v c n = .rewritten text) : text = newText scan v c n ∧
      LinksReadBack scan v c n := by
  obtain ⟨_, _, _, _, h5, h6⟩ := plan_rewritten h
  exact ⟨h6, (linksSurvive_iff scan v c n).1 h5⟩

theorem only_destinations : OnlyDestinationsChange plan := by
  intro scan v c n text h
  obtain ⟨rfl, h1, _⟩ := rewritten_reads_back h
  constructor
  · have := rebuild_self h1
    rw [List.drop_zero, rebuild_eq_weave] at this
    simpa [List.map_map, Function.comp_def] using this.symm
  · rw [newText, rebuild_eq_weave, newDests_spans]
    simp [newDests, List.map_map, Function.comp_def]

theorem links_read_back : RewrittenLinksReadBack plan := by
  intro scan v c n text h
  obtain ⟨rfl, _, _, _, h4⟩ := rewritten_reads_back h
  exact h4

instance (scan : Scan) (v : Volume) (c : Change) (n : Note) :
    Decidable (EveryLinkSettled scan v c n) :=
  inferInstanceAs (Decidable (∀ s ∈ linksOf scan n.text, _ = _))

theorem plan_eq (scan : Scan) (v : Volume) (c : Change) (n : Note) :
    plan scan v c n =
      if ¬ InRenameScope c n ∨ EveryLinkSettled scan v c n then .unchanged
      else if n.onlineOnly = true then .skipped .onlineOnly
      else if n.indexed ≠ some n.text then .skipped .contentChanged
      else if LinksReadBack scan v c n then .rewritten (newText scan v c n)
      else .skipped .linksWouldChange := by
  have h1 : (!inRenameScope c n || !needsEdit scan v c n) = true ↔
      ¬ InRenameScope c n ∨ EveryLinkSettled scan v c n := by
    have := needsEdit_iff scan v c n
    rw [Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true', ← Bool.not_eq_true,
      ← Bool.not_eq_true, inRenameScope_iff, this, Classical.not_not]
  unfold plan
  by_cases ha : ¬ InRenameScope c n ∨ EveryLinkSettled scan v c n
  · rw [ite_eq_left (h1.2 ha), ite_eq_left ha]
  · rw [ite_eq_right (mt h1.1 ha), ite_eq_right ha]
    by_cases ho : n.onlineOnly = true <;> by_cases hx : n.indexed = some n.text <;>
      by_cases hs : LinksReadBack scan v c n <;> simp [ho, hx, hs, linksSurvive_iff]

theorem outcome_justified : OutcomeIsJustified plan := by
  intro scan v c n
  rw [plan_eq]
  by_cases h1 : InRenameScope c n <;> by_cases h2 : EveryLinkSettled scan v c n <;>
    by_cases h3 : n.onlineOnly = true <;> by_cases h4 : n.indexed = some n.text <;>
    by_cases h5 : LinksReadBack scan v c n <;> simp [h1, h2, h3, h4, h5]

theorem renamedNote_links {scan : Scan} {v : Volume} {c : Change} {n : Note}
    (hs : InRenameScope c n) (hk : isSkip (plan scan v c n) = false) :
    (linksOf scan (renamedNote scan v c n).text).map (destAt (renamedNote scan v c n).text) =
      (linksOf scan n.text).map (fun s => rewriteDest v c n.path (destAt n.text s)) := by
  cases h : plan scan v c n with
  | skipped why => simp [h, isSkip] at hk
  | rewritten text =>
    rw [renamedNote_rewritten h]
    exact links_read_back scan v c n text h
  | unchanged =>
    have hset := ((outcome_justified scan v c n).1.1 h).resolve_left (fun hn => hn hs)
    rw [renamedNote_other (by simp [h])]
    exact List.map_congr_left fun s hm => (hset s hm).symm

theorem linkTarget_eq (scan : Scan) (v : Volume) (files : List Path) (n : Note) (i : Nat) :
    linkTarget scan v files n i =
      (((linksOf scan n.text).map (destAt n.text))[i]?).bind (fun d =>
        resolve v files n.path d.raw) := by
  simp only [linkTarget, List.getElem?_map]
  cases (linksOf scan n.text)[i]? <;> rfl

theorem renamed_keeps_target {scan : Scan} {v : Volume} {c : Change} {n : Note} {i : Nat}
    {dst dst' : Path} (wf : WellFormed c) (hs : InRenameScope c n)
    (hk : isSkip (plan scan v c n) = false) (ht : linkTarget scan v c.before n i = some dst)
    (hf : c.follow dst = some dst') :
    linkTarget scan v c.after (renamedNote scan v c n) i = some dst' := by
  rw [linkTarget_eq, renamedNote_links hs hk, renamedNote_path]
  simp only [linkTarget, Option.bind_eq_some_iff] at ht
  obtain ⟨s, hi, hr⟩ := ht
  simp only [List.getElem?_map, hi, Option.map_some, Option.bind_some]
  exact keeps_target v c n.path (destAt n.text s) dst dst' wf hr hf

theorem no_silent_break : NoLinkSilentlyBroken rewriteVault := by
  intro scan v c notes n i dst dst' wf hn hs ht hf
  by_cases hk : isSkip (plan scan v c n) = true
  · cases h : plan scan v c n with
    | unchanged => simp [h, isSkip] at hk
    | rewritten text => simp [h, isSkip] at hk
    | skipped why =>
      refine Or.inl ⟨why, mem_skipped hn h, fun ho => ?_⟩
      have hj := mt (outcome_justified scan v c n).1.2 (by simp [h])
      rw [not_or, Classical.not_not] at hj
      have := (outcome_justified scan v c n).2.2.2.1.2 ⟨hj.1, hj.2, ho⟩
      rw [h] at this
      cases this
      rfl
  · rw [Bool.not_eq_true] at hk
    refine Or.inr ⟨renamedNote scan v c n, ?_, renamedNote_path scan v c n, fun ho => ?_,
      renamed_keeps_target wf hs hk ht hf⟩
    · rw [rewriteVault_notes]
      exact List.mem_map_of_mem hn
    · rw [renamedNote_other]
      intro text h
      rw [(plan_rewritten h).2.2.1] at ho
      cases ho

theorem scan_order : ScanOrderIrrelevant plan := by
  intro scan scan' v c n h
  have hl := linksOf_perm h
  have hd : newDests scan' v c n = newDests scan v c n := by simp only [newDests, hl]
  have ht : newText scan' v c n = newText scan v c n := by simp only [newText, hd]
  have he : needsEdit scan' v c n = needsEdit scan v c n := by simp only [needsEdit, hd]
  have hs : linksSurvive scan' v c n = linksSurvive scan v c n := by
    simp only [linksSurvive, hd, ht, hl]
  unfold plan
  rw [he, hs, ht]

theorem move_order : MoveOrderIrrelevant plan := by
  intro scan v c n moves folders hm hf pm pf
  generalize hc : ({ c with moves := moves, folders := folders } : Change) = c'
  have hb : c'.before = c.before := by rw [← hc]
  have ha : c'.after = c.after := by rw [← hc]
  have hms : c'.moves = moves := by rw [← hc]
  have hfs : c'.folders = folders := by rw [← hc]
  have hfind : ∀ p, moves.find? (fun m => m.old == p) = c.moves.find? (fun m => m.old == p) :=
    find_perm hm pm
  have hffind : ∀ p, folders.find? (fun m => m.old == p) = c.folders.find? (fun m => m.old == p) :=
    find_perm hf pf
  have hmove : ∀ p, c'.move p = c.move p := fun p => by
    simp only [Change.move, moveAll, hms, hfind]
  have hfollow : ∀ p, c'.follow p = c.follow p := fun p => by
    have : moves.any (fun m => m.new == p) = c.moves.any (fun m => m.new == p) := by
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      simp only [pm.mem_iff]
    simp only [Change.follow, hms, ha, hfind, this]
  have hknown : ∀ p, p ∈ c'.knownFolders ↔ p ∈ c.knownFolders := fun p => by
    simp only [Change.knownFolders, hb, hfs, List.mem_append, List.mem_map, pf.mem_iff]
  have hrf : ∀ u, renamedFolder v c' u = renamedFolder v c u := fun u => by
    simp only [renamedFolder, pick_congr hknown, hfs, hffind]
  have hcarryFrom : ∀ w k, carryFrom v c' w k = carryFrom v c w k := fun w k => by
    induction k with
    | zero => rfl
    | succ k ih => simp only [carryFrom, hrf, ih]
  have hcarry : ∀ l, carry v c' l = carry v c l := fun l => by
    simp only [carry, hcarryFrom]
  have hrw : ∀ src d, rewriteDest v c' src d = rewriteDest v c src d := fun src d => by
    simp only [rewriteDest, followed, vacant, hb, ha, hfollow, hmove, hcarry]
  have hd : newDests scan v c' n = newDests scan v c n := by simp only [newDests, hrw]
  have ht : newText scan v c' n = newText scan v c n := by simp only [newText, hd]
  have hs : inRenameScope c' n = inRenameScope c n := by
    simp only [inRenameScope, inUndoRecord, hb, hfollow]
  have he : needsEdit scan v c' n = needsEdit scan v c n := by simp only [needsEdit, hd]
  have hl : linksSurvive scan v c' n = linksSurvive scan v c n := by simp only [linksSurvive, hd, ht]
  unfold plan
  rw [hs, he, hl, ht]

theorem hidden_note_returns : HiddenNoteReturnsUntouched plan := by
  intro scan v c back n h1 h2 h3
  have p1 : plan scan v c n = .unchanged := by
    refine (outcome_justified scan v c n).1.2 (Or.inl fun hs => h1 ?_)
    exact follow_mem (follow_ne_none hs.2.2)
  have r1 : renamed plan scan v c n = { n with path := c.move n.path } := by
    simp [renamed, p1, Note.settle]
  have p2 : plan scan v back (renamed plan scan v c n) = .unchanged := by
    rw [r1]
    exact (outcome_justified scan v back _).1.2 (Or.inl fun hs => h2 hs.2.1)
  refine ⟨by rw [p1]; rfl, by rw [p2]; rfl, ?_⟩
  rw [renamed, p2, r1]
  simp [Note.settle, h3]

theorem renamed_eq (scan : Scan) (v : Volume) (c : Change) (n : Note) :
    renamed plan scan v c n = renamedNote scan v c n := settle_eq_renamedNote scan v c n

theorem round_trip_path {scan : Scan} {v : Volume} {c : Change} {n : Note} (ok : RenameOk v c)
    (hn : n.path ∈ c.before) : (thereAndBack plan scan v c n).path = n.path := by
  rw [thereAndBack, renamed_eq, renamed_eq, renamedNote_path, renamedNote_path, ok.reverse_move hn]

theorem unindexed_unchanged {scan : Scan} {v : Volume} {c : Change} {n : Note}
    (h : n.indexed = none) : plan scan v c n = .unchanged :=
  (outcome_justified scan v c n).1.2 (Or.inl fun hs => hs.1 h)

theorem unindexed_round_trip {scan : Scan} {v : Volume} {c : Change} {n : Note}
    (h : n.indexed = none) : renamed plan scan v c n = { n with path := c.move n.path } ∧
      plan scan v c.reverse (renamed plan scan v c n) = .unchanged ∧
      (thereAndBack plan scan v c n).text = n.text := by
  have h1 : renamed plan scan v c n = { n with path := c.move n.path } := by
    simp [renamed, unindexed_unchanged h, Note.settle]
  have h2 : plan scan v c.reverse (renamed plan scan v c n) = .unchanged := by
    rw [h1]
    exact unindexed_unchanged h
  refine ⟨h1, h2, ?_⟩
  rw [thereAndBack, renamed, h2, h1]
  rfl

theorem renamedNote_indexed_ne {scan : Scan} {v : Volume} {c : Change} {n : Note}
    (h : n.indexed ≠ none) : (renamedNote scan v c n).indexed ≠ none := by
  unfold renamedNote
  split
  · simp
  · exact h

section

variable {scan : Scan} {v : Volume} {c : Change} {n : Note}

theorem RenameOk.scope (ok : RenameOk v c) (hn : n.path ∈ c.before) (hi : n.indexed ≠ none) :
    InRenameScope c n := ⟨hi, hn, by simp [ok.follow_eq hn]⟩

theorem RenameOk.reverse_scope (ok : RenameOk v c) (hn : n.path ∈ c.before)
    (hi : n.indexed ≠ none) : InRenameScope c.reverse (renamedNote scan v c n) := by
  refine ⟨renamedNote_indexed_ne hi, ?_, ?_⟩
  · rw [renamedNote_path]
    exact ok.move_mem hn
  · rw [renamedNote_path, ok.reverse_follow hn]
    simp

end

theorem reverse_keeps_targets : ReverseRenameKeepsTargets plan := by
  intro scan v c n i dst ok hn hk hk' ht
  have hp := round_trip_path (scan := scan) ok hn
  refine ⟨hp, ?_⟩
  by_cases hi : n.indexed = none
  · have htext := (unindexed_round_trip (scan := scan) (v := v) (c := c) hi).2.2
    rw [← ht]
    simp only [linkTarget, hp, htext]
  · have hd : dst ∈ c.before := by
      simp only [linkTarget, Option.bind_eq_some_iff] at ht
      obtain ⟨s, _, hr⟩ := ht
      obtain ⟨w, _, hw⟩ := resolve_eq_some.1 hr
      exact pick_mem hw
    rw [renamed_eq] at hk'
    rw [thereAndBack, renamed_eq, renamed_eq]
    exact renamed_keeps_target ok.wellFormed.reverse (ok.reverse_scope hn hi) hk'
      (renamed_keeps_target ok.wellFormed (ok.scope hn hi) hk ht (ok.follow_eq hd))
      (ok.reverse_follow hd)

end AnthologyLinks
