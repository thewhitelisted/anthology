import AnthologyIndex.RowProofs

namespace AnthologyIndex

open AnthologyWatch (Path Meta Table find keys inoAt wanted dedup
  find_none_iff find_some_mem find_of_mem find_cons find_append find_filter_key
  mem_dedup nodup_dedup)

theorem retarget_correct {env : Env} (hl : Laws env) {t1 t2 : Table} {idx1 idx2 : List Path}
    (h1 : ∀ x, x ∈ idx1 ↔ x ∈ visibleFiles env t1 ∧ x.getLast?.any env.note = true)
    (h2 : ∀ x, x ∈ idx2 ↔ x ∈ visibleFiles env t2 ∧ x.getLast?.any env.note = true)
    (src : Path) (l : Link) :
    let was : Targets := ⟨visibleFiles env t1, idx1⟩
    let now : Targets := ⟨visibleFiles env t2, idx2⟩
    retarget correct env was now (shifted correct was now) src l (targetWith correct env was src l) =
      targetWith correct env now src l := by
  dsimp only
  unfold retarget
  have hrel : correct.relink = .byKey := rfl
  simp only [hrel]
  by_cases hm : (shifted correct ⟨visibleFiles env t1, idx1⟩ ⟨visibleFiles env t2, idx2⟩).any
      (fun p => env.foldPath p == env.linkKey src l) = true
  · simp [hm]
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]
    have hiff : ∀ x, env.foldPath x = env.linkKey src l →
        (x ∈ visibleFiles env t1 ↔ x ∈ visibleFiles env t2) := by
      intro x hx
      have hnot : x ∉ shifted correct ⟨visibleFiles env t1, idx1⟩ ⟨visibleFiles env t2, idx2⟩ := by
        intro hmem
        exact hm (List.any_eq_true.2 ⟨x, hmem, beq_iff_eq.2 hx⟩)
      unfold shifted at hnot
      simp only [correct, reduceCtorEq, ↓reduceIte, List.mem_filter, mem_dedup, List.mem_append,
        bne_iff_ne, ne_eq, List.contains_eq_mem, not_and] at hnot
      by_cases hx1 : x ∈ visibleFiles env t1
      · by_cases hx2 : x ∈ visibleFiles env t2
        · exact ⟨fun _ => hx2, fun _ => hx1⟩
        · exfalso
          have := hnot (Or.inl hx1)
          simp [hx1, hx2] at this
      · by_cases hx2 : x ∈ visibleFiles env t2
        · exfalso
          have := hnot (Or.inr hx2)
          simp [hx1, hx2] at this
        · exact ⟨fun h => absurd h hx1, fun h => absurd h hx2⟩
    unfold targetWith
    simp only [correct, Bool.false_or]
    have hres := hl.resolve_by_key (visibleFiles env t1) (visibleFiles env t2) src l hiff
    rw [hres]
    cases hr : env.resolve (visibleFiles env t2) src l with
    | none => rfl
    | some x =>
      have hxk := hl.resolve_has_key (visibleFiles env t2) src l x hr
      have hxvis := hiff x hxk
      have hxidx : x ∈ idx1 ↔ x ∈ idx2 := by rw [h1, h2, hxvis]
      simp only [Option.filter_some, List.contains_eq_mem]
      by_cases hx : x ∈ idx1
      · simp [hx, hxidx.1 hx]
      · have hx' : x ∉ idx2 := fun h => hx (hxidx.2 h)
        simp [hx, hx']

theorem linkWrites_apply_aux {env : Env} (hl : Laws env) {t1 t2 : Table} {idx1 idx2 : List Path}
    (h1 : ∀ x, x ∈ idx1 ↔ x ∈ visibleFiles env t1 ∧ x.getLast?.any env.note = true)
    (h2 : ∀ x, x ∈ idx2 ↔ x ∈ visibleFiles env t2 ∧ x.getLast?.any env.note = true)
    (r o : FileRow) (hol : o.links = r.links)
    (hrl : r.links = (parsedLinks env r.content).map (fun l => (l, targetWith correct env ⟨visibleFiles env t1, idx1⟩ r.path l))) :
    let was : Targets := ⟨visibleFiles env t1, idx1⟩
    let now : Targets := ⟨visibleFiles env t2, idx2⟩
    (linkWrites correct env was now (shifted correct was now) r).foldl stored
      (fun q => if q = r.path then some o else none) r.path =
      some { o with links := (parsedLinks env r.content).map (fun l => (l, targetWith correct env now r.path l)) } := by
  let was : Targets := ⟨visibleFiles env t1, idx1⟩
  let now : Targets := ⟨visibleFiles env t2, idx2⟩
  let moved := shifted correct was now
  have hret : ∀ l, retarget correct env was now moved r.path l (targetWith correct env was r.path l) =
      targetWith correct env now r.path l :=
    fun l => retarget_correct hl h1 h2 r.path l
  have hgen : ∀ (k : Nat) (ls : List (Link × Option Path)) (cur : List (Link × Option Path)),
      (∀ j (hj : j < ls.length), cur[k + j]? = some ls[j]) →
      (∀ x ∈ ls, x.2 = targetWith correct env was r.path x.1) →
      ((ls.zipIdx k).map (fun x =>
        let t := retarget correct env was now moved r.path x.1.1 x.1.2
        if t = x.1.2 && correct.relink != .everything then [] else [Write.link r.path x.2 t])).flatten.foldl
        stored (fun q => if q = r.path then some { o with links := cur } else none) r.path =
      some { o with links := cur.mapIdx (fun idx entry =>
        if k ≤ idx ∧ idx < k + ls.length then (entry.1, targetWith correct env now r.path entry.1) else entry) } := by
    intro k ls
    induction ls generalizing k with
    | nil =>
      intro cur _ _
      simp only [List.zipIdx_nil, List.map_nil, List.flatten_nil, List.foldl_nil, List.length_nil,
        Nat.add_zero]
      have heq : cur = cur.mapIdx (fun idx entry =>
          if k ≤ idx ∧ idx < k then (entry.1, targetWith correct env now r.path entry.1) else entry) := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.getElem_mapIdx]
          split
          · omega
          · rfl
      rw [← heq]; simp
    | cons x xs ih =>
      intro cur hcur hxs
      rw [List.zipIdx_cons, List.map_cons, List.flatten_cons, List.foldl_append]
      have hx2 : x.2 = targetWith correct env was r.path x.1 := hxs x (List.mem_cons_self ..)
      have hretx : retarget correct env was now moved r.path x.1 x.2 = targetWith correct env now r.path x.1 := by
        rw [hx2]; exact hret x.1
      have hcur0 : cur[k]? = some x := by
        have := hcur 0 (by simp)
        simpa using this
      have hcur_len : k < cur.length := by
        cases hlt : decide (k < cur.length) with
        | true => exact of_decide_eq_true hlt
        | false =>
          have hge : cur.length ≤ k := by have := of_decide_eq_false hlt; omega
          rw [List.getElem?_eq_none hge] at hcur0
          cases hcur0
      let cur1 := cur.modify k (fun l => (l.1, targetWith correct env now r.path x.1))
      have hstep : (if retarget correct env was now moved r.path x.1 x.2 = x.2 && correct.relink != .everything then []
          else [Write.link r.path k (retarget correct env was now moved r.path x.1 x.2)]).foldl
          stored (fun q => if q = r.path then some { o with links := cur } else none) =
          fun q => if q = r.path then some { o with links := cur1 } else none := by
        funext q
        rw [hretx]
        split <;> rename_i hcond
        · simp only [List.foldl_nil]
          have heq : targetWith correct env now r.path x.1 = x.2 := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            exact hcond.1
          by_cases hqr : q = r.path
          · subst hqr
            simp only [↓reduceIte]
            have hcur_eq : cur = cur1 := by
              apply List.ext_getElem
              · simp [cur1]
              · intro i hi1 hi2
                simp only [cur1, List.getElem_modify]
                by_cases hik : k = i
                · subst hik
                  simp only [↓reduceIte]
                  have hxget : cur[k] = x := by
                    rw [List.getElem?_eq_getElem hi1] at hcur0
                    exact Option.some.inj hcur0
                  rw [hxget]
                  cases x with | mk a b => simp [heq]
                · simp [hik]
            rw [hcur_eq]
          · simp [hqr]
        · simp only [List.foldl_cons, List.foldl_nil, stored]
          by_cases hqr : q = r.path
          · subst hqr; simp [cur1]
          · simp [hqr]
      rw [hstep]
      have hcur1 : ∀ j (hj : j < xs.length), cur1[k + 1 + j]? = some xs[j] := by
        intro j hj
        have hne : k ≠ k + 1 + j := by omega
        have hget := hcur (j + 1) (by simp; omega)
        have heq : k + (j + 1) = k + 1 + j := by omega
        rw [heq] at hget
        simp only [cur1, List.getElem?_modify]
        rw [hget]
        simp [hne]
      rw [ih (k + 1) cur1 hcur1 (fun y hy => hxs y (List.mem_cons_of_mem x hy))]
      have hfin : cur1.mapIdx (fun idx entry =>
          if k + 1 ≤ idx ∧ idx < k + 1 + xs.length then (entry.1, targetWith correct env now r.path entry.1) else entry) =
          cur.mapIdx (fun idx entry =>
          if k ≤ idx ∧ idx < k + (x :: xs).length then (entry.1, targetWith correct env now r.path entry.1) else entry) := by
        apply List.ext_getElem
        · simp [cur1]
        · intro i hi1 hi2
          simp only [List.getElem_mapIdx, cur1, List.getElem_modify]
          by_cases hik : k = i
          · subst hik
            have hxget : cur[k] = x := by
              rw [List.getElem?_eq_getElem hcur_len] at hcur0
              exact Option.some.inj hcur0
            simp only [List.length_cons, Nat.le_refl, true_and, show ¬ (k + 1 ≤ k ∧ k < k + 1 + xs.length) by omega,
              ↓reduceIte, show k < k + (xs.length + 1) by omega, hxget]
          · simp only [hik, ↓reduceIte, List.length_cons]
            by_cases hc : k + 1 ≤ i ∧ i < k + 1 + xs.length
            · have hc' : k ≤ i ∧ i < k + (xs.length + 1) := by omega
              simp [hc, hc']
            · have hc' : ¬(k ≤ i ∧ i < k + (xs.length + 1)) := by omega
              simp [hc, hc']
      rw [hfin]
  unfold linkWrites
  have h0 := hgen 0 r.links o.links
    (fun j hj => by rw [hol]; simp [List.getElem?_eq_getElem hj])
    (fun x hx => by
      rw [hrl, List.mem_map] at hx
      obtain ⟨l, _, rfl⟩ := hx
      rfl)
  have hfull : o.links.mapIdx (fun idx entry =>
      if 0 ≤ idx ∧ idx < 0 + r.links.length then (entry.1, targetWith correct env now r.path entry.1) else entry) =
      (parsedLinks env r.content).map (fun l => (l, targetWith correct env now r.path l)) := by
    rw [hol, hrl]
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_mapIdx, List.getElem_map, Nat.zero_le, Nat.zero_add, true_and]
      have hlt : i < (parsedLinks env r.content).length := by simpa using hi2
      simp [hlt]
  rw [hfull] at h0
  exact h0

structure IndexWF (env : Env) (i : Index) : Prop extends CoreWF env i where
  rows_exact : ∀ p, i.rowAt p =
    (settle correct env [] i.state p).map (linked correct env ⟨visibleFiles env i.table, i.paths⟩)

theorem indexWF_empty (env : Env) : IndexWF env .empty where
  toCoreWF := coreWF_empty env
  rows_exact := fun _ => by simp [Index.empty, Index.rowAt, rowIn, settle, Index.state, find]

theorem indexWF_mem_paths_iff {env : Env} {i : Index} (hw : IndexWF env i) (p : Path) :
    p ∈ i.paths ↔ p ∈ visibleFiles env i.table ∧ p.getLast?.any env.note = true := by
  unfold Index.paths
  rw [← rowIn_isSome_iff]
  change (i.rowAt p).isSome = true ↔ _
  rw [hw.rows_exact p, Option.isSome_map, settle_isSome_iff, mem_visibleFiles_iff]
  unfold eligible
  constructor
  · intro ⟨h1, h2⟩
    have ⟨h2a, h2b⟩ := Bool.and_eq_true_iff.1 h2
    exact ⟨⟨h1, h2a⟩, h2b⟩
  · intro ⟨⟨h1, h2a⟩, h2b⟩
    exact ⟨h1, Bool.and_eq_true_iff.2 ⟨h2a, h2b⟩⟩

theorem not_scope_settle_eq {env : Env} {i : Index} (hw : IndexWF env i)
    (tbl : Table) (u : List Path) (mem : Memory) (msg : Msg) (q : Path)
    (hq : q ∉ (dedup (keys tbl ++ i.paths)).filter (fun p =>
      touched i.state ⟨tbl, u, mem⟩ p || (correct.rewritesTouched && namesWith correct env msg p))) :
    settle correct env [] ⟨tbl, u, mem⟩ q = settle correct env [] i.state q := by
  by_cases hmem : q ∈ keys tbl ++ i.paths
  · have hnt : touched i.state ⟨tbl, u, mem⟩ q = false := by
      cases ht : touched i.state ⟨tbl, u, mem⟩ q with
      | false => rfl
      | true => exact absurd (List.mem_filter.2 ⟨mem_dedup.2 hmem, by simp [ht]⟩) hq
    unfold touched at hnt
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hnt
    rcases hnt with ⟨⟨hft, hka⟩, hbl⟩
    have hft' : find i.table q = find tbl q := hft
    have hbl' : blocked i.unreadable q = blocked u q := hbl
    unfold settle
    dsimp only [Index.state]
    rw [← hft', ← hbl']
    cases hf : find i.table q with
    | none => rfl
    | some m =>
      have hka' : knownOf i.memory m.ino = knownOf mem m.ino := by
        unfold knownAt at hka
        dsimp only [Index.state] at hka
        rw [← hft', hf] at hka
        exact hka
      simp only [fits, hka']
  · rw [List.mem_append, not_or] at hmem
    have h1 : find tbl q = none := find_none_iff.2 hmem.1
    have h2 : i.rowAt q = none := rowIn_none_iff.2 hmem.2
    have h3 : settle correct env [] i.state q = none := by
      have := hw.rows_exact q
      rw [h2] at this
      cases hs : settle correct env [] i.state q with
      | none => rfl
      | some r => simp [hs] at this
    rw [h3]
    simp [settle, h1]

theorem indexed_mem_iff {env : Env} {i : Index} (hw : IndexWF env i)
    (tbl : Table) (u : List Path) (mem : Memory) (msg : Msg) (view : Disk) (q : Path) :
    let after : State := ⟨tbl, u, mem⟩
    let scope := (dedup (keys tbl ++ i.paths)).filter (fun p =>
      touched i.state after p || (correct.rewritesTouched && namesWith correct env msg p))
    let settled := scope.map (fun p => (p, settle correct env view after p))
    let indexed := i.paths.filter (fun p => !scope.contains p) ++
      (settled.filter (·.2.isSome)).map (·.1)
    q ∈ indexed ↔ (settle correct env [] after q).isSome = true := by
  intro after scope settled indexed
  simp only [indexed, List.mem_append, List.mem_filter, List.contains_eq_mem, Bool.not_eq_true',
    decide_eq_false_iff_not, List.mem_map, settled, Prod.exists]
  constructor
  · rintro (⟨hq1, hq2⟩ | ⟨r, o, ⟨⟨x, hx, hreq⟩, ho⟩, rfl⟩)
    · rw [not_scope_settle_eq hw tbl u mem msg q hq2]
      have hsome : (i.rowAt q).isSome = true := rowIn_isSome_iff.2 hq1
      rw [hw.rows_exact q, Option.isSome_map] at hsome
      exact hsome
    · cases hreq
      rw [settle_correct_view_indep env view [] after] at ho
      exact ho
  · intro hs
    by_cases hsc : q ∈ scope
    · right
      exact ⟨q, settle correct env view after q, ⟨⟨q, hsc, rfl⟩,
        by rw [settle_correct_view_indep env view [] after]; exact hs⟩, rfl⟩
    · left
      refine ⟨?_, hsc⟩
      rw [not_scope_settle_eq hw tbl u mem msg q hsc] at hs
      apply rowIn_isSome_iff.1
      change (i.rowAt q).isSome = true
      rw [hw.rows_exact q, Option.isSome_map]
      exact hs

theorem refresh_rows_exact_aux {env : Env} (hl : Laws env) {i : Index} (hw : IndexWF env i)
    (tbl : Table) (u : List Path) (mem : Memory) (msg : Msg) (view : Disk) :
    let after : State := ⟨tbl, u, mem⟩
    let scope := (dedup (keys tbl ++ i.paths)).filter (fun p =>
      touched i.state after p || (correct.rewritesTouched && namesWith correct env msg p))
    let settled := scope.map (fun p => (p, settle correct env view after p))
    let indexed := i.paths.filter (fun p => !scope.contains p) ++
      (settled.filter (·.2.isSome)).map (·.1)
    let was : Targets := ⟨shownFilesWith correct env view i.table, i.paths⟩
    let now : Targets := ⟨shownFilesWith correct env view tbl, indexed⟩
    let rowPart := settled.flatMap (fun x => rowWrites correct env now x.1 (i.rowAt x.1) x.2)
    let moved := shifted correct was now
    let linkPart := (i.rows.filter (fun r => !(rowsWritten rowPart).contains r.path)).flatMap
      (linkWrites correct env was now moved)
    let rows' := (rowPart ++ linkPart).foldl (applyWrite correct) i.rows
    (∀ p, rowIn rows' p = (settle correct env [] after p).map (linked correct env ⟨visibleFiles env tbl, indexed⟩)) ∧
    (∀ p, rowIn rows' p = (settle correct env [] after p).map (linked correct env ⟨visibleFiles env tbl, rows'.map (·.path)⟩)) := by
  intro after scope settled indexed was now rowPart moved linkPart rows'
  have hscope_nd : scope.Nodup := (nodup_dedup _).filter _
  have hsettle_eq : ∀ q, settle correct env view after q = settle correct env [] after q :=
    fun q => settle_correct_view_indep env view [] after q
  have hindexed_iff : ∀ q, q ∈ indexed ↔ (settle correct env [] after q).isSome = true :=
    indexed_mem_iff hw tbl u mem msg view
  have hindexed_vis : ∀ x, x ∈ indexed ↔ x ∈ visibleFiles env tbl ∧ x.getLast?.any env.note = true := by
    intro x
    rw [hindexed_iff, settle_isSome_iff, mem_visibleFiles_iff]
    unfold eligible
    constructor
    · intro ⟨h1, h2⟩
      have ⟨h2a, h2b⟩ := Bool.and_eq_true_iff.1 h2
      exact ⟨⟨h1, h2a⟩, h2b⟩
    · intro ⟨⟨h1, h2a⟩, h2b⟩
      exact ⟨h1, Bool.and_eq_true_iff.2 ⟨h2a, h2b⟩⟩
  have hwas : was = ⟨visibleFiles env i.table, i.paths⟩ := by simp [was, shownFilesWith_correct]
  have hnow : now = ⟨visibleFiles env tbl, indexed⟩ := by simp [now, shownFilesWith_correct]
  have h1 : ∀ p, rowIn rows' p = (settle correct env [] after p).map (linked correct env ⟨visibleFiles env tbl, indexed⟩) := by
    intro p
    have hrp : rowPart.filter (fun w => w.path == p) =
        if p ∈ scope then rowWrites correct env now p (i.rowAt p) (settle correct env view after p) else [] :=
      rowPart_filter_path (fun _ _ hs => settle_path hs) hscope_nd p
    have hlp := linkPart_filter_path (env := env) (was := was) (now := now) (moved := moved)
      (skip := rowsWritten rowPart) hw.paths_nodup p
    have hlink_gen : ∀ (r o : FileRow) (f : Path → Option FileRow),
        f p = some o → r.path = p → o.links = r.links →
        r.links = (parsedLinks env r.content).map (fun l => (l, targetWith correct env was p l)) →
        (linkWrites correct env was now moved r).foldl stored f p =
          some { o with links := (parsedLinks env r.content).map (fun l => (l, targetWith correct env now p l)) } := by
      intro r o f hf hrp' hol hrl
      rw [foldl_stored_congr (r2 := fun q => if q = p then some o else none) (by simp [hf])]
      subst hrp'
      simp only [moved, hwas, hnow] at hrl ⊢
      exact linkWrites_apply_aux hl (indexWF_mem_paths_iff hw) hindexed_vis r o hol hrl
    change rowIn ((rowPart ++ linkPart).foldl (applyWrite correct) i.rows) p = _
    rw [foldl_applyWrite_rowIn, foldl_stored_filter_path]
    simp only [List.filter_append, List.foldl_append]
    rw [hrp, hlp]
    by_cases hsc : p ∈ scope
    · simp only [hsc, ↓reduceIte]
      rw [hsettle_eq p]
      cases ho : i.rowAt p with
      | none =>
        have ho' : rowIn i.rows p = none := ho
        simp only [ho', List.foldl_nil]
        cases hn : settle correct env [] after p with
        | none => simp [rowWrites, ho']
        | some n =>
          have hnp := settle_path hn
          simp [rowWrites, stored, linked, hnp, hnow]
      | some o =>
        have ho' : rowIn i.rows p = some o := ho
        have hop : o.path = p := (rowIn_some_mem ho).2
        have hor_links : o.links = (parsedLinks env o.content).map (fun l => (l, targetWith correct env was p l)) := by
          have := hw.rows_exact p
          rw [ho] at this
          cases hs : settle correct env [] i.state p with
          | none => simp [hs] at this
          | some os =>
            have hosp := settle_path hs
            simp only [hs, Option.map_some, Option.some.injEq] at this
            rw [this]
            simp [linked, hwas, hosp]
        simp only [ho']
        cases hn : settle correct env [] after p with
        | none =>
          have hcont : p ∈ rowsWritten rowPart := by
            rw [← List.contains_iff_mem, rowsWritten_contains_iff, hrp]
            simp only [hsc, ↓reduceIte, hsettle_eq p, ho, hn, rowWrites]
            exact ⟨.drop p, List.mem_singleton_self _, trivial⟩
          simp [rowWrites, hcont, stored]
        | some n =>
          have hnp := settle_path hn
          have hrw_eq : rowWrites correct env now p (some o) (some n) =
              if o.content = n.content then (if o.stale = n.stale then [] else [.stale p n.stale])
              else [.put (linked correct env now n)] := by
            simp [rowWrites, correct]
          rw [hrw_eq]
          by_cases hce : o.content = n.content
          · have hncont : (rowsWritten rowPart).contains p = false := by
              cases hc : (rowsWritten rowPart).contains p with
              | false => rfl
              | true =>
                rw [rowsWritten_contains_iff, hrp] at hc
                simp only [hsc, ↓reduceIte, hsettle_eq p, ho, hn, hrw_eq, hce] at hc
                by_cases hse : o.stale = n.stale <;> simp [hse] at hc
            simp only [hce, ↓reduceIte, hncont, Bool.not_false]
            by_cases hse : o.stale = n.stale
            · simp only [hse, ↓reduceIte, List.foldl_nil]
              have hlg := hlink_gen o o (rowIn i.rows) ho' hop rfl hor_links
              rw [hlg]
              simp only [Option.map_some, Option.some.injEq, linked, hnow]
              cases o; cases n
              simp only at hop hnp hce hse
              subst hop hnp hce hse; rfl
            · simp only [hse, ↓reduceIte, List.foldl_cons, List.foldl_nil]
              have hlg := hlink_gen o { o with stale := n.stale } (stored (rowIn i.rows) (.stale p n.stale))
                (by simp [stored, ho']) hop rfl hor_links
              rw [hlg]
              simp only [Option.map_some, Option.some.injEq, linked, hnow]
              cases o; cases n
              simp only at hop hnp hce
              subst hop hnp hce; rfl
          · have hcont : p ∈ rowsWritten rowPart := by
              rw [← List.contains_iff_mem, rowsWritten_contains_iff, hrp]
              simp only [hsc, ↓reduceIte, hsettle_eq p, ho, hn, hrw_eq, hce, ↓reduceIte]
              exact ⟨.put (linked correct env now n), List.mem_singleton_self _, trivial⟩
            simp [hce, hcont, stored, linked, hnp, hnow]
    · simp only [hsc, ↓reduceIte, List.foldl_nil]
      rw [not_scope_settle_eq hw tbl u mem msg p hsc]
      have hncont : (rowsWritten rowPart).contains p = false := by
        cases hc : (rowsWritten rowPart).contains p with
        | false => rfl
        | true => rw [rowsWritten_contains_iff, hrp] at hc; simp [hsc] at hc
      cases ho : i.rowAt p with
      | none =>
        have ho' : rowIn i.rows p = none := ho
        have := hw.rows_exact p
        rw [ho] at this
        cases hs : settle correct env [] i.state p with
        | none => simp [ho']
        | some os => simp [hs] at this
      | some o =>
        have ho' : rowIn i.rows p = some o := ho
        have hop : o.path = p := (rowIn_some_mem ho).2
        have := hw.rows_exact p
        rw [ho] at this
        cases hs : settle correct env [] i.state p with
        | none => simp [hs] at this
        | some os =>
          have hosp := settle_path hs
          simp only [hs, Option.map_some, Option.some.injEq] at this
          have hor_links : o.links = (parsedLinks env o.content).map (fun l => (l, targetWith correct env was p l)) := by
            rw [this]; simp [linked, hwas, hosp]
          simp only [ho', hncont, Bool.not_false, ↓reduceIte]
          have hlg := hlink_gen o o (rowIn i.rows) ho' hop rfl hor_links
          rw [hlg, this]
          simp [linked, hnow, hosp]
  refine ⟨h1, fun p => ?_⟩
  have hpeq : ∀ q, q ∈ rows'.map (·.path) ↔ q ∈ indexed := by
    intro q
    rw [← rowIn_isSome_iff, h1 q, Option.isSome_map, hindexed_iff q]
  rw [h1 p]
  cases settle correct env [] after p with
  | none => rfl
  | some r =>
    simp only [Option.map_some, Option.some.injEq]
    unfold linked
    congr 1
    apply List.map_congr_left
    intro l _
    congr 1
    unfold targetWith
    simp only [correct, Bool.false_or]
    cases env.resolve (visibleFiles env tbl) r.path l with
    | none => rfl
    | some q =>
      simp only [Option.filter_some, List.contains_eq_mem]
      by_cases hq : q ∈ indexed
      · simp [hq, (hpeq q).2 hq]
      · have hq' : q ∉ rows'.map (·.path) := fun hm => hq ((hpeq q).1 hm)
        simp [hq, hq']

theorem indexWF_step {env : Env} (hl : Laws env) {i : Index} (hw : IndexWF env i) (s : Step) :
    IndexWF env (stepWith correct env i s).index := by
  cases hm : s.msg with
  | rootLost =>
    simp [stepWith, hm, correct, quiet]
    exact hw
  | _ =>
    have hstep : stepWith correct env i s = refresh correct env i s := by
      unfold stepWith; rw [hm]
    rw [hstep]
    refine {
      toCoreWF := by rw [← hstep]; exact coreWF_step hw.toCoreWF s
      rows_exact := fun p => by
        unfold refresh
        dsimp only
        rw [prune_correct, filesWith_correct]
        exact (refresh_rows_exact_aux hl hw (files (nextEntries correct i s))
          (nextUnreadable correct env i s.msg)
          (gather correct env i (files (nextEntries correct i s)) (nextUnreadable correct env i s.msg) s).memory
          s.msg s.view).2 p
    }

theorem indexWF_run {env : Env} (hl : Laws env) (steps : List Step) :
    IndexWF env (run correct env steps) := by
  have h : ∀ (steps : List Step) (i : Index), IndexWF env i → IndexWF env (runFrom correct env i steps) := by
    intro steps
    induction steps with
    | nil => intro i hw; exact hw
    | cons s rest ih => intro i hw; exact ih _ (indexWF_step hl hw s)
  exact h steps .empty (indexWF_empty env)

theorem rows_are_eligible_files_proof : RowsAreEligibleFiles correct := by
  intro env steps p hl
  have hw := indexWF_run hl steps
  rw [hw.rows_exact p, Option.isSome_map]
  cases hf : find (run correct env steps).table p with
  | none => simp [settle, Index.state, hf]
  | some m =>
    have hkf := hw.table_files (p, m) (find_some_mem hf)
    have hkind : m.kind = .file := of_decide_eq_true (Bool.and_eq_true_iff.1 hkf).2
    simp only [settle, Index.state, hf, listedWith_correct, hkind, Option.any_some, decide_true, Bool.true_and]
    cases eligible env p <;> rfl

theorem rows_show_last_known_proof : RowsShowLastKnown correct := by
  intro env steps p r hl hr
  have hw := indexWF_run hl steps
  rw [hw.rows_exact p] at hr
  cases hf : find (run correct env steps).table p with
  | none => simp [settle, Index.state, hf] at hr
  | some m =>
    unfold settle at hr
    simp only [Index.state, hf, listedWith_correct] at hr
    by_cases hel : eligible env p = true
    · simp only [hel, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at hr
      rw [← hr]
      refine ⟨m, rfl, ?_, ?_⟩
      · simp [linked, contentOf, correct]
      · have huf : correct.unreadableIsFresh = false := rfl
        have hsk : correct.skip = .sameStat := rfl
        simp only [linked, huf, Bool.not_false, Bool.and_true, Bool.or_eq_false_iff,
          Bool.not_eq_false']
        constructor
        · rintro ⟨⟨ho, hb⟩, hfit⟩
          refine ⟨ho, hb, ?_⟩
          unfold fits at hfit
          cases hk : knownOf (run correct env steps).memory m.ino with
          | none => simp [hk] at hfit
          | some k =>
            simp only [hk, Option.any_some] at hfit
            cases hs : k.stat with
            | none => simp [hs] at hfit
            | some o =>
              simp only [hs, Option.any_some, hsk, reduceCtorEq, ↓reduceIte, beq_iff_eq] at hfit
              exact ⟨k, rfl, by rw [hs, hfit]⟩
        · rintro ⟨ho, hb, k, hk, hs⟩
          refine ⟨⟨ho, hb⟩, ?_⟩
          unfold fits
          simp [hk, hs, hsk]
    · have hne : (!eligible env p) = true := by simp [hel]
      simp [hne] at hr

theorem links_match_vault_proof : LinksMatchVault correct := by
  intro env steps p r hl hr
  have hw := indexWF_run hl steps
  rw [hw.rows_exact p] at hr
  cases hs : settle correct env [] (run correct env steps).state p with
  | none => simp [hs] at hr
  | some s0 =>
    have hsp := settle_path hs
    simp only [hs, Option.map_some, Option.some.injEq] at hr
    rw [← hr]
    simp only [linked, hsp]
    apply List.map_congr_left
    intro l _
    congr 1
    unfold targetWith
    have ham : correct.among = .visible := rfl
    have hlc : correct.linkChoice = .resolver := rfl
    have hku : correct.keepsUnindexedTargets = false := rfl
    simp only [ham, hlc, hku, Bool.false_or]
    cases hres : env.resolve (visibleFiles env (run correct env steps).table) p l with
    | none => simp
    | some q =>
      simp only [Option.filter_some, List.contains_eq_mem, Index.paths]
      by_cases hq : q ∈ (run correct env steps).rows.map (·.path)
      · have hsome : ((run correct env steps).rowAt q).isSome = true := rowIn_isSome_iff.2 hq
        simp [hq, hsome]
      · have hq' : ((run correct env steps).rowAt q).isSome = false := by
          cases hr' : (run correct env steps).rowAt q with
          | none => rfl
          | some _ => exact absurd (rowIn_isSome_iff.1 (by change ((run correct env steps).rowAt q).isSome = true; rw [hr']; rfl)) hq
        simp [hq, hq']

theorem writes_are_enough_proof : WritesAreEnough correct := by
  intro env steps s hl
  have hw := indexWF_run hl steps
  have hw' := indexWF_step hl hw s
  refine ⟨hw'.paths_nodup, ?_⟩
  intro p
  cases hm : s.msg with
  | rootLost =>
    simp [stepWith, hm, correct, quiet]
  | _ =>
    have hstep : stepWith correct env (run correct env steps) s = refresh correct env (run correct env steps) s := by
      unfold stepWith; rw [hm]
    rw [hstep]
    unfold refresh
    dsimp only
    have hlo : (fun w => correct.leavesOut != some (kindOf (run correct env steps) w)) = fun _ => true := by
      funext w; rfl
    rw [hlo, filter_all]
    exact (foldl_applyWrite_rowIn _ _ p).symm

theorem write_subject_nodup_linkWrites (env : Env) (was now : Targets) (moved : List Path) (r : FileRow) :
    ((linkWrites correct env was now moved r).map Write.subject).Nodup := by
  have hgen : ∀ (k : Nat) (ls : List (Link × Option Path)),
      (((ls.zipIdx k).map (fun x =>
        let t := retarget correct env was now moved r.path x.1.1 x.1.2
        if t = x.1.2 && correct.relink != .everything then [] else [Write.link r.path x.2 t])).flatten.map
        Write.subject).Nodup ∧
      ∀ s ∈ ((ls.zipIdx k).map (fun x =>
        let t := retarget correct env was now moved r.path x.1.1 x.1.2
        if t = x.1.2 && correct.relink != .everything then [] else [Write.link r.path x.2 t])).flatten.map
        Write.subject, k + 2 ≤ s.2 := by
    intro k ls
    induction ls generalizing k with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨hnd, hge⟩ := ih (k + 1)
      rw [List.zipIdx_cons, List.map_cons, List.flatten_cons, List.map_append]
      dsimp only
      split
      · simp only [List.map_nil, List.nil_append]
        exact ⟨hnd, fun s hs => Nat.le_of_succ_le (hge s hs)⟩
      · simp only [List.map_cons, List.map_nil, List.singleton_append, Write.subject, List.nodup_cons]
        refine ⟨⟨fun hm => ?_, hnd⟩, ?_⟩
        · have := hge (r.path, k + 2) hm
          omega
        · intro s hs
          rcases List.mem_cons.1 hs with rfl | hs
          · exact Nat.le_refl _
          · exact Nat.le_of_succ_le (hge s hs)
  exact (hgen 0 r.links).1

theorem refresh_writes_only_needed {env : Env} (hl : Laws env) {i : Index} (hwi : IndexWF env i)
    (tbl : Table) (fs : List (Path × Nat)) (u : List Path) (mem : Memory) (msg : Msg) (view : Disk) :
    let after : State := ⟨tbl, u, mem⟩
    let scope := (dedup (keys tbl ++ i.paths)).filter (fun p =>
      touched i.state after p || (correct.rewritesTouched && namesWith correct env msg p))
    let settled := scope.map (fun p => (p, settle correct env view after p))
    let indexed := i.paths.filter (fun p => !scope.contains p) ++
      (settled.filter (·.2.isSome)).map (·.1)
    let was : Targets := ⟨shownFilesWith correct env view i.table, i.paths⟩
    let now : Targets := ⟨shownFilesWith correct env view tbl, indexed⟩
    let rowPart := settled.flatMap (fun x => rowWrites correct env now x.1 (i.rowAt x.1) x.2)
    let moved := shifted correct was now
    let linkPart := (i.rows.filter (fun r => !(rowsWritten rowPart).contains r.path)).flatMap
      (linkWrites correct env was now moved)
    let writes := rowPart ++ linkPart
    let j : Index := ⟨tbl, fs, u, mem, writes.foldl (applyWrite correct) i.rows⟩
    (writes.map Write.subject).Nodup ∧ ∀ w ∈ writes, needed i j w = true := by
  intro after scope settled indexed was now rowPart moved linkPart writes j
  have hscope_nd : scope.Nodup := (nodup_dedup _).filter _
  have hrp_nd : (rowPart.map Write.subject).Nodup ∧ ∀ w ∈ rowPart, (w.subject).2 ≤ 1 := by
    have hrw_nd : ∀ q o n, (∀ r, n = some r → r.path = q) →
        ((rowWrites correct env now q o n).map Write.subject).Nodup ∧
        ∀ w ∈ rowWrites correct env now q o n, w.subject.1 = q ∧ w.subject.2 ≤ 1 := by
      intro q o n hnp
      cases o with
      | none =>
        cases n with
        | none => simp [rowWrites]
        | some n =>
          simp only [rowWrites, List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil,
            not_false_eq_true, List.nodup_nil, and_self, true_and, List.mem_singleton]
          intro w hw; subst hw; simp [Write.subject, linked, hnp n rfl]
      | some o =>
        cases n with
        | none =>
          simp only [rowWrites, List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil,
            not_false_eq_true, List.nodup_nil, and_self, true_and, List.mem_singleton]
          intro w hw; subst hw; simp [Write.subject]
        | some n =>
          have hrw_eq : rowWrites correct env now q (some o) (some n) =
              if o.content = n.content then (if o.stale = n.stale then [] else [.stale q n.stale])
              else [.put (linked correct env now n)] := by simp [rowWrites, correct]
          rw [hrw_eq]
          by_cases hce : o.content = n.content
          · by_cases hse : o.stale = n.stale
            · simp [hce, hse]
            · simp only [hce, hse, ↓reduceIte, List.map_cons, List.map_nil, List.nodup_cons,
                List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, true_and, List.mem_singleton]
              intro w hw; subst hw; simp [Write.subject]
          · simp only [hce, ↓reduceIte, List.map_cons, List.map_nil, List.nodup_cons,
              List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, true_and, List.mem_singleton]
            intro w hw; subst hw; simp [Write.subject, linked, hnp n rfl]
    have hflat : ∀ (xs : List Path), xs.Nodup →
        (((xs.map (fun p => (p, settle correct env view after p))).flatMap
          (fun x => rowWrites correct env now x.1 (i.rowAt x.1) x.2)).map Write.subject).Nodup ∧
        ∀ w ∈ (xs.map (fun p => (p, settle correct env view after p))).flatMap
          (fun x => rowWrites correct env now x.1 (i.rowAt x.1) x.2), w.subject.1 ∈ xs ∧ w.subject.2 ≤ 1 := by
      intro xs
      induction xs with
      | nil => simp
      | cons q qs ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        obtain ⟨hih1, hih2⟩ := ih hnd.2
        obtain ⟨hq1, hq2⟩ := hrw_nd q (i.rowAt q) (settle correct env view after q) (fun _ hs => settle_path hs)
        simp only [List.map_cons, List.flatMap_cons, List.map_append]
        constructor
        · rw [List.nodup_append]
          refine ⟨hq1, hih1, ?_⟩
          intro a ha b hb hab
          subst hab
          rw [List.mem_map] at ha hb
          obtain ⟨w1, hw1, rfl⟩ := ha
          obtain ⟨w2, hw2, hw2e⟩ := hb
          have h1 := (hq2 w1 hw1).1
          have h2 := (hih2 w2 hw2).1
          rw [hw2e, h1] at h2
          exact hnd.1 h2
        · intro w hw
          rcases List.mem_append.1 hw with hw | hw
          · exact ⟨(hq2 w hw).1 ▸ List.mem_cons_self .., (hq2 w hw).2⟩
          · exact ⟨List.mem_cons_of_mem _ (hih2 w hw).1, (hih2 w hw).2⟩
    have := hflat scope hscope_nd
    exact ⟨this.1, fun w hw => (this.2 w hw).2⟩
  have hlp_nd : (linkPart.map Write.subject).Nodup ∧ ∀ w ∈ linkPart, 2 ≤ w.subject.2 := by
    have hlw_info : ∀ r w, w ∈ linkWrites correct env was now moved r → w.subject.1 = r.path ∧ 2 ≤ w.subject.2 := by
      intro r w hw
      unfold linkWrites at hw
      rw [List.mem_flatten] at hw
      obtain ⟨l, hl', hwl⟩ := hw
      rw [List.mem_map] at hl'
      obtain ⟨x, _, rfl⟩ := hl'
      dsimp only at hwl
      split at hwl
      · simp at hwl
      · rw [List.mem_singleton] at hwl; subst hwl; simp [Write.subject]
    have hflat : ∀ (rs : List FileRow), (rs.map (·.path)).Nodup →
        ((rs.flatMap (linkWrites correct env was now moved)).map Write.subject).Nodup ∧
        ∀ w ∈ rs.flatMap (linkWrites correct env was now moved), w.subject.1 ∈ rs.map (·.path) ∧ 2 ≤ w.subject.2 := by
      intro rs
      induction rs with
      | nil => simp
      | cons r rs ih =>
        intro hnd
        simp only [List.map_cons, List.nodup_cons] at hnd
        obtain ⟨hih1, hih2⟩ := ih hnd.2
        simp only [List.flatMap_cons, List.map_append]
        constructor
        · rw [List.nodup_append]
          refine ⟨write_subject_nodup_linkWrites env was now moved r, hih1, ?_⟩
          intro a ha b hb hab
          subst hab
          rw [List.mem_map] at ha hb
          obtain ⟨w1, hw1, rfl⟩ := ha
          obtain ⟨w2, hw2, hw2e⟩ := hb
          have h1 := (hlw_info r w1 hw1).1
          have h2 := (hih2 w2 hw2).1
          rw [hw2e, h1] at h2
          exact hnd.1 h2
        · intro w hw
          rcases List.mem_append.1 hw with hw | hw
          · exact ⟨(hlw_info r w hw).1 ▸ List.mem_cons_self .., (hlw_info r w hw).2⟩
          · exact ⟨List.mem_cons_of_mem _ (hih2 w hw).1, (hih2 w hw).2⟩
    have hfilt_nd : ((i.rows.filter (fun r => !(rowsWritten rowPart).contains r.path)).map (·.path)).Nodup := by
      have hmap : ∀ (xs : List FileRow) (f : Path → Bool),
          (xs.filter (fun r => f r.path)).map (·.path) = (xs.map (·.path)).filter f := by
        intro xs f
        induction xs with
        | nil => rfl
        | cons a as ih =>
          rw [List.filter_cons, List.map_cons, List.filter_cons]
          by_cases h : f a.path = true
          · simp [h, ih]
          · simp [h, ih]
      rw [hmap i.rows (fun q => !(rowsWritten rowPart).contains q)]
      exact hwi.paths_nodup.filter _
    have := hflat _ hfilt_nd
    exact ⟨this.1, fun w hw => (this.2 w hw).2⟩
  have hj_row : ∀ p, j.rowAt p =
      (settle correct env [] after p).map (linked correct env ⟨visibleFiles env tbl, indexed⟩) :=
    (refresh_rows_exact_aux hl hwi tbl u mem msg view).1
  have hnow : now = ⟨visibleFiles env tbl, indexed⟩ := by simp [now, shownFilesWith_correct]
  have hwas : was = ⟨visibleFiles env i.table, i.paths⟩ := by simp [was, shownFilesWith_correct]
  constructor
  · rw [List.map_append, List.nodup_append]
    refine ⟨hrp_nd.1, hlp_nd.1, ?_⟩
    intro a ha b hb hab
    subst hab
    rw [List.mem_map] at ha hb
    obtain ⟨w1, hw1, rfl⟩ := ha
    obtain ⟨w2, hw2, hw2e⟩ := hb
    have h1 := hrp_nd.2 w1 hw1
    have h2 := hlp_nd.2 w2 hw2
    rw [hw2e] at h2
    omega
  · intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · rw [List.mem_flatMap] at hw
      obtain ⟨x, hx, hwx⟩ := hw
      rw [List.mem_map] at hx
      obtain ⟨p, _, rfl⟩ := hx
      have hsp : settle correct env view after p = settle correct env [] after p :=
        settle_correct_view_indep env view [] after p
      rw [hsp] at hwx
      cases ho : i.rowAt p with
      | none =>
        cases hn : settle correct env [] after p with
        | none => simp [ho, hn, rowWrites] at hwx
        | some n =>
          have hnp := settle_path hn
          simp only [ho, hn, rowWrites, List.mem_singleton] at hwx
          subst hwx
          have hjr := hj_row p
          rw [hn] at hjr
          simp [needed, linked, hnp, hnow, hjr, ho]
      | some o =>
        cases hn : settle correct env [] after p with
        | none =>
          simp only [ho, hn, rowWrites, List.mem_singleton] at hwx
          subst hwx
          have hjr := hj_row p
          rw [hn] at hjr
          simp [needed, ho, hjr]
        | some n =>
          have hnp := settle_path hn
          have hjr := hj_row p
          rw [hn] at hjr
          have hrw_eq : rowWrites correct env now p (some o) (some n) =
              if o.content = n.content then (if o.stale = n.stale then [] else [.stale p n.stale])
              else [.put (linked correct env now n)] := by simp [rowWrites, correct]
          rw [ho, hn, hrw_eq] at hwx
          by_cases hce : o.content = n.content
          · by_cases hse : o.stale = n.stale
            · simp [hce, hse] at hwx
            · simp only [hce, hse, ↓reduceIte, List.mem_singleton] at hwx
              subst hwx
              simp [needed, ho, hjr, linked, hce, hse]
          · simp only [hce, ↓reduceIte, List.mem_singleton] at hwx
            subst hwx
            simp [needed, linked, hnp, hnow, hjr, Index.contentAt, ho, hce]
    · rw [List.mem_flatMap] at hw
      obtain ⟨r, hr, hwr⟩ := hw
      rw [List.mem_filter] at hr
      obtain ⟨hr_mem, hr_ncont⟩ := hr
      have hio : i.rowAt r.path = some r := rowIn_of_mem hwi.paths_nodup hr_mem
      have hjr_exists : ∃ n, settle correct env [] after r.path = some n ∧ n.content = r.content := by
        by_cases hsc : r.path ∈ scope
        · cases hn : settle correct env [] after r.path with
          | none =>
            exfalso
            have hcont : (rowsWritten rowPart).contains r.path = true := by
              rw [rowsWritten_contains_iff, rowPart_filter_path (fun _ _ hs => settle_path hs) hscope_nd r.path]
              simp only [hsc, ↓reduceIte, settle_correct_view_indep env view [] after r.path, hio, hn, rowWrites]
              exact ⟨.drop r.path, List.mem_singleton_self _, trivial⟩
            rw [hcont] at hr_ncont; cases hr_ncont
          | some n =>
            by_cases hce : r.content = n.content
            · exact ⟨n, rfl, hce.symm⟩
            · exfalso
              have hcont : (rowsWritten rowPart).contains r.path = true := by
                rw [rowsWritten_contains_iff, rowPart_filter_path (fun _ _ hs => settle_path hs) hscope_nd r.path]
                have hrw_eq : rowWrites correct env now r.path (some r) (some n) =
                    if r.content = n.content then (if r.stale = n.stale then [] else [.stale r.path n.stale])
                    else [.put (linked correct env now n)] := by simp [rowWrites, correct]
                simp only [hsc, ↓reduceIte, settle_correct_view_indep env view [] after r.path, hio, hn, hrw_eq, hce, ↓reduceIte]
                exact ⟨.put (linked correct env now n), List.mem_singleton_self _, trivial⟩
              rw [hcont] at hr_ncont; cases hr_ncont
        · rw [not_scope_settle_eq hwi tbl u mem msg r.path hsc]
          have hwi_r := hwi.rows_exact r.path
          rw [hio] at hwi_r
          cases hs : settle correct env [] i.state r.path with
          | none => simp [hs] at hwi_r
          | some os =>
            simp only [hs, Option.map_some, Option.some.injEq] at hwi_r
            exact ⟨os, rfl, by rw [hwi_r]; rfl⟩
      obtain ⟨n, hn, hnc⟩ := hjr_exists
      have hnp := settle_path hn
      have hjr := hj_row r.path
      rw [hn] at hjr
      unfold linkWrites at hwr
      rw [List.mem_flatten] at hwr
      obtain ⟨l, hl', hwl⟩ := hwr
      rw [List.mem_map] at hl'
      obtain ⟨x, hx, rfl⟩ := hl'
      dsimp only at hwl
      split at hwl
      · simp at hwl
      · rename_i hne_t
        rw [List.mem_singleton] at hwl
        subst hwl
        have hx_get : r.links[x.2]? = some x.1 := by
          obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.1 hx
          have hzk : (r.links.zipIdx 0)[k] = (r.links[k]'(by simpa using hk), k) := by
            simp [List.getElem_zipIdx]
          rw [hkx] at hzk
          have hk2 : k = x.2 := (congrArg Prod.snd hzk).symm
          have hlt : x.2 < r.links.length := by
            have hk' : k < r.links.length := by simpa using hk
            omega
          rw [List.getElem?_eq_getElem hlt]
          have hx1 : x.1 = r.links[k]'(by simpa using hk) := congrArg Prod.fst hzk
          subst hk2
          rw [hx1]
        have hr_links : r.links = (parsedLinks env r.content).map (fun l => (l, targetWith correct env was r.path l)) := by
          have hwi_r := hwi.rows_exact r.path
          rw [hio] at hwi_r
          cases hs : settle correct env [] i.state r.path with
          | none => simp [hs] at hwi_r
          | some os =>
            have hosp := settle_path hs
            simp only [hs, Option.map_some, Option.some.injEq] at hwi_r
            rw [hwi_r]
            simp [linked, hwas, hosp]
        have hindexed_vis : ∀ q, q ∈ indexed ↔ q ∈ visibleFiles env tbl ∧ q.getLast?.any env.note = true := by
          intro q
          have him : q ∈ indexed ↔ (settle correct env [] after q).isSome = true :=
            indexed_mem_iff hwi tbl u mem msg view q
          rw [him, settle_isSome_iff, mem_visibleFiles_iff]
          unfold eligible
          constructor
          · intro ⟨h1, h2⟩
            have ⟨h2a, h2b⟩ := Bool.and_eq_true_iff.1 h2
            exact ⟨⟨h1, h2a⟩, h2b⟩
          · intro ⟨⟨h1, h2a⟩, h2b⟩
            exact ⟨h1, Bool.and_eq_true_iff.2 ⟨h2a, h2b⟩⟩
        have hpl_get : (parsedLinks env r.content)[x.2]? = some x.1.1 ∧
            x.1.2 = targetWith correct env was r.path x.1.1 := by
          have hget := hx_get
          rw [hr_links, List.getElem?_map] at hget
          cases hp' : (parsedLinks env r.content)[x.2]? with
          | none => simp [hp'] at hget
          | some lk =>
            simp only [hp', Option.map_some, Option.some.injEq] at hget
            rw [← hget]
            exact ⟨rfl, rfl⟩
        have hret : retarget correct env was now moved r.path x.1.1 x.1.2 =
            targetWith correct env now r.path x.1.1 := by
          rw [hpl_get.2]
          simp only [moved, hwas, hnow]
          exact retarget_correct hl (indexWF_mem_paths_iff hwi) hindexed_vis r.path x.1.1
        have htne : targetWith correct env now r.path x.1.1 ≠ x.1.2 := by
          intro heq
          apply hne_t
          rw [hret, heq]
          simp [correct]
        simp only [Option.map_some] at hjr
        rw [hnow] at hret htne
        simp only [needed, hio, hjr, Option.isSome_some, Bool.true_and, Index.contentAt,
          Option.bind_some, linked, hnc, beq_self_eq_true, targetAt, hnp, hnow]
        rw [hx_get, List.getElem?_map, hpl_get.1]
        simp only [Option.map_some, Option.some.injEq, bne_iff_ne, ne_eq, beq_iff_eq, Bool.and_eq_true]
        refine ⟨?_, hret.symm⟩
        intro heq
        exact htne (congrArg Prod.snd heq).symm

theorem writes_only_needed_proof : WritesOnlyNeeded correct := by
  intro env steps s hl
  rw [run_snoc]
  cases hm : s.msg with
  | rootLost =>
    simp [stepWith, hm, correct, quiet]
  | _ =>
    have hstep : stepWith correct env (run correct env steps) s = refresh correct env (run correct env steps) s := by
      unfold stepWith; rw [hm]
    rw [hstep]
    have hwi := indexWF_run hl steps
    unfold refresh
    dsimp only
    rw [prune_correct, filesWith_correct]
    have hlo : (fun w => correct.leavesOut != some (kindOf (run correct env steps) w)) = fun _ => true := by
      funext w; rfl
    have hdf : correct.dropsFolders = false := rfl
    simp only [hlo, filter_all, hdf, Bool.false_eq_true, ↓reduceIte]
    exact refresh_writes_only_needed hl hwi (files (nextEntries correct (run correct env steps) s))
      (foldersIn (nextEntries correct (run correct env steps) s))
      (nextUnreadable correct env (run correct env steps) s.msg)
      (gather correct env (run correct env steps) (files (nextEntries correct (run correct env steps) s))
        (nextUnreadable correct env (run correct env steps) s.msg) s).memory
      s.msg s.view

end AnthologyIndex
