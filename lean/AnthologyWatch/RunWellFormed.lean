import AnthologyWatch.RunLemmas

namespace AnthologyWatch

def ClosedM (t : Table) : Prop :=
  ∀ e ∈ t, e.1.length = 1 ∨ ∃ m, (e.1.dropLast, m) ∈ t ∧ m.kind = .dir

def ShareM (t : Table) : Prop :=
  ∀ e ∈ t, ∀ g ∈ t, e.2.ino = g.2.ino → e.2 = g.2 ∧ (e.2.kind = .dir → e.1 = g.1)

def FilledM (t : Table) : Prop := ∀ e ∈ t, e.1 ≠ []

def WF (t : Table) : Prop := (keys t).Nodup ∧ ClosedM t ∧ ShareM t ∧ FilledM t

theorem nodup_map_on {α β : Type} {f : α → β} : ∀ {l : List α},
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h, hn => by
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_on (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy)) hn.2⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
    exact hn.1 (h b (List.mem_cons_of_mem _ hb) a List.mem_cons_self he ▸ hb)

theorem nodup_of_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.nodup_cons]
    exact ⟨fun ha => hn.1 (List.mem_map_of_mem ha), nodup_of_map hn.2⟩

theorem mem_keys_of_mem {t : Table} {e : Path × Meta} (h : e ∈ t) : e.1 ∈ keys t :=
  List.mem_map_of_mem h

theorem keys_map_meta {t : Table} {g : Meta → Meta} : keys (t.map (fun e => (e.1, g e.2))) = keys t := by
  simp [keys, List.map_map, Function.comp_def]

theorem diskWF_iff {t : Table} : diskWF t = true ↔ WF t := by
  simp only [diskWF, Bool.and_eq_true, nodupKeys_iff, treeClosed, linksShare, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff, and_assoc, WF,
    ClosedM, ShareM, FilledM]
  constructor
  · rintro ⟨hn, hc, hs, hf⟩
    refine ⟨hn, fun e he => ?_, fun e he g hg hi => ?_, hf⟩
    · rcases hc e he with h | h
      · exact Or.inl h
      · right
        cases hm : find t e.1.dropLast with
        | none => rw [hm] at h; cases h
        | some m =>
          rw [hm] at h
          exact ⟨m, (find_eq_some_iff hn).1 hm, by simpa [isKind] using h⟩
    · rcases hs e he g hg with h | ⟨h2, h3⟩
      · exact absurd hi h
      · exact ⟨h2, fun hk => by
          rcases h3 with h3 | h3
          · exact absurd hk h3
          · exact h3⟩
  · rintro ⟨hn, hc, hs, hf⟩
    refine ⟨hn, fun e he => ?_, fun e he g hg => ?_, hf⟩
    · rcases hc e he with h | ⟨m, hm, hk⟩
      · exact Or.inl h
      · right
        rw [(find_eq_some_iff hn).2 hm]
        simp [isKind, hk]
    · by_cases hi : e.2.ino = g.2.ino
      · obtain ⟨h2, h3⟩ := hs e he g hg hi
        refine Or.inr ⟨h2, ?_⟩
        by_cases hk : e.2.kind = .dir
        · exact Or.inr (h3 hk)
        · exact Or.inl hk
      · exact Or.inl hi

theorem wf_find {t : Table} (h : WF t) {p : Path} {m : Meta} : find t p = some m ↔ (p, m) ∈ t :=
  find_eq_some_iff h.1

theorem wf_map_meta {t : Table} {g : Meta → Meta} (hino : ∀ e ∈ t, (g e.2).ino = e.2.ino)
    (hdir : ∀ e ∈ t, ((g e.2).kind = .dir ↔ e.2.kind = .dir)) (h : WF t) :
    WF (t.map (fun e => (e.1, g e.2))) := by
  obtain ⟨hn, hc, hs, hf⟩ := h
  refine ⟨by rw [keys_map_meta]; exact hn, fun e' he' => ?_, fun e' he' f' hf' hi => ?_, fun e' he' => ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    rcases hc e he with h1 | ⟨m, hm, hd⟩
    · exact Or.inl h1
    · exact Or.inr ⟨g m, List.mem_map.2 ⟨(e.1.dropLast, m), hm, rfl⟩, (hdir _ hm).2 hd⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
    simp only [hino e he, hino f hf] at hi
    obtain ⟨h1, h2⟩ := hs e he f hf hi
    exact ⟨by simp [h1], fun hd => h2 ((hdir e he).1 hd)⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    exact hf e he

theorem wf_stampAll {t : Table} {inos : List Nat} {c : Nat → Nat} (h : WF t) : WF (stampAll t inos c) := by
  rw [stampAll_as_map]
  refine wf_map_meta (g := fun n => if n.ino ∈ inos then restamp n (c n.ino) else n) (fun e _ => ?_)
    (fun e _ => ?_) h <;> split <;> simp

theorem wf_filter {t : Table} {q : Path → Bool}
    (hpar : ∀ e ∈ t, q e.1 = true → ∀ m, (e.1.dropLast, m) ∈ t → m.kind = .dir → q e.1.dropLast = true)
    (h : WF t) : WF (t.filter (fun e => q e.1)) := by
  obtain ⟨hn, hc, hs, hf⟩ := h
  refine ⟨hn.sublist ((List.filter_sublist).map _), fun e he => ?_, fun e he g hg hi => ?_, fun e he => ?_⟩
  · obtain ⟨he1, hq⟩ := List.mem_filter.1 he
    rcases hc e he1 with h1 | ⟨m, hm, hd⟩
    · exact Or.inl h1
    · exact Or.inr ⟨m, List.mem_filter.2 ⟨hm, hpar e he1 hq m hm hd⟩, hd⟩
  · exact hs e (List.mem_filter.1 he).1 g (List.mem_filter.1 hg).1 hi
  · exact hf e (List.mem_filter.1 he).1

theorem wf_append_one {t : Table} {p : Path} {m : Meta} (h : WF t) (hp : p ∉ keys t) (h0 : p ≠ [])
    (hpar : p.length = 1 ∨ ∃ n, (p.dropLast, n) ∈ t ∧ n.kind = .dir)
    (hsh : ∀ g ∈ t, g.2.ino = m.ino → g.2 = m ∧ m.kind ≠ .dir) : WF (t ++ [(p, m)]) := by
  obtain ⟨hn, hc, hs, hf⟩ := h
  refine ⟨?_, fun e he => ?_, fun e he g hg hi => ?_, fun e he => ?_⟩
  · rw [keys, List.map_append, List.nodup_append]
    refine ⟨hn, by simp, fun a ha b hb => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    exact fun hab => hp (hab ▸ ha)
  · rcases List.mem_append.1 he with he | he
    · rcases hc e he with h1 | ⟨n, hm, hd⟩
      · exact Or.inl h1
      · exact Or.inr ⟨n, List.mem_append.2 (Or.inl hm), hd⟩
    · simp only [List.mem_singleton] at he
      subst he
      rcases hpar with h1 | ⟨n, hm, hd⟩
      · exact Or.inl h1
      · exact Or.inr ⟨n, List.mem_append.2 (Or.inl hm), hd⟩
  · rcases List.mem_append.1 he with he | he <;> rcases List.mem_append.1 hg with hg | hg
    · exact hs e he g hg hi
    · simp only [List.mem_singleton] at hg
      subst hg
      obtain ⟨h1, h2⟩ := hsh e he hi
      exact ⟨h1, fun hd => absurd (h1 ▸ hd) h2⟩
    · simp only [List.mem_singleton] at he
      subst he
      obtain ⟨h1, h2⟩ := hsh g hg hi.symm
      exact ⟨h1.symm, fun hd => absurd hd h2⟩
    · simp only [List.mem_singleton] at he hg
      subst he hg
      exact ⟨rfl, fun _ => rfl⟩
  · rcases List.mem_append.1 he with he | he
    · exact hf e he
    · simp only [List.mem_singleton] at he
      subst he
      exact h0

theorem wf_ancestor {t : Table} (h : WF t) {y : Path} (hy : y ≠ []) :
    ∀ (n : Nat) (z : Path) (m : Meta), z.length = n → z ≠ [] → (y ++ z, m) ∈ t →
      ∃ k, (y, k) ∈ t ∧ k.kind = .dir := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro z m hz hz0 hm
    rcases h.2.1 _ hm with h1 | ⟨k, hk, hd⟩
    · exfalso
      simp only [List.length_append] at h1
      have := List.length_pos_iff.2 hy
      have := List.length_pos_iff.2 hz0
      omega
    · simp only [List.dropLast_append_of_ne_nil hz0] at hk
      by_cases hd0 : z.dropLast = []
      · rw [hd0, List.append_nil] at hk
        exact ⟨k, hk, hd⟩
      · exact ih z.dropLast.length (by rw [← hz, List.length_dropLast]; have := List.length_pos_iff.2 hz0; omega)
          z.dropLast k rfl hd0 hk

theorem below_of_below_dropLast {p x : Path} (h : below p x.dropLast = true) : below p x = true := by
  rw [below, List.isPrefixOf_iff_prefix] at h ⊢
  exact h.trans (List.dropLast_prefix x)

theorem below_parent {p x : Path} (h : below p x = true) (hne : x ≠ p) : below p x.dropLast = true := by
  obtain ⟨r, rfl⟩ := (below_iff p x).1 h
  have hr : r ≠ [] := fun h0 => hne (by simp [h0])
  rw [List.dropLast_append_of_ne_nil hr]
  exact below_append p _

theorem not_below_shorter {p x : Path} (h : x.length < p.length) : below p x = false := by
  cases hb : below p x
  · rfl
  · obtain ⟨r, rfl⟩ := (below_iff p _).1 hb
    simp only [List.length_append] at h
    omega

theorem wf_map_key {t : Table} {σ : Path → Path} (h : WF t)
    (hinj : ∀ e ∈ t, ∀ g ∈ t, σ e.1 = σ g.1 → e.1 = g.1)
    (hpar : ∀ e ∈ t, (σ e.1).length = 1 ∨ ∃ g ∈ t, σ g.1 = (σ e.1).dropLast ∧ g.2.kind = .dir)
    (hf : ∀ e ∈ t, σ e.1 ≠ []) : WF (t.map (fun e => (σ e.1, e.2))) := by
  obtain ⟨hn, hc, hs, -⟩ := h
  refine ⟨?_, fun e' he' => ?_, fun e' he' f' hf' hi => ?_, fun e' he' => ?_⟩
  · have hk : keys (t.map (fun e => (σ e.1, e.2))) = (keys t).map σ := by
      simp [keys, List.map_map, Function.comp_def]
    rw [hk]
    apply nodup_map_on _ hn
    intro x hx y hy hxy
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy
    exact hinj e he g hg hxy
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    rcases hpar e he with h1 | ⟨g, hg, hσ, hd⟩
    · exact Or.inl h1
    · exact Or.inr ⟨g.2, List.mem_map.2 ⟨g, hg, by simp [hσ]⟩, hd⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf'
    obtain ⟨h1, h2⟩ := hs e he g hg hi
    exact ⟨h1, fun hd => by simp [h2 hd]⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    exact hf e he

theorem isKind_dir_mem {t : Table} (h : WF t) {q : Path} (hk : isKind .dir (find t q) = true) :
    ∃ n, (q, n) ∈ t ∧ n.kind = .dir := by
  cases hm : find t q with
  | none => rw [hm] at hk; cases hk
  | some n =>
    rw [hm] at hk
    exact ⟨n, (wf_find h).1 hm, by simpa [isKind] using hk⟩

theorem parent_of_parentIsFolder {t : Table} (h : WF t) {p : Path} (hp : parentIsFolder t p = true) :
    p.length = 1 ∨ ∃ n, (p.dropLast, n) ∈ t ∧ n.kind = .dir := by
  simp only [parentIsFolder, Bool.or_eq_true, beq_iff_eq] at hp
  rcases hp with hp | hp
  · exact Or.inl hp
  · exact Or.inr (isKind_dir_mem h hp)

theorem freeAt_facts {t : Table} (h : WF t) {p : Path} (hp : freeAt t p = true) :
    p ≠ [] ∧ p ∉ keys t ∧ (p.length = 1 ∨ ∃ n, (p.dropLast, n) ∈ t ∧ n.kind = .dir) := by
  simp only [freeAt, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    Option.isNone_iff_eq_none] at hp
  exact ⟨hp.1.1, find_none_iff.1 hp.1.2, parent_of_parentIsFolder h hp.2⟩

theorem metaOf_cases (d : Table) (i : Nat) (m : Meta) :
    (∃ e ∈ d, e.2.ino = i ∧ metaOf d i m = e.2) ∨ ((∀ e ∈ d, e.2.ino ≠ i) ∧ metaOf d i m = m) := by
  unfold metaOf
  cases h : d.find? (fun e => e.2.ino == i) with
  | some e =>
    left
    exact ⟨e, List.mem_of_find?_eq_some h, by simpa using List.find?_some h, rfl⟩
  | none =>
    right
    refine ⟨fun e he hi => ?_, rfl⟩
    have := List.find?_eq_none.1 h e he
    simp [hi] at this

theorem wf_link_like {d : Table} (h : WF d) {dst : Path} {n : Meta} {k : Nat} (hf : freeAt d dst = true)
    (hk : n.kind ≠ .dir) (hsh : ∀ g ∈ d, g.2.ino = n.ino → g.2 = n) :
    WF (stampAll (d ++ [(dst, n)]) [n.ino] (fun _ => k)) := by
  obtain ⟨h0, hp, hpar⟩ := freeAt_facts h hf
  exact wf_stampAll (wf_append_one h hp h0 hpar (fun g hg hi => ⟨hsh g hg hi, hk⟩))

theorem wf_remove_tree {d : Table} (h : WF d) (p : Path) :
    WF (d.filter (fun e => !below p e.1)) := by
  apply wf_filter (q := fun x => !below p x) _ h
  intro e _ hq m _ _
  cases hb : below p e.1.dropLast
  · rfl
  · have := below_of_below_dropLast hb
    simp [this] at hq

theorem strictUnder_of_dropLast {p x : Path} (hx : x ≠ []) (h : x.dropLast = p) : strictUnder p x = true := by
  have hl : x.length = p.length + 1 := by
    rw [← h, List.length_dropLast]
    have := List.length_pos_iff.2 hx
    omega
  simp only [strictUnder, Bool.and_eq_true, decide_eq_true_eq, List.isPrefixOf_iff_prefix]
  exact ⟨by omega, h ▸ List.dropLast_prefix x⟩

theorem wf_remove_one {d : Table} (h : WF d) {p : Path} {m : Meta} (hm : find d p = some m)
    (hc : ¬ (m.kind = .dir ∧ ∃ e ∈ d, strictUnder p e.1 = true)) :
    WF (d.filter (fun e => e.1 != p)) := by
  apply wf_filter (q := fun x => x != p) _ h
  intro e he hq n hn hd
  simp only [bne_iff_ne, ne_eq] at hq ⊢
  intro hdp
  rw [hdp] at hn
  have hmn : m = n := Option.some.inj (hm.symm.trans ((wf_find h).2 hn))
  exact hc ⟨hmn ▸ hd, e, he, strictUnder_of_dropLast (h.2.2.2 e he) hdp⟩

theorem wf_write_on {t : Table} (h : WF t) {p : Path} {m : Meta} {c : Nat → Nat}
    (hw : writeWorks t p m = true) : WF (writeOn t p m c) := by
  simp only [writeWorks, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨hp0, hpf⟩, hpd⟩, hmk⟩, hni⟩ := hw
  have hnotdir : ∀ n, (p, n) ∈ t → n.kind ≠ .dir := by
    intro n hn hd
    rw [(wf_find h).2 hn] at hpd
    simp [isKind, hd] at hpd
  have h1 : WF (t.filter (fun e => e.1 != p)) := by
    apply wf_filter (q := fun x => x != p) _ h
    intro e _ hq n hn hd
    simp only [bne_iff_ne, ne_eq]
    intro hdp
    rw [hdp] at hn
    exact hnotdir n hn hd
  let m' := restamp m (c m.ino)
  let g : Meta → Meta := fun n => if n.ino = m.ino then m' else n
  have hmap : (t.filter (fun e => e.1 != p)).map (fun e => if e.2.ino == m.ino then (e.1, m') else e) =
      (t.filter (fun e => e.1 != p)).map (fun e => (e.1, g e.2)) := by
    apply List.map_congr_left
    intro e _
    by_cases hi : e.2.ino = m.ino <;> simp [g, hi]
  have hsame : ∀ e ∈ t, e.2.ino = m.ino → e.2.kind ≠ .dir := by
    intro e he hi
    simp only [newInode, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_any_beq,
      List.any_eq_false, List.mem_map] at hni
    rcases hni with hni | hni
    · simp only [inoAt, Option.map_eq_some_iff] at hni
      obtain ⟨k, hk, hki⟩ := hni
      have hkm := (wf_find h).1 hk
      obtain ⟨heq, -⟩ := h.2.2.1 e he (p, k) hkm (hi.trans hki.symm)
      rw [heq]
      exact hnotdir k hkm
    · exact absurd (by simpa using hni e.2.ino ⟨e, he, rfl⟩) (by simp [hi])
  have h2 : WF ((t.filter (fun e => e.1 != p)).map (fun e => (e.1, g e.2))) := by
    apply wf_map_meta _ _ h1
    · intro e _
      by_cases hi : e.2.ino = m.ino <;> simp [g, m', hi]
    · intro e he
      have he' := (List.mem_filter.1 he).1
      by_cases hi : e.2.ino = m.ino
      · simp only [g, hi, ite_true, m', restamp_kind]
        exact ⟨fun hd => absurd hd hmk, fun hd => absurd hd (hsame e he' hi)⟩
      · simp [g, hi]
  have h3 := wf_stampAll (inos := ((find t p).map (·.ino)).toList.filter (· != m.ino)) (c := c) h2
  have hkeys : p ∉ keys (stampAll ((t.filter (fun e => e.1 != p)).map (fun e => (e.1, g e.2)))
      (((find t p).map (·.ino)).toList.filter (· != m.ino)) c) := by
    simp only [stampAll_as_map, keys, List.map_map, Function.comp_def, List.mem_map, List.mem_filter,
      not_exists, not_and]
    intro e he heq
    have := he.2
    simp [heq] at this
  have hpar : p.length = 1 ∨ ∃ n, (p.dropLast, n) ∈ stampAll ((t.filter (fun e => e.1 != p)).map
      (fun e => (e.1, g e.2))) (((find t p).map (·.ino)).toList.filter (· != m.ino)) c ∧ n.kind = .dir := by
    rcases parent_of_parentIsFolder h hpf with hl | ⟨n, hn, hd⟩
    · exact Or.inl hl
    · right
      have hne : p.dropLast ≠ p := by
        intro he
        have := congrArg List.length he
        rw [List.length_dropLast] at this
        have := List.length_pos_iff.2 hp0
        omega
      have hni' : n.ino ≠ m.ino := fun hi => hsame _ hn hi hd
      have hgn : g n = n := by simp [g, hni']
      have hmem : (p.dropLast, n) ∈ (t.filter (fun e => e.1 != p)).map (fun e => (e.1, g e.2)) := by
        have hf : (p.dropLast, n) ∈ t.filter (fun e => e.1 != p) :=
          List.mem_filter.2 ⟨hn, by simpa using hne⟩
        have := List.mem_map_of_mem (f := fun e : Path × Meta => (e.1, g e.2)) hf
        simpa [hgn] using this
      refine ⟨if n.ino ∈ ((find t p).map (·.ino)).toList.filter (· != m.ino) then restamp n (c n.ino) else n,
        ?_, ?_⟩
      · rw [stampAll_as_map]
        exact List.mem_map.2 ⟨(p.dropLast, n), hmem, rfl⟩
      · split <;> simp [hd]
  have hfinal : writeOn t p m c = stampAll ((t.filter (fun e => e.1 != p)).map (fun e => (e.1, g e.2)))
      (((find t p).map (·.ino)).toList.filter (· != m.ino)) c ++ [(p, m')] := by
    simp only [writeOn]
    rw [hmap]
  rw [hfinal]
  refine wf_append_one h3 hkeys hp0 hpar (fun e he hi => ?_)
  rw [stampAll_as_map] at he
  obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he1
  have he0' := (List.mem_filter.1 he0).1
  have hino : e0.2.ino = m.ino := by
    revert hi
    by_cases h0 : e0.2.ino = m.ino
    · intro _; exact h0
    · simp only [g, h0, ite_false]
      split <;> simp [m', h0]
  simp only [g, hino, ite_true]
  refine ⟨?_, by simpa [m'] using hmk⟩
  have : m'.ino ∉ ((find t p).map (·.ino)).toList.filter (· != m.ino) := by simp [m']
  simp [this]

theorem dropLast_ne_self {p : Path} (h : p ≠ []) : p.dropLast ≠ p := by
  intro he
  have := congrArg List.length he
  rw [List.length_dropLast] at this
  have := List.length_pos_iff.2 h
  omega

theorem not_below_dropLast_self {p : Path} (h : p ≠ []) : below p p.dropLast = false :=
  not_below_shorter (by rw [List.length_dropLast]; have := List.length_pos_iff.2 h; omega)

theorem strictUnder_of_below_dropLast {a p : Path} (hp : p ≠ []) (h : below a p.dropLast = true) :
    strictUnder a p = true := by
  obtain ⟨z, hz⟩ := (below_iff _ _).1 h
  have hl : p.length = p.dropLast.length + 1 := by
    rw [List.length_dropLast]; have := List.length_pos_iff.2 hp; omega
  simp only [strictUnder, Bool.and_eq_true, decide_eq_true_eq, List.isPrefixOf_iff_prefix]
  refine ⟨?_, ?_⟩
  · rw [hl, hz, List.length_append]; omega
  · exact (hz ▸ List.prefix_append a z).trans (List.dropLast_prefix p)

theorem not_below_of_below_both {a b x : Path} (hab : below a b = false) (hba : below b a = false)
    (ha : below a x = true) : below b x = false := by
  cases hb : below b x
  · rfl
  · obtain ⟨r, rfl⟩ := (below_iff _ _).1 ha
    obtain ⟨u, hu⟩ := (below_iff _ _).1 hb
    rcases List.append_eq_append_iff.1 hu with ⟨v, rfl, -⟩ | ⟨v, rfl, -⟩
    · simp [below_append] at hab
    · simp [below_append] at hba

theorem wf_rename_on {d : Table} (h : WF d) {src dst : Path} {m : Meta} {c : Nat → Nat}
    (hw : renameWorks d src dst = true) (hm : find d src = some m) (hne : inoAt d dst ≠ some m.ino) :
    WF (renameOn d src dst m c) := by
  have hsm := (wf_find h).1 hm
  have hs0 : src ≠ [] := h.2.2.2 _ hsm
  simp only [renameWorks, Bool.and_eq_true, Bool.not_eq_true'] at hw
  obtain ⟨hsu, hw⟩ := hw
  rw [hm] at hw
  have hd0 : dst ≠ [] := by
    intro h0
    subst h0
    cases hdd : find d [] with
    | none => rw [hdd] at hw; simp at hw
    | some n => exact h.2.2.2 _ ((wf_find h).1 hdd) rfl
  have hpard : dst.length = 1 ∨ ∃ n, (dst.dropLast, n) ∈ d ∧ n.kind = .dir := by
    cases hdd : find d dst with
    | none =>
      rw [hdd] at hw
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hw
      exact parent_of_parentIsFolder h hw.2
    | some n => exact h.2.1 _ ((wf_find h).1 hdd)
  have hF2 : below dst src.dropLast = false := by
    cases hb : below dst src.dropLast
    · rfl
    · exfalso
      obtain ⟨z, hz⟩ := (below_iff _ _).1 hb
      have hsrc : src = dst ++ (z ++ [src.getLast hs0]) := by
        rw [← List.append_assoc, ← hz, List.dropLast_concat_getLast]
      obtain ⟨k, hk, hkd⟩ := wf_ancestor h hd0 _ _ m rfl (by simp) (hsrc ▸ hsm)
      have hfk := (wf_find h).2 hk
      rw [hfk] at hw
      have hstrict : strictUnder dst src = true := strictUnder_of_below_dropLast hs0 hb
      by_cases hi : m.ino = k.ino
      · exact hne (by simp [inoAt, hfk, hi])
      · have hb : (m.ino == k.ino) = false := by simp [hi]
        by_cases hmd : m.kind = .dir
        · simp only [hmd, ite_true, hb, Bool.false_or, emptyFolder, Bool.and_eq_true, Bool.not_eq_true',
            List.any_eq_false] at hw
          exact hw.2.2 src (mem_keys_of_mem hsm) hstrict
        · simp only [hmd, ite_false, hb, Bool.false_or, bne_iff_ne, ne_eq] at hw
          exact hw hkd
  have hF3 : below src dst.dropLast = false := by
    cases hb : below src dst.dropLast
    · rfl
    · rw [strictUnder_of_below_dropLast hd0 hb] at hsu
      cases hsu
  let keep : Path → Bool := fun x => !below dst x || below src x
  have h1 : WF (d.filter (fun e => keep e.1)) := by
    apply wf_filter (q := keep) _ h
    intro e he hq n _ _
    simp only [keep, Bool.or_eq_true, Bool.not_eq_true'] at hq ⊢
    rcases hq with hq | hq
    · left
      cases hb : below dst e.1.dropLast
      · rfl
      · rw [below_of_below_dropLast hb] at hq; cases hq
    · by_cases he1 : e.1 = src
      · left; rw [he1]; exact hF2
      · right; exact below_parent hq he1
  let σ : Path → Path := fun x => if below src x then moveUnder src dst x else x
  have hσb : ∀ r, σ (src ++ r) = dst ++ r := by
    intro r; simp [σ, below_append, moveUnder_append]
  have hσn : ∀ x, below src x = false → σ x = x := by
    intro x hx; simp [σ, hx]
  have hkept : ∀ e ∈ d.filter (fun e => keep e.1), below src e.1 = false → below dst e.1 = false := by
    intro e he hb
    have := (List.mem_filter.1 he).2
    simp only [keep, hb, Bool.or_false, Bool.not_eq_true'] at this
    exact this
  have h2 : WF ((d.filter (fun e => keep e.1)).map (fun e => (σ e.1, e.2))) := by
    apply wf_map_key h1
    · intro e he g hg hσ
      cases hbe : below src e.1 <;> cases hbg : below src g.1
      · rwa [hσn _ hbe, hσn _ hbg] at hσ
      · exfalso
        obtain ⟨r, hr⟩ := (below_iff _ _).1 hbg
        rw [hσn _ hbe, hr, hσb] at hσ
        have := hkept e he hbe
        rw [hσ, below_append] at this
        cases this
      · exfalso
        obtain ⟨r, hr⟩ := (below_iff _ _).1 hbe
        rw [hσn _ hbg, hr, hσb] at hσ
        have := hkept g hg hbg
        rw [← hσ, below_append] at this
        cases this
      · obtain ⟨r1, hr1⟩ := (below_iff _ _).1 hbe
        obtain ⟨r2, hr2⟩ := (below_iff _ _).1 hbg
        rw [hr1, hr2, hσb, hσb] at hσ
        rw [hr1, hr2, List.append_cancel_left hσ]
    · intro e he
      have he' := (List.mem_filter.1 he).1
      cases hbe : below src e.1
      · rw [hσn _ hbe]
        rcases h.2.1 e he' with hl | ⟨n, hn, hd⟩
        · exact Or.inl hl
        · right
          have hq : below src e.1.dropLast = false := by
            cases hb : below src e.1.dropLast
            · rfl
            · rw [below_of_below_dropLast hb] at hbe; cases hbe
          have hk : keep e.1.dropLast = true := by
            have := hkept e he hbe
            simp only [keep, Bool.or_eq_true, Bool.not_eq_true']
            left
            cases hb : below dst e.1.dropLast
            · rfl
            · rw [below_of_below_dropLast hb] at this; cases this
          exact ⟨(e.1.dropLast, n), List.mem_filter.2 ⟨hn, hk⟩, hσn _ hq, hd⟩
      · obtain ⟨r, hr⟩ := (below_iff _ _).1 hbe
        rw [hr, hσb]
        by_cases hr0 : r = []
        · subst hr0
          rw [List.append_nil]
          rcases hpard with hl | ⟨n, hn, hd⟩
          · exact Or.inl hl
          · right
            have hk : keep dst.dropLast = true := by
              simp [keep, not_below_dropLast_self hd0]
            exact ⟨(dst.dropLast, n), List.mem_filter.2 ⟨hn, hk⟩, hσn _ hF3, hd⟩
        · right
          rcases h.2.1 e he' with hl | ⟨n, hn, hd⟩
          · exfalso
            rw [hr, List.length_append] at hl
            have := List.length_pos_iff.2 hs0
            have := List.length_pos_iff.2 hr0
            omega
          · rw [hr, List.dropLast_append_of_ne_nil hr0] at hn
            refine ⟨(src ++ r.dropLast, n), List.mem_filter.2 ⟨hn, by simp [keep, below_append]⟩, ?_, hd⟩
            rw [hσb, List.dropLast_append_of_ne_nil hr0]
    · intro e he
      cases hbe : below src e.1
      · rw [hσn _ hbe]; exact h.2.2.2 e (List.mem_filter.1 he).1
      · obtain ⟨r, hr⟩ := (below_iff _ _).1 hbe
        rw [hr, hσb]
        intro h0
        exact hd0 (List.append_eq_nil_iff.1 h0).1
  have hdef : renameOn d src dst m c = stampAll ((d.filter (fun e => keep e.1)).map (fun e => (σ e.1, e.2)))
      (m.ino :: (d.filter (fun e => below dst e.1 && !below src e.1)).map (·.2.ino)) c := rfl
  rw [hdef]
  exact wf_stampAll h2

theorem swapPath_left {a b : Path} (r : Path) : swapPath a b (a ++ r) = b ++ r := by
  simp [swapPath, below_append, moveUnder_append]

theorem swapPath_other {a b x : Path} (ha : below a x = false) (hb : below b x = false) : swapPath a b x = x := by
  simp [swapPath, ha, hb]

theorem swapPath_comm {a b : Path} (hab : below a b = false) (hba : below b a = false) (x : Path) :
    swapPath a b x = swapPath b a x := by
  cases ha : below a x
  · cases hb : below b x <;> simp [swapPath, ha, hb]
  · have hb := not_below_of_below_both hab hba ha
    simp [swapPath, ha, hb]

theorem swapPath_twice {a b : Path} (hab : below a b = false) (hba : below b a = false) (x : Path) :
    swapPath a b (swapPath a b x) = x := by
  cases ha : below a x
  · cases hb : below b x
    · rw [swapPath_other ha hb, swapPath_other ha hb]
    · obtain ⟨r, rfl⟩ := (below_iff _ _).1 hb
      rw [swapPath_comm hab hba (b ++ r), swapPath_left, swapPath_left]
  · obtain ⟨r, rfl⟩ := (below_iff _ _).1 ha
    rw [swapPath_left, swapPath_comm hab hba (b ++ r), swapPath_left]

theorem swap_parent {d : Table} (h : WF d) {a b : Path} {mb : Meta} (hmb : (b, mb) ∈ d)
    (hab : below a b = false) (ha0 : a ≠ []) {e : Path × Meta} (he : e ∈ d)
    (hbe : below a e.1 = true) :
    (swapPath a b e.1).length = 1 ∨ ∃ g ∈ d, swapPath a b g.1 = (swapPath a b e.1).dropLast ∧ g.2.kind = .dir := by
  obtain ⟨r, hr⟩ := (below_iff _ _).1 hbe
  rw [hr, swapPath_left]
  by_cases hr0 : r = []
  · subst hr0
    rw [List.append_nil]
    have hb0 : b ≠ [] := h.2.2.2 _ hmb
    rcases h.2.1 _ hmb with hl | ⟨n, hn, hd⟩
    · exact Or.inl hl
    · right
      refine ⟨(b.dropLast, n), hn, swapPath_other ?_ (not_below_dropLast_self hb0), hd⟩
      cases hq : below a b.dropLast
      · rfl
      · rw [below_of_below_dropLast hq] at hab; cases hab
  · right
    rcases h.2.1 e he with hl | ⟨n, hn, hd⟩
    · exfalso
      rw [hr, List.length_append] at hl
      have := List.length_pos_iff.2 ha0
      have := List.length_pos_iff.2 hr0
      omega
    · rw [hr, List.dropLast_append_of_ne_nil hr0] at hn
      exact ⟨(a ++ r.dropLast, n), hn, by rw [swapPath_left, List.dropLast_append_of_ne_nil hr0], hd⟩

theorem wf_swap {d : Table} (h : WF d) {a b : Path} {ma mb : Meta} (hma : (a, ma) ∈ d) (hmb : (b, mb) ∈ d)
    (hab : below a b = false) (hba : below b a = false) :
    WF (d.map (fun e => (swapPath a b e.1, e.2))) := by
  have ha0 : a ≠ [] := h.2.2.2 _ hma
  have hb0 : b ≠ [] := h.2.2.2 _ hmb
  apply wf_map_key h
  · intro e _ g _ hσ
    rw [← swapPath_twice hab hba e.1, hσ, swapPath_twice hab hba]
  · intro e he
    cases ha : below a e.1
    · cases hb : below b e.1
      · rw [swapPath_other ha hb]
        rcases h.2.1 e he with hl | ⟨n, hn, hd⟩
        · exact Or.inl hl
        · right
          have hqa : below a e.1.dropLast = false := by
            cases hq : below a e.1.dropLast
            · rfl
            · rw [below_of_below_dropLast hq] at ha; cases ha
          have hqb : below b e.1.dropLast = false := by
            cases hq : below b e.1.dropLast
            · rfl
            · rw [below_of_below_dropLast hq] at hb; cases hb
          exact ⟨(e.1.dropLast, n), hn, swapPath_other hqa hqb, hd⟩
      · have := swap_parent h hma hba hb0 he hb
        simp only [← swapPath_comm hab hba] at this
        exact this
    · exact swap_parent h hmb hab ha0 he ha
  · intro e he
    cases ha : below a e.1
    · cases hb : below b e.1
      · rw [swapPath_other ha hb]; exact h.2.2.2 e he
      · obtain ⟨r, hr⟩ := (below_iff _ _).1 hb
        rw [hr, swapPath_comm hab hba, swapPath_left]
        intro h0; exact ha0 (List.append_eq_nil_iff.1 h0).1
    · obtain ⟨r, hr⟩ := (below_iff _ _).1 ha
      rw [hr, swapPath_left]
      intro h0; exact hb0 (List.append_eq_nil_iff.1 h0).1

theorem metaOf_ino (d : Table) (n : Meta) : (metaOf d n.ino n).ino = n.ino := by
  rcases metaOf_cases d n.ino n with ⟨e, _, hi, he⟩ | ⟨_, he⟩ <;> rw [he]
  exact hi

theorem wf_move_in {d t : Table} (h : WF d) {dst : Path} (hf : freeAt d dst = true) (hfit : fitsIn d t = true) :
    WF (d ++ t.map (fun e => (dst ++ e.1, metaOf d e.2.ino e.2))) := by
  obtain ⟨hd0, hdk, hdpar⟩ := freeAt_facts h hf
  simp only [fitsIn, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hfit
  obtain ⟨htp, hcross⟩ := hfit
  have htw := diskWF_iff.1 htp
  have hmemtp : ∀ s n, (s, n) ∈ t ↔ ((1 :: s, n) ∈ t.map (fun e => (1 :: e.1, e.2))) := by
    intro s n
    constructor
    · intro hm; exact List.mem_map.2 ⟨(s, n), hm, rfl⟩
    · intro hm
      obtain ⟨e, he, heq⟩ := List.mem_map.1 hm
      simp only [Prod.mk.injEq, List.cons.injEq, true_and] at heq
      rw [← heq.1, ← heq.2]
      exact he
  have hcross' : ∀ e ∈ t, ∀ g ∈ d, g.2.ino = e.2.ino → e.2.kind ≠ .dir ∧ g.2.kind ≠ .dir := by
    intro e he g hg hi
    rcases hcross e he g hg with h1 | ⟨h2, h3⟩
    · exact absurd hi h1
    · exact ⟨by simpa using h2, by simpa using h3⟩
  have hktn : (keys t).Nodup := by
    have := htw.1
    have hk : keys (t.map (fun e => (1 :: e.1, e.2))) = (keys t).map (List.cons 1) := by
      simp [keys, List.map_map, Function.comp_def]
    rw [hk] at this
    exact nodup_of_map this
  have hdir_meta : ∀ e ∈ t, e.2.kind = .dir → metaOf d e.2.ino e.2 = e.2 := by
    intro e he hd
    rcases metaOf_cases d e.2.ino e.2 with ⟨g, hg, hi, _⟩ | ⟨_, hm⟩
    · exact absurd hd (hcross' e he g hg hi).1
    · exact hm
  have hnotkey : ∀ s, dst ++ s ∉ keys d := by
    intro s hs
    obtain ⟨k, hk⟩ := mem_keys.1 hs
    by_cases hs0 : s = []
    · subst hs0
      rw [List.append_nil] at hk
      exact hdk (mem_keys_of_mem hk)
    · obtain ⟨k', hk', _⟩ := wf_ancestor h hd0 _ s k rfl hs0 hk
      exact hdk (mem_keys_of_mem hk')
  refine ⟨?_, fun e he => ?_, fun e he g hg hi => ?_, fun e he => ?_⟩
  · rw [keys, List.map_append, List.nodup_append]
    refine ⟨h.1, ?_, fun x hx y hy hxy => ?_⟩
    · have hk : (t.map (fun e => (dst ++ e.1, metaOf d e.2.ino e.2))).map Prod.fst = (keys t).map (dst ++ ·) := by
        simp [keys, List.map_map, Function.comp_def]
      rw [hk]
      exact nodup_map_on (fun x _ y _ hxy => List.append_cancel_left hxy) hktn
    · simp only [List.map_map, List.mem_map, Function.comp_def] at hy
      obtain ⟨e, _, rfl⟩ := hy
      exact hnotkey e.1 (hxy ▸ hx)
  · rcases List.mem_append.1 he with he | he
    · rcases h.2.1 e he with hl | ⟨n, hn, hd⟩
      · exact Or.inl hl
      · exact Or.inr ⟨n, List.mem_append.2 (Or.inl hn), hd⟩
    · obtain ⟨⟨s, n⟩, hsn, rfl⟩ := List.mem_map.1 he
      dsimp only
      by_cases hs0 : s = []
      · subst hs0
        rw [List.append_nil]
        rcases hdpar with hl | ⟨k, hk, hd⟩
        · exact Or.inl hl
        · exact Or.inr ⟨k, List.mem_append.2 (Or.inl hk), hd⟩
      · right
        rcases htw.2.1 _ ((hmemtp s n).1 hsn) with hl | ⟨k, hk, hd⟩
        · exfalso
          simp only [List.length_cons] at hl
          have := List.length_pos_iff.2 hs0
          omega
        · simp only [List.dropLast_cons_of_ne_nil hs0] at hk
          have hk' := (hmemtp _ _).2 hk
          refine ⟨metaOf d k.ino k, List.mem_append.2 (Or.inr (List.mem_map.2 ⟨(s.dropLast, k), hk', ?_⟩)), ?_⟩
          · simp [List.dropLast_append_of_ne_nil hs0]
          · rw [hdir_meta _ hk' hd]; exact hd
  · rcases List.mem_append.1 he with he | he <;> rcases List.mem_append.1 hg with hg | hg
    · exact h.2.2.1 e he g hg hi
    · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
      dsimp only at hi ⊢
      rw [metaOf_ino] at hi
      obtain ⟨-, hek⟩ := hcross' g0 hg0 e he hi
      rcases metaOf_cases d g0.2.ino g0.2 with ⟨f, hf', hfi, hm⟩ | ⟨hno, _⟩
      · rw [hm]
        exact ⟨(h.2.2.1 e he f hf' (hi.trans hfi.symm)).1, fun hd => absurd hd hek⟩
      · exact absurd hi (hno e he)
    · obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      dsimp only at hi ⊢
      rw [metaOf_ino] at hi
      obtain ⟨hek, -⟩ := hcross' e0 he0 g hg hi.symm
      rcases metaOf_cases d e0.2.ino e0.2 with ⟨f, hf', hfi, hm⟩ | ⟨hno, _⟩
      · rw [hm]
        refine ⟨(h.2.2.1 f hf' g hg (hfi.trans hi)).1, fun hd => ?_⟩
        exact absurd (hd.symm ▸ (h.2.2.1 f hf' g hg (hfi.trans hi)).1 ▸ rfl : g.2.kind = .dir)
          (hcross' e0 he0 g hg hi.symm).2
      · exact absurd hi.symm (hno g hg)
    · obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
      dsimp only at hi ⊢
      rw [metaOf_ino, metaOf_ino] at hi
      rcases metaOf_cases d e0.2.ino e0.2 with ⟨f, hf', hfi, hm⟩ | ⟨hno, hm⟩
      · have hk := (hcross' e0 he0 f hf' hfi).1
        rcases metaOf_cases d g0.2.ino g0.2 with ⟨f', hf'', hfi', hm'⟩ | ⟨hno', _⟩
        · rw [hm, hm']
          exact ⟨(h.2.2.1 f hf' f' hf'' (hfi.trans (hi.trans hfi'.symm))).1, fun hd =>
            absurd hd (hcross' e0 he0 f hf' hfi).2⟩
        · exact absurd (hfi.trans hi) (hno' f hf')
      · rcases metaOf_cases d g0.2.ino g0.2 with ⟨f', hf'', hfi', _⟩ | ⟨_, hm'⟩
        · exact absurd (hfi'.trans hi.symm) (hno f' hf'')
        · rw [hm, hm']
          obtain ⟨h1, h2⟩ := htw.2.2.1 _ ((hmemtp _ _).1 he0) _ ((hmemtp _ _).1 hg0) hi
          refine ⟨h1, fun hd => ?_⟩
          have := h2 hd
          simp only [List.cons.injEq, true_and] at this
          rw [this]
  · rcases List.mem_append.1 he with he | he
    · exact h.2.2.2 e he
    · obtain ⟨e0, _, rfl⟩ := List.mem_map.1 he
      intro h0; exact hd0 (List.append_eq_nil_iff.1 h0).1

theorem wf_apply_write {d d' : Table} {c : Nat → Nat} {w : Path × Meta} (h : WF d)
    (he : applyWrite c d w = some d') : WF d' := by
  unfold applyWrite at he
  split at he
  · next hw =>
    cases he
    exact wf_write_on h hw
  · cases he

theorem wf_apply_own : ∀ (op : Own) (d : Table) (c : Nat → Nat) (d' : Table), WF d →
    applyOwn op d c = some d' → WF d'
  | .wrote p m, d, c, d', h, he => wf_apply_write h he
  | .renamed src dst, d, c, d', h, he => by
    simp only [applyOwn] at he
    cases hw : renameWorks d src dst
    · simp [hw] at he
    · rw [hw] at he
      cases hm : find d src with
      | none => simp [hm] at he
      | some m =>
        rw [hm] at he
        cases hi : (inoAt d dst == some m.ino)
        · simp only [hi, Bool.not_true, Bool.false_eq_true, ite_false, Option.some.injEq] at he
          subst he
          exact wf_rename_on h hw hm (by simpa using hi)
        · simp only [hi, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Option.some.injEq] at he
          subst he
          exact h
  | .removed p, d, c, d', h, he => by
    simp only [applyOwn] at he
    split at he
    · cases he
      exact wf_stampAll (wf_remove_tree h p)
    · cases he
  | .wroteAll ws, d, c, d', h, he => by
    simp only [applyOwn] at he
    induction ws generalizing d with
    | nil => cases he; exact h
    | cons w ws ih =>
      simp only [List.foldlM_cons] at he
      cases hw : applyWrite c d w with
      | none => rw [hw] at he; cases he
      | some d1 =>
        rw [hw] at he
        exact ih d1 (wf_apply_write h hw) he

theorem wf_apply_op : ∀ (op : DiskOp) (w w' : World), WF w.fs.entries → applyOp op w = some w' →
    WF w'.fs.entries
  | .create p m, w, w', h, he => by
    simp only [applyOp] at he
    split at he
    · next hc =>
      cases he <;> dsimp only [onDisk]
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      obtain ⟨⟨hf, hi⟩, -⟩ := hc
      obtain ⟨h0, hp, hpar⟩ := freeAt_facts h hf
      refine wf_append_one h hp h0 hpar (fun g hg hgi => ?_)
      exfalso
      have hc : (inosOf w.fs.entries).contains m.ino = true := by
        rw [List.contains_iff_mem]
        simp only [inosOf, List.mem_map]
        exact ⟨g, hg, hgi⟩
      rw [hc] at hi
      cases hi
    · cases he <;> dsimp only [onDisk]
  | .write i content k, w, w', h, he => by
    simp only [applyOp] at he
    split at he
    · cases he <;> dsimp only [onDisk]
    · cases he <;> dsimp only [onDisk]
      apply wf_stampAll
      have hm : w.fs.entries.map (fun e => if e.2.ino == i then
          (e.1, { e.2 with stamp := if content then k else e.2.stamp }) else e) =
          w.fs.entries.map (fun e => (e.1, if e.2.ino = i then { e.2 with stamp := if content then k else e.2.stamp }
            else e.2)) := by
        apply List.map_congr_left
        intro e _
        by_cases hi : e.2.ino = i <;> simp [hi]
      rw [hm]
      exact wf_map_meta (g := fun n => if n.ino = i then { n with stamp := if content then k else n.stamp } else n)
        (fun e _ => by split <;> rfl) (fun e _ => by split <;> rfl) h
  | .chmod p k, w, w', h, he => by
    simp only [applyOp] at he
    cases hm : find w.fs.entries p with
    | none => rw [hm] at he; cases he <;> dsimp only [onDisk]
    | some m => rw [hm] at he; cases he <;> dsimp only [onDisk]; exact wf_stampAll h
  | .flip p k, w, w', h, he => by
    simp only [applyOp] at he
    cases hm : find w.fs.entries p with
    | none => rw [hm] at he; cases he <;> dsimp only [onDisk]
    | some m =>
      rw [hm] at he
      cases he <;> dsimp only [onDisk]
      have hmap : w.fs.entries.map (fun e => if e.2.ino == m.ino then (e.1, flipped e.2 k) else e) =
          w.fs.entries.map (fun e => (e.1, if e.2.ino = m.ino then flipped e.2 k else e.2)) := by
        apply List.map_congr_left
        intro e _
        by_cases hi : e.2.ino = m.ino <;> simp [hi]
      show WF (w.fs.entries.map (fun e => if e.2.ino == m.ino then (e.1, flipped e.2 k) else e))
      rw [hmap]
      exact wf_map_meta (g := fun n => if n.ino = m.ino then flipped n k else n)
        (fun e _ => by split <;> simp) (fun e _ => by split <;> simp) h
  | .remove p k, w, w', h, he => by
    simp only [applyOp] at he
    cases hm : find w.fs.entries p with
    | none => rw [hm] at he; cases he <;> dsimp only [onDisk]
    | some m =>
      rw [hm] at he
      dsimp only at he
      split at he
      · cases he <;> dsimp only [onDisk]
      · next hc =>
        cases he <;> dsimp only [onDisk]
        apply wf_stampAll
        apply wf_remove_one h hm
        rintro ⟨hd, e, he, hs⟩
        apply hc
        simp only [hd, decide_true, Bool.true_and, keys, List.any_map, List.any_eq_true, Function.comp_def]
        exact ⟨e, he, hs⟩
  | .link src dst k, w, w', h, he => by
    simp only [applyOp] at he
    cases hm : find w.fs.entries src with
    | none => rw [hm] at he; cases he <;> dsimp only [onDisk]
    | some m =>
      rw [hm] at he
      dsimp only at he
      split at he
      · cases he <;> dsimp only [onDisk]
      · next hc =>
        cases he <;> dsimp only [onDisk]
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
        exact wf_link_like h hc.2 hc.1 (fun g hg hi => (h.2.2.1 g hg _ ((wf_find h).1 hm) hi).1)
  | .linkOut src k, w, w', h, he => by
    simp only [applyOp] at he
    cases hm : find w.fs.entries src with
    | none => rw [hm] at he; cases he <;> dsimp only [onDisk]
    | some m =>
      rw [hm] at he
      dsimp only at he
      split at he
      · cases he <;> dsimp only [onDisk]
      · cases he <;> dsimp only [onDisk]; exact wf_stampAll h
  | .linkIn dst m k, w, w', h, he => by
    simp only [applyOp] at he
    split at he
    · cases he <;> dsimp only [onDisk]
    · next hc =>
      cases he <;> dsimp only [onDisk]
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq, not_or,
        Bool.not_eq_false] at hc
      obtain ⟨⟨hk, hf⟩, -⟩ := hc
      have hino : (metaOf w.fs.entries m.ino m).ino = m.ino := metaOf_ino w.fs.entries m
      have := wf_link_like (k := k) h hf hk (fun g hg hi => by
        rcases metaOf_cases w.fs.entries m.ino m with ⟨e, he', hei, hme⟩ | ⟨hno, hme⟩
        · rw [hme] at hi ⊢
          exact (h.2.2.1 g hg e he' hi).1
        · rw [hme] at hi
          exact absurd hi (hno g hg))
      rw [hino] at this
      exact this
  | .move src dst k, w, w', h, he => by
    simp only [applyOp] at he
    cases ho : applyOwn (.renamed src dst) w.fs.entries (fun _ => k) with
    | none => rw [ho] at he; cases he <;> dsimp only [onDisk]
    | some t =>
      rw [ho] at he
      cases he <;> dsimp only [onDisk]
      exact wf_apply_own _ _ _ _ h ho
  | .moveOut p k, w, w', h, he => by
    simp only [applyOp] at he
    cases hm : find w.fs.entries p with
    | none => rw [hm] at he; cases he <;> dsimp only [onDisk]
    | some m => rw [hm] at he; cases he <;> dsimp only [onDisk]; exact wf_stampAll (wf_remove_tree h p)
  | .moveIn dst t k, w, w', h, he => by
    simp only [applyOp] at he
    cases hm : find t [] with
    | none => rw [hm] at he; cases he <;> dsimp only [onDisk]
    | some m =>
      rw [hm] at he
      dsimp only at he
      split at he
      · cases he <;> dsimp only [onDisk]
      · next hc =>
        cases he <;> dsimp only [onDisk]
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
        exact wf_stampAll (wf_move_in h hc.1.1 hc.1.2)
  | .swap a b k, w, w', h, he => by
    simp only [applyOp] at he
    cases hma : find w.fs.entries a with
    | none => rw [hma] at he; cases he <;> dsimp only [onDisk]
    | some ma =>
      cases hmb : find w.fs.entries b with
      | none => rw [hma, hmb] at he; cases he <;> dsimp only [onDisk]
      | some mb =>
        rw [hma, hmb] at he
        dsimp only at he
        split at he
        · cases he <;> dsimp only [onDisk]
        · next hc =>
          cases he <;> dsimp only [onDisk]
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
          exact wf_stampAll (wf_swap h ((wf_find h).1 hma) ((wf_find h).1 hmb) hc.1 hc.2)
  | .touchRoot, w, w', h, he => by
    simp only [applyOp, Option.some.injEq] at he
    subst he
    exact h
  | .unseen i n k, w, w', h, he => by
    simp only [applyOp] at he
    split at he
    · cases he <;> dsimp only [onDisk]
    · cases he <;> dsimp only [onDisk]; exact wf_stampAll h

end AnthologyWatch
