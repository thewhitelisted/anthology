import StrataParse.RestartMarks

namespace StrataParse.Restart

def full (t : Text) (o : Oracle) (m : Marks) : View := o.parse m (Frontier.start 0) t.len

def probs (t : Text) (o : Oracle) (m : Marks) : List Problem := audit t m (full t o m).leaves 0 t.len

def next (t : Text) (o : Oracle) (m : Marks) : Marks :=
  match pmin (probs t o m) with
  | none => m
  | some p => (apply t m p).2

def iter (t : Text) (o : Oracle) (m0 : Marks) : Nat → Marks
  | 0 => m0
  | k + 1 => next t o (iter t o m0 k)

def OnPath (t : Text) (o : Oracle) (m : Marks) : Prop := ∃ k, m = iter t o emptyMarks k

structure CorrectLaws (t : Text) (h : Holes) (o : Oracle) (valid : Marks → Frontier → Prop)
    (bnd : Marks → Nat → Prop) (seg : Marks → Nat → Nat → List Blk) : Prop where
  term : TermLaws t o
  first_lt : ∀ m, ∀ l ∈ (full t o m).leaves, l.kind ≠ .other → t.skip l.start < t.len
  choose_some : ∀ m f e p, valid m f → f.at_ < t.len →
    chosen t m (o.parse m f e) f.at_ e = some p →
    pmin ((probs t o m).filter (f.at_ ≤ ·.site)) = some p
  choose_none : ∀ m f e, valid m f → f.at_ < t.len →
    chosen t m (o.parse m f e) f.at_ e = none → (e = t.len ∨ (o.parse m f e).leaves ≠ []) →
    ∀ q ∈ probs t o m, f.at_ ≤ q.site → settledAt t (o.parse m f e).leaves (e == t.len) ≤ q.site
  restart_fix : ∀ m f e p, valid m f → f.at_ < t.len →
    chosen t m (o.parse m f e) f.at_ e = some p →
    ∃ f', restartFor o m f e (o.parse m f e).leaves p = some f' ∧
      valid (apply t m p).2 f' ∧ f.at_ ≤ f'.at_ ∧ f'.at_ ≤ p.site
  restart_adv : ∀ m f e k, valid m f → f.at_ < t.len →
    chosen t m (o.parse m f e) f.at_ e = none → e ≠ t.len →
    (o.parse m f e).leaves.length = k + 1 →
    ∃ f', o.restart m f e k = some f' ∧ valid m f' ∧ f.at_ ≤ f'.at_ ∧
      f'.at_ ≤ settledAt t (o.parse m f e).leaves false
  monotone : ∀ m p, pmin (probs t o m) = some p → ∀ q ∈ probs t o (apply t m p).2, p.site ≤ q.site
  html_cover : ∀ m p, p ∈ probs t o m → p.fix = .add → maskedRegion m p.site = true →
    ∃ q ∈ probs t o m, q.site < p.site
  start_valid : ∀ m b, bnd m b → b < t.len → valid m (Frontier.start b)
  top_bnd : ∀ m f, valid m f → f.topLevel = true → bnd m f.at_
  bnd_zero : ∀ m, bnd m 0
  bnd_len : ∀ m, bnd m t.len
  phase_b : ∀ m pos upto out, bnd m pos → bnd m upto → pos < upto → upto ≤ t.len →
    (∀ q ∈ probs t o m, upto ≤ q.site) →
    (audit t m (o.parse m (Frontier.start pos) (phaseEnd t upto)).leaves pos upto).any (·.site < upto) = false ∧
    commit t h ((o.parse m (Frontier.start pos) (phaseEnd t upto)).roots.take
        ((o.parse m (Frontier.start pos) (phaseEnd t upto)).roots.takeWhile (·.start < upto)).length)
      upto true pos out = (upto, out ++ seg m pos upto)
  locality : ∀ m p b, bnd m b → pmin (probs t o m) = some p → b ≤ p.site →
    bnd (apply t m p).2 b ∧ seg (apply t m p).2 0 b = seg m 0 b
  chunk : ∀ m a b, bnd m a → bnd m b → a ≤ b → seg m 0 a ++ seg m a b = seg m 0 b
  ref_seg : ∀ m, probs t o m = [] →
    (commit t h (full t o m).roots t.len false 0 []).2 = seg m 0 t.len

theorem pmin_none : ∀ (l : List Problem), pmin l = none → l = [] := by
  intro l h
  cases l with
  | nil => rfl
  | cons x xs =>
    simp only [pmin] at h
    split at h
    · cases h
    · split at h <;> cases h

theorem pmin_le : ∀ (l : List Problem) (p : Problem), pmin l = some p → ∀ q ∈ l, p.site ≤ q.site := by
  intro l
  induction l with
  | nil => intro p h; simp [pmin] at h
  | cons x xs ih =>
    intro p h q hq
    simp only [pmin] at h
    split at h
    · next hn =>
      cases h
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Nat.le_refl _
      · rw [pmin_none xs hn] at hq
        simp at hq
    · next r hr =>
      have hr' := ih r hr
      split at h
      · next hlt =>
        cases h
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · simp only [Problem.lt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hlt
          omega
        · exact hr' q hq
      · next hlt =>
        cases h
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact Nat.le_refl _
        · have := hr' q hq
          simp only [Problem.lt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, not_or] at hlt
          omega

theorem apply_keys (t : Text) (m : Marks) (p : Problem) :
    ∀ e ∈ (apply t m p).2.masks, e.1 = p.site ∨ ∃ e' ∈ m.masks, e'.1 = e.1 := by
  have core : ∀ e ∈ (applyCore t m p).2.masks, e.1 = p.site ∨ ∃ e' ∈ m.masks, e'.1 = e.1 := by
    unfold applyCore
    split
    · intro e he
      simp only [Marks.unmask, List.mem_filter] at he
      exact Or.inr ⟨e, he.1, rfl⟩
    · unfold change
      cases hf : p.fix with
      | remove | inert =>
        intro e he
        simp only [Marks.unmask, List.mem_filter] at he
        exact Or.inr ⟨e, he.1, rfl⟩
      | shrink x =>
        simp only
        split
        · intro e he
          simp only [List.mem_cons, List.mem_filter] at he
          rcases he with rfl | he
          · exact Or.inl rfl
          · exact Or.inr ⟨e, he.1, rfl⟩
        · intro e he; exact Or.inr ⟨e, he, rfl⟩
      | reset | add =>
        simp only
        split
        · intro e he; exact Or.inr ⟨e, he, rfl⟩
        · split
          · intro e he
            simp only [insertMask, List.mem_cons, List.mem_filter] at he
            rcases he with rfl | he
            · exact Or.inl rfl
            · exact Or.inr ⟨e, he.1, rfl⟩
          · intro e he; exact Or.inr ⟨e, he, rfl⟩
  intro e he
  rw [apply_masks] at he
  exact core e he

def Good (t : Text) (o : Oracle) (m : Marks) : Prop :=
  OnPath t o m ∧ MarkInv t m ∧ ∀ e ∈ m.masks, e.1 < t.len

theorem sites_lt {h : Holes} {valid : Marks → Frontier → Prop} {bnd : Marks → Nat → Prop}
    {seg : Marks → Nat → Nat → List Blk} (t : Text) (o : Oracle) (laws : CorrectLaws t h o valid bnd seg)
    (m : Marks) (hg : Good t o m) : ∀ q ∈ probs t o m, q.site < t.len := by
  intro q hq
  simp only [probs, audit, List.mem_append, List.mem_filterMap, List.mem_map, List.mem_filter] at hq
  rcases hq with ⟨x, ⟨l, hl, rfl⟩, hx⟩ | ⟨e, ⟨he, _⟩, rfl⟩
  · simp only [auditLeaf, Option.map_eq_some_iff] at hx
    obtain ⟨f, hf, rfl⟩ := hx
    apply laws.first_lt m l hl
    intro hk
    rw [hk] at hf
    simp [leafFix] at hf
  · exact hg.2.2 e he

theorem next_step {h : Holes} {valid : Marks → Frontier → Prop} {bnd : Marks → Nat → Prop}
    {seg : Marks → Nat → Nat → List Blk} (t : Text) (o : Oracle) (laws : CorrectLaws t h o valid bnd seg)
    (m : Marks) (p : Problem) (hg : Good t o m) (hp : pmin (probs t o m) = some p) :
    (apply t m p).1 = true ∧ (apply t m p).2 = next t o m ∧ Good t o (apply t m p).2 := by
  have hmem := pmin_mem _ _ hp
  have hfacts := audit_facts t m _ 0 t.len p hmem
  have hreg : p.fix = .add → maskedRegion m p.site = false := by
    intro ha
    cases hr : maskedRegion m p.site
    · rfl
    · obtain ⟨q, hq, hlt⟩ := laws.html_cover m p hmem ha hr
      have := pmin_le _ _ hp q hq
      omega
  have hnext : (apply t m p).2 = next t o m := by simp [next, hp]
  refine ⟨apply_ok t m p hg.2.1 hfacts.1 hfacts.2 hreg, hnext, ?_, markInv_apply t m p hg.2.1 hfacts.1 hfacts.2, ?_⟩
  · obtain ⟨k, hk⟩ := hg.1
    exact ⟨k + 1, by rw [hnext, hk]; rfl⟩
  · intro e he
    rcases apply_keys t m p e he with h1 | ⟨e', he', h2⟩
    · rw [h1]; exact sites_lt t o laws m hg p hmem
    · rw [← h2]; exact hg.2.2 e' he'

theorem filter_all (l : List Problem) (b : Nat) (h : ∀ q ∈ l, b ≤ q.site) : l.filter (b ≤ ·.site) = l := by
  rw [List.filter_eq_self]
  intro q hq
  simpa using h q hq

theorem no_probs (l : List Problem) (n : Nat) (hlt : ∀ q ∈ l, q.site < n) (hge : ∀ q ∈ l, n ≤ q.site) :
    l = [] := by
  cases l with
  | nil => rfl
  | cons q qs =>
    have := hlt q List.mem_cons_self
    have := hge q List.mem_cons_self
    omega

section
variable {h : Holes} {valid : Marks → Frontier → Prop} {bnd : Marks → Nat → Prop}
  {seg : Marks → Nat → Nat → List Blk}

def DI (t : Text) (o : Oracle) (valid : Marks → Frontier → Prop) (bnd : Marks → Nat → Prop)
    (seg : Marks → Nat → Nat → List Blk) (pos : Nat) (S : List Blk) (s : DState) : Prop :=
  Good t o s.marks ∧ valid s.marks s.frontier ∧ pos ≤ s.frontier.at_ ∧ s.frontier.at_ ≤ t.len ∧
    (∀ q ∈ probs t o s.marks, s.frontier.at_ ≤ q.site ∧ s.lastFix ≤ q.site) ∧
    bnd s.marks pos ∧ seg s.marks 0 pos = S

def UptoOk (t : Text) (o : Oracle) (bnd : Marks → Nat → Prop) (seg : Marks → Nat → Nat → List Blk)
    (pos : Nat) (S : List Blk) (m : Marks) (x : Nat) : Prop :=
  Good t o m ∧ bnd m x ∧ bnd m pos ∧ seg m 0 pos = S ∧ (∀ q ∈ probs t o m, x ≤ q.site) ∧ x ≤ t.len ∧ pos ≤ x

theorem dstep_correct (t : Text) (o : Oracle) (laws : CorrectLaws t h o valid bnd seg) (target pos : Nat)
    (S : List Blk) (s : DState) (hd : DI t o valid bnd seg pos S s) :
    (∃ m fed x, dstep t o target s = .inl (.upto m fed x) ∧ UptoOk t o bnd seg pos S m x) ∨
      ∃ s', dstep t o target s = .inr s' ∧ DI t o valid bnd seg pos S s' := by
  obtain ⟨hg, hv, hpos, hfl, hpr, hb, hseg⟩ := hd
  unfold dstep
  dsimp only
  split
  · next hr =>
    left
    exact ⟨_, _, _, rfl, hg, laws.bnd_len _, hb, hseg,
      fun q hq => by have := (hpr q hq).1; omega, Nat.le_refl _, by omega⟩
  · next hr =>
    have hlt : s.frontier.at_ < t.len := by omega
    split
    · next p hp =>
      have hcs := laws.choose_some _ _ _ p hv hlt hp
      rw [filter_all _ _ (fun q hq => (hpr q hq).1)] at hcs
      have hns := next_step t o laws _ p hg hcs
      have hpm := pmin_mem _ _ hcs
      obtain ⟨f', hf', hv', hge', hle'⟩ := laws.restart_fix _ _ _ p hv hlt hp
      have hmono := laws.monotone _ p hcs
      have hloc := laws.locality _ p pos hb hcs (by have := (hpr p hpm).1; omega)
      have hsite := sites_lt t o laws _ hg p hpm
      split
      · next hl => exfalso; have := (hpr p hpm).2; omega
      · rw [hf']
        simp only
        rw [ite_eq_right (by simp [hns.1])]
        split
        · next hc =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          left
          refine ⟨_, _, _, rfl, hns.2.2, laws.top_bnd _ _ hv' hc.1, hloc.1, by rw [hloc.2, hseg],
            fun q hq => by have := hmono q hq; omega, by omega, by omega⟩
        · right
          refine ⟨_, rfl, hns.2.2, hv', by simp; omega, by simp; omega, ?_, hloc.1, by rw [hloc.2, hseg]⟩
          intro q hq
          have := hmono q hq
          simp only
          omega
    · next hp =>
      have hcn := laws.choose_none _ _ _ hv hlt hp
      split
      · next he =>
        left
        refine ⟨_, _, _, rfl, hg, laws.bnd_len _, hb, hseg, fun q hq => ?_, Nat.le_refl _, by omega⟩
        have := hcn (Or.inl (by simpa using he)) q hq (hpr q hq).1
        simp only [he] at this
        unfold settledAt at this
        split at this <;> simp_all
      · next he =>
        have hne : windowEnd t s.frontier.at_ s.width s.reach ≠ t.len := by simpa using he
        split
        · right
          exact ⟨_, rfl, hg, hv, hpos, hfl, hpr, hb, hseg⟩
        · next k hk =>
          obtain ⟨f', hf', hv', hge', hle'⟩ := laws.restart_adv _ _ _ k hv hlt hp hne hk
          have hset : settledAt t (o.parse s.marks s.frontier (windowEnd t s.frontier.at_ s.width s.reach)).leaves false
              ≤ t.len := by
            unfold settledAt
            split
            · next l hl =>
              have := laws.term.leaves_in _ _ _ l (List.mem_of_getLast? hl)
              have := laws.term.text.lineStart_le l.start
              simp only [Bool.false_eq_true, ite_false]
              omega
            · exact Nat.le_refl _
          have hge : ∀ q ∈ probs t o s.marks, f'.at_ ≤ q.site := by
            intro q hq
            have := hcn (Or.inr (by intro h; rw [h] at hk; simp at hk)) q hq (hpr q hq).1
            have hf : (windowEnd t s.frontier.at_ s.width s.reach == t.len) = false := by simpa using hne
            rw [hf] at this
            omega
          rw [hf']
          simp only
          split
          · split
            · next hc =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              left
              exact ⟨_, _, _, rfl, hg, laws.top_bnd _ _ hv' hc.1, hb, hseg, hge, by omega, by omega⟩
            · right
              refine ⟨_, rfl, hg, hv', by simp; omega, by simp; omega, ?_, hb, hseg⟩
              intro q hq
              exact ⟨hge q hq, (hpr q hq).2⟩
          · right
            exact ⟨_, rfl, hg, hv, hpos, hfl, hpr, hb, hseg⟩

theorem decide_correct (t : Text) (o : Oracle) (laws : CorrectLaws t h o valid bnd seg) (target pos : Nat)
    (S : List Blk) : ∀ n s, DI t o valid bnd seg pos S s →
      decide t o target n s = .fuel ∨
        ∃ m fed x, decide t o target n s = .upto m fed x ∧ UptoOk t o bnd seg pos S m x := by
  intro n
  induction n with
  | zero => intro s _; left; rfl
  | succ n ih =>
    intro s hd
    simp only [decide]
    rcases dstep_correct t o laws target pos S s hd with ⟨m, fed, x, hs, hu⟩ | ⟨s', hs, hd'⟩
    · rw [hs]; right; exact ⟨m, fed, x, rfl, hu⟩
    · rw [hs]; exact ih s' hd'

def RI (t : Text) (o : Oracle) (bnd : Marks → Nat → Prop) (seg : Marks → Nat → Nat → List Blk)
    (s : PState) : Prop :=
  Good t o s.marks ∧ bnd s.marks s.pos ∧ s.pos ≤ t.len ∧ (∀ q ∈ probs t o s.marks, s.pos ≤ q.site) ∧
    s.out = seg s.marks 0 s.pos ∧ s.fallbacks = 0 ∧ 1 ≤ s.window

theorem good_keys (t : Text) (o : Oracle) (m : Marks) (hg : Good t o m) : KeysLe t.len m :=
  fun e he => Nat.le_of_lt (hg.2.2 e he)

theorem fill_correct (t : Text) (o : Oracle) (laws : CorrectLaws t h o valid bnd seg) (n : Nat) (s s' : PState)
    (hr : RI t o bnd seg s) (hpos : s.pos < t.len) (hf : fill t h o n s = some s') : RI t o bnd seg s' := by
  obtain ⟨hg, hb, hle, hpr, hout, hfb, hw⟩ := hr
  have hdi : DI t o valid bnd seg s.pos (seg s.marks 0 s.pos)
      ⟨s.marks, s.fed, Frontier.start s.pos, 0, s.pos, s.pos⟩ :=
    ⟨hg, laws.start_valid _ _ hb hpos, Nat.le_refl _, by simp [Frontier.start]; omega,
      fun q hq => ⟨hpr q hq, hpr q hq⟩, hb, rfl⟩
  unfold fill at hf
  rcases decide_correct t o laws (s.pos + s.window) s.pos _ n _ hdi with hd | ⟨m, fed, x, hd, hu⟩
  · rw [hd] at hf; cases hf
  · rw [hd] at hf
    obtain ⟨hg', hbx, hbp, hsg, hpx, hxl, _⟩ := hu
    have hok := decide_ok t o laws.term (s.pos + s.window) n _ ⟨good_keys t o _ hg, Nat.le_of_lt hpos⟩
      (by rw [hd]; simp)
    rw [hd] at hok
    have hpx' : s.pos < x := by
      rcases hok.2 with h1 | h1
      · omega
      · omega
    have hpb := laws.phase_b m s.pos x s.out hbp hbx hpx' hxl hpx
    unfold phaseB at hf
    dsimp only at hf
    rw [ite_eq_right (by simp [hpb.1])] at hf
    rw [hpb.2] at hf
    cases hf
    refine ⟨hg', hbx, hxl, hpx, ?_, hfb, hw⟩
    simp only
    rw [hout, ← hsg]
    exact laws.chunk m s.pos x hbp hbx (Nat.le_of_lt hpx')

theorem run_correct (t : Text) (o : Oracle) (laws : CorrectLaws t h o valid bnd seg) :
    ∀ n s x, RI t o bnd seg s → run t h o n s = some x → RI t o bnd seg x ∧ t.len ≤ x.pos := by
  intro n
  induction n with
  | zero => intro s x _ h; simp [run] at h
  | succ n ih =>
    intro s x hr hx
    simp only [run] at hx
    split at hx
    · next hl => cases hx; exact ⟨hr, hl⟩
    · next hl =>
      split at hx
      · cases hx
      · next y hy =>
        exact ih y x (fill_correct t o laws n s y hr (by omega) hy) hx

theorem iter_fix (t : Text) (o : Oracle) (m0 : Marks) (k : Nat) (hk : probs t o (iter t o m0 k) = []) :
    ∀ j, iter t o m0 (k + j) = iter t o m0 k := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc]
    simp only [iter, ih, next, hk, pmin]

theorem path_unique (t : Text) (o : Oracle) (m1 m2 : Marks) (h1 : OnPath t o m1) (h2 : OnPath t o m2)
    (p1 : probs t o m1 = []) (p2 : probs t o m2 = []) : m1 = m2 := by
  obtain ⟨a, rfl⟩ := h1
  obtain ⟨b, rfl⟩ := h2
  rcases Nat.le_total a b with hab | hab
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact (iter_fix t o _ a p1 j).symm
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact iter_fix t o _ b p2 j

theorem seg_nil (laws : CorrectLaws t h o valid bnd seg) (m : Marks) : seg m 0 0 = [] := by
  have := laws.chunk m 0 0 (laws.bnd_zero m) (laws.bnd_zero m) (Nat.le_refl _)
  have hl := congrArg List.length this
  simp at hl
  exact hl

theorem reference_correct (t : Text) (o : Oracle) (laws : CorrectLaws t h o valid bnd seg) :
    ∀ n s y, Good t o s.marks → s.pos = 0 → t.len ≤ s.window → s.out = [] → fillSeq t h o n s = some y →
      ∃ m, OnPath t o m ∧ probs t o m = [] ∧ y.out = (commit t h (full t o m).roots t.len false 0 []).2 := by
  intro n
  induction n with
  | zero => intro s y _ _ _ _ h; simp [fillSeq] at h
  | succ n ih =>
    intro s y hg h0 hw ho hf
    simp only [fillSeq] at hf
    have he : seqEnd t s.pos s.window = t.len := by unfold seqEnd; rw [h0]; simp; omega
    have hsettle : settle t s.marks (o.parse s.marks (Frontier.start s.pos) t.len)
        (o.parse s.marks (Frontier.start s.pos) t.len).roots.length s.pos t.len = pmin (probs t o s.marks) := by
      unfold settle boundary
      rw [h0]
      simp only [List.getElem?_eq_none (Nat.le_refl _), List.append_nil, Option.toList]
      congr 1
      apply List.filter_eq_self.mpr
      intro q hq
      simpa using sites_lt t o laws _ hg q hq
    unfold sstep at hf
    dsimp only at hf
    rw [he] at hf
    simp only [seqComplete, beq_self_eq_true, ite_true, Bool.not_true, Bool.and_false, Bool.false_eq_true,
      ite_false] at hf
    unfold seqApply at hf
    rw [hsettle] at hf
    cases hp : pmin (probs t o s.marks) with
    | none =>
      rw [hp] at hf
      simp only [Bool.false_eq_true, ite_false] at hf
      cases hf
      refine ⟨s.marks, hg.1, pmin_none _ hp, ?_⟩
      simp only [seqUpto, List.getElem?_eq_none (Nat.le_refl _), List.take_length, h0, ho]
      rfl
    | some p =>
      rw [hp] at hf
      have hns := next_step t o laws _ p hg hp
      simp only [hns.1, ite_true] at hf
      exact ih (PState.mk s.pos s.window (apply t s.marks p).2 (s.fed + (o.parse s.marks (Frontier.start s.pos) t.len).fed) s.out s.fallbacks) y hns.2.2 h0 hw ho hf

theorem restart_matches_sequential (t : Text) (o : Oracle) (laws : CorrectLaws t h o valid bnd seg)
    (w w' n n' : Nat) (x y : PState) (hw : 1 ≤ w) (hw' : t.len ≤ w')
    (hx : run t h o n ⟨0, w, emptyMarks, 0, [], 0⟩ = some x)
    (hy : fillSeq t h o n' ⟨0, w', emptyMarks, 0, [], 0⟩ = some y) :
    x.out = y.out ∧ x.fallbacks = 0 := by
  have hgood0 : Good t o emptyMarks :=
    ⟨⟨0, rfl⟩, fun k mk hk => by simp [Marks.mask, emptyMarks] at hk, fun e he => by simp [emptyMarks] at he⟩
  have hri : RI t o bnd seg ⟨0, w, emptyMarks, 0, [], 0⟩ :=
    ⟨hgood0, laws.bnd_zero _, Nat.zero_le _, fun q _ => Nat.zero_le _, (seg_nil laws _).symm, rfl, hw⟩
  obtain ⟨hrx, hlx⟩ := run_correct t o laws n _ x hri hx
  obtain ⟨hg, _, hle, hpr, hout, hfb, _⟩ := hrx
  have hpos : x.pos = t.len := by omega
  have hnone : probs t o x.marks = [] :=
    no_probs _ t.len (sites_lt t o laws _ hg) (fun q hq => by have := hpr q hq; omega)
  obtain ⟨m, hm, hmp, hyo⟩ := reference_correct t o laws n' _ y hgood0 rfl hw' rfl hy
  have := path_unique t o x.marks m hg.1 hm hnone hmp
  refine ⟨?_, hfb⟩
  rw [hout, hpos, hyo, ← this, laws.ref_seg _ hnone]

end

end StrataParse.Restart
