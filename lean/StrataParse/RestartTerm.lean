import StrataParse.Restart

namespace StrataParse.Restart

def digit (m : Marks) (q : Nat) : Nat :=
  2 * (5 - min (m.count q) 5) + (if m.stuck q then 0 else 1)

def phi (m : Marks) : Nat → Nat
  | 0 => 0
  | k + 1 => phi m k + digit m k

theorem phi_eq (m m' : Marks) : ∀ k, (∀ q, q < k → digit m' q = digit m q) → phi m' k = phi m k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    simp only [phi]
    rw [ih (fun q hq => h q (by omega)), h k (by omega)]

theorem phi_lt (m m' : Marks) (p : Nat) (heq : ∀ q, q ≠ p → digit m' q = digit m q)
    (hlt : digit m' p < digit m p) : ∀ k, p < k → phi m' k < phi m k := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hk
    simp only [phi]
    by_cases hpk : p = k
    · subst hpk
      rw [phi_eq m m' p (fun q hq => heq q (by omega))]
      omega
    · have := ih (by omega)
      rw [heq k (fun h => hpk h.symm)]
      omega

theorem change_count (t : Text) (m : Marks) (p : Problem) : (change t m p).2.count = m.count := by
  unfold change
  cases hf : p.fix <;> simp only [Marks.unmask, insertMask]
  · split <;> rfl
  · split
    · rfl
    · split <;> rfl
  · split
    · rfl
    · split <;> rfl

theorem change_stuck (t : Text) (m : Marks) (p : Problem) : (change t m p).2.stuck = m.stuck := by
  unfold change
  cases hf : p.fix <;> simp only [Marks.unmask, insertMask]
  · split <;> rfl
  · split
    · rfl
    · split <;> rfl
  · split
    · rfl
    · split <;> rfl

theorem apply_fst (t : Text) (m : Marks) (p : Problem) :
    (apply t m p).1 = (applyCore t m p).1 := by
  unfold apply
  cases h : (applyCore t m p).1 <;> simp [h]

theorem apply_count (t : Text) (m : Marks) (p : Problem) :
    (apply t m p).2.count = upd m.count p.site (m.count p.site + 1) := by
  have : (apply t m p).2.count = (applyCore t m p).2.count := by
    unfold apply
    cases h : (applyCore t m p).1 <;> simp [h, clearAfter]
  rw [this]
  unfold applyCore
  split
  · rfl
  · rw [change_count]

theorem apply_stuck (t : Text) (m : Marks) (p : Problem) :
    (apply t m p).2.stuck = if cap < m.count p.site + 1 then upd m.stuck p.site true else m.stuck := by
  have : (apply t m p).2.stuck = (applyCore t m p).2.stuck := by
    unfold apply
    cases h : (applyCore t m p).1 <;> simp [h, clearAfter]
  rw [this]
  unfold applyCore
  split
  · next h => simp
  · next h => simp [change_stuck]

theorem apply_ok_capped (t : Text) (m : Marks) (p : Problem) (hok : (apply t m p).1 = true)
    (hc : cap < m.count p.site + 1) : m.stuck p.site = false := by
  rw [apply_fst] at hok
  unfold applyCore at hok
  simp only [hc, ite_true] at hok
  simpa using hok

theorem apply_digit (t : Text) (m : Marks) (p : Problem) (hok : (apply t m p).1 = true) :
    (∀ q, q ≠ p.site → digit (apply t m p).2 q = digit m q) ∧
      digit (apply t m p).2 p.site < digit m p.site := by
  have hc := apply_count t m p
  have hs := apply_stuck t m p
  refine ⟨fun q hq => ?_, ?_⟩
  · simp only [digit, hc, hs]
    by_cases h : cap < m.count p.site + 1 <;> simp [h, upd, hq]
  · simp only [digit, hc, hs]
    by_cases h : cap < m.count p.site + 1
    · have hst := apply_ok_capped t m p hok h
      simp [h, upd, hst]
      simp [cap] at h
      omega
    · simp [h, upd]
      simp [cap] at h
      omega

def KeysLe (n : Nat) (m : Marks) : Prop := ∀ e ∈ m.masks, e.1 ≤ n

theorem keys_unmask (n : Nat) (m : Marks) (k : Nat) (h : KeysLe n m) : KeysLe n (m.unmask k) := by
  intro e he
  simp only [Marks.unmask, List.mem_filter] at he
  exact h e he.1

theorem keys_insert (n : Nat) (m : Marks) (k : Nat) (mask : Mask) (h : KeysLe n m) (hk : k ≤ n) :
    KeysLe n (insertMask m k mask) := by
  intro e he
  simp only [insertMask, List.mem_cons, List.mem_filter] at he
  rcases he with he | he
  · subst he; exact hk
  · exact h e he.1

theorem keys_change (t : Text) (n : Nat) (m : Marks) (p : Problem) (h : KeysLe n m) (hk : p.site ≤ n) :
    KeysLe n (change t m p).2 := by
  unfold change
  cases hf : p.fix with
  | remove => exact keys_unmask n m _ h
  | inert => exact keys_unmask n m _ h
  | shrink e =>
    simp only
    split
    · intro x hx
      simp only [List.mem_cons, List.mem_filter] at hx
      rcases hx with rfl | hx
      · exact hk
      · exact h x hx.1
    · exact h
  | reset =>
    simp only
    split
    · exact h
    · split
      · exact keys_insert n m _ _ h hk
      · exact h
  | add =>
    simp only
    split
    · exact h
    · split
      · exact keys_insert n m _ _ h hk
      · exact h

theorem apply_masks (t : Text) (m : Marks) (p : Problem) :
    (apply t m p).2.masks = (applyCore t m p).2.masks := by
  unfold apply
  cases h : (applyCore t m p).1 <;> simp [h, clearAfter]

theorem keys_apply (t : Text) (n : Nat) (m : Marks) (p : Problem) (h : KeysLe n m) (hk : p.site ≤ n) :
    KeysLe n (apply t m p).2 := by
  have hc : KeysLe n (applyCore t m p).2 := by
    unfold applyCore
    split
    · exact keys_unmask n _ _ h
    · exact keys_change t n _ p h hk
  intro e he
  rw [apply_masks] at he
  exact hc e he

theorem pmin_mem : ∀ (l : List Problem) (p : Problem), pmin l = some p → p ∈ l := by
  intro l
  induction l with
  | nil => intro p h; simp [pmin] at h
  | cons q qs ih =>
    intro p h
    simp only [pmin] at h
    split at h
    · cases h; exact List.mem_cons_self
    · next r hr =>
      split at h
      · cases h; exact List.mem_cons_of_mem _ (ih _ hr)
      · cases h; exact List.mem_cons_self

structure TermLaws (t : Text) (o : Oracle) : Prop where
  text : TextLaws t
  skip_le : ∀ p, p ≤ t.len → t.skip p ≤ t.len
  leaves_in : ∀ m f e, ∀ l ∈ (o.parse m f e).leaves, l.start ≤ t.len
  roots_in : ∀ m pos e, ∀ r ∈ (o.parse m (Frontier.start pos) e).roots,
    pos ≤ r.start ∧ r.start < r.stop ∧ r.stop ≤ t.len

theorem auditLeaf_site (t : Text) (m : Marks) (l : Leaf) (p : Problem)
    (h : (auditLeaf t m l).1 = some p) : p.site = t.skip l.start := by
  simp only [auditLeaf, Option.map_eq_some_iff] at h
  obtain ⟨_, _, rfl⟩ := h
  rfl

theorem audit_site (t : Text) (m : Marks) (leaves : List Leaf) (lo hi n : Nat)
    (hl : ∀ l ∈ leaves, t.skip l.start ≤ n) (hk : KeysLe n m) :
    ∀ p ∈ audit t m leaves lo hi, p.site ≤ n := by
  intro p hp
  simp only [audit, List.mem_append, List.mem_filterMap, List.mem_map, List.mem_filter] at hp
  rcases hp with ⟨x, ⟨l, hl', rfl⟩, hx⟩ | ⟨e, ⟨he, _⟩, rfl⟩
  · rw [auditLeaf_site t m l p hx]
    exact hl l hl'
  · exact hk e he

theorem chosen_site (t : Text) (o : Oracle) (laws : TermLaws t o) (m : Marks) (f : Frontier) (e r : Nat)
    (hk : KeysLe t.len m) (p : Problem) (h : chosen t m (o.parse m f e) r e = some p) : p.site ≤ t.len := by
  unfold chosen at h
  have hm := pmin_mem _ _ h
  simp only [List.mem_filter] at hm
  exact audit_site t m _ r e t.len
    (fun l hl => laws.skip_le _ (laws.leaves_in m f e l hl)) hk p hm.1

theorem windowEnd_le (t : Text) (laws : TextLaws t) (r w reach : Nat) (hreach : reach ≤ t.len) :
    windowEnd t r w reach ≤ t.len := by
  unfold windowEnd
  split
  · exact Nat.le_refl _
  · next h =>
    have h1 := laws.lineStart_le (r + w)
    have h2 := laws.nls_le (t.nls r)
    omega

theorem windowEnd_reach (t : Text) (r w reach : Nat) (h : windowEnd t r w reach ≠ t.len) :
    reach ≤ windowEnd t r w reach := by
  unfold windowEnd at h ⊢
  by_cases hc : t.len ≤ r + w
  · simp [hc] at h
  · simp only [hc, ite_false]
    exact Nat.le_max_right _ _

def DInv (t : Text) (s : DState) : Prop := KeysLe t.len s.marks ∧ s.reach ≤ t.len

def DLt (t : Text) (s' s : DState) : Prop :=
  phi s'.marks (t.len + 1) < phi s.marks (t.len + 1) ∨
    (phi s'.marks (t.len + 1) = phi s.marks (t.len + 1) ∧ t.len - s'.reach < t.len - s.reach)

theorem advance_ok (t : Text) (laws : TextLaws t) (s : DState) (hinv : DInv t s)
    (hne : (windowEnd t s.frontier.at_ s.width s.reach == t.len) = false) :
    s.reach < t.nls (windowEnd t s.frontier.at_ s.width s.reach) ∧
      t.nls (windowEnd t s.frontier.at_ s.width s.reach) ≤ t.len := by
  have hne' : windowEnd t s.frontier.at_ s.width s.reach ≠ t.len := by simpa using hne
  have h1 := windowEnd_reach t _ _ _ hne'
  have h2 := windowEnd_le t laws s.frontier.at_ s.width s.reach hinv.2
  have h3 := laws.nls_gt (windowEnd t s.frontier.at_ s.width s.reach) (by omega)
  exact ⟨by omega, laws.nls_le _⟩

theorem dstep_dec (t : Text) (o : Oracle) (laws : TermLaws t o) (target : Nat) (s : DState)
    (hinv : DInv t s) :
    (∃ out, dstep t o target s = .inl out) ∨
      ∃ s', dstep t o target s = .inr s' ∧ DInv t s' ∧ DLt t s' s := by
  unfold dstep
  dsimp only
  split
  · exact Or.inl ⟨_, rfl⟩
  · split
    · next p hp =>
      split
      · exact Or.inl ⟨_, rfl⟩
      · split
        · exact Or.inl ⟨_, rfl⟩
        · next f _ =>
          split
          · exact Or.inl ⟨_, rfl⟩
          · next hok =>
            split
            · exact Or.inl ⟨_, rfl⟩
            · right
              refine ⟨_, rfl, ⟨?_, by simp⟩, Or.inl ?_⟩
              · exact keys_apply t _ _ p hinv.1 (chosen_site t o laws _ _ _ _ hinv.1 p hp)
              · have hok' : (apply t s.marks p).1 = true := by simpa using hok
                have hd := apply_digit t s.marks p hok'
                exact phi_lt _ _ p.site hd.1 hd.2 _
                  (by have := chosen_site t o laws _ _ _ _ hinv.1 p hp; omega)
    · split
      · exact Or.inl ⟨_, rfl⟩
      · next hne =>
        have ha := advance_ok t laws.text s hinv (by simpa using hne)
        split
        · right
          exact ⟨_, rfl, ⟨hinv.1, ha.2⟩, Or.inr ⟨rfl, by simp; omega⟩⟩
        · split
          · exact Or.inl ⟨_, rfl⟩
          · split
            · split
              · exact Or.inl ⟨_, rfl⟩
              · right
                exact ⟨_, rfl, ⟨hinv.1, ha.2⟩, Or.inr ⟨rfl, by simp; omega⟩⟩
            · right
              exact ⟨_, rfl, ⟨hinv.1, ha.2⟩, Or.inr ⟨rfl, by simp; omega⟩⟩

def dmu (t : Text) (s : DState) : Nat := phi s.marks (t.len + 1) * (t.len + 1) + (t.len - s.reach)

theorem dlt_mu (t : Text) (s' s : DState) (h : DLt t s' s) : dmu t s' < dmu t s := by
  unfold dmu
  rcases h with h | ⟨h1, h2⟩
  · have hb : t.len - s'.reach < t.len + 1 := by omega
    have : phi s'.marks (t.len + 1) * (t.len + 1) + (t.len + 1) ≤ phi s.marks (t.len + 1) * (t.len + 1) := by
      have := Nat.mul_le_mul_right (t.len + 1) (show phi s'.marks (t.len + 1) + 1 ≤ phi s.marks (t.len + 1) by omega)
      simpa [Nat.add_mul] using this
    omega
  · rw [h1]; omega

def DOk (t : Text) (target : Nat) : DOut → Prop
  | .fuel => False
  | .fail m _ => KeysLe t.len m
  | .upto m _ x => KeysLe t.len m ∧ (x = t.len ∨ target ≤ x)

theorem dstep_out (t : Text) (o : Oracle) (laws : TermLaws t o) (target : Nat) (s : DState)
    (hinv : DInv t s) (out : DOut) (h : dstep t o target s = .inl out) : DOk t target out := by
  unfold dstep at h
  dsimp only at h
  split at h
  · cases h; exact ⟨hinv.1, Or.inl rfl⟩
  · split at h
    · next p hp =>
      have hsite := chosen_site t o laws _ _ _ _ hinv.1 p hp
      split at h
      · cases h; exact hinv.1
      · split at h
        · cases h; exact hinv.1
        · split at h
          · cases h; exact keys_apply t _ _ p hinv.1 hsite
          · split at h
            · next hc =>
              cases h
              simp at hc
              exact ⟨keys_apply t _ _ p hinv.1 hsite, Or.inr hc.2⟩
            · cases h
    · split at h
      · cases h; exact ⟨hinv.1, Or.inl rfl⟩
      · split at h
        · cases h
        · split at h
          · cases h; exact hinv.1
          · split at h
            · split at h
              · next hc =>
                cases h
                simp at hc
                exact ⟨hinv.1, Or.inr hc.2⟩
              · cases h
            · cases h

theorem decide_mono (t : Text) (o : Oracle) (target : Nat) :
    ∀ n s, decide t o target n s ≠ .fuel → decide t o target (n + 1) s = decide t o target n s := by
  intro n
  induction n with
  | zero => intro s h; simp [decide] at h
  | succ n ih =>
    intro s h
    simp only [decide] at h ⊢
    split
    · rfl
    · next s' hs =>
      rw [hs] at h
      exact ih s' h

theorem decide_mono_le (t : Text) (o : Oracle) (target : Nat) (n k : Nat) (s : DState)
    (h : decide t o target n s ≠ .fuel) : decide t o target (n + k) s = decide t o target n s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, decide_mono t o target (n + k) s (by rw [ih]; exact h), ih]

theorem decide_terminates (t : Text) (o : Oracle) (laws : TermLaws t o) (target : Nat) :
    ∀ s, DInv t s → ∃ n, DOk t target (decide t o target n s) := by
  intro s
  induction hm : dmu t s using Nat.strongRecOn generalizing s with
  | ind k ih =>
    intro hinv
    rcases dstep_dec t o laws target s hinv with ⟨out, hout⟩ | ⟨s', hs', hinv', hlt⟩
    · exact ⟨1, by simp only [decide, hout]; exact dstep_out t o laws target s hinv out hout⟩
    · obtain ⟨n, hn⟩ := ih (dmu t s') (by rw [← hm]; exact dlt_mu t s' s hlt) s' rfl hinv'
      exact ⟨n + 1, by simp only [decide, hs']; exact hn⟩

theorem decide_ok (t : Text) (o : Oracle) (laws : TermLaws t o) (target : Nat) :
    ∀ n s, DInv t s → decide t o target n s ≠ .fuel → DOk t target (decide t o target n s) := by
  intro n
  induction n with
  | zero => intro s _ h; simp [decide] at h
  | succ n ih =>
    intro s hinv h
    simp only [decide] at h ⊢
    split
    · next out hout => exact dstep_out t o laws target s hinv out hout
    · next s' hs =>
      rw [hs] at h
      rcases dstep_dec t o laws target s hinv with ⟨out, hout⟩ | ⟨s'', hs'', hinv'', _⟩
      · rw [hout] at hs; cases hs
      · rw [hs''] at hs
        cases hs
        exact ih _ hinv'' h

theorem commitRoots_mono (t : Text) (h : Holes) :
    ∀ roots pos out, pos ≤ (commitRoots t h roots pos out).1 := by
  intro roots
  induction roots with
  | nil => intro pos out; exact Nat.le_refl _
  | cons r rs ih =>
    intro pos out
    simp only [commitRoots]
    exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (ih _ _))

theorem commitRoots_adv (t : Text) (h : Holes) (laws : TextLaws t) (r : Root) (rs : List Root)
    (pos : Nat) (out : List Blk) (h1 : pos ≤ r.start) (h2 : r.start < r.stop) (h3 : r.stop ≤ t.len) :
    pos < (commitRoots t h (r :: rs) pos out).1 := by
  simp only [commitRoots]
  have hl : max (r.stop - 1) r.start < t.len := by omega
  have hg := laws.nls_gt _ hl
  have := commitRoots_mono t h rs (max (t.nls (max (r.stop - 1) r.start)) (max (t.lineStart r.start) pos))
    (out ++ h.holes pos (max (t.lineStart r.start) pos) ++
      [Blk.root (max (t.lineStart r.start) pos) (max (t.nls (max (r.stop - 1) r.start)) (max (t.lineStart r.start) pos)) r.tag])
  have := Nat.le_max_left (t.nls (max (r.stop - 1) r.start)) (max (t.lineStart r.start) pos)
  omega

theorem commit_mono (t : Text) (h : Holes) (roots : List Root) (upto : Nat) (exact : Bool)
    (pos : Nat) (out : List Blk) : (commitRoots t h roots pos out).1 ≤ (commit t h roots upto exact pos out).1 := by
  unfold commit
  dsimp only
  generalize (if exact = true then upto else walkBack t (commitRoots t h roots pos out).1 upto upto) = u
  split
  · next hlt => exact Nat.le_of_lt hlt
  · exact Nat.le_refl _

theorem commit_exact (t : Text) (h : Holes) (roots : List Root) (upto pos : Nat) (out : List Blk) :
    upto ≤ (commit t h roots upto true pos out).1 := by
  unfold commit
  simp only [ite_true]
  split
  · exact Nat.le_refl _
  · omega

def SInv (t : Text) (s : PState) : Prop := KeysLe t.len s.marks ∧ 1 ≤ s.window

def smu (t : Text) (s : PState) : Nat := phi s.marks (t.len + 1) * (t.len + 1) + (t.len - s.window)

theorem mem_filter_toList (o : Option Problem) (f : Problem → Bool) (p : Problem)
    (h : p ∈ (o.filter f).toList) : o = some p := by
  cases o with
  | none => simp [Option.filter] at h
  | some q =>
    simp only [Option.filter] at h
    split at h
    · simp at h; rw [h]
    · simp at h

theorem settle_site (t : Text) (o : Oracle) (laws : TermLaws t o) (m : Marks) (pos e : Nat)
    (hk : KeysLe t.len m) (complete : Nat) (p : Problem)
    (hp : settle t m (o.parse m (Frontier.start pos) e) complete pos e = some p) : p.site ≤ t.len := by
  unfold settle at hp
  have hm := pmin_mem _ _ hp
  simp only [List.mem_append, List.mem_filter] at hm
  rcases hm with ⟨hm, _⟩ | hm
  · exact audit_site t m _ pos e t.len
      (fun l hl => laws.skip_le _ (laws.leaves_in m _ e l hl)) hk p hm
  · unfold boundary at hm
    split at hm
    · next r hr =>
      have hrin := laws.roots_in m pos e r (List.mem_of_getElem? hr)
      split at hm
      · next k _ =>
        have hq := mem_filter_toList _ _ _ hm
        rw [auditLeaf_site t m ⟨r.start, k⟩ p hq]
        exact laws.skip_le _ (by show r.start ≤ t.len; omega)
      · simp at hm
    · simp at hm

theorem walkBack_top (t : Text) (pos : Nat) :
    ∀ k upto, ¬(pos < upto ∧ upto < t.len) → walkBack t pos k upto = upto := by
  intro k upto h
  cases k with
  | zero => rfl
  | succ k =>
    simp only [walkBack]
    split
    · next hc => simp at hc; exact absurd hc h
    · rfl

theorem seqApply_spec (t : Text) (o : Oracle) (laws : TermLaws t o) (m : Marks) (pos e complete : Nat)
    (hk : KeysLe t.len m) :
    KeysLe t.len (seqApply t m (o.parse m (Frontier.start pos) e) complete pos e).2 ∧
      ((seqApply t m (o.parse m (Frontier.start pos) e) complete pos e).1 = true →
        phi (seqApply t m (o.parse m (Frontier.start pos) e) complete pos e).2 (t.len + 1) < phi m (t.len + 1)) := by
  unfold seqApply
  split
  · next p hp =>
    have hsite := settle_site t o laws m pos e hk complete p hp
    refine ⟨keys_apply t _ _ p hk hsite, fun ha => ?_⟩
    have hd := apply_digit t m p ha
    exact phi_lt _ _ p.site hd.1 hd.2 (t.len + 1) (by omega)
  · exact ⟨hk, fun h => by simp at h⟩

theorem seqComplete_le (t : Text) (v : View) (e : Nat) : seqComplete t v e ≤ v.roots.length := by
  unfold seqComplete
  split <;> omega

theorem phi_mul_lt (t : Text) (a b : Nat) (wa wb : Nat) (h : a < b) (hw : wa ≤ t.len) :
    a * (t.len + 1) + wa < b * (t.len + 1) + wb := by
  have := Nat.mul_le_mul_right (t.len + 1) (show a + 1 ≤ b by omega)
  simp [Nat.add_mul] at this
  omega

theorem sstep_dec (t : Text) (h : Holes) (o : Oracle) (laws : TermLaws t o) (s : PState)
    (hinv : SInv t s) (hpos : s.pos < t.len) :
    (∃ s', sstep t h o s = .inl s' ∧ s.pos < s'.pos ∧ SInv t s') ∨
      ∃ s', sstep t h o s = .inr s' ∧ SInv t s' ∧ s'.pos = s.pos ∧ smu t s' < smu t s := by
  have hspec := seqApply_spec t o laws s.marks s.pos (seqEnd t s.pos s.window)
    (seqComplete t (o.parse s.marks (Frontier.start s.pos) (seqEnd t s.pos s.window)) (seqEnd t s.pos s.window)) hinv.1
  have hroots := laws.roots_in s.marks s.pos (seqEnd t s.pos s.window)
  have hcle := seqComplete_le t (o.parse s.marks (Frontier.start s.pos) (seqEnd t s.pos s.window)) (seqEnd t s.pos s.window)
  unfold sstep
  dsimp only
  generalize hv : o.parse s.marks (Frontier.start s.pos) (seqEnd t s.pos s.window) = v at hspec hroots hcle ⊢
  generalize hcomp : seqComplete t v (seqEnd t s.pos s.window) = complete at hspec hcle ⊢
  have hcdef := hcomp
  unfold seqComplete at hcdef
  generalize he : seqEnd t s.pos s.window = e at hspec hroots hcomp hcdef hcle ⊢
  split
  · next hc =>
    right
    refine ⟨_, rfl, ⟨hinv.1, by have := hinv.2; simp; omega⟩, rfl, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
    have hne : e ≠ t.len := by simpa using hc.2
    have hw : s.window < t.len := by
      rw [← he] at hne
      unfold seqEnd at hne
      split at hne
      · exact absurd rfl hne
      · omega
    unfold smu
    have := hinv.2
    simp only
    omega
  · next hc =>
    split
    · next ha =>
      right
      refine ⟨_, rfl, ⟨hspec.1, hinv.2⟩, rfl, ?_⟩
      unfold smu
      exact phi_mul_lt t _ _ _ _ (hspec.2 ha) (by omega)
    · left
      refine ⟨_, rfl, ?_, ⟨hspec.1, hinv.2⟩⟩
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', not_and] at hc
      by_cases hc0 : complete = 0
      · have heof : e = t.len := by
          have := hc hc0
          simpa using this
        have hnil : v.roots = [] := by
          rw [heof] at hcdef
          simp at hcdef
          rw [hc0] at hcdef
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hc0
        unfold commit seqUpto
        simp only [hnil, List.take_nil, commitRoots, List.getElem?_nil, Bool.false_eq_true, ite_false]
        rw [walkBack_top t s.pos _ _ (by omega)]
        simp [hpos]
      · apply Nat.lt_of_lt_of_le _ (commit_mono t h _ _ _ _ _)
        cases hr : v.roots with
        | nil => rw [hr] at hcle; simp at hcle; omega
        | cons r rs =>
          obtain ⟨k, hk⟩ : ∃ k, complete = k + 1 := ⟨complete - 1, by omega⟩
          rw [hk, List.take_succ_cons]
          have := hroots r (by rw [hr]; exact List.mem_cons_self)
          exact Nat.lt_of_lt_of_le (commitRoots_adv t h laws.text r _ s.pos s.out this.1 this.2.1 this.2.2)
            (Nat.le_refl _)

theorem fillSeq_ok (t : Text) (h : Holes) (o : Oracle) (laws : TermLaws t o) :
    ∀ n s s', SInv t s → s.pos < t.len → fillSeq t h o n s = some s' → s.pos < s'.pos ∧ SInv t s' := by
  intro n
  induction n with
  | zero => intro s s' _ _ h; simp [fillSeq] at h
  | succ n ih =>
    intro s s' hinv hpos hf
    simp only [fillSeq] at hf
    rcases sstep_dec t h o laws s hinv hpos with ⟨x, hx, hlt, hxi⟩ | ⟨x, hx, hxi, hxp, _⟩
    · rw [hx] at hf; cases hf; exact ⟨hlt, hxi⟩
    · rw [hx] at hf
      have := ih x s' hxi (by omega) hf
      exact ⟨by omega, this.2⟩

theorem fillSeq_mono (t : Text) (h : Holes) (o : Oracle) :
    ∀ n k s x, fillSeq t h o n s = some x → fillSeq t h o (n + k) s = some x := by
  intro n
  induction n with
  | zero => intro k s x h; simp [fillSeq] at h
  | succ n ih =>
    intro k s x hf
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [fillSeq] at hf ⊢
    split at hf
    · exact hf
    · exact ih k _ x hf

theorem fillSeq_terminates (t : Text) (h : Holes) (o : Oracle) (laws : TermLaws t o) :
    ∀ s, SInv t s → s.pos < t.len → ∃ n x, fillSeq t h o n s = some x := by
  intro s
  induction hm : smu t s using Nat.strongRecOn generalizing s with
  | ind k ih =>
    intro hinv hpos
    rcases sstep_dec t h o laws s hinv hpos with ⟨x, hx, _, _⟩ | ⟨x, hx, hxi, hxp, hlt⟩
    · exact ⟨1, x, by simp [fillSeq, hx]⟩
    · obtain ⟨n, y, hy⟩ := ih (smu t x) (by omega) x rfl hxi (by omega)
      exact ⟨n + 1, y, by simp [fillSeq, hx, hy]⟩

theorem fillSeq_ok' (t : Text) (h : Holes) (o : Oracle) (laws : TermLaws t o) (n : Nat) (s s' : PState)
    (hf : fillSeq t h o n s = some s') (hinv : SInv t s) (hpos : s.pos < t.len) : s.pos < s'.pos ∧ SInv t s' :=
  fillSeq_ok t h o laws n s s' hinv hpos hf

theorem phaseB_mono (t : Text) (h : Holes) (o : Oracle) (n k : Nat) (s : PState) (m : Marks) (fed upto : Nat)
    (x : PState) (hf : phaseB t h o n s m fed upto = some x) : phaseB t h o (n + k) s m fed upto = some x := by
  unfold phaseB at hf ⊢
  dsimp only at hf ⊢
  split at hf
  · next hc => rw [ite_eq_left_of_eq_true _ _ (by simpa using hc)]; exact fillSeq_mono t h o n k _ x hf
  · next hc => rw [ite_eq_right_of_eq_false _ _ (by simpa using hc)]; exact hf

theorem decide_init (t : Text) (s : PState) (hinv : SInv t s) (hpos : s.pos < t.len) :
    DInv t ⟨s.marks, s.fed, Frontier.start s.pos, 0, s.pos, s.pos⟩ :=
  ⟨hinv.1, Nat.le_of_lt hpos⟩

theorem fill_progress (t : Text) (h : Holes) (o : Oracle) (laws : TermLaws t o) (n : Nat)
    (s s' : PState) (hinv : SInv t s) (hpos : s.pos < t.len) (hf : fill t h o n s = some s') :
    s.pos < s'.pos ∧ SInv t s' := by
  unfold fill at hf
  split at hf
  · cases hf
  · next m fed hd =>
    have hok := decide_ok t o laws (s.pos + s.window) n _ (decide_init t s hinv hpos) (by rw [hd]; simp)
    rw [hd] at hok
    have key := fillSeq_ok' t h o laws n _ s' hf ⟨hok, hinv.2⟩ hpos
    exact key
  · next m fed upto hd =>
    have hok := decide_ok t o laws (s.pos + s.window) n _ (decide_init t s hinv hpos) (by rw [hd]; simp)
    rw [hd] at hok
    have hup : s.pos < upto := by
      rcases hok.2 with h1 | h1
      · omega
      · have := hinv.2; omega
    unfold phaseB at hf
    dsimp only at hf
    split at hf
    · have key := fillSeq_ok' t h o laws n _ s' hf ⟨hok.1, hinv.2⟩ hpos
      exact key
    · cases hf
      refine ⟨Nat.lt_of_lt_of_le hup (commit_exact t h _ _ _ _), hok.1, hinv.2⟩

theorem fill_mono (t : Text) (h : Holes) (o : Oracle) (n k : Nat) (s x : PState)
    (hf : fill t h o n s = some x) : fill t h o (n + k) s = some x := by
  unfold fill at hf ⊢
  split at hf
  · cases hf
  · next m fed hd =>
    rw [decide_mono_le t o _ n k _ (by rw [hd]; simp), hd]
    exact fillSeq_mono t h o n k _ x hf
  · next m fed upto hd =>
    rw [decide_mono_le t o _ n k _ (by rw [hd]; simp), hd]
    exact phaseB_mono t h o n k s m fed upto x hf

theorem fill_terminates (t : Text) (h : Holes) (o : Oracle) (laws : TermLaws t o) (s : PState)
    (hinv : SInv t s) (hpos : s.pos < t.len) : ∃ n x, fill t h o n s = some x := by
  obtain ⟨n1, hn1⟩ := decide_terminates t o laws (s.pos + s.window) _ (decide_init t s hinv hpos)
  have hne : decide t o (s.pos + s.window) n1 ⟨s.marks, s.fed, Frontier.start s.pos, 0, s.pos, s.pos⟩ ≠ .fuel := by
    intro h0; rw [h0] at hn1; exact hn1
  cases hd : decide t o (s.pos + s.window) n1 ⟨s.marks, s.fed, Frontier.start s.pos, 0, s.pos, s.pos⟩ with
  | fuel => exact absurd hd hne
  | fail m fed =>
    rw [hd] at hn1
    have hseq : ∃ n2 x, fillSeq t h o n2 { s with marks := m, fed := fed, fallbacks := s.fallbacks + 1 } = some x :=
      fillSeq_terminates t h o laws _ ⟨hn1, hinv.2⟩ hpos
    obtain ⟨n2, x, hx⟩ := hseq
    refine ⟨n1 + n2, x, ?_⟩
    unfold fill
    rw [decide_mono_le t o _ n1 n2 _ hne, hd]
    simpa [Nat.add_comm] using fillSeq_mono t h o n2 n1 _ x hx
  | upto m fed upto =>
    rw [hd] at hn1
    have hpb : ∃ n2 x, phaseB t h o n2 s m fed upto = some x := by
      unfold phaseB
      dsimp only
      split
      · exact fillSeq_terminates t h o laws _ ⟨hn1.1, hinv.2⟩ hpos
      · exact ⟨0, _, rfl⟩
    obtain ⟨n2, x, hx⟩ := hpb
    refine ⟨n1 + n2, x, ?_⟩
    unfold fill
    rw [decide_mono_le t o _ n1 n2 _ hne, hd]
    simpa [Nat.add_comm] using phaseB_mono t h o n2 n1 s m fed upto x hx

theorem run_mono (t : Text) (h : Holes) (o : Oracle) :
    ∀ n k s x, run t h o n s = some x → run t h o (n + k) s = some x := by
  intro n
  induction n with
  | zero => intro k s x h; simp [run] at h
  | succ n ih =>
    intro k s x hr
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [run] at hr ⊢
    split at hr
    · next hl => rw [ite_eq_left_of_eq_true _ _ (by simpa using hl)]; exact hr
    · next hl =>
      rw [ite_eq_right_of_eq_false _ _ (by simpa using hl)]
      split at hr
      · cases hr
      · next y hy =>
        rw [fill_mono t h o n k s y hy]
        exact ih k y x hr

theorem run_terminates (t : Text) (h : Holes) (o : Oracle) (laws : TermLaws t o) :
    ∀ s, SInv t s → ∃ n x, run t h o n s = some x ∧ t.len ≤ x.pos := by
  intro s
  induction hm : t.len - s.pos using Nat.strongRecOn generalizing s with
  | ind k ih =>
    intro hinv
    by_cases hl : t.len ≤ s.pos
    · exact ⟨1, s, by simp [run, hl], hl⟩
    · obtain ⟨n1, y, hy⟩ := fill_terminates t h o laws s hinv (by omega)
      have hp := fill_progress t h o laws n1 s y hinv (by omega) hy
      obtain ⟨n2, x, hx, hxl⟩ := ih (t.len - y.pos) (by omega) y rfl hp.2
      refine ⟨n1 + n2 + 1, x, ?_, hxl⟩
      simp only [run, hl, ite_false]
      rw [fill_mono t h o n1 n2 s y hy]
      simpa [Nat.add_comm] using run_mono t h o n2 n1 y x hx

end StrataParse.Restart
