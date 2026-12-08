import AnthologyParse.Phase

namespace AnthologyParse.Model

theorem NQ.frontier_eq {c : Ctx} {φ φ' : Phase} {n : Node} (h : NQ c φ n) (e : frontier c φ = frontier c φ') :
    NQ c φ' n := by
  unfold NQ at *
  rw [← e]
  exact h

theorem KindOK.fields {n m : Node} {hi : Nat} (h : KindOK n hi) (k : m.kind = n.kind) (l : m.lstart = n.lstart)
    (s : m.start = n.start) : KindOK m hi := by
  unfold KindOK at *
  rw [k, l, s]
  exact h

theorem Below.stop_map {out : List Tree} (f : Node → Node) (hf : ∀ n, (f n).start = n.start ∧ (f n).lstart = n.lstart ∧
    (f n).children = n.children) : ∀ (n : Node) (ns : List Node), Below out n ns → Below out (f n) (ns.map f)
  | n, [], h => by simp only [Below, List.map_nil, (hf n).2.1]; exact h
  | n, p :: ps, h => by
    obtain ⟨h1, h2, h3⟩ := h
    simp only [Below, List.map_cons, (hf n).1, (hf p).1, (hf p).2.2]
    exact ⟨h1, h2, Below.stop_map f hf p ps h3⟩

theorem not_sealed_frontier {c : Ctx} {φ : Phase} (h : φ ≠ .sealed) : frontier c φ = c.ls := by
  cases φ <;> simp_all [frontier]

theorem ready_at {c : Ctx} {φ : Phase} {bl : Bld} {p : Nat} (h : Inv c φ bl) (hs : φ ≠ .sealed) (hp : φ.lo ≤ p) :
    Ready bl.out (c.ls + p) c.ls bl.stack := by
  have hst := h.stack
  rw [not_sealed_frontier hs] at hst
  match hb : bl.stack with
  | [] => rw [hb] at hst; exact ⟨hst, by omega⟩
  | n :: ns =>
    rw [hb] at hst
    have hph := h.phase
    rw [hb] at hph
    have hnq := h.nodes n (by rw [hb]; exact List.mem_cons_self)
    have hle : n.start ≤ c.ls + p := by
      cases φ with
      | pre => have := hph n List.mem_cons_self; have := hnq.1.2.1; omega
      | opened q => simp [PhaseOK] at hph; simp [Phase.lo] at hp; omega
      | sealed => exact absurd rfl hs
    exact ⟨hle, Fits.mono hst.1 (Nat.le_refl _) (by omega), hst.2⟩

theorem push_inv {c : Ctx} {φ : Phase} {bl : Bld} {k : Kind} {p : Nat} (h : Inv c φ bl) (hs : φ ≠ .sealed)
    (hp : φ.lo ≤ p) (hpn : c.ls + p < c.le) (hk : KindOK ⟨k, c.ls, c.ls + p, c.le, []⟩ c.le) :
    Inv c (.opened p) (bl.push c k p) := by
  have hr := ready_at h hs hp
  have hf : frontier c φ = c.ls := not_sealed_frontier hs
  refine ⟨?_, ?_, ?_⟩
  · show StackOK c.ls bl.out (⟨k, c.ls, c.ls + p, c.le, []⟩ :: bl.stack)
    refine ⟨.nil, ?_⟩
    cases hb : bl.stack with
    | nil => rw [hb] at hr; exact hr.1
    | cons n ns => rw [hb] at hr; exact hr
  · intro n hn
    rcases List.mem_cons.mp hn with e | e
    · subst e
      refine ⟨⟨by simp, by simp; omega, ?_⟩, by simp; omega, by simp⟩
      simp only [frontier]
      exact KindOK.mono hk (by omega)
    · exact NQ.frontier_eq (h.nodes n e) (by rw [hf]; rfl)
  · show c.ls + p ≤ c.ls + p
    exact Nat.le_refl _

theorem para_lines_le {n : Node} {hi : Nat} (hk : KindOK n hi) :
    ∀ lines, n.kind = .para lines → ∀ l ∈ lines, l.stop ≤ hi := by
  intro lines h l hl
  unfold KindOK at hk
  rw [h] at hk
  exact (LinesOK.mem hk.2.1 hl).2.2.2

theorem attach_inv {c : Ctx} {φ : Phase} {bl : Bld} {tg : Tag} {p : Nat} (h : Inv c φ bl) (hs : φ ≠ .sealed)
    (hp : φ.lo ≤ p) (hpn : c.ls + p < c.le) :
    Inv c .sealed (bl.attach (.mk tg (c.ls + p) c.le []) c.ls) := by
  have hr := ready_at h hs hp
  have hc : c.ls ≤ c.le := by omega
  obtain ⟨st, out⟩ := bl
  refine ⟨attach_ok hr ⟨hpn, .nil⟩ (Nat.le_refl _), ?_, trivial⟩
  intro m hm
  obtain ⟨m', hm', sm⟩ := attach_same 0 _ _ _ m hm
  exact NQ.same (NQ.seal (h.nodes m' hm') hc) sm (Nat.zero_le _)

theorem stack_mono {c : Ctx} {φ : Phase} {bl : Bld} (h : Inv c φ bl) (hc : c.ls ≤ c.le) :
    StackOK c.le bl.out bl.stack := StackOK.mono h.stack (frontier_le c φ hc)

theorem closeLine_inv {c : Ctx} {φ : Phase} {bl : Bld} (h : Inv c φ bl) (hs : φ ≠ .sealed) (hc : c.ls ≤ c.le) :
    Inv c .sealed (bl.closeLine c.le) := by
  have hf : frontier c φ = c.ls := not_sealed_frontier hs
  obtain ⟨st, out⟩ := bl
  cases st with
  | nil => exact ⟨stack_mono h hc, fun _ h => by simp [Bld.closeLine, Bld.mapTop, Bld.closeTop] at h, trivial⟩
  | cons n ns =>
    have hst := h.stack
    rw [hf] at hst
    obtain ⟨⟨hl, hlt, hk⟩, h4, h5⟩ := h.nodes n List.mem_cons_self
    rw [hf] at hk
    refine ⟨?_, ?_, trivial⟩
    · show StackOK c.le (Bld.closeTop ⟨{ n with stop := c.le } :: ns, out⟩).out
        (Bld.closeTop ⟨{ n with stop := c.le } :: ns, out⟩).stack
      exact closeTop_ok (F := c.ls) hst.1 (Below.congr hst.2 rfl rfl)
        ⟨hl, by simp; omega, KindOK.fields (KindOK.mono hk (by omega)) rfl rfl rfl⟩ hc (Nat.le_refl _)
    · intro m hm
      obtain ⟨m', hm', sm⟩ := closeTop_same c.le { n with stop := c.le } _ _
        (para_lines_le (KindOK.fields (KindOK.mono hk (show max n.stop c.ls ≤ c.le by omega)) rfl rfl rfl)) m hm
      exact NQ.same (NQ.seal (h.nodes m' (List.mem_cons_of_mem _ hm')) hc) sm (Nat.le_max_right _ _)

theorem mapTop_inv {c : Ctx} {φ : Phase} {bl : Bld} (f : Node → Node) (h : Inv c φ bl)
    (hf : ∀ n, (f n).start = n.start ∧ (f n).lstart = n.lstart ∧ (f n).children = n.children ∧ (f n).stop = n.stop)
    (hk : ∀ n hi, KindOK n hi → KindOK (f n) hi) : Inv c φ (bl.mapTop f) := by
  obtain ⟨st, out⟩ := bl
  cases st with
  | nil => exact h
  | cons n ns =>
    have hst := h.stack
    obtain ⟨f1, f2, f3, f4⟩ := hf n
    refine ⟨?_, ?_, ?_⟩
    · show StackOK _ out (f n :: ns)
      exact ⟨by rw [f1, f3]; exact hst.1, Below.congr hst.2 f1 f2⟩
    · intro m hm
      rcases List.mem_cons.mp hm with e | e
      · subst e
        obtain ⟨⟨hl, hlt, hkk⟩, h4, h5⟩ := h.nodes n List.mem_cons_self
        refine ⟨⟨by omega, by omega, ?_⟩, by omega, by omega⟩
        rw [f4]; exact hk _ _ hkk
      · exact h.nodes m (List.mem_cons_of_mem _ e)
    · have hph := h.phase
      cases φ with
      | pre =>
        intro m hm
        rcases List.mem_cons.mp hm with e | e
        · subst e; rw [f4]; exact hph n List.mem_cons_self
        · exact hph m (List.mem_cons_of_mem _ e)
      | opened q => show (f n).start ≤ _; rw [f1]; exact hph
      | sealed => trivial

theorem close_inv {c : Ctx} {bl : Bld} (h : Inv c .pre bl) : Inv c .pre bl.closeTop := by
  obtain ⟨st, out⟩ := bl
  cases st with
  | nil => exact h
  | cons n ns =>
    have hst := h.stack
    have hph : ∀ m ∈ n :: ns, m.stop = c.ls := h.phase
    obtain ⟨⟨hl, hlt, hk⟩, h4, h5⟩ := h.nodes n List.mem_cons_self
    have hn : n.stop = c.ls := hph n List.mem_cons_self
    have hk' : KindOK n c.ls := by rw [hn] at hk; simpa [frontier] using hk
    refine ⟨?_, ?_, ?_⟩
    · exact closeTop_ok (F := c.ls) hst.1 hst.2 ⟨hl, hlt, by rw [hn] at hk; simpa [frontier] using hk⟩
        (by omega) (by simp [frontier]; omega)
    · intro m hm
      obtain ⟨m', hm', sm⟩ := closeTop_same c.ls _ _ _ (para_lines_le hk') m hm
      exact NQ.same (h.nodes m' (List.mem_cons_of_mem _ hm')) sm (Nat.le_max_right _ _)
    · intro m hm
      obtain ⟨m', hm', sm⟩ := closeTop_same c.ls _ _ _ (para_lines_le hk') m hm
      rw [sm.2.2.2]; exact hph m' (List.mem_cons_of_mem _ hm')

end AnthologyParse.Model
