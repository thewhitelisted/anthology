import AnthologyParse.BuildInv

namespace AnthologyParse.Model

theorem seal_inv {c : Ctx} {φ : Phase} {bl : Bld} (h : Inv c φ bl) (hc : c.ls ≤ c.le) : Inv c .sealed bl :=
  ⟨stack_mono h hc, fun n hn => NQ.seal (h.nodes n hn) hc, trivial⟩

theorem mapTop_seal {c : Ctx} {φ : Phase} {bl : Bld} (f : Node → Node) (h : Inv c φ bl) (hc : c.ls ≤ c.le)
    (hf : ∀ n, (f n).start = n.start ∧ (f n).lstart = n.lstart ∧ (f n).children = n.children ∧ (f n).stop = n.stop)
    (hk : ∀ n, bl.stack.head? = some n → KindOK (f n) c.le) : Inv c .sealed (bl.mapTop f) := by
  have hs := seal_inv h hc
  obtain ⟨st, out⟩ := bl
  cases st with
  | nil => exact hs
  | cons n ns =>
    have hst := hs.stack
    obtain ⟨f1, f2, f3, f4⟩ := hf n
    refine ⟨?_, ?_, trivial⟩
    · show StackOK _ out (f n :: ns)
      exact ⟨by rw [f1, f3]; exact hst.1, Below.congr hst.2 f1 f2⟩
    · intro m hm
      rcases List.mem_cons.mp hm with e | e
      · subst e
        obtain ⟨⟨hl, hlt, _⟩, h4, h5⟩ := hs.nodes n List.mem_cons_self
        refine ⟨⟨by omega, by omega, ?_⟩, by omega, by omega⟩
        rw [f4]
        exact KindOK.mono (hk n rfl) (by simp only [frontier]; exact Nat.le_max_right _ _)
      · exact hs.nodes m (List.mem_cons_of_mem _ e)

theorem code_inv {c : Ctx} {bl : Bld} {blank : Bool} {ls : LineSpan} (h : Inv c .pre bl) (hc : c.ls ≤ c.le) :
    Inv c .sealed (bl.mapTop (codeLine c.le blank ls)) := by
  apply mapTop_seal _ h hc
  · intro n; unfold codeLine; split <;> (try split) <;> simp
  · intro n hn
    obtain ⟨⟨_, hlt, hk⟩, _, h5⟩ := h.nodes n (List.mem_of_mem_head? hn)
    unfold codeLine
    split
    · unfold KindOK; simp
    · split
      · rename_i last lines blanks hkind _
        unfold KindOK at hk ⊢
        rw [hkind] at hk
        simp only at hk ⊢
        exact ⟨hk.1, Nat.le_trans hk.2 (by simp [frontier]; omega)⟩
      · rename_i last lines blanks hkind _
        unfold KindOK
        simp only
        omega
    · exact KindOK.mono hk (by simp [frontier]; omega)

theorem paraLine_inv {c : Ctx} {bl : Bld} {p : Nat} {text : List Char} (h : Inv c .pre bl) (hp : c.ls + p < c.le) :
    Inv c .sealed (bl.mapTop (addLine ⟨c.ls, c.ls + p, c.le, text⟩)) := by
  have hc : c.ls ≤ c.le := by omega
  apply mapTop_seal _ h hc
  · intro n; unfold addLine; split <;> simp
  · intro n hn
    have hm := List.mem_of_mem_head? hn
    obtain ⟨⟨hl, hlt, hk⟩, _, h5⟩ := h.nodes n hm
    have hstop : n.stop = c.ls := h.phase n hm
    unfold addLine
    split
    · rename_i lines hkind
      unfold KindOK at hk ⊢
      rw [hkind] at hk
      simp only [frontier, hstop, Nat.max_self] at hk
      obtain ⟨_, hL, hS⟩ := hk
      refine ⟨by simp, LinesOK.append_one hL (Nat.le_refl _) (by simp; omega) (by simp) (by simp; omega) (by simp), ?_⟩
      intro l hl'
      rcases List.mem_append.mp hl' with e | e
      · exact hS l e
      · simp at e; subst e; simp; omega
    · exact KindOK.mono hk (by simp [frontier]; omega)

theorem setext_inv {c : Ctx} {bl : Bld} {level : Nat} (h : Inv c .pre bl) (hc : c.ls ≤ c.le) :
    Inv c .sealed (bl.setext c.le level) := by
  obtain ⟨st, out⟩ := bl
  cases st with
  | nil => exact seal_inv h hc
  | cons n ns =>
    have hst := h.stack
    obtain ⟨⟨hl, hlt, hk⟩, h4, h5⟩ := h.nodes n List.mem_cons_self
    have hstop : n.stop = c.ls := h.phase n List.mem_cons_self
    have hnodes : ∀ m ∈ ns, NQ c .sealed m := fun m hm => NQ.seal (h.nodes m (List.mem_cons_of_mem _ hm)) hc
    unfold Bld.setext
    simp only
    split
    · rename_i lines hkind
      unfold KindOK at hk
      rw [hkind] at hk
      simp only [frontier, hstop, Nat.max_self] at hk
      obtain ⟨hne, hL, hS⟩ := hk
      refine ⟨paragraph_ok hst.2 hl hne (LinesOK.mono hL (Nat.le_refl _) hc) hS (Nat.le_refl _)
        (fun _ l hl' => by have := LinesOK.mem hL hl'; omega), ?_, trivial⟩
      intro m hm
      obtain ⟨m', hm', sm⟩ := paragraph_same c.le _ _ _ _ _
        (fun l hl' => by have := LinesOK.mem hL hl'; omega) m hm
      exact NQ.same (hnodes m' hm') sm (Nat.le_max_right _ _)
    · exact ⟨Ready.stack (hst.2.ready hl) (by simp only [frontier]; omega), hnodes, trivial⟩

theorem blankCodeLine_fields (ls : LineSpan) (n : Node) :
    (blankCodeLine ls n).start = n.start ∧ (blankCodeLine ls n).lstart = n.lstart ∧
      (blankCodeLine ls n).children = n.children ∧ (blankCodeLine ls n).stop = n.stop := by
  unfold blankCodeLine; split <;> simp

theorem blankCodeLine_kind (ls : LineSpan) (n : Node) (hi : Nat) (h : KindOK n hi) :
    KindOK (blankCodeLine ls n) hi := by
  unfold blankCodeLine
  split
  · rename_i last lines blanks hk; unfold KindOK at h ⊢; rw [hk] at h; exact h
  · exact h

theorem mathLine_fields (ls : LineSpan) (n : Node) :
    (mathLine ls n).start = n.start ∧ (mathLine ls n).lstart = n.lstart ∧
      (mathLine ls n).children = n.children ∧ (mathLine ls n).stop = n.stop := by
  unfold mathLine; split <;> simp

theorem mathLine_kind (ls : LineSpan) (n : Node) (hi : Nat) (h : KindOK n hi) :
    KindOK (mathLine ls n) hi := by
  unfold mathLine
  split
  · unfold KindOK; simp
  · exact h

theorem closeMath_fields (n : Node) :
    (closeMath n).start = n.start ∧ (closeMath n).lstart = n.lstart ∧ (closeMath n).children = n.children ∧
      (closeMath n).stop = n.stop := by
  unfold closeMath; split <;> simp

theorem closeMath_kind (n : Node) (hi : Nat) (h : KindOK n hi) : KindOK (closeMath n) hi := by
  unfold closeMath
  split
  · rename_i hk; unfold KindOK; simp
  · exact h

theorem apply_inv {c : Ctx} (hc : c.ls + c.b.length ≤ c.le) {φ φ' : Phase} {bl : Bld} {e : Event}
    (h : Inv c φ bl) (hn : φ.next c.b.length e = some φ') : Inv c φ' (bl.apply c e) := by
  have hcl : c.ls ≤ c.le := by omega
  cases e <;> cases φ <;> simp [Phase.next, Phase.openAt_some, Phase.lo] at hn
  all_goals first
    | (subst hn
       first
       | exact h
       | exact mapTop_inv (blankCodeLine _) h (blankCodeLine_fields _) (blankCodeLine_kind _)
       | exact mapTop_inv (mathLine _) h (mathLine_fields _) (mathLine_kind _)
       | exact close_inv h
       | exact setext_inv h hcl
       | exact code_inv h hcl
       | exact closeLine_inv h (by simp) hcl
       | exact closeLine_inv (mapTop_inv closeMath h closeMath_fields closeMath_kind) (by simp) hcl)
    | (obtain ⟨⟨hp1, hp2⟩, rfl⟩ := hn
       first
       | exact push_inv h (by simp) (by simp [Phase.lo] <;> omega) (by omega)
           (by unfold KindOK; simp [LinesOK] <;> omega)
       | exact attach_inv h (by simp) (by simp [Phase.lo] <;> omega) (by omega))
    | (obtain ⟨hp2, rfl⟩ := hn
       first
       | exact paraLine_inv h (by omega)
       | exact push_inv h (by simp) (by simp [Phase.lo]) (by omega) (by unfold KindOK; simp [LinesOK] <;> omega)
       | exact attach_inv h (by simp) (by simp [Phase.lo]) (by omega))

theorem applyAll_inv {c : Ctx} (hc : c.ls + c.b.length ≤ c.le) :
    ∀ (evs : List Event) (φ φ' : Phase) (bl : Bld), Inv c φ bl → φ.run c.b.length evs = some φ' →
      Inv c φ' (bl.applyAll c evs)
  | [], φ, φ', bl, h, hr => by simp [Phase.run] at hr; subst hr; exact h
  | e :: es, φ, φ', bl, h, hr => by
    simp only [Phase.run] at hr
    cases hn : φ.next c.b.length e with
    | none => rw [hn] at hr; cases hr
    | some ψ =>
      rw [hn] at hr
      exact applyAll_inv hc es ψ φ' (bl.apply c e) (apply_inv hc h hn) hr

def PreInv (pos : Nat) (bl : Bld) : Prop :=
  StackOK pos bl.out bl.stack ∧ ∀ n ∈ bl.stack, NodeOK n pos ∧ n.stop = pos

theorem PreInv.inv {pos : Nat} {bl : Bld} (h : PreInv pos bl) (c : Ctx) (hls : c.ls = pos) (hle : pos ≤ c.le) :
    Inv c .pre bl := by
  subst hls
  refine ⟨h.1, ?_, fun n hn => (h.2 n hn).2⟩
  intro n hn
  obtain ⟨hk, hs⟩ := h.2 n hn
  refine ⟨?_, by omega, by omega⟩
  simpa [frontier, hs] using hk

theorem endLine_pre {c : Ctx} {φ : Phase} {bl : Bld} (h : Inv c φ bl) (hc : c.ls ≤ c.le) :
    PreInv c.le (bl.endLine c.le) := by
  obtain ⟨st, out⟩ := bl
  have hst := stack_mono h hc
  have hfl := frontier_le c φ hc
  have hf : ∀ n : Node, ({ n with stop := c.le } : Node).start = n.start ∧ ({ n with stop := c.le } : Node).lstart = n.lstart ∧
      ({ n with stop := c.le } : Node).children = n.children := fun n => ⟨rfl, rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · cases st with
    | nil => exact hst
    | cons n ns =>
      exact ⟨hst.1, Below.stop_map (fun n => { n with stop := c.le }) hf n ns hst.2⟩
  · intro m hm
    simp only [Bld.endLine, List.mem_map] at hm
    obtain ⟨n, hn, rfl⟩ := hm
    obtain ⟨⟨hl, hlt, hk⟩, h4, h5⟩ := h.nodes n hn
    refine ⟨⟨hl, by simp; omega, KindOK.fields (KindOK.mono hk (by omega)) rfl rfl rfl⟩, rfl⟩

theorem closeAll_fits : ∀ (pos : Nat) (bl : Bld), PreInv pos bl → Fits 0 pos bl.closeAll.out := by
  intro pos bl h
  induction bl using Bld.closeAll.induct with
  | case1 bl hb =>
    rw [Bld.closeAll]
    simp only [hb, dite_true]
    have := h.1
    rw [hb] at this
    exact this
  | case2 bl hb ih =>
    rw [Bld.closeAll]
    simp only [hb, dite_false]
    apply ih
    have hi := close_inv (h.inv ⟨pos, pos, []⟩ rfl (Nat.le_refl _))
    refine ⟨hi.stack, fun n hn => ?_⟩
    obtain ⟨hk, _, _⟩ := hi.nodes n hn
    have hs : n.stop = pos := hi.phase n hn
    exact ⟨by simpa [frontier, hs] using hk, hs⟩

theorem lineText_length (l : List Char) : (lineText l).length ≤ l.length := by
  fun_induction lineText l <;> simp_all

def LineShape : Prop := ∀ (st : State) (b : List Char), ∃ φ, Phase.pre.run b.length (advance st b).2 = some φ

theorem buildFrom_pre (hs : LineShape) : ∀ (lines : List (List Char)) (st : State) (bl : Bld) (pos : Nat),
    PreInv pos bl → PreInv (pos + (lines.map List.length).sum) (buildFrom st bl pos lines)
  | [], st, bl, pos, h => by simpa [buildFrom] using h
  | line :: rest, st, bl, pos, h => by
    simp only [buildFrom]
    obtain ⟨φ, hφ⟩ := hs st (lineText line)
    have hlt := lineText_length line
    have hc : pos + (lineText line).length ≤ pos + line.length := by omega
    have hi := applyAll_inv (c := ⟨pos, pos + line.length, lineText line⟩) hc _ _ _ bl
      (h.inv _ rfl (by simp)) hφ
    have hp := endLine_pre hi (by simp)
    have := buildFrom_pre hs rest (advance st (lineText line)).1 _ _ hp
    simp only [List.map_cons, List.sum_cons] at this ⊢
    rwa [Nat.add_assoc] at this

theorem build_fits_of_shape (hs : LineShape) (lines : List (List Char)) :
    Fits 0 (lines.map List.length).sum (build lines) := by
  have h0 : PreInv 0 ⟨[], []⟩ := ⟨.nil, fun _ h => by simp at h⟩
  have := buildFrom_pre hs lines State.init ⟨[], []⟩ 0 h0
  simp only [Nat.zero_add] at this
  exact closeAll_fits _ _ this

end AnthologyParse.Model
