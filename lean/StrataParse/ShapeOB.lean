import StrataParse.Shape

namespace StrataParse.Model

def LastQI (cs : List Container) : Prop := cs.getLast? = some .quote ∨ ∃ w e, cs.getLast? = some (.item w e)

theorem closeEvents_nil (l : Line) (h : l.unmatched = false) : l.closeEvents = [] := by
  simp [Line.closeEvents, h]

theorem closeUnmatched_self (l : Line) (h : l.unmatched = false) : l.closeUnmatched = l := by
  simp [Line.closeUnmatched, h]

theorem roomEvents_nil (l : Line) (h : l.unmatched = false) (hq : LastQI l.state.containers) (i : Option ListKind) :
    l.roomEvents i = [] := by
  unfold Line.roomEvents
  rw [closeEvents_nil l h, closeUnmatched_self l h]
  rcases hq with hq | ⟨w, e, hq⟩ <;> simp [hq]

theorem closeEvents_close (l : Line) : ∀ e ∈ l.closeEvents, e = .close := by
  intro e he
  unfold Line.closeEvents at he
  cases hu : l.unmatched
  · simp [hu] at he
  · simp only [hu, ite_true] at he
    rcases List.mem_append.mp he with h | h
    · split at h <;> simp_all
    · exact List.eq_of_mem_replicate h

theorem roomEvents_close (l : Line) (i : Option ListKind) : ∀ e ∈ l.roomEvents i, e = .close := by
  intro e he
  unfold Line.roomEvents at he
  rcases List.mem_append.mp he with h | h
  · exact closeEvents_close l e h
  · split at h
    · split at h <;> simp_all
    · simp at h

theorem run_closes (n : Nat) : ∀ (es : List Event), (∀ e ∈ es, e = .close) → ∀ rest,
    Phase.pre.run n (es ++ rest) = Phase.pre.run n rest
  | [], _, _ => rfl
  | e :: es, h, rest => by
    have := h e List.mem_cons_self
    subst this
    simp only [List.cons_append, Phase.run, Phase.next, Option.bind_some]
    exact run_closes n es (fun x hx => h x (List.mem_cons_of_mem _ hx)) rest

theorem makeRoom_unmatched (cap : Nat) (l : Line) (i : Option ListKind) : (l.makeRoom cap i).1.unmatched = false := by
  unfold Line.makeRoom Line.closeUnmatched
  split <;> simp_all

def Mode (l : Line) (pt o : Bool) (φ : Phase) : Prop :=
  (o = false ∧ φ = .pre) ∨ (o = true ∧ l.unmatched = false ∧ LastQI l.state.containers ∧ pt = false ∧ ∃ q, φ = .opened q)

theorem Mode.skip {l : Line} {pt o : Bool} {φ : Phase} (h : Mode l pt o φ) (n : Nat) (es rest : List Event)
    (he : (∀ e ∈ es, e = .close) ∧ (l.unmatched = false → LastQI l.state.containers → es = [])) :
    φ.run n (es ++ rest) = φ.run n rest := by
  rcases h with ⟨_, rfl⟩ | ⟨_, hu, hq, _, _⟩
  · exact run_closes n es he.1 rest
  · rw [he.2 hu hq]; rfl

theorem Mode.not_sealed {l : Line} {pt o : Bool} {φ : Phase} (h : Mode l pt o φ) : φ ≠ .sealed := by
  rcases h with ⟨_, rfl⟩ | ⟨_, _, _, _, q, rfl⟩ <;> simp

theorem next_open (n p : Nat) (φ : Phase) (hs : φ ≠ .sealed) (h1 : φ.lo ≤ p) (h2 : p < n) (o : Bool) (a b' : Nat)
    (fi : Option (Nat × Nat)) (lv : Nat) :
    φ.next n (.quote p) = some (.opened p) ∧ φ.next n (.list p o) = some (.opened p) ∧
    φ.next n (.item p a b') = some (.opened p) ∧ φ.next n (.para p a) = some (.opened p) ∧
    φ.next n (.fence p fi) = some (.opened p) ∧ φ.next n (.indented p a) = some (.opened p) ∧
    φ.next n (.math p) = some (.opened p) ∧ φ.next n (.html p) = some (.opened p) ∧
    φ.next n (.limit p) = some (.opened p) ∧ φ.next n (.atx p lv a b') = some .sealed ∧
    φ.next n (.rule p) = some .sealed := by
  cases φ <;> simp_all [Phase.next, Phase.openAt, Phase.lo]

theorem next_term (n : Nat) (φ : Phase) (hs : φ ≠ .sealed) (a b' : Nat) :
    φ.next n .htmlEnd = some .sealed ∧ φ.next n (.mathEnd a) = some .sealed ∧
    φ.next n (.mathLine a b') = some φ ∧ φ.next n .fenceEnd = some .sealed := by
  cases φ <;> simp_all [Phase.next]

theorem Mode.skip_room {l : Line} {pt o : Bool} {φ : Phase} (h : Mode l pt o φ) (n : Nat) (i : Option ListKind)
    (rest : List Event) : φ.run n (l.roomEvents i ++ rest) = φ.run n rest :=
  h.skip n _ rest ⟨roomEvents_close l i, fun hu hq => roomEvents_nil l hu hq i⟩

theorem Mode.skip_close {l : Line} {pt o : Bool} {φ : Phase} (h : Mode l pt o φ) (n : Nat) (rest : List Event) :
    φ.run n (l.closeEvents ++ rest) = φ.run n rest :=
  h.skip n _ rest ⟨closeEvents_close l, fun hu _ => closeEvents_nil l hu⟩

theorem Mode.skip_cu {l : Line} {pt o : Bool} {φ : Phase} (h : Mode l pt o φ) (n : Nat) (i : Option ListKind)
    (rest : List Event) : φ.run n (l.closeUnmatched.roomEvents i ++ rest) = φ.run n rest :=
  h.skip n _ rest ⟨roomEvents_close _ i, fun hu hq => by rw [closeUnmatched_self l hu]; exact roomEvents_nil l hu hq i⟩

def openPos : Event → Option Nat
  | .quote p => some p
  | .list p _ => some p
  | .item p _ _ => some p
  | .para p _ => some p
  | .fence p _ => some p
  | .indented p _ => some p
  | .math p => some p
  | .html p => some p
  | .limit p => some p
  | _ => none

theorem run_open1 {φ : Phase} {n p : Nat} (hs : φ ≠ .sealed) (e : Event) (he : openPos e = some p)
    (h1 : φ.lo ≤ p) (h2 : p < n) (rest : List Event) : φ.run n (e :: rest) = (Phase.opened p).run n rest := by
  cases e <;> simp only [openPos, reduceCtorEq, Option.some.injEq] at he <;> subst he <;>
    cases φ <;> simp_all [Phase.run, Phase.next, Phase.openAt, Phase.lo]

def sealPos : Event → Option Nat
  | .atx p _ _ _ => some p
  | .rule p => some p
  | _ => none

theorem run_seal1 {φ : Phase} {n p : Nat} (hs : φ ≠ .sealed) (e : Event) (he : sealPos e = some p)
    (h1 : φ.lo ≤ p) (h2 : p < n) (rest : List Event) : φ.run n (e :: rest) = Phase.sealed.run n rest := by
  cases e <;> simp only [sealPos, reduceCtorEq, Option.some.injEq] at he <;> subst he <;>
    cases φ <;> simp_all [Phase.run, Phase.next, Phase.openAt, Phase.lo]

theorem blank_facts (b : List Char) (c : Cur) (h : (nonspace b c).1 = b.length) :
    atx b (nonspace b c).1 = none ∧ openFence b (nonspace b c).1 = none ∧ mathOpen b (nonspace b c).1 = none ∧
      (∀ x, htmlStartAt b (nonspace b c).1 x = none) ∧ isThematic (b.drop (nonspace b c).1) = false ∧
      (b.drop (nonspace b c).1).head? = none ∧ (∀ i, listMarker b c i = none) := by
  rw [h]
  refine ⟨by simp [atx, runOf], by simp [openFence], by simp [mathOpen, runOf], fun x => by simp [htmlStartAt],
    by simp [isThematic], by simp, fun i => ?_⟩
  unfold listMarker
  rw [h]
  simp [markerKind]

theorem Mode.pre_of_o {l : Line} {pt o : Bool} {φ : Phase} (h : Mode l pt o φ) (ho : o = false) : φ = .pre := by
  rcases h with ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · simp_all

theorem Mode.pre_of_pt {l : Line} {pt o : Bool} {φ : Phase} (h : Mode l pt o φ) (hp : pt = true) : φ = .pre := by
  rcases h with ⟨_, h⟩ | ⟨_, _, _, h, _⟩
  · exact h
  · simp_all

theorem inner_mode (l : Line) (cap : Nat) (i : Option ListKind) (x : Container) (q : Nat) (pre : Line → Line)
    (hpre : ∀ l', (pre l').unmatched = l'.unmatched) (hx : x = .quote ∨ ∃ w e, x = .item w e) :
    Mode ((pre (l.makeRoom cap i).1).push x) false true (.opened q) := by
  refine Or.inr ⟨rfl, ?_, ?_, rfl, q, rfl⟩
  · simp only [Line.push, hpre]; exact makeRoom_unmatched cap l i
  · unfold LastQI
    rcases hx with rfl | ⟨w, e, rfl⟩
    · left; simp [Line.push]
    · right; exact ⟨w, e, by simp [Line.push]⟩

theorem run_nil_ex (φ : Phase) (n : Nat) : ∃ ψ, φ.run n [] = some ψ := ⟨φ, rfl⟩

theorem ob_shape (cap : Nat) (b : List Char) (c : Cur) (l : Line) (lc ml pt o : Bool) (φ : Phase)
    (hpt : PT b c) (hlo : φ.lo ≤ c.pos) (hm : Mode l pt o φ) :
    ∃ ψ, φ.run b.length (openBlocks cap b lc l c ml pt o).2 = some ψ := by
  have hs := hm.not_sealed
  have hge := nonspace_ge b c
  have hle := nonspace_le b c hpt.2
  have hclose : ∃ ψ, φ.run b.length l.closeEvents = some ψ := by
    rw [← List.append_nil l.closeEvents, hm.skip_close]; exact run_nil_ex _ _
  rw [openBlocks]
  simp only
  by_cases hb : (nonspace b c).1 = b.length
  · obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := blank_facts b c hb
    have hbl : ((nonspace b c).1 == b.length) = true := by simp [hb]
    have hd : b.drop (nonspace b c).1 = [] := by simp [hb]
    simp only [hbl, f1, f2, f3, f4, hd, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
      ite_true, isSetext]
    split
    · exact hclose
    · split
      · rename_i hmk; simp at hmk
      · simp only [isThematic, Bool.false_and, Bool.false_eq_true, ite_false]
        split
        · rename_i m hmk; rw [f7] at hmk; cases hmk
        · exact hclose
  · have hlt : (nonspace b c).1 < b.length := by omega
    have hbl : ((nonspace b c).1 == b.length) = false := by simp; omega
    have hat : φ.lo ≤ (nonspace b c).1 := by omega
    simp only [hbl, Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false, List.append_assoc]
    have hfin : ∃ ψ, φ.run b.length (if (!o && lc) = true then
        ((l.setLeaf (l.state.leaf.feed (List.drop (nonspace b c).fst b))).state,
          [Event.paraLine (nonspace b c).fst b.length])
      else if pt = true then
        ((l.setLeaf (l.state.leaf.feed (List.drop (nonspace b c).fst b))).state,
          [Event.paraLine (nonspace b c).fst b.length])
      else if (!(Line.makeRoom cap l.closeUnmatched none).snd) = true then
        (((Line.makeRoom cap l.closeUnmatched none).fst.setLeaf Leaf.limit).state,
          l.closeEvents ++ (l.closeUnmatched.roomEvents none ++ [Event.limit (nonspace b c).fst]))
      else
        (((Line.makeRoom cap l.closeUnmatched none).fst.setLeaf
          (Leaf.para (Defs.start.feed (List.drop (nonspace b c).fst b)))).state,
          l.closeEvents ++ (l.closeUnmatched.roomEvents none ++ [Event.para (nonspace b c).fst b.length]))).2 =
        some ψ := by
      split
      · rename_i h
        have : o = false := by simp at h; exact h.1
        rw [hm.pre_of_o this]
        exact ⟨.sealed, by simp [Phase.run, Phase.next, hlt]⟩
      · split
        · rename_i h
          rw [hm.pre_of_pt h]
          exact ⟨.sealed, by simp [Phase.run, Phase.next, hlt]⟩
        · split
          · simp only [hm.skip_close, hm.skip_cu]
            rw [run_open1 hs _ rfl hat hlt]; exact run_nil_ex _ _
          · simp only [hm.skip_close, hm.skip_cu]
            rw [run_open1 hs _ rfl hat hlt]; exact run_nil_ex _ _
    have hroom : ∀ (i : Option ListKind) (rest : List Event) (ψ : Phase),
        φ.run b.length rest = some ψ → ∃ ψ, φ.run b.length (l.roomEvents i ++ rest) = some ψ := by
      intro i rest ψ h; rw [hm.skip_room]; exact ⟨ψ, h⟩
    have hlim : ∀ i, ∃ ψ, φ.run b.length (l.roomEvents i ++ [Event.limit (nonspace b c).fst]) = some ψ := by
      intro i; rw [hm.skip_room, run_open1 hs _ rfl hat hlt]; exact run_nil_ex _ _
    split
    · rename_i hind
      split
      · split
        · exact hlim none
        · have h4 := advCols_start_le b 4 c hpt hind
          have hg := advCols_ge b 4 c
          rw [hm.skip_room, run_open1 hs _ rfl (by unfold Cur.start; split <;> omega) (by omega)]
          exact run_nil_ex _ _
      · exact hfin
    · split
      · rename_i hq
        have ⟨hqp, hqg⟩ := pt_quoteCursor b c hq
        split
        · exact hlim none
        · rw [hm.skip_room, List.singleton_append, run_open1 hs _ rfl hat hlt]
          exact ob_shape cap b (quoteCursor b c) _ lc false false true (.opened (nonspace b c).1) hqp
            (by simp [Phase.lo]; omega) (inner_mode l cap none .quote _ id (fun _ => rfl) (Or.inl rfl))
      · split
        · split
          · exact hlim none
          · rw [hm.skip_room, run_seal1 hs _ rfl hat hlt]; exact run_nil_ex _ _
        · split
          · split
            · exact hlim none
            · rw [hm.skip_room, run_open1 hs _ rfl hat hlt]; exact run_nil_ex _ _
          · split
            · split
              · exact hlim none
              · rw [hm.skip_room, run_open1 hs _ rfl hat hlt]
                exact ⟨.sealed, by simp [Phase.run, Phase.next]⟩
            · split
              · exact hlim none
              · rw [hm.skip_room, run_open1 hs _ rfl hat hlt]
                exact ⟨.opened (nonspace b c).1, by simp [Phase.run, Phase.next]⟩
            · split
              · split
                · exact hlim none
                · split
                  · rw [hm.skip_room, run_open1 hs _ rfl hat hlt]
                    exact ⟨.sealed, by simp [Phase.run, Phase.next]⟩
                  · rw [hm.skip_room, run_open1 hs _ rfl hat hlt]; exact run_nil_ex _ _
              · split
                · rename_i h
                  have : pt = true := by simp at h; exact h.1.1
                  rw [hm.pre_of_pt this]
                  exact ⟨.sealed, by simp [Phase.run, Phase.next]⟩
                · split
                  · split
                    · exact hlim none
                    · rw [hm.skip_room, run_seal1 hs _ rfl hat hlt]; exact run_nil_ex _ _
                  · split
                    · rename_i m hmk
                      obtain ⟨_, hmc, hmp⟩ := listMarker_facts b c pt m hmk hpt
                      split
                      · exact hlim _
                      · have hcont : ∀ (l'' : Line), ∃ ψ, (Phase.opened c.pos).run b.length
                            ((openBlocks cap b lc (l''.push (.item m.width true)) m.cur false false true).2) = some ψ ∨
                            l''.unmatched ≠ false := by
                          intro l''
                          by_cases hu : l''.unmatched = false
                          · obtain ⟨ψ, hψ⟩ := ob_shape cap b m.cur (l''.push (.item m.width true)) lc false false true
                              (.opened c.pos) hmc (by simp [Phase.lo]; omega)
                              (Or.inr ⟨rfl, by simpa [Line.push] using hu, Or.inr ⟨m.width, true, by simp [Line.push]⟩, rfl, _, rfl⟩)
                            exact ⟨ψ, Or.inl hψ⟩
                          · exact ⟨.pre, Or.inr hu⟩
                        have hu0 := makeRoom_unmatched cap l (some m.kind)
                        split
                        · rename_i hf
                          split
                          · simp only [hm.skip_room, List.singleton_append]
                            rw [run_open1 hs _ rfl hlo (by omega), run_open1 (by simp) _ rfl (by simp [Phase.lo]; omega) hlt]
                            exact run_nil_ex _ _
                          · simp only [hm.skip_room, List.singleton_append]
                            rw [run_open1 hs _ rfl hlo (by omega), run_open1 (by simp) _ rfl (by simp [Phase.lo]) (by omega)]
                            obtain ⟨ψ, hψ | hψ⟩ := hcont ((Line.makeRoom cap l (some m.kind)).1.push (.list m.kind))
                            · exact ⟨ψ, hψ⟩
                            · exact absurd (by simpa [Line.push] using hu0) hψ
                        · rename_i hf
                          split
                          · rename_i hc
                            simp only [Bool.not_eq_true] at hf
                            simp only [hf, Bool.false_and, Bool.false_eq_true] at hc
                          · simp only [hm.skip_room, List.nil_append, List.singleton_append]
                            rw [run_open1 hs _ rfl hlo (by omega)]
                            obtain ⟨ψ, hψ | hψ⟩ := hcont (Line.makeRoom cap l (some m.kind)).1
                            · exact ⟨ψ, hψ⟩
                            · exact absurd hu0 hψ
                    · exact hfin
termination_by b.length - c.pos
decreasing_by
  all_goals omega

theorem leaf_shape (b : List Char) (st : State) (c : Cur) :
    (∃ φ, Phase.pre.run b.length (leafEvents b st c) = some φ) ∧
      (∀ st', leafStep b st c = .inr st' → Phase.pre.run b.length (leafEvents b st c) = some .pre) := by
  unfold leafEvents leafStep
  cases st.leaf <;> simp only <;> (repeat' split) <;> simp_all [Phase.run, Phase.next]

theorem line_shape : LineShape := by
  intro st b
  unfold advance advanceWith
  have hpt : PT b (matchContainers b st.containers ⟨0, 0, false⟩ 0).1 :=
    pt_matchContainers b _ _ _ ⟨fun h => by simp at h, Nat.zero_le _⟩
  generalize matchContainers b st.containers ⟨0, 0, false⟩ 0 = r at hpt
  obtain ⟨c, matched⟩ := r
  simp only
  have hob := fun (l : Line) (lc ml pt : Bool) =>
    ob_shape maxNesting b c l lc ml pt false .pre hpt (Nat.zero_le _) (Or.inl ⟨rfl, rfl⟩)
  by_cases hall : (matched == st.containers.length) = true
  · obtain ⟨⟨φ, hφ⟩, hinr⟩ := leaf_shape b st c
    simp only [hall, ite_true]
    split
    · exact ⟨φ, hφ⟩
    · exact ⟨φ, hφ⟩
    · rename_i st' h
      rw [Phase.run_append, hinr st' h]
      exact hob _ _ _ _
  · simp only [hall, Bool.false_eq_true, ite_false]
    exact hob _ _ _ _

theorem build_fits (lines : List (List Char)) : Fits 0 (lines.map List.length).sum (build lines) :=
  build_fits_of_shape line_shape lines

end StrataParse.Model
