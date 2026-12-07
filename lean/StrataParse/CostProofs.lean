import StrataParse.Cost
import StrataParse.FlatBuild
import StrataParse.BldCorr

namespace StrataParse.Model

section FastMatch

def blankStopsFrom (m : Nat) : List Container → List Nat
  | [] => []
  | c :: cs => if isBlankStop c then m :: blankStopsFrom (m + 1) cs else blankStopsFrom (m + 1) cs

private theorem blankStopsOf_eq_from (cs : List Container) :
    blankStopsOf cs = blankStopsFrom 0 cs := by
  unfold blankStopsOf
  have hgo : ∀ (cs : List Container) (m : Nat),
      ((List.range cs.length).map (· + m)).filter (fun i => match cs[i - m]? with
        | some c => isBlankStop c
        | none => false) = blankStopsFrom m cs := by
    intro cs
    induction cs with
    | nil => intro m; rfl
    | cons c cs ih =>
      intro m
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.filter_cons]
      simp only [Nat.zero_add, Nat.sub_self, List.getElem?_cons_zero]
      have hrest : ((List.range cs.length).map ((· + m) ∘ Nat.succ)).filter
          (fun i => match (c :: cs)[i - m]? with | some x => isBlankStop x | none => false) =
          blankStopsFrom (m + 1) cs := by
        rw [← ih (m + 1)]
        have hmap : (List.range cs.length).map ((· + m) ∘ Nat.succ) = (List.range cs.length).map (· + (m + 1)) := by
          apply List.map_congr_left
          intro x _; simp only [Function.comp]; omega
        rw [hmap]
        apply List.filter_congr
        intro x hx
        simp only [List.mem_map, List.mem_range] at hx
        obtain ⟨k, _, rfl⟩ := hx
        have hsub : k + (m + 1) - m = (k + (m + 1) - (m + 1)) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ]
      cases hx : isBlankStop c <;> simp [blankStopsFrom, hx, hrest]
  have h0 := hgo cs 0
  have hmap : (List.range cs.length).map (· + 0) = List.range cs.length := by simp
  rw [hmap] at h0
  rw [← h0]
  apply List.filter_congr
  intro x _
  simp
  rfl

private theorem matchContainers_at_end (b : List Char) :
    ∀ (cs : List Container) (c : Cur) (m : Nat),
      c.pos = b.length → c.part = false →
      let r := matchContainers b cs c m
      r.1 = c ∧ r.2 = match blankStopsFrom m cs with
        | k :: _ => k
        | [] => m + cs.length
  | [], c, m, _, _ => by simp [matchContainers, blankStopsFrom]
  | x :: rest, c, m, hpos, hpart => by
    have hns : nonspace b c = (b.length, c.col) := by
      unfold nonspace
      rw [hpos, List.drop_length]
      rfl
    have hind : indentOf b c = 0 := by simp [indentOf, hns]
    have hbl : blankAt b c = true := by simp [blankAt, hns]
    have hto : toNonspace b c = c := by
      cases c; simp only at hpos hpart; subst hpos hpart; simp [toNonspace, hns]
    cases x with
    | quote =>
      have hget : b[(nonspace b c).1]? = none := by rw [hns]; simp
      simp [matchContainers, hget, blankStopsFrom, isBlankStop]
    | list _ =>
      have ih := matchContainers_at_end b rest c (m + 1) hpos hpart
      simp only [matchContainers, blankStopsFrom, isBlankStop, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      refine ⟨ih.1, ?_⟩
      rw [ih.2]
      cases blankStopsFrom (m + 1) rest <;> simp; omega
    | item w e =>
      cases e with
      | true =>
        simp [matchContainers, hbl, blankStopsFrom, isBlankStop]
      | false =>
        have ih := matchContainers_at_end b rest c (m + 1) hpos hpart
        simp only [matchContainers, hbl, hind, hto, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Bool.not_false, Bool.and_self, blankStopsFrom, isBlankStop, List.length_cons]
        by_cases hw : w ≤ 0
        · have hw0 : w = 0 := by omega
          subst hw0
          simp only [Nat.le_refl, ↓reduceIte, advCols]
          refine ⟨ih.1, ?_⟩
          rw [ih.2]
          cases blankStopsFrom (m + 1) rest <;> simp; omega
        · simp only [hw, ↓reduceIte]
          refine ⟨ih.1, ?_⟩
          rw [ih.2]
          cases blankStopsFrom (m + 1) rest <;> simp; omega

private def tailStops (m : Nat) : List Nat → List Nat
  | k :: ks => if k == m then ks else k :: ks
  | [] => []

private theorem tail_blankStopsFrom (m : Nat) (x : Container) (rest : List Container) :
    tailStops m (blankStopsFrom m (x :: rest)) = blankStopsFrom (m + 1) rest := by
  unfold tailStops
  conv => lhs; unfold blankStopsFrom
  cases hx : isBlankStop x with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hgt : ∀ (cs : List Container) (n : Nat), ∀ k ∈ blankStopsFrom n cs, n ≤ k := by
      intro cs
      induction cs with
      | nil => intro n k hk; simp [blankStopsFrom] at hk
      | cons y ys ih =>
        intro n k hk
        unfold blankStopsFrom at hk
        split at hk
        · rcases List.mem_cons.mp hk with rfl | hk'
          · exact Nat.le_refl _
          · exact Nat.le_trans (Nat.le_succ _) (ih (n + 1) k hk')
        · exact Nat.le_trans (Nat.le_succ _) (ih (n + 1) k hk)
    cases hrest : blankStopsFrom (m + 1) rest with
    | nil => rfl
    | cons k ks =>
      have hk := hgt rest (m + 1) k (by rw [hrest]; exact List.mem_cons_self)
      have hne_k : (k == m) = false := by simp; omega
      simp [hne_k]

private theorem match_stops_eq (m : Nat) (x : Container) (rest : List Container) :
    ∀ (stops : List Nat), stops = blankStopsFrom m (x :: rest) →
      (match stops with | k :: ks => if k == m then ks else stops | [] => []) = blankStopsFrom (m + 1) rest := by
  intro stops h
  subst h
  have ht := tail_blankStopsFrom m x rest
  cases hs : blankStopsFrom m (x :: rest) with
  | nil => simpa [tailStops, hs] using ht
  | cons k ks => simpa [tailStops, hs] using ht

private theorem fastMatchGo_eq (b : List Char) :
    ∀ (cs : List Container) (stops : List Nat) (c : Cur) (m : Nat),
      stops = blankStopsFrom m cs → CurOK b c →
      let r1 := fastMatchGo b cs stops c m
      let r2 := matchContainers b cs c m
      r1.1 = r2.1 ∧ r1.2.1 = r2.2
  | [], _, c, m, _, _ => ⟨rfl, rfl⟩
  | x :: rest, stops, c, m, hstops, hc => by
    by_cases hend : c.pos = b.length
    · have hpart : c.part = false := by
        cases hp : c.part with
        | false => rfl
        | true =>
          have h1 := hc.1
          simp only [Cur.start, hp, ↓reduceIte] at h1
          omega
      have hm := matchContainers_at_end b (x :: rest) c m hend hpart
      unfold fastMatchGo
      simp only [hend, beq_self_eq_true, ↓reduceIte, hstops]
      cases hst : blankStopsFrom m (x :: rest) <;> simp [hm.1, hm.2, hst]
    · have hne : (c.pos == b.length) = false := by simp [hend]
      have hst'' := match_stops_eq m x rest stops hstops
      cases x with
      | quote =>
        unfold fastMatchGo matchContainers
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i hcond
          have hgt : b[(nonspace b c).1]? = some '>' := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
            exact hcond.2
          have hlt : (nonspace b c).1 < b.length := (List.getElem?_eq_some_iff.mp hgt).1
          have hc1 : CurOK b (advBytes (toNonspace b c) 1) :=
            ⟨by simp [Cur.start, advBytes, toNonspace]; omega, fun hp => by simp [advBytes] at hp⟩
          have hc2 : CurOK b (if peekSpace b (advBytes (toNonspace b c) 1) then
              advCols b 1 (advBytes (toNonspace b c) 1) else advBytes (toNonspace b c) 1) := by
            split
            · exact curOK_advCols b 1 _ hc1
            · exact hc1
          exact fastMatchGo_eq b rest _ _ (m + 1) hst'' hc2
        · exact ⟨rfl, rfl⟩
      | list _ =>
        unfold fastMatchGo matchContainers
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact fastMatchGo_eq b rest _ c (m + 1) hst'' hc
      | item w e =>
        unfold fastMatchGo matchContainers
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        split
        · exact ⟨rfl, rfl⟩
        · split
          · exact fastMatchGo_eq b rest _ (advCols b w c) (m + 1) hst'' (curOK_advCols b w c hc)
          · split
            · exact fastMatchGo_eq b rest _ (toNonspace b c) (m + 1) hst'' (curOK_toNonspace hc.pos_le)
            · exact ⟨rfl, rfl⟩

theorem fastMatch_eq_match_proof (b : List Char) (fs : FastState) (hok : BlankStopsOk fs) :
    let r1 := fastMatchContainers b fs
    let r2 := matchContainers b fs.st.containers ⟨0, 0, false⟩ 0
    r1.1 = r2.1 ∧ r1.2.1 = r2.2 := by
  unfold fastMatchContainers
  exact fastMatchGo_eq b fs.st.containers fs.blankStops ⟨0, 0, false⟩ 0
    (by rw [hok, blankStopsOf_eq_from]) ⟨Nat.zero_le _, fun h => by simp at h⟩

end FastMatch

section BuildFast

def FastBld.flush (bl : FastBld) : Bld :=
  ⟨bl.stack.map fun n => { n with stop := max n.stop bl.prevEnd }, bl.out⟩

def FastBldOK (hi : Nat) (bl : FastBld) : Prop :=
  bl.prevEnd ≤ hi ∧ ∀ n ∈ bl.stack, n.stop ≤ hi

private theorem flush_attach (t : Tree) (ls : Nat) (bl : FastBld) :
    (bl.attach t ls).flush = bl.flush.attach t ls := by
  cases bl with
  | mk st out pe =>
    cases st <;> simp [FastBld.attach, FastBld.flush, Bld.attach]

private theorem flush_mapTop (f : Node → Node)
    (hf : ∀ n pe, ({ f n with stop := max (f n).stop pe } : Node) = f { n with stop := max n.stop pe })
    (bl : FastBld) :
    (bl.mapTop f).flush = bl.flush.mapTop f := by
  cases bl with
  | mk st out pe =>
    cases st with
    | nil => rfl
    | cons n ns => simp [FastBld.mapTop, FastBld.flush, Bld.mapTop, hf]

private theorem flush_defsBlock (n : Node) (lines : List PLine) (d : Nat) (bl : FastBld) :
    (bl.defsBlock n lines d).flush = bl.flush.defsBlock n lines d := by
  cases bl with
  | mk st out pe =>
    unfold FastBld.defsBlock Bld.defsBlock FastBld.flush
    cases st with
    | nil =>
      cases lines[d - 1]? with
      | none => rfl
      | some last =>
        simp only
        split
        · simp [FastBld.attach, Bld.attach]
        · rfl
    | cons m ms =>
      cases lines[d - 1]? with
      | none => rfl
      | some last =>
        simp only [List.map_cons]
        split
        · simp only [FastBld.mapTop, Bld.mapTop, List.map_cons, Bld.mk.injEq, List.cons.injEq, and_true]
          cases m with
          | mk mk _ _ _ _ => cases mk <;> simp [bumpItem]
        · rfl

private theorem flush_paraBlock (le : Nat) (s : Option Nat) (lines : List PLine) (bl : FastBld) :
    (bl.paraBlock le s lines).flush = bl.flush.paraBlock le s lines := by
  unfold FastBld.paraBlock Bld.paraBlock
  cases lines with
  | nil => rfl
  | cons first rest => exact flush_attach _ _ bl

private theorem flush_paragraph (le : Nat) (n : Node) (lines : List PLine) (s : Option Nat) (bl : FastBld) :
    (bl.paragraph le n lines s).flush = bl.flush.paragraph le n lines s := by
  unfold FastBld.paragraph Bld.paragraph
  dsimp only
  rw [flush_paraBlock, flush_defsBlock]

private theorem flush_closeTop (bl : FastBld) : bl.closeTop.flush = bl.flush.closeTop := by
  cases bl with
  | mk st out pe =>
    cases st with
    | nil => rfl
    | cons n ns =>
      unfold FastBld.closeTop Bld.closeTop FastBld.flush
      simp only [List.map_cons]
      cases hk : n.kind with
      | para lines =>
        have h := flush_paragraph 0 n lines none ⟨ns, out, pe⟩
        simpa [FastBld.flush, Bld.paragraph, Bld.defsBlock, Bld.paraBlock] using h
      | _ => exact flush_attach _ _ ⟨ns, out, pe⟩

private theorem flush_closeAll (bl : FastBld) : bl.closeAll.flush = bl.flush.closeAll := by
  induction bl using FastBld.closeAll.induct with
  | case1 bl hb =>
    rw [FastBld.closeAll, Bld.closeAll]
    have hb' : bl.flush.stack = [] := by simp [FastBld.flush, hb]
    simp [hb, hb']
  | case2 bl hb ih =>
    rw [FastBld.closeAll, Bld.closeAll]
    have hb' : bl.flush.stack ≠ [] := by simp [FastBld.flush, hb]
    simp only [hb, hb', dite_false]
    rw [← flush_closeTop]
    exact ih

private theorem fastBldOK_attach {hi : Nat} {bl : FastBld} (h : FastBldOK hi bl) (t : Tree) (ls : Nat) :
    FastBldOK hi (bl.attach t ls) := by
  cases bl with
  | mk st out pe =>
    cases st with
    | nil => exact h
    | cons n ns =>
      refine ⟨h.1, fun m hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact h.2 n List.mem_cons_self
      · exact h.2 m (List.mem_cons_of_mem _ hm')

private theorem fastBldOK_mapTop {hi : Nat} {bl : FastBld} (h : FastBldOK hi bl) (f : Node → Node)
    (hf : ∀ n, (f n).stop ≤ max n.stop hi) : FastBldOK hi (bl.mapTop f) := by
  cases bl with
  | mk st out pe =>
    cases st with
    | nil => exact h
    | cons n ns =>
      refine ⟨h.1, fun m hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm'
      · have := h.2 n List.mem_cons_self; have := hf n; omega
      · exact h.2 m (List.mem_cons_of_mem _ hm')

private theorem fastBldOK_defsBlock {hi : Nat} {bl : FastBld} (h : FastBldOK hi bl) (n : Node) (lines : List PLine) (d : Nat) :
    FastBldOK hi (bl.defsBlock n lines d) := by
  cases bl with
  | mk st out pe =>
    unfold FastBld.defsBlock
    cases st with
    | nil =>
      cases lines[d - 1]? with
      | none => exact h
      | some last =>
        simp only
        split
        · exact fastBldOK_attach h _ _
        · exact h
    | cons m ms =>
      cases lines[d - 1]? with
      | none => exact h
      | some last =>
        simp only
        split
        · exact fastBldOK_mapTop h (bumpItem _) (fun x => by cases x with | mk xk _ _ _ _ => cases xk <;> simp [bumpItem, Nat.le_max_left])
        · exact h

private theorem fastBldOK_paraBlock {hi : Nat} {bl : FastBld} (h : FastBldOK hi bl) (le : Nat) (s : Option Nat) (lines : List PLine) :
    FastBldOK hi (bl.paraBlock le s lines) := by
  unfold FastBld.paraBlock
  cases lines with
  | nil => exact h
  | cons _ _ => exact fastBldOK_attach h _ _

private theorem fastBldOK_closeTop {hi : Nat} {bl : FastBld} (h : FastBldOK hi bl) :
    FastBldOK hi bl.closeTop := by
  cases bl with
  | mk st out pe =>
    cases st with
    | nil => exact h
    | cons n ns =>
      have hrest : FastBldOK hi ⟨ns, out, pe⟩ := ⟨h.1, fun m hm => h.2 m (List.mem_cons_of_mem _ hm)⟩
      unfold FastBld.closeTop
      simp only
      cases n.kind with
      | para lines => exact fastBldOK_paraBlock (fastBldOK_defsBlock hrest _ _ _) _ _ _
      | _ => exact fastBldOK_attach hrest _ _

private theorem fastBldOK_push {hi : Nat} {bl : FastBld} (h : FastBldOK hi bl) (c : Ctx) (k : Kind) (p : Nat)
    (hle : c.le ≤ hi) : FastBldOK hi (bl.push c k p) := by
  refine ⟨h.1, fun m hm => ?_⟩
  rcases List.mem_cons.mp hm with rfl | hm'
  · exact hle
  · exact h.2 m hm'

private theorem flush_apply (c : Ctx) (bl : FastBld) (e : Event) (h : FastBldOK c.le bl) :
    (bl.apply c e).flush = bl.flush.apply c e ∧ FastBldOK c.le (bl.apply c e) := by
  have hpe : bl.prevEnd ≤ c.le := h.1
  cases e with
  | close => exact ⟨flush_closeTop bl, fastBldOK_closeTop h⟩
  | quote p =>
    refine ⟨?_, fastBldOK_push h c .quote p (Nat.le_refl _)⟩
    simp [FastBld.apply, FastBld.push, FastBld.flush, Bld.apply, Bld.push, Nat.max_eq_left hpe]
  | list p o =>
    refine ⟨?_, fastBldOK_push h c (.list o) p (Nat.le_refl _)⟩
    simp [FastBld.apply, FastBld.push, FastBld.flush, Bld.apply, Bld.push, Nat.max_eq_left hpe]
  | item p _ _ =>
    refine ⟨?_, fastBldOK_push h c (.item c.le) p (Nat.le_refl _)⟩
    simp [FastBld.apply, FastBld.push, FastBld.flush, Bld.apply, Bld.push, Nat.max_eq_left hpe]
  | para p q =>
    refine ⟨?_, fastBldOK_push h c _ p (Nat.le_refl _)⟩
    simp [FastBld.apply, FastBld.push, FastBld.flush, Bld.apply, Bld.push, Nat.max_eq_left hpe]
  | paraLine p q =>
    refine ⟨flush_mapTop _ (fun n pe => by cases n with | mk nk _ _ _ _ => cases nk <;> simp [addLine]) bl,
      fastBldOK_mapTop h _ (fun n => by cases n with | mk nk _ _ _ _ => cases nk <;> simp [addLine, Nat.le_max_left])⟩
  | setext lv =>
    cases bl with
    | mk st out pe =>
      cases st with
      | nil => exact ⟨rfl, h⟩
      | cons n ns =>
        have hrest : FastBldOK c.le ⟨ns, out, pe⟩ := ⟨h.1, fun m hm => h.2 m (List.mem_cons_of_mem _ hm)⟩
        unfold FastBld.apply FastBld.setext Bld.apply Bld.setext FastBld.flush
        simp only [List.map_cons]
        cases hk : n.kind with
        | para lines =>
          refine ⟨?_, fastBldOK_paraBlock (fastBldOK_defsBlock hrest _ _ _) _ _ _⟩
          have hp := flush_paragraph c.le n lines (some lv) ⟨ns, out, pe⟩
          simpa [FastBld.flush, Bld.paragraph, Bld.defsBlock, Bld.paraBlock] using hp
        | _ => exact ⟨rfl, hrest⟩
  | atx p lv _ _ => exact ⟨flush_attach _ _ bl, fastBldOK_attach h _ _⟩
  | rule p => exact ⟨flush_attach _ _ bl, fastBldOK_attach h _ _⟩
  | fence p _ =>
    refine ⟨?_, fastBldOK_push h c (.fence []) p (Nat.le_refl _)⟩
    simp [FastBld.apply, FastBld.push, FastBld.flush, Bld.apply, Bld.push, Nat.max_eq_left hpe]
  | code p q lo _ =>
    refine ⟨flush_mapTop _ (fun n pe => by
        cases n with
        | mk nk _ _ _ _ =>
          cases nk with
          | indented _ _ _ => by_cases hsp : ((c.b.drop p).take (q - p)).all isSpace = true <;> simp [hsp, codeLine]
          | _ => simp [codeLine]) bl,
      fastBldOK_mapTop h _ (fun n => by
        cases n with
        | mk nk _ _ _ _ =>
          cases nk with
          | indented _ _ _ => by_cases hsp : ((c.b.drop p).take (q - p)).all isSpace = true <;> simp [hsp, codeLine, Nat.le_max_left]
          | _ => simp [codeLine, Nat.le_max_left])⟩
  | blank =>
    refine ⟨flush_mapTop _ (fun n pe => by cases n with | mk nk _ _ _ _ => cases nk <;> simp [blankCodeLine]) bl,
      fastBldOK_mapTop h _ (fun n => by cases n with | mk nk _ _ _ _ => cases nk <;> simp [blankCodeLine, Nat.le_max_left])⟩
  | fenceEnd =>
    unfold FastBld.apply FastBld.closeLine Bld.apply Bld.closeLine
    cases bl with
    | mk st out pe =>
      cases st with
      | nil => exact ⟨rfl, h⟩
      | cons n ns =>
        have hok1 : FastBldOK c.le ⟨{ n with stop := c.le } :: ns, out, pe⟩ :=
          fastBldOK_mapTop h (fun n => { n with stop := c.le }) (fun _ => Nat.le_max_right _ _)
        refine ⟨?_, fastBldOK_closeTop hok1⟩
        rw [flush_closeTop]
        simp [FastBld.mapTop, FastBld.flush, Bld.mapTop, Nat.max_eq_left hpe]
  | htmlEnd =>
    unfold FastBld.apply FastBld.closeLine Bld.apply Bld.closeLine
    cases bl with
    | mk st out pe =>
      cases st with
      | nil => exact ⟨rfl, h⟩
      | cons n ns =>
        have hok1 : FastBldOK c.le ⟨{ n with stop := c.le } :: ns, out, pe⟩ :=
          fastBldOK_mapTop h (fun n => { n with stop := c.le }) (fun _ => Nat.le_max_right _ _)
        refine ⟨?_, fastBldOK_closeTop hok1⟩
        rw [flush_closeTop]
        simp [FastBld.mapTop, FastBld.flush, Bld.mapTop, Nat.max_eq_left hpe]
  | indented p q lo =>
    refine ⟨?_, fastBldOK_push h c _ p (Nat.le_refl _)⟩
    simp [FastBld.apply, FastBld.push, FastBld.flush, Bld.apply, Bld.push, Nat.max_eq_left hpe]
  | math p =>
    refine ⟨?_, fastBldOK_push h c (.math false []) p (Nat.le_refl _)⟩
    simp [FastBld.apply, FastBld.push, FastBld.flush, Bld.apply, Bld.push, Nat.max_eq_left hpe]
  | mathLine p q lo =>
    refine ⟨flush_mapTop _ (fun n pe => by cases n with | mk nk _ _ _ _ => cases nk <;> simp [mathLine]) bl,
      fastBldOK_mapTop h _ (fun n => by cases n with | mk nk _ _ _ _ => cases nk <;> simp [mathLine, Nat.le_max_left])⟩
  | mathEnd _ =>
    unfold FastBld.apply FastBld.closeLine Bld.apply Bld.closeLine
    have hcm_f : (bl.mapTop closeMath).flush = bl.flush.mapTop closeMath :=
      flush_mapTop _ (fun n pe => by cases n with | mk nk _ _ _ _ => cases nk <;> simp [closeMath]) bl
    have hcm_ok : FastBldOK c.le (bl.mapTop closeMath) :=
      fastBldOK_mapTop h closeMath (fun n => by cases n with | mk nk _ _ _ _ => cases nk <;> simp [closeMath, Nat.le_max_left])
    cases hbl' : bl.mapTop closeMath with
    | mk st out pe =>
      rw [hbl'] at hcm_f hcm_ok
      have hpe' : pe ≤ c.le := hcm_ok.1
      cases st with
      | nil =>
        rw [← hcm_f]
        exact ⟨rfl, hcm_ok⟩
      | cons n ns =>
        have hok1 : FastBldOK c.le ⟨{ n with stop := c.le } :: ns, out, pe⟩ :=
          fastBldOK_mapTop hcm_ok (fun n => { n with stop := c.le }) (fun _ => Nat.le_max_right _ _)
        refine ⟨?_, fastBldOK_closeTop hok1⟩
        rw [flush_closeTop, ← hcm_f]
        simp [FastBld.mapTop, FastBld.flush, Bld.mapTop, Nat.max_eq_left hpe']
  | html p =>
    refine ⟨?_, fastBldOK_push h c .html p (Nat.le_refl _)⟩
    simp [FastBld.apply, FastBld.push, FastBld.flush, Bld.apply, Bld.push, Nat.max_eq_left hpe]

private theorem flush_applyAll (c : Ctx) : ∀ (evs : List Event) (bl : FastBld),
    FastBldOK c.le bl →
    (bl.applyAll c evs).flush = bl.flush.applyAll c evs ∧ FastBldOK c.le (bl.applyAll c evs)
  | [], bl, h => ⟨rfl, h⟩
  | e :: es, bl, h => by
    simp only [FastBld.applyAll, Bld.applyAll, List.foldl_cons]
    have ⟨hf1, hok1⟩ := flush_apply c bl e h
    have ⟨hf2, hok2⟩ := flush_applyAll c es (bl.apply c e) hok1
    rw [hf1] at hf2
    exact ⟨hf2, hok2⟩

private theorem flush_endLine (le : Nat) (bl : FastBld) (h : FastBldOK le bl) :
    (bl.endLine le).flush = bl.flush.endLine le ∧ FastBldOK le (bl.endLine le) := by
  refine ⟨?_, ⟨Nat.le_refl _, h.2⟩⟩
  unfold FastBld.endLine FastBld.flush Bld.endLine
  simp only [List.map_map, Bld.mk.injEq, and_true]
  apply List.map_congr_left
  intro n hn
  have hle := h.2 n hn
  simp only [Function.comp, Nat.max_eq_right hle]

private theorem fastBldOK_mono {hi hi' : Nat} {bl : FastBld} (h : FastBldOK hi bl) (hle : hi ≤ hi') :
    FastBldOK hi' bl :=
  ⟨Nat.le_trans h.1 hle, fun n hn => Nat.le_trans (h.2 n hn) hle⟩

private theorem buildFastFrom_flush : ∀ (lines : List (List Char)) (st : State) (bl : FastBld) (pos : Nat),
    FastBldOK pos bl →
    (buildFastFrom st bl pos lines).flush = buildFrom st bl.flush pos lines
  | [], _, _, _, _ => rfl
  | line :: rest, st, bl, pos, hok => by
    simp only [buildFastFrom, buildFrom]
    have hok_le := fastBldOK_mono hok (Nat.le_add_right pos line.length)
    have ⟨hfa, hoka⟩ := flush_applyAll ⟨pos, pos + line.length, lineText line⟩ (advance st (lineText line)).2 bl hok_le
    have ⟨hfe, hoke⟩ := flush_endLine (pos + line.length) _ hoka
    rw [buildFastFrom_flush rest _ _ _ hoke, hfe, hfa]

theorem buildFast_eq_build_proof (lines : List (List Char)) : buildFast lines = build lines := by
  unfold buildFast build
  have h0 : FastBldOK 0 FastBld.empty := ⟨Nat.le_refl 0, fun _ h => by cases h⟩
  have h := buildFastFrom_flush lines State.init FastBld.empty 0 h0
  have hc := flush_closeAll (buildFastFrom State.init FastBld.empty 0 lines)
  rw [h] at hc
  exact congrArg Bld.out hc

end BuildFast

section LinearCost

def ContainersWF : List Container → Prop
  | [] => True
  | [.list _] => True
  | .quote :: rest => ContainersWF rest
  | .item w _ :: rest => 1 ≤ w ∧ ContainersWF rest
  | .list _ :: .item w _ :: rest => 1 ≤ w ∧ ContainersWF rest
  | .list _ :: _ => False

def remCols (b : List Char) (c : Cur) : Nat :=
  4 * (b.length - c.pos) - (if c.part then c.col % 4 else 0)

private theorem remCols_advCols_one (b : List Char) (c : Cur) (hc : CurOK b c) (hlt : c.pos < b.length) :
    remCols b (advCols b 1 c) + 1 ≤ remCols b c := by
  have hget : b[c.pos]? = some (b[c.pos]'hlt) := List.getElem?_eq_getElem hlt
  unfold advCols
  rw [hget]
  split
  · simp only [advCols]
    by_cases hmod : (c.col + 1) % 4 = 0
    · simp only [hmod, BEq.rfl, ↓reduceIte, remCols, Bool.false_eq_true]
      cases hp : c.part <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · simp only [hmod, beq_iff_eq, ↓reduceIte, remCols]
      cases hp : c.part with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      | true =>
        have hnz := hc.2 hp
        simp only [↓reduceIte]
        omega
  · simp only [advCols, remCols, Bool.false_eq_true, ↓reduceIte]
    cases hp : c.part <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · contradiction

private theorem advCols_succ (b : List Char) (n : Nat) (c : Cur) :
    advCols b (n + 1) c = advCols b n (advCols b 1 c) := by
  conv => lhs; unfold advCols
  conv => rhs; arg 3; unfold advCols
  cases h : b[c.pos]? with
  | none =>
    induction n with
    | zero => rfl
    | succ n _ => simp [advCols, h]
  | some ch =>
    split
    · split <;> simp [advCols]
    · simp [advCols]
    · contradiction

private theorem remCols_advCols_le (b : List Char) : ∀ (n : Nat) (c : Cur),
    CurOK b c → remCols b (advCols b n c) ≤ remCols b c
  | 0, c, _ => Nat.le_refl _
  | n + 1, c, hc => by
    by_cases hlt : c.pos < b.length
    · have hstep := remCols_advCols_one b c hc hlt
      rw [advCols_succ]
      exact Nat.le_trans (remCols_advCols_le b n (advCols b 1 c) (curOK_advCols b 1 c hc)) (by omega)
    · have hnone : b[c.pos]? = none := List.getElem?_eq_none (by omega)
      simp [advCols, hnone]

private theorem remCols_advCols_pos (b : List Char) (w : Nat) (hw : 1 ≤ w) (c : Cur)
    (hc : CurOK b c) (hlt : c.pos < b.length) :
    remCols b (advCols b w c) + 1 ≤ remCols b c := by
  cases w with
  | zero => omega
  | succ w' =>
    rw [advCols_succ]
    have hstep := remCols_advCols_one b c hc hlt
    have hle := remCols_advCols_le b w' (advCols b 1 c) (curOK_advCols b 1 c hc)
    omega

private theorem fastMatchGo_cost (b : List Char) :
    ∀ (cs : List Container) (stops : List Nat) (c : Cur) (m : Nat),
      ContainersWF cs → CurOK b c →
      (fastMatchGo b cs stops c m).2.2 ≤ 2 * remCols b c + 2
  | [], _, _, _, _, _ => by simp [fastMatchGo]
  | x :: rest, stops, c, m, hwf, hc => by
    unfold fastMatchGo
    by_cases hend : c.pos = b.length
    · simp only [hend, beq_self_eq_true, ↓reduceIte]
      cases stops <;> simp
    · have hne : (c.pos == b.length) = false := by simp [hend]
      have hlt : c.pos < b.length := by have := hc.pos_le; omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      cases x with
      | quote =>
        dsimp only
        split
        · rename_i hcond
          have hgt : b[(nonspace b c).1]? = some '>' := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
            exact hcond.2
          have hns_lt : (nonspace b c).1 < b.length := (List.getElem?_eq_some_iff.mp hgt).1
          have hns_ge : c.pos ≤ (nonspace b c).1 := nonspace_ge b c
          have hc1 : CurOK b (advBytes (toNonspace b c) 1) :=
            ⟨by simp [Cur.start, advBytes, toNonspace]; omega, fun hp => by simp [advBytes] at hp⟩
          have hrem1 : remCols b (advBytes (toNonspace b c) 1) + 1 ≤ remCols b c := by
            simp only [remCols, advBytes, toNonspace, Bool.false_eq_true, ↓reduceIte]
            cases hp : c.part <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
          have hrem2 : remCols b (if peekSpace b (advBytes (toNonspace b c) 1) then
              advCols b 1 (advBytes (toNonspace b c) 1) else advBytes (toNonspace b c) 1) + 1 ≤ remCols b c := by
            split
            · have := remCols_advCols_le b 1 _ hc1; omega
            · exact hrem1
          have hc2 : CurOK b (if peekSpace b (advBytes (toNonspace b c) 1) then
              advCols b 1 (advBytes (toNonspace b c) 1) else advBytes (toNonspace b c) 1) := by
            split
            · exact curOK_advCols b 1 _ hc1
            · exact hc1
          have ih := fastMatchGo_cost b rest (match stops with | k :: ks => if k == m then ks else stops | [] => [])
            (if peekSpace b (advBytes (toNonspace b c) 1) then
              advCols b 1 (advBytes (toNonspace b c) 1) else advBytes (toNonspace b c) 1) (m + 1) hwf hc2
          exact Nat.le_trans (Nat.add_le_add_right ih 1) (by omega)
        · dsimp only; omega
      | item w e =>
        obtain ⟨hw, hwf'⟩ := hwf
        dsimp only
        split
        · dsimp only; omega
        · split
          · have hrem := remCols_advCols_pos b w hw c hc hlt
            have ih := fastMatchGo_cost b rest (match stops with | k :: ks => if k == m then ks else stops | [] => [])
              (advCols b w c) (m + 1) hwf' (curOK_advCols b w c hc)
            exact Nat.le_trans (Nat.add_le_add_right ih 1) (by omega)
          · split
            · rename_i hbl
              have hbl' : (nonspace b c).1 = b.length := by
                simp only [Bool.and_eq_true, blankAt, beq_iff_eq] at hbl
                exact hbl.1
              have hrem0 : remCols b (toNonspace b c) = 0 := by
                simp [remCols, toNonspace, hbl']
              have hpos_ge : 1 ≤ remCols b c := by
                simp only [remCols]
                cases hp : c.part <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
              have hnext : ∀ stp, (fastMatchGo b rest stp (toNonspace b c) (m + 1)).2.2 = 1 := by
                intro stp
                cases rest with
                | nil => rfl
                | cons y ys =>
                  unfold fastMatchGo
                  simp only [toNonspace, hbl', beq_self_eq_true, ↓reduceIte]
                  cases stp <;> rfl
              dsimp only
              rw [hnext]
              omega
            · dsimp only; omega
      | list k =>
        cases rest with
        | nil =>
          simp only [fastMatchGo]
          omega
        | cons y ys =>
          cases y with
          | quote => exact False.elim hwf
          | list _ => exact False.elim hwf
          | item w e =>
            obtain ⟨hw, hwf'⟩ := hwf
            dsimp only
            unfold fastMatchGo
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            split
            · dsimp only; omega
            · split
              · have hrem := remCols_advCols_pos b w hw c hc hlt
                exact Nat.le_trans
                  (Nat.add_le_add_right
                    (Nat.add_le_add_right
                      (fastMatchGo_cost b ys _ (advCols b w c) (m + 1 + 1) hwf' (curOK_advCols b w c hc)) 1) 1)
                  (by omega)
              · split
                · rename_i hbl
                  have hbl' : (nonspace b c).1 = b.length := by
                    simp only [Bool.and_eq_true, blankAt, beq_iff_eq] at hbl
                    exact hbl.1
                  have hpos_ge : 1 ≤ remCols b c := by
                    simp only [remCols]
                    cases hp : c.part <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
                  have hnext : ∀ stp, (fastMatchGo b ys stp (toNonspace b c) (m + 1 + 1)).2.2 = 1 := by
                    intro stp
                    cases ys with
                    | nil => rfl
                    | cons z zs =>
                      unfold fastMatchGo
                      simp only [toNonspace, hbl', beq_self_eq_true, ↓reduceIte]
                      cases stp <;> rfl
                  dsimp only
                  rw [hnext]
                  omega
                · dsimp only; omega

private theorem fastMatchContainers_cost (b : List Char) (fs : FastState) (hwf : ContainersWF fs.st.containers) :
    (fastMatchContainers b fs).2.2 ≤ 8 * b.length + 2 := by
  have h := fastMatchGo_cost b fs.st.containers fs.blankStops ⟨0, 0, false⟩ 0 hwf
    ⟨Nat.zero_le _, fun h => by simp at h⟩
  have hrem : remCols b ⟨0, 0, false⟩ = 4 * b.length := by simp [remCols]
  rw [hrem] at h
  unfold fastMatchContainers
  omega

-- Now prove ContainersWF is preserved by `step`!
private theorem containersWF_take : ∀ (cs : List Container) (m : Nat), ContainersWF cs → ContainersWF (cs.take m)
  | [], _, _ => by simp [ContainersWF]
  | [.list _], m, _ => by cases m <;> simp [ContainersWF]
  | .quote :: rest, m, h => by
    cases m with
    | zero => simp [ContainersWF]
    | succ m' => exact containersWF_take rest m' h
  | .item w e :: rest, m, ⟨hw, h⟩ => by
    cases m with
    | zero => simp [ContainersWF]
    | succ m' => exact ⟨hw, containersWF_take rest m' h⟩
  | .list k :: .item w e :: rest, m, ⟨hw, h⟩ => by
    cases m with
    | zero => simp [ContainersWF]
    | succ m' =>
      cases m' with
      | zero => simp [ContainersWF]
      | succ m'' => exact ⟨hw, containersWF_take rest m'' h⟩
  | .list _ :: .quote :: _, _, h => False.elim h
  | .list _ :: .list _ :: _, _, h => False.elim h

private theorem containersWF_dropLast : ∀ (cs : List Container), ContainersWF cs → ContainersWF cs.dropLast
  | [] => fun _ => trivial
  | [_] => fun _ => trivial
  | .quote :: c :: rest => fun h => containersWF_dropLast (c :: rest) h
  | .item _ _ :: c :: rest => fun ⟨hw, h⟩ => ⟨hw, containersWF_dropLast (c :: rest) h⟩
  | .list _ :: .item _ _ :: [] => fun _ => trivial
  | .list _ :: .item _ _ :: c :: rest => fun ⟨hw, h⟩ => ⟨hw, containersWF_dropLast (c :: rest) h⟩
  | .list _ :: .quote :: _ => fun h => False.elim h
  | .list _ :: .list _ :: _ => fun h => False.elim h

private theorem containersWF_setLastEmptyFalse : ∀ (cs : List Container), ContainersWF cs → ContainersWF (setLastEmptyFalse cs)
  | [] => fun _ => trivial
  | [.quote] => fun _ => trivial
  | [.list _] => fun _ => trivial
  | [.item _ _] => fun ⟨hw, _⟩ => ⟨hw, trivial⟩
  | .quote :: c :: rest => fun h => containersWF_setLastEmptyFalse (c :: rest) h
  | .item _ _ :: c :: rest => fun ⟨hw, h⟩ => ⟨hw, containersWF_setLastEmptyFalse (c :: rest) h⟩
  | .list _ :: .item _ _ :: [] => fun ⟨hw, _⟩ => ⟨hw, trivial⟩
  | .list _ :: .item _ _ :: c :: rest => fun ⟨hw, h⟩ => ⟨hw, containersWF_setLastEmptyFalse (c :: rest) h⟩
  | .list _ :: .quote :: _ => fun h => False.elim h
  | .list _ :: .list _ :: _ => fun h => False.elim h

private theorem containersWF_append_quote : ∀ (cs : List Container),
    ContainersWF cs → (∀ k, cs.getLast? ≠ some (.list k)) → ContainersWF (cs ++ [.quote])
  | [], _, _ => trivial
  | [.list k], _, hne => absurd rfl (hne k)
  | .quote :: rest, h, hne =>
    containersWF_append_quote rest h (fun k hk => hne k (by cases rest <;> simp_all))
  | .item _ _ :: rest, ⟨hw, h⟩, hne =>
    ⟨hw, containersWF_append_quote rest h (fun k hk => hne k (by cases rest <;> simp_all))⟩
  | .list _ :: .item _ _ :: rest, ⟨hw, h⟩, hne =>
    ⟨hw, containersWF_append_quote rest h (fun k' hk => hne k' (by cases rest <;> simp_all))⟩
  | .list _ :: .quote :: _, h, _ => False.elim h
  | .list _ :: .list _ :: _, h, _ => False.elim h

private theorem containersWF_append_item : ∀ (cs : List Container) (w : Nat) (e : Bool),
    1 ≤ w → ContainersWF cs → ContainersWF (cs ++ [.item w e])
  | [], _, _, hw, _ => ⟨hw, trivial⟩
  | [.list _], _, _, hw, _ => ⟨hw, trivial⟩
  | .quote :: rest, w, e, hw, h => containersWF_append_item rest w e hw h
  | .item _ _ :: rest, w, e, hw, ⟨hw', h⟩ => ⟨hw', containersWF_append_item rest w e hw h⟩
  | .list _ :: .item _ _ :: rest, w, e, hw, ⟨hw', h⟩ => ⟨hw', containersWF_append_item rest w e hw h⟩
  | .list _ :: .quote :: _, _, _, _, h => False.elim h
  | .list _ :: .list _ :: _, _, _, _, h => False.elim h

private theorem containersWF_append_list_item : ∀ (cs : List Container) (k : ListKind) (w : Nat) (e : Bool),
    1 ≤ w → ContainersWF cs → (∀ k', cs.getLast? ≠ some (.list k')) →
    ContainersWF (cs ++ [.list k, .item w e])
  | [], _, _, _, hw, _, _ => ⟨hw, trivial⟩
  | [.list k'], _, _, _, _, _, hne => absurd rfl (hne k')
  | .quote :: rest, k, w, e, hw, h, hne =>
    containersWF_append_list_item rest k w e hw h (fun k' hk => hne k' (by cases rest <;> simp_all))
  | .item _ _ :: rest, k, w, e, hw, ⟨hw', h⟩, hne =>
    ⟨hw', containersWF_append_list_item rest k w e hw h (fun k' hk => hne k' (by cases rest <;> simp_all))⟩
  | .list _ :: .item _ _ :: rest, k, w, e, hw, ⟨hw', h⟩, hne =>
    ⟨hw', containersWF_append_list_item rest k w e hw h (fun k' hk => hne k' (by cases rest <;> simp_all))⟩
  | .list _ :: .quote :: _, _, _, _, _, h, _ => False.elim h
  | .list _ :: .list _ :: _, _, _, _, _, h, _ => False.elim h

private theorem setLastEmptyFalse_getLast?_list (k : ListKind) :
    ∀ cs : List Container, (setLastEmptyFalse cs).getLast? = some (.list k) ↔ cs.getLast? = some (.list k)
  | [] => Iff.rfl
  | [.quote] => Iff.rfl
  | [.list _] => Iff.rfl
  | [.item _ _] => by simp [setLastEmptyFalse]
  | c :: d :: cs => by
    simp only [setLastEmptyFalse]
    cases h : setLastEmptyFalse (d :: cs) with
    | nil =>
      have hl := setLastEmptyFalse_length (d :: cs)
      rw [h] at hl
      simp at hl
    | cons x xs =>
      simp only [List.getLast?_cons_cons]
      rw [← h]
      exact setLastEmptyFalse_getLast?_list k (d :: cs)

private theorem makeRoom_wf (l : Line) (item : Option ListKind) (h : ContainersWF l.state.containers) :
    ContainersWF (l.makeRoom item).state.containers ∧
      (∀ k, (l.makeRoom item).state.containers.getLast? = some (.list k) → item = some k) := by
  have hcl : ContainersWF l.closeUnmatched.state.containers := by
    unfold Line.closeUnmatched
    split
    · exact containersWF_take _ _ h
    · exact h
  unfold Line.makeRoom
  dsimp only
  cases hlast : l.closeUnmatched.state.containers.getLast? with
  | none =>
    dsimp only
    exact ⟨containersWF_setLastEmptyFalse _ hcl, fun k hk => by
      rw [setLastEmptyFalse_getLast?_list, hlast] at hk; cases hk⟩
  | some c =>
    cases c with
    | quote =>
      dsimp only
      exact ⟨containersWF_setLastEmptyFalse _ hcl, fun k hk => by
        rw [setLastEmptyFalse_getLast?_list, hlast] at hk; cases hk⟩
    | item _ _ =>
      dsimp only
      exact ⟨containersWF_setLastEmptyFalse _ hcl, fun k hk => by
        rw [setLastEmptyFalse_getLast?_list, hlast] at hk; cases hk⟩
    | list k =>
      dsimp only
      split
      · rename_i hne
        refine ⟨containersWF_setLastEmptyFalse _ (containersWF_dropLast _ hcl), fun k' hk' => ?_⟩
        rw [setLastEmptyFalse_getLast?_list] at hk'
        exfalso
        have hno2 : ∀ cs : List Container, ContainersWF cs → cs.getLast? = some (.list k) →
            cs.dropLast.getLast? ≠ some (.list k') := by
          intro cs
          induction cs with
          | nil => intro _ h1; simp at h1
          | cons x xs ih =>
            cases xs with
            | nil => intro _ _ h2; simp at h2
            | cons y ys =>
              cases ys with
              | nil =>
                intro hwf h1 h2
                simp only [List.dropLast, List.getLast?_singleton] at h2
                cases x with
                | quote => cases h2
                | item _ _ => cases h2
                | list _ =>
                  cases y with
                  | quote => exact False.elim hwf
                  | list _ => exact False.elim hwf
                  | item _ _ => simp at h1
              | cons z zs =>
                intro hwf h1 h2
                have h1' : (y :: z :: zs).getLast? = some (.list k) := by simpa using h1
                have h2' : (y :: z :: zs).dropLast.getLast? = some (.list k') := by
                  simpa [List.dropLast] using h2
                cases x with
                | quote => exact ih hwf h1' h2'
                | item _ _ => exact ih hwf.2 h1' h2'
                | list _ =>
                  cases y with
                  | quote => exact False.elim hwf
                  | list _ => exact False.elim hwf
                  | item _ _ => exact ih hwf h1' h2'
        exact hno2 _ hcl hlast hk'
      · rename_i heq
        have hk : some k = item := by simpa using heq
        exact ⟨containersWF_setLastEmptyFalse _ hcl, fun k' hk' => by
          rw [setLastEmptyFalse_getLast?_list, hlast] at hk'; cases hk'; exact hk.symm⟩

private theorem listMarker_width_pos {b : List Char} {c : Cur} {p : Bool} {m : Marker}
    (hm : listMarker b c p = some m) : 1 ≤ m.width := by
  unfold listMarker at hm
  dsimp only at hm
  split at hm
  · cases hm
  · cases hmk : markerKind (b.drop (nonspace b c).1) p with
    | none => simp [hmk] at hm
    | some ke =>
      simp only [hmk] at hm
      split at hm
      · injection hm with hm
        subst hm
        dsimp only
        omega
      · cases hm

private theorem openBlocks_wf (b : List Char) (lazyCandidate : Bool) (l : Line) (c : Cur)
    (maybeLazy paraTip opened : Bool) (h : ContainersWF l.state.containers) :
    ContainersWF (openBlocks b lazyCandidate l c maybeLazy paraTip opened).1.containers := by
  have hcl : ContainersWF l.closeUnmatched.state.containers := by
    unfold Line.closeUnmatched
    split
    · exact containersWF_take _ _ h
    · exact h
  have hmr_none := makeRoom_wf l none h
  have hfinish : ContainersWF (if (!opened && lazyCandidate && !(nonspace b c).1 == b.length) = true then
      ((l.setLeaf (l.state.leaf.feed (b.drop (nonspace b c).1))).state, [Event.paraLine (nonspace b c).1 b.length])
    else if (paraTip && !(nonspace b c).1 == b.length) = true then
      ((l.setLeaf (l.state.leaf.feed (b.drop (nonspace b c).1))).state, [Event.paraLine (nonspace b c).1 b.length])
    else if ((nonspace b c).1 == b.length) = true then (l.closeUnmatched.state, l.closeEvents)
    else (((l.closeUnmatched.makeRoom none).setLeaf (.para (Defs.start.feed (b.drop (nonspace b c).1)))).state,
      l.closeEvents ++ l.closeUnmatched.roomEvents none ++ [Event.para (nonspace b c).1 b.length])).1.containers := by
    split
    · exact h
    · split
      · exact h
      · split
        · exact hcl
        · exact (makeRoom_wf l.closeUnmatched none hcl).1
  rw [openBlocks]
  dsimp only
  split
  · split
    · exact hmr_none.1
    · exact hfinish
  · split
    · rename_i hq
      apply openBlocks_wf
      exact containersWF_append_quote _ hmr_none.1 (fun k hk => by have := hmr_none.2 k hk; cases this)
    · cases hatx : atx b (nonspace b c).1 with
      | some _ => dsimp only; exact hmr_none.1
      | none =>
        dsimp only
        cases hfn : openFence b (nonspace b c).1 with
        | some _ => dsimp only; exact hmr_none.1
        | none =>
          dsimp only
          cases hmo : mathOpen b (nonspace b c).1 with
          | some mk =>
            cases mk <;> dsimp only <;> exact hmr_none.1
          | none =>
            dsimp only
            cases hht : htmlStartAt b (nonspace b c).1 (!maybeLazy) with
            | some hh =>
              dsimp only
              split <;> exact hmr_none.1
            | none =>
              dsimp only
              split
              · exact h
              · split
                · exact hmr_none.1
                · cases hlm : listMarker b c paraTip with
                  | some m =>
                    dsimp only
                    apply openBlocks_wf
                    have hmr := makeRoom_wf l (some m.kind) h
                    have hw := listMarker_width_pos hlm
                    by_cases hfr : ((l.makeRoom (some m.kind)).state.containers.getLast? != some (.list m.kind)) = true
                    · simp only [hfr, ↓reduceIte, Line.push, List.append_assoc]
                      have hne : ∀ k, (l.makeRoom (some m.kind)).state.containers.getLast? ≠ some (.list k) := by
                        intro k hk
                        have := hmr.2 k hk
                        cases this
                        simp [hk] at hfr
                      exact containersWF_append_list_item _ m.kind m.width true hw hmr.1 hne
                    · simp only [hfr, Bool.false_eq_true, ↓reduceIte]
                      exact containersWF_append_item _ m.width true hw hmr.1
                  | none => dsimp only; exact hfinish
termination_by b.length - c.pos
decreasing_by
  · have := quote_cursor_gt b c
    have := nonspace_ge b c
    have := lt_length_of_drop_head (by assumption)
    simp only [quoteCursor]
    omega
  · have := listMarker_cursor_gt b c paraTip m hlm
    omega

theorem step_containersWF (st : State) (b : List Char) (h : ContainersWF st.containers) :
    ContainersWF (step st b).containers := by
  unfold step advance
  dsimp only
  cases hc : (if ((matchContainers b st.containers ⟨0, 0, false⟩ 0).2 == st.containers.length) = true then
      leafStep b st (matchContainers b st.containers ⟨0, 0, false⟩ 0).1 else Sum.inr st) with
  | inl o =>
    cases o with
    | none => exact h
    | some st' =>
      have hsame : st'.containers = st.containers := by
        split at hc
        · unfold leafStep at hc
          cases hlf : st.leaf <;> simp only [hlf] at hc <;> (try split at hc) <;> (try split at hc) <;> cases hc <;> rfl
        · cases hc
      rw [hsame]; exact h
  | inr st' =>
    have hsame : st'.containers = st.containers := by
      split at hc
      · unfold leafStep at hc
        cases hlf : st.leaf <;> simp only [hlf] at hc <;> (try split at hc) <;> (try split at hc) <;> cases hc <;> rfl
      · cases hc; rfl
    apply openBlocks_wf
    rw [hsame]; exact h

def stDepth (st : State) : Nat :=
  st.containers.length + (if st.leaf == .none then 0 else 1)

private theorem absOf_length (st : State) : (absOf st).length = stDepth st := by
  cases h : st.leaf <;> simp [absOf, leafAbs, stDepth, h] <;> omega

private theorem closeEvents_amort (l : Line) (hm : l.unmatched = true → l.matched ≤ l.state.containers.length) :
    l.closeEvents.length + stDepth l.closeUnmatched.state = stDepth l.state := by
  unfold Line.closeEvents Line.closeUnmatched stDepth
  split
  · rename_i hu
    have hm' := hm hu
    cases l.state.leaf <;>
      simp [List.length_replicate, List.length_take] <;> omega
  · simp

private theorem closeUnmatched_unmatched_false (l : Line) :
    l.closeUnmatched.unmatched = false := by
  unfold Line.closeUnmatched
  split
  · rfl
  · rename_i h; cases hu : l.unmatched <;> simp_all

private theorem makeRoom_unmatched_false (l : Line) (item : Option ListKind) :
    (l.makeRoom item).unmatched = false := by
  unfold Line.makeRoom
  dsimp only
  exact closeUnmatched_unmatched_false l

private theorem roomEvents_amort (l : Line) (item : Option ListKind)
    (hm : l.unmatched = true → l.matched ≤ l.state.containers.length) :
    (l.roomEvents item).length + stDepth (l.makeRoom item).state = stDepth l.state := by
  have hcl := closeEvents_amort l hm
  unfold Line.roomEvents Line.makeRoom
  dsimp only
  cases hlast : l.closeUnmatched.state.containers.getLast? with
  | none =>
    simp only [List.append_nil, stDepth, setLastEmptyFalse_length] at hcl ⊢
    exact hcl
  | some c =>
    cases c with
    | quote =>
      simp only [List.append_nil, stDepth, setLastEmptyFalse_length] at hcl ⊢
      exact hcl
    | item _ _ =>
      simp only [List.append_nil, stDepth, setLastEmptyFalse_length] at hcl ⊢
      exact hcl
    | list k =>
      dsimp only
      split
      · have hpos : 0 < l.closeUnmatched.state.containers.length := by
          cases hcs : l.closeUnmatched.state.containers with
          | nil => simp [hcs] at hlast
          | cons _ _ => simp
        simp only [List.length_append, List.length_singleton, stDepth, setLastEmptyFalse_length,
          List.length_dropLast] at hcl ⊢
        omega
      · simp only [List.append_nil, stDepth, setLastEmptyFalse_length] at hcl ⊢
        exact hcl

private theorem leafStep_events_amort (b : List Char) (st : State) (c : Cur) :
    match leafStep b st c with
    | .inl (some st') => (leafEvents b st c).length + stDepth st' ≤ stDepth st + 1
    | .inl none => (leafEvents b st c).length ≤ 1
    | .inr st' => (leafEvents b st c).length + stDepth st' ≤ stDepth st := by
  cases st with
  | mk cs lf =>
    cases lf with
    | none => simp [leafStep, leafEvents, stDepth]
    | para _ =>
      simp only [leafStep, leafEvents]
      by_cases hbl : blankAt b c = true
      · simp [hbl, stDepth]; omega
      · simp [hbl, stDepth]
    | fence ch n ind =>
      simp only [leafStep, leafEvents]
      by_cases hcf : (decide (indentOf b c ≤ 3) && decide (n ≤ closingFence (b.drop (nonspace b c).1) ch)) = true
      · simp [hcf, stDepth]; omega
      · simp [hcf]
    | math =>
      simp only [leafStep, leafEvents]
      by_cases hcs : closeScan (!prevNotDollar b c.start) (b.drop c.start) = true
      · simp [hcs, stDepth]; omega
      · simp [hcs]
    | html h =>
      simp only [leafStep, leafEvents]
      by_cases hb : (h.endsAtBlank && blankAt b c) = true
      · simp [hb, stDepth]; omega
      · by_cases he : h.endsOn (b.drop c.pos) = true
        · simp [hb, he, stDepth]; omega
        · simp [hb, he]
    | indented =>
      simp only [leafStep, leafEvents]
      by_cases h4 : 4 ≤ indentOf b c
      · simp [h4]
      · by_cases hbl : blankAt b c = true
        · simp [h4, hbl]
        · simp [h4, hbl, stDepth]; omega

private theorem stDepth_setLeaf_le (l : Line) (lf : Leaf) :
    stDepth (l.setLeaf lf).state ≤ stDepth l.state + 1 := by
  unfold Line.setLeaf stDepth
  dsimp only
  split <;> split <;> omega

private theorem stDepth_setLeaf_none_le (l : Line) :
    stDepth (l.setLeaf .none).state ≤ stDepth l.state := by
  unfold Line.setLeaf stDepth
  dsimp only
  simp only [beq_self_eq_true, ↓reduceIte]
  omega

private theorem openBlocks_amort (b : List Char) (lazyCandidate : Bool) (l : Line) (c : Cur)
    (maybeLazy paraTip opened : Bool)
    (hm : l.unmatched = true → l.matched ≤ l.state.containers.length)
    (hpt : paraTip = true → l.state.leaf.isPara = true) :
    (openBlocks b lazyCandidate l c maybeLazy paraTip opened).2.length +
      stDepth (openBlocks b lazyCandidate l c maybeLazy paraTip opened).1 ≤
      stDepth l.state + 4 * (b.length - c.pos) + 3 := by
  have hfinish : ∀ p : State × List Event,
      p = (if (!opened && lazyCandidate && !(nonspace b c).1 == b.length) = true then
        ((l.setLeaf (l.state.leaf.feed (b.drop (nonspace b c).1))).state, [Event.paraLine (nonspace b c).1 b.length])
      else if (paraTip && !(nonspace b c).1 == b.length) = true then
        ((l.setLeaf (l.state.leaf.feed (b.drop (nonspace b c).1))).state, [Event.paraLine (nonspace b c).1 b.length])
      else if ((nonspace b c).1 == b.length) = true then (l.closeUnmatched.state, l.closeEvents)
      else (((l.closeUnmatched.makeRoom none).setLeaf (.para (Defs.start.feed (b.drop (nonspace b c).1)))).state,
        l.closeEvents ++ l.closeUnmatched.roomEvents none ++ [Event.para (nonspace b c).1 b.length])) →
      p.2.length + stDepth p.1 ≤ stDepth l.state + 2 := by
    intro p hp; subst hp
    split
    · have := stDepth_setLeaf_le l (l.state.leaf.feed (b.drop (nonspace b c).1))
      simp only [List.length_singleton]; omega
    · split
      · have := stDepth_setLeaf_le l (l.state.leaf.feed (b.drop (nonspace b c).1))
        simp only [List.length_singleton]; omega
      · split
        · have := closeEvents_amort l hm; dsimp only; omega
        · have hcl := closeEvents_amort l hm
          have hrm := roomEvents_amort l.closeUnmatched none (fun h => by rw [closeUnmatched_unmatched_false] at h; cases h)
          have hsl := stDepth_setLeaf_le (l.closeUnmatched.makeRoom none)
            (.para (Defs.start.feed (b.drop (nonspace b c).1)))
          simp only [List.length_append, List.length_singleton]
          omega
  rw [openBlocks]
  dsimp only
  split
  · split
    · have hrm := roomEvents_amort l none hm
      have hsl := stDepth_setLeaf_le (l.makeRoom none) .indented
      simp only [List.length_append, List.length_singleton]
      omega
    · have := hfinish _ rfl; omega
  · split
    · rename_i hq
      have h1 := quote_cursor_gt b c
      have h2 := nonspace_ge b c
      have h3 := lt_length_of_drop_head hq
      have hrm := roomEvents_amort l none hm
      have hm' : ((l.makeRoom none).push .quote).unmatched = true →
          ((l.makeRoom none).push .quote).matched ≤ ((l.makeRoom none).push .quote).state.containers.length := by
        intro hu; simp only [Line.push, makeRoom_unmatched_false] at hu; cases hu
      have ih := openBlocks_amort b lazyCandidate ((l.makeRoom none).push .quote) (quoteCursor b c)
        false false true hm' (fun h => by cases h)
      have hpush : stDepth ((l.makeRoom none).push .quote).state = stDepth (l.makeRoom none).state + 1 := by
        simp [Line.push, stDepth]; omega
      simp only [quoteCursor] at h1 ih ⊢
      simp only [List.length_append, List.length_singleton]
      omega
    · cases hatx : atx b (nonspace b c).1 with
      | some _ =>
        have hrm := roomEvents_amort l none hm
        have hsl := stDepth_setLeaf_none_le (l.makeRoom none)
        simp only [List.length_append, List.length_singleton]
        omega
      | none =>
        dsimp only
        cases hfn : openFence b (nonspace b c).1 with
        | some f =>
          rcases f with ⟨ch, len, info⟩
          have hrm := roomEvents_amort l none hm
          have hsl := stDepth_setLeaf_le (l.makeRoom none) (.fence ch len (indentOf b c))
          simp only [List.length_append, List.length_singleton]
          omega
        | none =>
          dsimp only
          cases hmo : mathOpen b (nonspace b c).1 with
          | some mk =>
            have hrm := roomEvents_amort l none hm
            cases mk with
            | closed =>
              have hsl := stDepth_setLeaf_none_le (l.makeRoom none)
              simp only [List.length_append, List.length_cons, List.length_nil]
              omega
            | openBlock =>
              have hsl := stDepth_setLeaf_le (l.makeRoom none) .math
              simp only [List.length_append, List.length_cons, List.length_nil]
              omega
          | none =>
            dsimp only
            cases hht : htmlStartAt b (nonspace b c).1 (!maybeLazy) with
            | some hh =>
              have hrm := roomEvents_amort l none hm
              dsimp only
              split
              · have hsl := stDepth_setLeaf_none_le (l.makeRoom none)
                simp only [List.length_append, List.length_cons, List.length_nil]
                omega
              · have hsl := stDepth_setLeaf_le (l.makeRoom none) (.html hh)
                simp only [List.length_append, List.length_singleton]
                omega
            | none =>
              dsimp only
              split
              · rename_i hset
                have hpt' : paraTip = true := by
                  simp only [Bool.and_eq_true] at hset
                  exact hset.1.1
                have hisp := hpt hpt'
                have hne : (l.state.leaf == .none) = false := by
                  cases hlf : l.state.leaf <;> simp [hlf, Leaf.isPara] at hisp ⊢
                have hsl : stDepth (l.setLeaf .none).state + 1 = stDepth l.state := by
                  simp [Line.setLeaf, stDepth, hne]
                simp only [List.length_singleton]
                omega
              · split
                · have hrm := roomEvents_amort l none hm
                  have hsl := stDepth_setLeaf_none_le (l.makeRoom none)
                  simp only [List.length_append, List.length_singleton]
                  omega
                · cases hlm : listMarker b c paraTip with
                  | some m =>
                    dsimp only
                    have hlt := listMarker_cursor_gt b c paraTip m hlm
                    have hrm := roomEvents_amort l (some m.kind) hm
                    by_cases hfr : ((l.makeRoom (some m.kind)).state.containers.getLast? != some (.list m.kind)) = true
                    · have hm' : (((l.makeRoom (some m.kind)).push (.list m.kind)).push (.item m.width true)).unmatched = true →
                          (((l.makeRoom (some m.kind)).push (.list m.kind)).push (.item m.width true)).matched ≤
                          (((l.makeRoom (some m.kind)).push (.list m.kind)).push (.item m.width true)).state.containers.length := by
                        intro hu; simp only [Line.push, makeRoom_unmatched_false] at hu; cases hu
                      have ih := openBlocks_amort b lazyCandidate
                        (((l.makeRoom (some m.kind)).push (.list m.kind)).push (.item m.width true))
                        m.cur false false true hm' (fun h => by cases h)
                      have hpush : stDepth (((l.makeRoom (some m.kind)).push (.list m.kind)).push (.item m.width true)).state =
                          stDepth (l.makeRoom (some m.kind)).state + 2 := by
                        simp [Line.push, stDepth]; omega
                      simp only [hfr, ↓reduceIte, List.length_append, List.length_singleton]
                      omega
                    · have hfr' : ((l.makeRoom (some m.kind)).state.containers.getLast? != some (.list m.kind)) = false := by
                        cases h : ((l.makeRoom (some m.kind)).state.containers.getLast? != some (.list m.kind)) <;> simp_all
                      have hm' : ((l.makeRoom (some m.kind)).push (.item m.width true)).unmatched = true →
                          ((l.makeRoom (some m.kind)).push (.item m.width true)).matched ≤
                          ((l.makeRoom (some m.kind)).push (.item m.width true)).state.containers.length := by
                        intro hu; simp only [Line.push, makeRoom_unmatched_false] at hu; cases hu
                      have ih := openBlocks_amort b lazyCandidate
                        ((l.makeRoom (some m.kind)).push (.item m.width true))
                        m.cur false false true hm' (fun h => by cases h)
                      have hpush : stDepth ((l.makeRoom (some m.kind)).push (.item m.width true)).state =
                          stDepth (l.makeRoom (some m.kind)).state + 1 := by
                        simp [Line.push, stDepth]; omega
                      simp only [hfr', Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_nil, List.length_singleton]
                      omega
                  | none => dsimp only; have := hfinish _ rfl; omega
termination_by b.length - c.pos
decreasing_by
  · have := quote_cursor_gt b c
    have := nonspace_ge b c
    have := lt_length_of_drop_head (by assumption)
    simp only [quoteCursor]
    omega
  · have := listMarker_cursor_gt b c paraTip m hlm
    omega
  · have := listMarker_cursor_gt b c paraTip m hlm
    omega

private theorem advance_amort (st : State) (b : List Char) :
    (advance st b).2.length + stDepth (advance st b).1 ≤ stDepth st + 4 * b.length + 4 := by
  unfold advance
  dsimp only
  have hm_le : (matchContainers b st.containers ⟨0, 0, false⟩ 0).2 ≤ st.containers.length := by
    have := matchContainers_le b st.containers ⟨0, 0, false⟩ 0
    omega
  by_cases hall : ((matchContainers b st.containers ⟨0, 0, false⟩ 0).2 == st.containers.length) = true
  · simp only [hall, ↓reduceIte]
    have hls := leafStep_events_amort b st (matchContainers b st.containers ⟨0, 0, false⟩ 0).1
    cases hstep : leafStep b st (matchContainers b st.containers ⟨0, 0, false⟩ 0).1 with
    | inl o =>
      rw [hstep] at hls
      cases o with
      | none => dsimp only; omega
      | some st' => dsimp only; omega
    | inr st' =>
      rw [hstep] at hls
      have hsame : st'.containers = st.containers := by
        unfold leafStep at hstep
        cases hlf : st.leaf <;> simp only [hlf] at hstep <;> (try split at hstep) <;> (try split at hstep) <;>
          cases hstep <;> rfl
      have hpt : (true && st'.leaf.isPara) = true →
          (Line.mk st' (matchContainers b st.containers ⟨0, 0, false⟩ 0).2 true).state.leaf.isPara = true := by
        intro h; simpa using h
      have ho := openBlocks_amort b (!true && st'.leaf.isPara)
        (Line.mk st' (matchContainers b st.containers ⟨0, 0, false⟩ 0).2 true)
        (matchContainers b st.containers ⟨0, 0, false⟩ 0).1 st'.leaf.isPara (true && st'.leaf.isPara) false
        (fun _ => by simp [hsame, hm_le]) hpt
      dsimp only at ho
      simp only [List.length_append]
      omega
  · have hall' : ((matchContainers b st.containers ⟨0, 0, false⟩ 0).2 == st.containers.length) = false := by
      cases h : ((matchContainers b st.containers ⟨0, 0, false⟩ 0).2 == st.containers.length) <;> simp_all
    simp only [hall', Bool.false_eq_true, ↓reduceIte]
    have ho := openBlocks_amort b (!false && st.leaf.isPara)
      (Line.mk st (matchContainers b st.containers ⟨0, 0, false⟩ 0).2 true)
      (matchContainers b st.containers ⟨0, 0, false⟩ 0).1 st.leaf.isPara (false && st.leaf.isPara) false
      (fun _ => hm_le) (fun h => by simp at h)
    dsimp only at ho
    simp only [List.length_append, List.length_nil]
    omega

private theorem docCostFrom_linear : ∀ (lines : List (List Char)) (fs : FastState) (bl : FastBld) (pos : Nat),
    ContainersWF fs.st.containers →
    FastBldOK pos bl →
    stackAbs bl.flush = absOf fs.st →
    docCostFrom fs bl pos lines ≤ stDepth fs.st + linearConst * (totalBytes lines + lines.length)
  | [], fs, bl, _, _, _, hcorr => by
    have hlen : bl.stack.length = stDepth fs.st := by
      have h1 : bl.stack.length = (stackAbs bl.flush).length := by
        simp [stackAbs, FastBld.flush]
      rw [h1, hcorr, absOf_length]
    simp [docCostFrom, totalBytes, hlen]
  | line :: rest, fs, bl, pos, hwf, hok, hcorr => by
    unfold docCostFrom
    dsimp only
    have hblen := lineText_length line
    have hmatch := fastMatchContainers_cost (lineText line) fs hwf
    have hamort := advance_amort fs.st (lineText line)
    have hwf' : ContainersWF (FastState.ofState (advance fs.st (lineText line)).1).st.containers :=
      step_containersWF fs.st (lineText line) hwf
    have hok_le := fastBldOK_mono hok (Nat.le_add_right pos line.length)
    have ⟨hfa, hoka⟩ := flush_applyAll ⟨pos, pos + line.length, lineText line⟩
      (advance fs.st (lineText line)).2 bl hok_le
    have ⟨hfe, hoke⟩ := flush_endLine (pos + line.length) _ hoka
    have hcorr' : stackAbs ((bl.applyAll ⟨pos, pos + line.length, lineText line⟩
        (advance fs.st (lineText line)).2).endLine (pos + line.length)).flush =
        absOf (FastState.ofState (advance fs.st (lineText line)).1).st := by
      rw [hfe, stackAbs_endLine, hfa, applyAll_abs, hcorr]
      exact (advance_corr fs.st (lineText line)).symm
    have ih := docCostFrom_linear rest (FastState.ofState (advance fs.st (lineText line)).1)
      ((bl.applyAll ⟨pos, pos + line.length, lineText line⟩ (advance fs.st (lineText line)).2).endLine (pos + line.length))
      (pos + line.length) hwf' hoke hcorr'
    have hst : (FastState.ofState (advance fs.st (lineText line)).1).st = (advance fs.st (lineText line)).1 := rfl
    rw [hst] at ih
    simp only [totalBytes, List.map_cons, List.sum_cons, List.length_cons, linearConst] at ih ⊢
    omega

theorem docCost_linear_proof (lines : List (List Char)) :
    docCost lines ≤ linearConst * (totalBytes lines + lines.length) := by
  have hok0 : FastBldOK 0 FastBld.empty := ⟨Nat.le_refl 0, fun _ h => by cases h⟩
  have hcorr0 : stackAbs FastBld.empty.flush = absOf FastState.init.st := rfl
  have h := docCostFrom_linear lines FastState.init FastBld.empty 0 trivial hok0 hcorr0
  simpa [docCost, FastState.init, State.init, stDepth] using h

end LinearCost

end StrataParse.Model
