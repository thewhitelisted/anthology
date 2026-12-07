import StrataParse.T2bKept

namespace StrataParse.Model

theorem matchContainers_take_split (b : List Char) :
    ∀ (p : Nat) (cs : List Container) (c : Cur) (m : Nat),
    m + p ≤ (matchContainers b cs c m).2 →
    (matchContainers b (cs.take p) c m).2 = m + p ∧
    matchContainers b cs c m = matchContainers b (cs.drop p) (matchContainers b (cs.take p) c m).1 (m + p)
  | 0, cs, c, m, _ => by simp [matchContainers]
  | p + 1, [], c, m, h => by simp [matchContainers] at h; omega
  | p + 1, .quote :: rest, c, m, h => by
    unfold matchContainers at h
    dsimp only at h
    split at h
    · rename_i hcond
      have hrec := matchContainers_take_split b p rest
        (if peekSpace b (advBytes (toNonspace b c) 1) then advCols b 1 (advBytes (toNonspace b c) 1) else advBytes (toNonspace b c) 1)
        (m + 1) (by omega)
      simp only [List.take_succ_cons, List.drop_succ_cons, matchContainers, hcond, ↓reduceIte]
      have h1 : m + 1 + p = m + (p + 1) := by omega
      rw [h1] at hrec
      exact hrec
    · dsimp only at h; omega
  | p + 1, .list k :: rest, c, m, h => by
    unfold matchContainers at h
    have hrec := matchContainers_take_split b p rest c (m + 1) (by omega)
    simp only [List.take_succ_cons, List.drop_succ_cons, matchContainers]
    have h1 : m + 1 + p = m + (p + 1) := by omega
    rw [h1] at hrec
    exact hrec
  | p + 1, .item w e :: rest, c, m, h => by
    unfold matchContainers at h
    split at h
    · dsimp only at h; omega
    · rename_i h1
      split at h
      · rename_i h2
        have hrec := matchContainers_take_split b p rest (advCols b w c) (m + 1) (by omega)
        simp only [List.take_succ_cons, List.drop_succ_cons, matchContainers, h1, h2, ↓reduceIte]
        have heq : m + 1 + p = m + (p + 1) := by omega
        rw [heq] at hrec
        exact hrec
      · rename_i h2
        split at h
        · rename_i h3
          have hrec := matchContainers_take_split b p rest (toNonspace b c) (m + 1) (by omega)
          simp only [List.take_succ_cons, List.drop_succ_cons, matchContainers, h1, h2, h3, ↓reduceIte]
          have heq : m + 1 + p = m + (p + 1) := by omega
          rw [heq] at hrec
          exact hrec
        · dsimp only at h; omega

theorem blankAt_false_of_char (b : List Char) (c : Cur) (ch : Char)
    (h : b[(nonspace b c).1]? = some ch) : blankAt b c = false := by
  unfold blankAt
  have hlt : (nonspace b c).1 < b.length := (List.getElem?_eq_some_iff.mp h).1
  exact beq_false_of_ne (by omega)

theorem matchContainers_quote_not_blank (b : List Char) (cs : List Container) (c : Cur) (p : Nat)
    (hq : cs[p]? = some .quote) (hm : p < (matchContainers b cs c 0).2) :
    blankAt b (matchContainers b (cs.take p) c 0).1 = false := by
  have hsp := matchContainers_take_split b p cs c 0 (by omega)
  have hdrop : ∃ rest, cs.drop p = .quote :: rest := by
    have hhead : (cs.drop p).head? = some .quote := by rw [List.head?_drop]; exact hq
    cases hd : cs.drop p with
    | nil => simp [hd] at hhead
    | cons x xs =>
      rw [hd] at hhead; simp at hhead; exact ⟨xs, by rw [hhead]⟩
  obtain ⟨rest, hrest⟩ := hdrop
  rw [hsp.2, hrest] at hm
  unfold matchContainers at hm
  dsimp only at hm
  split at hm
  · rename_i hcond
    have hgt : b[(nonspace b (matchContainers b (cs.take p) c 0).1).1]? = some '>' := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      exact hcond.2
    exact blankAt_false_of_char b _ '>' hgt
  · omega

theorem blankAt_of_drop_blank (b : List Char) (c : Cur) (hc : c.pos ≤ b.length) (h : blankAt b c = true) :
    ∀ c', c.pos ≤ c'.pos → c'.pos ≤ b.length → blankAt b c' = true := by
  intro c' hle hc'
  rw [blankAt_iff_drop_all b c hc, List.all_eq_true] at h
  rw [blankAt_iff_drop_all b c' hc', List.all_eq_true]
  intro ch hmem
  have hsub : b.drop c'.pos = (b.drop c.pos).drop (c'.pos - c.pos) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hsub] at hmem
  exact h ch (List.mem_of_mem_drop hmem)

theorem advCols_pos_le (b : List Char) : ∀ (n : Nat) (c : Cur), c.pos ≤ b.length → (advCols b n c).pos ≤ b.length
  | 0, _, hc => hc
  | n + 1, c, hc => by
    unfold advCols
    split
    · rename_i hget
      have hlt : c.pos < b.length := (List.getElem?_eq_some_iff.mp hget).1
      split
      · exact advCols_pos_le b n _ (by dsimp; omega)
      · exact advCols_pos_le b n _ hc
    · rename_i hget
      have hlt : c.pos < b.length := (List.getElem?_eq_some_iff.mp hget).1
      exact advCols_pos_le b n _ (by dsimp; omega)
    · exact hc

theorem matchContainers_cur_le (b : List Char) :
    ∀ (cs : List Container) (c : Cur) (m : Nat), c.pos ≤ b.length → (matchContainers b cs c m).1.pos ≤ b.length
  | [], _, _, hc => hc
  | .quote :: rest, c, m, hc => by
    unfold matchContainers; dsimp only; split
    · rename_i hcond
      have hgt : b[(nonspace b c).1]? = some '>' := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond; exact hcond.2
      have hlt : (nonspace b c).1 < b.length := (List.getElem?_eq_some_iff.mp hgt).1
      have hc1 : (advBytes (toNonspace b c) 1).pos ≤ b.length := by simp [advBytes, toNonspace]; omega
      apply matchContainers_cur_le b rest _ (m + 1)
      split
      · exact advCols_pos_le b 1 _ hc1
      · exact hc1
    · exact hc
  | .list _ :: rest, c, m, hc => matchContainers_cur_le b rest c (m + 1) hc
  | .item w e :: rest, c, m, hc => by
    unfold matchContainers; split
    · exact hc
    · split
      · exact matchContainers_cur_le b rest _ (m + 1) (advCols_pos_le b w c hc)
      · split
        · exact matchContainers_cur_le b rest _ (m + 1) (nonspace_le b c hc)
        · exact hc

private theorem leafStep_cs_eq (b : List Char) (st : State) (c : Cur) :
    (∀ st', leafStep b st c = .inl (some st') → st'.containers = st.containers) ∧
    (∀ st', leafStep b st c = .inr st' → st'.containers = st.containers) := by
  constructor <;> intro st' h <;> unfold leafStep at h <;> cases hlf : st.leaf <;> simp only [hlf] at h
  all_goals try split at h
  all_goals try split at h
  all_goals try simp at h
  all_goals rw [← h]

theorem matchContainers_cur_mono (b : List Char) :
    ∀ (cs : List Container) (c : Cur) (m : Nat), c.pos ≤ (matchContainers b cs c m).1.pos
  | [], c, _ => Nat.le_refl _
  | .quote :: rest, c, m => by
    unfold matchContainers; dsimp only; split
    · have h1 := quote_cursor_gt b c
      exact Nat.le_trans (Nat.le_of_lt h1) (matchContainers_cur_mono b rest _ (m + 1))
    · exact Nat.le_refl _
  | .list _ :: rest, c, m => matchContainers_cur_mono b rest c (m + 1)
  | .item w e :: rest, c, m => by
    unfold matchContainers; split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_trans (advCols_ge b w c) (matchContainers_cur_mono b rest _ (m + 1))
      · split
        · exact Nat.le_trans (nonspace_ge b c) (matchContainers_cur_mono b rest (toNonspace b c) (m + 1))
        · exact Nat.le_refl _

theorem makeRoom_len_le_matched (l : Line) (item : Option ListKind) (hlok : LOK l) (hu : l.unmatched = true) :
    (l.makeRoom item).state.containers.length ≤ l.matched := by
  unfold Line.makeRoom Line.closeUnmatched
  simp only [hu, ↓reduceIte, length_setLastEmptyFalse]
  have hml := hlok.1 hu
  cases hgl : (l.state.containers.take l.matched).getLast? with
  | none => simp [List.length_take]; omega
  | some c =>
    cases c with
    | list k =>
      by_cases hne : (some k != item) = true
      · simp only [hne, ↓reduceIte, List.length_dropLast, List.length_take]; omega
      · simp only [hne, Bool.false_eq_true, ↓reduceIte, List.length_take]; omega
    | _ => simp [List.length_take]; omega

theorem openBlocks_kept_le_matched (b : List Char) (lc : Bool) (l : Line) (c : Cur) (ml : Bool)
    (hlok : LOK l) (hu : l.unmatched = true) (hlc : lc = false ∨ blankAt b c = true) :
    (openBlocks b lc l c ml false false).1.containers.length -
      (openBlocks b lc l c ml false false).2.countP isPush ≤ l.matched := by
  have hmk := fun item => makeRoom_len_le_matched l item hlok hu
  have hrcp := fun item => countP_isPush_closes _ (roomEvents_close l item)
  have hfin :
      let at_ := (nonspace b c).1
      let blank := at_ == b.length
      let r : State × List Event :=
        if !false && lc && !blank then ((l.setLeaf (l.state.leaf.feed (b.drop at_))).state, [.paraLine at_ b.length])
        else if false && !blank then ((l.setLeaf (l.state.leaf.feed (b.drop at_))).state, [.paraLine at_ b.length])
        else
          let pre := l.closeEvents
          let l1 := l.closeUnmatched
          if blank then (l1.state, pre)
          else (((l1.makeRoom none).setLeaf (.para (Defs.start.feed (b.drop at_)))).state,
            pre ++ l1.roomEvents none ++ [.para at_ b.length])
      r.1.containers.length - r.2.countP isPush ≤ l.matched := by
    dsimp only
    have h1 : (!false && lc && !((nonspace b c).1 == b.length)) = false := by
      rcases hlc with rfl | hb
      · simp
      · unfold blankAt at hb; simp [hb]
    simp only [h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split
    · simp only [countP_isPush_closes _ (closeEvents_close l), Nat.sub_zero, Line.closeUnmatched, hu, ↓reduceIte,
        List.length_take]
      omega
    · simp only [Line.setLeaf, countP_isPush_append, countP_isPush_closes _ (closeEvents_close l),
        countP_isPush_closes _ (roomEvents_close _ _), List.countP_cons, List.countP_nil, isPush,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
      have : l.closeUnmatched.makeRoom none = l.makeRoom none := by
        unfold Line.makeRoom Line.closeUnmatched; simp [hu]
      rw [this]
      exact hmk none
  unfold openBlocks
  dsimp only
  split
  · split
    · simp only [Line.setLeaf, countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
      exact hmk none
    · simpa only [apply_ite Prod.fst, apply_ite Prod.snd] using hfin
  · split
    · have hlok1 : LOK ((l.makeRoom none).push .quote) :=
        lok_push _ .quote (lok_makeRoom l none hlok) (makeRoom_unmatched l none)
      have hrec := openBlocks_kept_go b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true hlok1
        (fun _ => ⟨makeRoom_unmatched l none, by simp [Line.push, LastQI]⟩)
      unfold KeptSpec at hrec
      have hrec_eq : (openBlocks b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true).1.containers.length -
          (openBlocks b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true).2.countP isPush =
          (l.makeRoom none).state.containers.length + 1 := by
        rw [hrec.2.2.1 rfl]; simp [Line.push]
      have hrec1 := hrec.1; have hmk0 := hmk none
      simp only [countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush, ↓reduceIte, Nat.zero_add]
      omega
    · split
      · simp only [countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush, Bool.false_eq_true,
          ↓reduceIte, Nat.add_zero, Nat.sub_zero]
        exact hmk none
      · split
        · simp only [Line.setLeaf, countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush,
            Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
          exact hmk none
        · split
          · simp only [countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush, Bool.false_eq_true,
              ↓reduceIte, Nat.add_zero, Nat.sub_zero]
            exact hmk none
          · simp only [Line.setLeaf, countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush,
              Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
            exact hmk none
          · split
            · split
              · simp only [countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush, Bool.false_eq_true,
                  ↓reduceIte, Nat.add_zero, Nat.sub_zero]
                exact hmk none
              · simp only [Line.setLeaf, countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush,
                  Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
                exact hmk none
            · split
              · rename_i hset; simp at hset
              · split
                · simp only [countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush, Bool.false_eq_true,
                    ↓reduceIte, Nat.add_zero, Nat.sub_zero]
                  exact hmk none
                · cases hlm : listMarker b c false with
                  | none => simpa only [apply_ite Prod.fst, apply_ite Prod.snd] using hfin
                  | some m =>
                    dsimp only
                    let l' := l.makeRoom (some m.kind)
                    let fresh := l'.state.containers.getLast? != some (.list m.kind)
                    let l'' := if fresh then l'.push (.list m.kind) else l'
                    let l3 := l''.push (.item m.width true)
                    have hu'' : l''.unmatched = false := by
                      simp only [l'']; split <;> exact makeRoom_unmatched l (some m.kind)
                    have hlok'' : LOK l'' := by
                      simp only [l'']; split
                      · exact lok_push l' (.list m.kind) (lok_makeRoom l (some m.kind) hlok) (makeRoom_unmatched l (some m.kind))
                      · exact lok_makeRoom l (some m.kind) hlok
                    have hlok3 : LOK l3 := lok_push l'' (.item m.width true) hlok'' hu''
                    have hrec := openBlocks_kept_go b lc l3 m.cur false false true hlok3
                      (fun _ => ⟨hu'', by simp [l3, Line.push, LastQI]⟩)
                    unfold KeptSpec at hrec
                    have hrec_eq := hrec.2.2.1 rfl
                    have hrec1 := hrec.1; have hmk0 := hmk (some m.kind)
                    dsimp only [l3, l'', l', fresh] at hrec_eq hrec1
                    by_cases hfr : ((l.makeRoom (some m.kind)).state.containers.getLast? != some (.list m.kind)) = true
                    · simp only [hfr, ↓reduceIte, Line.push, List.length_append, List.length_singleton] at hrec_eq hrec1 ⊢
                      simp only [countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush, ↓reduceIte]
                      omega
                    · simp only [hfr, Bool.false_eq_true, ↓reduceIte, Line.push, List.length_append, List.length_singleton] at hrec_eq hrec1 ⊢
                      simp only [countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush, ↓reduceIte]
                      omega

theorem kept_le_matched_or_lazy (st : State) (b : List Char) :
    let (c, matched) := matchContainers b st.containers ⟨0, 0, false⟩ 0
    let K := (step st b).containers.length - (events st b).countP isPush
    K ≤ matched ∨ (st.leaf.isPara = true ∧ blankAt b c = false) := by
  unfold step events advance
  dsimp only
  generalize hmc : matchContainers b st.containers ⟨0, 0, false⟩ 0 = mc
  rcases mc with ⟨c, matched⟩
  dsimp only
  have hmc_le : matched ≤ st.containers.length := by
    have := matchContainers_le b st.containers ⟨0, 0, false⟩ 0
    rw [hmc] at this; dsimp only at this; omega
  by_cases hall : (matched == st.containers.length) = true
  · have hmeq : matched = st.containers.length := by simpa [beq_iff_eq] using hall
    have h := advance_kept st b
    unfold step events advance at h
    rw [hmc] at h
    dsimp only at h
    left; omega
  · simp only [hall, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, Bool.false_and]
    by_cases hpara : st.leaf.isPara = true ∧ blankAt b c = false
    · right; exact hpara
    · left
      have hlc : st.leaf.isPara = false ∨ blankAt b c = true := by
        cases hp : st.leaf.isPara
        · left; rfl
        · right
          cases hb : blankAt b c
          · exfalso; exact hpara ⟨hp, hb⟩
          · rfl
      exact openBlocks_kept_le_matched b st.leaf.isPara ⟨st, matched, true⟩ c st.leaf.isPara
        ⟨fun _ => hmc_le, fun h => by simp at h⟩ rfl hlc

theorem contentAt_quote_of_kept (lines : List (List Char)) (p j : Nat) (hj : j < lines.length)
    (hp : p < kept lines j) (hq : (stateBefore lines j).containers[p]? = some .quote) :
    contentAt lines p j = true := by
  unfold contentAt
  generalize hst : stateBefore lines j = st at hq ⊢
  generalize hb : textOf lines j = b
  have hklm := kept_le_matched_or_lazy st b
  dsimp only at hklm
  have hkeq : kept lines j = (step st b).containers.length - (events st b).countP isPush := by
    unfold kept eventsAt step events; rw [stateAfter_step lines j hj, hst, hb]; rfl
  rw [hkeq] at hp
  rcases hklm with hle | ⟨_, hnb⟩
  · have hnb := matchContainers_quote_not_blank b st.containers ⟨0, 0, false⟩ p hq (by omega)
    simp [hnb]
  · by_cases hm : (matchContainers b (st.containers.take p) ⟨0, 0, false⟩ 0).2 = p
    · have hcur : (matchContainers b (st.containers.take p) ⟨0, 0, false⟩ 0).1.pos ≤
          (matchContainers b st.containers ⟨0, 0, false⟩ 0).1.pos := by
        by_cases hmp : p ≤ (matchContainers b st.containers ⟨0, 0, false⟩ 0).2
        · have hsp := matchContainers_take_split b p st.containers ⟨0, 0, false⟩ 0 (by omega)
          rw [Nat.zero_add] at hsp
          have hcur' := matchContainers_cur_mono b (st.containers.drop p)
            (matchContainers b (st.containers.take p) ⟨0, 0, false⟩ 0).1 p
          rw [← hsp.2] at hcur'; exact hcur'
        · exfalso
          have hstop : ∀ (k : Nat) (cs : List Container) (c : Cur) (m : Nat),
              (matchContainers b cs c m).2 < m + k →
              (matchContainers b (cs.take k) c m).2 = (matchContainers b cs c m).2 := by
            intro k
            induction k with
            | zero => intro cs c m h; have := matchContainers_ge b cs c m; omega
            | succ k ih =>
              intro cs c m h
              cases cs with
              | nil => simp [matchContainers]
              | cons x rest =>
                simp only [List.take_succ_cons]
                cases x with
                | quote =>
                  unfold matchContainers at h ⊢; dsimp only at h ⊢; split at h
                  · rename_i hc; simp only [hc, ↓reduceIte]
                    exact ih rest _ (m + 1) (by omega)
                  · rename_i hc; simp only [hc]; rfl
                | list _ =>
                  unfold matchContainers at h ⊢
                  exact ih rest c (m + 1) (by omega)
                | item w e =>
                  unfold matchContainers at h ⊢; split at h
                  · rename_i h1; simp only [h1]; rfl
                  · rename_i h1; simp only [h1]
                    split at h
                    · rename_i h2; simp only [h2, ↓reduceIte]
                      exact ih rest _ (m + 1) (by omega)
                    · rename_i h2; simp only [h2, ↓reduceIte]
                      split at h
                      · rename_i h3; simp only [h3, ↓reduceIte]
                        exact ih rest _ (m + 1) (by omega)
                      · rename_i h3; simp only [h3]; rfl
          have := hstop p st.containers ⟨0, 0, false⟩ 0 (by omega)
          omega
      have hnb' : blankAt b (matchContainers b (st.containers.take p) ⟨0, 0, false⟩ 0).1 = false := by
        cases hbl : blankAt b (matchContainers b (st.containers.take p) ⟨0, 0, false⟩ 0).1
        · rfl
        · exfalso
          have hle1 := matchContainers_cur_le b (st.containers.take p) ⟨0, 0, false⟩ 0 (Nat.zero_le _)
          have hle2 := matchContainers_cur_le b st.containers ⟨0, 0, false⟩ 0 (Nat.zero_le _)
          have := blankAt_of_drop_blank b _ hle1 hbl _ hcur hle2
          rw [this] at hnb; exact Bool.noConfusion hnb
      simp [hnb']
    · simp [hm]

theorem kept_zero_quote_ne (lines : List (List Char)) (j : Nat) (hj : j < lines.length)
    (hk : kept lines j = 0) (hq : (stateBefore lines j).containers[0]? = some .quote) :
    (stateAfter lines j).containers[0]? ≠ some .quote := by
  intro hq'
  unfold kept eventsAt at hk
  rw [stateAfter_step lines j hj] at hk hq'
  generalize hst : stateBefore lines j = st at hk hq hq'
  generalize hb : textOf lines j = b at hk hq'
  cases hcs : st.containers with
  | nil => rw [hcs] at hq; simp at hq
  | cons c0 rest =>
    rw [hcs] at hq; simp at hq; subst hq
    unfold step advance at hk hq'
    dsimp only at hk hq'
    rw [hcs] at hk hq'
    unfold matchContainers at hk hq'
    dsimp only at hk hq'
    by_cases hcond : (decide (indentOf b ⟨0, 0, false⟩ ≤ 3) && b[(nonspace b ⟨0, 0, false⟩).1]? == some '>') = true
    · simp only [hcond, ↓reduceIte] at hk hq'
      -- matched ≥ 1! Since c0 = .quote, makeRoom never pops index 0, so kept ≥ 1!
      have hge1 : 1 ≤ (matchContainers b rest
          (if peekSpace b (advBytes (toNonspace b ⟨0, 0, false⟩) 1) then
            advCols b 1 (advBytes (toNonspace b ⟨0, 0, false⟩) 1)
          else advBytes (toNonspace b ⟨0, 0, false⟩) 1) 1).2 :=
        matchContainers_ge b rest _ 1
      -- Prove kept ≥ 1 directly:
      have hml : (matchContainers b rest
          (if peekSpace b (advBytes (toNonspace b ⟨0, 0, false⟩) 1) then
            advCols b 1 (advBytes (toNonspace b ⟨0, 0, false⟩) 1)
          else advBytes (toNonspace b ⟨0, 0, false⟩) 1) 1).2 ≤ rest.length + 1 := by
        have := matchContainers_le b rest
          (if peekSpace b (advBytes (toNonspace b ⟨0, 0, false⟩) 1) then
            advCols b 1 (advBytes (toNonspace b ⟨0, 0, false⟩) 1)
          else advBytes (toNonspace b ⟨0, 0, false⟩) 1) 1
        omega
      generalize hmc : matchContainers b rest
          (if peekSpace b (advBytes (toNonspace b ⟨0, 0, false⟩) 1) then
            advCols b 1 (advBytes (toNonspace b ⟨0, 0, false⟩) 1)
          else advBytes (toNonspace b ⟨0, 0, false⟩) 1) 1 = mc at hk hq' hge1 hml
      rcases mc with ⟨c1, m1⟩
      dsimp only at hk hq' hge1 hml
      have hmk1 : ∀ (l : Line) (item : Option ListKind),
          LOK l → (l.unmatched = true → 1 ≤ l.matched) → l.state.containers[0]? = some .quote →
          1 ≤ (l.makeRoom item).state.containers.length := by
        intro l item hlok hm1 h0
        unfold Line.makeRoom Line.closeUnmatched
        rw [length_setLastEmptyFalse]
        by_cases hu : l.unmatched = true
        · simp only [hu, ↓reduceIte]
          have hml_u := hlok.1 hu; have hm1_u := hm1 hu
          have hlen : 1 ≤ (l.state.containers.take l.matched).length := by
            have : 1 ≤ l.state.containers.length := by
              cases h : l.state.containers with
              | nil => rw [h] at h0; simp at h0
              | cons _ _ => simp
            rw [List.length_take]; omega
          have h0' : (l.state.containers.take l.matched)[0]? = some .quote := by
            rw [List.getElem?_take_of_lt (by omega)]; exact h0
          cases hgl : (l.state.containers.take l.matched).getLast? with
          | none => exact hlen
          | some x =>
            cases x with
            | list k =>
              by_cases hne : (some k != item) = true
              · simp only [hne, ↓reduceIte, List.length_dropLast]
                have hne1 : (l.state.containers.take l.matched).length ≠ 1 := by
                  intro h1
                  cases ht : l.state.containers.take l.matched with
                  | nil => rw [ht] at h1; simp at h1
                  | cons y ys =>
                    rw [ht] at h1 hgl h0'; simp at h1; subst h1
                    simp at hgl h0'; rw [h0'] at hgl; simp at hgl
                omega
              · simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hlen
            | _ => exact hlen
        · simp only [hu, Bool.false_eq_true, ↓reduceIte]
          have hlen : 1 ≤ l.state.containers.length := by
            cases h : l.state.containers with
            | nil => rw [h] at h0; simp at h0
            | cons _ _ => simp
          cases hgl : l.state.containers.getLast? with
          | none => exact hlen
          | some x =>
            cases x with
            | list k =>
              by_cases hne : (some k != item) = true
              · simp only [hne, ↓reduceIte, List.length_dropLast]
                have hne1 : l.state.containers.length ≠ 1 := by
                  intro h1
                  cases ht : l.state.containers with
                  | nil => rw [ht] at h1; simp at h1
                  | cons y ys =>
                    rw [ht] at h1 hgl h0; simp at h1; subst h1
                    simp at hgl h0; rw [h0] at hgl; simp at hgl
                omega
              · simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hlen
            | _ => exact hlen
      have hob_ge1 : ∀ (l : Line) (c : Cur) (lc ml pt : Bool),
          LOK l → (l.unmatched = true → 1 ≤ l.matched) → l.state.containers[0]? = some .quote →
          1 ≤ (openBlocks b lc l c ml pt false).1.containers.length -
              (openBlocks b lc l c ml pt false).2.countP isPush := by
        intro l c lc ml pt hlok hm1 h0
        have hrcp := fun item => countP_isPush_closes _ (roomEvents_close l item)
        have hlen0 : 1 ≤ l.state.containers.length := by
          cases h : l.state.containers with
          | nil => rw [h] at h0; simp at h0
          | cons _ _ => simp
        have hfin1 :
            let at_ := (nonspace b c).1
            let blank := at_ == b.length
            let r : State × List Event :=
              if !false && lc && !blank then ((l.setLeaf (l.state.leaf.feed (b.drop at_))).state, [.paraLine at_ b.length])
              else if pt && !blank then ((l.setLeaf (l.state.leaf.feed (b.drop at_))).state, [.paraLine at_ b.length])
              else
                let pre := l.closeEvents
                let l1 := l.closeUnmatched
                if blank then (l1.state, pre)
                else (((l1.makeRoom none).setLeaf (.para (Defs.start.feed (b.drop at_)))).state,
                  pre ++ l1.roomEvents none ++ [.para at_ b.length])
            1 ≤ r.1.containers.length - r.2.countP isPush := by
          dsimp only
          split
          · simp only [Line.setLeaf, List.countP_cons, List.countP_nil, isPush, Bool.false_eq_true, ↓reduceIte]
            exact hlen0
          · split
            · simp only [Line.setLeaf, List.countP_cons, List.countP_nil, isPush, Bool.false_eq_true, ↓reduceIte]
              exact hlen0
            · split
              · simp only [countP_isPush_closes _ (closeEvents_close l), Nat.sub_zero, Line.closeUnmatched]
                split
                · rename_i hu; rw [List.length_take]; have := hlok.1 hu; have := hm1 hu; omega
                · exact hlen0
              · simp only [Line.setLeaf, countP_isPush_append, countP_isPush_closes _ (closeEvents_close l),
                  countP_isPush_closes _ (roomEvents_close _ _), List.countP_cons, List.countP_nil, isPush,
                  Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
                have hcu : l.closeUnmatched.makeRoom none = l.makeRoom none := by
                  unfold Line.makeRoom Line.closeUnmatched; split <;> simp [*]
                rw [hcu]
                exact hmk1 l none hlok hm1 h0
        unfold openBlocks; dsimp only
        split
        · split
          · simp only [Line.setLeaf, countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush,
              Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
            exact hmk1 l none hlok hm1 h0
          · simpa only [apply_ite Prod.fst, apply_ite Prod.snd] using hfin1
        · split
          · have hlok1 := lok_push _ .quote (lok_makeRoom l none hlok) (makeRoom_unmatched l none)
            have hrec := openBlocks_kept_go b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true hlok1
              (fun _ => ⟨makeRoom_unmatched l none, by simp [Line.push, LastQI]⟩)
            unfold KeptSpec at hrec
            have hrec_eq : (openBlocks b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true).1.containers.length -
                (openBlocks b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true).2.countP isPush =
                (l.makeRoom none).state.containers.length + 1 := by
              rw [hrec.2.2.1 rfl]; simp [Line.push]
            have hrec1 := hrec.1; have hm := hmk1 l none hlok hm1 h0
            simp only [countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush, ↓reduceIte, Nat.zero_add]
            omega
          · split
            · simp only [countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush, Bool.false_eq_true,
                ↓reduceIte, Nat.add_zero, Nat.sub_zero]
              exact hmk1 l none hlok hm1 h0
            · split
              · simp only [Line.setLeaf, countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush,
                  Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
                exact hmk1 l none hlok hm1 h0
              · split
                · simp only [countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush, Bool.false_eq_true,
                    ↓reduceIte, Nat.add_zero, Nat.sub_zero]
                  exact hmk1 l none hlok hm1 h0
                · simp only [Line.setLeaf, countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush,
                    Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
                  exact hmk1 l none hlok hm1 h0
                · split
                  · split
                    · simp only [countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush,
                        Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
                      exact hmk1 l none hlok hm1 h0
                    · simp only [Line.setLeaf, countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush,
                        Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
                      exact hmk1 l none hlok hm1 h0
                  · split
                    · simp only [Line.setLeaf, List.countP_cons, List.countP_nil, isPush, Bool.false_eq_true,
                        ↓reduceIte, Nat.add_zero, Nat.sub_zero]
                      exact hlen0
                    · split
                      · simp only [countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush,
                          Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
                        exact hmk1 l none hlok hm1 h0
                      · cases hlm : listMarker b c pt with
                        | none => simpa only [apply_ite Prod.fst, apply_ite Prod.snd] using hfin1
                        | some m =>
                          dsimp only
                          let l' := l.makeRoom (some m.kind)
                          let fresh := l'.state.containers.getLast? != some (.list m.kind)
                          let l'' := if fresh then l'.push (.list m.kind) else l'
                          let l3 := l''.push (.item m.width true)
                          have hu'' : l''.unmatched = false := by
                            simp only [l'']; split <;> exact makeRoom_unmatched l (some m.kind)
                          have hlok'' : LOK l'' := by
                            simp only [l'']; split
                            · exact lok_push l' (.list m.kind) (lok_makeRoom l (some m.kind) hlok) (makeRoom_unmatched l (some m.kind))
                            · exact lok_makeRoom l (some m.kind) hlok
                          have hlok3 : LOK l3 := lok_push l'' (.item m.width true) hlok'' hu''
                          have hrec := openBlocks_kept_go b lc l3 m.cur false false true hlok3
                            (fun _ => ⟨hu'', by simp [l3, Line.push, LastQI]⟩)
                          unfold KeptSpec at hrec
                          have hrec_eq := hrec.2.2.1 rfl
                          have hrec1 := hrec.1; have hm := hmk1 l (some m.kind) hlok hm1 h0
                          dsimp only [l3, l'', l', fresh] at hrec_eq hrec1
                          by_cases hfr : ((l.makeRoom (some m.kind)).state.containers.getLast? != some (.list m.kind)) = true
                          · simp only [hfr, ↓reduceIte, Line.push, List.length_append, List.length_singleton] at hrec_eq hrec1 ⊢
                            simp only [countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush, ↓reduceIte]
                            omega
                          · simp only [hfr, Bool.false_eq_true, ↓reduceIte, Line.push, List.length_append, List.length_singleton] at hrec_eq hrec1 ⊢
                            simp only [countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush, ↓reduceIte]
                            omega
      have hle_cp := countP_isPush_leafEvents b st c1
      cases hc : (if (m1 == (Container.quote :: rest).length) = true then leafStep b st c1 else Sum.inr st) with
      | inl opt =>
        rw [hc] at hk
        cases opt with
        | none =>
          have hcp0 : (if (m1 == (Container.quote :: rest).length) = true then leafEvents b st c1 else []).countP isPush = 0 := by
            split; exact hle_cp; rfl
          dsimp only at hk
          rw [hcp0] at hk
          simp only [Nat.sub_zero, hcs, List.length_cons] at hk
          omega
        | some st' =>
          have hcp0 : (if (m1 == (Container.quote :: rest).length) = true then leafEvents b st c1 else []).countP isPush = 0 := by
            split; exact hle_cp; rfl
          have hcs_eq : st'.containers = st.containers := by
            split at hc
            · exact (leafStep_cs_eq b st c1).1 st' hc
            · simp at hc
          dsimp only at hk
          rw [hcp0] at hk
          simp only [Nat.sub_zero, hcs_eq, hcs, List.length_cons] at hk
          omega
      | inr st' =>
        rw [hc] at hk
        have hcs_eq : st'.containers = st.containers := by
          split at hc
          · exact (leafStep_cs_eq b st c1).2 st' hc
          · simp at hc; rw [← hc]
        have hcp0 : (if (m1 == (Container.quote :: rest).length) = true then leafEvents b st c1 else []).countP isPush = 0 := by
          split; exact hle_cp; rfl
        simp only [countP_isPush_append, hcp0, Nat.zero_add] at hk
        have hge := hob_ge1 ⟨st', m1, true⟩ c1 (!(m1 == (Container.quote :: rest).length) && st'.leaf.isPara)
          st'.leaf.isPara ((m1 == (Container.quote :: rest).length) && st'.leaf.isPara)
          ⟨fun _ => by rw [hcs_eq, hcs]; exact hml, fun h => by simp at h⟩ (fun _ => hge1)
          (by rw [hcs_eq, hcs]; rfl)
        omega
    · -- Quote did NOT match! So indent > 3 or b[at_]? ≠ some '>'!
      simp only [hcond] at hk hq'
      have h0ne : (0 == (Container.quote :: rest).length) = false := by simp
      simp only [h0ne, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, Bool.false_and, List.nil_append] at hk hq'
      -- Now openBlocks is called with l = ⟨st, 0, true⟩, c = ⟨0, 0, false⟩, op = false, pt = false
      -- And kept = 0 means finish did NOT take the lazy paraLine branch (which would keep st.containers.length ≥ 1!)
      -- And the quote branch CANNOT fire because ¬(indent ≤ 3 ∧ b[at_]? = some '>')!
      -- Every other branch has containers[0]? ≠ some .quote!
      have hmk0 : ∀ item, (Line.makeRoom ⟨st, 0, true⟩ item).state.containers = [] := by
        intro item; simp [Line.makeRoom, Line.closeUnmatched, setLastEmptyFalse]
      have hcu0 : (Line.closeUnmatched ⟨st, 0, true⟩).state.containers = [] := by
        simp [Line.closeUnmatched]
      have hfin0 : ∀ (l : Line) (lc : Bool),
          l.unmatched = true → l.matched = 0 → l.state.containers = .quote :: rest →
          let at_ := (nonspace b ⟨0, 0, false⟩).1
          let blank := at_ == b.length
          let r : State × List Event :=
            if !false && lc && !blank then ((l.setLeaf (l.state.leaf.feed (b.drop at_))).state, [.paraLine at_ b.length])
            else if false && !blank then ((l.setLeaf (l.state.leaf.feed (b.drop at_))).state, [.paraLine at_ b.length])
            else
              let pre := l.closeEvents
              let l1 := l.closeUnmatched
              if blank then (l1.state, pre)
              else (((l1.makeRoom none).setLeaf (.para (Defs.start.feed (b.drop at_)))).state,
                pre ++ l1.roomEvents none ++ [.para at_ b.length])
          r.1.containers.length - r.2.countP isPush = 0 → r.1.containers[0]? ≠ some .quote := by
        intro l lc hu hm hcs'
        dsimp only
        split
        · simp only [Line.setLeaf, List.countP_cons, List.countP_nil, isPush, Bool.false_eq_true, ↓reduceIte,
            hcs', List.length_cons]
          intro h; omega
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          split
          · intro _; simp [Line.closeUnmatched, hu, hm]
          · intro _; simp [Line.setLeaf, Line.makeRoom, Line.closeUnmatched, hu, hm, setLastEmptyFalse]
      unfold openBlocks at hk hq'
      dsimp only at hk hq'
      split at hk
      · rename_i hind
        simp only [hind, ↓reduceIte] at hq'
        split at hk
        · rename_i h2; simp only [h2, ↓reduceIte, Line.setLeaf, hmk0] at hq'; simp at hq'
        · rename_i h2; simp only [h2] at hq'
          exact hfin0 ⟨st, 0, true⟩ st.leaf.isPara rfl rfl hcs hk hq'
      · rename_i hind
        simp only [hind, ↓reduceIte] at hq'
        have hnq : (b.drop (nonspace b ⟨0, 0, false⟩).1).head? ≠ some '>' := by
          intro hhd
          rw [List.head?_drop] at hhd
          apply hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          exact ⟨by omega, hhd⟩
        simp only [hnq, ↓reduceDIte] at hk hq'
        split at hq'
        · simp [hmk0] at hq'
        · rename_i h1; simp only [h1] at hk
          split at hq'
          · simp [Line.setLeaf, hmk0] at hq'
          · rename_i h2; simp only [h2] at hk
            split at hq'
            · simp [hmk0] at hq'
            · simp [Line.setLeaf, hmk0] at hq'
            · rename_i h3; simp only [h3] at hk
              split at hq'
              · split at hq' <;> simp [Line.setLeaf, hmk0] at hq'
              · rename_i h4; simp only [h4] at hk
                split at hq'
                · rename_i hset; simp at hset
                · rename_i h5; simp only [h5] at hk
                  split at hq'
                  · simp [hmk0] at hq'
                  · rename_i h6; simp only [h6] at hk
                    cases hlm : listMarker b ⟨0, 0, false⟩ false with
                    | none =>
                      rw [hlm] at hk hq'
                      exact hfin0 ⟨st, 0, true⟩ st.leaf.isPara rfl rfl hcs hk hq'
                    | some m =>
                      rw [hlm] at hk hq'
                      dsimp only at hq'
                      -- Here l' has containers = [], so fresh = true, l3 has [.list m.kind, .item m.width true]
                      -- And openBlocks_kept_go with op = true preserves index 0 = .list m.kind ≠ .quote!
                      have hfresh : ((Line.makeRoom ⟨st, 0, true⟩ (some m.kind)).state.containers.getLast? != some (.list m.kind)) = true := by
                        simp [hmk0]
                      simp only [hfresh, ↓reduceIte] at hq'
                      let l3 := ((Line.makeRoom ⟨st, 0, true⟩ (some m.kind)).push (.list m.kind)).push (.item m.width true)
                      have hlok3 : LOK l3 :=
                        lok_push _ (.item m.width true)
                          (lok_push _ (.list m.kind) (lok_makeRoom _ (some m.kind) ⟨fun _ => Nat.zero_le _, fun h => by simp at h⟩) (makeRoom_unmatched _ (some m.kind)))
                          (makeRoom_unmatched _ (some m.kind))
                      have hrec := openBlocks_kept_go b st.leaf.isPara l3 m.cur false false true hlok3
                        (fun _ => ⟨makeRoom_unmatched _ (some m.kind), by simp [l3, Line.push, LastQI]⟩)
                      unfold KeptSpec at hrec
                      have hlen3 : l3.state.containers.length = 2 := by simp [l3, Line.push, hmk0]
                      have h0lt : 0 < (openBlocks b st.leaf.isPara l3 m.cur false false true).1.containers.length -
                          (openBlocks b st.leaf.isPara l3 m.cur false false true).2.countP isPush := by
                        rw [hrec.2.2.1 rfl, hlen3]; omega
                      have h0 := hrec.2.2.2 0 h0lt
                      dsimp only [l3] at h0
                      rw [hq'] at h0
                      simp [Line.push, hmk0, cKey] at h0

theorem kept_zero_list_ne (lines : List (List Char)) (j : Nat) (hj : j < lines.length) (K : ListKind)
    (hk : kept lines j = 0) (hl : (stateBefore lines j).containers[0]? = some (.list K)) :
    (stateAfter lines j).containers[0]? ≠ some (.list K) := by
  intro hl'
  unfold kept eventsAt at hk
  rw [stateAfter_step lines j hj] at hk hl'
  generalize hst : stateBefore lines j = st at hk hl hl'
  generalize hb : textOf lines j = b at hk hl'
  cases hcs : st.containers with
  | nil => rw [hcs] at hl; simp at hl
  | cons c0 rest =>
    rw [hcs] at hl; simp at hl; subst hl
    unfold step advance at hk hl'
    dsimp only at hk hl'
    rw [hcs] at hk hl'
    unfold matchContainers at hk hl'
    -- .list K ALWAYS matches at index 0, so matched ≥ 1!
    have hge1 : 1 ≤ (matchContainers b rest ⟨0, 0, false⟩ 1).2 := matchContainers_ge b rest _ 1
    have hml : (matchContainers b rest ⟨0, 0, false⟩ 1).2 ≤ rest.length + 1 := by
      have := matchContainers_le b rest ⟨0, 0, false⟩ 1
      omega
    generalize hmc : matchContainers b rest ⟨0, 0, false⟩ 1 = mc at hk hl' hge1 hml
    rcases mc with ⟨c1, m1⟩
    dsimp only at hk hl' hge1 hml
    have hle_cp := countP_isPush_leafEvents b st c1
    cases hc : (if (m1 == (Container.list K :: rest).length) = true then leafStep b st c1 else Sum.inr st) with
    | inl opt =>
      rw [hc] at hk
      cases opt with
      | none =>
        have hcp0 : (if (m1 == (Container.list K :: rest).length) = true then leafEvents b st c1 else []).countP isPush = 0 := by
          split; exact hle_cp; rfl
        dsimp only at hk
        rw [hcp0] at hk
        simp only [Nat.sub_zero, hcs, List.length_cons] at hk
        omega
      | some st' =>
        have hcp0 : (if (m1 == (Container.list K :: rest).length) = true then leafEvents b st c1 else []).countP isPush = 0 := by
          split; exact hle_cp; rfl
        have hcs_eq : st'.containers = st.containers := by
          split at hc
          · exact (leafStep_cs_eq b st c1).1 st' hc
          · simp at hc
        dsimp only at hk
        rw [hcp0] at hk
        simp only [Nat.sub_zero, hcs_eq, hcs, List.length_cons] at hk
        omega
    | inr st' =>
      rw [hc] at hk hl'
      have hcs_eq : st'.containers = st.containers := by
        split at hc
        · exact (leafStep_cs_eq b st c1).2 st' hc
        · simp at hc; rw [← hc]
      have hcp0 : (if (m1 == (Container.list K :: rest).length) = true then leafEvents b st c1 else []).countP isPush = 0 := by
        split; exact hle_cp; rfl
      simp only [countP_isPush_append, hcp0, Nat.zero_add] at hk
      -- Now openBlocks is called with l = ⟨st', m1, true⟩ where m1 ≥ 1 and st'.containers = .list K :: rest.
      -- For kept = 0, (l.makeRoom item).state.containers MUST be []!
      -- That ONLY happens if m1 = 1 AND item ≠ some K!
      -- Let's check: in every branch of openBlocks:
      --   - makeRoom none with containers = [] -> pushes nothing or .quote (index 0 ≠ .list K)!
      --   - makeRoom (some m.kind) with m.kind = K -> keeps .list K at index 0, so kept ≥ 1 (contradicts hk = 0)!
      --   - makeRoom (some m.kind) with m.kind ≠ K -> pushes .list m.kind at index 0 ≠ .list K!
      --   - finish / setext -> kept ≥ 1 (contradicts hk = 0) or containers = [] (index 0 ≠ .list K)!
      let l : Line := ⟨st', m1, true⟩
      have hlok : LOK l := ⟨fun _ => by simp [l, hcs_eq, hcs]; exact hml, fun h => by simp [l] at h⟩
      have hcs_l : l.state.containers = .list K :: rest := by simp [l, hcs_eq, hcs]
      have hrcp := fun item => countP_isPush_closes _ (roomEvents_close l item)
      have hmk_same : 1 ≤ (l.makeRoom (some K)).state.containers.length := by
        unfold Line.makeRoom Line.closeUnmatched
        simp only [l, ↓reduceIte, length_setLastEmptyFalse, hcs_eq, hcs]
        cases hgl : ((Container.list K :: rest).take m1).getLast? with
        | none =>
          have : 1 ≤ ((Container.list K :: rest).take m1).length := by rw [List.length_take]; simp; omega
          omega
        | some x =>
          cases x with
          | list k =>
            by_cases hne : (some k != some K) = true
            · simp only [hne, ↓reduceIte, List.length_dropLast]
              have hne1 : ((Container.list K :: rest).take m1).length ≠ 1 := by
                intro h1
                cases ht : (Container.list K :: rest).take m1 with
                | nil => rw [ht] at h1; simp at h1
                | cons y ys =>
                  rw [ht] at h1 hgl; simp at h1; subst h1
                  have h0 : ((Container.list K :: rest).take m1)[0]? = some (.list K) := by
                    rw [List.getElem?_take_of_lt (by omega)]; rfl
                  rw [ht] at h0; simp at h0 hgl; rw [h0] at hgl; simp at hgl
                  subst hgl; simp at hne
              have : 1 ≤ ((Container.list K :: rest).take m1).length := by rw [List.length_take]; simp; omega
              omega
            · simp only [hne, Bool.false_eq_true, ↓reduceIte]
              rw [List.length_take]; simp; omega
          | _ => rw [List.length_take]; simp; omega
      have hfin_ne :
          ∀ (lc pt : Bool),
          let at_ := (nonspace b c1).1
          let blank := at_ == b.length
          let r : State × List Event :=
            if !false && lc && !blank then ((l.setLeaf (l.state.leaf.feed (b.drop at_))).state, [.paraLine at_ b.length])
            else if pt && !blank then ((l.setLeaf (l.state.leaf.feed (b.drop at_))).state, [.paraLine at_ b.length])
            else
              let pre := l.closeEvents
              let l1 := l.closeUnmatched
              if blank then (l1.state, pre)
              else (((l1.makeRoom none).setLeaf (.para (Defs.start.feed (b.drop at_)))).state,
                pre ++ l1.roomEvents none ++ [.para at_ b.length])
          r.1.containers.length - r.2.countP isPush = 0 → r.1.containers[0]? ≠ some (.list K) := by
        intro lc pt
        dsimp only
        split
        · simp only [Line.setLeaf, List.countP_cons, List.countP_nil, isPush, Bool.false_eq_true, ↓reduceIte,
            hcs_l, List.length_cons]
          intro h; omega
        · split
          · simp only [Line.setLeaf, List.countP_cons, List.countP_nil, isPush, Bool.false_eq_true, ↓reduceIte,
              hcs_l, List.length_cons]
            intro h; omega
          · split
            · simp only [countP_isPush_closes _ (closeEvents_close l), Nat.sub_zero, Line.closeUnmatched, l, ↓reduceIte,
                hcs_eq, hcs, List.length_take, List.length_cons]
              intro h; omega
            · simp only [Line.setLeaf, countP_isPush_append, countP_isPush_closes _ (closeEvents_close l),
                countP_isPush_closes _ (roomEvents_close _ _), List.countP_cons, List.countP_nil, isPush,
                Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
              intro hlen h0
              rw [List.length_eq_zero_iff.mp hlen] at h0; simp at h0
      change (openBlocks b (!(m1 == (Container.list K :: rest).length) && st'.leaf.isPara) l c1 st'.leaf.isPara
        ((m1 == (Container.list K :: rest).length) && st'.leaf.isPara) false).1.containers.length -
        (openBlocks b (!(m1 == (Container.list K :: rest).length) && st'.leaf.isPara) l c1 st'.leaf.isPara
          ((m1 == (Container.list K :: rest).length) && st'.leaf.isPara) false).2.countP isPush = 0 at hk
      change (openBlocks b (!(m1 == (Container.list K :: rest).length) && st'.leaf.isPara) l c1 st'.leaf.isPara
        ((m1 == (Container.list K :: rest).length) && st'.leaf.isPara) false).1.containers[0]? = some (.list K) at hl'
      unfold openBlocks at hk hl'
      dsimp only at hk hl'
      split at hk
      · rename_i hind; simp only [hind, ↓reduceIte] at hl'
        split at hk
        · rename_i h2; simp only [h2, ↓reduceIte, Line.setLeaf, countP_isPush_append, hrcp, List.countP_cons,
            List.countP_nil, isPush, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero] at hk hl'
          rw [List.length_eq_zero_iff.mp hk] at hl'; simp at hl'
        · rename_i h2; simp only [h2] at hl'
          exact hfin_ne _ _ hk hl'
      · rename_i hind; simp only [hind, ↓reduceIte] at hl'
        split at hk
        · rename_i hq; simp only [hq, ↓reduceDIte] at hl'
          have hlok1 := lok_push _ .quote (lok_makeRoom l none hlok) (makeRoom_unmatched l none)
          have hrec := openBlocks_kept_go b (!(m1 == (Container.list K :: rest).length) && st'.leaf.isPara)
            ((l.makeRoom none).push .quote) (quoteCursor b c1) false false true hlok1
            (fun _ => ⟨makeRoom_unmatched l none, by simp [Line.push, LastQI]⟩)
          unfold KeptSpec at hrec
          have hrec_eq : (openBlocks b (!(m1 == (Container.list K :: rest).length) && st'.leaf.isPara)
              ((l.makeRoom none).push .quote) (quoteCursor b c1) false false true).1.containers.length -
              (openBlocks b (!(m1 == (Container.list K :: rest).length) && st'.leaf.isPara)
                ((l.makeRoom none).push .quote) (quoteCursor b c1) false false true).2.countP isPush =
              (l.makeRoom none).state.containers.length + 1 := by
            rw [hrec.2.2.1 rfl]; simp [Line.push]
          have hrec1 := hrec.1
          simp only [countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush, ↓reduceIte, Nat.zero_add] at hk
          have hmk_zero : (l.makeRoom none).state.containers.length = 0 := by omega
          have h0lt : 0 < (openBlocks b (!(m1 == (Container.list K :: rest).length) && st'.leaf.isPara)
              ((l.makeRoom none).push .quote) (quoteCursor b c1) false false true).1.containers.length -
              (openBlocks b (!(m1 == (Container.list K :: rest).length) && st'.leaf.isPara)
                ((l.makeRoom none).push .quote) (quoteCursor b c1) false false true).2.countP isPush := by omega
          have h0 := hrec.2.2.2 0 h0lt
          rw [hl'] at h0
          rw [Line.push, List.length_eq_zero_iff.mp hmk_zero] at h0
          simp [cKey] at h0
        · rename_i hq; simp only [hq, ↓reduceDIte] at hl'
          split at hk
          · rename_i h1; simp only [h1, countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush,
              Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero] at hk hl'
            rw [List.length_eq_zero_iff.mp hk] at hl'; simp at hl'
          · rename_i h1; simp only [h1] at hl'
            split at hk
            · rename_i h2; simp only [h2, Line.setLeaf, countP_isPush_append, hrcp, List.countP_cons, List.countP_nil,
                isPush, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero] at hk hl'
              rw [List.length_eq_zero_iff.mp hk] at hl'; simp at hl'
            · rename_i h2; simp only [h2] at hl'
              split at hk
              · rename_i h3; simp only [h3, countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush,
                  Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero] at hk hl'
                rw [List.length_eq_zero_iff.mp hk] at hl'; simp at hl'
              · rename_i h3; simp only [h3, Line.setLeaf, countP_isPush_append, hrcp, List.countP_cons, List.countP_nil,
                  isPush, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero] at hk hl'
                rw [List.length_eq_zero_iff.mp hk] at hl'; simp at hl'
              · rename_i h3; simp only [h3] at hl'
                split at hk
                · rename_i h4; simp only [h4] at hl'
                  split at hk
                  · rename_i h5; simp only [h5, ↓reduceIte, countP_isPush_append, hrcp, List.countP_cons,
                      List.countP_nil, isPush, Bool.false_eq_true, Nat.add_zero, Nat.sub_zero] at hk hl'
                    rw [List.length_eq_zero_iff.mp hk] at hl'; simp at hl'
                  · rename_i h5; simp only [h5, ↓reduceIte, Line.setLeaf, countP_isPush_append, hrcp, List.countP_cons,
                      List.countP_nil, isPush, Bool.false_eq_true, Nat.add_zero, Nat.sub_zero] at hk hl'
                    rw [List.length_eq_zero_iff.mp hk] at hl'; simp at hl'
                · rename_i h4; simp only [h4] at hl'
                  split at hk
                  · simp only [Line.setLeaf, List.countP_cons, List.countP_nil, isPush, Bool.false_eq_true, ↓reduceIte,
                      Nat.add_zero, Nat.sub_zero, hcs_l, List.length_cons] at hk
                    omega
                  · rename_i h5; simp only [h5] at hl'
                    split at hk
                    · rename_i h6; simp only [h6, ↓reduceIte, countP_isPush_append, hrcp, List.countP_cons,
                        List.countP_nil, isPush, Bool.false_eq_true, Nat.add_zero, Nat.sub_zero] at hk hl'
                      rw [List.length_eq_zero_iff.mp hk] at hl'; simp at hl'
                    · rename_i h6; simp only [h6] at hl'
                      cases hlm : listMarker b c1 ((m1 == (Container.list K :: rest).length) && st'.leaf.isPara) with
                      | none =>
                        rw [hlm] at hk hl'
                        exact hfin_ne _ _ hk hl'
                      | some m =>
                        rw [hlm] at hk hl'
                        dsimp only at hk hl'
                        let l' := l.makeRoom (some m.kind)
                        let fresh := l'.state.containers.getLast? != some (.list m.kind)
                        let l'' := if fresh then l'.push (.list m.kind) else l'
                        let l3 := l''.push (.item m.width true)
                        have hu'' : l''.unmatched = false := by
                          simp only [l'']; split <;> exact makeRoom_unmatched l (some m.kind)
                        have hlok'' : LOK l'' := by
                          simp only [l'']; split
                          · exact lok_push l' (.list m.kind) (lok_makeRoom l (some m.kind) hlok) (makeRoom_unmatched l (some m.kind))
                          · exact lok_makeRoom l (some m.kind) hlok
                        have hlok3 : LOK l3 := lok_push l'' (.item m.width true) hlok'' hu''
                        have hrec := openBlocks_kept_go b (!(m1 == (Container.list K :: rest).length) && st'.leaf.isPara)
                          l3 m.cur false false true hlok3 (fun _ => ⟨hu'', by simp [l3, Line.push, LastQI]⟩)
                        unfold KeptSpec at hrec
                        have hrec_eq := hrec.2.2.1 rfl
                        have hrec1 := hrec.1
                        dsimp only [l3, l'', l', fresh] at hrec hrec_eq hrec1
                        by_cases hfr : ((l.makeRoom (some m.kind)).state.containers.getLast? != some (.list m.kind)) = true
                        · simp only [hfr, ↓reduceIte, Line.push, List.length_append, List.length_singleton] at hrec hrec_eq hrec1 hk hl'
                          simp only [countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush, ↓reduceIte] at hk
                          have hmk_zero : (l.makeRoom (some m.kind)).state.containers.length = 0 := by omega
                          have hneK : m.kind ≠ K := by
                            intro heq; subst heq; omega
                          have h0 := hrec.2.2.2 0 (by omega)
                          have hmk_nil := List.length_eq_zero_iff.mp hmk_zero
                          rw [hmk_nil] at hl' h0
                          simp only [List.nil_append, List.cons_append, Bool.false_eq_true, ↓reduceIte] at hl' h0
                          rw [hl'] at h0
                          simp only [List.getElem?_cons_zero, Option.map_some, cKey, Option.some.injEq, Sum.inl.injEq] at h0
                          exact hneK h0.symm
                        · simp only [hfr, Bool.false_eq_true, ↓reduceIte, Line.push, List.length_append, List.length_singleton] at hrec hrec_eq hrec1 hk hl'
                          simp only [countP_isPush_append, hrcp, List.countP_cons, List.countP_nil, isPush, ↓reduceIte] at hk
                          have hmk_zero : (l.makeRoom (some m.kind)).state.containers.length = 0 := by omega
                          rw [List.length_eq_zero_iff.mp hmk_zero] at hfr
                          simp at hfr

theorem html_blank_step_none (h : Html) (b : List Char) (hb : isBlank b = true)
    (hne : (step ⟨[], .html h⟩ b).leaf ≠ .html h) :
    (step ⟨[], .html h⟩ b).leaf = .none := by
  unfold step advance matchContainers leafStep at hne ⊢
  simp only [List.length_nil, beq_self_eq_true, ↓reduceIte, List.drop_zero] at hne ⊢
  rw [← blankAt_zero_iff] at hb
  by_cases he : h.endsAtBlank = true
  · simp only [he, hb, Bool.and_self, ↓reduceIte, Bool.not_true, Leaf.isPara]
    have hns : (nonspace b ⟨0, 0, false⟩).1 = b.length := by unfold blankAt at hb; simpa [beq_iff_eq] using hb
    obtain ⟨hatx, hfen, hmath, hhtml, hthem, hhd, hlm⟩ := blank_facts b ⟨0, 0, false⟩ hns
    rw [hns] at hatx hfen hmath hhtml hthem hhd
    unfold openBlocks
    simp only [hns, beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · split
      · exfalso; rename_i hq; rw [hhd] at hq; simp at hq
      · simp only [hatx, hfen, hmath, hhtml, isThematic, Line.closeUnmatched, Bool.false_eq_true, ↓reduceIte,
          List.drop_length]
        split
        · rename_i m hm; rw [hlm] at hm; simp at hm
        · rfl
  · simp only [he, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hne ⊢
    have hno : h.endsOn b = false := by
      cases ho : h.endsOn b
      · rfl
      · exfalso
        have hnb := html_endsOn_nonblank h b ho
        rw [blankAt_zero_iff] at hb
        unfold isBlank at hb
        rw [hnb] at hb; simp at hb
    simp [hno] at hne

theorem topOf_eq_quote_iff (st : State) :
    topOf st = .quote ↔ st.containers[0]? = some .quote := by
  unfold topOf
  cases hcs : st.containers with
  | nil => cases st.leaf <;> simp
  | cons c _ => cases c <;> simp

theorem topOf_eq_list_iff (st : State) (K : ListKind) :
    topOf st = .list K ↔ st.containers[0]? = some (.list K) := by
  unfold topOf
  cases hcs : st.containers with
  | nil => cases st.leaf <;> simp
  | cons c _ => cases c <;> simp

theorem containerRule_zero_implies_kindAt (lines : List (List Char)) (t : Tree)
    (hcr : ContainerRule lines t 0)
    (hsnap : ∀ k < lines.length, lineStart lines k ≤ t.start → t.start < lineEnd lines k → t.start = lineStart lines k)
    (htag : t.tag = .quote ∨ ∃ o, t.tag = .list o) :
    KindAt lines t := by
  obtain ⟨k, hk, J, hJ, k', hk', hkept_k, htag_k, hmid, hend, hstart_ge, hstart_lt, hkk', hcont_k', hcont_after, hstop⟩ := hcr
  have hstart : t.start = lineStart lines k := hsnap k hk hstart_ge hstart_lt
  have hkept_k0 : kept lines k = 0 := by omega
  rcases htag with hq | ⟨o, ho⟩
  · have hq_k : (stateAfter lines k).containers[0]? = some .quote := by
      rw [hq] at htag_k
      cases h0 : (stateAfter lines k).containers[0]? with
      | none => rw [h0] at htag_k; simp at htag_k
      | some c =>
        rw [h0] at htag_k; cases c <;> simp [tagOf] at htag_k; rfl
    have hq_mid : ∀ j, j < J + 1 → k ≤ j → (stateAfter lines j).containers[0]? = some .quote := by
      intro j hj hkj
      induction j with
      | zero =>
        have : k = 0 := by omega
        subst this; exact hq_k
      | succ j ih =>
        by_cases hkj' : k = j + 1
        · subst hkj'; exact hq_k
        · have hprev := ih (by omega) (by omega)
          have hkgt : 0 < kept lines (j + 1) := hmid (j + 1) hj (by omega)
          have hpres := kept_preserves_cKey lines (j + 1) (by omega) 0 hkgt
          rw [← stateAfter_eq_stateBefore lines j] at hpres
          rw [hprev] at hpres
          cases h0 : (stateAfter lines (j + 1)).containers[0]? with
          | none => rw [h0] at hpres; simp at hpres
          | some c => rw [h0] at hpres; cases c <;> simp [cKey] at hpres; rfl
    have hk'J : k' = J := by
      by_cases heq : k' = J
      · exact heq
      · exfalso
        have hlt : k' < J := by omega
        have hcf := hcont_after J (by omega) hlt
        have hprev : (stateBefore lines J).containers[0]? = some .quote := by
          cases J with
          | zero => omega
          | succ J' =>
            rw [← stateAfter_eq_stateBefore lines J']
            exact hq_mid J' (by omega) (by omega)
        have hct := contentAt_quote_of_kept lines 0 J hJ (hmid J (by omega) (by omega)) hprev
        rw [hct] at hcf; exact Bool.noConfusion hcf
    rw [hk'J] at hstop
    refine ⟨k, hk, J, hJ, by omega, hstart, hstop, ?_⟩
    rw [hq]; dsimp only [KindRule]; unfold Run
    refine ⟨by omega, hJ, fun j hj hkj => (topOf_eq_quote_iff _).mpr (hq_mid j hj hkj), ?_, ?_⟩
    · cases k with
      | zero => left; rfl
      | succ k0 =>
        right; intro htop
        have hprev : (stateBefore lines (k0 + 1)).containers[0]? = some .quote := by
          rw [← stateAfter_eq_stateBefore lines k0]
          exact (topOf_eq_quote_iff _).mp htop
        exact kept_zero_quote_ne lines (k0 + 1) hk hkept_k0 hprev hq_k
    · by_cases hlen : J + 1 = lines.length
      · left; exact hlen
      · right; intro htop
        have hkJ : kept lines (J + 1) = 0 := by
          rcases hend with h1 | h2
          · exact absurd h1 hlen
          · omega
        have hprev : (stateBefore lines (J + 1)).containers[0]? = some .quote := by
          rw [← stateAfter_eq_stateBefore lines J]
          exact hq_mid J (by omega) (by omega)
        exact kept_zero_quote_ne lines (J + 1) (by omega) hkJ hprev ((topOf_eq_quote_iff _).mp htop)
  · have hl_k : ∃ K, (stateAfter lines k).containers[0]? = some (.list K) ∧ ordered K = o := by
      rw [ho] at htag_k
      cases h0 : (stateAfter lines k).containers[0]? with
      | none => rw [h0] at htag_k; simp at htag_k
      | some c =>
        rw [h0] at htag_k; cases c with
        | list K => simp [tagOf] at htag_k; exact ⟨K, rfl, htag_k⟩
        | _ => simp [tagOf] at htag_k
    obtain ⟨K, hl_k, hord⟩ := hl_k
    have hl_mid : ∀ j, j < J + 1 → k ≤ j → (stateAfter lines j).containers[0]? = some (.list K) := by
      intro j hj hkj
      induction j with
      | zero =>
        have : k = 0 := by omega
        subst this; exact hl_k
      | succ j ih =>
        by_cases hkj' : k = j + 1
        · subst hkj'; exact hl_k
        · have hprev := ih (by omega) (by omega)
          have hkgt : 0 < kept lines (j + 1) := hmid (j + 1) hj (by omega)
          have hpres := kept_preserves_cKey lines (j + 1) (by omega) 0 hkgt
          rw [← stateAfter_eq_stateBefore lines j] at hpres
          rw [hprev] at hpres
          cases h0 : (stateAfter lines (j + 1)).containers[0]? with
          | none => rw [h0] at hpres; simp at hpres
          | some c =>
            rw [h0] at hpres; cases c with
            | list K' => simp [cKey] at hpres; rw [hpres]
            | _ => simp [cKey] at hpres
    refine ⟨k, hk, k', by omega, hkk', hstart, hstop, ?_⟩
    rw [ho]; dsimp only [KindRule]
    rw [(topOf_eq_list_iff _ K).mpr hl_k]
    refine ⟨hord, J, hJ, ?_, by omega, ?_, ?_⟩
    · unfold Run
      refine ⟨by omega, hJ, fun j hj hkj => (topOf_eq_list_iff _ K).mpr (hl_mid j hj hkj), ?_, ?_⟩
      · cases k with
        | zero => left; rfl
        | succ k0 =>
          right; intro htop
          have hprev : (stateBefore lines (k0 + 1)).containers[0]? = some (.list K) := by
            rw [← stateAfter_eq_stateBefore lines k0]
            exact (topOf_eq_list_iff _ K).mp htop
          exact kept_zero_list_ne lines (k0 + 1) hk K hkept_k0 hprev hl_k
      · by_cases hlen : J + 1 = lines.length
        · left; exact hlen
        · right; intro htop
          have hkJ : kept lines (J + 1) = 0 := by
            rcases hend with h1 | h2
            · exact absurd h1 hlen
            · omega
          have hprev : (stateBefore lines (J + 1)).containers[0]? = some (.list K) := by
            rw [← stateAfter_eq_stateBefore lines J]
            exact hl_mid J (by omega) (by omega)
          exact kept_zero_list_ne lines (J + 1) (by omega) K hkJ hprev ((topOf_eq_list_iff _ K).mp htop)
    · simpa only [contentAt_zero] using hcont_k'
    · intro j hj hkj
      simpa only [contentAt_zero] using hcont_after j hj hkj

end StrataParse.Model
