import AnthologyParse.T2bCovered

namespace AnthologyParse.Model

theorem topAt_zero (st : State) : topAt st 0 = topOf st := by
  unfold topAt topOf
  cases hcs : st.containers with
  | nil =>
    simp only [List.drop_zero, List.length_nil, ↓reduceIte]
    cases st.leaf <;> rfl
  | cons c cs =>
    cases c <;> rfl

theorem contentAt_zero (lines : List (List Char)) (j : Nat) :
    contentAt lines 0 j = contentLine lines j := by
  unfold contentAt contentLine
  simp only [List.take_zero, matchContainers, beq_self_eq_true, Bool.true_and]
  congr 2
  cases h : blankAt (textOf lines j) ⟨0, 0, false⟩ with
  | true =>
    have h1 := (blankAt_zero_iff (textOf lines j)).mp h
    rw [h1]
  | false =>
    cases h2 : isBlank (textOf lines j) with
    | false => rfl
    | true =>
      have h1 := (blankAt_zero_iff (textOf lines j)).mpr h2
      rw [h1] at h; simp at h

theorem curAt_zero (lines : List (List Char)) (j : Nat) :
    curAt lines 0 j = (⟨0, 0, false⟩, 0) := by
  simp [curAt, matchContainers]

theorem restAt_zero (lines : List (List Char)) (j : Nat) :
    restAt lines 0 j = restOf (textOf lines j) := by
  simp [restAt, curAt_zero, restOf, lineAt]

theorem underlineAt_zero (lines : List (List Char)) (j : Nat) :
    underlineAt lines 0 j ↔ underline (textOf lines j) := by
  simp [underlineAt, curAt_zero, restAt_zero, underline, lineIndent]

theorem runAt_zero_iff (lines : List (List Char)) (x : Top) (k J : Nat) :
    RunAt lines 0 x k J ↔ Run lines x k J := by
  simp [RunAt, Run, topAt_zero]

theorem endAt_zero (lines : List (List Char)) (J : Nat) (hJ : J < lines.length) :
    endAt lines 0 J = min (J + 1) (lines.length - 1) := by
  unfold endAt
  by_cases h : J + 1 < lines.length
  · simp [h]; omega
  · simp [h]; omega

theorem html_endsOn_nonblank (h : Html) (s : List Char) (he : h.endsOn s = true) :
    s.all isSpace = false := by
  have hcontains_false : ∀ (l p : List Char), (∃ ch ∈ p, isSpace ch = false ∧ ch = lowerAscii ch) →
      l.all isSpace = true → containsCi l p = false := by
    intro l p ⟨ch, hch_p, hch_ns, hch_low⟩ hall
    induction l with
    | nil =>
      cases p with
      | nil => simp at hch_p
      | cons _ _ => rfl
    | cons a as ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hall
      simp only [containsCi, Bool.or_eq_false_iff]
      refine ⟨?_, ih hall.2⟩
      cases hsw : startsWithCi (a :: as) p with
      | false => rfl
      | true =>
        exfalso
        simp only [startsWithCi, eqCi, beq_iff_eq] at hsw
        have hmem : ch ∈ p.map lowerAscii := List.mem_map.mpr ⟨ch, hch_p, hch_low.symm⟩
        rw [← hsw] at hmem
        obtain ⟨x, hx_take, hx_eq⟩ := List.mem_map.mp hmem
        have hx_in : x ∈ a :: as := List.mem_of_mem_take hx_take
        have hx_sp : isSpace x = true := List.all_eq_true.mp (by simp [hall.1, hall.2]) x hx_in
        have hlow_sp : lowerAscii x = x := by
          simp only [isSpace, Bool.or_eq_true, beq_iff_eq] at hx_sp
          rcases hx_sp with rfl | rfl <;> decide
        rw [hlow_sp] at hx_eq; subst hx_eq
        rw [hch_ns] at hx_sp; simp at hx_sp
  cases hall : s.all isSpace with
  | false => rfl
  | true =>
    exfalso
    cases h with
    | raw =>
      simp only [Html.endsOn, List.any_eq_true] at he
      obtain ⟨e, he_in, he_c⟩ := he
      have hgt : '>' ∈ e.toList := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he_in
        rcases he_in with rfl | rfl | rfl | rfl <;> decide
      have hf := hcontains_false s e.toList ⟨'>', hgt, by decide, by decide⟩ hall
      rw [hf] at he_c; simp at he_c
    | comment =>
      have hf := hcontains_false s ['-', '-', '>'] ⟨'>', by decide, by decide, by decide⟩ hall
      simp only [Html.endsOn] at he; rw [show "-->".toList = ['-', '-', '>'] from rfl] at he; rw [hf] at he; simp at he
    | instruction =>
      have hf := hcontains_false s ['?', '>'] ⟨'>', by decide, by decide, by decide⟩ hall
      simp only [Html.endsOn] at he; rw [show "?>".toList = ['?', '>'] from rfl] at he; rw [hf] at he; simp at he
    | declaration =>
      simp only [Html.endsOn] at he
      have hgt : '>' ∈ s := List.mem_of_elem_eq_true he
      have hx_sp := List.all_eq_true.mp hall '>' hgt
      simp [isSpace] at hx_sp
    | cdata =>
      have hf := hcontains_false s [']', ']', '>'] ⟨'>', by decide, by decide, by decide⟩ hall
      simp only [Html.endsOn] at he; rw [show "]]>".toList = [']', ']', '>'] from rfl] at he; rw [hf] at he; simp at he
    | block => simp [Html.endsOn] at he
    | tag => simp [Html.endsOn] at he

theorem countP_isPush_append (xs ys : List Event) :
    (xs ++ ys).countP isPush = xs.countP isPush + ys.countP isPush :=
  List.countP_append

theorem countP_isPush_closes (es : List Event) (h : ∀ e ∈ es, e = .close) :
    es.countP isPush = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := h e List.mem_cons_self
    subst he
    simp [isPush, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem countP_isPush_leafEvents (b : List Char) (st : State) (c : Cur) :
    (leafEvents b st c).countP isPush = 0 := by
  unfold leafEvents
  cases st.leaf <;> simp only []
  · rfl
  · split <;> rfl
  · split <;> rfl
  · split <;> rfl
  · split
    · rfl
    · split <;> rfl
  · split
    · rfl
    · split <;> rfl

def cKey : Container → Option ListKind ⊕ Bool
  | .quote => .inr true
  | .item _ _ => .inr false
  | .list k => .inl (some k)

def cKeyToTag : Option ListKind ⊕ Bool → Tag
  | .inr true => .quote
  | .inr false => .item
  | .inl (some k) => .list (ordered k)
  | .inl none => .item

theorem cKeyToTag_cKey (c : Container) : cKeyToTag (cKey c) = tagOf c := by
  cases c <;> rfl

theorem cKey_setLastEmptyFalse : ∀ cs : List Container,
    (setLastEmptyFalse cs).map cKey = cs.map cKey
  | [] => rfl
  | [.quote] => rfl
  | [.list _] => rfl
  | [.item _ _] => rfl
  | c :: d :: cs => by
    simp only [setLastEmptyFalse, List.map_cons]
    congr 1
    exact cKey_setLastEmptyFalse (d :: cs)

theorem tagOf_setLastEmptyFalse (cs : List Container) :
    (setLastEmptyFalse cs).map tagOf = cs.map tagOf := by
  have h := congrArg (List.map cKeyToTag) (cKey_setLastEmptyFalse cs)
  simpa [List.map_map, Function.comp_def, cKeyToTag_cKey] using h

theorem length_setLastEmptyFalse (cs : List Container) :
    (setLastEmptyFalse cs).length = cs.length := by
  have := congrArg List.length (tagOf_setLastEmptyFalse cs)
  simpa using this

private theorem makeRoom_len_of_lastQI (l : Line) (hu : l.unmatched = false) (hqi : LastQI l.state.containers)
    (item : Option ListKind) :
    (l.makeRoom item).state.containers.length = l.state.containers.length := by
  unfold Line.makeRoom Line.closeUnmatched
  simp only [hu, Bool.false_eq_true, ↓reduceIte, length_setLastEmptyFalse]
  cases hgl : l.state.containers.getLast? with
  | none => rfl
  | some c =>
    cases c with
    | list k =>
      exfalso
      unfold LastQI at hqi
      rw [hgl] at hqi
      rcases hqi with h0 | ⟨_, _, h0⟩ <;> simp at h0
    | _ => rfl

def KeptSpec (l : Line) (op : Bool) (r : State × List Event) : Prop :=
  r.2.countP isPush ≤ r.1.containers.length ∧
  r.1.containers.length - r.2.countP isPush ≤ l.state.containers.length ∧
  (op = true → r.1.containers.length - r.2.countP isPush = l.state.containers.length) ∧
  (∀ p < r.1.containers.length - r.2.countP isPush,
    r.1.containers[p]?.map cKey = l.state.containers[p]?.map cKey)

theorem openBlocks_kept_go (b : List Char) (lc : Bool) (l : Line) (c : Cur)
    (ml pt op : Bool) (hlok : LOK l)
    (hop_ok : op = true → l.unmatched = false ∧ LastQI l.state.containers) :
    KeptSpec l op (openBlocks b lc l c ml pt op) := by
  have hroom_k : ∀ (item : Option ListKind),
      (l.roomEvents item).countP isPush = 0 ∧
      (l.makeRoom item).state.containers.length ≤ l.state.containers.length ∧
      (op = true → (l.makeRoom item).state.containers.length = l.state.containers.length) ∧
      (∀ p < (l.makeRoom item).state.containers.length,
        (l.makeRoom item).state.containers[p]?.map cKey = l.state.containers[p]?.map cKey) := by
    intro item
    refine ⟨countP_isPush_closes _ (roomEvents_close l item), ?_, ?_, ?_⟩
    · unfold Line.makeRoom
      dsimp only
      rw [length_setLastEmptyFalse]
      have h1 : l.closeUnmatched.state.containers.length ≤ l.state.containers.length := by
        unfold Line.closeUnmatched; split <;> simp; omega
      generalize l.closeUnmatched.state.containers = cs at h1 ⊢
      cases cs.getLast? with
      | none => exact h1
      | some x =>
        cases x with
        | list k =>
          by_cases hne : (some k != item) = true
          · simp only [hne, ↓reduceIte, List.length_dropLast]; omega
          · simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact h1
        | _ => exact h1
    · intro hop
      obtain ⟨hu, hqi⟩ := hop_ok hop
      exact makeRoom_len_of_lastQI l hu hqi item
    · intro p hp
      unfold Line.makeRoom Line.closeUnmatched at hp ⊢
      rw [length_setLastEmptyFalse] at hp
      have htag : ∀ cs : List Container, (setLastEmptyFalse cs)[p]?.map cKey = cs[p]?.map cKey := fun cs => by
        rw [← List.getElem?_map, cKey_setLastEmptyFalse, List.getElem?_map]
      rw [htag]
      have htake_p : ∀ (cs : List Container) (m : Nat), p < (cs.take m).length →
          (cs.take m)[p]? = cs[p]? := by
        intro cs m hpm
        rw [List.length_take] at hpm
        exact List.getElem?_take_of_lt (by omega)
      have hdl_p : ∀ (cs : List Container), p < cs.dropLast.length → cs.dropLast[p]? = cs[p]? := by
        intro cs hpd
        rw [List.dropLast_eq_take] at hpd ⊢
        exact htake_p cs (cs.length - 1) hpd
      by_cases hu : l.unmatched = true
      · simp only [hu, ↓reduceIte] at hp ⊢
        cases hgl : (l.state.containers.take l.matched).getLast? with
        | none =>
          rw [hgl] at hp; dsimp only at hp ⊢; rw [htake_p _ _ hp]
        | some x =>
          rw [hgl] at hp
          cases x with
          | list k =>
            by_cases hne : (some k != item) = true
            · simp only [hne, ↓reduceIte] at hp ⊢
              rw [hdl_p _ hp, htake_p _ _ (by simp only [List.length_dropLast] at hp; omega)]
            · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hp ⊢
              rw [htake_p _ _ hp]
          | _ => rw [htake_p _ _ hp]
      · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        cases hgl : l.state.containers.getLast? with
        | none => rfl
        | some x =>
          rw [hgl] at hp
          cases x with
          | list k =>
            by_cases hne : (some k != item) = true
            · simp only [hne, ↓reduceIte] at hp ⊢; rw [hdl_p _ hp]
            · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hp ⊢
          | _ => rfl
  have hfinish :
      let at_ := (nonspace b c).1
      let blank := at_ == b.length
      let r : State × List Event :=
        if !op && lc && !blank then ((l.setLeaf (l.state.leaf.feed (b.drop at_))).state, [.paraLine at_ b.length])
        else if pt && !blank then ((l.setLeaf (l.state.leaf.feed (b.drop at_))).state, [.paraLine at_ b.length])
        else
          let pre := l.closeEvents
          let l1 := l.closeUnmatched
          if blank then (l1.state, pre)
          else (((l1.makeRoom none).setLeaf (.para (Defs.start.feed (b.drop at_)))).state,
            pre ++ l1.roomEvents none ++ [.para at_ b.length])
      r.2.countP isPush ≤ r.1.containers.length ∧
      r.1.containers.length - r.2.countP isPush ≤ l.state.containers.length ∧
      (op = true → r.1.containers.length - r.2.countP isPush = l.state.containers.length) ∧
      (∀ p < r.1.containers.length - r.2.countP isPush, r.1.containers[p]?.map cKey = l.state.containers[p]?.map cKey) := by
    dsimp only
    by_cases h1 : (!op && lc && !((nonspace b c).1 == b.length)) = true
    · simp only [h1, ↓reduceIte, Line.setLeaf, List.countP_cons, List.countP_nil, isPush, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Nat.zero_le _, Nat.le_refl _, fun _ => rfl, fun _ _ => trivial⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (pt && !((nonspace b c).1 == b.length)) = true
      · simp only [h2, ↓reduceIte, Line.setLeaf, List.countP_cons, List.countP_nil, isPush, Bool.false_eq_true, ↓reduceIte]
        exact ⟨Nat.zero_le _, Nat.le_refl _, fun _ => rfl, fun _ _ => trivial⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        have hce0 : l.closeEvents.countP isPush = 0 := countP_isPush_closes _ (closeEvents_close l)
        by_cases hbl : ((nonspace b c).1 == b.length) = true
        · simp only [hbl, ↓reduceIte, hce0, Nat.sub_zero]
          refine ⟨Nat.zero_le _, ?_, ?_, ?_⟩
          · unfold Line.closeUnmatched; split <;> simp; omega
          · intro hop
            obtain ⟨hu, _⟩ := hop_ok hop
            rw [closeUnmatched_self l hu]
          · intro p hp
            unfold Line.closeUnmatched at hp ⊢
            by_cases hu : l.unmatched = true
            · simp only [hu, ↓reduceIte] at hp ⊢
              rw [List.length_take] at hp
              rw [List.getElem?_take_of_lt (by omega)]
            · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        · simp only [hbl, Bool.false_eq_true, ↓reduceIte, countP_isPush_append, hce0,
            countP_isPush_closes _ (roomEvents_close l.closeUnmatched none),
            List.countP_cons, List.countP_nil, isPush, Nat.add_zero, Nat.sub_zero, Line.setLeaf]
          have hmr : l.closeUnmatched.makeRoom none = l.makeRoom none := by
            unfold Line.makeRoom Line.closeUnmatched
            by_cases hu : l.unmatched = true <;> simp [hu]
          rw [hmr]
          have hr := hroom_k none
          exact ⟨Nat.zero_le _, hr.2.1, hr.2.2.1, hr.2.2.2⟩
  unfold KeptSpec
  unfold openBlocks
  dsimp only
  split
  · split
    · have hr := hroom_k none
      simp only [countP_isPush_append, hr.1, List.countP_cons, List.countP_nil, isPush, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero, Line.setLeaf]
      exact ⟨Nat.zero_le _, hr.2.1, hr.2.2.1, hr.2.2.2⟩
    · simpa only [apply_ite Prod.fst, apply_ite Prod.snd] using hfinish
  · split
    · rename_i hq
      have hr := hroom_k none
      have hlok1 : LOK ((l.makeRoom none).push .quote) :=
        lok_push _ .quote (lok_makeRoom l none hlok) (makeRoom_unmatched l none)
      have hop1 : true = true → ((l.makeRoom none).push .quote).unmatched = false ∧
          LastQI ((l.makeRoom none).push .quote).state.containers :=
        fun _ => ⟨makeRoom_unmatched l none, by simp [Line.push, LastQI]⟩
      have hrec := openBlocks_kept_go b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true hlok1 hop1
      have hcp : (l.roomEvents none ++ [Event.quote (nonspace b c).1] ++
          (openBlocks b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true).2).countP isPush =
          1 + (openBlocks b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true).2.countP isPush := by
        simp only [countP_isPush_append, hr.1, List.countP_cons, List.countP_nil, isPush, ↓reduceIte, Nat.zero_add]
      have hlen1 : ((l.makeRoom none).push .quote).state.containers.length =
          (l.makeRoom none).state.containers.length + 1 := by
        simp [Line.push]
      have hrec_eq : (openBlocks b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true).1.containers.length -
          (openBlocks b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true).2.countP isPush =
          (l.makeRoom none).state.containers.length + 1 := by
        rw [hrec.2.2.1 rfl, hlen1]
      have hrec1 : (openBlocks b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true).2.countP isPush ≤
          (openBlocks b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true).1.containers.length := hrec.1
      have hr21 := hr.2.1
      simp only [hcp]
      refine ⟨by omega, by omega, fun hop => by have := hr.2.2.1 hop; omega, fun p hp => ?_⟩
      have hp1 : p < (openBlocks b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true).1.containers.length -
          (openBlocks b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true).2.countP isPush := by omega
      rw [hrec.2.2.2 p hp1]
      have hp2 : p < (l.makeRoom none).state.containers.length := by omega
      simp only [Line.push, List.getElem?_append_left hp2]
      exact hr.2.2.2 p hp2
    · split
      · have hr := hroom_k none
        simp only [countP_isPush_append, hr.1, List.countP_cons, List.countP_nil, isPush, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
        exact ⟨Nat.zero_le _, hr.2.1, hr.2.2.1, hr.2.2.2⟩
      · split
        · have hr := hroom_k none
          simp only [countP_isPush_append, hr.1, List.countP_cons, List.countP_nil, isPush, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero, Line.setLeaf]
          exact ⟨Nat.zero_le _, hr.2.1, hr.2.2.1, hr.2.2.2⟩
        · split
          · have hr := hroom_k none
            simp only [countP_isPush_append, hr.1, List.countP_cons, List.countP_nil, isPush, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
            exact ⟨Nat.zero_le _, hr.2.1, hr.2.2.1, hr.2.2.2⟩
          · have hr := hroom_k none
            simp only [countP_isPush_append, hr.1, List.countP_cons, List.countP_nil, isPush, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero, Line.setLeaf]
            exact ⟨Nat.zero_le _, hr.2.1, hr.2.2.1, hr.2.2.2⟩
          · split
            · dsimp only
              split
              · have hr := hroom_k none
                simp only [countP_isPush_append, hr.1, List.countP_cons, List.countP_nil, isPush, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
                exact ⟨Nat.zero_le _, hr.2.1, hr.2.2.1, hr.2.2.2⟩
              · have hr := hroom_k none
                simp only [countP_isPush_append, hr.1, List.countP_cons, List.countP_nil, isPush, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero, Line.setLeaf]
                exact ⟨Nat.zero_le _, hr.2.1, hr.2.2.1, hr.2.2.2⟩
            · split
              · simp [Line.setLeaf, isPush]
              · split
                · have hr := hroom_k none
                  simp only [countP_isPush_append, hr.1, List.countP_cons, List.countP_nil, isPush, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
                  exact ⟨Nat.zero_le _, hr.2.1, hr.2.2.1, hr.2.2.2⟩
                · cases hlm : listMarker b c pt with
                  | none => simpa only [apply_ite Prod.fst, apply_ite Prod.snd] using hfinish
                  | some m =>
                    dsimp only
                    have hr := hroom_k (some m.kind)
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
                    have hop3 : true = true → l3.unmatched = false ∧ LastQI l3.state.containers :=
                      fun _ => ⟨hu'', by simp [l3, Line.push, LastQI]⟩
                    have hrec := openBlocks_kept_go b lc l3 m.cur false false true hlok3 hop3
                    have hrec_eq : (openBlocks b lc l3 m.cur false false true).1.containers.length -
                        (openBlocks b lc l3 m.cur false false true).2.countP isPush = l3.state.containers.length :=
                      hrec.2.2.1 rfl
                    have hrec1 := hrec.1; have hr21 := hr.2.1
                    dsimp only [l3, l'', l', fresh] at hrec hrec_eq hrec1
                    by_cases hfr : ((l.makeRoom (some m.kind)).state.containers.getLast? != some (.list m.kind)) = true
                    · simp only [hfr, ↓reduceIte, Line.push, List.length_append, List.length_singleton] at hrec hrec_eq hrec1 ⊢
                      simp only [countP_isPush_append, hr.1, List.countP_cons, List.countP_nil, isPush, ↓reduceIte]
                      refine ⟨by omega, by omega, fun hop => by have := hr.2.2.1 hop; omega, fun p hp => ?_⟩
                      rw [hrec.2.2.2 p (by omega)]
                      have hp2 : p < (l.makeRoom (some m.kind)).state.containers.length := by omega
                      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left hp2]
                      exact hr.2.2.2 p hp2
                    · simp only [hfr, Bool.false_eq_true, ↓reduceIte, Line.push, List.length_append, List.length_singleton] at hrec hrec_eq hrec1 ⊢
                      simp only [countP_isPush_append, hr.1, List.countP_cons, List.countP_nil, isPush, ↓reduceIte]
                      refine ⟨by omega, by omega, fun hop => by have := hr.2.2.1 hop; omega, fun p hp => ?_⟩
                      rw [hrec.2.2.2 p (by omega)]
                      have hp2 : p < (l.makeRoom (some m.kind)).state.containers.length := by omega
                      rw [List.getElem?_append_left hp2]
                      exact hr.2.2.2 p hp2
termination_by b.length - c.pos
decreasing_by
  · have := quote_cursor_gt b c
    have := nonspace_ge b c
    have := lt_length_of_drop_head (by assumption)
    simp only [quoteCursor]
    omega
  · have := listMarker_cursor_gt b c pt m hlm
    omega

theorem advance_kept_cKey (st : State) (b : List Char) :
    let K := (step st b).containers.length - (events st b).countP isPush
    (events st b).countP isPush ≤ (step st b).containers.length ∧
    K ≤ st.containers.length ∧
    ∀ p < K, (step st b).containers[p]?.map cKey = st.containers[p]?.map cKey := by
  dsimp only
  unfold step events advance
  dsimp only
  have hmc_le := matchContainers_le b st.containers ⟨0, 0, false⟩ 0
  simp only [Nat.zero_add] at hmc_le
  generalize matchContainers b st.containers ⟨0, 0, false⟩ 0 = mc at hmc_le ⊢
  obtain ⟨c, matched⟩ := mc
  dsimp only at hmc_le ⊢
  have hle_cp := countP_isPush_leafEvents b st c
  cases hc : (if (matched == st.containers.length) = true then leafStep b st c else Sum.inr st) with
  | inl o =>
    cases o with
    | none =>
      have hcp0 : (if (matched == st.containers.length) = true then leafEvents b st c else []).countP isPush = 0 := by
        split; exact hle_cp; rfl
      simp only [hcp0, Nat.sub_zero]
      exact ⟨Nat.zero_le _, Nat.le_refl _, fun _ _ => trivial⟩
    | some st' =>
      have hcp0 : (if (matched == st.containers.length) = true then leafEvents b st c else []).countP isPush = 0 := by
        split; exact hle_cp; rfl
      have hcs_eq : st'.containers = st.containers := by
        split at hc
        · unfold leafStep at hc
          cases hl : st.leaf <;> simp only [hl] at hc
          · simp at hc
          · split at hc <;> simp at hc
          · split at hc
            · simp at hc; rw [← hc]
            · simp at hc
          · split at hc
            · simp at hc; rw [← hc]
            · simp at hc
          · split at hc
            · simp at hc
            · split at hc
              · simp at hc; rw [← hc]
              · simp at hc
          · split at hc <;> simp at hc
        · simp at hc
      simp only [hcp0, Nat.sub_zero, hcs_eq]
      exact ⟨Nat.zero_le _, Nat.le_refl _, fun _ _ => trivial⟩
  | inr st' =>
    have hcs_eq : st'.containers = st.containers := by
      split at hc
      · unfold leafStep at hc
        cases hl : st.leaf <;> simp only [hl] at hc
        · simp at hc; rw [← hc]
        · split at hc <;> (simp at hc; rw [← hc])
        · split at hc <;> simp at hc
        · split at hc <;> simp at hc
        · split at hc
          · simp at hc; rw [← hc]
          · split at hc <;> simp at hc
        · split at hc
          · simp at hc
          · simp at hc; rw [← hc]
      · simp at hc; rw [← hc]
    have hcp0 : (if (matched == st.containers.length) = true then leafEvents b st c else []).countP isPush = 0 := by
      split; exact hle_cp; rfl
    have hob := openBlocks_kept_go b (!(matched == st.containers.length) && st'.leaf.isPara)
      ⟨st', matched, true⟩ c st'.leaf.isPara ((matched == st.containers.length) && st'.leaf.isPara) false
      ⟨fun _ => by rw [hcs_eq]; exact hmc_le, fun h => by simp at h⟩ (by simp)
    unfold KeptSpec at hob
    dsimp only at hob
    rw [hcs_eq] at hob
    simp only [countP_isPush_append, hcp0, Nat.zero_add]
    exact ⟨hob.1, hob.2.1, hob.2.2.2⟩

theorem advance_kept (st : State) (b : List Char) :
    let K := (step st b).containers.length - (events st b).countP isPush
    (events st b).countP isPush ≤ (step st b).containers.length ∧
    K ≤ st.containers.length ∧
    ∀ p < K, (step st b).containers[p]?.map tagOf = st.containers[p]?.map tagOf := by
  have h := advance_kept_cKey st b
  refine ⟨h.1, h.2.1, fun p hp => ?_⟩
  have hck := congrArg (Option.map cKeyToTag) (h.2.2 p hp)
  simpa [Option.map_map, Function.comp_def, cKeyToTag_cKey] using hck

theorem kept_le_before (lines : List (List Char)) (j : Nat) (hj : j < lines.length) :
    kept lines j ≤ (stateBefore lines j).containers.length ∧
    ∀ p < kept lines j, (stateAfter lines j).containers[p]?.map tagOf = (stateBefore lines j).containers[p]?.map tagOf := by
  unfold kept eventsAt
  rw [stateAfter_step lines j hj]
  have h := advance_kept (stateBefore lines j) (textOf lines j)
  exact ⟨h.2.1, h.2.2⟩

theorem kept_preserves_cKey (lines : List (List Char)) (j : Nat) (hj : j < lines.length) (p : Nat)
    (hp : p < kept lines j) :
    (stateAfter lines j).containers[p]?.map cKey = (stateBefore lines j).containers[p]?.map cKey := by
  unfold kept eventsAt at hp
  rw [stateAfter_step lines j hj] at hp ⊢
  exact (advance_kept_cKey (stateBefore lines j) (textOf lines j)).2.2 p hp

end AnthologyParse.Model
