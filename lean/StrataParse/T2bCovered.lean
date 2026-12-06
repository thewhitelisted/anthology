import StrataParse.Bottom
import StrataParse.CostProofs

namespace StrataParse.Model

theorem defLines_le : ∀ (st : Defs) (c : Nat) (wt : Option Nat) (k : Nat) (ts : List (List Char)),
    c ≤ k → (∀ w, wt = some w → w ≤ k) → defLines st c wt k ts ≤ k + ts.length
  | st, c, wt, k, [], hc, hw => by
    unfold defLines
    cases st with
    | start => simp
    | dest => simp
    | title _ b =>
      cases b with
      | false => simp; omega
      | true =>
        cases wt with
        | none => simp [maxOpt]; omega
        | some w => simp [maxOpt]; have := hw w rfl; omega
    | _ => simp; omega
  | st, c, wt, k, line :: rest, hc, hw => by
    unfold defLines
    dsimp only
    let noT := st == .dest && ((line[skipSpaces line 0]?).bind titleClose).isNone
    let c' := if noT then k else c
    let wt' := if noT || st == .start || st == .text then none else wt
    have hc' : c' ≤ k + 1 := by simp only [c']; split <;> omega
    have hw' : ∀ w, wt' = some w → w ≤ k + 1 := by
      intro w h; simp only [wt'] at h; split at h
      · simp at h
      · have := hw w h; omega
    change (match st.feed line with
      | .start => defLines .start (k + 1) none (k + 1) rest
      | .dest => defLines .dest c' (some (k + 1)) (k + 1) rest
      | .text => maxOpt c' wt'
      | next => defLines next c' wt' (k + 1) rest) ≤ k + (line :: rest).length
    cases h : st.feed line with
    | start =>
      have := defLines_le .start (k + 1) none (k + 1) rest (Nat.le_refl _) (by simp)
      simp only [List.length_cons]; omega
    | dest =>
      have := defLines_le .dest c' (some (k + 1)) (k + 1) rest hc' (by intro w hw0; injection hw0 with hw0; omega)
      simp only [List.length_cons]; omega
    | text =>
      simp only [List.length_cons]
      cases hwt : wt' with
      | none => simp only [maxOpt]; omega
      | some w =>
        have := hw' w hwt
        simp only [maxOpt]; omega
    | label a b0 =>
      have := defLines_le (.label a b0) c' wt' (k + 1) rest hc' hw'
      simp only [List.length_cons]; omega
    | colon a =>
      have := defLines_le (.colon a) c' wt' (k + 1) rest hc' hw'
      simp only [List.length_cons]; omega
    | title a b0 =>
      have := defLines_le (.title a b0) c' wt' (k + 1) rest hc' hw'
      simp only [List.length_cons]; omega

theorem definitionLines_le (ts : List (List Char)) : definitionLines ts ≤ ts.length := by
  have := defLines_le .start 0 none 0 ts (Nat.le_refl 0) (by simp)
  simpa [definitionLines] using this

private theorem defLines_lt_of_hasText : ∀ (st : Defs) (c : Nat) (wt : Option Nat) (k : Nat) (ts : List (List Char)),
    c ≤ k → (∀ w, wt = some w → w ≤ k) →
    (st.hasText = true → c < k ∧ ∀ w, wt = some w → w < k) →
    (ts.foldl Defs.feed st).hasText = true →
    defLines st c wt k ts < k + ts.length
  | st, c, wt, k, [], _, _, hst, ht => by
    simp only [List.foldl_nil] at ht
    obtain ⟨hc, hw⟩ := hst ht
    unfold defLines
    cases st with
    | start => simp [Defs.hasText] at ht
    | dest => simp [Defs.hasText] at ht
    | title _ b =>
      cases b with
      | false => simp; omega
      | true =>
        cases wt with
        | none => simp [maxOpt]; omega
        | some w => simp [maxOpt]; have := hw w rfl; omega
    | _ => simp; omega
  | st, c, wt, k, line :: rest, hc, hw, _, ht => by
    simp only [List.foldl_cons] at ht
    unfold defLines
    dsimp only
    let noT := st == .dest && ((line[skipSpaces line 0]?).bind titleClose).isNone
    let c' := if noT then k else c
    let wt' := if noT || st == .start || st == .text then none else wt
    have hc' : c' ≤ k := by simp only [c']; split <;> omega
    have hw' : ∀ w, wt' = some w → w ≤ k := by
      intro w h; simp only [wt'] at h; split at h
      · simp at h
      · exact hw w h
    change (match st.feed line with
      | .start => defLines .start (k + 1) none (k + 1) rest
      | .dest => defLines .dest c' (some (k + 1)) (k + 1) rest
      | .text => maxOpt c' wt'
      | next => defLines next c' wt' (k + 1) rest) < k + (line :: rest).length
    cases h : st.feed line with
    | start =>
      rw [h] at ht
      have := defLines_lt_of_hasText .start (k + 1) none (k + 1) rest (Nat.le_refl _) (by simp)
        (by simp [Defs.hasText]) ht
      simp only [List.length_cons]; omega
    | dest =>
      rw [h] at ht
      have := defLines_lt_of_hasText .dest c' (some (k + 1)) (k + 1) rest (by omega)
        (by intro w hw0; injection hw0 with hw0; omega) (by simp [Defs.hasText]) ht
      simp only [List.length_cons]; omega
    | text =>
      simp only [List.length_cons]
      cases hwt : wt' with
      | none => simp only [maxOpt]; omega
      | some w =>
        have := hw' w hwt
        simp only [maxOpt]; omega
    | label a b0 =>
      rw [h] at ht
      have := defLines_lt_of_hasText (.label a b0) c' wt' (k + 1) rest (by omega)
        (fun w hw0 => by have := hw' w hw0; omega)
        (fun _ => ⟨by omega, fun w hw0 => by have := hw' w hw0; omega⟩) ht
      simp only [List.length_cons]; omega
    | colon a =>
      rw [h] at ht
      have := defLines_lt_of_hasText (.colon a) c' wt' (k + 1) rest (by omega)
        (fun w hw0 => by have := hw' w hw0; omega)
        (fun _ => ⟨by omega, fun w hw0 => by have := hw' w hw0; omega⟩) ht
      simp only [List.length_cons]; omega
    | title a b0 =>
      rw [h] at ht
      have := defLines_lt_of_hasText (.title a b0) c' wt' (k + 1) rest (by omega)
        (fun w hw0 => by have := hw' w hw0; omega)
        (fun _ => ⟨by omega, fun w hw0 => by have := hw' w hw0; omega⟩) ht
      simp only [List.length_cons]; omega

theorem definitionLines_lt_of_hasText (ts : List (List Char))
    (h : (ts.foldl Defs.feed .start).hasText = true) : definitionLines ts < ts.length := by
  have := defLines_lt_of_hasText .start 0 none 0 ts (Nat.le_refl 0) (by simp) (by simp [Defs.hasText]) h
  simpa [definitionLines] using this

def NoLeafAfterList (st : State) : Prop :=
  st.leaf ≠ .none → ∀ k, st.containers.getLast? ≠ some (.list k)

private theorem setLastEmptyFalse_ne_nil : ∀ (a : Container) (as : List Container),
    setLastEmptyFalse (a :: as) ≠ []
  | .quote, [] => by simp [setLastEmptyFalse]
  | .list _, [] => by simp [setLastEmptyFalse]
  | .item _ _, [] => by simp [setLastEmptyFalse]
  | _, _ :: _ => by simp [setLastEmptyFalse]

private theorem getLast?_cons_of_ne_nil {α : Type} (a : α) {as : List α} (h : as ≠ []) :
    (a :: as).getLast? = as.getLast? := by
  cases as with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

private theorem setLastEmptyFalse_getLast?_not_list (k : ListKind) :
    ∀ cs, cs.getLast? ≠ some (.list k) → (setLastEmptyFalse cs).getLast? ≠ some (.list k)
  | [], _ => by simp [setLastEmptyFalse]
  | [.quote], _ => by simp [setLastEmptyFalse]
  | [.item _ _], _ => by simp [setLastEmptyFalse]
  | [.list k0], h => by simpa [setLastEmptyFalse] using h
  | c :: d :: cs, h => by
    simp only [setLastEmptyFalse]
    rw [getLast?_cons_of_ne_nil _ (setLastEmptyFalse_ne_nil d cs)]
    exact setLastEmptyFalse_getLast?_not_list k (d :: cs) (by simpa [List.getLast?_cons_cons] using h)

private theorem containersWF_take : ∀ (cs : List Container) (m : Nat),
    ContainersWF cs → ContainersWF (cs.take m)
  | _, 0, _ => trivial
  | [], _ + 1, _ => trivial
  | [.list _], _ + 1, _ => by simp [ContainersWF]
  | .quote :: rest, m + 1, h => containersWF_take rest m h
  | .item w e :: rest, m + 1, ⟨hw, h⟩ => ⟨hw, containersWF_take rest m h⟩
  | .list _ :: .item _ _ :: _, 1, _ => by simp [ContainersWF]
  | .list _ :: .item w e :: rest, m + 2, ⟨hw, h⟩ => ⟨hw, containersWF_take rest m h⟩
  | .list _ :: .quote :: _, _ + 1, h => absurd h id
  | .list _ :: .list _ :: _, _ + 1, h => absurd h id

private theorem containersWF_setLastEmptyFalse : ∀ cs, ContainersWF cs → ContainersWF (setLastEmptyFalse cs)
  | [], _ => trivial
  | [.quote], h => h
  | [.list _], h => h
  | [.item _ _], h => h
  | .quote :: b :: bs, h => containersWF_setLastEmptyFalse (b :: bs) h
  | .item _ _ :: b :: bs, ⟨hw, h⟩ => ⟨hw, containersWF_setLastEmptyFalse (b :: bs) h⟩
  | .list _ :: .item _ _ :: [], ⟨hw, _⟩ => ⟨hw, trivial⟩
  | .list _ :: .item _ _ :: d :: ds, ⟨hw, h⟩ => ⟨hw, containersWF_setLastEmptyFalse (d :: ds) h⟩
  | .list _ :: .quote :: _, h => absurd h id
  | .list _ :: .list _ :: _, h => absurd h id

private theorem containersWF_dropLast_not_list : ∀ (cs : List Container) (k : ListKind),
    ContainersWF cs → cs.getLast? = some (.list k) → ∀ k', cs.dropLast.getLast? ≠ some (.list k')
  | [], _, _, h, _ => by simp at h
  | [_], _, _, _, _ => by simp
  | [a, b], k, hwf, hgl, _ => by
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hgl
    subst hgl
    cases a with
    | list _ => simp [ContainersWF] at hwf
    | quote => simp
    | item _ _ => simp
  | a :: b :: c :: rest, k, hwf, hgl, k' => by
    have hwf' : ContainersWF (b :: c :: rest) := by
      cases a with
      | quote => exact hwf
      | item _ _ => exact hwf.2
      | list _ =>
        cases b with
        | item _ _ => exact hwf
        | _ => simp [ContainersWF] at hwf
    have hgl' : (b :: c :: rest).getLast? = some (.list k) := by
      simpa [List.getLast?_cons_cons] using hgl
    have hne : (b :: c :: rest).dropLast ≠ [] := by simp
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b (c :: rest))]
    rw [getLast?_cons_of_ne_nil _ hne]
    exact containersWF_dropLast_not_list (b :: c :: rest) k hwf' hgl' k'

private theorem makeRoom_none_not_list (l : Line) (hwf : ContainersWF l.state.containers) :
    ∀ k, (l.makeRoom none).state.containers.getLast? ≠ some (.list k) := by
  intro k
  unfold Line.makeRoom
  apply setLastEmptyFalse_getLast?_not_list
  have hwf1 : ContainersWF l.closeUnmatched.state.containers := by
    unfold Line.closeUnmatched
    split
    · exact containersWF_take _ _ hwf
    · exact hwf
  generalize l.closeUnmatched.state.containers = cs at hwf1 ⊢
  cases hgl : cs.getLast? with
  | none => simp [hgl]
  | some c =>
    cases c with
    | list k0 => simpa using containersWF_dropLast_not_list cs k0 hwf1 hgl k
    | quote => simp [hgl]
    | item _ _ => simp [hgl]

private theorem makeRoom_wf_helper (l : Line) (item : Option ListKind) (hwf : ContainersWF l.state.containers) :
    ContainersWF (l.makeRoom item).state.containers := by
  unfold Line.makeRoom
  apply containersWF_setLastEmptyFalse
  have hwf1 : ContainersWF l.closeUnmatched.state.containers := by
    unfold Line.closeUnmatched
    split
    · exact containersWF_take _ _ hwf
    · exact hwf
  generalize l.closeUnmatched.state.containers = cs at hwf1 ⊢
  cases hgl : cs.getLast? with
  | none => exact hwf1
  | some c =>
    cases c with
    | list k =>
      by_cases hne : (some k != item) = true
      · simp only [hne, ↓reduceIte, List.dropLast_eq_take]; exact containersWF_take _ _ hwf1
      · simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hwf1
    | quote => exact hwf1
    | item _ _ => exact hwf1

private theorem makeRoom_some_not_other_list (l : Line) (k : ListKind) (hwf : ContainersWF l.state.containers) :
    ∀ k', k' ≠ k → (l.makeRoom (some k)).state.containers.getLast? ≠ some (.list k') := by
  intro k' hne
  unfold Line.makeRoom
  apply setLastEmptyFalse_getLast?_not_list
  have hwf1 : ContainersWF l.closeUnmatched.state.containers := by
    unfold Line.closeUnmatched
    split
    · exact containersWF_take _ _ hwf
    · exact hwf
  generalize l.closeUnmatched.state.containers = cs at hwf1 ⊢
  cases hgl : cs.getLast? with
  | none => simp [hgl]
  | some c =>
    cases c with
    | list k0 =>
      by_cases hk0 : k0 = k
      · subst hk0; simp [hgl, Ne.symm hne]
      · have hbne : (some k0 != some k) = true := by simp [hk0]
        simpa [hbne] using containersWF_dropLast_not_list cs k0 hwf1 hgl k'
    | quote => simp [hgl]
    | item _ _ => simp [hgl]

private theorem containersWF_append_quote : ∀ cs, ContainersWF cs → (∀ k, cs.getLast? ≠ some (.list k)) →
    ContainersWF (cs ++ [.quote])
  | [], _, _ => trivial
  | [.quote], _, _ => trivial
  | [.item _ _], ⟨hw, _⟩, _ => ⟨hw, trivial⟩
  | [.list k], _, h => absurd (by simp) (h k)
  | .quote :: b :: bs, hwf, h => containersWF_append_quote (b :: bs) hwf (fun k => by simpa [List.getLast?_cons_cons] using h k)
  | .item _ _ :: b :: bs, ⟨hw, hwf⟩, h =>
    ⟨hw, containersWF_append_quote (b :: bs) hwf (fun k => by simpa [List.getLast?_cons_cons] using h k)⟩
  | .list _ :: .item _ _ :: bs, ⟨hw, hwf⟩, h =>
    ⟨hw, containersWF_append_quote bs hwf (fun k => by
      cases bs with
      | nil => simp
      | cons _ _ => simpa [List.getLast?_cons_cons] using h k)⟩
  | .list _ :: .quote :: _, hwf, _ => absurd hwf id
  | .list _ :: .list _ :: _, hwf, _ => absurd hwf id

private theorem containersWF_append_item (w : Nat) (e : Bool) (hw : 1 ≤ w) :
    ∀ cs, ContainersWF cs → ContainersWF (cs ++ [.item w e])
  | [], _ => ⟨hw, trivial⟩
  | [.quote], _ => ⟨hw, trivial⟩
  | [.item _ _], ⟨hw0, _⟩ => ⟨hw0, hw, trivial⟩
  | [.list _], _ => ⟨hw, trivial⟩
  | .quote :: b :: bs, hwf => containersWF_append_item w e hw (b :: bs) hwf
  | .item _ _ :: b :: bs, ⟨hw0, hwf⟩ => ⟨hw0, containersWF_append_item w e hw (b :: bs) hwf⟩
  | .list _ :: .item _ _ :: bs, ⟨hw0, hwf⟩ => ⟨hw0, containersWF_append_item w e hw bs hwf⟩
  | .list _ :: .quote :: _, hwf => absurd hwf id
  | .list _ :: .list _ :: _, hwf => absurd hwf id

private theorem containersWF_append_list_item (k : ListKind) (w : Nat) (e : Bool) (hw : 1 ≤ w) :
    ∀ cs, ContainersWF cs → (∀ k', cs.getLast? ≠ some (.list k')) → ContainersWF (cs ++ [.list k, .item w e])
  | [], _, _ => ⟨hw, trivial⟩
  | [.quote], _, _ => ⟨hw, trivial⟩
  | [.item _ _], ⟨hw0, _⟩, _ => ⟨hw0, hw, trivial⟩
  | [.list k0], _, h => absurd (by simp) (h k0)
  | .quote :: b :: bs, hwf, h =>
    containersWF_append_list_item k w e hw (b :: bs) hwf (fun k' => by simpa [List.getLast?_cons_cons] using h k')
  | .item _ _ :: b :: bs, ⟨hw0, hwf⟩, h =>
    ⟨hw0, containersWF_append_list_item k w e hw (b :: bs) hwf (fun k' => by simpa [List.getLast?_cons_cons] using h k')⟩
  | .list _ :: .item _ _ :: bs, ⟨hw0, hwf⟩, h =>
    ⟨hw0, containersWF_append_list_item k w e hw bs hwf (fun k' => by
      cases bs with
      | nil => simp
      | cons _ _ => simpa [List.getLast?_cons_cons] using h k')⟩
  | .list _ :: .quote :: _, hwf, _ => absurd hwf id
  | .list _ :: .list _ :: _, hwf, _ => absurd hwf id

private theorem openBlocks_noLeafAfterList (b : List Char) (lc : Bool) (l : Line) (c : Cur)
    (ml pt op : Bool) (hwf : ContainersWF l.state.containers) (hnl : NoLeafAfterList l.state) :
    NoLeafAfterList (openBlocks b lc l c ml pt op).1 := by
  unfold openBlocks
  dsimp only
  have hfinish : ∀ c', NoLeafAfterList
      (let at_ := (nonspace b c').1
       let blank := at_ == b.length
       if !op && lc && !blank then (l.setLeaf (l.state.leaf.feed (b.drop at_))).state
       else if pt && !blank then (l.setLeaf (l.state.leaf.feed (b.drop at_))).state
       else
         let l1 := l.closeUnmatched
         if blank then l1.state
         else ((l1.makeRoom none).setLeaf (.para (Defs.start.feed (b.drop at_)))).state) := by
    intro c'
    dsimp only
    split
    · intro hne k
      apply hnl _ k
      intro h0; rw [h0] at hne; exact hne rfl
    · split
      · intro hne k
        apply hnl _ k
        intro h0; rw [h0] at hne; exact hne rfl
      · split
        · intro hne k
          unfold Line.closeUnmatched at hne ⊢
          split at hne
          · exact absurd rfl hne
          · split
            · contradiction
            · exact hnl hne k
        · intro _ k
          have hwf1 : ContainersWF l.closeUnmatched.state.containers := by
            unfold Line.closeUnmatched
            split
            · exact containersWF_take _ _ hwf
            · exact hwf
          exact makeRoom_none_not_list l.closeUnmatched hwf1 k
  split
  · split
    · intro _ k; exact makeRoom_none_not_list l hwf k
    · simpa only [apply_ite Prod.fst] using hfinish c
  · split
    · rename_i hq
      have hwf' : ContainersWF ((l.makeRoom none).push .quote).state.containers :=
        containersWF_append_quote _ (makeRoom_wf_helper l none hwf) (makeRoom_none_not_list l hwf)
      have hnl' : NoLeafAfterList ((l.makeRoom none).push .quote).state := by
        intro _ k
        simp [Line.push]
      exact openBlocks_noLeafAfterList b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true hwf' hnl'
    · split
      · intro _ k; exact makeRoom_none_not_list l hwf k
      · split
        · intro _ k; exact makeRoom_none_not_list l hwf k
        · split
          · intro _ k; exact makeRoom_none_not_list l hwf k
          · intro _ k; exact makeRoom_none_not_list l hwf k
          · split
            · dsimp only
              split
              · intro _ k; exact makeRoom_none_not_list l hwf k
              · intro _ k; exact makeRoom_none_not_list l hwf k
            · split
              · intro hne; exact absurd rfl hne
              · split
                · intro _ k; exact makeRoom_none_not_list l hwf k
                · cases hlm : listMarker b c pt with
                  | none => simpa only [apply_ite Prod.fst] using hfinish c
                  | some m =>
                    dsimp only
                    have h1w : 1 ≤ m.width := by
                      unfold listMarker at hlm
                      simp only at hlm
                      split at hlm
                      · simp at hlm
                      · split at hlm
                        · simp at hlm
                        · split at hlm
                          · injection hlm with hlm; subst hlm; dsimp only; omega
                          · simp at hlm
                    have hwf_mr := makeRoom_wf_helper l (some m.kind) hwf
                    have hwf_m : ContainersWF ((if ((l.makeRoom (some m.kind)).state.containers.getLast? != some (.list m.kind)) = true
                        then (l.makeRoom (some m.kind)).push (.list m.kind)
                        else l.makeRoom (some m.kind)).push (.item m.width true)).state.containers := by
                      by_cases hfr : ((l.makeRoom (some m.kind)).state.containers.getLast? != some (.list m.kind)) = true
                      · simp only [hfr, ↓reduceIte, Line.push, List.append_assoc, List.cons_append, List.nil_append]
                        apply containersWF_append_list_item m.kind m.width true h1w _ hwf_mr
                        intro k hgl
                        by_cases heq : k = m.kind
                        · subst heq; simp [hgl] at hfr
                        · exact makeRoom_some_not_other_list l m.kind hwf k heq hgl
                      · simp only [hfr, Bool.false_eq_true, ↓reduceIte, Line.push]
                        exact containersWF_append_item m.width true h1w _ hwf_mr
                    have hnl_m : NoLeafAfterList ((if ((l.makeRoom (some m.kind)).state.containers.getLast? != some (.list m.kind)) = true
                        then (l.makeRoom (some m.kind)).push (.list m.kind)
                        else l.makeRoom (some m.kind)).push (.item m.width true)).state := by
                      intro _ k
                      simp [Line.push]
                    exact openBlocks_noLeafAfterList b lc _ m.cur false false true hwf_m hnl_m
termination_by b.length - c.pos
decreasing_by
  · have := quote_cursor_gt b c
    have := nonspace_ge b c
    have := lt_length_of_drop_head (by assumption)
    simp only [quoteCursor]
    omega
  · have := listMarker_cursor_gt b c pt m hlm
    omega

theorem step_noLeafAfterList (st : State) (b : List Char) (hwf : ContainersWF st.containers)
    (hnl : NoLeafAfterList st) : NoLeafAfterList (step st b) := by
  unfold step advance
  dsimp only
  cases hc : (if ((matchContainers b st.containers ⟨0, 0, false⟩ 0).2 == st.containers.length) = true then
      leafStep b st (matchContainers b st.containers ⟨0, 0, false⟩ 0).1 else Sum.inr st) with
  | inl o =>
    cases o with
    | none => exact hnl
    | some st' =>
      have hleaf : st'.leaf = .none := by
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
      intro hne; exact absurd hleaf hne
  | inr st' =>
    have hst' : st' = st ∨ st' = ⟨st.containers, .none⟩ := by
      split at hc
      · unfold leafStep at hc
        cases hl : st.leaf <;> simp only [hl] at hc
        · simp at hc; left; exact hc.symm
        · split at hc
          · simp at hc; right; exact hc.symm
          · simp at hc; left; exact hc.symm
        · split at hc <;> simp at hc
        · split at hc <;> simp at hc
        · split at hc
          · simp at hc; right; exact hc.symm
          · split at hc <;> simp at hc
        · split at hc
          · simp at hc
          · simp at hc; right; exact hc.symm
      · simp at hc; left; exact hc.symm
    rcases hst' with rfl | rfl
    · exact openBlocks_noLeafAfterList b _ _ _ _ _ _ hwf hnl
    · exact openBlocks_noLeafAfterList b _ _ _ _ _ _ hwf (fun hne => absurd rfl hne)

theorem stateBefore_wf_and_noLeaf (lines : List (List Char)) (n : Nat) :
    ContainersWF (stateBefore lines n).containers ∧ NoLeafAfterList (stateBefore lines n) := by
  simp only [stateBefore]
  generalize lines.take n = xs
  suffices ∀ st, ContainersWF st.containers → NoLeafAfterList st →
      ContainersWF (xs.foldl (fun s l => step s (lineText l)) st).containers ∧
      NoLeafAfterList (xs.foldl (fun s l => step s (lineText l)) st) by
    exact this State.init trivial (fun h => absurd rfl h)
  induction xs with
  | nil => intro st h1 h2; exact ⟨h1, h2⟩
  | cons x xs ih =>
    intro st h1 h2
    exact ih (step st (lineText x)) (step_containersWF st _ h1) (step_noLeafAfterList st _ h1 h2)

def CoversSpan (ts : List Tree) (a b : Nat) : Prop :=
  ∃ t ∈ ts, t.start ≤ a ∧ b ≤ t.stop

def nodeEffStop (n : Node) : Nat :=
  match n.kind with
  | .para ls => (ls.getLast?.map PLine.stop).getD 0
  | .quote => max n.stop ((n.children.getLast?.map Tree.stop).getD 0)
  | .fence _ => n.stop
  | .math _ _ => n.stop
  | .html => n.stop
  | .indented last _ _ => last
  | .item last => max last ((n.children.getLast?.map Tree.stop).getD last)
  | .list _ => (n.children.getLast?.map Tree.stop).getD 0

def CoversInBld (bl : Bld) (a b : Nat) : Prop :=
  CoversSpan bl.out a b ∨
    match bl.stack.getLast? with
    | none => False
    | some bot =>
      match bot.kind with
      | .para ls => ∃ pl ∈ ls, pl.lstart ≤ a ∧ b ≤ pl.stop
      | _ => bot.lstart ≤ a ∧ ∃ m ∈ bl.stack, b ≤ nodeEffStop m

def isContainerKind : Kind → Bool
  | .quote => true
  | .list _ => true
  | .item _ => true
  | _ => false

def BldGoodStack (ns : List Node) : Prop :=
  (∀ n ∈ ns.tail, isContainerKind n.kind = true) ∧
  (match ns with
    | n :: p :: _ =>
      match n.kind, p.kind with
      | .para _, .list _ => False
      | _, _ => True
    | _ => True)

private theorem bldGoodStack_of_corr (st : State) (bl : Bld) (hcorr : stackAbs bl = absOf st)
    (hnl : NoLeafAfterList st) : BldGoodStack bl.stack := by
  have hcont : ∀ (ns : List Node) (cs : List Container),
      ns.map nodeAbs = (cs.map cAbs).reverse → ∀ n ∈ ns, isContainerKind n.kind = true := by
    intro ns cs hmap n hn
    have hmem : nodeAbs n ∈ (cs.map cAbs).reverse := by
      rw [← hmap]; exact List.mem_map_of_mem hn
    rw [List.mem_reverse, List.mem_map] at hmem
    obtain ⟨c, _, hc⟩ := hmem
    cases hk : n.kind <;> cases c <;> simp [nodeAbs, cAbs, hk, isContainerKind] at hc ⊢
  unfold absOf stackAbs at hcorr
  cases hl : st.leaf with
  | none =>
    simp only [hl, leafAbs, List.nil_append] at hcorr
    have hall := hcont bl.stack st.containers hcorr
    refine ⟨fun n hn => hall n (List.mem_of_mem_tail hn), ?_⟩
    cases hs : bl.stack with
    | nil => trivial
    | cons n rest =>
      cases rest with
      | nil => trivial
      | cons p ps =>
        have hn := hall n (by rw [hs]; exact List.mem_cons_self)
        cases hk : n.kind <;> simp [hk, isContainerKind] at hn ⊢
  | _ =>
    have hleaf_len : (leafAbs st.leaf).length = 1 := by rw [hl]; rfl
    cases hs : bl.stack with
    | nil =>
      rw [hs] at hcorr
      have := congrArg List.length hcorr
      simp [hleaf_len] at this; omega
    | cons n rest =>
      rw [hs, List.map_cons] at hcorr
      have htail : rest.map nodeAbs = (st.containers.map cAbs).reverse := by
        cases hlf : leafAbs st.leaf with
        | nil => rw [hlf] at hleaf_len; simp at hleaf_len
        | cons a as =>
          cases as with
          | nil =>
            rw [hlf, List.singleton_append] at hcorr
            exact (List.cons.inj hcorr).2
          | cons _ _ => rw [hlf] at hleaf_len; simp at hleaf_len
      have hall := hcont rest st.containers htail
      refine ⟨hall, ?_⟩
      cases rest with
      | nil => trivial
      | cons p ps =>
        cases hk : n.kind with
        | para ls =>
          cases hp : p.kind with
          | list o =>
            exfalso
            have hne : st.leaf ≠ .none := by rw [hl]; simp
            have hgl : st.containers.getLast?.map cAbs = some (.l o) := by
              have hhead : (st.containers.map cAbs).reverse.head? = some (.l o) := by
                rw [← htail, List.map_cons]; simp [nodeAbs, hp]
              rw [List.head?_reverse, List.getLast?_map] at hhead
              exact hhead
            cases hlast : st.containers.getLast? with
            | none => rw [hlast] at hgl; simp at hgl
            | some c =>
              rw [hlast] at hgl
              cases c with
              | list k => exact hnl hne k hlast
              | quote => simp [cAbs] at hgl
              | item _ _ => simp [cAbs] at hgl
          | _ => simp [hk, hp]
        | _ => simp [hk]

private theorem bldGoodStack_closeTop (bl : Bld) (h : BldGoodStack bl.stack) :
    BldGoodStack bl.closeTop.stack := by
  obtain ⟨htail, _⟩ := h
  cases hs : bl.stack with
  | nil => simp [Bld.closeTop, hs, BldGoodStack]
  | cons n rest =>
    have hrest : ∀ m ∈ rest, isContainerKind m.kind = true := by
      simpa [hs] using htail
    have hcont_attach : ∀ (t : Tree) (l : Nat) (ns : List Node) (out : List Tree),
        (∀ m ∈ ns, isContainerKind m.kind = true) →
        BldGoodStack (Bld.attach t l ⟨ns, out⟩).stack := by
      intro t l ns out hns
      cases ns with
      | nil => simp [Bld.attach, BldGoodStack]
      | cons p ps =>
        simp only [Bld.attach]
        refine ⟨fun m hm => hns m (List.mem_cons_of_mem _ hm), ?_⟩
        have hp := hns p List.mem_cons_self
        cases ps with
        | nil => trivial
        | cons q qs => cases hk : p.kind <;> simp [hk, isContainerKind] at hp ⊢
    have hcont_bump : ∀ (s : Nat) (ns : List Node) (out : List Tree),
        (∀ m ∈ ns, isContainerKind m.kind = true) →
        ∀ m ∈ (Bld.mapTop (bumpItem s) ⟨ns, out⟩).stack, isContainerKind m.kind = true := by
      intro s ns out hns m hm
      cases ns with
      | nil => simp [Bld.mapTop] at hm
      | cons p ps =>
        simp only [Bld.mapTop] at hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · have hp := hns p List.mem_cons_self
          unfold bumpItem; split <;> simp_all [isContainerKind]
        · exact hns m (List.mem_cons_of_mem _ hm')
    have hcont_para : ∀ (le : Nat) (n0 : Node) (ls : List PLine) (st : Option Nat) (ns : List Node) (out : List Tree),
        (∀ m ∈ ns, isContainerKind m.kind = true) →
        BldGoodStack (Bld.paragraph le n0 ls st ⟨ns, out⟩).stack := by
      intro le n0 ls st ns out hns
      have h1 : ∀ m ∈ (Bld.defsBlock n0 ls (definitionLines (ls.map (·.text))) ⟨ns, out⟩).stack, isContainerKind m.kind = true := by
        unfold Bld.defsBlock
        dsimp only
        split
        · split
          · intro m hm; simp [Bld.attach] at hm
          · exact hns
        · split
          · exact hcont_bump _ _ _ hns
          · exact hns
        · exact hns
      unfold Bld.paragraph Bld.paraBlock
      dsimp only
      split
      · refine ⟨fun m hm => h1 m (List.mem_of_mem_tail hm), ?_⟩
        generalize hbl1 : Bld.defsBlock n0 ls (definitionLines (ls.map (·.text))) ⟨ns, out⟩ = bl1 at h1 ⊢
        cases hst : bl1.stack with
        | nil => trivial
        | cons p ps =>
          cases ps with
          | nil => trivial
          | cons q qs =>
            have hp := h1 p (by rw [hst]; exact List.mem_cons_self)
            cases hk : p.kind <;> simp [hk, isContainerKind] at hp ⊢
      · exact hcont_attach _ _ _ _ h1
    simp only [Bld.closeTop, hs]
    cases n.kind with
    | para ls => exact hcont_para _ _ _ _ _ _ hrest
    | _ => exact hcont_attach _ _ _ _ hrest

private theorem linesOK_mono_idx : ∀ {lo hi : Nat} {ls : List PLine},
    LinesOK lo hi ls → ∀ i j (hi' : i < ls.length) (hj' : j < ls.length), i ≤ j →
      (ls[i]'hi').lstart ≤ (ls[j]'hj').lstart ∧ (ls[i]'hi').stop ≤ (ls[j]'hj').stop
  | _, _, [], _, _, _, hi', _, _ => by simp at hi'
  | _, _, l :: ls, ⟨_, h2, h3, _, h5⟩, 0, 0, _, _, _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | _, _, l :: ls, ⟨_, h2, h3, _, h5⟩, 0, j + 1, _, hj', _ => by
    have hmem := LinesOK.mem h5 (List.getElem_mem (by simpa using hj'))
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    omega
  | _, _, l :: ls, ⟨_, _, _, _, h5⟩, i + 1, j + 1, hi', hj', hij =>
    linesOK_mono_idx h5 i j (by simpa using hi') (by simpa using hj') (by omega)

private theorem para_close_covers (le : Nat) (n : Node) (ls : List PLine) (setext : Option Nat) (out : List Tree)
    (a b : Nat) (hlok : LinesOK n.lstart le ls) (hpl : ∃ pl ∈ ls, pl.lstart ≤ a ∧ b ≤ pl.stop) :
    CoversSpan (Bld.paragraph le n ls setext ⟨[], out⟩).out a b := by
  obtain ⟨pl, hmem, ha, hb⟩ := hpl
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  let d := definitionLines (ls.map (·.text))
  have hd_le : d ≤ ls.length := by
    have := definitionLines_le (ls.map (·.text))
    simpa [d] using this
  unfold Bld.paragraph Bld.defsBlock Bld.paraBlock
  dsimp only
  by_cases hid : i < d
  · have hd_pos : 0 < definitionLines (ls.map (·.text)) := by dsimp [d] at hid; omega
    have hdm1 : d - 1 < ls.length := by omega
    have hget : ls[definitionLines (ls.map (·.text)) - 1]? = some (ls[d - 1]'hdm1) :=
      List.getElem?_eq_getElem hdm1
    rw [hget]
    simp only [hd_pos, ↓reduceIte, Bld.attach]
    have h0 := linesOK_mono_idx hlok 0 i (by omega) hi (Nat.zero_le _)
    have h0mem := LinesOK.mem hlok (List.getElem_mem (by omega : 0 < ls.length))
    have hdm := linesOK_mono_idx hlok i (d - 1) hi hdm1 (by omega)
    have hcov_def : CoversSpan (out ++ [Tree.snap n.lstart (.mk .defs n.start (ls[d - 1]'hdm1).stop [])]) a b := by
      refine ⟨Tree.snap n.lstart (.mk .defs n.start (ls[d - 1]'hdm1).stop []),
        List.mem_append_right _ List.mem_cons_self, ?_, ?_⟩
      · simp only [Tree.snap, Tree.start]; omega
      · simp only [Tree.snap, Tree.stop]; omega
    cases ls.drop d with
    | nil => exact hcov_def
    | cons first rest =>
      obtain ⟨t, ht, hta, htb⟩ := hcov_def
      exact ⟨t, List.mem_append_left _ ht, hta, htb⟩
  · have hdi : d ≤ i := by omega
    have hdrop_ne : ls.drop d ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp at this; omega
    cases hdrop : ls.drop d with
    | nil => exact absurd hdrop hdrop_ne
    | cons first rest =>
      have hfirst : first = ls[d]'(by omega) := by
        have h0 := congrArg (fun l => l[0]?) hdrop
        simp [List.getElem?_drop, List.getElem?_eq_getElem (by omega : d < ls.length)] at h0
        exact h0.symm
      have hdi_mono := linesOK_mono_idx hlok d i (by omega) hi hdi
      have hlast_ge : (ls[i]'hi).stop ≤ ((first :: rest).getLast (List.cons_ne_nil _ _)).stop := by
        have hne : ls ≠ [] := by intro h0; rw [h0] at hi; simp at hi
        have hgl : (first :: rest).getLast (List.cons_ne_nil _ _) = ls.getLast hne := by
          have h1 : (first :: rest).getLast? = ls.getLast? := by
            rw [← hdrop, List.getLast?_drop]
            have : ¬ ls.length ≤ d := by omega
            simp [this]
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), List.getLast?_eq_some_getLast hne] at h1
          exact Option.some.inj h1
        rw [hgl]
        exact (LinesOK.last_ge hne hlok).2 _ (List.getElem_mem hi)
      let stop := match setext with
        | some _ => le
        | none => ((first :: rest).getLast (List.cons_ne_nil _ _)).stop
      let tag := match setext with
        | some lv => Tag.heading lv
        | none => Tag.para
      have hstop_ge : b ≤ stop := by
        cases setext with
        | none => dsimp only [stop]; omega
        | some _ =>
          dsimp only [stop]
          have hmem_i := LinesOK.mem hlok (List.getElem_mem hi)
          omega
      have hout_attach : ∀ (out' : List Tree),
          CoversSpan (Bld.attach (.mk tag first.start stop []) first.lstart ⟨[], out'⟩).out a b := by
        intro out'
        refine ⟨Tree.snap first.lstart _, List.mem_append_right _ List.mem_cons_self, ?_, ?_⟩
        · simp only [Tree.snap, Tree.start]; rw [hfirst]; omega
        · simp only [Tree.snap, Tree.stop]; exact hstop_ge
      cases hget : ls[definitionLines (ls.map (·.text)) - 1]? with
      | none => exact hout_attach out
      | some last =>
        by_cases h0d : 0 < definitionLines (ls.map (·.text))
        · simp only [h0d, ↓reduceIte, Bld.attach]; exact hout_attach _
        · simp only [h0d, ↓reduceIte]; exact hout_attach out

private theorem fits_last_le {lo hi : Nat} {cs : List Tree} (hf : Fits lo hi cs) :
    (cs.getLast?.map Tree.stop).getD 0 ≤ hi := by
  cases hgl : cs.getLast? with
  | none => simp
  | some t =>
    simp only [Option.map_some, Option.getD_some]
    exact (hf.last hgl).2.1

private theorem nodeEffStop_le_of_nodeOK {n : Node} {hi : Nat} (hok : NodeOK n hi) (hcs : Fits n.start hi n.children)
    (hstop : n.stop ≤ hi) : nodeEffStop n ≤ hi := by
  obtain ⟨_, _, hk⟩ := hok
  cases hkind : n.kind with
  | quote =>
    simp only [nodeEffStop, hkind]
    have := fits_last_le hcs
    omega
  | list o =>
    simp only [nodeEffStop, hkind]
    exact fits_last_le hcs
  | item last =>
    simp only [KindOK, hkind] at hk
    simp only [nodeEffStop, hkind]
    have hfl := fits_last_le hcs
    cases hgl : n.children.getLast? with
    | none => simp; omega
    | some t =>
      rw [hgl] at hfl
      simp only [Option.map_some, Option.getD_some] at hfl ⊢
      omega
  | para ls =>
    simp only [KindOK, hkind] at hk
    simp only [nodeEffStop, hkind]
    cases hgl : ls.getLast? with
    | none => simp
    | some pl =>
      simp only [Option.map_some, Option.getD_some]
      exact (LinesOK.mem hk.2.1 (List.mem_of_getLast? hgl)).2.2.2
  | fence _ => simp only [nodeEffStop, hkind]; exact hstop
  | indented last _ _ =>
    simp only [KindOK, hkind] at hk
    simp only [nodeEffStop, hkind]; exact hk.2
  | math _ _ => simp only [nodeEffStop, hkind]; exact hstop
  | html => simp only [nodeEffStop, hkind]; exact hstop

private theorem attach_nodeEffStop_ge (p : Node) (t : Tree)
    (hfl : (p.children.getLast?.map Tree.stop).getD 0 ≤ t.stop) :
    nodeEffStop p ≤ nodeEffStop { p with children := p.children ++ [t] } ∧
    (p.kind = .quote ∨ (∃ o, p.kind = .list o) ∨ (∃ l, p.kind = .item l) →
      t.stop ≤ nodeEffStop { p with children := p.children ++ [t] }) := by
  have hgl : (p.children ++ [t]).getLast? = some t := by simp
  cases hk : p.kind with
  | quote =>
    simp only [nodeEffStop, hk, hgl, Option.map_some, Option.getD_some]
    exact ⟨by omega, fun _ => by omega⟩
  | list o =>
    simp only [nodeEffStop, hk, hgl, Option.map_some, Option.getD_some]
    exact ⟨by omega, fun _ => Nat.le_refl _⟩
  | item last =>
    simp only [nodeEffStop, hk, hgl, Option.map_some, Option.getD_some]
    cases h0 : p.children.getLast? with
    | none => simp only [Option.map_none, Option.getD_none]; exact ⟨by omega, fun _ => by omega⟩
    | some t0 =>
      simp only [h0, Option.map_some, Option.getD_some] at hfl ⊢
      exact ⟨by omega, fun _ => by omega⟩
  | para _ =>
    simp only [nodeEffStop, hk]
    exact ⟨Nat.le_refl _, fun h => by rcases h with h | ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h⟩
  | fence _ =>
    simp only [nodeEffStop, hk]
    exact ⟨Nat.le_refl _, fun h => by rcases h with h | ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h⟩
  | indented _ _ _ =>
    simp only [nodeEffStop, hk]
    exact ⟨Nat.le_refl _, fun h => by rcases h with h | ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h⟩
  | math _ _ =>
    simp only [nodeEffStop, hk]
    exact ⟨Nat.le_refl _, fun h => by rcases h with h | ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h⟩
  | html =>
    simp only [nodeEffStop, hk]
    exact ⟨Nat.le_refl _, fun h => by rcases h with h | ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h⟩

private theorem bumpItem_nodeEffStop_ge (s : Nat) (p : Node) :
    nodeEffStop p ≤ nodeEffStop (bumpItem s p) ∧
    (∀ last, p.kind = .item last → s ≤ nodeEffStop (bumpItem s p)) := by
  unfold bumpItem
  cases hk : p.kind with
  | item last =>
    simp only [nodeEffStop, hk]
    cases p.children.getLast? with
    | none => simp; omega
    | some t => simp; omega
  | _ => exact ⟨Nat.le_refl _, fun _ h => by simp at h⟩

private theorem mem_out_attach {t0 t : Tree} {l : Nat} {bl : Bld} (h : t ∈ bl.out) :
    t ∈ (bl.attach t0 l).out := by
  cases bl with
  | mk s o => cases s <;> simp [Bld.attach, h]

private theorem mem_out_mapTop {f : Node → Node} {t : Tree} {bl : Bld} (h : t ∈ bl.out) :
    t ∈ (bl.mapTop f).out := by
  cases bl with
  | mk s o => cases s <;> simp [Bld.mapTop, h]

private theorem mem_out_defsBlock {n : Node} {ls : List PLine} {d : Nat} {t : Tree} {bl : Bld}
    (h : t ∈ bl.out) : t ∈ (bl.defsBlock n ls d).out := by
  unfold Bld.defsBlock
  split
  · split
    · exact mem_out_attach h
    · exact h
  · split
    · exact mem_out_mapTop h
    · exact h
  · exact h

private theorem mem_out_paraBlock {le : Nat} {s : Option Nat} {ls : List PLine} {t : Tree} {bl : Bld}
    (h : t ∈ bl.out) : t ∈ (bl.paraBlock le s ls).out := by
  unfold Bld.paraBlock
  split
  · exact h
  · exact mem_out_attach h

private theorem mem_out_paragraph {le : Nat} {n : Node} {ls : List PLine} {s : Option Nat} {t : Tree} {bl : Bld}
    (h : t ∈ bl.out) : t ∈ (bl.paragraph le n ls s).out :=
  mem_out_paraBlock (mem_out_defsBlock h)

private theorem mem_out_closeTop {t : Tree} {bl : Bld} (h : t ∈ bl.out) :
    t ∈ bl.closeTop.out := by
  unfold Bld.closeTop
  split
  · exact h
  · split
    · exact mem_out_paragraph h
    all_goals exact mem_out_attach h

private theorem closeTop_covers {bl : Bld} {hi a b : Nat}
    (hgood : BldGoodStack bl.stack)
    (hok : ∀ n ∈ bl.stack, NodeOK n hi ∧ n.stop ≤ hi)
    (hstk : StackOK hi bl.out bl.stack)
    (hq : ∀ n ∈ bl.stack, n.kind = .quote →
      (match bl.stack with
        | h :: _ => match h.kind with | .quote | .para _ => hi ≤ n.stop | _ => True
        | [] => True))
    (hcov : CoversInBld bl a b) :
    CoversInBld bl.closeTop a b := by
  rcases hcov with ⟨t, ht, hta, htb⟩ | hstack
  · exact Or.inl ⟨t, mem_out_closeTop ht, hta, htb⟩
  · cases hs : bl.stack with
    | nil => rw [hs] at hstack; simp at hstack
    | cons n rest =>
      cases rest with
      | nil =>
        rw [hs] at hstack
        simp only [List.getLast?_singleton] at hstack
        left
        have hn_ok := (hok n (by rw [hs]; exact List.mem_cons_self)).1
        have hn_cs : Fits n.start hi n.children := by rw [hs] at hstk; exact hstk.1
        simp only [Bld.closeTop, hs]
        cases hkind : n.kind with
        | para ls =>
          rw [hkind] at hstack
          have hlk := hn_ok.2.2
          simp only [KindOK, hkind] at hlk
          exact para_close_covers hi n ls none bl.out a b hlk.2.1 hstack
        | quote =>
          rw [hkind] at hstack
          obtain ⟨ha, m, hm, hb⟩ := hstack
          have hm' : m = n := by simpa using hm
          subst m
          have hfl := fits_last_le hn_cs
          have hqn : hi ≤ n.stop := by
            have h0 := hq n (by rw [hs]; exact List.mem_cons_self) hkind
            simpa [hs, hkind] using h0
          simp only [nodeEffStop, hkind] at hb
          refine ⟨Tree.snap n.lstart (.mk .quote n.start n.stop n.children),
            List.mem_append_right _ List.mem_cons_self, ?_, ?_⟩
          · simp [Tree.snap, Tree.start]; exact ha
          · simp [Tree.snap, Tree.stop]; omega
        | list o =>
          rw [hkind] at hstack
          obtain ⟨ha, m, hm, hb⟩ := hstack
          have hm' : m = n := by simpa using hm
          subst m
          simp only [nodeEffStop, hkind] at hb
          refine ⟨Tree.snap n.lstart (.mk (.list o) n.start ((n.children.getLast?.map Tree.stop).getD n.stop) n.children),
            List.mem_append_right _ List.mem_cons_self, ?_, ?_⟩
          · simp [Tree.snap, Tree.start]; exact ha
          · simp only [Tree.snap, Tree.stop]
            cases hgc : n.children.getLast? with
            | none => rw [hgc] at hb; simp at hb; omega
            | some tc => rw [hgc] at hb; simp at hb ⊢; exact hb
        | item last =>
          rw [hkind] at hstack
          obtain ⟨ha, m, hm, hb⟩ := hstack
          have hm' : m = n := by simpa using hm
          subst m
          simp only [nodeEffStop, hkind] at hb
          refine ⟨Tree.snap n.lstart (.mk .item n.start (max last ((n.children.getLast?.map Tree.stop).getD last)) n.children),
            List.mem_append_right _ List.mem_cons_self, ?_, ?_⟩
          · simp [Tree.snap, Tree.start]; exact ha
          · simp only [Tree.snap, Tree.stop]; exact hb
        | fence ls =>
          rw [hkind] at hstack
          obtain ⟨ha, m, hm, hb⟩ := hstack
          have hm' : m = n := by simpa using hm
          subst m
          simp only [nodeEffStop, hkind] at hb
          exact ⟨Tree.snap n.lstart (.mk .fence n.start n.stop [] ls),
            List.mem_append_right _ List.mem_cons_self, by simp [Tree.snap, Tree.start]; exact ha,
            by simp [Tree.snap, Tree.stop]; exact hb⟩
        | indented last ls bs =>
          rw [hkind] at hstack
          obtain ⟨ha, m, hm, hb⟩ := hstack
          have hm' : m = n := by simpa using hm
          subst m
          simp only [nodeEffStop, hkind] at hb
          exact ⟨Tree.snap n.lstart (.mk .indented n.start last [] ls),
            List.mem_append_right _ List.mem_cons_self, by simp [Tree.snap, Tree.start]; exact ha,
            by simp [Tree.snap, Tree.stop]; exact hb⟩
        | math cl ls =>
          rw [hkind] at hstack
          obtain ⟨ha, m, hm, hb⟩ := hstack
          have hm' : m = n := by simpa using hm
          subst m
          simp only [nodeEffStop, hkind] at hb
          exact ⟨Tree.snap n.lstart (.mk (.math cl) n.start n.stop [] ls),
            List.mem_append_right _ List.mem_cons_self, by simp [Tree.snap, Tree.start]; exact ha,
            by simp [Tree.snap, Tree.stop]; exact hb⟩
        | html =>
          rw [hkind] at hstack
          obtain ⟨ha, m, hm, hb⟩ := hstack
          have hm' : m = n := by simpa using hm
          subst m
          simp only [nodeEffStop, hkind] at hb
          exact ⟨Tree.snap n.lstart (.mk .html n.start n.stop []),
            List.mem_append_right _ List.mem_cons_self, by simp [Tree.snap, Tree.start]; exact ha,
            by simp [Tree.snap, Tree.stop]; exact hb⟩
      | cons p ps =>
        right
        rw [hs] at hstack hstk hgood
        have hbot_mem : ∀ bot, (p :: ps).getLast? = some bot → isContainerKind bot.kind = true := by
          intro bot hgl
          exact hgood.1 bot (List.mem_of_getLast? hgl)
        have hgl_eq : (n :: p :: ps).getLast? = (p :: ps).getLast? := rfl
        rw [hgl_eq] at hstack
        cases hgl : (p :: ps).getLast? with
        | none => simp at hgl
        | some bot =>
          rw [hgl] at hstack
          have hbot_c := hbot_mem bot hgl
          have hbot_not_para : ∀ ls, bot.kind ≠ .para ls := by
            intro ls heq; rw [heq] at hbot_c; simp [isContainerKind] at hbot_c
          have ⟨ha, m, hm, hb⟩ : bot.lstart ≤ a ∧ ∃ m ∈ n :: p :: ps, b ≤ nodeEffStop m := by
            cases hbk : bot.kind with
            | para ls => exact absurd hbk (hbot_not_para ls)
            | _ => simpa [hbk] using hstack
          have hp_c : isContainerKind p.kind = true := hgood.1 p List.mem_cons_self
          have hp_or : p.kind = .quote ∨ (∃ o, p.kind = .list o) ∨ (∃ l, p.kind = .item l) := by
            cases hpk : p.kind with
            | quote => left; rfl
            | list o => right; left; exact ⟨o, rfl⟩
            | item l => right; right; exact ⟨l, rfl⟩
            | _ => simp [hpk, isContainerKind] at hp_c
          have hp_fits : Fits p.start n.start p.children := hstk.2.2.1
          have hn_ok := (hok n (by rw [hs]; exact List.mem_cons_self)).1
          have hn_cs : Fits n.start hi n.children := hstk.1
          have hattach_ok : ∀ (t : Tree), n.start ≤ t.stop → nodeEffStop n ≤ t.stop →
              match (Bld.attach t n.lstart ⟨p :: ps, bl.out⟩).stack.getLast? with
              | none => False
              | some bot' =>
                match bot'.kind with
                | .para ls => ∃ pl ∈ ls, pl.lstart ≤ a ∧ b ≤ pl.stop
                | _ => bot'.lstart ≤ a ∧ ∃ m' ∈ (Bld.attach t n.lstart ⟨p :: ps, bl.out⟩).stack, b ≤ nodeEffStop m' := by
            intro t ht_ge ht_eff
            simp only [Bld.attach]
            have hstep := attach_nodeEffStop_ge p t (Nat.le_trans (fits_last_le hp_fits) ht_ge)
            cases hps : ps with
            | nil =>
              subst hps
              simp only [List.getLast?_singleton] at hgl ⊢
              injection hgl with hgl; subst hgl
              have hnotp : ∀ ls, ({ p with children := p.children ++ [t] }).kind ≠ .para ls := hbot_not_para
              have hgoal : p.lstart ≤ a ∧ ∃ m' ∈ [{ p with children := p.children ++ [t] }], b ≤ nodeEffStop m' := by
                refine ⟨ha, { p with children := p.children ++ [t] }, List.mem_cons_self, ?_⟩
                rcases List.mem_cons.mp hm with rfl | hm1
                · exact Nat.le_trans hb (Nat.le_trans ht_eff (hstep.2 hp_or))
                · have : m = p := by simpa using hm1
                  subst this
                  exact Nat.le_trans hb hstep.1
              cases hbk : p.kind with
              | para ls => exact absurd hbk (hbot_not_para ls)
              | _ => simpa [hbk] using hgoal
            | cons q qs =>
              subst hps
              have hgl' : (({ p with children := p.children ++ [t] }) :: q :: qs).getLast? = some bot := by
                simpa [List.getLast?_cons_cons] using hgl
              rw [hgl']
              have hgoal : bot.lstart ≤ a ∧ ∃ m' ∈ ({ p with children := p.children ++ [t] }) :: q :: qs, b ≤ nodeEffStop m' := by
                refine ⟨ha, ?_⟩
                rcases List.mem_cons.mp hm with rfl | hm1
                · exact ⟨{ p with children := p.children ++ [t] }, List.mem_cons_self,
                    Nat.le_trans hb (Nat.le_trans ht_eff (hstep.2 hp_or))⟩
                · rcases List.mem_cons.mp hm1 with hmp | hm2
                  · subst m; exact ⟨{ p with children := p.children ++ [t] }, List.mem_cons_self, Nat.le_trans hb hstep.1⟩
                  · exact ⟨m, List.mem_cons_of_mem _ hm2, hb⟩
              cases hbk : bot.kind with
              | para ls => exact absurd hbk (hbot_not_para ls)
              | _ => simpa [hbk] using hgoal
          simp only [Bld.closeTop, hs]
          cases hkind : n.kind with
          | quote =>
            apply hattach_ok
            · exact Nat.le_of_lt hn_ok.2.1
            · have hfl := fits_last_le hn_cs
              have hqn : hi ≤ n.stop := by
                have h0 := hq n (by rw [hs]; exact List.mem_cons_self) hkind
                simpa [hs, hkind] using h0
              simp only [nodeEffStop, hkind, Tree.stop]; omega
          | list o =>
            apply hattach_ok
            · cases hglc : n.children.getLast? with
              | none => simp only [Option.map_none, Option.getD_none, Tree.stop]; exact Nat.le_of_lt hn_ok.2.1
              | some tc =>
                simp only [Option.map_some, Option.getD_some, Tree.stop]
                exact Nat.le_of_lt (hn_cs.last hglc).1
            · simp only [nodeEffStop, hkind, Tree.stop]
              cases n.children.getLast? <;> simp
          | item last =>
            have hlk := hn_ok.2.2; simp only [KindOK, hkind] at hlk
            apply hattach_ok
            · simp only [Tree.stop]; omega
            · simp only [nodeEffStop, hkind, Tree.stop]; exact Nat.le_refl _
          | fence ls =>
            apply hattach_ok
            · exact Nat.le_of_lt hn_ok.2.1
            · simp only [nodeEffStop, hkind, Tree.stop]; exact Nat.le_refl _
          | indented last ls bs =>
            have hlk := hn_ok.2.2; simp only [KindOK, hkind] at hlk
            apply hattach_ok
            · exact Nat.le_of_lt hlk.1
            · simp only [nodeEffStop, hkind, Tree.stop]; exact Nat.le_refl _
          | math cl ls =>
            apply hattach_ok
            · exact Nat.le_of_lt hn_ok.2.1
            · simp only [nodeEffStop, hkind, Tree.stop]; exact Nat.le_refl _
          | html =>
            apply hattach_ok
            · exact Nat.le_of_lt hn_ok.2.1
            · simp only [nodeEffStop, hkind, Tree.stop]; exact Nat.le_refl _
          | para ls =>
            dsimp only
            have hlk := hn_ok.2.2; simp only [KindOK, hkind] at hlk
            have hp_not_list : ∀ o, p.kind ≠ .list o := by
              intro o hpl
              have hbad := hgood.2
              simp [hkind, hpl] at hbad
            let d := definitionLines (ls.map (·.text))
            have hd_le : d ≤ ls.length := by
              have := definitionLines_le (ls.map (·.text))
              simpa [d] using this
            have hls_last : nodeEffStop n = (ls.getLast hlk.1).stop := by
              simp only [nodeEffStop, hkind, List.getLast?_eq_some_getLast hlk.1, Option.map_some, Option.getD_some]
            have hls_stop_ge : n.start ≤ (ls.getLast hlk.1).stop := by
              have hm1 := hlk.2.2 _ (List.getLast_mem hlk.1)
              have hm2 := LinesOK.mem hlk.2.1 (List.getLast_mem hlk.1)
              omega
            have hls_stop_le : (ls.getLast hlk.1).stop ≤ hi :=
              (LinesOK.mem hlk.2.1 (List.getLast_mem hlk.1)).2.2.2
            unfold Bld.paragraph Bld.defsBlock Bld.paraBlock
            dsimp only
            by_cases hdlt : d < ls.length
            · have hdrop_ne : ls.drop d ≠ [] := by
                intro h0; have := congrArg List.length h0; simp at this; omega
              cases hdrop : ls.drop d with
              | nil => exact absurd hdrop hdrop_ne
              | cons first rest' =>
                have hgl_drop : (first :: rest').getLast (List.cons_ne_nil _ _) = ls.getLast hlk.1 := by
                  have h1 : (first :: rest').getLast? = ls.getLast? := by
                    rw [← hdrop, List.getLast?_drop]
                    have : ¬ ls.length ≤ d := by omega
                    simp [this]
                  rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), List.getLast?_eq_some_getLast hlk.1] at h1
                  exact Option.some.inj h1
                have hstep_gen : ∀ (p' : Node), p'.lstart = p.lstart → p'.children = p.children →
                    nodeEffStop p ≤ nodeEffStop p' →
                    (p'.kind = .quote ∨ (∃ o, p'.kind = .list o) ∨ (∃ l, p'.kind = .item l)) →
                    (∀ ls0, p'.kind ≠ .para ls0) →
                    match (Bld.attach (.mk .para first.start ((first :: rest').getLast (List.cons_ne_nil _ _)).stop [])
                        first.lstart ⟨p' :: ps, bl.out⟩).stack.getLast? with
                    | none => False
                    | some bot' =>
                      match bot'.kind with
                      | .para ls0 => ∃ pl ∈ ls0, pl.lstart ≤ a ∧ b ≤ pl.stop
                      | _ => bot'.lstart ≤ a ∧ ∃ m' ∈ (Bld.attach (.mk .para first.start
                          ((first :: rest').getLast (List.cons_ne_nil _ _)).stop []) first.lstart ⟨p' :: ps, bl.out⟩).stack,
                          b ≤ nodeEffStop m' := by
                  intro p' hpl' hpc' hpeff hp'or hp'np
                  simp only [Bld.attach]
                  have hfl' : (p'.children.getLast?.map Tree.stop).getD 0 ≤
                      ((first :: rest').getLast (List.cons_ne_nil _ _)).stop := by
                    rw [hpc', hgl_drop]
                    exact Nat.le_trans (fits_last_le hp_fits) hls_stop_ge
                  let t_p : Tree := .mk .para first.start ((first :: rest').getLast (List.cons_ne_nil _ _)).stop []
                  have hst := attach_nodeEffStop_ge p' t_p hfl'
                  cases hps : ps with
                  | nil =>
                    subst hps
                    simp only [List.getLast?_singleton] at hgl ⊢
                    injection hgl with hgl; subst hgl
                    have hgoal : p'.lstart ≤ a ∧ ∃ m' ∈ [{ p' with children := p'.children ++ [t_p] }], b ≤ nodeEffStop m' := by
                      refine ⟨by rw [hpl']; exact ha, { p' with children := p'.children ++ [t_p] }, List.mem_cons_self, ?_⟩
                      rcases List.mem_cons.mp hm with rfl | hm1
                      · rw [hls_last, ← hgl_drop] at hb
                        exact Nat.le_trans hb (hst.2 hp'or)
                      · have : m = p := by simpa using hm1
                        subst m
                        exact Nat.le_trans hb (Nat.le_trans hpeff hst.1)
                    cases hbk : p'.kind with
                    | para ls0 => exact absurd hbk (hp'np ls0)
                    | _ => simpa [hbk] using hgoal
                  | cons q qs =>
                    subst hps
                    have hgl' : (({ p' with children := p'.children ++ [t_p] }) :: q :: qs).getLast? = some bot := by
                      simpa [List.getLast?_cons_cons] using hgl
                    rw [hgl']
                    have hgoal : bot.lstart ≤ a ∧ ∃ m' ∈ ({ p' with children := p'.children ++ [t_p] }) :: q :: qs, b ≤ nodeEffStop m' := by
                      refine ⟨ha, ?_⟩
                      rcases List.mem_cons.mp hm with rfl | hm1
                      · rw [hls_last, ← hgl_drop] at hb
                        exact ⟨{ p' with children := p'.children ++ [t_p] }, List.mem_cons_self,
                          Nat.le_trans hb (hst.2 hp'or)⟩
                      · rcases List.mem_cons.mp hm1 with hmp | hm2
                        · subst m; exact ⟨{ p' with children := p'.children ++ [t_p] }, List.mem_cons_self,
                            Nat.le_trans hb (Nat.le_trans hpeff hst.1)⟩
                        · exact ⟨m, List.mem_cons_of_mem _ hm2, hb⟩
                    cases hbk : bot.kind with
                    | para ls0 => exact absurd hbk (hbot_not_para ls0)
                    | _ => simpa [hbk] using hgoal
                cases hget : ls[definitionLines (ls.map (·.text)) - 1]? with
                | none =>
                  dsimp only
                  exact hstep_gen p rfl rfl (Nat.le_refl _) hp_or (fun ls0 h0 => by rw [h0] at hp_c; simp [isContainerKind] at hp_c)
                | some last =>
                  by_cases h0d : 0 < definitionLines (ls.map (·.text))
                  · simp only [h0d, ↓reduceIte, Bld.mapTop]
                    apply hstep_gen (bumpItem last.stop p)
                    · unfold bumpItem; split <;> rfl
                    · unfold bumpItem; split <;> rfl
                    · exact (bumpItem_nodeEffStop_ge last.stop p).1
                    · unfold bumpItem; cases hpk : p.kind <;> simp [hpk] at hp_or ⊢
                    · intro ls0; unfold bumpItem; cases hpk : p.kind <;> simp [hpk, isContainerKind] at hp_c ⊢
                  · simp only [h0d, ↓reduceIte]
                    exact hstep_gen p rfl rfl (Nat.le_refl _) hp_or (fun ls0 h0 => by rw [h0] at hp_c; simp [isContainerKind] at hp_c)
            · have hdeq : d = ls.length := by omega
              have hdrop_nil : ls.drop (definitionLines (ls.map (·.text))) = [] :=
                List.drop_eq_nil_of_le (by dsimp [d] at hdeq; omega)
              rw [hdrop_nil]
              have hd_pos : 0 < definitionLines (ls.map (·.text)) := by
                have : 0 < ls.length := List.length_pos_iff.mpr hlk.1
                dsimp [d] at hdeq; omega
              have hdm1 : d - 1 < ls.length := by omega
              have hget : ls[definitionLines (ls.map (·.text)) - 1]? = some (ls[d - 1]'hdm1) :=
                List.getElem?_eq_getElem hdm1
              have hlast_eq : (ls[d - 1]'hdm1) = ls.getLast hlk.1 := by
                rw [List.getLast_eq_getElem]
                congr 1; omega
              rw [hget]
              simp only [hd_pos, ↓reduceIte, Bld.mapTop]
              have hbg := bumpItem_nodeEffStop_ge (ls[d - 1]'hdm1).stop p
              have hnp_le : nodeEffStop n ≤ nodeEffStop (bumpItem (ls[d - 1]'hdm1).stop p) := by
                rw [hls_last, ← hlast_eq]
                rcases hp_or with hq_p | ⟨o, hl_p⟩ | ⟨l, hi_p⟩
                · have hqp : hi ≤ p.stop := by
                    have h0 := hq p (by rw [hs]; exact List.mem_cons_of_mem _ List.mem_cons_self) hq_p
                    simpa [hs, hkind] using h0
                  have hbm : bumpItem (ls[d - 1]'hdm1).stop p = p := by unfold bumpItem; simp [hq_p]
                  rw [hbm]
                  simp only [nodeEffStop, hq_p]
                  rw [hlast_eq]; omega
                · exact absurd hl_p (hp_not_list o)
                · exact hbg.2 l hi_p
              cases hps : ps with
              | nil =>
                subst hps
                simp only [List.getLast?_singleton] at hgl ⊢
                injection hgl with hgl; subst hgl
                have hpl_eq : (bumpItem (ls[d - 1]'hdm1).stop p).lstart = p.lstart := by unfold bumpItem; split <;> rfl
                have hgoal : (bumpItem (ls[d - 1]'hdm1).stop p).lstart ≤ a ∧
                    ∃ m' ∈ [bumpItem (ls[d - 1]'hdm1).stop p], b ≤ nodeEffStop m' := by
                  refine ⟨by rw [hpl_eq]; exact ha, bumpItem (ls[d - 1]'hdm1).stop p, List.mem_cons_self, ?_⟩
                  rcases List.mem_cons.mp hm with rfl | hm1
                  · exact Nat.le_trans hb hnp_le
                  · have : m = p := by simpa using hm1
                    subst this; exact Nat.le_trans hb hbg.1
                have hnp_para : ∀ ls0, (bumpItem (ls[d - 1]'hdm1).stop p).kind ≠ .para ls0 := by
                  intro ls0; unfold bumpItem; cases hpk : p.kind <;> simp [hpk, isContainerKind] at hp_c ⊢
                cases hbk : (bumpItem (ls[d - 1]'hdm1).stop p).kind with
                | para ls0 => exact absurd hbk (hnp_para ls0)
                | _ => simpa [hbk] using hgoal
              | cons q qs =>
                subst hps
                have hgl' : (bumpItem (ls[d - 1]'hdm1).stop p :: q :: qs).getLast? = some bot := by
                  simpa [List.getLast?_cons_cons] using hgl
                rw [hgl']
                have hgoal : bot.lstart ≤ a ∧ ∃ m' ∈ bumpItem (ls[d - 1]'hdm1).stop p :: q :: qs, b ≤ nodeEffStop m' := by
                  refine ⟨ha, ?_⟩
                  rcases List.mem_cons.mp hm with rfl | hm1
                  · exact ⟨bumpItem (ls[d - 1]'hdm1).stop p, List.mem_cons_self, Nat.le_trans hb hnp_le⟩
                  · rcases List.mem_cons.mp hm1 with hmp | hm2
                    · subst m; exact ⟨bumpItem (ls[d - 1]'hdm1).stop p, List.mem_cons_self, Nat.le_trans hb hbg.1⟩
                    · exact ⟨m, List.mem_cons_of_mem _ hm2, hb⟩
                cases hbk : bot.kind with
                | para ls0 => exact absurd hbk (hbot_not_para ls0)
                | _ => simpa [hbk] using hgoal

private theorem closeAll_covers (pos a b : Nat) (bl : Bld)
    (hpre : PreInv pos bl) (hgood : BldGoodStack bl.stack) (hcov : CoversInBld bl a b) :
    CoversSpan bl.closeAll.out a b := by
  unfold Bld.closeAll
  split
  · rename_i hnil
    rcases hcov with hout | hstk
    · exact hout
    · rw [hnil] at hstk; simp at hstk
  · rename_i hne
    have hinv : Inv ⟨pos, pos, []⟩ .pre bl := hpre.inv ⟨pos, pos, []⟩ rfl (Nat.le_refl _)
    have hok : ∀ n ∈ bl.stack, NodeOK n pos ∧ n.stop ≤ pos := by
      intro n hn
      have hnq := hinv.nodes n hn
      have hst : n.stop = pos := hinv.phase n hn
      refine ⟨?_, by omega⟩
      have h1 := hnq.1
      simp only [frontier, hst, Nat.max_self] at h1
      exact h1
    have hq : ∀ n ∈ bl.stack, n.kind = .quote →
        (match bl.stack with
          | h :: _ => match h.kind with | .quote | .para _ => pos ≤ n.stop | _ => True
          | [] => True) := by
      intro n hn _
      have hst := hinv.phase n hn
      dsimp only at hst
      cases hs : bl.stack with
      | nil => trivial
      | cons h _ => dsimp only; cases h.kind <;> first | omega | trivial
    have hcov' := closeTop_covers hgood hok hinv.stack hq hcov
    have hgood' := bldGoodStack_closeTop bl hgood
    have hinv' : Inv ⟨pos, pos, []⟩ .pre bl.closeTop := close_inv hinv
    have hpre' : PreInv pos bl.closeTop :=
      ⟨hinv'.stack, fun n hn => by
        have hnq := hinv'.nodes n hn
        have hst := hinv'.phase n hn
        have h1 := hnq.1
        simp only [frontier, hst, Nat.max_self] at h1
        exact ⟨h1, hst⟩⟩
    exact closeAll_covers pos a b bl.closeTop hpre' hgood' hcov'
termination_by bl.stack.length
decreasing_by exact Bld.closeTop_length bl (by assumption)

private theorem endLine_covers {bl : Bld} {le a b : Nat}
    (hle : ∀ n ∈ bl.stack, n.stop ≤ le) (hcov : CoversInBld bl a b) :
    CoversInBld (bl.endLine le) a b := by
  rcases hcov with hout | hstk
  · exact Or.inl hout
  · right
    cases hs : bl.stack with
    | nil => rw [hs] at hstk; simp at hstk
    | cons n rest =>
      rw [hs] at hstk
      have hgl_map : ((n :: rest).map fun m => { m with stop := le }).getLast? =
          (n :: rest).getLast?.map (fun m => { m with stop := le }) := List.getLast?_map
      simp only [Bld.endLine, hs, hgl_map]
      cases hgl : (n :: rest).getLast? with
      | none => simp at hgl
      | some bot =>
        rw [hgl] at hstk
        simp only [Option.map_some]
        cases hbk : bot.kind with
        | para ls => simpa [hbk] using hstk
        | _ =>
          simp only [hbk] at hstk ⊢
          obtain ⟨ha, m, hm, hb⟩ := hstk
          refine ⟨ha, { m with stop := le }, List.mem_map_of_mem hm, ?_⟩
          have hml := hle m (by rw [hs]; exact hm)
          cases hmk : m.kind <;> simp [nodeEffStop, hmk] at hb ⊢ <;> omega

private theorem endLine_covers_self {bl : Bld} {ls le : Nat}
    (hbot : ∀ bot, bl.stack.getLast? = some bot → bot.lstart ≤ ls ∧ (∀ ps, bot.kind ≠ .para ps))
    (hm : ∃ m ∈ bl.stack, m.kind = .quote ∨ (∃ fs, m.kind = .fence fs) ∨ (∃ cl ms, m.kind = .math cl ms) ∨ m.kind = .html) :
    CoversInBld (bl.endLine le) ls le := by
  right
  obtain ⟨m, hm_mem, hm_k⟩ := hm
  have hne : bl.stack ≠ [] := List.ne_nil_of_mem hm_mem
  cases hgl : bl.stack.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne
  | some bot =>
    obtain ⟨hbl, hbnp⟩ := hbot bot hgl
    have hgl_map : (bl.stack.map fun x => { x with stop := le }).getLast? = some { bot with stop := le } := by
      rw [List.getLast?_map, hgl]; rfl
    simp only [Bld.endLine, hgl_map]
    have hgoal : bot.lstart ≤ ls ∧ ∃ m' ∈ bl.stack.map (fun x => { x with stop := le }), le ≤ nodeEffStop m' := by
      refine ⟨hbl, { m with stop := le }, List.mem_map_of_mem hm_mem, ?_⟩
      rcases hm_k with hk | ⟨fs, hk⟩ | ⟨cl, ms, hk⟩ | hk <;> simp [nodeEffStop, hk] <;> omega
    cases hbk : bot.kind with
    | para ps => exact absurd hbk (hbnp ps)
    | _ => simpa [hbk] using hgoal

private theorem push_covers_pres {c : Ctx} {k : Kind} {p a b : Nat} {bl : Bld}
    (hcov : CoversInBld bl a b) : CoversInBld (bl.push c k p) a b := by
  rcases hcov with hout | hstk
  · exact Or.inl hout
  · right
    cases hs : bl.stack with
    | nil => rw [hs] at hstk; simp at hstk
    | cons n rest =>
      rw [hs] at hstk
      simp only [Bld.push, hs]
      have hgl : (({ kind := k, lstart := c.ls, start := c.ls + p, stop := c.le, children := [] } : Node) :: n :: rest).getLast? =
          (n :: rest).getLast? := rfl
      rw [hgl]
      cases hlast : (n :: rest).getLast? with
      | none => rw [hlast] at hstk; exact hstk
      | some bot =>
        rw [hlast] at hstk
        cases hbk : bot.kind with
        | para ls => simpa [hbk] using hstk
        | _ =>
          simp only [hbk] at hstk ⊢
          obtain ⟨ha, m, hm, hb⟩ := hstk
          exact ⟨ha, m, List.mem_cons_of_mem _ hm, hb⟩

private theorem push_para_covers_new {c : Ctx} {p : Nat} {text : List Char} {bl : Bld}
    (hbot : ∀ bot, bl.stack.getLast? = some bot → bot.lstart ≤ c.ls ∧ (∀ ps, bot.kind ≠ .para ps)) :
    CoversInBld (bl.push c (.para [⟨c.ls, c.ls + p, c.le, text⟩]) p) c.ls c.le := by
  right
  let pl : PLine := ⟨c.ls, c.ls + p, c.le, text⟩
  let nd : Node := ⟨.para [pl], c.ls, c.ls + p, c.le, []⟩
  cases hs : bl.stack with
  | nil =>
    simp only [Bld.push, hs, List.getLast?_singleton]
    exact ⟨pl, List.mem_cons_self, Nat.le_refl _, Nat.le_refl _⟩
  | cons n rest =>
    simp only [Bld.push, hs]
    have hgl : (nd :: n :: rest).getLast? = (n :: rest).getLast? := rfl
    rw [hgl]
    cases hlast : (n :: rest).getLast? with
    | none => simp at hlast
    | some bot =>
      obtain ⟨hbl, hbnp⟩ := hbot bot (by rw [hs]; exact hlast)
      have hgoal : bot.lstart ≤ c.ls ∧ ∃ m ∈ nd :: n :: rest, c.le ≤ nodeEffStop m :=
        ⟨hbl, nd, List.mem_cons_self, by simp [nd, pl, nodeEffStop]⟩
      cases hbk : bot.kind with
      | para ps => exact absurd hbk (hbnp ps)
      | _ => simpa [hbk] using hgoal

private theorem push_nonpara_covers_new {c : Ctx} {k : Kind} {p : Nat} {bl : Bld}
    (hbot : ∀ bot, bl.stack.getLast? = some bot → bot.lstart ≤ c.ls ∧ (∀ ps, bot.kind ≠ .para ps))
    (hnp : ∀ ps, k ≠ .para ps)
    (hstop : c.le ≤ nodeEffStop ⟨k, c.ls, c.ls + p, c.le, []⟩) :
    CoversInBld (bl.push c k p) c.ls c.le := by
  right
  let nd : Node := ⟨k, c.ls, c.ls + p, c.le, []⟩
  cases hs : bl.stack with
  | nil =>
    simp only [Bld.push, hs, List.getLast?_singleton]
    have hgoal : nd.lstart ≤ c.ls ∧ ∃ m ∈ [nd], c.le ≤ nodeEffStop m :=
      ⟨Nat.le_refl _, nd, List.mem_cons_self, hstop⟩
    cases hk0 : k with
    | para ps => exact absurd hk0 (hnp ps)
    | _ => simpa [nd, hk0] using hgoal
  | cons n rest =>
    simp only [Bld.push, hs]
    have hgl : (nd :: n :: rest).getLast? = (n :: rest).getLast? := rfl
    rw [hgl]
    cases hlast : (n :: rest).getLast? with
    | none => simp at hlast
    | some bot =>
      obtain ⟨hbl, hbnp⟩ := hbot bot (by rw [hs]; exact hlast)
      have hgoal : bot.lstart ≤ c.ls ∧ ∃ m ∈ nd :: n :: rest, c.le ≤ nodeEffStop m :=
        ⟨hbl, nd, List.mem_cons_self, hstop⟩
      cases hbk : bot.kind with
      | para ps => exact absurd hbk (hbnp ps)
      | _ => simpa [hbk] using hgoal

private theorem attach_covers_pres {t : Tree} {ls a b : Nat} {bl : Bld}
    (hfl : ∀ n rest, bl.stack = n :: rest → (n.children.getLast?.map Tree.stop).getD 0 ≤ t.stop)
    (hcov : CoversInBld bl a b) : CoversInBld (bl.attach t ls) a b := by
  rcases hcov with ⟨u, hu, hua, hub⟩ | hstk
  · exact Or.inl ⟨u, mem_out_attach hu, hua, hub⟩
  · right
    cases bl with
    | mk s o =>
      cases s with
      | nil => simp at hstk
      | cons n rest =>
        have hst := attach_nodeEffStop_ge n t (hfl n rest rfl)
        simp only [Bld.attach]
        cases rest with
        | nil =>
          simp only [List.getLast?_singleton] at hstk ⊢
          cases hnk : n.kind with
          | para ps => simpa [hnk] using hstk
          | _ =>
            simp only [hnk] at hstk ⊢
            obtain ⟨ha, m, hm, hb⟩ := hstk
            have hm' : m = n := by simpa using hm
            subst m
            exact ⟨ha, { n with children := n.children ++ [t] }, by simp [hnk], by simpa [hnk] using Nat.le_trans hb hst.1⟩
        | cons q qs =>
          have hgl : (({ n with children := n.children ++ [t] }) :: q :: qs).getLast? = (n :: q :: qs).getLast? := rfl
          rw [hgl]
          cases hlast : (n :: q :: qs).getLast? with
          | none => rw [hlast] at hstk; exact hstk
          | some bot =>
            rw [hlast] at hstk
            cases hbk : bot.kind with
            | para ps => simpa [hbk] using hstk
            | _ =>
              simp only [hbk] at hstk ⊢
              obtain ⟨ha, m, hm, hb⟩ := hstk
              refine ⟨ha, ?_⟩
              rcases List.mem_cons.mp hm with hmn | hm'
              · subst m; exact ⟨{ n with children := n.children ++ [t] }, List.mem_cons_self, Nat.le_trans hb hst.1⟩
              · exact ⟨m, List.mem_cons_of_mem _ hm', hb⟩

private theorem attach_covers_new {t : Tree} {l ls le : Nat} {bl : Bld}
    (hl : l ≤ ls) (ht : le ≤ t.stop)
    (hbot : ∀ bot, bl.stack.getLast? = some bot → bot.lstart ≤ ls ∧ (∀ ps, bot.kind ≠ .para ps))
    (htop : ∀ n rest, bl.stack = n :: rest →
      (n.children.getLast?.map Tree.stop).getD 0 ≤ t.stop ∧ isContainerKind n.kind = true) :
    CoversInBld (bl.attach t l) ls le := by
  cases bl with
  | mk s o =>
    cases s with
    | nil =>
      left
      simp only [Bld.attach]
      exact ⟨t.snap l, List.mem_append_right _ List.mem_cons_self,
        by cases t; simp [Tree.snap, Tree.start]; exact hl,
        by cases t; simpa [Tree.snap, Tree.stop] using ht⟩
    | cons n rest =>
      right
      obtain ⟨hfl, hnc⟩ := htop n rest rfl
      have hn_or : n.kind = .quote ∨ (∃ o, n.kind = .list o) ∨ (∃ l0, n.kind = .item l0) := by
        cases hnk : n.kind <;> simp [hnk, isContainerKind] at hnc ⊢
      have hst := attach_nodeEffStop_ge n t hfl
      simp only [Bld.attach]
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton]
        obtain ⟨hbl, hbnp⟩ := hbot n (by simp)
        have hgoal : n.lstart ≤ ls ∧ ∃ m ∈ [{ n with children := n.children ++ [t] }], le ≤ nodeEffStop m :=
          ⟨hbl, { n with children := n.children ++ [t] }, List.mem_cons_self, Nat.le_trans ht (hst.2 hn_or)⟩
        cases hnk : n.kind with
        | para ps => exact absurd hnk (hbnp ps)
        | _ => simpa [hnk] using hgoal
      | cons q qs =>
        cases hlast : (q :: qs).getLast? with
        | none => simp at hlast
        | some bot =>
          have hgl : (({ n with children := n.children ++ [t] }) :: q :: qs).getLast? = some bot := by
            simpa [List.getLast?_cons_cons] using hlast
          rw [hgl]
          obtain ⟨hbl, hbnp⟩ := hbot bot (by simpa [List.getLast?_cons_cons] using hlast)
          have hgoal : bot.lstart ≤ ls ∧ ∃ m ∈ ({ n with children := n.children ++ [t] }) :: q :: qs, le ≤ nodeEffStop m :=
            ⟨hbl, { n with children := n.children ++ [t] }, List.mem_cons_self, Nat.le_trans ht (hst.2 hn_or)⟩
          cases hbk : bot.kind with
          | para ps => exact absurd hbk (hbnp ps)
          | _ => simpa [hbk] using hgoal

private theorem mapTop_covers_pres {f : Node → Node} {a b : Nat} {bl : Bld}
    (hf : ∀ n rest, bl.stack = n :: rest →
      (f n).lstart = n.lstart ∧ nodeEffStop n ≤ nodeEffStop (f n) ∧
      (∀ ps, n.kind = .para ps → ∃ ps', (f n).kind = .para ps' ∧ ∀ pl ∈ ps, pl ∈ ps') ∧
      ((∀ ps, n.kind ≠ .para ps) → ∀ ps', (f n).kind ≠ .para ps'))
    (hcov : CoversInBld bl a b) : CoversInBld (bl.mapTop f) a b := by
  rcases hcov with ⟨t, ht, hta, htb⟩ | hstk
  · exact Or.inl ⟨t, mem_out_mapTop ht, hta, htb⟩
  · right
    cases hs : bl.stack with
    | nil => rw [hs] at hstk; simp at hstk
    | cons n rest =>
      rw [hs] at hstk
      obtain ⟨hfl, hfe, hfp, hfnp⟩ := hf n rest hs
      simp only [Bld.mapTop, hs]
      cases hrest : rest with
      | nil =>
        subst hrest
        simp only [List.getLast?_singleton] at hstk ⊢
        cases hnk : n.kind with
        | para ps =>
          rw [hnk] at hstk
          obtain ⟨pl, hpl, ha, hb⟩ := hstk
          obtain ⟨ps', hfnk, hsub⟩ := hfp ps hnk
          rw [hfnk]
          exact ⟨pl, hsub pl hpl, ha, hb⟩
        | _ =>
          rw [hnk] at hstk
          obtain ⟨ha, m, hm, hb⟩ := hstk
          have hm' : m = n := by simpa using hm
          subst m
          have hnp : ∀ ps, n.kind ≠ .para ps := fun ps h0 => by rw [hnk] at h0; simp at h0
          have hgoal : (f n).lstart ≤ a ∧ ∃ m ∈ [f n], b ≤ nodeEffStop m :=
            ⟨by rw [hfl]; exact ha, f n, List.mem_cons_self, Nat.le_trans hb hfe⟩
          cases hfnk : (f n).kind with
          | para ps' => exact absurd hfnk (hfnp hnp ps')
          | _ => simpa [hfnk] using hgoal
      | cons q qs =>
        subst hrest
        have hgl : (f n :: q :: qs).getLast? = (n :: q :: qs).getLast? := rfl
        rw [hgl]
        cases hlast : (n :: q :: qs).getLast? with
        | none => rw [hlast] at hstk; exact hstk
        | some bot =>
          rw [hlast] at hstk
          cases hbk : bot.kind with
          | para ps => simpa [hbk] using hstk
          | _ =>
            simp only [hbk] at hstk ⊢
            obtain ⟨ha, m, hm, hb⟩ := hstk
            refine ⟨ha, ?_⟩
            rcases List.mem_cons.mp hm with hmn | hm'
            · subst m; exact ⟨f n, List.mem_cons_self, Nat.le_trans hb hfe⟩
            · exact ⟨m, List.mem_cons_of_mem _ hm', hb⟩

private theorem paraLine_covers_new {c : Ctx} {p q : Nat} {bl : Bld}
    (htop : ∃ n rest ps, bl.stack = n :: rest ∧ n.kind = .para ps)
    (hbot : ∀ bot, bl.stack.getLast? = some bot → bot.lstart ≤ c.ls ∧
      (∀ ps, bot.kind = .para ps → bl.stack = [bot])) :
    CoversInBld (bl.mapTop (addLine ⟨c.ls, c.ls + p, c.le, (c.b.drop p).take (q - p)⟩)) c.ls c.le := by
  right
  obtain ⟨n, rest, ps, hs, hnk⟩ := htop
  let pl : PLine := ⟨c.ls, c.ls + p, c.le, (c.b.drop p).take (q - p)⟩
  simp only [Bld.mapTop, hs]
  cases hrest : rest with
  | nil =>
    subst hrest
    simp only [List.getLast?_singleton, addLine, hnk]
    exact ⟨pl, List.mem_append_right _ List.mem_cons_self, Nat.le_refl _, Nat.le_refl _⟩
  | cons r rs =>
    subst hrest
    cases hlast : (r :: rs).getLast? with
    | none => simp at hlast
    | some bot =>
      have hgl : (addLine pl n :: r :: rs).getLast? = some bot := by
        simpa [List.getLast?_cons_cons] using hlast
      rw [hgl]
      obtain ⟨hbl, hbnp⟩ := hbot bot (by rw [hs]; simpa [List.getLast?_cons_cons] using hlast)
      have hbnp' : ∀ ps0, bot.kind ≠ .para ps0 := by
        intro ps0 heq
        have hlen := congrArg List.length (hbnp ps0 heq)
        rw [hs] at hlen; simp at hlen
      have hgoal : bot.lstart ≤ c.ls ∧ ∃ m ∈ addLine pl n :: r :: rs, c.le ≤ nodeEffStop m :=
        ⟨hbl, addLine pl n, List.mem_cons_self, by simp [addLine, hnk, nodeEffStop, pl]⟩
      cases hbk : bot.kind with
      | para ps0 => exact absurd hbk (hbnp' ps0)
      | _ => simpa [hbk] using hgoal

private theorem setext_covers_pres {bl : Bld} {c : Ctx} {level a b : Nat}
    (hgood : BldGoodStack bl.stack)
    (htop : ∃ n rest ls, bl.stack = n :: rest ∧ n.kind = .para ls)
    (hok : ∀ n ∈ bl.stack, NodeOK n c.ls ∧ n.stop ≤ c.ls)
    (hstk : StackOK c.ls bl.out bl.stack)
    (hq : ∀ n ∈ bl.stack, n.kind = .quote → c.ls ≤ n.stop)
    (hle : c.ls ≤ c.le)
    (hcov : CoversInBld bl a b) :
    CoversInBld (bl.setext c.le level) a b := by
  rcases hcov with ⟨t, ht, hta, htb⟩ | hstack
  · left
    cases hs : bl.stack with
    | nil => simp [Bld.setext, hs]; exact ⟨t, ht, hta, htb⟩
    | cons n rest =>
      simp only [Bld.setext, hs]
      cases n.kind with
      | para ls => exact ⟨t, mem_out_paragraph ht, hta, htb⟩
      | _ => exact ⟨t, ht, hta, htb⟩
  · cases hs : bl.stack with
    | nil => rw [hs] at hstack; simp at hstack
    | cons n rest =>
      cases hnk : n.kind with
      | para ls =>
        have hn_ok := (hok n (by rw [hs]; exact List.mem_cons_self)).1
        have hlk := hn_ok.2.2; simp only [KindOK, hnk] at hlk
        cases rest with
        | nil =>
          left
          rw [hs] at hstack
          simp only [List.getLast?_singleton, hnk] at hstack
          simp only [Bld.setext, hs, hnk]
          exact para_close_covers c.le n ls (some level) bl.out a b (LinesOK.mono hlk.2.1 (Nat.le_refl _) hle) hstack
        | cons p ps =>
          right
          rw [hs] at hstack hstk hgood
          have hbot_mem : ∀ bot, (p :: ps).getLast? = some bot → isContainerKind bot.kind = true :=
            fun bot hgl => hgood.1 bot (List.mem_of_getLast? hgl)
          have hgl_eq : (n :: p :: ps).getLast? = (p :: ps).getLast? := rfl
          rw [hgl_eq] at hstack
          cases hgl : (p :: ps).getLast? with
          | none => simp at hgl
          | some bot =>
            rw [hgl] at hstack
            have hbot_c := hbot_mem bot hgl
            have hbot_not_para : ∀ ls0, bot.kind ≠ .para ls0 := fun ls0 heq => by rw [heq] at hbot_c; simp [isContainerKind] at hbot_c
            have ⟨ha, m, hm, hb⟩ : bot.lstart ≤ a ∧ ∃ m ∈ n :: p :: ps, b ≤ nodeEffStop m := by
              cases hbk : bot.kind with
              | para ls0 => exact absurd hbk (hbot_not_para ls0)
              | _ => simpa [hbk] using hstack
            have hp_c : isContainerKind p.kind = true := hgood.1 p List.mem_cons_self
            have hp_or : p.kind = .quote ∨ (∃ o, p.kind = .list o) ∨ (∃ l, p.kind = .item l) := by
              cases hpk : p.kind <;> simp [hpk, isContainerKind] at hp_c ⊢
            have hp_fits : Fits p.start n.start p.children := hstk.2.2.1
            have hp_not_list : ∀ o, p.kind ≠ .list o := fun o hpl => by have := hgood.2; simp [hnk, hpl] at this
            let d := definitionLines (ls.map (·.text))
            have hd_le : d ≤ ls.length := by have := definitionLines_le (ls.map (·.text)); simpa [d] using this
            have hls_last : nodeEffStop n = (ls.getLast hlk.1).stop := by
              simp only [nodeEffStop, hnk, List.getLast?_eq_some_getLast hlk.1, Option.map_some, Option.getD_some]
            have hls_stop_le : (ls.getLast hlk.1).stop ≤ c.ls :=
              (LinesOK.mem hlk.2.1 (List.getLast_mem hlk.1)).2.2.2
            have hns_le : n.start ≤ c.le := by
              have := hlk.2.2 _ (List.getLast_mem hlk.1)
              have := LinesOK.mem hlk.2.1 (List.getLast_mem hlk.1)
              omega
            simp only [Bld.setext, hs, hnk]
            unfold Bld.paragraph Bld.defsBlock Bld.paraBlock
            dsimp only
            by_cases hdlt : d < ls.length
            · have hdrop_ne : ls.drop d ≠ [] := by intro h0; have := congrArg List.length h0; simp at this; omega
              cases hdrop : ls.drop d with
              | nil => exact absurd hdrop hdrop_ne
              | cons first rest' =>
                have hstep_gen : ∀ (p' : Node), p'.lstart = p.lstart → p'.children = p.children →
                    nodeEffStop p ≤ nodeEffStop p' →
                    (p'.kind = .quote ∨ (∃ o, p'.kind = .list o) ∨ (∃ l, p'.kind = .item l)) →
                    (∀ ls0, p'.kind ≠ .para ls0) →
                    match (Bld.attach (.mk (.heading level) first.start c.le []) first.lstart ⟨p' :: ps, bl.out⟩).stack.getLast? with
                    | none => False
                    | some bot' =>
                      match bot'.kind with
                      | .para ls0 => ∃ pl ∈ ls0, pl.lstart ≤ a ∧ b ≤ pl.stop
                      | _ => bot'.lstart ≤ a ∧ ∃ m' ∈ (Bld.attach (.mk (.heading level) first.start c.le [])
                          first.lstart ⟨p' :: ps, bl.out⟩).stack, b ≤ nodeEffStop m' := by
                  intro p' hpl' hpc' hpeff hp'or hp'np
                  simp only [Bld.attach]
                  let t_h : Tree := .mk (.heading level) first.start c.le []
                  have hfl' : (p'.children.getLast?.map Tree.stop).getD 0 ≤ t_h.stop := by
                    rw [hpc']; exact Nat.le_trans (fits_last_le hp_fits) hns_le
                  have hst := attach_nodeEffStop_ge p' t_h hfl'
                  cases hps : ps with
                  | nil =>
                    subst hps
                    simp only [List.getLast?_singleton] at hgl ⊢
                    injection hgl with hgl; subst hgl
                    have hgoal : p'.lstart ≤ a ∧ ∃ m' ∈ [{ p' with children := p'.children ++ [t_h] }], b ≤ nodeEffStop m' := by
                      refine ⟨by rw [hpl']; exact ha, { p' with children := p'.children ++ [t_h] }, List.mem_cons_self, ?_⟩
                      rcases List.mem_cons.mp hm with rfl | hm1
                      · rw [hls_last] at hb
                        have : t_h.stop = c.le := rfl
                        exact Nat.le_trans hb (Nat.le_trans (by omega) (hst.2 hp'or))
                      · have : m = p := by simpa using hm1
                        subst m
                        exact Nat.le_trans hb (Nat.le_trans hpeff hst.1)
                    cases hbk : p'.kind with
                    | para ls0 => exact absurd hbk (hp'np ls0)
                    | _ => simpa [hbk] using hgoal
                  | cons q qs =>
                    subst hps
                    have hgl' : (({ p' with children := p'.children ++ [t_h] }) :: q :: qs).getLast? = some bot := by
                      simpa [List.getLast?_cons_cons] using hgl
                    rw [hgl']
                    have hgoal : bot.lstart ≤ a ∧ ∃ m' ∈ ({ p' with children := p'.children ++ [t_h] }) :: q :: qs, b ≤ nodeEffStop m' := by
                      refine ⟨ha, ?_⟩
                      rcases List.mem_cons.mp hm with rfl | hm1
                      · rw [hls_last] at hb
                        have ht_s : t_h.stop = c.le := rfl
                        exact ⟨{ p' with children := p'.children ++ [t_h] }, List.mem_cons_self,
                          Nat.le_trans hb (Nat.le_trans (by omega) (hst.2 hp'or))⟩
                      · rcases List.mem_cons.mp hm1 with hmp | hm2
                        · subst m; exact ⟨{ p' with children := p'.children ++ [t_h] }, List.mem_cons_self,
                            Nat.le_trans hb (Nat.le_trans hpeff hst.1)⟩
                        · exact ⟨m, List.mem_cons_of_mem _ hm2, hb⟩
                    cases hbk : bot.kind with
                    | para ls0 => exact absurd hbk (hbot_not_para ls0)
                    | _ => simpa [hbk] using hgoal
                cases hget : ls[definitionLines (ls.map (·.text)) - 1]? with
                | none =>
                  dsimp only
                  exact hstep_gen p rfl rfl (Nat.le_refl _) hp_or (fun ls0 h0 => by rw [h0] at hp_c; simp [isContainerKind] at hp_c)
                | some last =>
                  by_cases h0d : 0 < definitionLines (ls.map (·.text))
                  · simp only [h0d, ↓reduceIte, Bld.mapTop]
                    apply hstep_gen (bumpItem last.stop p)
                    · unfold bumpItem; split <;> rfl
                    · unfold bumpItem; split <;> rfl
                    · exact (bumpItem_nodeEffStop_ge last.stop p).1
                    · unfold bumpItem; cases hpk : p.kind <;> simp [hpk] at hp_or ⊢
                    · intro ls0; unfold bumpItem; cases hpk : p.kind <;> simp [hpk, isContainerKind] at hp_c ⊢
                  · simp only [h0d, ↓reduceIte]
                    exact hstep_gen p rfl rfl (Nat.le_refl _) hp_or (fun ls0 h0 => by rw [h0] at hp_c; simp [isContainerKind] at hp_c)
            · have hdeq : d = ls.length := by omega
              have hdrop_nil : ls.drop (definitionLines (ls.map (·.text))) = [] :=
                List.drop_eq_nil_of_le (by dsimp [d] at hdeq; omega)
              rw [hdrop_nil]
              have hd_pos : 0 < definitionLines (ls.map (·.text)) := by
                have : 0 < ls.length := List.length_pos_iff.mpr hlk.1
                dsimp [d] at hdeq; omega
              have hdm1 : d - 1 < ls.length := by omega
              have hget : ls[definitionLines (ls.map (·.text)) - 1]? = some (ls[d - 1]'hdm1) :=
                List.getElem?_eq_getElem hdm1
              have hlast_eq : (ls[d - 1]'hdm1) = ls.getLast hlk.1 := by
                rw [List.getLast_eq_getElem]; congr 1; omega
              rw [hget]
              simp only [hd_pos, ↓reduceIte, Bld.mapTop]
              have hbg := bumpItem_nodeEffStop_ge (ls[d - 1]'hdm1).stop p
              have hnp_le : nodeEffStop n ≤ nodeEffStop (bumpItem (ls[d - 1]'hdm1).stop p) := by
                rw [hls_last, ← hlast_eq]
                rcases hp_or with hq_p | ⟨o, hl_p⟩ | ⟨l, hi_p⟩
                · have hqp := hq p (by rw [hs]; exact List.mem_cons_of_mem _ List.mem_cons_self) hq_p
                  have hbm : bumpItem (ls[d - 1]'hdm1).stop p = p := by unfold bumpItem; simp [hq_p]
                  rw [hbm]; simp only [nodeEffStop, hq_p]; rw [hlast_eq]; omega
                · exact absurd hl_p (hp_not_list o)
                · exact hbg.2 l hi_p
              cases hps : ps with
              | nil =>
                subst hps
                simp only [List.getLast?_singleton] at hgl ⊢
                injection hgl with hgl; subst hgl
                have hpl_eq : (bumpItem (ls[d - 1]'hdm1).stop p).lstart = p.lstart := by unfold bumpItem; split <;> rfl
                have hgoal : (bumpItem (ls[d - 1]'hdm1).stop p).lstart ≤ a ∧
                    ∃ m' ∈ [bumpItem (ls[d - 1]'hdm1).stop p], b ≤ nodeEffStop m' := by
                  refine ⟨by rw [hpl_eq]; exact ha, bumpItem (ls[d - 1]'hdm1).stop p, List.mem_cons_self, ?_⟩
                  rcases List.mem_cons.mp hm with rfl | hm1
                  · exact Nat.le_trans hb hnp_le
                  · have : m = p := by simpa using hm1
                    subst m; exact Nat.le_trans hb hbg.1
                have hnp_para : ∀ ls0, (bumpItem (ls[d - 1]'hdm1).stop p).kind ≠ .para ls0 := by
                  intro ls0; unfold bumpItem; cases hpk : p.kind <;> simp [hpk, isContainerKind] at hp_c ⊢
                cases hbk : (bumpItem (ls[d - 1]'hdm1).stop p).kind with
                | para ls0 => exact absurd hbk (hnp_para ls0)
                | _ => simpa [hbk] using hgoal
              | cons q qs =>
                subst hps
                have hgl' : (bumpItem (ls[d - 1]'hdm1).stop p :: q :: qs).getLast? = some bot := by
                  simpa [List.getLast?_cons_cons] using hgl
                rw [hgl']
                have hgoal : bot.lstart ≤ a ∧ ∃ m' ∈ bumpItem (ls[d - 1]'hdm1).stop p :: q :: qs, b ≤ nodeEffStop m' := by
                  refine ⟨ha, ?_⟩
                  rcases List.mem_cons.mp hm with rfl | hm1
                  · exact ⟨bumpItem (ls[d - 1]'hdm1).stop p, List.mem_cons_self, Nat.le_trans hb hnp_le⟩
                  · rcases List.mem_cons.mp hm1 with hmp | hm2
                    · subst m; exact ⟨bumpItem (ls[d - 1]'hdm1).stop p, List.mem_cons_self, Nat.le_trans hb hbg.1⟩
                    · exact ⟨m, List.mem_cons_of_mem _ hm2, hb⟩
                cases hbk : bot.kind with
                | para ls0 => exact absurd hbk (hbot_not_para ls0)
                | _ => simpa [hbk] using hgoal
      | _ =>
        exfalso
        obtain ⟨n0, rest0, ls0, hs0, hnk0⟩ := htop
        rw [hs] at hs0
        have := (List.cons.inj hs0).1
        subst this
        rw [hnk0] at hnk; simp at hnk

private theorem setext_covers_new {bl : Bld} {c : Ctx} {level : Nat}
    (hgood : BldGoodStack bl.stack)
    (htop : ∃ n rest ls, bl.stack = n :: rest ∧ n.kind = .para ls ∧ (paraDefs ls).hasText = true)
    (hok : ∀ n ∈ bl.stack, NodeOK n c.ls ∧ n.stop ≤ c.ls)
    (hstk : StackOK c.ls bl.out bl.stack)
    (hle : c.ls ≤ c.le) :
    CoversInBld (bl.setext c.le level) c.ls c.le := by
  obtain ⟨n, rest, ls, hs, hnk, hht⟩ := htop
  have hn_ok := (hok n (by rw [hs]; exact List.mem_cons_self)).1
  have hlk := hn_ok.2.2; simp only [KindOK, hnk] at hlk
  have hd_lt : definitionLines (ls.map (·.text)) < ls.length := by
    have := definitionLines_lt_of_hasText (ls.map PLine.text) hht
    simpa using this
  have hdrop_ne : ls.drop (definitionLines (ls.map (·.text))) ≠ [] := by
    intro h0; have := congrArg List.length h0; simp at this; omega
  cases hdrop : ls.drop (definitionLines (ls.map (·.text))) with
  | nil => exact absurd hdrop hdrop_ne
  | cons first rest' =>
    have hfirst_mem : first ∈ ls := by
      have : first ∈ ls.drop (definitionLines (ls.map (·.text))) := by rw [hdrop]; exact List.mem_cons_self
      exact List.mem_of_mem_drop this
    have hfirst_le : first.lstart ≤ c.ls := by
      have := LinesOK.mem hlk.2.1 hfirst_mem
      omega
    simp only [Bld.setext, hs, hnk]
    unfold Bld.paragraph Bld.paraBlock
    dsimp only
    rw [hdrop]
    dsimp only
    cases rest with
    | nil =>
      left
      have hbot_nil : (Bld.defsBlock n ls (definitionLines (ls.map (·.text))) ⟨[], bl.out⟩).stack = [] := by
        unfold Bld.defsBlock
        cases ls[definitionLines (ls.map (·.text)) - 1]? with
        | none => rfl
        | some last =>
          by_cases h0d : 0 < definitionLines (ls.map (·.text))
          · simp only [h0d, ↓reduceIte, Bld.attach]
          · simp only [h0d, ↓reduceIte]
      generalize hbl1 : Bld.defsBlock n ls (definitionLines (ls.map (·.text))) ⟨[], bl.out⟩ = bl1 at hbot_nil ⊢
      cases bl1 with
      | mk s o =>
        simp only at hbot_nil; subst hbot_nil
        simp only [Bld.attach]
        exact ⟨Tree.snap first.lstart (.mk (.heading level) first.start c.le []),
          List.mem_append_right _ List.mem_cons_self,
          by simp [Tree.snap, Tree.start]; exact hfirst_le,
          by simp [Tree.snap, Tree.stop]⟩
    | cons p ps =>
      have hp_c : isContainerKind p.kind = true := by
        rw [hs] at hgood; exact hgood.1 p List.mem_cons_self
      have hp_fits : Fits p.start n.start p.children := by
        rw [hs] at hstk; exact hstk.2.2.1
      have hns_le : n.start ≤ c.le := by
        have := hn_ok.2.1
        have := LinesOK.mem hlk.2.1 hfirst_mem
        have := hlk.2.2 _ hfirst_mem
        omega
      have hbot_le : ∀ bot, (p :: ps).getLast? = some bot → bot.lstart ≤ c.ls ∧ ∀ ps0, bot.kind ≠ .para ps0 := by
        intro bot hgl
        have hbm : bot ∈ p :: ps := List.mem_of_getLast? hgl
        have hbc : isContainerKind bot.kind = true := by rw [hs] at hgood; exact hgood.1 bot hbm
        have hbok := hok bot (by rw [hs]; exact List.mem_cons_of_mem _ hbm)
        have hbl : bot.lstart ≤ c.ls := by
          have := hbok.1.1; have := hbok.1.2.1; have := hbok.2; omega
        exact ⟨hbl, fun ps0 h0 => by rw [h0] at hbc; simp [isContainerKind] at hbc⟩
      apply attach_covers_new hfirst_le (by simp [Tree.stop])
      · intro bot hgl
        unfold Bld.defsBlock at hgl
        cases hget : ls[definitionLines (ls.map (·.text)) - 1]? with
        | none => rw [hget] at hgl; exact hbot_le bot hgl
        | some last =>
          rw [hget] at hgl
          by_cases h0d : 0 < definitionLines (ls.map (·.text))
          · simp only [h0d, ↓reduceIte, Bld.mapTop] at hgl
            cases hps : ps with
            | nil =>
              subst hps
              simp only [List.getLast?_singleton, Option.some.injEq] at hgl
              subst hgl
              obtain ⟨h1, h2⟩ := hbot_le p (by simp)
              refine ⟨by unfold bumpItem; split <;> exact h1, ?_⟩
              intro ps0; unfold bumpItem; cases hpk : p.kind <;> simp [hpk, isContainerKind] at hp_c ⊢
            | cons q qs =>
              subst hps
              exact hbot_le bot (by simpa [List.getLast?_cons_cons] using hgl)
          · simp only [h0d, ↓reduceIte] at hgl; exact hbot_le bot hgl
      · intro n0 rest0 hs0
        unfold Bld.defsBlock at hs0
        cases hget : ls[definitionLines (ls.map (·.text)) - 1]? with
        | none =>
          rw [hget] at hs0; injection hs0 with hnp _; subst hnp
          exact ⟨Nat.le_trans (fits_last_le hp_fits) hns_le, hp_c⟩
        | some last =>
          rw [hget] at hs0
          by_cases h0d : 0 < definitionLines (ls.map (·.text))
          · simp only [h0d, ↓reduceIte, Bld.mapTop] at hs0
            injection hs0 with hnp _; subst hnp
            refine ⟨?_, ?_⟩
            · have : (bumpItem last.stop p).children = p.children := by unfold bumpItem; split <;> rfl
              rw [this]; exact Nat.le_trans (fits_last_le hp_fits) hns_le
            · unfold bumpItem; cases hpk : p.kind <;> simp [hpk, isContainerKind] at hp_c ⊢
          · simp only [h0d, ↓reduceIte] at hs0
            injection hs0 with hnp _; subst hnp
            exact ⟨Nat.le_trans (fits_last_le hp_fits) hns_le, hp_c⟩

private theorem closeLine_covers_pres {bl : Bld} {c : Ctx} {φ : Phase} {a b : Nat}
    (hgood : BldGoodStack bl.stack)
    (htop : ∃ n rest, bl.stack = n :: rest ∧ (∀ ps, n.kind ≠ .para ps) ∧ n.kind ≠ .quote)
    (hinv : Inv c φ bl) (hc : c.ls ≤ c.le) (hcov : CoversInBld bl a b) :
    CoversInBld (bl.closeLine c.le) a b := by
  obtain ⟨n, rest, hs, hnp, hnq⟩ := htop
  unfold Bld.closeLine
  have hn_nq := hinv.nodes n (by rw [hs]; exact List.mem_cons_self)
  have hmap_cov : CoversInBld (bl.mapTop fun m => { m with stop := c.le }) a b := by
    apply mapTop_covers_pres _ hcov
    intro m rest' hs'
    rw [hs] at hs'; injection hs' with hmn _; subst hmn
    refine ⟨rfl, ?_, fun ps h => ⟨ps, h, fun _ hm => hm⟩, fun h => h⟩
    have hm_le : n.stop ≤ c.le := hn_nq.2.2
    cases hmk : n.kind <;> simp [nodeEffStop, hmk] <;> omega
  have hmap_good : BldGoodStack (bl.mapTop fun m => { m with stop := c.le }).stack := by
    simp only [Bld.mapTop, hs]
    rw [hs] at hgood
    exact ⟨hgood.1, by cases rest <;> exact hgood.2⟩
  have hmap_ok : ∀ m ∈ (bl.mapTop fun m => { m with stop := c.le }).stack, NodeOK m c.le ∧ m.stop ≤ c.le := by
    simp only [Bld.mapTop, hs]
    intro m hm
    have hfl : frontier c φ ≤ c.le := frontier_le c φ hc
    rcases List.mem_cons.mp hm with rfl | hm'
    · have h1 := hn_nq.1
      have hmax : max n.stop (frontier c φ) ≤ c.le := by have := hn_nq.2.2; omega
      refine ⟨⟨h1.1, ?_, KindOK.mono h1.2.2 hmax⟩, Nat.le_refl _⟩
      dsimp only; have := h1.2.1; have := hn_nq.2.2; omega
    · have hm_nq := hinv.nodes m (by rw [hs]; exact List.mem_cons_of_mem _ hm')
      have hmax : max m.stop (frontier c φ) ≤ c.le := by have := hm_nq.2.2; omega
      exact ⟨⟨hm_nq.1.1, hm_nq.1.2.1, KindOK.mono hm_nq.1.2.2 hmax⟩, hm_nq.2.2⟩
  have hmap_stk : StackOK c.le (bl.mapTop fun m => { m with stop := c.le }).out
      (bl.mapTop fun m => { m with stop := c.le }).stack := by
    have hstk := StackOK.mono hinv.stack (frontier_le c φ hc)
    simp only [Bld.mapTop, hs] at hstk ⊢
    exact ⟨hstk.1, by cases rest <;> simpa [Below] using hstk.2⟩
  have hmap_q : ∀ m ∈ (bl.mapTop fun m => { m with stop := c.le }).stack, m.kind = .quote →
      (match (bl.mapTop fun m => { m with stop := c.le }).stack with
        | h :: _ => match h.kind with | .quote | .para _ => c.le ≤ m.stop | _ => True
        | [] => True) := by
    simp only [Bld.mapTop, hs]
    intro m _ _
    cases hnk : n.kind with
    | quote => exact absurd hnk hnq
    | para ps => exact absurd hnk (hnp ps)
    | _ => trivial
  exact closeTop_covers hmap_good hmap_ok hmap_stk hmap_q hmap_cov

private theorem closeLine_covers_new {bl : Bld} {c : Ctx} {φ : Phase}
    (hgood : BldGoodStack bl.stack)
    (hlst : ∀ m ∈ bl.stack, m.lstart ≤ c.ls)
    (htop : ∃ n rest, bl.stack = n :: rest ∧
      ((∃ fs, n.kind = .fence fs) ∨ (∃ cl ms, n.kind = .math cl ms) ∨ n.kind = .html))
    (hinv : Inv c φ bl) (hc : c.ls ≤ c.le) :
    CoversInBld (bl.closeLine c.le) c.ls c.le := by
  obtain ⟨n, rest, hs, hnk⟩ := htop
  have hnp : ∀ ps, n.kind ≠ .para ps := by
    intro ps h0; rcases hnk with ⟨_, h⟩ | ⟨_, _, h⟩ | h <;> rw [h0] at h <;> simp at h
  have hnq : n.kind ≠ .quote := by
    intro h0; rcases hnk with ⟨_, h⟩ | ⟨_, _, h⟩ | h <;> rw [h0] at h <;> simp at h
  have hmap_cov : CoversInBld (bl.mapTop fun m => { m with stop := c.le }) c.ls c.le := by
    right
    simp only [Bld.mapTop, hs]
    have hstop_n : c.le ≤ nodeEffStop { n with stop := c.le } := by
      rcases hnk with ⟨fs, h⟩ | ⟨cl, ms, h⟩ | h <;> simp [nodeEffStop, h]
    cases hrest : rest with
    | nil =>
      subst hrest
      simp only [List.getLast?_singleton]
      have hnl : n.lstart ≤ c.ls := hlst n (by rw [hs]; exact List.mem_cons_self)
      have hgoal : n.lstart ≤ c.ls ∧ ∃ m ∈ [{ n with stop := c.le }], c.le ≤ nodeEffStop m :=
        ⟨hnl, { n with stop := c.le }, List.mem_cons_self, hstop_n⟩
      cases hk0 : n.kind with
      | para ps => exact absurd hk0 (hnp ps)
      | _ => simpa [hk0] using hgoal
    | cons r rs =>
      subst hrest
      cases hlast : (r :: rs).getLast? with
      | none => simp at hlast
      | some bot =>
        have hgl : ({ n with stop := c.le } :: r :: rs).getLast? = some bot := by
          simpa [List.getLast?_cons_cons] using hlast
        rw [hgl]
        have hbc : isContainerKind bot.kind = true := by
          rw [hs] at hgood; exact hgood.1 bot (List.mem_of_getLast? hlast)
        have hbl : bot.lstart ≤ c.ls := hlst bot (by rw [hs]; exact List.mem_cons_of_mem _ (List.mem_of_getLast? hlast))
        have hgoal : bot.lstart ≤ c.ls ∧ ∃ m ∈ { n with stop := c.le } :: r :: rs, c.le ≤ nodeEffStop m :=
          ⟨hbl, { n with stop := c.le }, List.mem_cons_self, hstop_n⟩
        cases hbk : bot.kind with
        | para ps => rw [hbk] at hbc; simp [isContainerKind] at hbc
        | _ => simpa [hbk] using hgoal
  have hmap_good : BldGoodStack (bl.mapTop fun m => { m with stop := c.le }).stack := by
    simp only [Bld.mapTop, hs]; rw [hs] at hgood; exact ⟨hgood.1, by cases rest <;> exact hgood.2⟩
  have hmap_ok : ∀ m ∈ (bl.mapTop fun m => { m with stop := c.le }).stack, NodeOK m c.le ∧ m.stop ≤ c.le := by
    simp only [Bld.mapTop, hs]
    intro m hm
    have hfl : frontier c φ ≤ c.le := frontier_le c φ hc
    rcases List.mem_cons.mp hm with rfl | hm'
    · have hn_nq := hinv.nodes n (by rw [hs]; exact List.mem_cons_self)
      have hmax : max n.stop (frontier c φ) ≤ c.le := by have := hn_nq.2.2; omega
      refine ⟨⟨hn_nq.1.1, ?_, KindOK.mono hn_nq.1.2.2 hmax⟩, Nat.le_refl _⟩
      dsimp only; have := hn_nq.1.2.1; have := hn_nq.2.2; omega
    · have hm_nq := hinv.nodes m (by rw [hs]; exact List.mem_cons_of_mem _ hm')
      have hmax : max m.stop (frontier c φ) ≤ c.le := by have := hm_nq.2.2; omega
      exact ⟨⟨hm_nq.1.1, hm_nq.1.2.1, KindOK.mono hm_nq.1.2.2 hmax⟩, hm_nq.2.2⟩
  have hmap_stk : StackOK c.le (bl.mapTop fun m => { m with stop := c.le }).out
      (bl.mapTop fun m => { m with stop := c.le }).stack := by
    have hstk := StackOK.mono hinv.stack (frontier_le c φ hc)
    simp only [Bld.mapTop, hs] at hstk ⊢
    exact ⟨hstk.1, by cases rest <;> simpa [Below] using hstk.2⟩
  have hmap_q : ∀ m ∈ (bl.mapTop fun m => { m with stop := c.le }).stack, m.kind = .quote →
      (match (bl.mapTop fun m => { m with stop := c.le }).stack with
        | h :: _ => match h.kind with | .quote | .para _ => c.le ≤ m.stop | _ => True
        | [] => True) := by
    simp only [Bld.mapTop, hs]
    intro m _ _
    cases hnk0 : n.kind with
    | quote => exact absurd hnk0 hnq
    | para ps => exact absurd hnk0 (hnp ps)
    | _ => trivial
  exact closeTop_covers hmap_good hmap_ok hmap_stk hmap_q hmap_cov

private theorem lstart_le_closeTop {ls : Nat} {bl : Bld} (h : ∀ m ∈ bl.stack, m.lstart ≤ ls) :
    ∀ m ∈ bl.closeTop.stack, m.lstart ≤ ls := by
  have h1 : ∀ (t : Tree) (l : Nat) (ns : List Node) (out : List Tree),
      (∀ m ∈ ns, m.lstart ≤ ls) → ∀ m ∈ (Bld.attach t l ⟨ns, out⟩).stack, m.lstart ≤ ls := by
    intro t l ns out hns m hm
    cases ns with
    | nil => simp [Bld.attach] at hm
    | cons p ps =>
      simp only [Bld.attach] at hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact hns p List.mem_cons_self
      · exact hns m (List.mem_cons_of_mem _ hm')
  cases hs : bl.stack with
  | nil => simp [Bld.closeTop, hs]
  | cons n rest =>
    have hrest : ∀ m ∈ rest, m.lstart ≤ ls := fun m hm => h m (by rw [hs]; exact List.mem_cons_of_mem _ hm)
    simp only [Bld.closeTop, hs]
    cases n.kind with
    | para pls =>
      unfold Bld.paragraph Bld.paraBlock
      dsimp only
      have hd : ∀ m ∈ (Bld.defsBlock n pls (definitionLines (pls.map (·.text))) ⟨rest, bl.out⟩).stack, m.lstart ≤ ls := by
        unfold Bld.defsBlock
        cases rest with
        | nil =>
          cases pls[definitionLines (pls.map (·.text)) - 1]? with
          | none => exact hrest
          | some last =>
            by_cases h0d : 0 < definitionLines (pls.map (·.text))
            · simp only [h0d, ↓reduceIte]; exact h1 _ _ _ _ hrest
            · simp only [h0d, ↓reduceIte]; exact hrest
        | cons p ps =>
          cases pls[definitionLines (pls.map (·.text)) - 1]? with
          | none => exact hrest
          | some last =>
            by_cases h0d : 0 < definitionLines (pls.map (·.text))
            · simp only [h0d, ↓reduceIte, Bld.mapTop]
              intro m hm
              rcases List.mem_cons.mp hm with rfl | hm'
              · have : (bumpItem last.stop p).lstart = p.lstart := by unfold bumpItem; split <;> rfl
                rw [this]; exact hrest p List.mem_cons_self
              · exact hrest m (List.mem_cons_of_mem _ hm')
            · simp only [h0d, ↓reduceIte]; exact hrest
      split
      · exact hd
      · exact h1 _ _ _ _ hd
    | _ => exact h1 _ _ _ _ hrest

private theorem closes_covers {c : Ctx} (hc : c.ls + c.b.length ≤ c.le) :
    ∀ (es : List Event), (∀ e ∈ es, e = .close) →
    ∀ (bl : Bld), Inv c .pre bl → BldGoodStack bl.stack → (∀ m ∈ bl.stack, m.lstart ≤ c.ls) →
      Inv c .pre (bl.applyAll c es) ∧ BldGoodStack (bl.applyAll c es).stack ∧
      (∀ m ∈ (bl.applyAll c es).stack, m.lstart ≤ c.ls) ∧
      (∀ a b, CoversInBld bl a b → CoversInBld (bl.applyAll c es) a b)
  | [], _, bl, hinv, hgood, hlst => ⟨hinv, hgood, hlst, fun _ _ h => h⟩
  | e :: es, hes, bl, hinv, hgood, hlst => by
    have he : e = .close := hes e List.mem_cons_self
    subst he
    have hinv1 : Inv c .pre bl.closeTop := close_inv hinv
    have hgood1 : BldGoodStack bl.closeTop.stack := bldGoodStack_closeTop bl hgood
    have hlst1 : ∀ m ∈ bl.closeTop.stack, m.lstart ≤ c.ls := lstart_le_closeTop hlst
    have hcov1 : ∀ a b, CoversInBld bl a b → CoversInBld bl.closeTop a b := by
      intro a b hcov
      have hok : ∀ n ∈ bl.stack, NodeOK n c.ls ∧ n.stop ≤ c.ls := by
        intro n hn
        have hnq := hinv.nodes n hn
        have hst : n.stop = c.ls := hinv.phase n hn
        have h1 := hnq.1
        simp only [frontier, hst, Nat.max_self] at h1
        exact ⟨h1, by omega⟩
      have hq : ∀ n ∈ bl.stack, n.kind = .quote →
          (match bl.stack with
            | h :: _ => match h.kind with | .quote | .para _ => c.ls ≤ n.stop | _ => True
            | [] => True) := by
        intro n hn _
        have hst := hinv.phase n hn
        cases hs : bl.stack with
        | nil => trivial
        | cons h _ => dsimp only; cases h.kind <;> first | omega | trivial
      exact closeTop_covers hgood hok hinv.stack hq hcov
    have hrec := closes_covers hc es (fun x hx => hes x (List.mem_cons_of_mem _ hx)) bl.closeTop hinv1 hgood1 hlst1
    refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun a b h => hrec.2.2.2 a b (hcov1 a b h)⟩

private theorem nsGo_eq_len_iff (l : List Char) (p col : Nat) :
    (nsGo l p col).1 = p + l.length ↔ l.all isSpace = true := by
  induction l generalizing p col with
  | nil => simp [nsGo]
  | cons ch rest ih =>
    cases hsp : isSpace ch with
    | true =>
      have hch : ch = ' ' ∨ ch = '\t' := by
        simp only [isSpace, Bool.or_eq_true, beq_iff_eq] at hsp; exact hsp
      rcases hch with rfl | rfl
      · simp only [nsGo, List.length_cons, List.all_cons, isSpace, beq_self_eq_true, Bool.true_or, Bool.true_and]
        rw [← ih (p + 1) (col + 1)]; constructor <;> omega
      · simp only [nsGo, List.length_cons, List.all_cons, isSpace, beq_self_eq_true, Bool.or_true, Bool.true_and]
        rw [← ih (p + 1) (col + 4 - col % 4)]; constructor <;> omega
    | false =>
      have h1 : ch ≠ ' ' := by intro h; subst h; simp [isSpace] at hsp
      have h2 : ch ≠ '\t' := by intro h; subst h; simp [isSpace] at hsp
      have hns : nsGo (ch :: rest) p col = (p, col) := by
        unfold nsGo; split <;> simp_all
      simp [hns, hsp]

theorem blankAt_iff_drop_all (b : List Char) (c : Cur) (hc : c.pos ≤ b.length) :
    blankAt b c = true ↔ (b.drop c.pos).all isSpace = true := by
  simp only [blankAt, nonspace, beq_iff_eq]
  have := nsGo_eq_len_iff (b.drop c.pos) c.pos c.col
  simp only [List.length_drop] at this
  constructor
  · intro h; exact this.mp (by omega)
  · intro h; have := this.mpr h; omega

theorem blankAt_zero_iff (b : List Char) :
    blankAt b ⟨0, 0, false⟩ = true ↔ isBlank b = true := by
  simpa [isBlank] using blankAt_iff_drop_all b ⟨0, 0, false⟩ (Nat.zero_le _)

private theorem blankAt_advCols_false (b : List Char) (w : Nat) (c : Cur)
    (hpt : PT b c) (hw : w ≤ indentOf b c) (hnb : blankAt b c = false) :
    blankAt b (advCols b w c) = false := by
  have hle : (advCols b w c).pos ≤ (nonspace b c).1 := by
    have h1 := advCols_start_le b w c hpt hw
    simp only [Cur.start] at h1
    omega
  have hns_lt : (nonspace b c).1 < b.length := by
    have hle_b := nonspace_le b c hpt.2
    have hne : (nonspace b c).1 ≠ b.length := by
      intro heq; simp [blankAt, heq] at hnb
    omega
  have hget : b[(nonspace b c).1]? = some (b[(nonspace b c).1]'hns_lt) := List.getElem?_eq_getElem hns_lt
  have hnotsp : isSpace (b[(nonspace b c).1]'hns_lt) = false := by
    have hns_eq : ∀ (l : List Char) (p col : Nat),
        (nsGo l p col).1 < p + l.length →
        ∀ ch, (l.drop ((nsGo l p col).1 - p)).head? = some ch → isSpace ch = false := by
      intro l
      induction l with
      | nil => intro p col h; simp [nsGo] at h
      | cons ch rest ih =>
        intro p col hlt ch' hhd
        cases hsp : isSpace ch with
        | true =>
          have hch : ch = ' ' ∨ ch = '\t' := by simp only [isSpace, Bool.or_eq_true, beq_iff_eq] at hsp; exact hsp
          rcases hch with rfl | rfl
          · have hge := nsGo_ge rest (p + 1) (col + 1)
            have hdrop : (nsGo (' ' :: rest) p col).1 - p = ((nsGo rest (p + 1) (col + 1)).1 - (p + 1)) + 1 := by
              simp only [nsGo]; omega
            rw [hdrop, List.drop_succ_cons] at hhd
            exact ih (p + 1) (col + 1) (by simp only [nsGo, List.length_cons] at hlt; omega) ch' hhd
          · have hge := nsGo_ge rest (p + 1) (col + 4 - col % 4)
            have hdrop : (nsGo ('\t' :: rest) p col).1 - p = ((nsGo rest (p + 1) (col + 4 - col % 4)).1 - (p + 1)) + 1 := by
              simp only [nsGo]; omega
            rw [hdrop, List.drop_succ_cons] at hhd
            exact ih (p + 1) (col + 4 - col % 4) (by simp only [nsGo, List.length_cons] at hlt; omega) ch' hhd
        | false =>
          have h1 : ch ≠ ' ' := by intro h; subst h; simp [isSpace] at hsp
          have h2 : ch ≠ '\t' := by intro h; subst h; simp [isSpace] at hsp
          have hns : nsGo (ch :: rest) p col = (p, col) := by unfold nsGo; split <;> simp_all
          rw [hns] at hhd
          simp at hhd; subst hhd; exact hsp
    have hlt_d : (nsGo (b.drop c.pos) c.pos c.col).1 < c.pos + (b.drop c.pos).length := by
      simp only [List.length_drop]; have := hpt.2; simp only [nonspace] at hns_lt; omega
    have hhd : ((b.drop c.pos).drop ((nsGo (b.drop c.pos) c.pos c.col).1 - c.pos)).head? =
        some (b[(nonspace b c).1]'hns_lt) := by
      rw [List.drop_drop, List.head?_drop]
      have hge := nonspace_ge b c
      simp only [nonspace] at hge ⊢
      have : c.pos + ((nsGo (b.drop c.pos) c.pos c.col).1 - c.pos) = (nsGo (b.drop c.pos) c.pos c.col).1 := by omega
      rw [this]
      exact hget
    exact hns_eq (b.drop c.pos) c.pos c.col hlt_d _ hhd
  cases hbl : blankAt b (advCols b w c) with
  | false => rfl
  | true =>
    exfalso
    have hpt' := pt_advCols b w c hpt
    have hall := (blankAt_iff_drop_all b (advCols b w c) hpt'.2).mp hbl
    have hmem : b[(nonspace b c).1]'hns_lt ∈ b.drop (advCols b w c).pos := by
      have hk : (nonspace b c).1 - (advCols b w c).pos < (b.drop (advCols b w c).pos).length := by
        simp only [List.length_drop]; omega
      have hget' : (b.drop (advCols b w c).pos)[(nonspace b c).1 - (advCols b w c).pos]'hk = b[(nonspace b c).1]'hns_lt := by
        simp only [List.getElem_drop]
        congr 1; omega
      rw [← hget']; exact List.getElem_mem hk
    have := List.all_eq_true.mp hall _ hmem
    rw [hnotsp] at this; simp at this

private theorem matchContainers_blank_has_quote (b : List Char) :
    ∀ (cs : List Container) (c : Cur) (m : Nat),
      PT b c → blankAt b c = false →
      blankAt b (matchContainers b cs c m).1 = true →
      Container.quote ∈ cs.take ((matchContainers b cs c m).2 - m)
  | [], c, m, _, hnb, hb => by simp [matchContainers] at hb; rw [hnb] at hb; simp at hb
  | .quote :: rest, c, m, _, hnb, hb => by
    unfold matchContainers at hb ⊢
    dsimp only at hb ⊢
    split at hb
    · rename_i hcond
      simp only [hcond, ↓reduceIte]
      let c' := if peekSpace b (advBytes (toNonspace b c) 1) then advCols b 1 (advBytes (toNonspace b c) 1) else advBytes (toNonspace b c) 1
      have hge : m + 1 ≤ (matchContainers b rest c' (m + 1)).2 := by
        clear hb hnb hcond
        generalize c' = c0
        generalize m + 1 = k
        induction rest generalizing c0 k with
        | nil => simp [matchContainers]
        | cons x xs ih =>
          cases x with
          | quote => unfold matchContainers; dsimp only; split; exact Nat.le_trans (Nat.le_succ _) (ih _ _); exact Nat.le_refl _
          | list _ => unfold matchContainers; exact Nat.le_trans (Nat.le_succ _) (ih _ _)
          | item _ _ =>
            unfold matchContainers; split; exact Nat.le_refl _
            split; exact Nat.le_trans (Nat.le_succ _) (ih _ _)
            split; exact Nat.le_trans (Nat.le_succ _) (ih _ _); exact Nat.le_refl _
      have hpos : 1 ≤ (matchContainers b rest c' (m + 1)).2 - m := by omega
      cases hd : (matchContainers b rest c' (m + 1)).2 - m with
      | zero => omega
      | succ k => simp [List.take_succ_cons]
    · simp at hb; rw [hnb] at hb; simp at hb
  | .list k :: rest, c, m, hpt, hnb, hb => by
    unfold matchContainers at hb ⊢
    have ih := matchContainers_blank_has_quote b rest c (m + 1) hpt hnb hb
    have hge : m + 1 ≤ (matchContainers b rest c (m + 1)).2 := by
      cases h0 : (matchContainers b rest c (m + 1)).2 - (m + 1) with
      | zero => rw [h0] at ih; simp at ih
      | succ _ => omega
    have hdiff : (matchContainers b rest c (m + 1)).2 - m = ((matchContainers b rest c (m + 1)).2 - (m + 1)) + 1 := by omega
    rw [hdiff, List.take_succ_cons]
    exact List.mem_cons_of_mem _ ih
  | .item w e :: rest, c, m, hpt, hnb, hb => by
    unfold matchContainers at hb ⊢
    simp only [hnb, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hb ⊢
    split at hb
    · rename_i hw
      simp only [hw, ↓reduceIte]
      have hnb' := blankAt_advCols_false b w c hpt hw hnb
      have ih := matchContainers_blank_has_quote b rest (advCols b w c) (m + 1) (pt_advCols b w c hpt) hnb' hb
      have hge : m + 1 ≤ (matchContainers b rest (advCols b w c) (m + 1)).2 := by
        cases h0 : (matchContainers b rest (advCols b w c) (m + 1)).2 - (m + 1) with
        | zero => rw [h0] at ih; simp at ih
        | succ _ => omega
      have hdiff : (matchContainers b rest (advCols b w c) (m + 1)).2 - m =
          ((matchContainers b rest (advCols b w c) (m + 1)).2 - (m + 1)) + 1 := by omega
      rw [hdiff, List.take_succ_cons]
      exact List.mem_cons_of_mem _ ih
    · simp at hb; rw [hnb] at hb; simp at hb

private theorem applyAll_append (c : Ctx) (bl : Bld) (xs ys : List Event) :
    bl.applyAll c (xs ++ ys) = (bl.applyAll c xs).applyAll c ys :=
  List.foldl_append

private theorem stack_all_containers_of_noleaf (bl : Bld) (st : State)
    (hcorr : stackAbs bl = absOf st) (hnl : st.leaf = .none) :
    ∀ m ∈ bl.stack, isContainerKind m.kind = true := by
  intro m hm
  have hmem : nodeAbs m ∈ absOf st := by rw [← hcorr]; exact List.mem_map_of_mem hm
  rw [absOf_noleaf st hnl, List.mem_reverse, List.mem_map] at hmem
  obtain ⟨c, _, hc⟩ := hmem
  cases hk : m.kind <;> cases c <;> simp [nodeAbs, cAbs, hk, isContainerKind] at hc ⊢

private theorem top_para_of_isPara (bl : Bld) (st : State)
    (hcorr : stackAbs bl = absOf st) (hp : st.leaf.isPara = true) :
    ∃ n rest ls, bl.stack = n :: rest ∧ n.kind = .para ls ∧ st.leaf = .para (paraDefs ls) := by
  unfold stackAbs at hcorr
  cases hl : st.leaf with
  | para d =>
    cases hs : bl.stack with
    | nil =>
      rw [hs] at hcorr
      have := congrArg List.length hcorr
      simp [absOf, hl, leafAbs] at this
    | cons n rest =>
      rw [hs] at hcorr
      simp only [List.map_cons, absOf, hl, leafAbs, List.singleton_append] at hcorr
      have h1 := (List.cons.inj hcorr).1
      cases hk : n.kind <;> simp [nodeAbs, hk] at h1
      subst h1
      exact ⟨n, rest, _, rfl, hk, rfl⟩
  | _ => rw [hl] at hp; simp [Leaf.isPara] at hp

private theorem openBlocks_covers (b : List Char) (lc : Bool) (l : Line) (c : Cur)
    (ml pt op : Bool) (ctx : Ctx) (φ : Phase) (bl : Bld)
    (hctx : ctx.b = b ∧ ctx.ls + b.length ≤ ctx.le)
    (hpt : PT b c) (hlok : LOK l) (hmode : Mode l pt op φ)
    (hinv : Inv ctx φ bl) (hgood : BldGoodStack bl.stack)
    (hcorr : stackAbs bl = absOf l.state)
    (hlst : ∀ m ∈ bl.stack, m.lstart ≤ ctx.ls)
    (hwf : ContainersWF l.state.containers) (_hnl : NoLeafAfterList l.state)
    (hlo : φ.lo ≤ c.pos)
    (hlc : op = false → lc = true → l.state.leaf.isPara = true)
    (hpt_p : pt = true → l.state.leaf.isPara = true)
    (hop : op = true → CoversInBld bl ctx.ls ctx.le) :
    (∀ a b0, CoversInBld bl a b0 → CoversInBld (bl.applyAll ctx (openBlocks b lc l c ml pt op).2) a b0) ∧
    ((op = true ∨ blankAt b c = false) → CoversInBld (bl.applyAll ctx (openBlocks b lc l c ml pt op).2) ctx.ls ctx.le) := by
  have hcle : ctx.ls ≤ ctx.le := by omega
  have hns_ge := nonspace_ge b c
  have hns_le := nonspace_le b c hpt.2
  have hroom : ∀ (item : Option ListKind),
      let bl1 := bl.applyAll ctx (l.roomEvents item)
      Inv ctx φ bl1 ∧ BldGoodStack bl1.stack ∧ stackAbs bl1 = absOf (l.makeRoom item).state ∧
      (∀ m ∈ bl1.stack, m.lstart ≤ ctx.ls) ∧
      (∀ a b0, CoversInBld bl a b0 → CoversInBld bl1 a b0) := by
    intro item
    dsimp only
    have hcorr1 : stackAbs (bl.applyAll ctx (l.roomEvents item)) = absOf (l.makeRoom item).state := by
      rw [applyAll_abs, hcorr, hctx.1, room_fold b l item hlok]
    rcases hmode with ⟨_, rfl⟩ | ⟨_, hu, hqi, _, q, rfl⟩
    · have hcc := closes_covers (by rw [hctx.1]; exact hctx.2) (l.roomEvents item) (roomEvents_close l item) bl hinv hgood hlst
      exact ⟨hcc.1, hcc.2.1, hcorr1, hcc.2.2.1, hcc.2.2.2⟩
    · have hnil := roomEvents_nil l hu hqi item
      rw [hnil]
      exact ⟨hinv, hgood, by simpa [hnil] using hcorr1, hlst, fun _ _ h => h⟩
  have hbot_noleaf : ∀ (bl1 : Bld) (st1 : State), stackAbs bl1 = absOf st1 → st1.leaf = .none →
      (∀ m ∈ bl1.stack, m.lstart ≤ ctx.ls) →
      ∀ bot, bl1.stack.getLast? = some bot → bot.lstart ≤ ctx.ls ∧ ∀ ps, bot.kind ≠ .para ps := by
    intro bl1 st1 hcr1 hlf1 hls1 bot hgl
    have hbm := List.mem_of_getLast? hgl
    have hbc := stack_all_containers_of_noleaf bl1 st1 hcr1 hlf1 bot hbm
    exact ⟨hls1 bot hbm, fun ps h0 => by rw [h0] at hbc; simp [isContainerKind] at hbc⟩
  have hfinish :
      let at_ := (nonspace b c).1
      let blank := at_ == b.length
      let evs :=
        if !op && lc && !blank then [.paraLine at_ b.length]
        else if pt && !blank then [.paraLine at_ b.length]
        else
          let pre := l.closeEvents
          let l1 := l.closeUnmatched
          if blank then pre else pre ++ l1.roomEvents none ++ [.para at_ b.length]
      (∀ a b0, CoversInBld bl a b0 → CoversInBld (bl.applyAll ctx evs) a b0) ∧
      ((op = true ∨ blankAt b c = false) → CoversInBld (bl.applyAll ctx evs) ctx.ls ctx.le) := by
    dsimp only
    have hpara_line : ∀ (hpar : l.state.leaf.isPara = true) (hnb : ((nonspace b c).1 == b.length) = false),
        (∀ a b0, CoversInBld bl a b0 → CoversInBld (bl.applyAll ctx [.paraLine (nonspace b c).1 b.length]) a b0) ∧
        CoversInBld (bl.applyAll ctx [.paraLine (nonspace b c).1 b.length]) ctx.ls ctx.le := by
      intro hpar _
      obtain ⟨n, rest, ls, hs, hnk, _⟩ := top_para_of_isPara bl l.state hcorr hpar
      simp only [Bld.applyAll, List.foldl_cons, List.foldl_nil, Bld.apply]
      constructor
      · intro a b0 hcov
        apply mapTop_covers_pres _ hcov
        intro n0 rest0 hs0
        rw [hs] at hs0; injection hs0 with hnn _; subst hnn
        refine ⟨by simp [addLine, hnk], ?_, ?_, ?_⟩
        · simp only [addLine, hnk, nodeEffStop]
          let pl_new : PLine := ⟨ctx.ls, ctx.ls + (nonspace b c).1, ctx.le, (ctx.b.drop (nonspace b c).1).take (b.length - (nonspace b c).1)⟩
          have hgl_app : (ls ++ [pl_new]).getLast? = some pl_new := by simp
          rw [hgl_app]
          simp only [Option.map_some, Option.getD_some, pl_new]
          cases hgl : ls.getLast? with
          | none => simp
          | some pl =>
            simp only [Option.map_some, Option.getD_some]
            have hnq := hinv.nodes n (by rw [hs]; exact List.mem_cons_self)
            have hlk := hnq.1.2.2; simp only [KindOK, hnk] at hlk
            have hmem := LinesOK.mem hlk.2.1 (List.mem_of_getLast? hgl)
            have hfl := frontier_le ctx φ hcle
            have := hnq.2.2
            omega
        · intro ps h0; rw [hnk] at h0; injection h0 with h0; subst h0
          let pl_new : PLine := ⟨ctx.ls, ctx.ls + (nonspace b c).1, ctx.le, (ctx.b.drop (nonspace b c).1).take (b.length - (nonspace b c).1)⟩
          exact ⟨ls ++ [pl_new], by simp [addLine, hnk, pl_new], fun pl hpl => List.mem_append_left _ hpl⟩
        · intro hnp; exact absurd hnk (hnp ls)
      · apply paraLine_covers_new ⟨n, rest, ls, hs, hnk⟩
        intro bot hgl
        have hbm := List.mem_of_getLast? hgl
        refine ⟨hlst bot hbm, fun ps hbp => ?_⟩
        cases hrest : rest with
        | nil =>
          subst hrest; rw [hs] at hgl; simp at hgl; subst hgl; exact hs
        | cons r rs =>
          subst hrest
          have hbot_in : bot ∈ r :: rs := by
            rw [hs] at hgl; exact List.mem_of_getLast? (by simpa [List.getLast?_cons_cons] using hgl)
          have hbc := hgood.1 bot (by rw [hs]; exact hbot_in)
          rw [hbp] at hbc; simp [isContainerKind] at hbc
    by_cases h1 : (!op && lc && !((nonspace b c).1 == b.length)) = true
    · simp only [h1, ↓reduceIte]
      have hopf : op = false := by simp at h1; exact h1.1.1
      have hlc' : lc = true := by simp at h1; exact h1.1.2
      have hnb' : ((nonspace b c).1 == b.length) = false := by simp at h1; simp [h1.2]
      have hr := hpara_line (hlc hopf hlc') hnb'
      exact ⟨hr.1, fun _ => hr.2⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (pt && !((nonspace b c).1 == b.length)) = true
      · simp only [h2, ↓reduceIte]
        have hpt' : pt = true := by simp at h2; exact h2.1
        have hnb' : ((nonspace b c).1 == b.length) = false := by simp at h2; simp [h2.2]
        have hr := hpara_line (hpt_p hpt') hnb'
        exact ⟨hr.1, fun _ => hr.2⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        have hcl : Inv ctx φ (bl.applyAll ctx l.closeEvents) ∧
            BldGoodStack (bl.applyAll ctx l.closeEvents).stack ∧
            stackAbs (bl.applyAll ctx l.closeEvents) = absOf l.closeUnmatched.state ∧
            (∀ m ∈ (bl.applyAll ctx l.closeEvents).stack, m.lstart ≤ ctx.ls) ∧
            (∀ a b0, CoversInBld bl a b0 → CoversInBld (bl.applyAll ctx l.closeEvents) a b0) := by
          have hcr1 : stackAbs (bl.applyAll ctx l.closeEvents) = absOf l.closeUnmatched.state := by
            rw [applyAll_abs, hcorr, hctx.1, close_fold b l hlok]
          rcases hmode with ⟨_, rfl⟩ | ⟨_, hu, _, _, q, rfl⟩
          · have hcc := closes_covers (by rw [hctx.1]; exact hctx.2) l.closeEvents (closeEvents_close l) bl hinv hgood hlst
            exact ⟨hcc.1, hcc.2.1, hcr1, hcc.2.2.1, hcc.2.2.2⟩
          · have hnil := closeEvents_nil l hu
            rw [hnil]
            exact ⟨hinv, hgood, by simpa [hnil] using hcr1, hlst, fun _ _ h => h⟩
        by_cases hbl : ((nonspace b c).1 == b.length) = true
        · simp only [hbl, ↓reduceIte]
          refine ⟨hcl.2.2.2.2, fun hor => ?_⟩
          rcases hor with rfl | hnb
          · exact hcl.2.2.2.2 _ _ (hop rfl)
          · simp [blankAt, hbl] at hnb
        · simp only [hbl, Bool.false_eq_true, ↓reduceIte, applyAll_append]
          have hcl2 : Inv ctx φ ((bl.applyAll ctx l.closeEvents).applyAll ctx (l.closeUnmatched.roomEvents none)) ∧
              BldGoodStack ((bl.applyAll ctx l.closeEvents).applyAll ctx (l.closeUnmatched.roomEvents none)).stack ∧
              stackAbs ((bl.applyAll ctx l.closeEvents).applyAll ctx (l.closeUnmatched.roomEvents none)) =
                absOf (l.closeUnmatched.makeRoom none).state ∧
              (∀ m ∈ ((bl.applyAll ctx l.closeEvents).applyAll ctx (l.closeUnmatched.roomEvents none)).stack, m.lstart ≤ ctx.ls) ∧
              (∀ a b0, CoversInBld bl a b0 → CoversInBld ((bl.applyAll ctx l.closeEvents).applyAll ctx (l.closeUnmatched.roomEvents none)) a b0) := by
            have hcr2 : stackAbs ((bl.applyAll ctx l.closeEvents).applyAll ctx (l.closeUnmatched.roomEvents none)) =
                absOf (l.closeUnmatched.makeRoom none).state := by
              rw [applyAll_abs, hcl.2.2.1, hctx.1, room_fold b l.closeUnmatched none (lok_closeUnmatched l hlok)]
            rcases hmode with ⟨_, rfl⟩ | ⟨_, hu, hqi, _, q, rfl⟩
            · have hcc := closes_covers (by rw [hctx.1]; exact hctx.2) (l.closeUnmatched.roomEvents none)
                (roomEvents_close l.closeUnmatched none) _ hcl.1 hcl.2.1 hcl.2.2.2.1
              exact ⟨hcc.1, hcc.2.1, hcr2, hcc.2.2.1, fun a b0 h => hcc.2.2.2 a b0 (hcl.2.2.2.2 a b0 h)⟩
            · have hcu : l.closeUnmatched = l := closeUnmatched_self l hu
              have hnil : l.closeUnmatched.roomEvents none = [] := by rw [hcu]; exact roomEvents_nil l hu hqi none
              rw [hnil]
              exact ⟨hcl.1, hcl.2.1, by simpa [hnil] using hcr2, hcl.2.2.2.1, hcl.2.2.2.2⟩
          change (∀ a b0, CoversInBld bl a b0 → CoversInBld (((bl.applyAll ctx l.closeEvents).applyAll ctx (l.closeUnmatched.roomEvents none)).push ctx _ _) a b0) ∧ _
          refine ⟨fun a b0 hcov => push_covers_pres (hcl2.2.2.2.2 a b0 hcov), fun _ => ?_⟩
          apply push_para_covers_new
          exact hbot_noleaf _ _ hcl2.2.2.1 (makeRoom_leaf _ none (lok_closeUnmatched l hlok)) hcl2.2.2.2.1
  unfold openBlocks
  dsimp only
  split
  · split
    · -- indented
      have hr := hroom none
      rw [applyAll_append]
      change (∀ a b0, CoversInBld bl a b0 → CoversInBld ((bl.applyAll ctx (l.roomEvents none)).push ctx _ _) a b0) ∧ _
      refine ⟨fun a b0 hcov => push_covers_pres (hr.2.2.2.2 a b0 hcov), fun _ => ?_⟩
      apply push_nonpara_covers_new (hbot_noleaf _ _ hr.2.2.1 (makeRoom_leaf l none hlok) hr.2.2.2.1) (by simp)
      simp [nodeEffStop]
    · simpa only [apply_ite Prod.snd] using hfinish
  · split
    · -- quote
      rename_i hq
      have hq_lt : (nonspace b c).1 < b.length := lt_length_of_drop_head hq
      have hr := hroom none
      let bl1 := bl.applyAll ctx (l.roomEvents none)
      let bl2 := bl1.push ctx .quote (nonspace b c).1
      rw [applyAll_append, applyAll_append]
      have hstep_q : bl1.applyAll ctx [.quote (nonspace b c).1] = bl2 := rfl
      rw [hstep_q]
      have hcov2_pres : ∀ a b0, CoversInBld bl a b0 → CoversInBld bl2 a b0 :=
        fun a b0 hcov => push_covers_pres (hr.2.2.2.2 a b0 hcov)
      have hcov2_new : CoversInBld bl2 ctx.ls ctx.le :=
        push_nonpara_covers_new (hbot_noleaf bl1 _ hr.2.2.1 (makeRoom_leaf l none hlok) hr.2.2.2.1) (by simp) (by simp [nodeEffStop])
      have hinv2 : Inv ctx (.opened (nonspace b c).1) bl2 := by
        have hstep := apply_inv (by rw [hctx.1]; exact hctx.2) hr.1 (e := .quote (nonspace b c).1)
          (φ' := .opened (nonspace b c).1)
          (by simp [Phase.next, Phase.openAt, hmode.not_sealed, hctx.1]; exact ⟨by omega, hq_lt⟩)
        exact hstep
      have hgood2 : BldGoodStack bl2.stack := by
        have hall := stack_all_containers_of_noleaf bl1 _ hr.2.2.1 (makeRoom_leaf l none hlok)
        refine ⟨hall, ?_⟩
        simp only [bl2, Bld.push]; cases bl1.stack <;> trivial
      have hcorr2 : stackAbs bl2 = absOf ((l.makeRoom none).push .quote).state := by
        rw [show bl2 = bl1.apply ctx (.quote (nonspace b c).1) from rfl, apply_abs, hr.2.2.1,
          absOf_push _ .quote (makeRoom_leaf l none hlok)]; rfl
      have hlst2 : ∀ m ∈ bl2.stack, m.lstart ≤ ctx.ls := by
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact Nat.le_refl _
        · exact hr.2.2.2.1 m hm'
      have hwf2 : ContainersWF ((l.makeRoom none).push .quote).state.containers :=
        containersWF_append_quote _ (makeRoom_wf_helper l none hwf) (makeRoom_none_not_list l hwf)
      have hnl2 : NoLeafAfterList ((l.makeRoom none).push .quote).state := by
        intro _ k; simp [Line.push]
      have hmode2 : Mode ((l.makeRoom none).push .quote) false true (.opened (nonspace b c).1) :=
        Or.inr ⟨rfl, makeRoom_unmatched l none, by simp [Line.push, LastQI], rfl, _, rfl⟩
      have hlo2 : (Phase.opened (nonspace b c).1).lo ≤ (quoteCursor b c).pos := by
        have := quote_cursor_gt b c; have := nonspace_ge b c
        simp only [Phase.lo, quoteCursor] at *
        have hc1 : (advBytes (toNonspace b c) 1).pos = (nonspace b c).1 + 1 := rfl
        have h2 := advCols_ge b 1 (advBytes (toNonspace b c) 1)
        split <;> omega
      have hrec := openBlocks_covers b lc ((l.makeRoom none).push .quote) (quoteCursor b c) false false true
        ctx (.opened (nonspace b c).1) bl2 hctx (pt_quoteCursor b c hq).1
        (lok_push _ .quote (lok_makeRoom l none hlok) (makeRoom_unmatched l none))
        hmode2 hinv2 hgood2 hcorr2 hlst2 hwf2 hnl2 hlo2 (by simp) (by simp) (fun _ => hcov2_new)
      exact ⟨fun a b0 hcov => hrec.1 a b0 (hcov2_pres a b0 hcov), fun _ => hrec.2 (Or.inl rfl)⟩
    · have hattach_room : ∀ (t : Tree), ctx.le ≤ t.stop →
          let bl1 := bl.applyAll ctx (l.roomEvents none)
          (∀ a b0, CoversInBld bl a b0 → CoversInBld (bl1.attach t ctx.ls) a b0) ∧
          CoversInBld (bl1.attach t ctx.ls) ctx.ls ctx.le := by
        intro t ht
        have hr := hroom none
        refine ⟨fun a b0 hcov => attach_covers_pres ?_ (hr.2.2.2.2 a b0 hcov),
          attach_covers_new (Nat.le_refl _) ht (hbot_noleaf _ _ hr.2.2.1 (makeRoom_leaf l none hlok) hr.2.2.2.1) ?_⟩
        · intro n rest hs
          have hstk := hr.1.stack
          rw [hs] at hstk
          exact Nat.le_trans (fits_last_le hstk.1) (Nat.le_trans (frontier_le ctx φ hcle) ht)
        · intro n rest hs
          have hstk := hr.1.stack
          rw [hs] at hstk
          refine ⟨Nat.le_trans (fits_last_le hstk.1) (Nat.le_trans (frontier_le ctx φ hcle) ht), ?_⟩
          exact stack_all_containers_of_noleaf _ _ hr.2.2.1 (makeRoom_leaf l none hlok) n (by rw [hs]; exact List.mem_cons_self)
      split
      · -- atx
        rename_i lv st en _
        rw [applyAll_append]
        have ha := hattach_room (.mk (.heading lv) (ctx.ls + (nonspace b c).1) ctx.le []) (Nat.le_refl _)
        exact ⟨ha.1, fun _ => ha.2⟩
      · split
        · -- openFence
          have hr := hroom none
          rw [applyAll_append]
          change (∀ a b0, CoversInBld bl a b0 → CoversInBld ((bl.applyAll ctx (l.roomEvents none)).push ctx _ _) a b0) ∧ _
          refine ⟨fun a b0 hcov => push_covers_pres (hr.2.2.2.2 a b0 hcov), fun _ => ?_⟩
          exact push_nonpara_covers_new (hbot_noleaf _ _ hr.2.2.1 (makeRoom_leaf l none hlok) hr.2.2.2.1) (by simp) (by simp [nodeEffStop])
        · split
          · -- math closed
            rename_i hmo
            have hlt_ns : (nonspace b c).1 < b.length := by
              by_cases hlt : (nonspace b c).1 < b.length
              · exact hlt
              · exfalso
                have heq : (nonspace b c).1 = b.length := by omega
                have hbf := blank_facts b c heq
                rw [hbf.2.2.1] at hmo; simp at hmo
            have hr := hroom none
            rw [applyAll_append]
            let bl1 := bl.applyAll ctx (l.roomEvents none)
            let bl2 := bl1.push ctx (.math false []) (nonspace b c).1
            let bl3 := bl2.mapTop (mathLine ⟨ctx.ls + ((nonspace b c).1 + 2), ctx.ls + max ((nonspace b c).1 + 2) (mathCloseAt b (nonspace b c).1), 0⟩)
            let bl4 := bl3.mapTop closeMath
            have hinv2 : Inv ctx (.opened (nonspace b c).1) bl2 :=
              apply_inv (by rw [hctx.1]; exact hctx.2) hr.1 (e := .math (nonspace b c).1)
                (φ' := .opened (nonspace b c).1)
                (by simp [Phase.next, Phase.openAt, hmode.not_sealed, hctx.1]; exact ⟨by omega, hlt_ns⟩)
            have hinv3 : Inv ctx (.opened (nonspace b c).1) bl3 :=
              apply_inv (by rw [hctx.1]; exact hctx.2) hinv2
                (e := .mathLine ((nonspace b c).1 + 2) (mathCloseAt b (nonspace b c).1) 0)
                (φ' := .opened (nonspace b c).1) (by simp [Phase.next])
            have hinv4 : Inv ctx (.opened (nonspace b c).1) bl4 :=
              mapTop_inv closeMath hinv3 (fun _ => closeMath_fields _) (fun _ _ h => closeMath_kind _ _ h)
            have hgood4 : BldGoodStack bl4.stack := by
              have hall := stack_all_containers_of_noleaf bl1 _ hr.2.2.1 (makeRoom_leaf l none hlok)
              simp only [bl4, bl3, bl2, Bld.push, Bld.mapTop, mathLine, closeMath]
              refine ⟨hall, ?_⟩
              cases bl1.stack <;> trivial
            have hlst4 : ∀ m ∈ bl4.stack, m.lstart ≤ ctx.ls := by
              intro m hm
              simp only [bl4, bl3, bl2, Bld.push, Bld.mapTop, mathLine, closeMath] at hm
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact Nat.le_refl _
              · exact hr.2.2.2.1 m hm'
            have htop4 : ∃ n rest, bl4.stack = n :: rest ∧
                ((∃ fs, n.kind = .fence fs) ∨ (∃ cl ms, n.kind = .math cl ms) ∨ n.kind = .html) :=
              ⟨_, bl1.stack, rfl, Or.inr (Or.inl ⟨true, _, rfl⟩)⟩
            have htop4' : ∃ n rest, bl4.stack = n :: rest ∧ (∀ ps, n.kind ≠ .para ps) ∧ n.kind ≠ .quote :=
              ⟨_, bl1.stack, rfl, by simp [mathLine, closeMath], by simp [mathLine, closeMath]⟩
            have hmap34 : ∀ a b0, CoversInBld bl2 a b0 → CoversInBld bl4 a b0 := by
              intro a b0 hcov
              apply mapTop_covers_pres (fun n _ _ => ⟨by unfold closeMath; split <;> rfl,
                by unfold closeMath; cases hnk : n.kind <;> simp [nodeEffStop, hnk],
                fun ps h => ⟨ps, by unfold closeMath; simp [h], fun _ hm => hm⟩,
                fun h ps' => by unfold closeMath; cases hnk : n.kind <;> simp [hnk] at h ⊢⟩)
              apply mapTop_covers_pres (fun n _ _ => ⟨by unfold mathLine; split <;> rfl,
                by unfold mathLine; cases hnk : n.kind <;> simp [nodeEffStop, hnk],
                fun ps h => ⟨ps, by unfold mathLine; simp [h], fun _ hm => hm⟩,
                fun h ps' => by unfold mathLine; cases hnk : n.kind <;> simp [hnk] at h ⊢⟩) hcov
            change (∀ a b0, CoversInBld bl a b0 → CoversInBld (bl4.closeLine ctx.le) a b0) ∧ _
            refine ⟨fun a b0 hcov => closeLine_covers_pres hgood4 htop4' hinv4 hcle (hmap34 a b0 (push_covers_pres (hr.2.2.2.2 a b0 hcov))),
              fun _ => closeLine_covers_new hgood4 hlst4 htop4 hinv4 hcle⟩
          · -- math openBlock
            have hr := hroom none
            rw [applyAll_append]
            have hmap : ∀ a b0 (bl2 : Bld), CoversInBld bl2 a b0 →
                CoversInBld (bl2.mapTop (mathLine ⟨ctx.ls + ((nonspace b c).1 + 2), ctx.ls + max ((nonspace b c).1 + 2) b.length, 0⟩)) a b0 := by
              intro a b0 bl2 hcov
              exact mapTop_covers_pres (fun n _ _ => ⟨by unfold mathLine; split <;> rfl,
                by unfold mathLine; cases hnk : n.kind <;> simp [nodeEffStop, hnk],
                fun ps h => ⟨ps, by unfold mathLine; simp [h], fun _ hm => hm⟩,
                fun h ps' => by unfold mathLine; cases hnk : n.kind <;> simp [hnk] at h ⊢⟩) hcov
            change (∀ a b0, CoversInBld bl a b0 → CoversInBld (((bl.applyAll ctx (l.roomEvents none)).push ctx _ _).mapTop _) a b0) ∧ _
            refine ⟨fun a b0 hcov => hmap a b0 _ (push_covers_pres (hr.2.2.2.2 a b0 hcov)), fun _ => ?_⟩
            exact hmap ctx.ls ctx.le _ (push_nonpara_covers_new (hbot_noleaf _ _ hr.2.2.1 (makeRoom_leaf l none hlok) hr.2.2.2.1) (by simp) (by simp [nodeEffStop]))
          · split
            · rename_i h hh
              have hlt_ns : (nonspace b c).1 < b.length := by
                by_cases hlt : (nonspace b c).1 < b.length
                · exact hlt
                · exfalso
                  have heq : (nonspace b c).1 = b.length := by omega
                  have hbf := blank_facts b c heq
                  rw [hbf.2.2.2.1 (!ml)] at hh; simp at hh
              dsimp only
              split
              · have hr := hroom none
                rw [applyAll_append]
                let bl1 := bl.applyAll ctx (l.roomEvents none)
                let bl2 := bl1.push ctx .html (nonspace b c).1
                have hinv2 : Inv ctx (.opened (nonspace b c).1) bl2 :=
                  apply_inv (by rw [hctx.1]; exact hctx.2) hr.1 (e := .html (nonspace b c).1)
                    (φ' := .opened (nonspace b c).1)
                    (by simp [Phase.next, Phase.openAt, hmode.not_sealed, hctx.1]; exact ⟨by omega, hlt_ns⟩)
                have hgood2 : BldGoodStack bl2.stack := by
                  have hall := stack_all_containers_of_noleaf bl1 _ hr.2.2.1 (makeRoom_leaf l none hlok)
                  refine ⟨hall, ?_⟩; simp only [bl2, Bld.push]; cases bl1.stack <;> trivial
                have hlst2 : ∀ m ∈ bl2.stack, m.lstart ≤ ctx.ls := by
                  intro m hm; rcases List.mem_cons.mp hm with rfl | hm'
                  · exact Nat.le_refl _
                  · exact hr.2.2.2.1 m hm'
                have htop2 : ∃ n rest, bl2.stack = n :: rest ∧
                    ((∃ fs, n.kind = .fence fs) ∨ (∃ cl ms, n.kind = .math cl ms) ∨ n.kind = .html) :=
                  ⟨_, bl1.stack, rfl, Or.inr (Or.inr rfl)⟩
                have htop2' : ∃ n rest, bl2.stack = n :: rest ∧ (∀ ps, n.kind ≠ .para ps) ∧ n.kind ≠ .quote :=
                  ⟨_, bl1.stack, rfl, by simp, by simp⟩
                change (∀ a b0, CoversInBld bl a b0 → CoversInBld (bl2.closeLine ctx.le) a b0) ∧ _
                exact ⟨fun a b0 hcov => closeLine_covers_pres hgood2 htop2' hinv2 hcle (push_covers_pres (hr.2.2.2.2 a b0 hcov)),
                  fun _ => closeLine_covers_new hgood2 hlst2 htop2 hinv2 hcle⟩
              · have hr := hroom none
                rw [applyAll_append]
                change (∀ a b0, CoversInBld bl a b0 → CoversInBld ((bl.applyAll ctx (l.roomEvents none)).push ctx _ _) a b0) ∧ _
                refine ⟨fun a b0 hcov => push_covers_pres (hr.2.2.2.2 a b0 hcov), fun _ => ?_⟩
                exact push_nonpara_covers_new (hbot_noleaf _ _ hr.2.2.1 (makeRoom_leaf l none hlok) hr.2.2.2.1) (by simp) (by simp [nodeEffStop])
            · split
              · -- setext
                rename_i hse
                have hpt_t : pt = true := by simp at hse; exact hse.1.1
                have hht : l.state.leaf.hasText = true := by simp at hse; exact hse.2
                have hpre : φ = .pre := hmode.pre_of_pt hpt_t
                subst hpre
                obtain ⟨n, rest, ls, hs, hnk, hlf⟩ := top_para_of_isPara bl l.state hcorr (hpt_p hpt_t)
                have hht_ls : (paraDefs ls).hasText = true := by simpa [hlf, Leaf.hasText] using hht
                have hok : ∀ m ∈ bl.stack, NodeOK m ctx.ls ∧ m.stop ≤ ctx.ls := by
                  intro m hm
                  have hnq := hinv.nodes m hm
                  have hst := hinv.phase m hm
                  have h1 := hnq.1
                  simp only [frontier, hst, Nat.max_self] at h1
                  exact ⟨h1, by omega⟩
                have hq : ∀ m ∈ bl.stack, m.kind = .quote → ctx.ls ≤ m.stop := by
                  intro m hm _; have := hinv.phase m hm; omega
                change (∀ a b0, CoversInBld bl a b0 → CoversInBld (bl.setext ctx.le _) a b0) ∧ _
                exact ⟨fun a b0 hcov => setext_covers_pres hgood ⟨n, rest, ls, hs, hnk⟩ hok hinv.stack hq hcle hcov,
                  fun _ => setext_covers_new hgood ⟨n, rest, ls, hs, hnk, hht_ls⟩ hok hinv.stack hcle⟩
              · split
                · -- rule
                  rw [applyAll_append]
                  have ha := hattach_room (.mk .rule (ctx.ls + (nonspace b c).1) ctx.le []) (Nat.le_refl _)
                  exact ⟨ha.1, fun _ => ha.2⟩
                · cases hlm : listMarker b c pt with
                  | none => simpa only [apply_ite Prod.snd] using hfinish
                  | some m =>
                    dsimp only
                    have hlm_gt := listMarker_cursor_gt b c pt m hlm
                    have hlm_f := listMarker_facts b c pt m hlm
                    have h1w : 1 ≤ m.width := by
                      unfold listMarker at hlm; simp only at hlm
                      split at hlm
                      · simp at hlm
                      · split at hlm
                        · simp at hlm
                        · split at hlm
                          · injection hlm with hlm; subst hlm; dsimp only; omega
                          · simp at hlm
                    have hr := hroom (some m.kind)
                    let bl1 := bl.applyAll ctx (l.roomEvents (some m.kind))
                    let fresh := (l.makeRoom (some m.kind)).state.containers.getLast? != some (.list m.kind)
                    let l' := l.makeRoom (some m.kind)
                    let l'' := if fresh then l'.push (.list m.kind) else l'
                    let listEv : List Event := if fresh then [.list c.pos (match m.kind with | .ordered _ => true | .bullet _ => false)] else []
                    let bl2 := bl1.applyAll ctx listEv
                    let bl3 := bl2.push ctx (.item ctx.le) c.pos
                    have hinv2 : Inv ctx (if fresh then .opened c.pos else φ) bl2 ∧
                        stackAbs bl2 = absOf l''.state ∧
                        (∀ m0 ∈ bl2.stack, m0.lstart ≤ ctx.ls) ∧
                        (∀ a b0, CoversInBld bl a b0 → CoversInBld bl2 a b0) := by
                      by_cases hfr : fresh = true
                      · simp only [bl2, listEv, l'', hfr, ↓reduceIte, Bld.applyAll, List.foldl_cons, List.foldl_nil, Bld.apply]
                        refine ⟨?_, ?_, ?_, fun a b0 hcov => push_covers_pres (hr.2.2.2.2 a b0 hcov)⟩
                        · exact apply_inv (by rw [hctx.1]; exact hctx.2) hr.1
                            (e := .list c.pos (match m.kind with | .ordered _ => true | .bullet _ => false))
                            (φ' := .opened c.pos)
                            (by simp [Phase.next, Phase.openAt, hmode.not_sealed, hctx.1]; exact ⟨hlo, hlm_gt.2⟩)
                        · rw [show bl1.push ctx (.list (match m.kind with | .ordered _ => true | .bullet _ => false)) c.pos =
                              bl1.apply ctx (.list c.pos (match m.kind with | .ordered _ => true | .bullet _ => false)) from rfl,
                            apply_abs, hr.2.2.1, absOf_push l' (.list m.kind) (makeRoom_leaf l (some m.kind) hlok)]
                          cases hmk : m.kind <;> simp [hmk, l', absApply, cAbs, ordered]
                        · intro m0 hm0; rcases List.mem_cons.mp hm0 with rfl | hm'
                          · exact Nat.le_refl _
                          · exact hr.2.2.2.1 m0 hm'
                      · simp only [bl2, listEv, l'', hfr, Bool.false_eq_true, ↓reduceIte, Bld.applyAll, List.foldl_nil]
                        exact ⟨hr.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2⟩
                    have hinv3 : Inv ctx (.opened c.pos) bl3 := by
                      exact apply_inv (by rw [hctx.1]; exact hctx.2) hinv2.1
                        (e := .item c.pos (nonspace b c).1 ((nonspace b c).1 + m.len))
                        (φ' := .opened c.pos)
                        (by
                          cases hfr : fresh <;> simp [Phase.next, Phase.openAt, hmode.not_sealed, hctx.1]
                          · exact ⟨hlo, hlm_gt.2⟩
                          · exact ⟨Nat.le_refl _, hlm_gt.2⟩)
                    have hlf2 : l''.state.leaf = .none := by
                      simp only [l'']; split <;> exact makeRoom_leaf l (some m.kind) hlok
                    have hgood3 : BldGoodStack bl3.stack := by
                      have hall := stack_all_containers_of_noleaf bl2 l''.state hinv2.2.1 hlf2
                      refine ⟨hall, ?_⟩; simp only [bl3, Bld.push]; cases bl2.stack <;> trivial
                    have hcorr3 : stackAbs bl3 = absOf (l''.push (.item m.width true)).state := by
                      rw [show bl3 = bl2.apply ctx (.item c.pos (nonspace b c).1 ((nonspace b c).1 + m.len)) from rfl,
                        apply_abs, hinv2.2.1, absOf_push l'' (.item m.width true) hlf2]; rfl
                    have hlst3 : ∀ m0 ∈ bl3.stack, m0.lstart ≤ ctx.ls := by
                      intro m0 hm0; rcases List.mem_cons.mp hm0 with rfl | hm'
                      · exact Nat.le_refl _
                      · exact hinv2.2.2.1 m0 hm'
                    have hcov3_pres : ∀ a b0, CoversInBld bl a b0 → CoversInBld bl3 a b0 :=
                      fun a b0 hcov => push_covers_pres (hinv2.2.2.2 a b0 hcov)
                    have hcov3_new : CoversInBld bl3 ctx.ls ctx.le :=
                      push_nonpara_covers_new (hbot_noleaf bl2 l''.state hinv2.2.1 hlf2 hinv2.2.2.1) (by simp) (by simp [nodeEffStop])
                    have hwf_mr := makeRoom_wf_helper l (some m.kind) hwf
                    have hwf3 : ContainersWF (l''.push (.item m.width true)).state.containers := by
                      simp only [l'']
                      by_cases hfr : fresh = true
                      · simp only [hfr, ↓reduceIte, Line.push, List.append_assoc, List.cons_append, List.nil_append]
                        apply containersWF_append_list_item m.kind m.width true h1w _ hwf_mr
                        intro k hgl
                        by_cases heq : k = m.kind
                        · subst heq; simp [fresh, hgl] at hfr
                        · exact makeRoom_some_not_other_list l m.kind hwf k heq hgl
                      · simp only [hfr, Bool.false_eq_true, ↓reduceIte, Line.push]
                        exact containersWF_append_item m.width true h1w _ hwf_mr
                    have hnl3 : NoLeafAfterList (l''.push (.item m.width true)).state := by
                      intro _ k; simp [Line.push]
                    have hlok'' : LOK l'' := by
                      simp only [l'']; split
                      · exact lok_push l' (.list m.kind) (lok_makeRoom l (some m.kind) hlok) (makeRoom_unmatched l (some m.kind))
                      · exact lok_makeRoom l (some m.kind) hlok
                    have hu'' : l''.unmatched = false := by
                      simp only [l'']; split <;> exact makeRoom_unmatched l (some m.kind)
                    have hmode3 : Mode (l''.push (.item m.width true)) false true (.opened c.pos) :=
                      Or.inr ⟨rfl, hu'', by simp [Line.push, LastQI], rfl, _, rfl⟩
                    have hrec := openBlocks_covers b lc (l''.push (.item m.width true)) m.cur false false true
                      ctx (.opened c.pos) bl3 hctx (hlm_f hpt).2.1
                      (lok_push l'' (.item m.width true) hlok'' hu'')
                      hmode3 hinv3 hgood3 hcorr3 hlst3 hwf3 hnl3 (by simp [Phase.lo]; omega)
                      (by simp) (by simp) (fun _ => hcov3_new)
                    simp only [applyAll_append]
                    exact ⟨fun a b0 hcov => hrec.1 a b0 (hcov3_pres a b0 hcov), fun _ => hrec.2 (Or.inl rfl)⟩
termination_by b.length - c.pos
decreasing_by
  · have := quote_cursor_gt b c
    have := nonspace_ge b c
    have := lt_length_of_drop_head (by assumption)
    simp only [quoteCursor]
    omega
  · have := listMarker_cursor_gt b c pt m hlm
    omega

private theorem has_quote_of_abs {bl : Bld} {st : State}
    (hcorr : stackAbs bl = absOf st) (hq : Container.quote ∈ st.containers) :
    ∃ m ∈ bl.stack, m.kind = .quote := by
  have hmem : AItem.q ∈ stackAbs bl := by
    rw [hcorr]; unfold absOf
    apply List.mem_append_right
    rw [List.mem_reverse]
    exact List.mem_map.mpr ⟨.quote, hq, rfl⟩
  obtain ⟨m, hm, habs⟩ := List.mem_map.mp hmem
  cases hk : m.kind <;> simp [nodeAbs, hk] at habs
  exact ⟨m, hm, hk⟩

private theorem top_kind_of_leaf {bl : Bld} {st : State} (hcorr : stackAbs bl = absOf st) :
    (∀ ch len ind, st.leaf = .fence ch len ind → ∃ n rest fs, bl.stack = n :: rest ∧ n.kind = .fence fs) ∧
    (st.leaf = .math → ∃ n rest cl ms, bl.stack = n :: rest ∧ n.kind = .math cl ms) ∧
    (∀ h, st.leaf = .html h → ∃ n rest, bl.stack = n :: rest ∧ n.kind = .html) ∧
    (st.leaf = .indented → ∃ n rest last ls bs, bl.stack = n :: rest ∧ n.kind = .indented last ls bs) := by
  unfold stackAbs at hcorr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ch len ind hl
    cases hs : bl.stack with
    | nil => rw [hs] at hcorr; simp [absOf, hl, leafAbs] at hcorr
    | cons n rest =>
      rw [hs] at hcorr; simp only [List.map_cons, absOf, hl, leafAbs, List.singleton_append] at hcorr
      have h1 := (List.cons.inj hcorr).1
      cases hk : n.kind <;> simp [nodeAbs, hk] at h1
      exact ⟨n, rest, _, rfl, hk⟩
  · intro hl
    cases hs : bl.stack with
    | nil => rw [hs] at hcorr; simp [absOf, hl, leafAbs] at hcorr
    | cons n rest =>
      rw [hs] at hcorr; simp only [List.map_cons, absOf, hl, leafAbs, List.singleton_append] at hcorr
      have h1 := (List.cons.inj hcorr).1
      cases hk : n.kind <;> simp [nodeAbs, hk] at h1
      exact ⟨n, rest, _, _, rfl, hk⟩
  · intro h hl
    cases hs : bl.stack with
    | nil => rw [hs] at hcorr; simp [absOf, hl, leafAbs] at hcorr
    | cons n rest =>
      rw [hs] at hcorr; simp only [List.map_cons, absOf, hl, leafAbs, List.singleton_append] at hcorr
      have h1 := (List.cons.inj hcorr).1
      cases hk : n.kind <;> simp [nodeAbs, hk] at h1
      exact ⟨n, rest, rfl, hk⟩
  · intro hl
    cases hs : bl.stack with
    | nil => rw [hs] at hcorr; simp [absOf, hl, leafAbs] at hcorr
    | cons n rest =>
      rw [hs] at hcorr; simp only [List.map_cons, absOf, hl, leafAbs, List.singleton_append] at hcorr
      have h1 := (List.cons.inj hcorr).1
      cases hk : n.kind <;> simp [nodeAbs, hk] at h1
      exact ⟨n, rest, _, _, _, rfl, hk⟩

private theorem openBlocks_blank_eq (b : List Char) (lc : Bool) (l : Line) (c : Cur) (ml pt : Bool)
    (hbl : blankAt b c = true) :
    (openBlocks b lc l c ml pt false).1 = l.closeUnmatched.state ∧
    (openBlocks b lc l c ml pt false).2 = l.closeEvents := by
  have hns : (nonspace b c).1 = b.length := by simpa [blankAt] using hbl
  have hbf := blank_facts b c hns
  have hset : isSetext (b.drop (nonspace b c).1) = false := by rw [hns]; simp [isSetext]
  have hbl_eq : ((nonspace b c).1 == b.length) = true := hbl
  unfold openBlocks
  simp only [hbl_eq, hset, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    hbf.1, hbf.2.1, hbf.2.2.1, hbf.2.2.2.1, hbf.2.2.2.2.1, hbf.2.2.2.2.2.1,
    reduceCtorEq, ↓reduceDIte]
  split
  · exact ⟨rfl, rfl⟩
  · cases hlm : listMarker b c pt with
    | none => exact ⟨rfl, rfl⟩
    | some m => rw [hbf.2.2.2.2.2.2 pt] at hlm; simp at hlm

private theorem advance_covers (st : State) (bl : Bld) (pos : Nat) (line : List Char)
    (hpre : PreInv pos bl) (hcorr : stackAbs bl = absOf st)
    (hwf : ContainersWF st.containers) (hnl : NoLeafAfterList st) :
    let ctx : Ctx := ⟨pos, pos + line.length, lineText line⟩
    let bl' := (bl.applyAll ctx (advance st (lineText line)).2).endLine (pos + line.length)
    (∀ a b0, CoversInBld bl a b0 → CoversInBld bl' a b0) ∧
    (isBlank (lineText line) = false → CoversInBld bl' pos (pos + line.length)) := by
  dsimp only
  let b := lineText line
  let le := pos + line.length
  let ctx : Ctx := ⟨pos, le, b⟩
  have hcle : ctx.ls ≤ ctx.le := Nat.le_add_right pos line.length
  have hcb : ctx.ls + ctx.b.length ≤ ctx.le := by
    have := lineText_length line; dsimp only [ctx, b, le]; omega
  have hinv0 : Inv ctx .pre bl := hpre.inv ctx rfl hcle
  have hgood0 : BldGoodStack bl.stack := bldGoodStack_of_corr st bl hcorr hnl
  have hlst0 : ∀ m ∈ bl.stack, m.lstart ≤ pos := by
    intro m hm
    have h1 := hpre.2 m hm
    have := h1.1.1; have := h1.1.2.1; have := h1.2; omega
  have hinv_end : ∀ evs ψ, Phase.pre.run b.length evs = some ψ →
      ∀ m ∈ (bl.applyAll ctx evs).stack, m.stop ≤ le := by
    intro evs ψ hrun m hm
    have hinv_e := applyAll_inv hcb evs .pre ψ bl hinv0 hrun
    exact (hinv_e.nodes m hm).2.2
  have hshape := line_shape st b
  obtain ⟨ψ_adv, hrun_adv⟩ := hshape
  have hstop_adv : ∀ m ∈ (bl.applyAll ctx (advance st b).2).stack, m.stop ≤ le :=
    hinv_end (advance st b).2 ψ_adv hrun_adv
  have hpt0 : PT b ⟨0, 0, false⟩ := ⟨fun h => by simp at h, Nat.zero_le _⟩
  have hmc_pt := pt_matchContainers b st.containers ⟨0, 0, false⟩ 0 hpt0
  have hmc_le := matchContainers_le b st.containers ⟨0, 0, false⟩ 0
  have hmc_bq : blankAt b ⟨0, 0, false⟩ = false →
      blankAt b (matchContainers b st.containers ⟨0, 0, false⟩ 0).1 = true →
      Container.quote ∈ st.containers.take (matchContainers b st.containers ⟨0, 0, false⟩ 0).2 := by
    intro hnb0 hbl
    simpa using matchContainers_blank_has_quote b st.containers ⟨0, 0, false⟩ 0 hpt0 hnb0 hbl
  have hbot_of_noleaf : ∀ (bl1 : Bld) (st1 : State), stackAbs bl1 = absOf st1 → st1.leaf = .none →
      (∀ m ∈ bl1.stack, m.lstart ≤ pos) →
      ∀ bot, bl1.stack.getLast? = some bot → bot.lstart ≤ pos ∧ ∀ ps, bot.kind ≠ .para ps := by
    intro bl1 st1 hcr1 hlf1 hls1 bot hgl
    have hbm := List.mem_of_getLast? hgl
    have hbc := stack_all_containers_of_noleaf bl1 st1 hcr1 hlf1 bot hbm
    exact ⟨hls1 bot hbm, fun ps h0 => by rw [h0] at hbc; simp [isContainerKind] at hbc⟩
  have hbot_nonpara : ∀ (bl1 : Bld) (st1 : State), stackAbs bl1 = absOf st1 → (∀ d, st1.leaf ≠ .para d) →
      (∀ m ∈ bl1.stack, m.lstart ≤ pos) →
      ∀ bot, bl1.stack.getLast? = some bot → bot.lstart ≤ pos ∧ ∀ ps, bot.kind ≠ .para ps := by
    intro bl1 st1 hcr1 hnp hls1 bot hgl
    have hbm := List.mem_of_getLast? hgl
    refine ⟨hls1 bot hbm, fun ps hbp => ?_⟩
    have hmem : AItem.para (paraDefs ps) ∈ absOf st1 := by
      rw [← hcr1]; exact List.mem_map.mpr ⟨bot, hbm, by simp [nodeAbs, hbp]⟩
    unfold absOf at hmem
    rcases List.mem_append.mp hmem with hl | hc
    · cases hlf : st1.leaf with
      | para d => exact hnp d hlf
      | _ => rw [hlf] at hl; simp [leafAbs] at hl
    · rw [List.mem_reverse, List.mem_map] at hc
      obtain ⟨ct, _, hct⟩ := hc
      cases ct <;> simp [cAbs] at hct
  have htk := top_kind_of_leaf hcorr
  change (∀ a b0, CoversInBld bl a b0 → CoversInBld ((bl.applyAll ctx (advance st b).2).endLine le) a b0) ∧
    (isBlank b = false → CoversInBld ((bl.applyAll ctx (advance st b).2).endLine le) pos le)
  unfold advance at hstop_adv ⊢
  dsimp only at hstop_adv ⊢
  generalize matchContainers b st.containers ⟨0, 0, false⟩ 0 = mc at hmc_pt hmc_le hmc_bq hstop_adv ⊢
  obtain ⟨c, matched⟩ := mc
  dsimp only at hmc_pt hmc_le hmc_bq hstop_adv ⊢
  simp only [Nat.zero_add] at hmc_le
  have hpt_c : PT b c := hmc_pt
  by_cases hall : (matched == st.containers.length) = true
  · simp only [hall, ↓reduceIte] at hstop_adv ⊢
    cases hlf : st.leaf with
    | fence ch len ind =>
      simp only [leafStep, leafEvents, hlf] at hstop_adv ⊢
      by_cases hcf : (decide (indentOf b c ≤ 3) && decide (len ≤ closingFence (b.drop (nonspace b c).1) ch)) = true
      · simp only [hcf, ↓reduceIte] at hstop_adv ⊢
        obtain ⟨n, rest, fs, hs, hnk⟩ := htk.1 ch len ind hlf
        have htop' : ∃ n rest, bl.stack = n :: rest ∧ (∀ ps, n.kind ≠ .para ps) ∧ n.kind ≠ .quote :=
          ⟨n, rest, hs, by simp [hnk], by simp [hnk]⟩
        have htop : ∃ n rest, bl.stack = n :: rest ∧
            ((∃ fs, n.kind = .fence fs) ∨ (∃ cl ms, n.kind = .math cl ms) ∨ n.kind = .html) :=
          ⟨n, rest, hs, Or.inl ⟨fs, hnk⟩⟩
        change (∀ a b0, CoversInBld bl a b0 → CoversInBld ((bl.closeLine le).endLine le) a b0) ∧ _
        exact ⟨fun a b0 hcov => endLine_covers hstop_adv (closeLine_covers_pres hgood0 htop' hinv0 hcle hcov),
          fun _ => endLine_covers hstop_adv (closeLine_covers_new hgood0 hlst0 htop hinv0 hcle)⟩
      · simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hstop_adv ⊢
        obtain ⟨n, rest, fs, hs, hnk⟩ := htk.1 ch len ind hlf
        let bl1 := bl.mapTop (codeLine le (((b.drop (stripCols b ind c).start).take (b.length - (stripCols b ind c).start)).all isSpace)
          ⟨pos + (stripCols b ind c).start, pos + max (stripCols b ind c).start b.length, (stripCols b ind c).leftover⟩)
        change (∀ a b0, CoversInBld bl a b0 → CoversInBld (bl1.endLine le) a b0) ∧ _
        constructor
        · intro a b0 hcov
          apply endLine_covers hstop_adv
          apply mapTop_covers_pres _ hcov
          intro n0 rest0 hs0
          rw [hs] at hs0; injection hs0 with hnn _; subst hnn
          exact ⟨by simp [codeLine, hnk], by simp [codeLine, hnk, nodeEffStop],
            fun ps h0 => by rw [hnk] at h0; simp at h0, fun _ ps' => by simp [codeLine, hnk]⟩
        · intro _
          apply endLine_covers_self
          · intro bot hgl
            have hcr1 : stackAbs bl1 = absOf st := by
              have := apply_abs ctx bl (.code (stripCols b ind c).start b.length (stripCols b ind c).leftover (blankAt b c && decide (indentOf b c < 4)))
              simpa [bl1, ctx, Bld.apply, hcorr, absApply] using this
            have hls1 : ∀ m ∈ bl1.stack, m.lstart ≤ pos := by
              intro m hm; simp only [bl1, Bld.mapTop, hs] at hm
              rcases List.mem_cons.mp hm with rfl | hm'
              · simpa [codeLine, hnk] using hlst0 n (by rw [hs]; exact List.mem_cons_self)
              · exact hlst0 m (by rw [hs]; exact List.mem_cons_of_mem _ hm')
            exact hbot_nonpara bl1 st hcr1 (by simp [hlf]) hls1 bot hgl
          · exact ⟨codeLine le (((b.drop (stripCols b ind c).start).take (b.length - (stripCols b ind c).start)).all isSpace)
                ⟨pos + (stripCols b ind c).start, pos + max (stripCols b ind c).start b.length, (stripCols b ind c).leftover⟩ n,
              by show _ ∈ bl1.stack; simp [bl1, Bld.mapTop, hs],
              Or.inr (Or.inl ⟨fs ++ [⟨pos + (stripCols b ind c).start, pos + max (stripCols b ind c).start b.length, (stripCols b ind c).leftover⟩], by simp [codeLine, hnk]⟩)⟩
    | math =>
      simp only [leafStep, leafEvents, hlf] at hstop_adv ⊢
      by_cases hcs : closeScan (!prevNotDollar b c.start) (b.drop c.start) = true
      · simp only [hcs, ↓reduceIte] at hstop_adv ⊢
        obtain ⟨n, rest, cl, ms, hs, hnk⟩ := htk.2.1 hlf
        let bl1 := bl.mapTop (mathLine ⟨pos + c.start, pos + max c.start ((mathCloser b c.start).getD b.length), c.leftover⟩)
        let bl2 := bl1.mapTop closeMath
        have hinv1 : Inv ctx .pre bl1 :=
          mapTop_inv _ hinv0 (fun m => mathLine_fields _ m) (fun m hi h => mathLine_kind _ m hi h)
        have hinv2 : Inv ctx .pre bl2 :=
          mapTop_inv _ hinv1 (fun m => closeMath_fields m) (fun m hi h => closeMath_kind m hi h)
        have hgood2 : BldGoodStack bl2.stack := by
          simp only [bl2, bl1, Bld.mapTop, hs, mathLine, closeMath, hnk]
          rw [hs] at hgood0
          refine ⟨hgood0.1, ?_⟩
          cases rest <;> trivial
        have hlst2 : ∀ m ∈ bl2.stack, m.lstart ≤ pos := by
          intro m hm; simp only [bl2, bl1, Bld.mapTop, hs, mathLine, closeMath, hnk] at hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hlst0 n (by rw [hs]; exact List.mem_cons_self)
          · exact hlst0 m (by rw [hs]; exact List.mem_cons_of_mem _ hm')
        let n2 : Node := { n with kind := .math true (ms ++ [⟨pos + c.start, pos + max c.start ((mathCloser b c.start).getD b.length), c.leftover⟩]) }
        have htop2 : ∃ n0 rest0, bl2.stack = n0 :: rest0 ∧
            ((∃ fs, n0.kind = .fence fs) ∨ (∃ cl0 ms0, n0.kind = .math cl0 ms0) ∨ n0.kind = .html) :=
          ⟨n2, rest, by simp [bl2, bl1, n2, Bld.mapTop, hs, mathLine, closeMath, hnk], Or.inr (Or.inl ⟨true, _, rfl⟩)⟩
        have htop2' : ∃ n0 rest0, bl2.stack = n0 :: rest0 ∧ (∀ ps, n0.kind ≠ .para ps) ∧ n0.kind ≠ .quote :=
          ⟨n2, rest, by simp [bl2, bl1, n2, Bld.mapTop, hs, mathLine, closeMath, hnk], by simp [n2], by simp [n2]⟩
        have hmap12 : ∀ a b0, CoversInBld bl a b0 → CoversInBld bl2 a b0 := by
          intro a b0 hcov
          apply mapTop_covers_pres (fun m _ _ => ⟨by unfold closeMath; split <;> rfl,
            by unfold closeMath; cases hmk : m.kind <;> simp [nodeEffStop, hmk],
            fun ps h => ⟨ps, by unfold closeMath; simp [h], fun _ hm => hm⟩,
            fun h ps' => by unfold closeMath; cases hmk : m.kind <;> simp [hmk] at h ⊢⟩)
          apply mapTop_covers_pres (fun m _ _ => ⟨by unfold mathLine; split <;> rfl,
            by unfold mathLine; cases hmk : m.kind <;> simp [nodeEffStop, hmk],
            fun ps h => ⟨ps, by unfold mathLine; simp [h], fun _ hm => hm⟩,
            fun h ps' => by unfold mathLine; cases hmk : m.kind <;> simp [hmk] at h ⊢⟩) hcov
        change (∀ a b0, CoversInBld bl a b0 → CoversInBld ((bl2.closeLine le).endLine le) a b0) ∧ _
        exact ⟨fun a b0 hcov => endLine_covers hstop_adv (closeLine_covers_pres hgood2 htop2' hinv2 hcle (hmap12 a b0 hcov)),
          fun _ => endLine_covers hstop_adv (closeLine_covers_new hgood2 hlst2 htop2 hinv2 hcle)⟩
      · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hstop_adv ⊢
        obtain ⟨n, rest, cl, ms, hs, hnk⟩ := htk.2.1 hlf
        let bl1 := bl.mapTop (mathLine ⟨pos + c.start, pos + max c.start b.length, c.leftover⟩)
        change (∀ a b0, CoversInBld bl a b0 → CoversInBld (bl1.endLine le) a b0) ∧ _
        constructor
        · intro a b0 hcov
          apply endLine_covers hstop_adv
          exact mapTop_covers_pres (fun m _ _ => ⟨by unfold mathLine; split <;> rfl,
            by unfold mathLine; cases hmk : m.kind <;> simp [nodeEffStop, hmk],
            fun ps h => ⟨ps, by unfold mathLine; simp [h], fun _ hm => hm⟩,
            fun h ps' => by unfold mathLine; cases hmk : m.kind <;> simp [hmk] at h ⊢⟩) hcov
        · intro _
          apply endLine_covers_self
          · intro bot hgl
            have hcr1 : stackAbs bl1 = absOf st := by
              have := apply_abs ctx bl (.mathLine c.start b.length c.leftover)
              simpa [bl1, ctx, Bld.apply, hcorr, absApply] using this
            have hls1 : ∀ m ∈ bl1.stack, m.lstart ≤ pos := by
              intro m hm; simp only [bl1, Bld.mapTop, hs, mathLine, hnk] at hm
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact hlst0 n (by rw [hs]; exact List.mem_cons_self)
              · exact hlst0 m (by rw [hs]; exact List.mem_cons_of_mem _ hm')
            exact hbot_nonpara bl1 st hcr1 (by simp [hlf]) hls1 bot hgl
          · exact ⟨mathLine ⟨pos + c.start, pos + max c.start b.length, c.leftover⟩ n,
              by show _ ∈ bl1.stack; simp [bl1, Bld.mapTop, hs],
              Or.inr (Or.inr (Or.inl ⟨cl, ms ++ [⟨pos + c.start, pos + max c.start b.length, c.leftover⟩], by simp [mathLine, hnk]⟩))⟩
    | html h =>
      simp only [leafStep, leafEvents, hlf] at hstop_adv ⊢
      by_cases hhb : (h.endsAtBlank && blankAt b c) = true
      · simp only [hhb, ↓reduceIte] at hstop_adv ⊢
        have hbl_c : blankAt b c = true := by simp at hhb; exact hhb.2
        rw [applyAll_append]
        have hcc := closes_covers hcb [.close] (by simp) bl hinv0 hgood0 hlst0
        have hcr1 : stackAbs (bl.applyAll ctx [.close]) = absOf ⟨st.containers, .none⟩ := by
          rw [applyAll_abs, hcorr]; simp [absAll, absApply, absOf, hlf, leafAbs]
        have hbf := blank_facts b c (by simp [blankAt] at hbl_c; exact hbl_c)
        have hob := openBlocks_covers b false ⟨⟨st.containers, .none⟩, matched, true⟩ c false false false
          ctx .pre (bl.applyAll ctx [.close]) ⟨rfl, hcb⟩ hpt_c ⟨fun _ => hmc_le, fun h => by simp at h⟩ (Or.inl ⟨rfl, rfl⟩)
          hcc.1 hcc.2.1 hcr1 hcc.2.2.1 hwf (fun hne => absurd rfl hne) (by simp [Phase.lo]) (by simp) (by simp) (by simp)
        constructor
        · intro a b0 hcov
          exact endLine_covers hstop_adv (hob.1 a b0 (hcc.2.2.2 a b0 hcov))
        · intro hnb_b
          have hnb0 : blankAt b ⟨0, 0, false⟩ = false := by
            cases h0 : blankAt b ⟨0, 0, false⟩ with
            | false => rfl
            | true => rw [blankAt_zero_iff] at h0; rw [h0] at hnb_b; simp at hnb_b
          have hq_in : Container.quote ∈ st.containers.take matched := hmc_bq hnb0 hbl_c
          have hbk_eq := openBlocks_blank_eq b false ⟨⟨st.containers, .none⟩, matched, true⟩ c false false hbl_c
          have hcr_end : stackAbs ((bl.applyAll ctx [.close]).applyAll ctx (openBlocks b false ⟨⟨st.containers, .none⟩, matched, true⟩ c false false false).2) =
              absOf ⟨st.containers.take matched, .none⟩ := by
            rw [applyAll_abs, hcr1]
            change absAll b _ _ = _
            rw [hbk_eq.2, close_fold b ⟨⟨st.containers, .none⟩, matched, true⟩ ⟨fun _ => hmc_le, fun h => by simp at h⟩]
            rfl
          have hq_stack := has_quote_of_abs hcr_end hq_in
          have hls_end : ∀ m ∈ ((bl.applyAll ctx [.close]).applyAll ctx (openBlocks b false ⟨⟨st.containers, .none⟩, matched, true⟩ c false false false).2).stack, m.lstart ≤ pos := by
            rw [hbk_eq.2]
            exact (closes_covers hcb _ (closeEvents_close _) _ hcc.1 hcc.2.1 hcc.2.2.1).2.2.1
          apply endLine_covers_self (hbot_of_noleaf _ _ hcr_end rfl hls_end)
          obtain ⟨m, hm, hmk⟩ := hq_stack
          exact ⟨m, hm, Or.inl hmk⟩
      · simp only [hhb, Bool.false_eq_true, ↓reduceIte] at hstop_adv ⊢
        by_cases hhe : h.endsOn (b.drop c.pos) = true
        · simp only [hhe, ↓reduceIte] at hstop_adv ⊢
          obtain ⟨n, rest, hs, hnk⟩ := htk.2.2.1 h hlf
          have htop' : ∃ n rest, bl.stack = n :: rest ∧ (∀ ps, n.kind ≠ .para ps) ∧ n.kind ≠ .quote :=
            ⟨n, rest, hs, by simp [hnk], by simp [hnk]⟩
          have htop : ∃ n rest, bl.stack = n :: rest ∧
              ((∃ fs, n.kind = .fence fs) ∨ (∃ cl ms, n.kind = .math cl ms) ∨ n.kind = .html) :=
            ⟨n, rest, hs, Or.inr (Or.inr hnk)⟩
          change (∀ a b0, CoversInBld bl a b0 → CoversInBld ((bl.closeLine le).endLine le) a b0) ∧ _
          exact ⟨fun a b0 hcov => endLine_covers hstop_adv (closeLine_covers_pres hgood0 htop' hinv0 hcle hcov),
            fun _ => endLine_covers hstop_adv (closeLine_covers_new hgood0 hlst0 htop hinv0 hcle)⟩
        · simp only [hhe, Bool.false_eq_true, ↓reduceIte, Bld.applyAll, List.foldl_nil] at hstop_adv ⊢
          obtain ⟨n, rest, hs, hnk⟩ := htk.2.2.1 h hlf
          exact ⟨fun a b0 hcov => endLine_covers hstop_adv hcov,
            fun _ => endLine_covers_self (hbot_nonpara bl st hcorr (by simp [hlf]) hlst0)
              ⟨n, by rw [hs]; exact List.mem_cons_self, Or.inr (Or.inr (Or.inr hnk))⟩⟩
    | indented =>
      simp only [leafStep, leafEvents, hlf] at hstop_adv ⊢
      by_cases h4 : 4 ≤ indentOf b c
      · simp only [h4, ↓reduceIte] at hstop_adv ⊢
        obtain ⟨n, rest, last, ls, bs, hs, hnk⟩ := htk.2.2.2 hlf
        let ic := advCols b 4 c
        let blk := ((b.drop ic.start).take (b.length - ic.start)).all isSpace
        let bl1 := bl.mapTop (codeLine le blk ⟨pos + ic.start, pos + max ic.start b.length, ic.leftover⟩)
        change (∀ a b0, CoversInBld bl a b0 → CoversInBld (bl1.endLine le) a b0) ∧ _
        constructor
        · intro a b0 hcov
          apply endLine_covers hstop_adv
          apply mapTop_covers_pres _ hcov
          intro n0 rest0 hs0
          rw [hs] at hs0; injection hs0 with hnn _; subst hnn
          have hn_ok := (hpre.2 n (by rw [hs]; exact List.mem_cons_self)).1.2.2
          simp only [KindOK, hnk] at hn_ok
          refine ⟨by unfold codeLine; simp [hnk]; split <;> rfl,
            by
              unfold codeLine; simp only [hnk]
              split
              · simp [nodeEffStop, hnk]
              · simp only [nodeEffStop, hnk]; exact Nat.le_trans hn_ok.2 hcle,
            fun ps h0 => by rw [hnk] at h0; simp at h0,
            fun _ ps' => by unfold codeLine; simp [hnk]; split <;> simp⟩
        · intro hnb_b
          by_cases hbl_c : blankAt b c = true
          · have hnb0 : blankAt b ⟨0, 0, false⟩ = false := by
              cases h0 : blankAt b ⟨0, 0, false⟩ with
              | false => rfl
              | true => rw [blankAt_zero_iff] at h0; rw [h0] at hnb_b; simp at hnb_b
            have hq_in : Container.quote ∈ st.containers.take matched := hmc_bq hnb0 hbl_c
            have hq_in' : Container.quote ∈ st.containers := List.mem_of_mem_take hq_in
            have hcr1 : stackAbs bl1 = absOf st := by
              have := apply_abs ctx bl (.code ic.start b.length ic.leftover false)
              simpa [bl1, ctx, Bld.apply, hcorr, absApply] using this
            have hls1 : ∀ m ∈ bl1.stack, m.lstart ≤ pos := by
              intro m hm; simp only [bl1, Bld.mapTop, hs] at hm
              rcases List.mem_cons.mp hm with rfl | hm'
              · have : (codeLine le blk ⟨pos + ic.start, pos + max ic.start b.length, ic.leftover⟩ n).lstart = n.lstart := by
                  unfold codeLine; simp [hnk]; split <;> rfl
                rw [this]; exact hlst0 n (by rw [hs]; exact List.mem_cons_self)
              · exact hlst0 m (by rw [hs]; exact List.mem_cons_of_mem _ hm')
            obtain ⟨qm, hqm, hqmk⟩ := has_quote_of_abs hcr1 hq_in'
            exact endLine_covers_self (hbot_nonpara bl1 st hcr1 (by simp [hlf]) hls1) ⟨qm, hqm, Or.inl hqmk⟩
          · have hblk_f : blk = false := by
              have hnb_c : blankAt b c = false := by cases h0 : blankAt b c <;> simp_all
              have hnb_ic := blankAt_advCols_false b 4 c hpt_c h4 hnb_c
              have hic_le : ic.start ≤ (nonspace b c).1 := advCols_start_le b 4 c hpt_c h4
              have hns_lt : (nonspace b c).1 < b.length := by
                have := nonspace_le b c hpt_c.2
                have hne : (nonspace b c).1 ≠ b.length := by intro heq; simp [blankAt, heq] at hnb_c
                omega
              have hall_f : (b.drop ic.start).all isSpace = false := by
                have hic_pos_le : ic.pos ≤ ic.start := by simp [Cur.start]
                have hpt_ic := pt_advCols b 4 c hpt_c
                have hns_le_ic : (nonspace b c).1 < b.length := hns_lt
                -- Since ic.start ≤ (nonspace b c).1 < b.length, b[(nonspace b c).1] is in b.drop ic.start and is not space!
                have hnot_all : ¬ (b.drop ic.start).all isSpace = true := by
                  intro hall_t
                  have hbl_ic' : (b.drop ic.pos).all isSpace = true := by
                    cases hp : ic.part with
                    | false => simpa [Cur.start, hp] using hall_t
                    | true =>
                      have htab : b[ic.pos]? = some '\t' := hpt_ic.1 hp
                      have hlt_ic : ic.pos < b.length := (List.getElem?_eq_some_iff.mp htab).1
                      have hdrop_eq : b.drop ic.pos = '\t' :: b.drop (ic.pos + 1) := by
                        rw [List.drop_eq_getElem_cons hlt_ic]
                        have hget := (List.getElem?_eq_some_iff.mp htab).2
                        rw [hget]
                      rw [hdrop_eq, List.all_cons]
                      simp only [isSpace, beq_self_eq_true, Bool.or_true, Bool.true_and]
                      simpa [Cur.start, hp] using hall_t
                  have := (blankAt_iff_drop_all b ic hpt_ic.2).mpr hbl_ic'
                  rw [this] at hnb_ic; simp at hnb_ic
                cases h0 : (b.drop ic.start).all isSpace <;> simp_all
              simpa [blk, take_rest] using hall_f
            apply endLine_covers hstop_adv
            change CoversInBld bl1 pos le
            right
            have hcr1 : stackAbs bl1 = absOf st := by
              have := apply_abs ctx bl (.code ic.start b.length ic.leftover false)
              simpa [bl1, ctx, Bld.apply, hcorr, absApply] using this
            have hls1 : ∀ m ∈ bl1.stack, m.lstart ≤ pos := by
              intro m hm; simp only [bl1, Bld.mapTop, hs] at hm
              rcases List.mem_cons.mp hm with rfl | hm'
              · simp [codeLine, hnk, hblk_f]; exact hlst0 n (by rw [hs]; exact List.mem_cons_self)
              · exact hlst0 m (by rw [hs]; exact List.mem_cons_of_mem _ hm')
            have hne1 : bl1.stack ≠ [] := by simp [bl1, Bld.mapTop, hs]
            cases hgl1 : bl1.stack.getLast? with
            | none => exact absurd (List.getLast?_eq_none_iff.mp hgl1) hne1
            | some bot =>
              obtain ⟨hbl, hbnp⟩ := hbot_nonpara bl1 st hcr1 (by simp [hlf]) hls1 bot hgl1
              have hgoal : bot.lstart ≤ pos ∧ ∃ m ∈ bl1.stack, le ≤ nodeEffStop m :=
                ⟨hbl, codeLine le blk ⟨pos + ic.start, pos + max ic.start b.length, ic.leftover⟩ n,
                  by simp [bl1, Bld.mapTop, hs], by simp [codeLine, hnk, hblk_f, nodeEffStop]⟩
              cases hbk : bot.kind with
              | para ps => exact absurd hbk (hbnp ps)
              | _ => simpa [hbk] using hgoal
      · by_cases hbl_c : blankAt b c = true
        · simp only [h4, hbl_c, Bool.or_true, ↓reduceIte] at hstop_adv ⊢
          obtain ⟨n, rest, last, ls, bs, hs, hnk⟩ := htk.2.2.2 hlf
          let bl1 := bl.mapTop (blankCodeLine ⟨pos + b.length, pos + b.length, 0⟩)
          change (∀ a b0, CoversInBld bl a b0 → CoversInBld (bl1.endLine le) a b0) ∧ _
          constructor
          · intro a b0 hcov
            apply endLine_covers hstop_adv
            exact mapTop_covers_pres (fun m _ _ => ⟨by unfold blankCodeLine; split <;> rfl,
              by unfold blankCodeLine; cases hmk : m.kind <;> simp [nodeEffStop, hmk],
              fun ps h => ⟨ps, by unfold blankCodeLine; simp [h], fun _ hm => hm⟩,
              fun h ps' => by unfold blankCodeLine; cases hmk : m.kind <;> simp [hmk] at h ⊢⟩) hcov
          · intro hnb_b
            have hnb0 : blankAt b ⟨0, 0, false⟩ = false := by
              cases h0 : blankAt b ⟨0, 0, false⟩ with
              | false => rfl
              | true => rw [blankAt_zero_iff] at h0; rw [h0] at hnb_b; simp at hnb_b
            have hq_in : Container.quote ∈ st.containers.take matched := hmc_bq hnb0 hbl_c
            have hcr1 : stackAbs bl1 = absOf st := by
              have := apply_abs ctx bl .blank
              simpa [bl1, ctx, Bld.apply, hcorr, absApply] using this
            have hls1 : ∀ m ∈ bl1.stack, m.lstart ≤ pos := by
              intro m hm; simp only [bl1, Bld.mapTop, hs, blankCodeLine, hnk] at hm
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact hlst0 n (by rw [hs]; exact List.mem_cons_self)
              · exact hlst0 m (by rw [hs]; exact List.mem_cons_of_mem _ hm')
            obtain ⟨qm, hqm, hqmk⟩ := has_quote_of_abs hcr1 (List.mem_of_mem_take hq_in)
            exact endLine_covers_self (hbot_nonpara bl1 st hcr1 (by simp [hlf]) hls1) ⟨qm, hqm, Or.inl hqmk⟩
        · simp only [h4, hbl_c, decide_false, Bool.false_eq_true, Bool.or_false, ↓reduceIte] at hstop_adv ⊢
          rw [applyAll_append]
          have hcc := closes_covers hcb [.close] (by simp) bl hinv0 hgood0 hlst0
          have hcr1 : stackAbs (bl.applyAll ctx [.close]) = absOf ⟨st.containers, .none⟩ := by
            rw [applyAll_abs, hcorr]; simp [absAll, absApply, absOf, hlf, leafAbs]
          have hnb_c : blankAt b c = false := by cases h0 : blankAt b c <;> simp_all
          have hob := openBlocks_covers b false ⟨⟨st.containers, .none⟩, matched, true⟩ c false false false
            ctx .pre (bl.applyAll ctx [.close]) ⟨rfl, hcb⟩ hpt_c ⟨fun _ => hmc_le, fun h => by simp at h⟩ (Or.inl ⟨rfl, rfl⟩)
            hcc.1 hcc.2.1 hcr1 hcc.2.2.1 hwf (fun hne => absurd rfl hne) (by simp [Phase.lo]) (by simp) (by simp) (by simp)
          exact ⟨fun a b0 hcov => endLine_covers hstop_adv (hob.1 a b0 (hcc.2.2.2 a b0 hcov)),
            fun _ => endLine_covers hstop_adv (hob.2 (Or.inr hnb_c))⟩
    | para d =>
      simp only [leafStep, leafEvents, hlf] at hstop_adv ⊢
      by_cases hbl_c : blankAt b c = true
      · simp only [hbl_c, ↓reduceIte] at hstop_adv ⊢
        rw [applyAll_append]
        have hcc := closes_covers hcb [.close] (by simp) bl hinv0 hgood0 hlst0
        have hcr1 : stackAbs (bl.applyAll ctx [.close]) = absOf ⟨st.containers, .none⟩ := by
          rw [applyAll_abs, hcorr]; simp [absAll, absApply, absOf, hlf, leafAbs]
        have hbf := blank_facts b c (by simp [blankAt] at hbl_c; exact hbl_c)
        have hob := openBlocks_covers b false ⟨⟨st.containers, .none⟩, matched, true⟩ c false false false
          ctx .pre (bl.applyAll ctx [.close]) ⟨rfl, hcb⟩ hpt_c ⟨fun _ => hmc_le, fun h => by simp at h⟩ (Or.inl ⟨rfl, rfl⟩)
          hcc.1 hcc.2.1 hcr1 hcc.2.2.1 hwf (fun hne => absurd rfl hne) (by simp [Phase.lo]) (by simp) (by simp) (by simp)
        constructor
        · intro a b0 hcov; exact endLine_covers hstop_adv (hob.1 a b0 (hcc.2.2.2 a b0 hcov))
        · intro hnb_b
          have hnb0 : blankAt b ⟨0, 0, false⟩ = false := by
            cases h0 : blankAt b ⟨0, 0, false⟩ with
            | false => rfl
            | true => rw [blankAt_zero_iff] at h0; rw [h0] at hnb_b; simp at hnb_b
          have hq_in : Container.quote ∈ st.containers.take matched := hmc_bq hnb0 hbl_c
          have hbk_eq := openBlocks_blank_eq b false ⟨⟨st.containers, .none⟩, matched, true⟩ c false false hbl_c
          have hcr_end : stackAbs ((bl.applyAll ctx [.close]).applyAll ctx (openBlocks b false ⟨⟨st.containers, .none⟩, matched, true⟩ c false false false).2) =
              absOf ⟨st.containers.take matched, .none⟩ := by
            rw [applyAll_abs, hcr1]
            change absAll b _ _ = _
            rw [hbk_eq.2, close_fold b ⟨⟨st.containers, .none⟩, matched, true⟩ ⟨fun _ => hmc_le, fun h => by simp at h⟩]
            rfl
          have hls_end : ∀ m ∈ ((bl.applyAll ctx [.close]).applyAll ctx (openBlocks b false ⟨⟨st.containers, .none⟩, matched, true⟩ c false false false).2).stack, m.lstart ≤ pos := by
            rw [hbk_eq.2]
            exact (closes_covers hcb _ (closeEvents_close _) _ hcc.1 hcc.2.1 hcc.2.2.1).2.2.1
          obtain ⟨qm, hqm, hqmk⟩ := has_quote_of_abs hcr_end hq_in
          exact endLine_covers_self (hbot_of_noleaf _ _ hcr_end rfl hls_end) ⟨qm, hqm, Or.inl hqmk⟩
      · simp only [hbl_c, Bool.false_eq_true, ↓reduceIte, List.nil_append, hlf, Leaf.isPara, Bool.true_and, Bool.not_true, Bool.false_and] at hstop_adv ⊢
        have hnb_c : blankAt b c = false := by cases h0 : blankAt b c <;> simp_all
        have hob := openBlocks_covers b false ⟨st, matched, true⟩ c true true false
          ctx .pre bl ⟨rfl, hcb⟩ hpt_c ⟨fun _ => hmc_le, fun h => by simp at h⟩ (Or.inl ⟨rfl, rfl⟩)
          hinv0 hgood0 hcorr hlst0 hwf hnl (by simp [Phase.lo]) (by simp) (fun _ => by simp [hlf, Leaf.isPara]) (by simp)
        exact ⟨fun a b0 hcov => endLine_covers hstop_adv (hob.1 a b0 hcov),
          fun _ => endLine_covers hstop_adv (hob.2 (Or.inr hnb_c))⟩
    | none =>
      simp only [leafStep, leafEvents, hlf, List.nil_append, Leaf.isPara, Bool.and_false] at hstop_adv ⊢
      have hob := openBlocks_covers b false ⟨st, matched, true⟩ c false false false
        ctx .pre bl ⟨rfl, hcb⟩ hpt_c ⟨fun _ => hmc_le, fun h => by simp at h⟩ (Or.inl ⟨rfl, rfl⟩)
        hinv0 hgood0 hcorr hlst0 hwf hnl (by simp [Phase.lo]) (by simp) (by simp) (by simp)
      constructor
      · intro a b0 hcov; exact endLine_covers hstop_adv (hob.1 a b0 hcov)
      · intro hnb_b
        by_cases hbl_c : blankAt b c = true
        · have hnb0 : blankAt b ⟨0, 0, false⟩ = false := by
            cases h0 : blankAt b ⟨0, 0, false⟩ with
            | false => rfl
            | true => rw [blankAt_zero_iff] at h0; rw [h0] at hnb_b; simp at hnb_b
          have hq_in : Container.quote ∈ st.containers.take matched := hmc_bq hnb0 hbl_c
          have hbk_eq := openBlocks_blank_eq b false ⟨st, matched, true⟩ c false false hbl_c
          have hcr_end : stackAbs (bl.applyAll ctx (openBlocks b false ⟨st, matched, true⟩ c false false false).2) =
              absOf ⟨st.containers.take matched, .none⟩ := by
            rw [applyAll_abs, hcorr]
            change absAll b _ _ = _
            rw [hbk_eq.2, close_fold b ⟨st, matched, true⟩ ⟨fun _ => hmc_le, fun h => by simp at h⟩]
            rfl
          have hls_end : ∀ m ∈ (bl.applyAll ctx (openBlocks b false ⟨st, matched, true⟩ c false false false).2).stack, m.lstart ≤ pos := by
            rw [hbk_eq.2]
            exact (closes_covers hcb _ (closeEvents_close _) bl hinv0 hgood0 hlst0).2.2.1
          obtain ⟨qm, hqm, hqmk⟩ := has_quote_of_abs hcr_end hq_in
          exact endLine_covers_self (hbot_of_noleaf _ _ hcr_end rfl hls_end) ⟨qm, hqm, Or.inl hqmk⟩
        · have hnb_c : blankAt b c = false := by cases h0 : blankAt b c <;> simp_all
          exact endLine_covers hstop_adv (hob.2 (Or.inr hnb_c))
  · simp only [hall, Bool.false_eq_true, ↓reduceIte, List.nil_append, Bool.not_false, Bool.true_and, Bool.false_and] at hstop_adv ⊢
    have hob := openBlocks_covers b st.leaf.isPara ⟨st, matched, true⟩ c st.leaf.isPara false false
      ctx .pre bl ⟨rfl, hcb⟩ hpt_c ⟨fun _ => hmc_le, fun h => by simp at h⟩ (Or.inl ⟨rfl, rfl⟩)
      hinv0 hgood0 hcorr hlst0 hwf hnl (by simp [Phase.lo]) (fun _ h => h) (by simp) (by simp)
    constructor
    · intro a b0 hcov; exact endLine_covers hstop_adv (hob.1 a b0 hcov)
    · intro hnb_b
      by_cases hbl_c : blankAt b c = true
      · have hnb0 : blankAt b ⟨0, 0, false⟩ = false := by
          cases h0 : blankAt b ⟨0, 0, false⟩ with
          | false => rfl
          | true => rw [blankAt_zero_iff] at h0; rw [h0] at hnb_b; simp at hnb_b
        have hq_in : Container.quote ∈ st.containers.take matched := hmc_bq hnb0 hbl_c
        have hbk_eq := openBlocks_blank_eq b st.leaf.isPara ⟨st, matched, true⟩ c st.leaf.isPara false hbl_c
        have hcr_end : stackAbs (bl.applyAll ctx (openBlocks b st.leaf.isPara ⟨st, matched, true⟩ c st.leaf.isPara false false).2) =
            absOf ⟨st.containers.take matched, .none⟩ := by
          rw [applyAll_abs, hcorr]
          change absAll b _ _ = _
          rw [hbk_eq.2, close_fold b ⟨st, matched, true⟩ ⟨fun _ => hmc_le, fun h => by simp at h⟩]
          rfl
        have hls_end : ∀ m ∈ (bl.applyAll ctx (openBlocks b st.leaf.isPara ⟨st, matched, true⟩ c st.leaf.isPara false false).2).stack, m.lstart ≤ pos := by
          rw [hbk_eq.2]
          exact (closes_covers hcb _ (closeEvents_close _) bl hinv0 hgood0 hlst0).2.2.1
        obtain ⟨qm, hqm, hqmk⟩ := has_quote_of_abs hcr_end hq_in
        exact endLine_covers_self (hbot_of_noleaf _ _ hcr_end rfl hls_end) ⟨qm, hqm, Or.inl hqmk⟩
      · have hnb_c : blankAt b c = false := by cases h0 : blankAt b c <;> simp_all
        exact endLine_covers hstop_adv (hob.2 (Or.inr hnb_c))

private theorem buildFrom_covers_prefix (lines : List (List Char)) :
    ∀ n, n ≤ lines.length →
      ∀ j < n, isBlank (textOf lines j) = false →
        CoversInBld (buildFrom State.init ⟨[], []⟩ 0 (lines.take n)) (lineStart lines j) (lineEnd lines j)
  | 0, _, j, hj, _ => by omega
  | n + 1, hn, j, hj, hnb => by
    rw [take_succ_of_lt lines n (by omega), buildFrom_append, buildFrom_line]
    have hpre : PreInv (lineStart lines n) (buildFrom State.init ⟨[], []⟩ 0 (lines.take n)) := by
      have := buildFrom_pre line_shape (lines.take n) State.init ⟨[], []⟩ 0 ⟨Fits.nil, fun _ h => by simp at h⟩
      simpa [lineStart] using this
    have hcorr : stackAbs (buildFrom State.init ⟨[], []⟩ 0 (lines.take n)) = absOf (stateBefore lines n) :=
      prefix_corr lines n
    have ⟨hwf, hnl⟩ := stateBefore_wf_and_noLeaf lines n
    have hadv := advance_covers (stateBefore lines n) (buildFrom State.init ⟨[], []⟩ 0 (lines.take n))
      (lineStart lines n) (lines.getD n []) hpre hcorr hwf hnl
    simp only [lineStart, stateBefore, stepAll, Nat.zero_add] at hadv ⊢
    by_cases hjn : j < n
    · exact hadv.1 _ _ (buildFrom_covers_prefix lines n (by omega) j hjn hnb)
    · have hjeq : j = n := by omega
      subst hjeq
      have hle : lineEnd lines j = lineStart lines j + (lines.getD j []).length := lineEnd_eq lines j (by omega)
      rw [hle]
      exact hadv.2 hnb

theorem t2b_covered_proof : Covered build := by
  intro lines j hj hnb
  have hcov := buildFrom_covers_prefix lines lines.length (Nat.le_refl _) j hj hnb
  rw [List.take_length] at hcov
  have hpre : PreInv (lines.map List.length).sum (buildFrom State.init ⟨[], []⟩ 0 lines) := by
    have := buildFrom_pre line_shape lines State.init ⟨[], []⟩ 0 ⟨Fits.nil, fun _ h => by simp at h⟩
    simpa using this
  have hcorr : stackAbs (buildFrom State.init ⟨[], []⟩ 0 lines) = absOf (stateBefore lines lines.length) := by
    simpa [List.take_length] using prefix_corr lines lines.length
  have hgood := bldGoodStack_of_corr _ _ hcorr (stateBefore_wf_and_noLeaf lines lines.length).2
  exact closeAll_covers (lines.map List.length).sum (lineStart lines j) (lineEnd lines j) _ hpre hgood hcov

end StrataParse.Model

