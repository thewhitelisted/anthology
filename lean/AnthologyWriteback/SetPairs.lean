import AnthologyWriteback.SetEdits

namespace AnthologyWriteback

open Anthology AnthologyAgenda
open AnthologyParse (Span)

theorem two_splices {text : Bytes} {x y : Splice} (hx : x.span.start ≤ x.span.stop)
    (hy : y.span.start ≤ y.span.stop) (order : x.span.stop ≤ y.span.start)
    (fits : y.span.stop ≤ text.length) :
    splice text [x, y] = splice (splice text [y]) [x] := by
  have both : splice text [x, y] = text.take x.span.start ++ x.put ++
      (slice text ⟨x.span.stop, y.span.start⟩ ++ y.put ++ text.drop y.span.stop) := by
    simp [splice, spliceFrom, slice]
  rw [both, one_splice (text := splice text [y]), one_splice]
  rw [List.append_assoc (text.take y.span.start), List.take_append_of_le_length (by simp; omega),
    List.drop_append_of_le_length (by simp; omega), List.take_take,
    show min x.span.start y.span.start = x.span.start by omega, List.drop_take]
  simp [slice]

variable {text : Bytes} {r : TaskSyntax} {x y xh yh : Splice} {mx my : Meaning}
  {a midx rest l midy c : List Token} {atx aty : Nat}

theorem mid_span {m : Meaning} {x : Splice} {mid : List Token} {at_ : Nat}
    (h : Spot text r m x mid at_) : ∀ t ∈ mid, t.span = x.span := by
  cases h with
  | insert _ _ _ => simp
  | replace _ _ _ => simp

theorem second_split (ax : Aim text r xh mx a midx rest atx) (ay : Aim text r yh my l midy c aty)
    (le : xh.span.stop ≤ yh.span.start) :
    ∃ b, l = a ++ midx ++ b ∧ rest = b ++ midy ++ c := by
  have facts := (ok_facts ax.ok).1
  have ox := ax.edges.order
  have oy := ay.edges.order
  have yes : ∀ {l : List Token}, (∀ t ∈ l, t.span.stop ≤ yh.span.start) →
      l.filter (fun t => decide (t.span.stop ≤ yh.span.start)) = l := fun h =>
    List.filter_eq_self.2 (fun t ht => decide_eq_true (h t ht))
  have no : ∀ {l : List Token}, (∀ t ∈ l, t ∈ r.tokens ∧ yh.span.start ≤ t.span.start) →
      l.filter (fun t => decide (t.span.stop ≤ yh.span.start)) = [] := fun h =>
    List.filter_eq_nil_iff.2 (fun t ht => by
      have := (facts t (h t ht).1).2
      have := (h t ht).2
      simp only [decide_eq_true_eq]
      omega)
  have one : r.tokens.filter (fun t => decide (t.span.stop ≤ yh.span.start)) = l := by
    conv => lhs; rw [ay.tokens]
    rw [List.filter_append, List.filter_append, yes ay.left,
      no (fun t h => ⟨by rw [ay.tokens]; simp [h], by rw [mid_span ay.spot t h]; exact Nat.le_refl _⟩),
      no (fun t h => ⟨by rw [ay.tokens]; simp [h], Nat.le_trans oy (ay.right t h)⟩)]
    simp
  have two : r.tokens.filter (fun t => decide (t.span.stop ≤ yh.span.start)) =
      a ++ midx ++ rest.filter (fun t => decide (t.span.stop ≤ yh.span.start)) := by
    conv => lhs; rw [ax.tokens]
    rw [List.filter_append, List.filter_append,
      yes (fun t h => by have := ax.left t h; omega),
      yes (fun t h => by rw [mid_span ax.spot t h]; exact le)]
  refine ⟨_, one.symm.trans two, ?_⟩
  have whole := ax.tokens.symm.trans ay.tokens
  rw [one.symm.trans two, List.append_assoc (a ++ midx ++ _), List.append_assoc (a ++ midx)] at whole
  rw [List.append_assoc]
  exact List.append_cancel_left whole

theorem second_aim {b : List Token} (ax : Aim text r xh mx a midx rest atx)
    (ay : Aim text r yh my l midy c aty) (le : xh.span.stop ≤ yh.span.start)
    (hl : l = a ++ midx ++ b) (hr : rest = b ++ midy ++ c) :
    Aim (splice text [yh]) (stepped r yh my l c aty) xh mx a midx
      (b ++ tokenAt aty my :: c.map (movedToken yh)) atx := by
  have ex := ax.edges
  have ey := ay.edges
  have ox := ex.order
  have oy := ey.order
  have hy := ey.high
  have fits := ey.fits
  have from_ := ey.from_
  have put := ey.put
  refine ⟨ay.next_ok, ax.range, ?_, ?_, ax.left, ?_, ?_⟩
  · have spot := ax.spot
    have mem : ∀ t ∈ midx, t ∈ l := fun t h => by rw [hl]; simp [h]
    cases spot with
    | insert low high edge =>
      refine .insert low ?_ (edge.imp id (fun h => ay.blank_stays le h))
      rw [ay.next_line.1]
      simp only [insertAt] at le
      omega
    | @replace t k on read same =>
      have left := ay.left_same (mem t (by simp))
      exact .replace (left.2.2.2.trans on) (left.2.2.1.trans read) same
  · show l ++ tokenAt aty my :: c.map (movedToken yh) = _
    rw [hl]
    simp
  · intro t ht
    rcases List.mem_append.1 ht with h | h
    · exact ax.right t (by rw [hr]; simp [h])
    · rcases List.mem_cons.1 h with rfl | h
      · show _ ≤ aty
        omega
      · obtain ⟨t', h', rfl⟩ := List.mem_map.1 h
        have := ay.right t' h'
        rw [(ay.right_same h').2.2.2]
        dsimp only
        omega
  · intro p hp
    obtain ⟨p, h, rfl⟩ := List.mem_map.1 hp
    obtain ⟨proper, inside, apartx⟩ := ax.prios p h
    obtain ⟨_, _, aparty⟩ := ay.prios p h
    have len : (splice text [yh]).length = text.length + yh.put.length -
        (yh.span.stop - yh.span.start) := by
      rw [one_splice]
      simp
      omega
    rw [len]
    unfold Apart at apartx aparty ⊢
    unfold moved
    dsimp only
    split
    · dsimp only
      omega
    · omega

theorem Lay.carry {m : Meaning} {x hat : Splice} {mid : List Token} {at_ : Nat} {next : Bytes}
    (lay : Lay text m x mid at_ hat)
    (same : ∀ t ∈ mid, tokenOk next t = true ∧ meaning next t = meaning text t) :
    Lay next m x mid at_ hat := by
  cases lay with
  | insert p => exact .insert p
  | whole t => exact .whole t
  | @date t k d ok read kind date =>
    have now := same t (by simp)
    exact .date now.1 (now.2.trans read) kind date

theorem moved_token_at {x : Splice} {at_ : Nat} (m : Meaning) (hx : x.span.start ≤ x.span.stop)
    (h : x.span.stop ≤ at_) : movedToken x (tokenAt at_ m) =
      tokenAt (at_ + x.put.length - (x.span.stop - x.span.start)) m := by
  unfold movedToken moved tokenAt
  dsimp only
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  simp only [Token.mk.injEq, Span.mk.injEq, true_and]
  omega

theorem set_two {b : List Token} (lx : Lay text mx x midx atx xh) (ly : Lay text my y midy aty yh)
    (ax : Aim text r xh mx a midx rest atx) (ay : Aim text r yh my l midy c aty)
    (le : xh.span.stop ≤ yh.span.start) (hl : l = a ++ midx ++ b) (hr : rest = b ++ midy ++ c) :
    splice text [x, y] = splice (splice text [yh]) [xh] ∧
      setSyntax r [x, y] = stepped (stepped r yh my l c aty) xh mx a
        (b ++ tokenAt aty my :: c.map (movedToken yh)) atx := by
  have second := second_aim ax ay le hl hr
  have next := ok_facts second.next_ok
  have ex := ax.edges
  have ey := ay.edges
  have ox := ex.order
  have oy := ey.order
  have hy := ey.high
  have fits := ey.fits
  have boxx := ex.box
  have lowx := ex.low
  have froms := ey.from_
  have ix := lx.inside
  have iy := ly.inside
  have px : x.span.start ≤ x.span.stop := ix.2.2.elim id (fun h => by rw [h]; exact ox)
  have py : y.span.start ≤ y.span.stop := iy.2.2.elim id (fun h => by rw [h]; exact oy)
  have inl : ∀ t ∈ midx, t ∈ l := fun t h => by rw [hl]; simp [h]
  have bl : ∀ t ∈ b, t ∈ l := fun t h => by rw [hl]; simp [h]
  have al : ∀ t ∈ a, t ∈ l := fun t h => by rw [hl]; simp [h]
  constructor
  · rw [two_splices px py (by omega) (by omega), ly.same_splice]
    exact (lx.carry (fun t h => ⟨(ay.left_same (inl t h)).2.1, (ay.left_same (inl t h)).2.2.1⟩)).same_splice
  · obtain ⟨x1, x2, x3⟩ := lx.keeps ax
    obtain ⟨y1, y2, y3⟩ := ly.keeps ay
    have moves : ∀ s : Span, s.start ≤ s.stop → shiftSpan [x, y] s = moved xh (moved yh s) :=
      fun s h => by rw [shift_two s px py (by omega) h, lx.same_moves, ly.same_moves]
    have token_moves : ∀ t ∈ r.tokens, shiftToken [x, y] t = movedToken xh (movedToken yh t) := by
      intro t ht
      have one := ((ok_facts ax.ok).1 t ht).1
      have b := tokenOk_boundaries one
      have c := tokenOk_bounds one
      simp only [shiftToken, movedToken, moves t.span (by omega), moves t.name (by omega),
        moves t.arg (by omega)]
    have keepx := List.filter_eq_self.1 x2
    have keepy := List.filter_eq_self.1 y1
    have keepa := List.filter_eq_self.1 x1
    have keepc := List.filter_eq_self.1 y2
    have kept : r.tokens.filter (fun t => [x, y].all (fun e => e.span != t.span)) =
        a ++ (keptOf x midx ++ (b ++ (keptOf y midy ++ c))) := by
      have whole : r.tokens = a ++ (midx ++ (b ++ (midy ++ c))) := by
        rw [ax.tokens, hr]; simp
      rw [whole]
      simp only [List.filter_append, List.all_cons, List.all_nil, Bool.and_true]
      congr 1
      · exact List.filter_eq_self.2 (fun t h => by rw [keepa t h, keepy t (al t h)]; rfl)
      congr 1
      · exact List.filter_congr (fun t h => by rw [keepy t (inl t h), Bool.and_true])
      congr 1
      · exact List.filter_eq_self.2 (fun t h => by
          rw [keepx t (by rw [hr]; simp [h]), keepy t (bl t h)]; rfl)
      congr 1
      · exact List.filter_congr (fun t h => by
          rw [keepx t (by rw [hr]; simp [h]), Bool.true_and])
      · exact List.filter_eq_self.2 (fun t h => by
          rw [keepx t (by rw [hr]; simp [h]), keepc t h]; rfl)
    have inx : ∀ t ∈ midx, t ∈ r.tokens := fun t h => by rw [ax.tokens]; simp [h]
    have iny : ∀ t ∈ midy, t ∈ r.tokens := fun t h => by rw [ay.tokens]; simp [h]
    have sa : a.map (shiftToken [x, y]) = a :=
      (List.map_congr_left (fun t h => by
        rw [token_moves t (by rw [ax.tokens]; simp [h]), (ay.left_same (al t h)).1,
          (ax.left_same h).1]; rfl)).trans (List.map_id _)
    have sb : b.map (shiftToken [x, y]) = b.map (movedToken xh) :=
      List.map_congr_left (fun t h => by
        rw [token_moves t (by rw [ax.tokens, hr]; simp [h]), (ay.left_same (bl t h)).1])
    have sc : c.map (shiftToken [x, y]) = (c.map (movedToken yh)).map (movedToken xh) := by
      rw [List.map_map]
      exact List.map_congr_left (fun t h => token_moves t (by rw [ay.tokens]; simp [h]))
    have landed : (landings 0 0 [x, y]).filterMap (fun p => writtenToken p.1 p.2) =
        (writtenToken x.span.start x.put).toList ++
          (writtenToken (y.span.start + x.put.length - (x.span.stop - x.span.start)) y.put).toList := by
      simp only [landings, Nat.add_zero, Nat.sub_zero, Nat.zero_add, List.filterMap_cons,
        List.filterMap_nil]
      cases writtenToken x.span.start x.put <;>
        cases writtenToken (y.span.start + x.put.length - (x.span.stop - x.span.start)) y.put <;> rfl
    have cx : ((keptOf x midx).map (shiftToken [x, y]) = [tokenAt atx mx] ∧
          writtenToken x.span.start x.put = none) ∨
        ((keptOf x midx).map (shiftToken [x, y]) = [] ∧
          writtenToken x.span.start x.put = some (tokenAt atx mx)) := by
      rcases x3 x.span.start with ⟨one, _, still, none_⟩ | ⟨none_, some_, _, low⟩
      · refine Or.inl ⟨?_, none_⟩
        have mem : tokenAt atx mx ∈ midx := (List.mem_filter.1 (show tokenAt atx mx ∈ keptOf x midx by
          rw [one]; simp)).1
        rw [one, List.map_singleton, token_moves _ (inx _ mem), (ay.left_same (inl _ mem)).1]
        simp [movedToken, still]
      · refine Or.inr ⟨by rw [none_]; rfl, ?_⟩
        rw [some_, show x.span.start + (atx - x.span.start) = atx by omega]
    have lens := lx.length
    have cy : ((keptOf y midy).map (shiftToken [x, y]) = [movedToken xh (tokenAt aty my)] ∧
          writtenToken (y.span.start + x.put.length - (x.span.stop - x.span.start)) y.put = none) ∨
        ((keptOf y midy).map (shiftToken [x, y]) = [] ∧
          writtenToken (y.span.start + x.put.length - (x.span.stop - x.span.start)) y.put =
            some (movedToken xh (tokenAt aty my))) := by
      rcases y3 (y.span.start + x.put.length - (x.span.stop - x.span.start)) with
        ⟨one, _, still, none_⟩ | ⟨none_, some_, _, low⟩
      · refine Or.inl ⟨?_, none_⟩
        have mem : tokenAt aty my ∈ midy := (List.mem_filter.1 (show tokenAt aty my ∈ keptOf y midy by
          rw [one]; simp)).1
        rw [one, List.map_singleton, token_moves _ (iny _ mem)]
        congr 2
        simp [movedToken, still]
      · refine Or.inr ⟨by rw [none_]; rfl, ?_⟩
        rw [some_, moved_token_at my ox (by omega)]
        congr 2
        omega
    have tokens : ((landings 0 0 [x, y]).filterMap (fun p => writtenToken p.1 p.2)).foldl placeToken
        ((a ++ (keptOf x midx ++ (b ++ (keptOf y midy ++ c)))).map (shiftToken [x, y])) =
        a ++ tokenAt atx mx :: (b ++ tokenAt aty my :: c.map (movedToken yh)).map (movedToken xh) := by
      have goal_ : (stepped (stepped r yh my l c aty) xh mx a
          (b ++ tokenAt aty my :: c.map (movedToken yh)) atx).tokens =
          a ++ tokenAt atx mx :: (b.map (movedToken xh) ++ movedToken xh (tokenAt aty my) ::
            (c.map (movedToken yh)).map (movedToken xh)) := by
        show a ++ tokenAt atx mx :: (b ++ tokenAt aty my :: c.map (movedToken yh)).map (movedToken xh) = _
        rw [List.map_append, List.map_cons]
      rw [goal_] at next
      obtain ⟨facts, order⟩ := next
      have smaller : (b.map (movedToken xh) ++ ((keptOf y midy).map (shiftToken [x, y]) ++
          (c.map (movedToken yh)).map (movedToken xh))).Sublist
          (b.map (movedToken xh) ++ movedToken xh (tokenAt aty my) ::
            (c.map (movedToken yh)).map (movedToken xh)) := by
        refine List.Sublist.append (List.Sublist.refl _) ?_
        rcases cy with ⟨one, _⟩ | ⟨none_, _⟩
        · rw [one]; exact List.Sublist.refl _
        · rw [none_]; exact List.sublist_cons_self _ _
      rw [landed, List.foldl_append, List.map_append, List.map_append, List.map_append,
        List.map_append, sa, sb, sc]
      rw [place_or_keep cx
        (fun t ht => (facts t (List.mem_append_right _ (List.mem_cons_of_mem _ (smaller.subset ht)))).2)
        (facts _ (by simp)).2
        (order.sublist (List.Sublist.append (List.Sublist.refl _) (smaller.cons_cons _)))]
      rw [show a ++ tokenAt atx mx :: (b.map (movedToken xh) ++ ((keptOf y midy).map (shiftToken [x, y]) ++
          (c.map (movedToken yh)).map (movedToken xh))) =
        (a ++ tokenAt atx mx :: b.map (movedToken xh)) ++ ((keptOf y midy).map (shiftToken [x, y]) ++
          (c.map (movedToken yh)).map (movedToken xh)) by simp]
      have late : ∀ t ∈ (c.map (movedToken yh)).map (movedToken xh), t.span.start < t.span.stop :=
        fun t ht => (facts t (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_cons_of_mem _ ht))))).2
      rw [place_or_keep cy late (facts _ (by simp)).2 (by simpa using order)]
      simp
    unfold setSyntax
    rw [kept]
    unfold shiftTask
    dsimp only
    rw [tokens]
    unfold stepped
    dsimp only
    rw [moves r.checkbox (by omega)]
    have still : ∀ z : Splice, r.checkbox.start < z.span.stop → moved z r.checkbox = r.checkbox := by
      intro z h; unfold moved; rw [ite_eq_right (by omega)]
    rw [still yh (by omega), still xh (by omega), List.map_map]
    congr 1
    exact List.map_congr_left (fun p hp => by
      simp only [Function.comp_apply, moves p.1 (ax.prios p hp).1])

end AnthologyWriteback
