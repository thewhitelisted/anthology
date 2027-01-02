import AnthologyWriteback.SetTasks

namespace AnthologyWriteback

open Anthology AnthologyAgenda
open AnthologyParse (Span)

inductive Lay (text : Bytes) (m : Meaning) : Splice → List Token → Nat → Splice → Prop where
  | insert (p : Nat) : Lay text m (insertAt m p) [] (p + 1) (insertAt m p)
  | whole (t : Token) : Lay text m ⟨t.span, tokenText m⟩ [t] t.span.start ⟨t.span, tokenText m⟩
  | date {t : Token} {k : Meaning} {d : Date} (ok : tokenOk text t = true)
      (read : meaning text t = some k) (same : sameKind m k = true) (date : dateOf m = some d) :
      Lay text m ⟨t.arg, formatDate d⟩ [t] t.span.start ⟨t.span, tokenText m⟩

theorem date_text {m : Meaning} {d : Date} (h : dateOf m = some d) :
    argOf m = formatDate d ∧ m ≠ .invalid := by
  cases m <;> cases h <;> exact ⟨rfl, by simp⟩

theorem name_length {text : Bytes} {t : Token} (ok : tokenOk text t = true) :
    (slice text t.name).length = t.name.stop - t.name.start := by
  have c := tokenOk_bounds ok
  have b := tokenOk_boundaries ok
  exact slice_length text (a := t.name.start) (b := t.name.stop) (by omega)

theorem date_same {text : Bytes} {m k : Meaning} {t : Token} {d : Date}
    (ok : tokenOk text t = true) (read : meaning text t = some k) (same : sameKind m k = true)
    (date : dateOf m = some d) : t.arg.stop - t.arg.start = 10 ∧
      (tokenText m).length = t.span.stop - t.span.start ∧ tokenAt t.span.start m = t ∧
      splice text [⟨t.arg, formatDate d⟩] = splice text [⟨t.span, tokenText m⟩] := by
  have b := tokenOk_boundaries ok
  have c := tokenOk_bounds ok
  obtain ⟨arg, valid⟩ := date_text date
  obtain ⟨name, ten⟩ := kind_name date read same (by omega)
  have len := token_length valid
  have names := name_length ok
  have dates := formatDate_len d
  rw [name] at names
  rw [arg, dates] at len
  refine ⟨ten, by omega, ?_, ?_⟩
  · unfold tokenAt
    rw [arg, dates]
    clear read same name
    cases t with
    | mk s n a =>
      cases s; cases n; cases a
      dsimp only at b c ten names
      simp only [Token.mk.injEq, Span.mk.injEq, true_and]
      omega
  · rw [one_splice, one_splice]
    have bytes := token_bytes ok
    rw [name] at bytes
    have at1 : text.take t.arg.start = text.take t.span.start ++ 64 :: nameOf m ++ [40] := by
      conv => lhs; rw [bytes]
      rw [show text.take t.span.start ++ (64 :: nameOf m ++ 40 :: slice text t.arg ++ [41]) ++
        text.drop t.span.stop = (text.take t.span.start ++ 64 :: nameOf m ++ [40]) ++
          (slice text t.arg ++ [41] ++ text.drop t.span.stop) by simp]
      exact List.take_left' (by simp; omega)
    have at2 : text.drop t.arg.stop = 41 :: text.drop t.span.stop := by
      have arglen := slice_length text (a := t.arg.start) (b := t.arg.stop) (by omega)
      conv => lhs; rw [bytes]
      rw [show text.take t.span.start ++ (64 :: nameOf m ++ 40 :: slice text t.arg ++ [41]) ++
        text.drop t.span.stop = (text.take t.span.start ++ 64 :: nameOf m ++ 40 :: slice text t.arg) ++
          (41 :: text.drop t.span.stop) by simp]
      exact List.drop_left' (by simp [arglen]; omega)
    dsimp only
    rw [at1, at2, token_text valid, arg]
    simp

theorem written_plain {m : Meaning} (valid : m ≠ .invalid) (at_ : Nat) :
    writtenToken at_ (tokenText m) = some (tokenAt at_ m) := by
  have len := token_length valid
  have name := (name_plain m).1
  have stop : ((nameOf m ++ 40 :: argOf m ++ [41]).takeWhile lowercase).length = (nameOf m).length := by
    rw [List.append_assoc, List.takeWhile_append_of_pos (fun b hb => List.all_eq_true.1 name b hb)]
    have : lowercase 40 = false := by decide
    simp [this]
  unfold writtenToken tokenAt
  rw [len]
  rw [token_text valid]
  simp only [List.cons_append, List.takeWhile_cons, List.dropWhile_cons, bne_self_eq_false,
    Bool.false_eq_true, ite_false, List.length_nil, List.drop_succ_cons, List.drop_zero, stop,
    List.contains_cons, beq_self_eq_true, Bool.true_or, ite_true, Nat.add_zero,
    Option.some.injEq, Token.mk.injEq, Span.mk.injEq, true_and]
  omega

theorem written_gap {m : Meaning} (valid : m ≠ .invalid) (at_ : Nat) :
    writtenToken at_ (32 :: tokenText m) = some (tokenAt (at_ + 1) m) := by
  rw [← written_plain valid (at_ + 1)]
  have gap : ((32 : UInt8) != 64) = true := by decide
  have gap' : ((64 : UInt8) == 32) = false := by decide
  unfold writtenToken
  simp only [List.takeWhile_cons, List.dropWhile_cons, gap, ite_true, List.length_cons,
    List.contains_cons, gap', Bool.false_or]
  split
  · simp only [Option.some.injEq, Token.mk.injEq, Span.mk.injEq]
    omega
  · rfl

theorem written_date (at_ : Nat) (d : Date) : writtenToken at_ (formatDate d) = none := by
  unfold writtenToken
  rw [ite_eq_right]
  intro h
  have mem := List.contains_iff_mem.1 h
  have plain := List.all_eq_true.1 (formatDate_plain d) 64 mem
  revert plain
  decide

variable {text : Bytes} {r : TaskSyntax} {x y hat hat' : Splice} {m m' : Meaning}
  {before mid after : List Token} {at_ at' : Nat}

theorem Lay.same_moves (h : Lay text m x mid at_ hat) (s : Span) : moved x s = moved hat s := by
  cases h with
  | insert _ | whole _ => rfl
  | @date t k d ok read same date =>
    obtain ⟨ten, len, _, _⟩ := date_same ok read same date
    have put := formatDate_len d
    have still : ∀ (x : Splice), x.put.length = x.span.stop - x.span.start → moved x s = s := by
      intro x h
      unfold moved
      rw [h]
      split
      · cases s; simp
      · rfl
    rw [still _ (by dsimp only; omega), still _ (by dsimp only; omega)]

theorem Lay.same_splice (h : Lay text m x mid at_ hat) : splice text [x] = splice text [hat] := by
  cases h with
  | insert _ | whole _ => rfl
  | date ok read same date => exact (date_same ok read same date).2.2.2

theorem Lay.inside (h : Lay text m x mid at_ hat) : hat.span.start ≤ x.span.start ∧
    x.span.stop ≤ hat.span.stop ∧ (x.span.start ≤ x.span.stop ∨ x = hat) := by
  cases h with
  | insert _ | whole _ => exact ⟨Nat.le_refl _, Nat.le_refl _, Or.inr rfl⟩
  | date ok _ _ _ =>
    have c := tokenOk_bounds ok
    have b := tokenOk_boundaries ok
    dsimp only
    omega

theorem Lay.length (h : Lay text m x mid at_ hat) :
    x.put.length + (hat.span.stop - hat.span.start) = hat.put.length + (x.span.stop - x.span.start) := by
  cases h with
  | insert _ | whole _ => rfl
  | @date t k d ok read same date =>
    obtain ⟨ten, len, _, _⟩ := date_same ok read same date
    have put := formatDate_len d
    dsimp only
    omega

theorem Lay.lands (h : Lay text m x mid at_ hat) (valid : m ≠ .invalid) :
    (mid = [tokenAt at_ m] ∧ hat.span.start = at_ ∧ (tokenAt at_ m).arg = x.span ∧
        (tokenAt at_ m).arg.stop < (tokenAt at_ m).span.stop ∧
        moved x = id ∧ ∀ q, writtenToken q x.put = none) ∨
      ((∀ t ∈ mid, t.span = x.span) ∧ x = hat ∧ (mid = [] → x.span.start = x.span.stop) ∧
        x.span.start ≤ at_ ∧
        ∀ q, writtenToken q x.put = some (tokenAt (q + (at_ - x.span.start)) m)) := by
  cases h with
  | insert p =>
    exact Or.inr ⟨by simp, rfl, fun _ => rfl, by simp [insertAt], fun q => by
      simpa [insertAt] using written_gap valid q⟩
  | whole t =>
    exact Or.inr ⟨by simp, rfl, by simp, Nat.le_refl _, fun q => by
      simpa using written_plain valid q⟩
  | @date t k d ok read same date =>
    obtain ⟨ten, len, tok, _⟩ := date_same ok read same date
    have c := tokenOk_bounds ok
    refine Or.inl ⟨by rw [tok], rfl, by rw [tok], by rw [tok]; omega, ?_, fun q => written_date q d⟩
    funext s
    have put := formatDate_len d
    unfold moved
    dsimp only
    rw [put, ten]
    split
    · cases s; simp
    · rfl

theorem place_between {u v : List Token} {n : Token} (proper : ∀ t ∈ v, t.span.start < t.span.stop)
    (order : (u ++ n :: v).Pairwise (fun a b => a.span.stop ≤ b.span.start))
    (new : n.span.start < n.span.stop) : placeToken (u ++ v) n = u ++ n :: v := by
  obtain ⟨_, tail, cross⟩ := List.pairwise_append.1 order
  have low : ∀ t ∈ u, decide (t.span.stop ≤ n.span.start) = true := fun t h =>
    decide_eq_true (cross t h n (by simp))
  have high : ∀ t ∈ v, decide (t.span.stop ≤ n.span.start) = false := fun t h => by
    have := (List.pairwise_cons.1 tail).1 t h
    have := proper t h
    exact decide_eq_false (by omega)
  unfold placeToken
  rw [List.filter_append, List.filter_append, List.filter_eq_self.2 low,
    List.filter_eq_nil_iff.2 (fun t h => by rw [high t h]; decide),
    List.filter_eq_nil_iff.2 (fun t h => by rw [low t h]; decide),
    List.filter_eq_self.2 (fun t h => by rw [high t h]; decide)]
  simp

theorem place_or_keep {u k v : List Token} {n : Token} {w : Option Token}
    (h : (k = [n] ∧ w = none) ∨ (k = [] ∧ w = some n))
    (proper : ∀ t ∈ v, t.span.start < t.span.stop) (new : n.span.start < n.span.stop)
    (order : (u ++ n :: v).Pairwise (fun a b => a.span.stop ≤ b.span.start)) :
    w.toList.foldl placeToken (u ++ (k ++ v)) = u ++ n :: v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact place_between proper order new

theorem ok_facts {text : Bytes} {r : TaskSyntax} (ok : taskOk text r = true) :
    (∀ t ∈ r.tokens, tokenOk text t = true ∧ t.span.start < t.span.stop) ∧
      r.tokens.Pairwise (fun a b => a.span.stop ≤ b.span.start) := by
  simp only [taskOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  refine ⟨fun t h => ?_, ok.1.2⟩
  have one := List.all_eq_true.1 ok.1.1.2 t h
  have c := tokenOk_bounds one
  have b := tokenOk_boundaries one
  exact ⟨one, by omega⟩

theorem all_apart {l : List Token} (order : l.Pairwise (fun a b => a.span.stop ≤ b.span.start))
    {a b : Token} (ha : a ∈ l) (hb : b ∈ l) :
    a = b ∨ a.span.stop ≤ b.span.start ∨ b.span.stop ≤ a.span.start := by
  induction order with
  | nil => cases ha
  | cons first _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (first b hb'))
    · exact Or.inr (Or.inr (first a ha'))
    · exact ih ha' hb'

def keptOf (x : Splice) (l : List Token) : List Token := l.filter (fun t => x.span != t.span)

theorem Lay.keeps (lay : Lay text m x mid at_ hat) (aim : Aim text r hat m before mid after at_) :
    keptOf x before = before ∧ keptOf x after = after ∧
      ∀ q, (keptOf x mid = [tokenAt at_ m] ∧ hat.span.start = at_ ∧ moved hat = id ∧
          writtenToken q x.put = none) ∨
        (keptOf x mid = [] ∧
          writtenToken q x.put = some (tokenAt (q + (at_ - x.span.start)) m) ∧ x = hat ∧
          x.span.start ≤ at_) := by
  have valid := in_range_valid aim.range
  have facts := (ok_facts aim.ok).1
  have inside := lay.inside
  have order := aim.edges.order
  have keep : ∀ l : List Token, (∀ t ∈ l, x.span ≠ t.span) → keptOf x l = l := by
    intro l h
    exact List.filter_eq_self.2 (fun t ht => bne_iff_ne.2 (h t ht))
  have off : ∀ t ∈ r.tokens, t.span.stop ≤ hat.span.start ∨ hat.span.stop ≤ t.span.start →
      x.span ≠ t.span := by
    intro t ht apart eq
    have proper := (facts t ht).2
    rw [← eq] at proper apart
    omega
  have moves : moved x = moved hat := funext lay.same_moves
  refine ⟨keep _ (fun t ht => off t (by rw [aim.tokens]; simp [ht]) (Or.inl (aim.left t ht))),
    keep _ (fun t ht => off t (by rw [aim.tokens]; simp [ht]) (Or.inr (aim.right t ht))), fun q => ?_⟩
  rcases lay.lands valid with ⟨only, start, arg, short, still, none_⟩ | ⟨all, eq, _, low, some_⟩
  · refine Or.inl ⟨?_, start, by rw [← moves, still], none_ q⟩
    rw [only]
    refine keep _ (fun t ht => ?_)
    rw [List.mem_singleton] at ht
    subst ht
    rw [← arg]
    intro same
    rw [same] at short
    omega
  · refine Or.inr ⟨List.filter_eq_nil_iff.2 (fun t ht => ?_), some_ q, eq, low⟩
    rw [all t ht]
    simp

theorem set_one (lay : Lay text m x mid at_ hat) (aim : Aim text r hat m before mid after at_) :
    setSyntax r [x] = stepped r hat m before after at_ := by
  have e := aim.edges
  have next := ok_facts aim.next_ok
  obtain ⟨k1, k2, k3⟩ := lay.keeps aim
  have moves : ∀ s, shiftSpan [x] s = moved hat s := fun s => by rw [shift_one, lay.same_moves]
  have low := e.low
  have order := e.order
  have box := e.box
  have left : before.map (movedToken hat) = before :=
    (List.map_congr_left (fun t ht => (aim.left_same ht).1)).trans (List.map_id _)
  have kept : r.tokens.filter (fun t => [x].all (fun e => e.span != t.span)) =
      before ++ (keptOf x mid ++ after) := by
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    show keptOf x r.tokens = _
    rw [aim.tokens]
    unfold keptOf at k1 k2 ⊢
    rw [List.filter_append, List.filter_append, k1, k2, List.append_assoc]
  have token_moves : shiftToken [x] = movedToken hat := by
    funext t
    simp only [shiftToken, movedToken, moves]
  have placed : ((landings 0 0 [x]).filterMap (fun p => writtenToken p.1 p.2)).foldl placeToken
      ((before ++ (keptOf x mid ++ after)).map (shiftToken [x])) =
      before ++ tokenAt at_ m :: after.map (movedToken hat) := by
    rw [token_moves, List.map_append, List.map_append, left]
    have proper : ∀ t ∈ after.map (movedToken hat), t.span.start < t.span.stop := fun t ht =>
      (next.1 t (List.mem_append_right _ (List.mem_cons_of_mem _ ht))).2
    have new := (next.1 (tokenAt at_ m) (by simp [stepped])).2
    have landed : (landings 0 0 [x]).filterMap (fun p => writtenToken p.1 p.2) =
        (writtenToken x.span.start x.put).toList := by
      simp only [landings, Nat.add_zero, Nat.sub_zero, List.filterMap_cons, List.filterMap_nil]
      cases writtenToken x.span.start x.put <;> rfl
    rw [landed]
    refine place_or_keep ?_ proper new next.2
    rcases k3 x.span.start with ⟨a, _, still, c⟩ | ⟨a, b, _, low⟩
    · refine Or.inl ⟨?_, c⟩
      rw [a]
      simp [movedToken, still]
    · refine Or.inr ⟨by rw [a]; rfl, ?_⟩
      rw [b, show x.span.start + (at_ - x.span.start) = at_ by omega]
  unfold setSyntax
  rw [kept]
  unfold stepped shiftTask
  simp only [placed, moves]
  rw [show moved hat r.checkbox = r.checkbox by unfold moved; rw [ite_eq_right (by omega)]]

end AnthologyWriteback
