import AnthologyWriteback.CompositionProofs

namespace AnthologyWriteback

open Anthology AnthologyAgenda
open AnthologyParse (Span)

def ValidStored (s : Stored) : Prop :=
  s.seen.lines = linesOf (bodyOf s.seen.file) ∧
  IsLineAt (bodyOf s.seen.file) s.offset s.line

def StoredFor (parse : Parser) (h : History) (hq : Asked) (os : Option Stored) : Prop :=
  match os with
  | none => ∀ now, h.whereIs parse hq now = none
  | some s =>
    ValidStored s ∧
    ∀ now, h.whereIs parse hq now =
      acrossOutsideEdits s.seen.file (lineNumber s.seen.file s.offset) now

theorem linesOf_length (l : Bytes) : (linesOf l).length = l.countP isEol + 1 := by
  induction l with
  | nil => simp [linesOf]
  | cons c cs ih =>
    have hne := linesOf_ne_nil cs
    change (if isEol c then [] :: linesOf cs else (c :: (linesOf cs).headD []) :: (linesOf cs).drop 1).length = _
    cases hc : isEol c with
    | true => simp [hc, ih]
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_drop,
        List.countP_cons]
      have hpos : 0 < (linesOf cs).length := by
        cases h : linesOf cs with
        | nil => exact absurd h hne
        | cons _ _ => simp
      omega

theorem linesOf_getElem?_lineNumber {text line : Bytes} {off : Nat}
    (h : IsLineAt text off line) :
    (linesOf text)[(text.take off).countP isEol]? = some line := by
  obtain ⟨hle, hsplit, hclean, hafter, hbefore⟩ := h
  have hmid : linesOf (line ++ text.drop (off + line.length)) =
      line :: (linesOf (line ++ text.drop (off + line.length))).drop 1 := by
    cases hd : text.drop (off + line.length) with
    | nil =>
      rw [List.append_nil, linesOf_no_eol hclean]
      rfl
    | cons c cs =>
      rw [hd] at hafter
      simp only [List.head?_cons, Option.all_some] at hafter
      rw [linesOf_append_eol line cs hafter, linesOf_no_eol hclean]
      rfl
  rcases hbefore with h0 | hlast
  · subst h0
    simp only [List.take_zero, List.nil_append, List.countP_nil] at hsplit ⊢
    rw [hsplit, hmid]
    rfl
  · have hoff_pos : 0 < off := by
      cases off with
      | zero => simp at hlast
      | succ _ => omega
    have hlt : off - 1 < text.length := by omega
    have htk_eq : text.take off = text.take (off - 1) ++ [text[off - 1]] := by
      have h1 : off = (off - 1) + 1 := by omega
      conv => lhs; rw [h1]
      rw [List.take_add_one, List.getElem?_eq_getElem hlt]
      simp
    have hc : isEol text[off - 1] = true := by
      rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left hle,
        List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlt] at hlast
      simpa using hlast
    have hcnt : (text.take off).countP isEol = (text.take (off - 1)).countP isEol + 1 := by
      rw [htk_eq, List.countP_append]
      simp [hc]
    have htext_eq : text = text.take (off - 1) ++ text[off - 1] :: (line ++ text.drop (off + line.length)) := by
      conv => lhs; rw [hsplit, htk_eq]
      rw [List.append_assoc, List.append_assoc]
      rfl
    rw [hcnt]
    conv => lhs; arg 1; arg 1; rw [htext_eq]
    rw [linesOf_append_eol (text.take (off - 1)) _ hc,
      show (text.take (off - 1)).countP isEol + 1 = (linesOf (text.take (off - 1))).length from
        (linesOf_length _).symm,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, hmid]
    rfl

theorem countP_take_lt_of_isLineAt {text la lb : Bytes} {a b : Nat}
    (_ha : IsLineAt text a la) (hb : IsLineAt text b lb) (hlt : a < b) :
    (text.take a).countP isEol < (text.take b).countP isEol := by
  obtain ⟨hleb, _, _, _, hbef⟩ := hb
  rcases hbef with h0 | hlast
  · omega
  · have hgt : a ≤ b - 1 := by omega
    have hltb : b - 1 < text.length := by omega
    have h1 : text.take b = text.take (b - 1) ++ [text[b - 1]] := by
      have hbe : b = (b - 1) + 1 := by omega
      conv => lhs; rw [hbe]
      rw [List.take_add_one, List.getElem?_eq_getElem hltb]
      simp
    have h2 : text.take (b - 1) = text.take a ++ (text.drop a).take (b - 1 - a) := by
      rw [← List.take_append_drop a (text.take (b - 1)), List.take_take, Nat.min_eq_left hgt,
        List.drop_take]
    have htake_eq : text.take b = text.take a ++ (text.drop a).take (b - 1 - a) ++ [text[b - 1]] := by
      rw [h1, h2]
    have hc : isEol text[b - 1] = true := by
      rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left hleb,
        List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hltb] at hlast
      simpa using hlast
    rw [htake_eq, List.countP_append, List.countP_append]
    simp [hc]
    omega

theorem lineNumber_inj_of_isLineAt {file : Bytes} {la lb : Bytes} {a b : Nat}
    (ha : IsLineAt (bodyOf file) a la) (hb : IsLineAt (bodyOf file) b lb) :
    lineNumber file a = lineNumber file b ↔ a = b := by
  constructor
  · intro heq
    rcases Nat.lt_trichotomy a b with hlt | rfl | hgt
    · have := countP_take_lt_of_isLineAt ha hb hlt
      unfold lineNumber at heq; omega
    · rfl
    · have := countP_take_lt_of_isLineAt hb ha hgt
      unfold lineNumber at heq; omega
  · intro heq; rw [heq]

theorem findIdx?_eq_idxOf?_of_pred {α : Type} [BEq α] [LawfulBEq α] (l : List α) (a : α)
    (p : α → Bool) (hp : ∀ x, p x = (a == x)) :
    l.findIdx? p = l.idxOf? a := by
  have h1 : l.findIdx? p = l.findIdx? (fun x => a == x) := by
    congr 1; funext x; exact hp x
  rw [h1]
  unfold List.idxOf?
  congr 1; funext x
  exact BEq.comm

theorem findIdx?_eq_none_of_all_false {α : Type} (l : List α) (p : α → Bool)
    (h : ∀ x ∈ l, p x = false) : l.findIdx? p = none := by
  rw [List.findIdx?_eq_none_iff]
  intro x hx
  simp [h x hx]

theorem lineNow_eq_acrossOutsideEdits {s : Stored} (hv : ValidStored s) (now : Bytes) :
    lineNow now s = acrossOutsideEdits s.seen.file (lineNumber s.seen.file s.offset) now := by
  obtain ⟨hlines, his⟩ := hv
  have hget : (linesOf (bodyOf s.seen.file))[lineNumber s.seen.file s.offset]? = some s.line :=
    linesOf_getElem?_lineNumber his
  unfold lineNow acrossOutsideEdits
  by_cases heq : now = s.seen.file
  · simp [heq]
  · simp only [heq, ↓reduceIte, hlines, hget]
    by_cases h1 : (linesOf (bodyOf s.seen.file)).count s.line = 1 ∧ copies (bodyOf now) s.line = 1
    · rw [ite_eq_left h1]
      symm
      refine findIdx?_eq_idxOf?_of_pred (linesOf (bodyOf now)) s.line _ (fun x => ?_)
      cases hxeq : (s.line == x) with
      | false => simp [hxeq]
      | true =>
        have hx : x = s.line := (beq_iff_eq.1 hxeq).symm
        subst hx
        unfold copies at h1
        simp [copies, h1.1, h1.2]
    · rw [ite_eq_right h1]
      symm
      refine findIdx?_eq_none_of_all_false (linesOf (bodyOf now)) _ (fun x _ => ?_)
      cases hxeq : (s.line == x) with
      | false => simp [hxeq]
      | true =>
        have hx : x = s.line := (beq_iff_eq.1 hxeq).symm
        subst hx
        simp only [beq_self_eq_true, Bool.true_and, copies]
        cases hc1 : ((linesOf (bodyOf s.seen.file)).count s.line == 1) with
        | false => simp
        | true =>
          cases hc2 : ((linesOf (bodyOf now)).count s.line == 1) with
          | false => simp
          | true =>
            exfalso; exact h1 ⟨beq_iff_eq.1 hc1, beq_iff_eq.1 hc2⟩

theorem idxOf?_getElem? {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α} {m : Nat}
    (hidx : l.idxOf? a = some m) : l[m]? = some a := by
  have hlt : m < l.length := by
    have := List.findIdx?_eq_some_iff_getElem.1 hidx
    exact this.1
  have heq : (l[m] == a) = true := by
    have := (List.findIdx?_eq_some_iff_getElem.1 hidx).2.1
    exact this
  rw [List.getElem?_eq_getElem hlt, beq_iff_eq.1 heq]

theorem idxOf?_getElem?_unique {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α} {m i : Nat}
    (hc : l.count a = 1) (hidx : l.idxOf? a = some m) (hget : l[i]? = some a) : i = m := by
  have hget_m : l[m]? = some a := idxOf?_getElem? hidx
  have hlt_i : i < l.length := (List.getElem?_eq_some_iff.1 hget).1
  have hlt_m : m < l.length := (List.getElem?_eq_some_iff.1 hget_m).1
  have hi_eq : l[i] = a := Option.some.inj (by rw [← List.getElem?_eq_getElem hlt_i, hget])
  have hm_eq : l[m] = a := Option.some.inj (by rw [← List.getElem?_eq_getElem hlt_m, hget_m])
  by_cases him : i = m
  · exact him
  · exfalso
    have hge2 : 2 ≤ l.count a := by
      have haux : ∀ (xs : List α) (j k : Nat) (hj : j < xs.length) (hk : k < xs.length),
          j ≠ k → xs[j] = a → xs[k] = a → 2 ≤ xs.count a := by
        intro xs
        induction xs with
        | nil => intro j _ hj; simp at hj
        | cons x rest ih =>
          intro j k hj hk hjk hxj hxk
          cases j with
          | zero =>
            cases k with
            | zero => exact absurd rfl hjk
            | succ k' =>
              simp only [List.getElem_cons_zero] at hxj
              simp only [List.getElem_cons_succ] at hxk
              subst hxj
              have hmem : x ∈ rest := hxk ▸ List.getElem_mem (show k' < rest.length by simpa using hk)
              have hpos : 0 < rest.count x := List.count_pos_iff.2 hmem
              rw [List.count_cons, beq_self_eq_true]
              simp only [↓reduceIte]
              omega
          | succ j' =>
            cases k with
            | zero =>
              simp only [List.getElem_cons_zero] at hxk
              simp only [List.getElem_cons_succ] at hxj
              subst hxk
              have hmem : x ∈ rest := hxj ▸ List.getElem_mem (show j' < rest.length by simpa using hj)
              have hpos : 0 < rest.count x := List.count_pos_iff.2 hmem
              rw [List.count_cons, beq_self_eq_true]
              simp only [↓reduceIte]
              omega
            | succ k' =>
              have h2 := ih j' k' (by simpa using hj) (by simpa using hk) (by omega)
                (by simpa using hxj) (by simpa using hxk)
              rw [List.count_cons]
              split <;> omega
      exact haux l i m hlt_i hlt_m him hi_eq hm_eq
    omega

theorem locate_eq_found_iff_tasksOnLine {parse : Parser} {path : Nat} {now : Bytes} {s : Stored}
    {e : Entry} (hv : ValidStored s) :
    locate now (entriesOf parse path (bodyOf now)) s = .found e ↔
      (acrossOutsideEdits s.seen.file (lineNumber s.seen.file s.offset) now).map
        (tasksOnLine parse path now) = some [e] := by
  rw [← lineNow_eq_acrossOutsideEdits hv now]
  obtain ⟨hlines, his⟩ := hv
  unfold locate lineNow tasksOnLine
  by_cases heq : now = s.seen.file
  · subst heq
    simp only [↓reduceIte, Option.map_some, Option.some.injEq]
    have hfilt : ((entriesOf parse path (bodyOf s.seen.file)).filter (fun o => o.line == s.line)).filter
        (fun o => o.offset == s.offset) =
        (entriesOf parse path (bodyOf s.seen.file)).filter
          (fun o => lineNumber s.seen.file o.offset == lineNumber s.seen.file s.offset) := by
      rw [List.filter_filter]
      refine List.filter_congr (fun o ho => ?_)
      have ho_line := entry_line ho
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq]
      rw [lineNumber_inj_of_isLineAt ho_line his]
      constructor
      · exact fun h => h.1
      · intro hoff
        refine ⟨hoff, ?_⟩
        rw [← hoff] at his
        exact ((isLineAt_is_lineAt ho_line).2.symm.trans (isLineAt_is_lineAt his).2)
    rw [hfilt]
    cases h : (entriesOf parse path (bodyOf s.seen.file)).filter
        (fun o => lineNumber s.seen.file o.offset == lineNumber s.seen.file s.offset) with
    | nil => simp [toLocated]
    | cons x xs =>
      cases xs with
      | nil => simp [toLocated]
      | cons y ys => simp [toLocated]
  · simp only [heq, ↓reduceIte, hlines]
    by_cases h1 : (linesOf (bodyOf s.seen.file)).count s.line = 1 ∧ copies (bodyOf now) s.line = 1
    · rw [ite_eq_left h1]
      have hmem : s.line ∈ linesOf (bodyOf now) := List.count_pos_iff.1 (by unfold copies at h1; omega)
      obtain ⟨m, hm⟩ : ∃ m, (linesOf (bodyOf now)).idxOf? s.line = some m :=
        Option.isSome_iff_exists.1 (by
          cases hi : (linesOf (bodyOf now)).idxOf? s.line with
          | none =>
            have := List.idxOf?_eq_none_iff.1 hi
            exact absurd hmem this
          | some _ => rfl)
      rw [hm]
      simp only [Option.map_some, Option.some.injEq]
      have hfilt : (entriesOf parse path (bodyOf now)).filter (fun o => o.line == s.line) =
          (entriesOf parse path (bodyOf now)).filter (fun o => lineNumber now o.offset == m) := by
        refine List.filter_congr (fun o ho => ?_)
        have ho_line := entry_line ho
        have hget_o := linesOf_getElem?_lineNumber ho_line
        rw [Bool.eq_iff_iff]
        simp only [beq_iff_eq]
        constructor
        · intro hl
          rw [hl] at hget_o
          exact idxOf?_getElem?_unique h1.2 hm hget_o
        · intro hn
          have hget_m : (linesOf (bodyOf now))[m]? = some s.line := idxOf?_getElem? hm
          unfold lineNumber at hn
          rw [hn] at hget_o
          exact Option.some.inj (hget_o.symm.trans hget_m)
      have hb : ((linesOf (bodyOf s.seen.file)).count s.line == 1 &&
          copies (bodyOf now) s.line == 1) = true := by
        simp [h1.1, h1.2]
      rw [hb, Bool.or_true, ite_eq_left rfl, hfilt]
      cases h : (entriesOf parse path (bodyOf now)).filter (fun o => lineNumber now o.offset == m) with
      | nil => simp [toLocated]
      | cons x xs =>
        cases xs with
        | nil => simp [toLocated]
        | cons y ys => simp [toLocated]
    · have hb : ((linesOf (bodyOf s.seen.file)).count s.line == 1 &&
          copies (bodyOf now) s.line == 1) = false := by
        cases hc1 : ((linesOf (bodyOf s.seen.file)).count s.line == 1) with
        | false => simp
        | true =>
          cases hc2 : (copies (bodyOf now) s.line == 1) with
          | false => simp
          | true => exact absurd ⟨beq_iff_eq.1 hc1, beq_iff_eq.1 hc2⟩ h1
      rw [ite_eq_right h1, hb, Bool.or_false]
      simp only [Option.map_none, reduceCtorEq, iff_false]
      cases (entriesOf parse path (bodyOf now)).filter (fun o => o.line == s.line) <;> simp [toLocated]

theorem bodyOf_eq_of_bomOf_eq {file x : Bytes}
    (hb : bomOf (bomOf file ++ x) = bomOf file) :
    bodyOf (bomOf file ++ x) = x := by
  have h1 := bom_append_body (bomOf file ++ x)
  rw [hb] at h1
  exact List.append_cancel_left h1

theorem bomOf_run_eq_of_written {parse : Parser} {path : Nat} {file : Bytes} {q : Request}
    {x : Written} (hw : (run parse path file q).verdict = .written x) :
    bomOf (run parse path file q).file = bomOf file := by
  have hcar := run_carries_out_the_request parse path file
  have hutf : isUtf8 file = true := by
    cases hu : isUtf8 file with
    | true => rfl
    | false => have := hcar.1 hu q; rw [this] at hw; cases hw
  have hfrom_commit : ∀ (e : Entry) (new : Task) (cands : List (List Splice)),
      e ∈ entriesOf parse path (bodyOf file) →
      WritesTheFirstSafeEdit parse path file e new cands (run parse path file q) →
      bomOf (run parse path file q).file = bomOf file := by
    intro e new cands he hwf
    by_cases hall : ∀ edits ∈ cands, (insideLine (bodyOf file) e.offset edits &&
        faithful parse path (bodyOf file) e new edits) = false
    · have := hwf.2 hall; rw [this] at hw; cases hw
    · have hex : ∃ edits ∈ cands, (insideLine (bodyOf file) e.offset edits &&
          faithful parse path (bodyOf file) e new edits) = true := by
        cases hfd : cands.find? (fun edits => insideLine (bodyOf file) e.offset edits &&
            faithful parse path (bodyOf file) e new edits) with
        | none =>
          exfalso; apply hall; intro edits hed
          have := List.find?_eq_none.1 hfd edits hed
          cases hb : (insideLine (bodyOf file) e.offset edits &&
              faithful parse path (bodyOf file) e new edits) with
          | false => rfl
          | true => exact absurd hb this
        | some edits => exact ⟨edits, List.mem_of_find?_eq_some hfd, by simpa using List.find?_some hfd⟩
      have hfd_some : (cands.find? (fun edits => insideLine (bodyOf file) e.offset edits &&
          faithful parse path (bodyOf file) e new edits)).isSome = true := by
        obtain ⟨edits, hm, hp⟩ := hex
        cases hfd : cands.find? (fun edits => insideLine (bodyOf file) e.offset edits &&
            faithful parse path (bodyOf file) e new edits) with
        | none => have := List.find?_eq_none.1 hfd edits hm; exact absurd hp this
        | some _ => rfl
      obtain ⟨edits, hfd⟩ := Option.isSome_iff_exists.1 hfd_some
      obtain ⟨earlier, later, hsplit, hnone, hok⟩ := (find_first _ _ _).1 hfd
      have hreq := hwf.1 earlier edits later hsplit hnone hok
      rw [hreq]
      simp only [Bool.and_eq_true, faithful] at hok
      have hnb : bomOf (splice (bodyOf file) edits) = bomOf (bodyOf file) :=
        of_decide_eq_true hok.2.1.1.1.2
      unfold bomOf at hnb ⊢
      cases hp : bom.isPrefixOf file with
      | true =>
        simp only [↓reduceIte]
        have hp2 : bom.isPrefixOf (bom ++ splice (bodyOf file) edits) = true := by
          rw [List.isPrefixOf_iff_prefix]; exact ⟨splice (bodyOf file) edits, rfl⟩
        simp [hp2]
      | false =>
        have hbf : bodyOf file = file := by unfold bodyOf bomOf; simp [hp]
        rw [hbf] at hnb ⊢
        rw [hp] at hnb
        simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at hnb ⊢
        exact hnb
  cases q with
  | act s today a =>
    have hact := hcar.2.1 hutf s today a
    cases hloc : locate file (entriesOf parse path (bodyOf file)) s with
    | notFound => rw [hact.1 hloc] at hw; cases hw
    | ambiguous => rw [hact.2.1 hloc] at hw; cases hw
    | found e =>
      have he := locate_mem hloc
      cases ha : actOn true true [e.task] today e.task.loc a with
      | refused why => rw [(hact.2.2 e hloc).1 why ha] at hw; cases hw
      | updated new => exact hfrom_commit e (reflag new) _ he ((hact.2.2 e hloc).2 new ha)
  | undo rc =>
    have hundo := hcar.2.2 hutf rc
    cases hpl : rc.place (bodyOf file) with
    | none => rw [hundo.1 hpl] at hw; cases hw
    | some at_ =>
      cases hth : (entriesOf parse path (bodyOf file)).filter (fun e => e.offset == at_) with
      | nil => rw [(hundo.2 at_ hpl).1 (by simp [hth])] at hw; cases hw
      | cons e rest =>
        cases rest with
        | nil =>
          have he : e ∈ entriesOf parse path (bodyOf file) :=
            (List.mem_filter.1 (by rw [hth]; simp)).1
          exact hfrom_commit e { rc.task with loc := e.task.loc } _ he ((hundo.2 at_ hpl).2 e hth)
        | cons _ _ => rw [(hundo.2 at_ hpl).1 (by simp [hth])] at hw; cases hw

theorem isTarget_offset_eq {parse : Parser} {path : Nat} {file : Bytes} {q : Request} {e1 e2 : Entry}
    (h1 : IsTarget parse path file q e1) (h2 : IsTarget parse path file q e2) :
    e1.offset = e2.offset := by
  cases q with
  | act s today a =>
    have hl1 := ((follows_locate_rule_proof file (entriesOf parse path (bodyOf file)) s).1 e1).2 h1
    have hl2 := ((follows_locate_rule_proof file (entriesOf parse path (bodyOf file)) s).1 e2).2 h2
    exact congrArg Facts.offset (congrArg Entry.toFacts (Located.found.inj (hl1.symm.trans hl2)))
  | undo rc =>
    simp only [IsTarget] at h1 h2
    rw [h1] at h2
    exact (List.cons.inj h2).1

theorem lineNumber_after_write {parse : Parser} {path : Nat} {file : Bytes} {q : Request}
    {x : Written} (hw : (run parse path file q).verdict = .written x)
    {y : Entry × Entry} (hy : y ∈ (entriesOf parse path (bodyOf file)).zip x.after) :
    lineNumber (run parse path file q).file y.2.offset = lineNumber file y.1.offset := by
  have hsurv := everything_else_survives_proof parse path file q x hw
  have honly := only_the_target_line_changes_proof parse path file q (by rw [hw]; rfl)
  obtain ⟨e, he, ht_e, _, hafter, _, _, hzip⟩ := hsurv
  obtain ⟨e', he', ht_e', hline_q, hfile_eq⟩ := honly
  let newLine := ((run parse path file q).file.drop ((bomOf file).length + e'.offset)).takeWhile (fun b => !isEol b)
  have hclean : newLine.all (fun c => !isEol c) = true := List.all_takeWhile
  have he_line := entry_line he'
  have hline_eq : lineOf q = e'.line :=
    (isLineAt_is_lineAt hline_q).2.symm.trans (isLineAt_is_lineAt he_line).2
  have he_eq : e'.offset = e.offset := isTarget_offset_eq ht_e' ht_e
  have hbom : bomOf (run parse path file q).file = bomOf file := bomOf_run_eq_of_written hw
  have hfile_eq' : (run parse path file q).file =
      bomOf file ++ ((bodyOf file).take e'.offset ++ newLine ++ (bodyOf file).drop (e'.offset + e'.line.length)) := by
    have h1 : file.take ((bomOf file).length + e'.offset) = bomOf file ++ (bodyOf file).take e'.offset := by
      conv => lhs; arg 2; rw [← bom_append_body file]
      rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    have h2 : file.drop ((bomOf file).length + e'.offset + e'.line.length) = (bodyOf file).drop (e'.offset + e'.line.length) := by
      conv => lhs; arg 2; rw [← bom_append_body file]
      rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append]
      congr 1; omega
    rw [hline_eq] at hfile_eq
    rw [hfile_eq, h1, h2]
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc (List.take e'.offset (bodyOf file))]
  have hbody : bodyOf (run parse path file q).file =
      (bodyOf file).take e'.offset ++ newLine ++ (bodyOf file).drop (e'.offset + e'.line.length) := by
    rw [hfile_eq'] at hbom ⊢
    exact bodyOf_eq_of_bomOf_eq hbom
  have hle_e' : e'.offset + e'.line.length ≤ (bodyOf file).length := by
    have := congrArg List.length he_line.2.1
    have hle := he_line.1
    simp only [List.length_append, List.length_take, List.length_drop] at this
    omega
  have hclean_old : e'.line.all (fun c => !isEol c) = true := he_line.2.2.1
  have hcnt_old : e'.line.countP isEol = 0 := by
    rw [List.countP_eq_zero]
    intro c hc
    have := List.all_eq_true.1 hclean_old c hc
    simpa using this
  have hcnt_new : newLine.countP isEol = 0 := by
    rw [List.countP_eq_zero]
    intro c hc
    have := List.all_eq_true.1 hclean c hc
    simpa using this
  have hzip_y := hzip y hy
  unfold lineNumber
  rw [← he_eq] at hzip_y
  by_cases hsame : y.1.offset = e'.offset
  · rw [ite_eq_left hsame] at hzip_y
    rw [hzip_y, hsame, hbody, List.append_assoc, List.take_append_of_le_length (by simp [he_line.1]),
      List.take_take, Nat.min_self]
  · rw [ite_eq_right hsame] at hzip_y
    have hy1_line := entry_line (List.of_mem_zip hy).1
    rcases Nat.lt_or_gt_of_ne hsame with hlt | hgt
    · have hoff : y.2.offset = y.1.offset := by
        have := congrArg (fun f => f.offset) hzip_y
        simpa [carried, hlt] using this
      rw [hoff, hbody, List.append_assoc,
        List.take_append_of_le_length (by simp [he_line.1]; omega),
        List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
    · have hbeyond : e'.offset + e'.line.length < y.1.offset :=
        next_line_starts_later he_line hy1_line hgt
      have hlen_next : (bodyOf (run parse path file q).file).length =
          e'.offset + newLine.length + ((bodyOf file).length - (e'.offset + e'.line.length)) := by
        rw [hbody]
        simp only [List.length_append, List.length_take, List.length_drop, Nat.min_eq_left he_line.1]
      have hoff : y.2.offset = e'.offset + newLine.length + (y.1.offset - (e'.offset + e'.line.length)) := by
        have := congrArg (fun f => f.offset) hzip_y
        have hlt' : ¬ y.1.offset < e'.offset := by omega
        simp only [carried, ite_eq_right hlt'] at this
        dsimp only [Facts.offset] at this
        change y.2.task.loc.offset = _
        rw [this]
        have hle_y1 : y.1.offset ≤ (bodyOf file).length := hy1_line.1
        change y.1.task.loc.offset + _ - _ = _
        have : y.1.task.loc.offset = y.1.offset := rfl
        omega
      have htk_old : (bodyOf file).take y.1.offset =
          (bodyOf file).take e'.offset ++ e'.line ++
          ((bodyOf file).drop (e'.offset + e'.line.length)).take (y.1.offset - (e'.offset + e'.line.length)) := by
        have hsp := he_line.2.1
        conv => lhs; rw [hsp]
        rw [List.take_append, List.take_append]
        have hlen1 : ((bodyOf file).take e'.offset).length = e'.offset := by simp [he_line.1]
        rw [hlen1, List.take_of_length_le (by omega),
          List.take_of_length_le (show e'.line.length ≤ y.1.offset - e'.offset by omega),
          List.length_append, hlen1]
      have htk_new : (bodyOf (run parse path file q).file).take y.2.offset =
          (bodyOf file).take e'.offset ++ newLine ++
          ((bodyOf file).drop (e'.offset + e'.line.length)).take (y.1.offset - (e'.offset + e'.line.length)) := by
        rw [hbody, hoff, List.take_append, List.take_append]
        have hlen1 : ((bodyOf file).take e'.offset).length = e'.offset := by simp [he_line.1]
        rw [hlen1, List.take_of_length_le (by omega),
          List.take_of_length_le (show newLine.length ≤ e'.offset + newLine.length + (y.1.offset - (e'.offset + e'.line.length)) - e'.offset by omega),
          List.length_append, hlen1]
        congr 1; congr 1; omega
      rw [htk_old, htk_new, List.countP_append, List.countP_append, List.countP_append,
        List.countP_append, hcnt_old, hcnt_new]

theorem whereIsIt_append (parse : Parser) (seen : Bytes) (n : Nat) (now : Bytes)
    (ws : List Change) (c : Change) :
    whereIsIt parse seen n now (ws ++ [c]) =
      (whereIsIt parse seen n c.before ws).bind (fun m =>
        if (tasksOnLine parse c.path c.before m).length = 1 then
          acrossOutsideEdits c.after m now
        else none) := by
  induction ws generalizing seen n with
  | nil =>
    simp only [List.nil_append, whereIsIt]
    cases acrossOutsideEdits seen n c.before with
    | none => rfl
    | some m => simp
  | cons w rest ih =>
    simp only [List.cons_append, whereIsIt]
    cases acrossOutsideEdits seen n w.before with
    | none => rfl
    | some m =>
      by_cases h1 : (tasksOnLine parse w.path w.before m).length = 1
      · simp only [h1, ↓reduceIte]
        exact ih w.after m
      · simp [h1]

theorem follow_preserves_storedFor {parse : Parser} {path : Nat} {h h' : History} {hq : Asked}
    {req : Request} {x : Written} {os : Option Stored}
    (hw : (run parse path h.disk req).verdict = .written x)
    (hwr : h'.writes = h.writes ++ [⟨path, h.disk, (run parse path h.disk req).file⟩])
    (hqw : hq.writes ≤ h.writes.length)
    (hsf : StoredFor parse h hq os) :
    StoredFor parse h' hq (os.bind (fun s => follow parse path s (run parse path h.disk req))) ∧
    ((os.bind (fun s => follow parse path s (run parse path h.disk req))).isNone =
      (h'.whereIs parse hq (run parse path h.disk req).file).isNone) := by
  let r := run parse path h.disk req
  have hwhere : ∀ now, h'.whereIs parse hq now =
      (h.whereIs parse hq h.disk).bind (fun m =>
        if (tasksOnLine parse path h.disk m).length = 1 then
          acrossOutsideEdits r.file m now
        else none) := by
    intro now
    unfold History.whereIs
    rw [hwr, List.drop_append_of_le_length hqw]
    cases hq.line with
    | none => rfl
    | some n => exact whereIsIt_append parse hq.shown n now (h.writes.drop hq.writes) ⟨path, h.disk, r.file⟩
  cases os with
  | none =>
    simp only [Option.bind_none, StoredFor, Option.isNone_none]
    have hnone : ∀ now, h'.whereIs parse hq now = none := by
      intro now; rw [hwhere now, hsf h.disk]; rfl
    exact ⟨hnone, by rw [hnone r.file]; rfl⟩
  | some s =>
    obtain ⟨hv, hwh⟩ := hsf
    simp only [Option.bind_some]
    have hqwf := queued_writes_follow_their_task_proof parse path h.disk req s
    have hsurv := everything_else_survives_proof parse path h.disk req x hw
    obtain ⟨_, _, _, _, hafter, _, hlen, _⟩ := hsurv
    cases hloc : locate h.disk (entriesOf parse path (bodyOf h.disk)) s with
    | found e =>
      have hist : IsStoredTask h.disk (entriesOf parse path (bodyOf h.disk)) s e :=
        ((follows_locate_rule_proof h.disk (entriesOf parse path (bodyOf h.disk)) s).1 e).1 hloc
      have hmem_e : e ∈ entriesOf parse path (bodyOf h.disk) := hist.1
      obtain ⟨i, hi, he_get⟩ := List.getElem_of_mem hmem_e
      let e2 := x.after[i]'(by omega)
      have hzip : (e, e2) ∈ (entriesOf parse path (bodyOf h.disk)).zip x.after := by
        have := List.getElem_mem (l := (entriesOf parse path (bodyOf h.disk)).zip x.after)
          (n := i) (by simp [hlen, hi])
        simpa [List.getElem_zip, he_get] using this
      have hfol : follow parse path s r = some ⟨⟨r.file, linesOf (bodyOf r.file)⟩, e2.offset, e2.line⟩ :=
        (hqwf.2 x hw).1 (e, e2) hzip hist
      have htol := (locate_eq_found_iff_tasksOnLine hv).1 hloc
      cases hacr : acrossOutsideEdits s.seen.file (lineNumber s.seen.file s.offset) h.disk with
      | none => rw [hacr] at htol; cases htol
      | some m =>
        rw [hacr] at htol
        simp only [Option.map_some, Option.some.injEq] at htol
        have hlen1 : (tasksOnLine parse path h.disk m).length = 1 := by rw [htol]; rfl
        have he2_mem : e2 ∈ entriesOf parse path (bodyOf r.file) := by
          rw [← hafter]; exact List.getElem_mem _
        have he2_line : IsLineAt (bodyOf r.file) e2.offset e2.line := entry_line he2_mem
        have he1_ln : lineNumber h.disk e.offset = m := by
          have : e ∈ tasksOnLine parse path h.disk m := by rw [htol]; simp
          exact beq_iff_eq.1 (List.mem_filter.1 this).2
        have he2_ln : lineNumber r.file e2.offset = m := by
          rw [← he1_ln]
          exact lineNumber_after_write hw hzip
        rw [hfol]
        refine ⟨⟨⟨rfl, he2_line⟩, fun now => ?_⟩, ?_⟩
        · rw [hwhere now, hwh h.disk, hacr]
          simp only [Option.bind_some, hlen1, ↓reduceIte, he2_ln]
        · rw [hwhere r.file, hwh h.disk, hacr]
          simp only [Option.bind_some, hlen1, ↓reduceIte, acrossOutsideEdits, Option.isNone_some]
    | notFound =>
      have hno : ∀ e ∈ entriesOf parse path (bodyOf h.disk),
          ¬ IsStoredTask h.disk (entriesOf parse path (bodyOf h.disk)) s e := by
        intro e _ hist
        have := ((follows_locate_rule_proof h.disk (entriesOf parse path (bodyOf h.disk)) s).1 e).2 hist
        rw [hloc] at this; cases this
      have hfol : follow parse path s r = none := (hqwf.2 x hw).2 hno
      have hnone : ∀ now, h'.whereIs parse hq now = none := by
        intro now
        rw [hwhere now, hwh h.disk]
        cases hacr : acrossOutsideEdits s.seen.file (lineNumber s.seen.file s.offset) h.disk with
        | none => rfl
        | some m =>
          simp only [Option.bind_some]
          by_cases h1 : (tasksOnLine parse path h.disk m).length = 1
          · exfalso
            cases htl : tasksOnLine parse path h.disk m with
            | nil => rw [htl] at h1; simp at h1
            | cons e rest =>
              cases rest with
              | nil =>
                have := (locate_eq_found_iff_tasksOnLine hv).2 (by rw [hacr, Option.map_some, htl])
                rw [hloc] at this; cases this
              | cons _ _ => rw [htl] at h1; simp at h1
          · simp [h1]
      rw [hfol]
      exact ⟨hnone, by rw [hnone r.file]; rfl⟩
    | ambiguous =>
      have hno : ∀ e ∈ entriesOf parse path (bodyOf h.disk),
          ¬ IsStoredTask h.disk (entriesOf parse path (bodyOf h.disk)) s e := by
        intro e _ hist
        have := ((follows_locate_rule_proof h.disk (entriesOf parse path (bodyOf h.disk)) s).1 e).2 hist
        rw [hloc] at this; cases this
      have hfol : follow parse path s r = none := (hqwf.2 x hw).2 hno
      have hnone : ∀ now, h'.whereIs parse hq now = none := by
        intro now
        rw [hwhere now, hwh h.disk]
        cases hacr : acrossOutsideEdits s.seen.file (lineNumber s.seen.file s.offset) h.disk with
        | none => rfl
        | some m =>
          simp only [Option.bind_some]
          by_cases h1 : (tasksOnLine parse path h.disk m).length = 1
          · exfalso
            cases htl : tasksOnLine parse path h.disk m with
            | nil => rw [htl] at h1; simp at h1
            | cons e rest =>
              cases rest with
              | nil =>
                have := (locate_eq_found_iff_tasksOnLine hv).2 (by rw [hacr, Option.map_some, htl])
                rw [hloc] at this; cases this
              | cons _ _ => rw [htl] at h1; simp at h1
          · simp [h1]
      rw [hfol]
      exact ⟨hnone, by rw [hnone r.file]; rfl⟩

theorem sameAgenda_iff (a b : State) :
    SameAgenda a b ↔
      (∀ note : Nat, SameFor (fun f => f == note) a b) ∧
      (a.today, a.tickets, a.nextId) = (b.today, b.tickets, b.nextId) := by
  unfold SameAgenda
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun note => ?_, h2⟩
    by_cases hmem : note ∈ notesIn a ++ notesIn b
    · exact h1 note hmem
    · unfold SameFor
      have hnd : ∀ (l : List Task), note ∉ l.map (·.loc.path) → l.filter (fun t => t.loc.path == note) = [] := by
        intro l hn
        rw [List.filter_eq_nil_iff]
        intro t ht
        simp only [beq_iff_eq]
        intro heq; exact hn (List.mem_map.2 ⟨t, ht, heq⟩)
      have hnp : ∀ (l : List Pending), note ∉ l.map (·.loc.path) → l.filter (fun p => p.loc.path == note) = [] := by
        intro l hn
        rw [List.filter_eq_nil_iff]
        intro p hp
        simp only [beq_iff_eq]
        intro heq; exact hn (List.mem_map.2 ⟨p, hp, heq⟩)
      simp only [notesIn, List.mem_append, not_or] at hmem
      rw [hnd a.disk hmem.1.1, hnd b.disk hmem.2.1, hnp a.pending hmem.1.2, hnp b.pending hmem.2.2]
      exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun note _ => h1 note, h2⟩

theorem replayAt_filter_path (ps : List Pending) (l : Loc) (x : Task) :
    replayAt ps l x = replayAt (ps.filter (fun p => p.loc.path == l.path)) l x := by
  unfold replayAt
  induction ps generalizing x with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldl_cons, List.filter_cons]
    by_cases hloc : p.loc = l
    · simp only [hloc, ↓reduceIte, beq_self_eq_true, List.foldl_cons]
      exact ih (replayOne p x)
    · simp only [hloc, ↓reduceIte]
      cases hp : (p.loc.path == l.path) with
      | false => exact ih x
      | true => simp only [List.foldl_cons, hloc, ↓reduceIte]; exact ih x

theorem applyAction_loc {cd cf : Bool} {today : Date} {x t' : Task} {a : Action}
    (h : applyAction cd cf today x a = .updated t') : t'.loc = x.loc := by
  cases a with
  | done =>
    dsimp only [applyAction] at h
    cases hru : x.rule with
    | none => rw [hru] at h; dsimp only at h; rw [← Local.updated.inj h]
    | some _ =>
      rw [hru] at h; dsimp only at h
      split at h
      · cases h
      · rw [← Local.updated.inj h]
  | defer _ => dsimp only [applyAction] at h; rw [← Local.updated.inj h]
  | deferDay =>
    dsimp only [applyAction] at h
    split at h
    · cases h
    · rw [← Local.updated.inj h]
  | cancel => dsimp only [applyAction] at h; rw [← Local.updated.inj h]
  | setRepeat _ _ => dsimp only [applyAction] at h; rw [← Local.updated.inj h]
  | setDue _ => dsimp only [applyAction] at h; rw [← Local.updated.inj h]
  | removeInvalid =>
    dsimp only [applyAction] at h
    split at h
    · cases h
    · rw [← Local.updated.inj h]
  | removeRepeat =>
    dsimp only [applyAction] at h
    split at h
    · rw [← Local.updated.inj h]
    · cases h

theorem replayAt_loc (ps : List Pending) (l : Loc) (x : Task) :
    (replayAt ps l x).loc = x.loc := by
  unfold replayAt
  induction ps generalizing x with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldl_cons]
    split
    · rw [ih]
      unfold replayOne
      split
      · rfl
      · cases ha : applyAction true true p.today x p.action with
        | refused _ => rfl
        | updated t' => exact applyAction_loc ha
    · exact ih x

theorem find?_display_filter_path (st : State) (loc : Loc) :
    st.display.find? (fun x => x.loc == loc) =
      ((st.disk.filter (fun x => x.loc.path == loc.path)).map
        (fun x => replayAt (st.pending.filter (fun p => p.loc.path == loc.path)) x.loc x)).find?
        (fun x => x.loc == loc) := by
  unfold State.display
  induction st.disk with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.find?_cons, List.filter_cons]
    have hloc := replayAt_loc st.pending t.loc t
    cases hteq : ((replayAt st.pending t.loc t).loc == loc) with
    | true =>
      have htl : t.loc = loc := by rw [hloc] at hteq; exact beq_iff_eq.1 hteq
      have hp : (t.loc.path == loc.path) = true := by rw [htl]; exact beq_self_eq_true _
      simp only [hp, ↓reduceIte, List.map_cons, List.find?_cons]
      have hrep := replayAt_filter_path st.pending t.loc t
      have hpeq : t.loc.path = loc.path := congrArg Loc.path htl
      rw [hpeq] at hrep
      rw [← hrep, hteq]
    | false =>
      cases hp : (t.loc.path == loc.path) with
      | false => exact ih
      | true =>
        simp only [↓reduceIte, List.map_cons, List.find?_cons]
        have hrep := replayAt_filter_path st.pending t.loc t
        have hpeq : t.loc.path = loc.path := beq_iff_eq.1 hp
        rw [hpeq] at hrep
        rw [← hrep, hteq]
        exact ih

theorem sameAgenda_actOn {a b : State} (hs : SameAgenda a b) (loc : Loc) (act : Action) :
    actOn true true a.display a.today loc act = actOn true true b.display b.today loc act := by
  obtain ⟨hfor, htri⟩ := (sameAgenda_iff a b).1 hs
  have htoday : a.today = b.today := (Prod.mk.inj htri).1
  have hnote := hfor loc.path
  unfold actOn
  rw [find?_display_filter_path a loc, find?_display_filter_path b loc, hnote.1, hnote.2, htoday]

theorem nodup_id_eq {ps : List Pending} (hnd : (ps.map (·.id)).Nodup) {x y : Pending}
    (hx : x ∈ ps) (hy : y ∈ ps) (hid : x.id = y.id) : x = y := by
  induction ps with
  | nil => simp at hx
  | cons u us ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · rfl
    · exact absurd (List.mem_map.2 ⟨y, hy', hid.symm⟩) hnd.1
    · exact absurd (List.mem_map.2 ⟨x, hx', hid⟩) hnd.1
    · exact ih hnd.2 hx' hy'

theorem find?_pending_eq_of_sameFor {a b : State} (hfor : ∀ note, SameFor (· == note) a b)
    (hnd : (a.pending.map (·.id)).Nodup) (k : Nat) :
    a.pending.find? (fun p => p.id == k) = b.pending.find? (fun p => p.id == k) := by
  have hmem_iff : ∀ p, p ∈ a.pending ↔ p ∈ b.pending := by
    intro p
    have h1 := (hfor p.loc.path).2
    constructor
    · intro hp
      have : p ∈ a.pending.filter (fun q => q.loc.path == p.loc.path) :=
        List.mem_filter.2 ⟨hp, beq_self_eq_true _⟩
      rw [h1] at this
      exact (List.mem_filter.1 this).1
    · intro hp
      have : p ∈ b.pending.filter (fun q => q.loc.path == p.loc.path) :=
        List.mem_filter.2 ⟨hp, beq_self_eq_true _⟩
      rw [← h1] at this
      exact (List.mem_filter.1 this).1
  cases ha : a.pending.find? (fun p => p.id == k) with
  | none =>
    symm; rw [List.find?_eq_none]
    intro p hp
    exact List.find?_eq_none.1 ha p ((hmem_iff p).2 hp)
  | some p =>
    have hpm := List.mem_of_find?_eq_some ha
    have hpk : p.id = k := beq_iff_eq.1 (by simpa using List.find?_some ha)
    have hpm_b : p ∈ b.pending := (hmem_iff p).1 hpm
    cases hb : b.pending.find? (fun q => q.id == k) with
    | none =>
      have := List.find?_eq_none.1 hb p hpm_b
      simp [hpk] at this
    | some q =>
      have hqm_a : q ∈ a.pending := (hmem_iff q).2 (List.mem_of_find?_eq_some hb)
      have hqk : q.id = k := beq_iff_eq.1 (by simpa using List.find?_some hb)
      have hpq : p = q := nodup_id_eq hnd hpm hqm_a (hpk.trans hqk.symm)
      rw [hpq]

theorem filter_path_ne_and_eq {α : Type} (pathOf : α → Nat) (l : List α) (f note : Nat) :
    (l.filter (fun x => pathOf x != f)).filter (fun x => pathOf x == note) =
      if f = note then [] else l.filter (fun x => pathOf x == note) := by
  rw [List.filter_filter]
  by_cases hnf : f = note
  · subst hnf
    rw [ite_eq_left rfl, List.filter_eq_nil_iff]
    intro x _
    cases h : (pathOf x == f) <;> simp [bne, h]
  · rw [ite_eq_right hnf]
    refine List.filter_congr (fun x _ => ?_)
    cases hx : (pathOf x == note) with
    | false => simp
    | true =>
      have heq : pathOf x = note := beq_iff_eq.1 hx
      have hne : (pathOf x != f) = true := by simp [heq, Ne.symm hnf]
      simp [hne]

theorem sameAgenda_specStep {a b : State} (hs : SameAgenda a b)
    (hnd : (a.pending.map (·.id)).Nodup) (op : Op) :
    SameAgenda (specStep a op) (specStep b op) := by
  have hact := sameAgenda_actOn hs
  obtain ⟨hfor, htri⟩ := (sameAgenda_iff a b).1 hs
  have htoday : a.today = b.today := (Prod.mk.inj htri).1
  have htickets : a.tickets = b.tickets := (Prod.mk.inj (Prod.mk.inj htri).2).1
  have hnextId : a.nextId = b.nextId := (Prod.mk.inj (Prod.mk.inj htri).2).2
  rw [sameAgenda_iff]
  cases op with
  | file f ts =>
    refine ⟨fun note => ?_, by simp [specStep, State.applyFile, htoday, htickets, hnextId]⟩
    simp only [SameFor, specStep, State.applyFile, List.filter_append]
    rw [filter_path_ne_and_eq (fun t : Task => t.loc.path) a.disk f note,
      filter_path_ne_and_eq (fun t : Task => t.loc.path) b.disk f note,
      filter_path_ne_and_eq (fun p : Pending => p.loc.path) a.pending f note,
      filter_path_ne_and_eq (fun p : Pending => p.loc.path) b.pending f note]
    by_cases hnf : f = note
    · simp [hnf]
    · simp [hnf, (hfor note).1, (hfor note).2]
  | date d =>
    refine ⟨fun note => hfor note, by simp [specStep, htickets, hnextId]⟩
  | act loc act =>
    simp only [specStep]
    rw [hact loc act]
    cases actOn true true b.display b.today loc act with
    | refused _ => exact ⟨hfor, htri⟩
    | updated t' =>
      refine ⟨fun note => ?_, by simp [htoday, htickets, hnextId]⟩
      simp only [SameFor, List.filter_append, (hfor note).1, (hfor note).2, hnextId, htoday, and_self]
  | resolve k o =>
    cases o with
    | fail =>
      have hfd := find?_pending_eq_of_sameFor hfor hnd k
      refine ⟨fun note => ?_, by simp [specStep, htoday, htickets, hnextId]⟩
      simp only [SameFor, specStep, (hfor note).1, true_and, dropFrom, hfd]
      cases b.pending.find? (fun p => p.id == k) with
      | none => exact (hfor note).2
      | some p =>
        have hcomm : ∀ l : List Pending,
            (l.filter (fun q => !(q.loc == p.loc && decide (k ≤ q.id)))).filter (fun q => q.loc.path == note) =
            (l.filter (fun q => q.loc.path == note)).filter (fun q => !(q.loc == p.loc && decide (k ≤ q.id))) := by
          intro l; rw [List.filter_filter, List.filter_filter]
          exact List.filter_congr (fun q _ => Bool.and_comm _ _)
        rw [hcomm a.pending, hcomm b.pending, (hfor note).2]
    | ok f ts e =>
      simp only [specStep, htickets]
      cases htk : ticketPathOk b.tickets k f with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hfor, htri⟩
      | true =>
        simp only [↓reduceIte]
        refine ⟨fun note => ?_, by simp [State.applyOwn, htoday, hnextId]⟩
        simp only [SameFor, State.applyOwn, List.filter_append]
        constructor
        · rw [filter_path_ne_and_eq (fun t : Task => t.loc.path) a.disk f note,
            filter_path_ne_and_eq (fun t : Task => t.loc.path) b.disk f note]
          by_cases hnf : f = note
          · simp [hnf]
          · simp [hnf, (hfor note).1]
        · have hrm_path : ∀ p p', remapPending f e ts p = some p' → p'.loc.path = p.loc.path := by
            intro p p' hr
            unfold remapPending remapPendingWith at hr
            by_cases hpf : p.loc.path = f
            · rw [ite_eq_right (by simp [hpf])] at hr
              cases hm : e.remap p.loc.offset with
              | none => simp [hm] at hr
              | some o =>
                simp only [hm] at hr
                cases hfd : ts.find? (fun x => x.loc == ⟨f, o⟩) with
                | none => simp [hfd] at hr
                | some x =>
                  simp only [hfd] at hr
                  split at hr
                  · cases hr; exact hpf.symm
                  · cases hr
            · rw [ite_eq_left hpf] at hr; cases hr; rfl
          have hfm_comm : ∀ l : List Pending,
              (l.filterMap (remapPending f e ts)).filter (fun p => p.loc.path == note) =
              (l.filter (fun p => p.loc.path == note)).filterMap (remapPending f e ts) := by
            intro l; induction l with
            | nil => rfl
            | cons p ps ih =>
              simp only [List.filterMap_cons, List.filter_cons]
              cases hr : remapPending f e ts p with
              | none =>
                cases hp : (p.loc.path == note) with
                | false => exact ih
                | true => simp [hr, ih]
              | some p' =>
                have hpeq := hrm_path p p' hr
                simp only [List.filter_cons, hpeq]
                cases hp : (p.loc.path == note) with
                | false => exact ih
                | true => simp [hr, ih]
          rw [hfm_comm, hfm_comm]
          have hcomm : ∀ l : List Pending,
              (l.filter (fun p => p.id != k)).filter (fun p => p.loc.path == note) =
              (l.filter (fun p => p.loc.path == note)).filter (fun p => p.id != k) := by
            intro l; rw [List.filter_filter, List.filter_filter]
            exact List.filter_congr (fun p _ => Bool.and_comm _ _)
          rw [hcomm a.pending, hcomm b.pending, (hfor note).2]

theorem failAll_props (st : State) (path : Nat) (hnd : (st.pending.map (·.id)).Nodup) :
    (failAll st path).disk = st.disk ∧
    ((failAll st path).today, (failAll st path).tickets, (failAll st path).nextId) =
      (st.today, st.tickets, st.nextId) ∧
    (failAll st path).pending = st.pending.filter (fun p => p.loc.path != path) := by
  have haux : ∀ (ids : List Nat) (s : State),
      (ids.map (fun id => Op.resolve id .fail)).foldl specStep s =
        { s with pending := ids.foldl dropFrom s.pending } := by
    intro ids
    induction ids with
    | nil => intro s; rfl
    | cons k ks ih =>
      intro s
      simp only [List.map_cons, List.foldl_cons, specStep]
      exact ih { s with pending := dropFrom s.pending k }
  unfold failAll
  rw [show ((st.pending.filter (fun p => p.loc.path == path)).map (fun p => Op.resolve p.id .fail)) =
      (((st.pending.filter (fun p => p.loc.path == path)).map (·.id)).map (fun id => Op.resolve id .fail))
    by rw [List.map_map]; rfl, haux]
  refine ⟨rfl, rfl, ?_⟩
  have hdrop_step : ∀ (ps : List Pending) (k : Nat),
      (ps.map (·.id)).Nodup →
      (∀ p ∈ ps, p.id = k → p.loc.path = path) →
      ((dropFrom ps k).map (·.id)).Nodup ∧
      (dropFrom ps k).filter (fun p => p.loc.path != path) = ps.filter (fun p => p.loc.path != path) ∧
      (∀ p ∈ dropFrom ps k, p ∈ ps) ∧
      (∀ p ∈ dropFrom ps k, p.id ≠ k) := by
    intro ps k hnd' hk
    unfold dropFrom
    cases hfd : ps.find? (fun p => p.id == k) with
    | none =>
      refine ⟨hnd', rfl, fun _ h => h, fun p hp heq => ?_⟩
      have := List.find?_eq_none.1 hfd p hp
      simp [heq] at this
    | some p0 =>
      have hp0_mem := List.mem_of_find?_eq_some hfd
      have hp0_id : p0.id = k := beq_iff_eq.1 (by simpa using List.find?_some hfd)
      have hp0_path : p0.loc.path = path := hk p0 hp0_mem hp0_id
      refine ⟨?_, ?_, fun p hp => (List.mem_filter.1 hp).1, ?_⟩
      · exact hnd'.sublist (List.Sublist.map _ (List.filter_sublist))
      · rw [List.filter_filter]
        refine List.filter_congr (fun q _ => ?_)
        cases hq : (q.loc.path != path) with
        | false => simp
        | true =>
          have hne : q.loc ≠ p0.loc := by
            intro heq; rw [heq, hp0_path] at hq; simp at hq
          simp [hne]
      · intro q hq heq
        obtain ⟨hqm, hpred⟩ := List.mem_filter.1 hq
        have hqp : q = p0 := nodup_id_eq hnd' hqm hp0_mem (heq.trans hp0_id.symm)
        subst hqp
        simp [heq] at hpred
  have hfold : ∀ (ids : List Nat) (ps : List Pending),
      (ps.map (·.id)).Nodup →
      (∀ k ∈ ids, ∀ p ∈ ps, p.id = k → p.loc.path = path) →
      ((ids.foldl dropFrom ps).map (·.id)).Nodup ∧
      (ids.foldl dropFrom ps).filter (fun p => p.loc.path != path) = ps.filter (fun p => p.loc.path != path) ∧
      (∀ p ∈ ids.foldl dropFrom ps, p ∈ ps) ∧
      (∀ k ∈ ids, ∀ p ∈ ids.foldl dropFrom ps, p.id ≠ k) := by
    intro ids
    induction ids with
    | nil => intro ps hnd' _; exact ⟨hnd', rfl, fun _ h => h, fun _ hk => by simp at hk⟩
    | cons k ks ih =>
      intro ps hnd' hids
      obtain ⟨hnd1, hfilt1, hsub1, hnotk⟩ := hdrop_step ps k hnd' (hids k List.mem_cons_self)
      obtain ⟨hnd2, hfilt2, hsub2, hnotks⟩ := ih (dropFrom ps k) hnd1
        (fun k' hk' p hp hid => hids k' (List.mem_cons_of_mem _ hk') p (hsub1 p hp) hid)
      refine ⟨hnd2, hfilt2.trans hfilt1, fun p hp => hsub1 p (hsub2 p hp), fun k' hk' p hp => ?_⟩
      rcases List.mem_cons.1 hk' with rfl | hk''
      · exact hnotk p (hsub2 p hp)
      · exact hnotks k' hk'' p hp
  have hids_ok : ∀ k ∈ (st.pending.filter (fun p => p.loc.path == path)).map (·.id),
      ∀ p ∈ st.pending, p.id = k → p.loc.path = path := by
    intro k hk p hp hid
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hk
    obtain ⟨hp0m, hp0p⟩ := List.mem_filter.1 hp0
    have hpeq : p = p0 := nodup_id_eq hnd hp hp0m hid
    rw [hpeq]; exact beq_iff_eq.1 hp0p
  obtain ⟨_, hfilt, hsub, hnot⟩ := hfold _ st.pending hnd hids_ok
  have hnone_path : ∀ p ∈ ((st.pending.filter (fun p => p.loc.path == path)).map (·.id)).foldl dropFrom st.pending,
      p.loc.path != path := by
    intro p hp
    cases hpp : (p.loc.path == path) with
    | false => simp [bne, hpp]
    | true =>
      exfalso
      have hp_in : p ∈ st.pending.filter (fun q => q.loc.path == path) :=
        List.mem_filter.2 ⟨hsub p hp, hpp⟩
      have hid_in : p.id ∈ (st.pending.filter (fun q => q.loc.path == path)).map (·.id) :=
        List.mem_map.2 ⟨p, hp_in, rfl⟩
      exact hnot p.id hid_in p hp rfl
  rw [← hfilt, List.filter_eq_self.2 hnone_path]

end AnthologyWriteback
