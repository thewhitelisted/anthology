import AnthologyWriteback.BasicProofs

namespace AnthologyWriteback

open Anthology AnthologyAgenda
open AnthologyParse (Span)

theorem linesOf_ne_nil (text : Bytes) : linesOf text ≠ [] := by
  induction text with
  | nil => simp [linesOf]
  | cons c rest ih =>
    cases h : isEol c with
    | true => simp [linesOf_eol h]
    | false => simp [linesOf_other h]

theorem linesOf_append_eol (a b : Bytes) {c : UInt8} (hc : isEol c = true) :
    linesOf (a ++ c :: b) = linesOf a ++ linesOf b := by
  induction a with
  | nil => simp [linesOf, hc]
  | cons x rest ih =>
    cases hx : isEol x with
    | true => simp [linesOf_eol hx, ih]
    | false =>
      rw [List.cons_append, linesOf_other hx, linesOf_other hx, ih]
      cases hrest : linesOf rest with
      | nil => exact absurd hrest (linesOf_ne_nil rest)
      | cons hd tl => simp

theorem linesOf_no_eol {l : Bytes} (h : l.all (fun b => !isEol b) = true) : linesOf l = [l] := by
  induction l with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [linesOf_other h.1, ih h.2]
    rfl

theorem copies_append_eol (a b line : Bytes) {c : UInt8} (hc : isEol c = true) :
    copies (a ++ c :: b) line = copies a line + copies b line := by
  simp [copies, linesOf_append_eol a b hc, List.count_append]

def copiesBefore (pre line : Bytes) : Nat :=
  match pre.reverse with
  | [] => 0
  | _ :: rest => copies rest.reverse line

def copiesAfter (post line : Bytes) : Nat :=
  match post with
  | [] => 0
  | _ :: rest => copies rest line

theorem copies_of_isLineAt {text line : Bytes} {start : Nat} (h : IsLineAt text start line) :
    copies text line =
      copiesBefore (text.take start) line + 1 + copiesAfter (text.drop (start + line.length)) line := by
  obtain ⟨_, split, clean, next, first⟩ := h
  have hmid : copies line line = 1 := by
    simp [copies, linesOf_no_eol clean]
  have hright : ∀ post : Bytes, post.head?.all isEol = true →
      copies (line ++ post) line = 1 + copiesAfter post line := by
    intro post hpost
    cases post with
    | nil => simp [copiesAfter, hmid]
    | cons c rest =>
      simp only [List.head?_cons, Option.all_some] at hpost
      rw [copies_append_eol line rest line hpost, hmid]
      rfl
  conv => lhs; rw [split]
  rw [List.append_assoc]
  rcases first with rfl | hlast
  · simp only [copiesBefore, List.take_zero, List.reverse_nil, List.nil_append, Nat.zero_add] at next ⊢
    exact hright _ next
  · cases hr : (text.take start).reverse with
    | nil =>
      rw [← List.head?_reverse, hr] at hlast
      simp at hlast
    | cons c rest =>
      rw [← List.head?_reverse, hr] at hlast
      simp at hlast
      have htake : text.take start = rest.reverse ++ [c] := by
        rw [← List.reverse_reverse (text.take start), hr, List.reverse_cons]
      rw [htake, List.append_assoc, List.singleton_append,
        copies_append_eol rest.reverse (line ++ text.drop (start + line.length)) line hlast,
        hright _ next]
      have hcb : copiesBefore (rest.reverse ++ [c]) line = copies rest.reverse line := by
        simp [copiesBefore]
      rw [hcb]
      omega

theorem copies_split_middle {a b c line : Bytes} {e1 e2 : UInt8}
    (he1 : isEol e1 = true) (he2 : isEol e2 = true) :
    copies (a ++ e1 :: b ++ e2 :: c) line = copies a line + copies b line + copies c line := by
  have h1 : a ++ e1 :: b ++ e2 :: c = a ++ e1 :: (b ++ e2 :: c) := by simp [List.append_assoc]
  rw [h1, copies_append_eol a (b ++ e2 :: c) line he1, copies_append_eol b c line he2]
  omega

theorem isLineAt_end_le {text line : Bytes} {start : Nat} (h : IsLineAt text start line) :
    start + line.length ≤ text.length := by
  have len := congrArg List.length h.2.1
  have le := h.1
  simp only [List.length_append, List.length_take, List.length_drop] at len
  omega

theorem copies_ge_of_two_lines {text line : Bytes} {a b : Nat}
    (ha : IsLineAt text a line) (hb : IsLineAt text b line) (hlt : a < b) :
    copies text line ≥
      copiesBefore (text.take a) line + 2 + copiesAfter (text.drop (b + line.length)) line := by
  have hgap := next_line_starts_later ha hb hlt
  have hae := isLineAt_end_le ha
  have hbe := isLineAt_end_le hb
  have htake_b : text.take b = text.take a ++ line ++ slice text ⟨a + line.length, b⟩ := by
    conv => lhs; rw [ha.2.1]
    have h1 : (text.take a).length = a := by simp; omega
    have h2 : (text.take a ++ line).length = a + line.length := by simp [h1]
    rw [List.take_append, h2, show b - (a + line.length) = b - (a + line.length) from rfl]
    have h3 : (text.take a ++ line).take b = text.take a ++ line := List.take_of_length_le (by omega)
    rw [h3]
    rfl
  have hdrop_a : text.drop (a + line.length) =
      slice text ⟨a + line.length, b⟩ ++ line ++ text.drop (b + line.length) := by
    have h1 : text = text.take b ++ line ++ text.drop (b + line.length) := hb.2.1
    conv => lhs; rw [h1, htake_b]
    have hlen : (text.take a ++ line).length = a + line.length := by
      simp [List.length_take]; omega
    have hassoc : text.take a ++ line ++ slice text ⟨a + line.length, b⟩ ++ line ++
        text.drop (b + line.length) =
        (text.take a ++ line) ++ (slice text ⟨a + line.length, b⟩ ++ line ++ text.drop (b + line.length)) := by
      simp [List.append_assoc]
    rw [hassoc, List.drop_left' hlen]
  have hmid_ne : slice text ⟨a + line.length, b⟩ ≠ [] := by
    intro hempty
    have hlen := congrArg List.length hempty
    rw [slice_length text (by omega)] at hlen
    simp at hlen
    omega
  have hfirst_eol : (slice text ⟨a + line.length, b⟩).head?.any isEol = true := by
    cases hmid : slice text ⟨a + line.length, b⟩ with
    | nil => exact absurd hmid hmid_ne
    | cons e1 rest =>
      have hnext := ha.2.2.2.1
      rw [hdrop_a, hmid] at hnext
      simpa using hnext
  have hlast_eol : (slice text ⟨a + line.length, b⟩).getLast?.any isEol = true := by
    have hprev := hb.2.2.2.2
    rcases hprev with hzero | hprev
    · omega
    · rw [htake_b, List.getLast?_append, List.getLast?_eq_some_getLast hmid_ne] at hprev
      simpa [List.getLast?_eq_some_getLast hmid_ne] using hprev
  rw [copies_of_isLineAt ha]
  cases hmid : slice text ⟨a + line.length, b⟩ with
  | nil => exact absurd hmid hmid_ne
  | cons e1 mid =>
    have hafter : copiesAfter (text.drop (a + line.length)) line =
        copies (mid ++ line ++ text.drop (b + line.length)) line := by
      rw [hdrop_a, hmid]
      rfl
    rw [hafter]
    have hrest_line : IsLineAt (mid ++ line ++ text.drop (b + line.length)) mid.length line := by
      refine ⟨by simp, ?_, hb.2.2.1, ?_, ?_⟩
      · simp [List.append_assoc]
      · have hlen : (mid ++ line).length = mid.length + line.length := by simp
        rw [List.drop_left' hlen]
        exact hb.2.2.2.1
      · cases hmid' : mid with
        | nil => exact Or.inl rfl
        | cons x xs =>
          rw [hmid, hmid'] at hlast_eol
          refine Or.inr ?_
          have htake_m : ((x :: xs) ++ line ++ text.drop (b + line.length)).take (x :: xs).length = x :: xs := by
            rw [List.append_assoc, List.take_left' rfl]
          rw [htake_m]
          simpa using hlast_eol
    have hge := copies_of_isLineAt hrest_line
    have hdrop_eq : (mid ++ line ++ text.drop (b + line.length)).drop (mid.length + line.length) =
        text.drop (b + line.length) := by
      have hlen : (mid ++ line).length = mid.length + line.length := by simp
      rw [List.drop_left' hlen]
    rw [hdrop_eq] at hge
    omega

theorem copies_before_ge_of_line {text line : Bytes} {a b : Nat}
    (ha : IsLineAt text a line) (hb : IsLineAt text b line) (hlt : a < b) :
    copiesBefore (text.take b) line ≥ copiesBefore (text.take a) line + 1 := by
  have hgap := next_line_starts_later ha hb hlt
  have hbe := isLineAt_end_le hb
  have hprev := hb.2.2.2.2
  rcases hprev with hzero | hprev
  · omega
  · cases hr : (text.take b).reverse with
    | nil =>
      rw [← List.head?_reverse, hr] at hprev
      simp at hprev
    | cons e1 initRev =>
      rw [← List.head?_reverse, hr] at hprev
      simp at hprev
      have htake : text.take b = initRev.reverse ++ [e1] := by
        rw [← List.reverse_reverse (text.take b), hr, List.reverse_cons]
      have hinit_len : initRev.reverse.length = b - 1 := by
        have hlen := congrArg List.length htake
        rw [List.length_take, Nat.min_eq_left hb.1, List.length_append, List.length_singleton] at hlen
        omega
      have hinit_eq : initRev.reverse = text.take (b - 1) := by
        have h1 : (text.take b).take (b - 1) = text.take (b - 1) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [htake, List.take_append, List.take_of_length_le (by omega)] at h1
        have h2 : b - 1 - initRev.reverse.length = 0 := by omega
        rw [h2, List.take_zero, List.append_nil] at h1
        exact h1
      have ha_in_init : IsLineAt initRev.reverse a line := by
        rw [hinit_eq]
        refine ⟨by simp; omega, ?_, ha.2.2.1, ?_, ?_⟩
        · conv => lhs; rw [ha.2.1]
          have hlen1 : (text.take a ++ line).length = a + line.length := by
            simp [List.length_take]; omega
          rw [List.take_append, List.take_of_length_le (by omega), List.take_take,
            Nat.min_eq_left (by omega), List.drop_take]
          congr 2
          omega
        · have hnext := ha.2.2.2.1
          rw [List.drop_take]
          by_cases hlt2 : a + line.length < b - 1
          · have h1 : (text.drop (a + line.length)).head? =
                ((text.drop (a + line.length)).take (b - 1 - (a + line.length))).head? := by
              cases hd : text.drop (a + line.length) with
              | nil => simp
              | cons c rest =>
                have : ∃ k, b - 1 - (a + line.length) = k + 1 := ⟨b - 2 - (a + line.length), by omega⟩
                obtain ⟨k, hk⟩ := this
                rw [hk]
                simp
            rw [← h1]
            exact hnext
          · have : b - 1 - (a + line.length) = 0 := by omega
            rw [this]
            simp
        · rw [List.take_take, Nat.min_eq_left (by omega)]
          exact ha.2.2.2.2
      have hc := copies_of_isLineAt ha_in_init
      have htake_a : initRev.reverse.take a = text.take a := by
        rw [hinit_eq, List.take_take, Nat.min_eq_left (by omega)]
      rw [htake_a] at hc
      have hcb : copiesBefore (initRev.reverse ++ [e1]) line = copies initRev.reverse line := by
        simp [copiesBefore]
      rw [htake, hcb]
      omega

theorem copies_after_ge_of_line {text line : Bytes} {a b : Nat}
    (ha : IsLineAt text a line) (hb : IsLineAt text b line) (hlt : a < b) :
    copiesAfter (text.drop (a + line.length)) line ≥
      copiesAfter (text.drop (b + line.length)) line + 1 := by
  have hgap := next_line_starts_later ha hb hlt
  have hbe := isLineAt_end_le hb
  cases hd : text.drop (a + line.length) with
  | nil =>
    have hlen := congrArg List.length hd
    simp at hlen
    omega
  | cons e1 rest =>
    have hrest_eq : rest = text.drop (a + line.length + 1) := by
      have := congrArg (List.drop 1) hd
      simpa [List.drop_drop] using this.symm
    have hb_in_rest : IsLineAt rest (b - (a + line.length + 1)) line := by
      rw [hrest_eq]
      refine ⟨by simp; omega, ?_, hb.2.2.1, ?_, ?_⟩
      · have h1 : text.drop (a + line.length + 1) =
            (text.take b).drop (a + line.length + 1) ++ line ++ text.drop (b + line.length) := by
          conv => lhs; rw [hb.2.1]
          have hlen : (text.take b).length = b := by simp; omega
          rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.append_assoc]
        rw [List.take_drop, List.drop_drop,
          show a + line.length + 1 + (b - (a + line.length + 1)) = b by omega,
          show a + line.length + 1 + (b - (a + line.length + 1) + line.length) = b + line.length by omega]
        exact h1
      · rw [List.drop_drop,
          show a + line.length + 1 + (b - (a + line.length + 1) + line.length) = b + line.length by omega]
        exact hb.2.2.2.1
      · by_cases hzero : b - (a + line.length + 1) = 0
        · exact Or.inl hzero
        · refine Or.inr ?_
          rw [List.take_drop, show a + line.length + 1 + (b - (a + line.length + 1)) = b by omega]
          have hprev := hb.2.2.2.2
          rcases hprev with hz | hprev
          · omega
          · rw [List.getLast?_drop, ite_eq_right (by simp; omega)]
            exact hprev
    have hc := copies_of_isLineAt hb_in_rest
    have hdrop_b : rest.drop (b - (a + line.length + 1) + line.length) =
        text.drop (b + line.length) := by
      rw [hrest_eq, List.drop_drop,
        show a + line.length + 1 + (b - (a + line.length + 1) + line.length) = b + line.length by omega]
    rw [hdrop_b] at hc
    show copies rest line ≥ copiesAfter (text.drop (b + line.length)) line + 1
    omega

theorem stillThere_unique {rc : Receipt} {text : Bytes} {a b : Nat}
    (ha : StillThere rc text a) (hb : StillThere rc text b) : a = b := by
  let line := lineAt rc.text rc.offset
  have hrc_line : ∀ at_, IsLineAt text at_ line → text.take at_ = rc.text.take rc.offset →
      IsLineAt rc.text (min rc.offset rc.text.length) line ∧
      rc.text.take (min rc.offset rc.text.length) = rc.text.take rc.offset ∧
      rc.text.drop (min rc.offset rc.text.length + line.length) = rc.text.drop (rc.offset + line.length) := by
    intro at_ hline htake
    by_cases hle : rc.offset ≤ rc.text.length
    · rw [Nat.min_eq_left hle]
      have hstart : lineStart rc.text rc.offset = rc.offset := by
        have hprev := hline.2.2.2.2
        rw [htake] at hprev
        have hback : (rc.text.take rc.offset).reverse.takeWhile (fun c => !isEol c) = [] := by
          rcases hprev with h0 | hlast
          · have hlen := congrArg List.length htake
            rw [List.length_take, Nat.min_eq_left hline.1, List.length_take, Nat.min_eq_left hle, h0] at hlen
            simp [← hlen]
          · rw [← List.head?_reverse] at hlast
            cases hr : (rc.text.take rc.offset).reverse with
            | nil => rfl
            | cons c l => rw [hr] at hlast; simp at hlast; simp [hlast]
        simp [lineStart, hback, hle]
      have hl := isLineAt_everywhere rc.text rc.offset
      rw [hstart] at hl
      exact ⟨hl, rfl, rfl⟩
    · rw [Nat.min_eq_right (by omega)]
      have hline_rc := (line_is_the_whole_line rc.text rc.offset).2 (by omega)
      have htake_eq : rc.text.take rc.offset = rc.text := List.take_of_length_le (by omega)
      have htake_rc : rc.text.take rc.text.length = rc.text := List.take_length
      have hprev := hline.2.2.2.2
      rw [htake, htake_eq] at hprev
      have hnil : line = [] := by
        show lineAt rc.text rc.offset = []
        rw [hline_rc.2, lineAt_pieces]
        have hback : (rc.text.take rc.text.length).reverse.takeWhile (fun c => !isEol c) = [] := by
          rw [htake_rc]
          rcases hprev with h0 | hlast
          · have hlen := congrArg List.length htake
            rw [htake_eq, List.length_take, Nat.min_eq_left hline.1, h0] at hlen
            have : rc.text = [] := List.eq_nil_of_length_eq_zero hlen.symm
            simp [this]
          · rw [← List.head?_reverse] at hlast
            cases hr : rc.text.reverse with
            | nil => rfl
            | cons c l => rw [hr] at hlast; simp at hlast; simp [hlast]
        rw [hback, List.drop_length]
        rfl
      refine ⟨?_, by rw [htake_rc, htake_eq], by
        rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]⟩
      refine ⟨Nat.le_refl _, by simp [hnil], by simp [hnil], by simp [hnil], ?_⟩
      rcases hprev with h0 | hlast
      · have hlen := congrArg List.length htake
        rw [htake_eq, List.length_take, Nat.min_eq_left hline.1, h0] at hlen
        exact Or.inl hlen.symm
      · exact Or.inr (by rw [htake_rc]; exact hlast)
  have hcontra : ∀ x y, StillThere rc text x → StillThere rc text y →
      text.take x = rc.text.take rc.offset →
      text.drop (y + line.length) = rc.text.drop (rc.offset + line.length) →
      x ≠ y → False := by
    intro x y hx hy htx hdy hne
    obtain ⟨hrc, hrct, hrcd⟩ := hrc_line x hx.1 htx
    have hc_rc := copies_of_isLineAt hrc
    rw [hrct, hrcd, ← htx, ← hdy] at hc_rc
    rcases Nat.lt_trichotomy x y with hlt | rfl | hgt
    · have hge := copies_ge_of_two_lines hx.1 hy.1 hlt
      have heq : copies text line = copies rc.text line := hx.2.1
      dsimp only [line] at *
      omega
    · exact hne rfl
    · have hc_x := copies_of_isLineAt hx.1
      have h1 := copies_before_ge_of_line hy.1 hx.1 hgt
      have h2 := copies_after_ge_of_line hy.1 hx.1 hgt
      have heq : copies text line = copies rc.text line := hx.2.1
      dsimp only [line] at *
      omega
  obtain ⟨hal, hac, hap⟩ := ha
  obtain ⟨hbl, hbc, hbp⟩ := hb
  rcases hap with hta | hda <;> rcases hbp with htb | hdb
  · have h1 := congrArg List.length hta
    have h2 := congrArg List.length htb
    rw [List.length_take, Nat.min_eq_left hal.1] at h1
    rw [List.length_take, Nat.min_eq_left hbl.1] at h2
    omega
  · by_cases heq : a = b
    · exact heq
    · exact absurd (hcontra a b ⟨hal, hac, Or.inl hta⟩ ⟨hbl, hbc, Or.inr hdb⟩ hta hdb heq) id
  · by_cases heq : b = a
    · exact heq.symm
    · exact absurd (hcontra b a ⟨hbl, hbc, Or.inl htb⟩ ⟨hal, hac, Or.inr hda⟩ htb hda heq) id
  · have h1 := congrArg List.length hda
    have h2 := congrArg List.length hdb
    have hae := isLineAt_end_le hal
    have hbe := isLineAt_end_le hbl
    simp only [List.length_drop] at h1 h2
    omega

theorem place_eq_some_iff_spots (rc : Receipt) (text : Bytes) (at_ : Nat) :
    rc.place text = some at_ ↔ spots rc text = [at_] := by
  have hplace := place_finds_where_the_line_stands rc text
  constructor
  · intro h
    have hst := hplace.1 at_ h
    refine filter_one List.nodup_range (List.mem_range.2 (by have := hst.1.1; omega)) (fun y _ => ?_)
    rw [decide_eq_true_iff]
    exact ⟨fun hy => stillThere_unique hy hst, fun hy => hy ▸ hst⟩
  · intro hspots
    have hmem : at_ ∈ spots rc text := by rw [hspots]; simp
    have hst : StillThere rc text at_ := of_decide_eq_true (List.mem_filter.1 hmem).2
    cases hp : rc.place text with
    | none => exact absurd hst (hplace.2 hp at_)
    | some x =>
      have hst' := hplace.1 x hp
      rw [stillThere_unique hst' hst]

theorem place_eq_none_iff_spots (rc : Receipt) (text : Bytes) :
    rc.place text = none ↔ spots rc text = [] := by
  have hplace := place_finds_where_the_line_stands rc text
  constructor
  · intro h
    rw [spots, List.filter_eq_nil_iff]
    intro y _
    simp [hplace.2 h y]
  · intro h
    cases hp : rc.place text with
    | none => rfl
    | some at_ =>
      have hst := hplace.1 at_ hp
      have hmem : at_ ∈ spots rc text :=
        List.mem_filter.2 ⟨List.mem_range.2 (by have := hst.1.1; omega), decide_eq_true hst⟩
      rw [h] at hmem
      cases hmem

theorem digitByte_not_eol (n : Nat) (h : n < 10) : (!isEol (digitByte n)) = true := by
  have : ∀ k : Fin 10, (!isEol (digitByte k.val)) = true := by decide
  exact this ⟨n, h⟩

theorem formatDate_no_eol (d : Date) : (formatDate d).all (fun b => !isEol b) = true := by
  have hmod : ∀ n : Int, (!isEol (digit n)) = true := by
    intro n
    have h0 : 0 ≤ n % 10 := Int.emod_nonneg n (by omega)
    have h1 : n % 10 < 10 := Int.emod_lt_of_pos n (by omega)
    have hlt : (n % 10).toNat < 10 := by omega
    exact digitByte_not_eol (n % 10).toNat hlt
  have h45 : (!isEol 45) = true := by decide
  simp only [formatDate, List.all_cons, List.all_nil, hmod, h45, Bool.and_self]

theorem schedText_no_eol (d : Date) : (schedText d).all (fun b => !isEol b) = true := by
  have hpre : ([32, 64] ++ schedName ++ [40]).all (fun b => !isEol b) = true := by decide
  have h41 : (!isEol 41) = true := by decide
  simp only [schedText, List.all_append, List.all_cons, List.all_nil, hpre,
    formatDate_no_eol, h41, Bool.and_self]

theorem tokenOk_bounds {text : Bytes} {t : Token} (h : tokenOk text t = true) :
    t.name.start = t.span.start + 1 ∧ t.arg.start = t.name.stop + 1 ∧
    t.span.stop = t.arg.stop + 1 ∧ t.name.start < t.name.stop ∧ t.arg.start ≤ t.arg.stop ∧
    text[t.arg.stop]? = some 41 := by
  simp only [tokenOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.2⟩

theorem cutEdit_in_line {text : Bytes} {r : TaskSyntax} {t : Token}
    (ok : lineOk text r = true) (ht : t ∈ r.lineTokens text) :
    let e := cutEdit text t
    r.lineStart text < e.span.start ∧ e.span.start ≤ e.span.stop ∧
      e.span.stop ≤ lineStop text (r.lineStart text) ∧ e.put.all (fun b => !isEol b) = true := by
  obtain ⟨⟨before, after, htxt, hbox⟩, htoks, _⟩ := (checks_an_open_task_line text r).1 ok
  have hholds := (List.mem_filter.1 ht).2
  simp only [TaskSyntax.holds, Bool.and_eq_true, decide_eq_true_eq] at hholds
  have htok := tokenOk_bounds (htoks t (List.mem_filter.1 ht).1 hholds.1 hholds.2)
  have hline : r.lineStart text ≤ r.checkbox.start := by
    have := lineStart_le text r.checkbox.start
    have hlen : r.checkbox.start ≤ text.length := by
      have := congrArg List.length htxt
      simp [hbox] at this ⊢
      omega
    simp [TaskSyntax.lineStart] at this ⊢
    omega
  have hstop_eq : lineStop text (r.lineStart text) = r.lineStop text := by
    show lineStop text (lineStart text r.checkbox.start) = lineStop text r.checkbox.start
    have h1 := isLineAt_everywhere text r.checkbox.start
    have h2 := isLineAt_is_lineAt h1
    rw [← lineStop_eq text (lineStart text r.checkbox.start), ← lineStop_eq text r.checkbox.start,
      h2.1, h2.2]
  have hcb_len : r.checkbox.stop = r.checkbox.start + 3 := by
    simp [hbox]
  have hspan_le : t.span.start ≤ t.span.stop := by omega
  unfold cutEdit
  cases text[t.span.start - 1]? with
  | none =>
    simp only [List.all_nil, and_true]
    exact ⟨by omega, hspan_le, by omega⟩
  | some prev =>
    cases text[t.span.stop]? with
    | none =>
      cases hb : isBlank prev <;> simp [hb] <;> exact ⟨by omega, by omega, by omega⟩
    | some next =>
      cases hb : isBlank prev && (isBlank next || isEol next) <;> simp [hb] <;>
        exact ⟨by omega, by omega, by omega⟩

theorem cutEdit_pairwise {text : Bytes} {ts : List Token}
    (htoks : ∀ t ∈ ts, tokenOk text t = true)
    (hpw : ts.Pairwise (fun a b => a.span.stop ≤ b.span.start)) :
    (ts.map (cutEdit text)).Pairwise (fun a b => a.span.stop ≤ b.span.start) := by
  rw [List.pairwise_map]
  refine hpw.imp_of_mem (fun {a b} ha hb hle => ?_)
  have hta := tokenOk_bounds (htoks a ha)
  have hspan_a : text[a.span.stop - 1]? = some 41 := by
    have : a.span.stop - 1 = a.arg.stop := by omega
    rw [this]
    exact hta.2.2.2.2.2
  have hcut_a : (cutEdit text a).span.stop = a.span.stop := by
    unfold cutEdit
    cases text[a.span.start - 1]? with
    | none => rfl
    | some prev =>
      cases text[a.span.stop]? with
      | none => cases hb : isBlank prev <;> simp [hb]
      | some next => cases hb : (isBlank prev && (isBlank next || isEol next)) <;> simp [hb]
  rw [hcut_a]
  unfold cutEdit
  cases hprev : text[b.span.start - 1]? with
  | none => exact hle
  | some prev =>
    have hsub : isBlank prev = true → a.span.stop ≤ b.span.start - 1 := by
      intro hblank
      by_cases heq : a.span.stop = b.span.start
      · rw [← heq, hspan_a] at hprev
        cases hprev
        simp [isBlank] at hblank
      · omega
    cases text[b.span.stop]? with
    | none =>
      cases hb' : isBlank prev with
      | true => simp [hb']; exact hsub hb'
      | false => simp [hb']; exact hle
    | some next =>
      cases hb' : isBlank prev && (isBlank next || isEol next) with
      | true =>
        simp [hb']
        simp only [Bool.and_eq_true] at hb'
        exact hsub hb'.1
      | false => simp [hb']; exact hle

set_option warningAsError false in
theorem set_tokens_insideLine {path : Nat} {text : Bytes} {r : TaskSyntax} {new : Task} {a : Action}
    {edits : List Splice} (ok : lineOk text r = true) (hset : setsTokens a = true)
    (hed : edits ∈ permitted text r (taskOf path text r) new a) :
    insideLine text (r.lineStart text) edits = true := by
  sorry

theorem permitted_insideLine {parse : Parser} {path : Nat} {text : Bytes} {e : Entry}
    {today : Date} {a : Action} {new : Task} {edits : List Splice}
    (he : e ∈ entriesOf parse path text) (ok : lineOk text e.source = true)
    (hnew : new ∈ outcomes e today a) (hed : edits ∈ permitted text e.source e.task new a) :
    insideLine text e.offset edits = true := by
  obtain ⟨r, _, rfl⟩ := List.mem_map.1 he
  have hbox : r.checkbox.stop ≤ r.lineStop text ∧ r.lineStop text ≤ text.length := box_inside ok
  have hstop_eq : lineStop text (r.lineStart text) = r.lineStop text := by
    show lineStop text (lineStart text r.checkbox.start) = lineStop text r.checkbox.start
    have h1 := isLineAt_everywhere text r.checkbox.start
    have h2 := isLineAt_is_lineAt h1
    rw [← lineStop_eq text (lineStart text r.checkbox.start), ← lineStop_eq text r.checkbox.start,
      h2.1, h2.2]
  have hline : r.lineStart text ≤ r.checkbox.start := by
    obtain ⟨⟨before, after, htxt, hcb⟩, _, _⟩ := (checks_an_open_task_line text r).1 ok
    have := lineStart_le text r.checkbox.start
    have hlen : r.checkbox.start ≤ text.length := by
      have := congrArg List.length htxt
      simp [hcb] at this ⊢
      omega
    simp [TaskSyntax.lineStart] at this ⊢
    omega
  have hcb_len : r.checkbox.stop = r.checkbox.start + 3 := by
    obtain ⟨⟨_, _, _, hcb⟩, _, _⟩ := (checks_an_open_task_line text r).1 ok
    simp [hcb]
  have hoff : (entryOf path text r).offset = r.lineStart text := rfl
  rw [hoff]
  have hmark : ∀ m : UInt8, m ≠ 10 → m ≠ 13 → insideLine text (r.lineStart text) [markAs r m] = true := by
    intro m h10 h13
    simp only [insideLine, markAs, List.isEmpty_cons, Bool.not_false, List.all_cons, List.all_nil,
      Bool.and_true, List.pairwise_singleton, decide_true, Bool.true_and, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true']
    have hbox1 : r.checkbox.stop ≤ r.lineStop text := hbox.1
    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by simp [isEol, h10, h13]⟩
  have htok_in : ∀ t ∈ r.lineTokens text, ∀ d : Date,
      r.lineStart text < t.arg.start ∧ t.arg.start ≤ t.arg.stop ∧
      t.arg.stop ≤ lineStop text (r.lineStart text) ∧
      (formatDate d).all (fun b => !isEol b) = true := by
    intro t ht d
    obtain ⟨_, htoks, _⟩ := (checks_an_open_task_line text r).1 ok
    have hholds := (List.mem_filter.1 ht).2
    simp only [TaskSyntax.holds, Bool.and_eq_true, decide_eq_true_eq] at hholds
    have htok := tokenOk_bounds (htoks t (List.mem_filter.1 ht).1 hholds.1 hholds.2)
    exact ⟨by omega, htok.2.2.2.2.1, by omega, formatDate_no_eol d⟩
  have hsched_in : ∀ (d : Date), ∀ x ∈ schedEdits text r (entryOf path text r).task d,
      r.lineStart text < x.span.start ∧ x.span.start ≤ x.span.stop ∧
      x.span.stop ≤ lineStop text (r.lineStart text) ∧ x.put.all (fun b => !isEol b) = true := by
    intro d x hx
    unfold schedEdits at hx
    split at hx
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      have ht' := (List.mem_filter.1 (List.mem_of_mem_take ht)).1
      exact htok_in t ht' d
    · obtain ⟨at_, hat, rfl⟩ := List.mem_map.1 hx
      have hbox1 : r.checkbox.stop ≤ r.lineStop text := hbox.1
      rcases List.mem_append.1 hat with h1 | h2
      · rw [one_place_at_the_end text r hbox.1 hbox.2, List.mem_singleton] at h1
        subst h1
        have hle1 : r.checkbox.stop ≤ lineEnd text r := by simp [lineEnd]
        have hle2 : lineEnd text r ≤ r.lineStop text := by
          simp only [lineEnd]
          have := slice_length text (a := r.checkbox.stop) (b := r.lineStop text) hbox.2
          omega
        exact ⟨by show r.lineStart text < lineEnd text r; omega, Nat.le_refl _,
          by rw [hstop_eq]; exact hle2, schedText_no_eol d⟩
      · rw [List.mem_singleton] at h2
        subst h2
        exact ⟨by show r.lineStart text < r.checkbox.stop; omega, Nat.le_refl _,
          by rw [hstop_eq]; exact hbox1, schedText_no_eol d⟩
  have hdue_in : ∀ (d : Date), ∀ y ∈ dueEdits text r d,
      r.lineStart text < y.span.start ∧ y.span.start ≤ y.span.stop ∧
      y.span.stop ≤ lineStop text (r.lineStart text) ∧ y.put.all (fun b => !isEol b) = true := by
    intro d y hy
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
    have ht' := (List.mem_filter.1 (List.mem_of_mem_take ht)).1
    exact htok_in t ht' d
  have hone_in : ∀ s : Splice,
      r.lineStart text < s.span.start ∧ s.span.start ≤ s.span.stop ∧
      s.span.stop ≤ lineStop text (r.lineStart text) ∧ s.put.all (fun b => !isEol b) = true →
      insideLine text (r.lineStart text) [s] = true := by
    rintro s ⟨h1, h2, h3, h4⟩
    simp [insideLine, h1, h2, h3, h4]
  have hdoes := acted hnew
  change edits ∈ permitted text r (entryOf path text r).task new a at hed
  cases a with
  | setRepeat _ _ => exact set_tokens_insideLine ok rfl hed
  | setDue _ => exact set_tokens_insideLine ok rfl hed
  | cancel =>
    simp only [permitted, List.mem_singleton] at hed
    subst hed
    exact hmark 45 (by decide) (by decide)
  | defer d =>
    simp only [permitted, List.mem_map, List.mem_flatMap, Option.mem_toList] at hed
    obtain ⟨x, ⟨sd, _, hx⟩, rfl⟩ := hed
    exact hone_in x (hsched_in sd x hx)
  | deferDay =>
    simp only [permitted, List.mem_map, List.mem_flatMap, Option.mem_toList] at hed
    obtain ⟨x, ⟨sd, _, hx⟩, rfl⟩ := hed
    exact hone_in x (hsched_in sd x hx)
  | removeInvalid =>
    simp only [permitted, List.mem_map] at hed
    obtain ⟨t, ht, rfl⟩ := hed
    have ht' := (List.mem_filter.1 (List.mem_of_mem_take ht)).1
    exact hone_in _ (cutEdit_in_line ok ht')
  | removeRepeat =>
    simp only [permitted, List.mem_singleton] at hed
    subst hed
    have hne : meaningTokens text r Meaning.isRepeat ≠ [] := by
      simp only [applyAction] at hdoes
      split at hdoes
      · rename_i hpast
        have hfl := (repeat_flag_is_one_step_past_max_proof parse path text (entryOf path text r) he).1 hpast
        obtain ⟨rule, hrule, _⟩ := hfl
        have hrep : (entryOf path text r).task.rule = (repeatTokens text r).head?.map (·.2) := rfl
        rw [hrep] at hrule
        rw [← repeat_tokens]
        cases hr : repeatTokens text r with
        | nil => simp [hr] at hrule
        | cons x xs => simp
      · cases hdoes
    obtain ⟨_, htoks, hpw⟩ := (checks_an_open_task_line text r).1 ok
    have htoks_bool : ∀ t ∈ meaningTokens text r Meaning.isRepeat, tokenOk text t = true := by
      intro t ht
      have hlt := (List.mem_filter.1 ht).1
      have hholds := (List.mem_filter.1 hlt).2
      simp only [TaskSyntax.holds, Bool.and_eq_true, decide_eq_true_eq] at hholds
      exact htoks t (List.mem_filter.1 hlt).1 hholds.1 hholds.2
    have hpw_rep : (meaningTokens text r Meaning.isRepeat).Pairwise (fun a b => a.span.stop ≤ b.span.start) :=
      hpw.filter _
    have hmap_ne : !((meaningTokens text r Meaning.isRepeat).map (cutEdit text)).isEmpty = true := by
      cases hm : meaningTokens text r Meaning.isRepeat with
      | nil => exact absurd hm hne
      | cons _ _ => rfl
    simp only [insideLine, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hmap_ne, List.all_eq_true.2 (fun s hs => ?_)⟩, cutEdit_pairwise htoks_bool hpw_rep⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    have hc := cutEdit_in_line ok (List.mem_filter.1 ht).1
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hc.1, hc.2.1⟩, hc.2.2.1⟩, hc.2.2.2⟩
  | done =>
    simp only [permitted] at hed
    split at hed
    · simp only [List.mem_singleton] at hed
      subst hed
      exact hmark 120 (by decide) (by decide)
    · cases hs : new.sched <;> cases hd : new.due <;> simp only [hs, hd] at hed
      · cases hed
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hed
        exact hone_in y (hdue_in _ y hy)
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hed
        exact hone_in x (hsched_in _ x hx)
      · obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hed
        obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hy
        have hxin := hsched_in _ x hx
        have hyin := hdue_in _ y hy'
        obtain ⟨t2, ht2, rfl⟩ := List.mem_map.1 hy'
        have ht2_mem := List.mem_of_mem_take ht2
        have ht2_line := (List.mem_filter.1 ht2_mem).1
        have ht2_due := (List.mem_filter.1 ht2_mem).2
        obtain ⟨_, htoks, hpw⟩ := (checks_an_open_task_line text r).1 ok
        have hdisj : x.span.stop ≤ t2.arg.start ∨ t2.arg.stop ≤ x.span.start := by
          unfold schedEdits at hx
          split at hx
          · obtain ⟨t1, ht1, rfl⟩ := List.mem_map.1 hx
            have ht1_mem := List.mem_of_mem_take ht1
            have ht1_line := (List.mem_filter.1 ht1_mem).1
            have ht1_sched := (List.mem_filter.1 ht1_mem).2
            have hne12 : t1 ≠ t2 := by
              rintro rfl
              cases hm : meaning text t1 with
              | none => simp [hm] at ht1_sched
              | some m => cases m <;> simp [hm, Meaning.isSched, Meaning.isDue] at ht1_sched ht2_due
            have hholds1 := (List.mem_filter.1 ht1_line).2
            simp only [TaskSyntax.holds, Bool.and_eq_true, decide_eq_true_eq] at hholds1
            have hholds2 := (List.mem_filter.1 ht2_line).2
            simp only [TaskSyntax.holds, Bool.and_eq_true, decide_eq_true_eq] at hholds2
            have htok1 := tokenOk_bounds (htoks t1 (List.mem_filter.1 ht1_line).1 hholds1.1 hholds1.2)
            have htok2 := tokenOk_bounds (htoks t2 (List.mem_filter.1 ht2_line).1 hholds2.1 hholds2.2)
            have hord : t1.span.stop ≤ t2.span.start ∨ t2.span.stop ≤ t1.span.start := by
              have : ∀ l : List Token, l.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
                  t1 ∈ l → t2 ∈ l → t1 ≠ t2 → t1.span.stop ≤ t2.span.start ∨ t2.span.stop ≤ t1.span.start := by
                intro l hl
                induction hl with
                | nil => intro h1; cases h1
                | cons hhead _ ih =>
                  intro h1 h2 hne
                  rcases List.mem_cons.1 h1 with rfl | h1' <;> rcases List.mem_cons.1 h2 with rfl | h2'
                  · exact absurd rfl hne
                  · exact Or.inl (hhead t2 h2')
                  · exact Or.inr (hhead t1 h1')
                  · exact ih h1' h2' hne
              exact this _ hpw ht1_line ht2_line hne12
            have htok1_1 := htok1.1; have htok1_2 := htok1.2.1; have htok1_3 := htok1.2.2.1
            have htok1_4 := htok1.2.2.2.1; have htok1_5 := htok1.2.2.2.2.1
            have htok2_1 := htok2.1; have htok2_2 := htok2.2.1; have htok2_3 := htok2.2.2.1
            have htok2_4 := htok2.2.2.2.1; have htok2_5 := htok2.2.2.2.2.1
            show t1.arg.stop ≤ t2.arg.start ∨ t2.arg.stop ≤ t1.arg.start
            omega
          · obtain ⟨at_, hat, rfl⟩ := List.mem_map.1 hx
            have hholds2 := (List.mem_filter.1 ht2_line).2
            simp only [TaskSyntax.holds, Bool.and_eq_true, decide_eq_true_eq] at hholds2
            have htok2 := tokenOk_bounds (htoks t2 (List.mem_filter.1 ht2_line).1 hholds2.1 hholds2.2)
            rcases List.mem_append.1 hat with h1 | h2
            · rw [one_place_at_the_end text r hbox.1 hbox.2, List.mem_singleton] at h1
              subst h1
              have hnonblank : t2.arg.stop < lineEnd text r := by
                by_cases hlt : t2.arg.stop < lineEnd text r
                · exact hlt
                · exfalso
                  have hlt2 : t2.arg.stop < r.lineStop text := by omega
                  have hblank := blank_tail (slice text ⟨r.checkbox.stop, r.lineStop text⟩)
                    (t2.arg.stop - r.checkbox.stop) (by simp only [lineEnd] at hlt; omega)
                    (by rw [slice_length text hbox.2]; omega)
                  obtain ⟨c, hc, hcb⟩ := hblank
                  have hbyte := slice_reads_the_bytes_of_the_span text ⟨r.checkbox.stop, r.lineStop text⟩
                    (t2.arg.stop - r.checkbox.stop)
                  simp only at hbyte
                  have hge : r.checkbox.stop ≤ t2.arg.stop := by
                    have := htok2.1; have := htok2.2.1; have := htok2.2.2.2.1; have := htok2.2.2.2.2.1; omega
                  rw [ite_eq_left (by omega), show r.checkbox.stop + (t2.arg.stop - r.checkbox.stop) = t2.arg.stop by omega,
                    hc, htok2.2.2.2.2.2] at hbyte
                  cases hbyte
                  simp [isBlank] at hcb
              exact Or.inr (by dsimp only; omega)
            · rw [List.mem_singleton] at h2
              subst h2
              have := htok2.1; have := htok2.2.1; have := htok2.2.2.2.1
              exact Or.inl (by dsimp only; omega)
        have ht2_strict : t2.arg.start < t2.arg.stop := by
          cases hm : meaning text t2 with
          | none => simp [hm] at ht2_due
          | some m =>
            cases m with
            | due d =>
              have hparse : parseDate (slice text t2.arg) = some d := by
                unfold meaning at hm
                dsimp only at hm
                split at hm
                · cases hp : parseDate (slice text t2.arg) <;> simp [hp] at hm
                · split at hm
                  · cases hp : parseDate (slice text t2.arg) with
                    | none => simp [hp] at hm
                    | some d' => simp [hp] at hm; rw [← hm]
                  · split at hm
                    · cases hp : parseInterval (slice text t2.arg) <;> simp [hp] at hm
                    · split at hm
                      · cases hp : parseInterval (slice text t2.arg) <;> simp [hp] at hm
                      · cases hm
              obtain ⟨_, _, _, _, _, _, _, _, _, _, harg, _⟩ := (reads_year_month_day _ d).1 hparse
              have hlen := congrArg List.length harg
              have hlen2 : (slice text t2.arg).length ≤ t2.arg.stop - t2.arg.start := by
                simp only [slice, List.length_take, List.length_drop]
                exact Nat.min_le_left _ _
              simp only [List.length_cons, List.length_nil] at hlen
              omega
            | _ => simp [hm, Meaning.isDue] at ht2_due
        split
        · rename_i hle
          have h1 : x.span.stop ≤ t2.arg.start := by
            rcases hdisj with h | h
            · exact h
            · have hle' : x.span.start ≤ t2.arg.start := hle
              omega
          simp [insideLine, hxin.1, hxin.2.1, hxin.2.2.1, hxin.2.2.2,
            hyin.1, hyin.2.1, hyin.2.2.1, hyin.2.2.2, h1]
        · rename_i hgt
          have h1 : t2.arg.stop ≤ x.span.start := by
            rcases hdisj with h | h
            · have hxle : x.span.start ≤ x.span.stop := hxin.2.1
              have hgt' : ¬ x.span.start ≤ t2.arg.start := hgt
              omega
            · exact h
          simp [insideLine, hxin.1, hxin.2.1, hxin.2.2.1, hxin.2.2.2,
            hyin.1, hyin.2.1, hyin.2.2.1, hyin.2.2.2, h1]

theorem unchanged_unless_written_proof : UnchangedUnlessWritten run := by
  intro parse path file q
  have hrun := run_carries_out_the_request parse path file
  cases hutf : isUtf8 file with
  | false =>
    rw [hrun.1 hutf q]
    exact ⟨rfl, fun _ => rfl⟩
  | true =>
    cases q with
    | act s today a =>
      have hact := hrun.2.1 hutf s today a
      cases hloc : locate file (entriesOf parse path (bodyOf file)) s with
      | notFound => rw [hact.1 hloc]; exact ⟨rfl, fun _ => rfl⟩
      | ambiguous => rw [hact.2.1 hloc]; exact ⟨rfl, fun _ => rfl⟩
      | found e =>
        have he := hact.2.2 e hloc
        cases ha : actOn true true [e.task] today e.task.loc a with
        | refused why => rw [he.1 why ha]; exact ⟨rfl, fun _ => rfl⟩
        | updated new =>
          have hw := he.2 new ha
          let cands := if lineOk (bodyOf file) e.source then plans (bodyOf file) e.source e.task new a else []
          let safe := fun edits => insideLine (bodyOf file) e.offset edits &&
            faithful parse path (bodyOf file) e (reflag new) edits
          cases hf : cands.find? safe with
          | none =>
            have hnone := List.find?_eq_none.1 hf
            rw [hw.2 (fun edits hm => Bool.eq_false_iff.2 (hnone edits hm))]
            exact ⟨rfl, fun _ => rfl⟩
          | some edits =>
            obtain ⟨pre, post, hsplit, hpre, hok⟩ := (find_first safe cands edits).1 hf
            rw [hw.1 pre edits post hsplit hpre hok]
            exact ⟨rfl, fun h => by simp [Verdict.isWritten] at h⟩
    | undo rc =>
      have hundo := hrun.2.2 hutf rc
      cases hp : rc.place (bodyOf file) with
      | none => rw [hundo.1 hp]; exact ⟨rfl, fun _ => rfl⟩
      | some at_ =>
        have hat := hundo.2 at_ hp
        cases hf : (entriesOf parse path (bodyOf file)).filter (fun e => e.offset == at_) with
        | nil => rw [hat.1 (by simp [hf])]; exact ⟨rfl, fun _ => rfl⟩
        | cons e rest =>
          cases rest with
          | cons e2 rest2 => rw [hat.1 (by simp [hf])]; exact ⟨rfl, fun _ => rfl⟩
          | nil =>
            have hw := hat.2 e hf
            let edits := rc.back.map (slide rc.offset at_)
            cases hs : insideLine (bodyOf file) e.offset edits &&
                faithful parse path (bodyOf file) e { rc.task with loc := e.task.loc } edits with
            | false =>
              rw [hw.2 (fun x hx => by rw [List.mem_singleton.1 hx]; exact hs)]
              exact ⟨rfl, fun _ => rfl⟩
            | true =>
              rw [hw.1 [] edits [] rfl (fun _ h => nomatch h) hs]
              exact ⟨rfl, fun h => by simp [Verdict.isWritten] at h⟩

theorem run_written_facts {parse : Parser} {path : Nat} {file : Bytes} {q : Request} {x : Written}
    (hw : (run parse path file q).verdict = .written x) :
    isUtf8 file = true ∧ (run parse path file q).base = file ∧
    ∃ e ∈ entriesOf parse path (bodyOf file), ∃ new : Task, ∃ edits : List Splice,
      IsTarget parse path file q e ∧
      insideLine (bodyOf file) e.offset edits = true ∧
      faithful parse path (bodyOf file) e new edits = true ∧
      (run parse path file q).file = bomOf file ++ splice (bodyOf file) edits ∧
      x = ⟨hull edits, entriesOf parse path (splice (bodyOf file) edits),
        ⟨splice (bodyOf file) edits, e.offset, e.task, invert (bodyOf file) 0 0 edits⟩⟩ ∧
      match q with
      | .act _ today a =>
        lineOk (bodyOf file) e.source = true ∧
        ∃ new0 ∈ outcomes e today a, new = reflag new0 ∧
        edits ∈ permitted (bodyOf file) e.source e.task new0 a ∧
        (permitted (bodyOf file) e.source e.task new0 a).find?
          (faithful parse path (bodyOf file) e (reflag new0)) = some edits
      | .undo rc =>
        rc.place (bodyOf file) = some e.offset ∧
        (entriesOf parse path (bodyOf file)).filter (fun o => o.offset == e.offset) = [e] ∧
        new = { rc.task with loc := e.task.loc } ∧
        edits = rc.back.map (slide rc.offset e.offset) := by
  have hrun := run_carries_out_the_request parse path file
  cases hutf : isUtf8 file with
  | false => rw [hrun.1 hutf q] at hw; cases hw
  | true =>
    cases q with
    | act s today a =>
      have hact := hrun.2.1 hutf s today a
      cases hloc : locate file (entriesOf parse path (bodyOf file)) s with
      | notFound => rw [hact.1 hloc] at hw; cases hw
      | ambiguous => rw [hact.2.1 hloc] at hw; cases hw
      | found e =>
        have hist := (follows_locate_rule_proof file (entriesOf parse path (bodyOf file)) s).1 e |>.1 hloc
        have he := hist.1
        have hfound := hact.2.2 e hloc
        cases ha : actOn true true [e.task] today e.task.loc a with
        | refused why => rw [hfound.1 why ha] at hw; cases hw
        | updated new0 =>
          have hcom := hfound.2 new0 ha
          have hnew0 : new0 ∈ outcomes e today a := by simp [outcomes, ha, accepted]
          cases hok : lineOk (bodyOf file) e.source with
          | false =>
            have hab := hcom.2 (fun _ h => by simp [hok] at h)
            rw [hab] at hw; cases hw
          | true =>
            have hplans : plans (bodyOf file) e.source e.task new0 a =
                permitted (bodyOf file) e.source e.task new0 a :=
              plans_the_permitted_edits parse path (bodyOf file) e he hok today a new0 hnew0
            let cands := permitted (bodyOf file) e.source e.task new0 a
            let safe := fun edits => insideLine (bodyOf file) e.offset edits &&
              faithful parse path (bodyOf file) e (reflag new0) edits
            cases hfind : cands.find? safe with
            | none =>
              have hnone := List.find?_eq_none.1 hfind
              have hab := hcom.2 (fun edits hm => by
                simp only [hok, ite_true, hplans] at hm
                exact Bool.eq_false_iff.2 (hnone edits hm))
              rw [hab] at hw; cases hw
            | some edits =>
              obtain ⟨pre, post, hsplit, hpre, hsafe⟩ := (find_first safe cands edits).1 hfind
              have hres := hcom.1 pre edits post (by simp only [hok, ite_true, hplans]; exact hsplit) hpre hsafe
              have hx : x = ⟨hull edits, entriesOf parse path (splice (bodyOf file) edits),
                  ⟨splice (bodyOf file) edits, e.offset, e.task, invert (bodyOf file) 0 0 edits⟩⟩ := by
                rw [hres] at hw; exact Verdict.written.inj hw.symm
              have hsafe' := hsafe
              simp only [safe, Bool.and_eq_true] at hsafe'
              obtain ⟨hin, hfaith⟩ := hsafe'
              have hmem : edits ∈ cands := by rw [hsplit]; simp
              have hfind_faith : cands.find? (faithful parse path (bodyOf file) e (reflag new0)) = some edits := by
                refine (find_first (faithful parse path (bodyOf file) e (reflag new0)) cands edits).2 ⟨pre, post, hsplit, fun o ho => ?_, hfaith⟩
                have ho_mem : o ∈ cands := by rw [hsplit]; exact List.mem_append_left _ ho
                have hino := permitted_insideLine he hok hnew0 ho_mem
                have hpo := hpre o ho
                simp [safe, hino] at hpo
                exact hpo
              refine ⟨rfl, by rw [hres], e, he, reflag new0, edits, hist, hin, hfaith,
                by rw [hres], hx, hok, new0, hnew0, rfl, hmem, hfind_faith⟩
    | undo rc =>
      have hundo := hrun.2.2 hutf rc
      cases hp : rc.place (bodyOf file) with
      | none => rw [hundo.1 hp] at hw; cases hw
      | some at_ =>
        have hat := hundo.2 at_ hp
        cases hf : (entriesOf parse path (bodyOf file)).filter (fun o => o.offset == at_) with
        | nil => rw [hat.1 (by simp [hf])] at hw; cases hw
        | cons e rest =>
          cases rest with
          | cons e2 rest2 => rw [hat.1 (by simp [hf])] at hw; cases hw
          | nil =>
            have hmem_f : e ∈ (entriesOf parse path (bodyOf file)).filter (fun o => o.offset == at_) := by
              rw [hf]; simp
            obtain ⟨he, hoff_b⟩ := List.mem_filter.1 hmem_f
            have hoff : e.offset = at_ := beq_iff_eq.1 hoff_b
            subst hoff
            have hcom := hat.2 e hf
            let edits := rc.back.map (slide rc.offset e.offset)
            cases hsafe : insideLine (bodyOf file) e.offset edits &&
                faithful parse path (bodyOf file) e { rc.task with loc := e.task.loc } edits with
            | false =>
              have hab := hcom.2 (fun z hz => by rw [List.mem_singleton.1 hz]; exact hsafe)
              rw [hab] at hw; cases hw
            | true =>
              have hres := hcom.1 [] edits [] rfl (fun _ h => nomatch h) hsafe
              have hx : x = ⟨hull edits, entriesOf parse path (splice (bodyOf file) edits),
                  ⟨splice (bodyOf file) edits, e.offset, e.task, invert (bodyOf file) 0 0 edits⟩⟩ := by
                rw [hres] at hw; exact Verdict.written.inj hw.symm
              have hsafe' := hsafe
              simp only [Bool.and_eq_true] at hsafe'
              obtain ⟨hin, hfaith⟩ := hsafe'
              have htarg : IsTarget parse path file (.undo rc) e :=
                (place_eq_some_iff_spots rc (bodyOf file) e.offset).1 hp
              refine ⟨rfl, by rw [hres], e, he, { rc.task with loc := e.task.loc }, edits, htarg,
                hin, hfaith, by rw [hres], hx, hp, hf, rfl, rfl⟩

theorem bom_append_body (file : Bytes) : bomOf file ++ bodyOf file = file := by
  by_cases hpre : bom.isPrefixOf file = true
  · have hbf : bomOf file = bom := by simp [bomOf, hpre]
    obtain ⟨t, rfl⟩ := List.isPrefixOf_iff_prefix.1 hpre
    simp [bodyOf, hbf]
  · have hbf : bomOf file = [] := by simp [bomOf, hpre]
    simp [bodyOf, hbf]

theorem onlyLineChanges_of_insideLine {file : Bytes} {offset : Nat} {line : Bytes}
    {edits : List Splice} (hline : IsLineAt (bodyOf file) offset line)
    (hin : insideLine (bodyOf file) offset edits = true) :
    OnlyLineChanges file (bomOf file ++ splice (bodyOf file) edits) offset line := by
  have hinside := (insideLine_stays_inside_the_line (bodyOf file) offset edits).2 hin
  obtain ⟨tail, hno_eol, hsplice⟩ := hinside
  have hno_eol_tail : tail.all (fun b => !isEol b) = true := (noLineEnding_iff tail).2 hno_eol
  have hstop_eq : lineStop (bodyOf file) offset = offset + line.length := by
    have h1 := isLineAt_is_lineAt hline
    rw [← lineStop_eq (bodyOf file) offset, h1.1, h1.2]
  rw [hstop_eq] at hsplice
  obtain ⟨hne, hwithin, _⟩ := (insideLine_stays_inside_the_line (bodyOf file) offset edits).1.1 hin
  obtain ⟨ed0, hed0⟩ := List.exists_mem_of_ne_nil edits hne
  have hpos : 0 < line.length := by
    have := hwithin ed0 hed0
    omega
  cases hline_c : line with
  | nil => simp [hline_c] at hpos
  | cons c0 lrest =>
    have hc0_not_eol : (!isEol c0) = true := by
      have h1 := hline.2.2.1
      rw [hline_c] at h1
      simp only [List.all_cons, Bool.and_eq_true] at h1
      exact h1.1
    have htake1 : (bodyOf file).take (offset + 1) = (bodyOf file).take offset ++ [c0] := by
      conv => lhs; rw [hline.2.1, hline_c]
      have hlen : ((bodyOf file).take offset).length = offset := by
        rw [List.length_take, Nat.min_eq_left hline.1]
      rw [List.append_assoc, List.take_append, hlen, List.take_of_length_le (by omega),
        show offset + 1 - offset = 1 by omega]
      simp
    have hsplice' : splice (bodyOf file) edits =
        (bodyOf file).take offset ++ (c0 :: tail) ++ (bodyOf file).drop (offset + (c0 :: lrest).length) := by
      rw [hsplice, hline_c, htake1]
      simp [List.append_assoc]
    have hno_eol_all : (c0 :: tail).all (fun b => !isEol b) = true := by
      simp [hc0_not_eol, hno_eol_tail]
    have hstart : file.take ((bomOf file).length + offset) =
        bomOf file ++ (bodyOf file).take offset := by
      conv => lhs; arg 2; rw [← bom_append_body file]
      rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    have hdrop_file : file.drop ((bomOf file).length + offset + (c0 :: lrest).length) =
        (bodyOf file).drop (offset + (c0 :: lrest).length) := by
      conv => lhs; arg 2; rw [← bom_append_body file]
      rw [show (bomOf file).length + offset + (c0 :: lrest).length =
          (bomOf file).length + (offset + (c0 :: lrest).length) by omega,
        List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _), List.nil_append, Nat.add_sub_cancel_left]
    have hdrop_next : (bomOf file ++ splice (bodyOf file) edits).drop ((bomOf file).length + offset) =
        (c0 :: tail) ++ (bodyOf file).drop (offset + (c0 :: lrest).length) := by
      rw [hsplice', List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _), List.nil_append,
        Nat.add_sub_cancel_left, List.append_assoc,
        List.drop_left' (by rw [List.length_take, Nat.min_eq_left hline.1])]
    have htw : ((c0 :: tail) ++ (bodyOf file).drop (offset + (c0 :: lrest).length)).takeWhile
        (fun b => !isEol b) = c0 :: tail := by
      rw [List.takeWhile_append_of_pos (fun c hc => List.all_eq_true.1 hno_eol_all c hc)]
      cases hd : (bodyOf file).drop (offset + (c0 :: lrest).length) with
      | nil => simp
      | cons c rest =>
        have hnext := hline.2.2.2.1
        rw [hline_c, hd] at hnext
        simp at hnext
        simp [hnext]
    refine ⟨by rwa [← hline_c], ?_⟩
    rw [hdrop_next, htw, hstart, hdrop_file, hsplice']
    simp [List.append_assoc]

theorem only_the_target_line_changes_proof : OnlyTheTargetLineChanges run := by
  intro parse path file q hw
  cases hv : (run parse path file q).verdict with
  | aborted _ => rw [hv] at hw; cases hw
  | refused _ => rw [hv] at hw; cases hw
  | written x =>
    obtain ⟨_, _, e, he, _, edits, htarg, hin, _, hfile, _, hq⟩ := run_written_facts hv
    refine ⟨e, he, htarg, ?_⟩
    rw [hfile]
    have hline_eq : lineOf q = e.line := by
      cases q with
      | act s today a => exact htarg.2.1.1.symm
      | undo rc =>
        have hst := (place_finds_where_the_line_stands rc (bodyOf file)).1 e.offset hq.1
        have h1 := isLineAt_is_lineAt hst.1
        have h2 := isLineAt_is_lineAt (entry_line he)
        show lineAt rc.text rc.offset = e.line
        rw [← h1.2, h2.2]
    rw [hline_eq]
    exact onlyLineChanges_of_insideLine (entry_line he) hin

theorem outcomes_open {e : Entry} {today : Date} {a : Action} {new : Task}
    (h : new ∈ outcomes e today a) : e.task.status = .open_ := by
  unfold outcomes at h
  simp only [actOn, List.find?_cons, beq_self_eq_true] at h
  split at h
  · simp [accepted] at h
  · rename_i hopen
    cases hs : e.task.status <;> simp [hs] at hopen ⊢

theorem never_lands_on_another_copy_proof : NeverLandsOnAnotherCopy run := by
  intro parse path held file today a clicked hclicked
  dsimp only
  intro hw
  cases hv : (run parse path file (.act (storedAt held clicked.offset) today a)).verdict with
  | aborted _ => rw [hv] at hw; cases hw
  | refused _ => rw [hv] at hw; cases hw
  | written x =>
    obtain ⟨_, _, e, he, _, edits, htarg, hin, _, hfile, _, hok, new0, hnew0, _, _, _⟩ :=
      run_written_facts hv
    have hline_clicked : (storedAt held clicked.offset).line = clicked.line := by
      simp [storedAt, (isLineAt_is_lineAt (entry_line hclicked)).2]
    have he_line : e.line = clicked.line := htarg.2.1.1.trans hline_clicked
    have hstatus : e.source.status = .open_ := by
      have hst := outcomes_open hnew0
      have hread := ((reads_every_task parse path (bodyOf file)).2 e he).2.1
      rw [← hread, hst]
    refine ⟨e, he, ?_, hstatus, fun hsame => ?_, fun hdiff => ?_⟩
    · rw [hfile, ← he_line]
      exact onlyLineChanges_of_insideLine (entry_line he) hin
    · subst hsame
      have hcand_clicked : Candidate file (storedAt file clicked.offset) clicked :=
        ⟨hline_clicked.symm, fun _ => rfl⟩
      exact only_one htarg.2.2.1 he (decide_eq_true htarg.2.1) hclicked (decide_eq_true hcand_clicked)
    · have huniq := htarg.2.2.2 hdiff
      rw [hline_clicked] at huniq
      exact huniq

theorem touches_only_checkbox_and_tokens_proof : TouchesOnlyCheckboxAndTokens run := by
  intro parse path file s today a hw
  cases hv : (run parse path file (.act s today a)).verdict with
  | aborted _ => rw [hv] at hw; cases hw
  | refused _ => rw [hv] at hw; cases hw
  | written x =>
    obtain ⟨_, _, e, he, _, edits, htarg, _, _, hfile, _, hok, new0, hnew0, _, hmem, hfind⟩ :=
      run_written_facts hv
    exact ⟨e, he, htarg, hok, new0, hnew0, edits, hmem, hfind, hfile⟩

theorem bodyOf_bom_append {file text : Bytes} (h : bomOf text = bomOf (bodyOf file)) :
    bodyOf (bomOf file ++ text) = text := by
  by_cases hpre : bom.isPrefixOf file = true
  · have hbf : bomOf file = bom := by simp [bomOf, hpre]
    rw [hbf]
    have hpre' : bom.isPrefixOf (bom ++ text) = true := by simp [bom, List.isPrefixOf]
    simp [bodyOf, bomOf, hpre']
  · have hbf : bomOf file = [] := by simp [bomOf, hpre]
    have hbd : bodyOf file = file := by simp [bodyOf, hbf]
    rw [hbd, hbf] at h
    rw [hbf, List.nil_append]
    simp [bodyOf, h]

theorem reparse_gives_the_acted_task_proof : ReparseGivesTheActedTask run := by
  intro parse path file s today a x hw
  obtain ⟨_, _, e, he, _, edits, htarg, hin, hfaith, hfile, _, _, new0, hnew0, rfl, _, _⟩ :=
    run_written_facts hw
  simp only [faithful, Bool.and_eq_true, decide_eq_true_eq] at hfaith
  obtain ⟨⟨⟨⟨_, hbom⟩, htext⟩, _⟩, hmap⟩ := hfaith
  have hbody : bodyOf (run parse path file (.act s today a)).file = splice (bodyOf file) edits := by
    rw [hfile]
    exact bodyOf_bom_append hbom
  have hstatus : e.task.status = .open_ := outcomes_open hnew0
  have hmem_map : ⟨reflag new0, lineAt (splice (bodyOf file) edits) e.offset⟩ ∈
      (entriesOf parse path (splice (bodyOf file) edits)).map (·.toFacts) := by
    rw [hmap]
    refine List.mem_map.2 ⟨e, he, ?_⟩
    simp
  obtain ⟨y, hy, hyfacts⟩ := List.mem_map.1 hmem_map
  have hytext : y.task.text = e.task.text := by
    have := congrArg (fun f : Facts => f.task.text) hyfacts
    simpa [htext] using this
  exact ⟨e, he, htarg, hstatus, new0, hnew0, y, by rwa [hbody], by rwa [hbody], hytext⟩

theorem everything_else_survives_proof : EverythingElseSurvives run := by
  intro parse path file q x hw
  obtain ⟨hutf, _, e, he, new, edits, htarg, hin, hfaith, hfile, hx, hq⟩ := run_written_facts hw
  simp only [faithful, Bool.and_eq_true, decide_eq_true_eq] at hfaith
  obtain ⟨⟨⟨⟨hutf_next, hbom⟩, _⟩, hmarks⟩, hmap⟩ := hfaith
  have hbody : bodyOf (run parse path file q).file = splice (bodyOf file) edits := by
    rw [hfile]
    exact bodyOf_bom_append hbom
  have hutf_file : isUtf8 (run parse path file q).file = true := by
    rw [hfile]
    obtain ⟨chars_next, hchars_next⟩ := (utf8_is_encoded_text _).1 hutf_next
    by_cases hpre : bom.isPrefixOf file = true
    · have hbf : bomOf file = bom := by simp [bomOf, hpre]
      rw [hbf]
      refine (utf8_is_encoded_text _).2 ⟨'\ufeff' :: chars_next, ?_⟩
      simp [bom, hchars_next, String.utf8EncodeChar]
    · have hbf : bomOf file = [] := by simp [bomOf, hpre]
      rw [hbf, List.nil_append]; exact hutf_next
  have hafter : x.after = entriesOf parse path (splice (bodyOf file) edits) := by rw [hx]
  have hlen : x.after.length = (entriesOf parse path (bodyOf file)).length := by
    have := congrArg List.length hmap
    simpa [hafter] using this
  have hnew_off : new.loc.offset = e.offset := by
    cases q with
    | act s today a =>
      obtain ⟨_, new0, hnew0, rfl, _, _⟩ := hq
      have hloc := AnthologyAgenda.applyAction_keeps_loc (acted hnew0)
      show new0.loc.offset = e.task.loc.offset
      rw [hloc]
    | undo rc =>
      obtain ⟨_, _, rfl, _⟩ := hq
      rfl
  refine ⟨e, he, htarg, hutf_file, by rwa [hbody], by rwa [hbody], hlen, fun p hp => ?_⟩
  rw [hafter] at hp
  have hzip_eq : ∀ {α β : Type} {l1 l2 : List α} {f1 f2 : α → β},
      l2.map f2 = l1.map f1 → ∀ p ∈ l1.zip l2, f2 p.2 = f1 p.1 := by
    intro α β l1
    induction l1 with
    | nil => intro l2 _ _ _ p hp; simp at hp
    | cons a as ih =>
      intro l2 f1 f2 hm p hp
      cases l2 with
      | nil => simp at hm
      | cons b bs =>
        simp only [List.map_cons, List.cons.injEq] at hm
        rcases List.mem_cons.1 hp with rfl | hrest
        · exact hm.1
        · exact ih hm.2 p hrest
  have hpf := hzip_eq hmap p hp
  by_cases hsame : p.1.offset = e.offset
  · rw [ite_eq_left hsame] at hpf ⊢
    have h1 := congrArg Facts.offset hpf
    simpa [Facts.offset, hnew_off] using h1
  · rw [ite_eq_right hsame] at hpf ⊢
    rwa [hbody]

theorem edit_is_exact_proof : EditIsExact run := by
  intro parse path file q x hw
  obtain ⟨_, hbase, e, he, new, edits, htarg, hin, hfaith, hfile, hx, hq⟩ := run_written_facts hw
  simp only [faithful, Bool.and_eq_true, decide_eq_true_eq] at hfaith
  obtain ⟨⟨⟨⟨_, hbom⟩, _⟩, _⟩, hmap⟩ := hfaith
  have hbody : bodyOf (run parse path file q).file = splice (bodyOf file) edits := by
    rw [hfile]
    exact bodyOf_bom_append hbom
  have hnew_off : new.loc.offset = e.offset := by
    cases q with
    | act s today a =>
      obtain ⟨_, new0, hnew0, rfl, _, _⟩ := hq
      have hloc := AnthologyAgenda.applyAction_keeps_loc (acted hnew0)
      show new0.loc.offset = e.task.loc.offset
      rw [hloc]
    | undo rc =>
      obtain ⟨_, _, rfl, _⟩ := hq
      rfl
  obtain ⟨hne, hwithin, hpw⟩ := (insideLine_stays_inside_the_line (bodyOf file) e.offset edits).1.1 hin
  have hown := entry_line he
  have hstop : lineStop (bodyOf file) e.offset = e.offset + e.line.length := by
    rw [← lineStop_eq, (isLineAt_is_lineAt hown).1, (isLineAt_is_lineAt hown).2]
  have hends : e.offset + e.line.length ≤ (bodyOf file).length := isLineAt_end_le hown
  obtain ⟨first, hfirst⟩ := Option.isSome_iff_exists.1 (List.isSome_head?.2 hne)
  obtain ⟨last, hlast⟩ : ∃ last, edits.getLast? = some last :=
    ⟨edits.getLast hne, List.getLast?_eq_some_getLast hne⟩
  have hfits : InOrderWithin (bodyOf file) edits := ⟨fun z hz => by have := hwithin z hz; omega, hpw⟩
  obtain ⟨hstart, hold, between, hblen, hsplice⟩ :=
    hull_covers_every_edit (bodyOf file) first last edits hfits hfirst hlast
  have ha := hwithin first (List.mem_of_mem_head? hfirst)
  have hb := hwithin last (List.mem_of_mem_getLast? hlast)
  have htotal := congrArg List.length hsplice
  simp only [List.length_append, List.length_take, List.length_drop] at htotal
  have htake : (splice (bodyOf file) edits).take (hull edits).start =
      (bodyOf file).take (hull edits).start := by
    rw [hstart, hsplice, List.append_assoc, List.take_left' (by simp; omega)]
  have hdrop : (splice (bodyOf file) edits).drop ((hull edits).start + (hull edits).newLen) =
      (bodyOf file).drop ((hull edits).start + (hull edits).oldLen) := by
    rw [hold, hsplice, List.drop_left' (by simp [hblen, hstart]; omega)]
  have hremap : (entriesOf parse path (bodyOf file)).map (fun y => (hull edits).remap y.offset) =
      (entriesOf parse path (splice (bodyOf file) edits)).map (fun y => some y.offset) := by
    have hmap_off := congrArg (List.map (fun f : Facts => some f.offset)) hmap
    simp only [List.map_map, Function.comp_def] at hmap_off
    rw [hmap_off]
    refine List.map_congr_left (fun y hy => ?_)
    obtain ⟨hbefore, _, _, _, hafter⟩ := remap_moves_positions (hull edits) y.offset
    by_cases hsame : y.offset = e.offset
    · rw [ite_eq_left hsame]
      have h1 := hbefore (by omega)
      rw [h1]
      show some y.offset = some new.loc.offset
      rw [hsame, hnew_off]
    · rw [ite_eq_right hsame]
      by_cases hlt : y.offset < e.offset
      · have h1 := hbefore (by omega)
        simp only [carried, hlt, ite_true]
        exact h1
      · have hbeyond := next_line_starts_later hown (entry_line hy) (by omega)
        have h1 := hafter (y.offset - last.span.stop) (by omega) (by omega)
        rw [h1]
        show some ((hull edits).start + (hull edits).newLen + (y.offset - last.span.stop)) =
          some (carried e.offset (bodyOf file).length (splice (bodyOf file) edits).length y.toFacts).offset
        have hmin : min first.span.start (bodyOf file).length = first.span.start := Nat.min_eq_left (by omega)
        have hlast_le : last.span.stop ≤ (bodyOf file).length := by omega
        have hlt_y : last.span.stop < y.offset := by omega
        rw [hmin, hblen] at htotal
        have hcar : (carried e.offset (bodyOf file).length (splice (bodyOf file) edits).length y.toFacts).offset =
            y.offset + (splice (bodyOf file) edits).length - (bodyOf file).length := by
          unfold carried
          rw [ite_eq_right hlt]
          rfl
        rw [hcar]
        congr 1
        omega
  refine ⟨hbase, e, by rwa [hbase], htarg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx]; dsimp; omega
  · rw [hx]; dsimp; omega
  · rw [hbase, hbody, hx]; exact htake
  · rw [hbase, hbody, hx]; exact hdrop
  · rw [hbase, hbody, hx]; dsimp; omega
  · rw [hbase, hx]; exact hremap

theorem act_verdict_is_exact_proof : ActVerdictIsExact run := by
  intro parse path file s today a
  have hrun := run_carries_out_the_request parse path file
  let text := bodyOf file
  let entries := entriesOf parse path text
  let verdict := (run parse path file (.act s today a)).verdict
  have hloc_rule := follows_locate_rule_proof file entries s
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro hv
      cases hutf : isUtf8 file with
      | false => rfl
      | true =>
        have hact := hrun.2.1 hutf s today a
        cases hloc : locate file entries s with
        | notFound => rw [hact.1 hloc] at hv; cases hv
        | ambiguous => rw [hact.2.1 hloc] at hv; cases hv
        | found e =>
          have hfound := hact.2.2 e hloc
          cases ha : actOn true true [e.task] today e.task.loc a with
          | refused why => rw [hfound.1 why ha] at hv; cases hv
          | updated new =>
            have hw := hfound.2 new ha
            let cands := if lineOk text e.source then plans text e.source e.task new a else []
            let safe := fun edits => insideLine text e.offset edits &&
              faithful parse path text e (reflag new) edits
            cases hf : cands.find? safe with
            | none =>
              have hnone := List.find?_eq_none.1 hf
              rw [hw.2 (fun edits hm => Bool.eq_false_iff.2 (hnone edits hm))] at hv; cases hv
            | some edits =>
              obtain ⟨pre, post, hsplit, hpre, hok⟩ := (find_first safe cands edits).1 hf
              rw [hw.1 pre edits post hsplit hpre hok] at hv; cases hv
    · intro hutf
      rw [hrun.1 hutf (.act s today a)]
  · constructor
    · intro hv
      cases hutf : isUtf8 file with
      | false => rw [hrun.1 hutf _] at hv; cases hv
      | true =>
        refine ⟨rfl, ?_⟩
        have hact := hrun.2.1 hutf s today a
        cases hloc : locate file entries s with
        | notFound => exact hloc_rule.2.1 hloc
        | ambiguous => rw [hact.2.1 hloc] at hv; cases hv
        | found e =>
          have hfound := hact.2.2 e hloc
          cases ha : actOn true true [e.task] today e.task.loc a with
          | refused why => rw [hfound.1 why ha] at hv; cases hv
          | updated new =>
            have hw := hfound.2 new ha
            let cands := if lineOk text e.source then plans text e.source e.task new a else []
            let safe := fun edits => insideLine text e.offset edits &&
              faithful parse path text e (reflag new) edits
            cases hf : cands.find? safe with
            | none =>
              have hnone := List.find?_eq_none.1 hf
              rw [hw.2 (fun edits hm => Bool.eq_false_iff.2 (hnone edits hm))] at hv; cases hv
            | some edits =>
              obtain ⟨pre, post, hsplit, hpre, hok⟩ := (find_first safe cands edits).1 hf
              rw [hw.1 pre edits post hsplit hpre hok] at hv; cases hv
    · rintro ⟨hutf, hnone⟩
      have hloc : locate file entries s = .notFound := hloc_rule.2.2 hnone
      rw [(hrun.2.1 hutf s today a).1 hloc]
  · constructor
    · intro hv
      cases hutf : isUtf8 file with
      | false => rw [hrun.1 hutf _] at hv; cases hv
      | true =>
        refine ⟨rfl, ?_⟩
        have hact := hrun.2.1 hutf s today a
        cases hloc : locate file entries s with
        | notFound => rw [hact.1 hloc] at hv; cases hv
        | ambiguous =>
          constructor
          · by_cases hall : ∀ e ∈ entries, ¬ Candidate file s e
            · rw [hloc_rule.2.2 hall] at hloc; cases hloc
            · have hne : (entries.filter (fun e => decide (Candidate file s e))) ≠ [] := by
                intro hemp
                apply hall
                intro e he hcand
                have hm : e ∈ entries.filter (fun e => decide (Candidate file s e)) :=
                  List.mem_filter.2 ⟨he, decide_eq_true hcand⟩
                rw [hemp] at hm; cases hm
              cases hf : entries.filter (fun e => decide (Candidate file s e)) with
              | nil => exact absurd hf hne
              | cons e rest =>
                have hm : e ∈ entries.filter (fun e => decide (Candidate file s e)) := by rw [hf]; simp
                have ⟨he, hc⟩ := List.mem_filter.1 hm
                exact ⟨e, he, of_decide_eq_true hc⟩
          · intro e _ hist
            rw [(hloc_rule.1 e).2 hist] at hloc
            cases hloc
        | found e =>
          have hfound := hact.2.2 e hloc
          cases ha : actOn true true [e.task] today e.task.loc a with
          | refused why => rw [hfound.1 why ha] at hv; cases hv
          | updated new =>
            have hw := hfound.2 new ha
            let cands := if lineOk text e.source then plans text e.source e.task new a else []
            let safe := fun edits => insideLine text e.offset edits &&
              faithful parse path text e (reflag new) edits
            cases hf : cands.find? safe with
            | none =>
              have hnone := List.find?_eq_none.1 hf
              rw [hw.2 (fun edits hm => Bool.eq_false_iff.2 (hnone edits hm))] at hv; cases hv
            | some edits =>
              obtain ⟨pre, post, hsplit, hpre, hok⟩ := (find_first safe cands edits).1 hf
              rw [hw.1 pre edits post hsplit hpre hok] at hv; cases hv
    · rintro ⟨hutf, ⟨e0, he0, hc0⟩, hno⟩
      have hloc : locate file entries s = .ambiguous := by
        cases h : locate file entries s with
        | ambiguous => rfl
        | notFound => exact absurd hc0 (hloc_rule.2.1 h e0 he0)
        | found e => exact absurd ((hloc_rule.1 e).1 h) (hno e (locate_mem h))
      rw [(hrun.2.1 hutf s today a).2.1 hloc]
  · intro why
    constructor
    · intro hv
      cases hutf : isUtf8 file with
      | false => rw [hrun.1 hutf _] at hv; cases hv
      | true =>
        refine ⟨rfl, ?_⟩
        have hact := hrun.2.1 hutf s today a
        cases hloc : locate file entries s with
        | notFound => rw [hact.1 hloc] at hv; cases hv
        | ambiguous => rw [hact.2.1 hloc] at hv; cases hv
        | found e =>
          have hist := (hloc_rule.1 e).1 hloc
          have hfound := hact.2.2 e hloc
          cases ha : actOn true true [e.task] today e.task.loc a with
          | refused why' =>
            rw [hfound.1 why' ha] at hv
            cases hv
            exact ⟨e, hist.1, hist, ha⟩
          | updated new =>
            have hw := hfound.2 new ha
            let cands := if lineOk text e.source then plans text e.source e.task new a else []
            let safe := fun edits => insideLine text e.offset edits &&
              faithful parse path text e (reflag new) edits
            cases hf : cands.find? safe with
            | none =>
              have hnone := List.find?_eq_none.1 hf
              rw [hw.2 (fun edits hm => Bool.eq_false_iff.2 (hnone edits hm))] at hv; cases hv
            | some edits =>
              obtain ⟨pre, post, hsplit, hpre, hok⟩ := (find_first safe cands edits).1 hf
              rw [hw.1 pre edits post hsplit hpre hok] at hv; cases hv
    · rintro ⟨hutf, e, _, hist, href⟩
      have hloc : locate file entries s = .found e := (hloc_rule.1 e).2 hist
      rw [((hrun.2.1 hutf s today a).2.2 e hloc).1 why href]
  · constructor
    · intro hv
      cases hutf : isUtf8 file with
      | false => rw [hrun.1 hutf _] at hv; cases hv
      | true =>
        refine ⟨rfl, ?_⟩
        have hact := hrun.2.1 hutf s today a
        cases hloc : locate file entries s with
        | notFound => rw [hact.1 hloc] at hv; cases hv
        | ambiguous => rw [hact.2.1 hloc] at hv; cases hv
        | found e =>
          have hist := (hloc_rule.1 e).1 hloc
          have hfound := hact.2.2 e hloc
          cases ha : actOn true true [e.task] today e.task.loc a with
          | refused why => rw [hfound.1 why ha] at hv; cases hv
          | updated new =>
            have hnew : new ∈ outcomes e today a := by simp [outcomes, ha, accepted]
            have hw := hfound.2 new ha
            refine ⟨e, hist.1, hist, new, hnew, ?_⟩
            cases hok : lineOk text e.source with
            | false => exact Or.inl rfl
            | true =>
              refine Or.inr (fun edits hed => ?_)
              have hplans := plans_the_permitted_edits parse path text e hist.1 hok today a new hnew
              let cands := permitted text e.source e.task new a
              let safe := fun ed => insideLine text e.offset ed &&
                faithful parse path text e (reflag new) ed
              cases hf : cands.find? safe with
              | none =>
                have hnone := List.find?_eq_none.1 hf edits hed
                have hin := permitted_insideLine hist.1 hok hnew hed
                exact Bool.eq_false_iff.2 (by simpa [safe, hin] using hnone)
              | some ed =>
                obtain ⟨pre, post, hsplit, hpre, hsafe⟩ := (find_first safe cands ed).1 hf
                have hok' : lineOk (bodyOf file) e.source = true := hok
                have hplans' : plans (bodyOf file) e.source e.task new a = cands := hplans
                rw [hw.1 pre ed post (by simp only [hok', ite_true, hplans']; exact hsplit) hpre hsafe] at hv
                cases hv
    · rintro ⟨hutf, e, he, hist, new, hnew, hbad⟩
      have hloc : locate file entries s = .found e := (hloc_rule.1 e).2 hist
      have ha : actOn true true [e.task] today e.task.loc a = .updated new := by
        unfold outcomes at hnew
        cases h : actOn true true [e.task] today e.task.loc a with
        | refused why => simp [h, accepted] at hnew
        | updated t => simp only [h, accepted, List.mem_singleton] at hnew; rw [hnew]
      have hw := ((hrun.2.1 hutf s today a).2.2 e hloc).2 new ha
      rcases hbad with hok | hall
      · have hok' : lineOk (bodyOf file) e.source = false := hok
        rw [hw.2 (fun edits hm => by rw [hok'] at hm; cases hm)]
      · cases hok : lineOk text e.source with
        | false =>
          have hok' : lineOk (bodyOf file) e.source = false := hok
          rw [hw.2 (fun edits hm => by rw [hok'] at hm; cases hm)]
        | true =>
          have hplans : plans (bodyOf file) e.source e.task new a =
              permitted (bodyOf file) e.source e.task new a :=
            plans_the_permitted_edits parse path text e he hok today a new hnew
          rw [hw.2 (fun edits hm => by
            have hok' : lineOk (bodyOf file) e.source = true := hok
            simp only [hok', ite_true, hplans] at hm
            dsimp only
            rw [hall edits hm, Bool.and_false])]

theorem bom_is_transparent_proof : BomIsTransparent run := by
  intro parse path text q hnobom
  have hbom_text : bomOf text = [] := hnobom
  have hbody_text : bodyOf text = text := by simp [bodyOf, hnobom]
  have hpre : bom.isPrefixOf (bom ++ text) = true := by simp [bom, List.isPrefixOf]
  have hbom_app : bomOf (bom ++ text) = bom := by simp [bomOf, hpre]
  have hbody_app : bodyOf (bom ++ text) = text := by simp [bodyOf, hbom_app]
  have hutf_iff : isUtf8 (bom ++ text) = isUtf8 text := by
    rw [Bool.eq_iff_iff, utf8_is_encoded_text, utf8_is_encoded_text]
    constructor
    · rintro ⟨chars, hchars⟩
      cases chars with
      | nil => simp [bom] at hchars
      | cons c rest =>
        simp only [List.flatMap_cons] at hchars
        have hc : String.utf8EncodeChar c = bom := by
          unfold String.utf8EncodeChar at hchars ⊢
          dsimp only at hchars ⊢
          have hv : c.val.toNat < 0x110000 := by
            rcases c.valid with h | ⟨_, h⟩
            · have : c.val.toNat < 0xd800 := h; omega
            · exact h
          by_cases h1 : c.val.toNat ≤ 0x7f
          · rw [ite_eq_left h1] at hchars
            simp only [bom, List.cons_append, List.nil_append, List.cons.injEq] at hchars
            have hb := congrArg UInt8.toNat hchars.1
            change 239 = c.val.toNat % 256 at hb
            omega
          · rw [ite_eq_right h1] at hchars
            by_cases h2 : c.val.toNat ≤ 0x7ff
            · rw [ite_eq_left h2] at hchars
              simp only [bom, List.cons_append, List.nil_append, List.cons.injEq] at hchars
              have hb := congrArg UInt8.toNat hchars.1
              change 239 = (c.val.toNat / 64 % 32 + 192) % 256 at hb
              omega
            · rw [ite_eq_right h2] at hchars
              by_cases h3 : c.val.toNat ≤ 0xffff
              · rw [ite_eq_left h3] at hchars
                rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
                simp only [bom, List.cons_append, List.nil_append, List.cons.injEq] at hchars ⊢
                exact ⟨hchars.1.symm, hchars.2.1.symm, hchars.2.2.1.symm, trivial⟩
              · rw [ite_eq_right h3] at hchars
                simp only [bom, List.cons_append, List.nil_append, List.cons.injEq] at hchars
                have hb := congrArg UInt8.toNat hchars.1
                change 239 = (c.val.toNat / 262144 % 8 + 240) % 256 at hb
                omega
        rw [hc] at hchars
        exact ⟨rest, List.append_cancel_left hchars⟩
    · rintro ⟨chars, rfl⟩
      refine ⟨'\ufeff' :: chars, ?_⟩
      simp [bom, String.utf8EncodeChar]
  have hrun_app := run_carries_out_the_request parse path (bom ++ text)
  have hrun_txt := run_carries_out_the_request parse path text
  cases hutf : isUtf8 text with
  | false =>
    have hutf' : isUtf8 (bom ++ text) = false := by rw [hutf_iff, hutf]
    rw [hrun_app.1 hutf' (underBom q), hrun_txt.1 hutf q]
  | true =>
    have hutf' : isUtf8 (bom ++ text) = true := by rw [hutf_iff, hutf]
    cases q with
    | act s today a =>
      have hloc_eq : locate (bom ++ text) (entriesOf parse path text)
          { s with seen := { s.seen with file := bom ++ s.seen.file } } =
          locate text (entriesOf parse path text) s := by
        simp only [locate, hbody_app, hbody_text]
        have heq : (bom ++ text = bom ++ s.seen.file) ↔ (text = s.seen.file) :=
          ⟨List.append_cancel_left, fun h => by rw [h]⟩
        by_cases h : text = s.seen.file
        · simp [h]
        · have h' : bom ++ text ≠ bom ++ s.seen.file := fun h1 => h (heq.1 h1)
          simp [h, h']
      have ha1 := hrun_app.2.1 hutf' { s with seen := { s.seen with file := bom ++ s.seen.file } } today a
      have ha2 := hrun_txt.2.1 hutf s today a
      simp only [underBom, hbody_app, hloc_eq] at ha1 ⊢
      simp only [hbody_text] at ha2
      cases hloc : locate text (entriesOf parse path text) s with
      | notFound => rw [ha1.1 hloc, ha2.1 hloc]
      | ambiguous => rw [ha1.2.1 hloc, ha2.2.1 hloc]
      | found e =>
        have hf1 := ha1.2.2 e hloc
        have hf2 := ha2.2.2 e hloc
        cases hact : actOn true true [e.task] today e.task.loc a with
        | refused why => rw [hf1.1 why hact, hf2.1 why hact]
        | updated new =>
          have hw1 := hf1.2 new hact
          have hw2 := hf2.2 new hact
          let cands := if lineOk text e.source then plans text e.source e.task new a else []
          let safe := fun edits => insideLine text e.offset edits &&
            faithful parse path text e (reflag new) edits
          cases hfind : cands.find? safe with
          | none =>
            have hnone := List.find?_eq_none.1 hfind
            rw [hw1.2 (fun edits hm => by rw [hbody_app]; exact Bool.eq_false_iff.2 (hnone edits hm)),
              hw2.2 (fun edits hm => by rw [hbody_text]; exact Bool.eq_false_iff.2 (hnone edits hm))]
          | some edits =>
            obtain ⟨pre, post, hsplit, hpre, hok⟩ := (find_first safe cands edits).1 hfind
            rw [hw1.1 pre edits post hsplit (fun o ho => by rw [hbody_app]; exact hpre o ho) (by rw [hbody_app]; exact hok),
              hw2.1 pre edits post hsplit (fun o ho => by rw [hbody_text]; exact hpre o ho) (by rw [hbody_text]; exact hok)]
            simp [hbom_app, hbom_text, hbody_app, hbody_text]
    | undo rc =>
      have hu1 := hrun_app.2.2 hutf' rc
      have hu2 := hrun_txt.2.2 hutf rc
      simp only [underBom, hbody_app, hbody_text] at hu1 hu2 ⊢
      cases hp : rc.place text with
      | none => rw [hu1.1 hp, hu2.1 hp]
      | some at_ =>
        have hat1 := hu1.2 at_ hp
        have hat2 := hu2.2 at_ hp
        cases hf : (entriesOf parse path text).filter (fun e => e.offset == at_) with
        | nil => rw [hat1.1 (by simp [hf]), hat2.1 (by simp [hf])]
        | cons e rest =>
          cases rest with
          | cons e2 rest2 => rw [hat1.1 (by simp [hf]), hat2.1 (by simp [hf])]
          | nil =>
            have hw1 := hat1.2 e hf
            have hw2 := hat2.2 e hf
            let edits := rc.back.map (slide rc.offset at_)
            cases hs : insideLine text e.offset edits &&
                faithful parse path text e { rc.task with loc := e.task.loc } edits with
            | false =>
              rw [hw1.2 (fun z hz => by rw [List.mem_singleton.1 hz, hbody_app]; exact hs),
                hw2.2 (fun z hz => by rw [List.mem_singleton.1 hz, hbody_text]; exact hs)]
            | true =>
              rw [hw1.1 [] edits [] rfl (fun _ h => nomatch h) (by simpa [hbody_app] using hs),
                hw2.1 [] edits [] rfl (fun _ h => nomatch h) (by simpa [hbody_text] using hs)]
              simp [hbom_app, hbom_text, hbody_app, hbody_text]

end AnthologyWriteback
