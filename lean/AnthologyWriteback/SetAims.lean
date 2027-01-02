import AnthologyWriteback.SetPairs

namespace AnthologyWriteback

open Anthology AnthologyAgenda
open AnthologyParse (Span)

variable {text : Bytes} {r : TaskSyntax} {x y xh yh : Splice} {m mx my : Meaning}

theorem split_sorted {l : List Token} (p : Nat)
    (order : l.Pairwise (fun a b => a.span.stop ≤ b.span.start))
    (each : ∀ t ∈ l, t.span.start < t.span.stop ∧ (t.span.stop ≤ p ∨ p ≤ t.span.start)) :
    ∃ a b, l = a ++ b ∧ (∀ t ∈ a, t.span.stop ≤ p) ∧ ∀ t ∈ b, p ≤ t.span.start := by
  induction order with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | @cons t l first _ ih =>
    by_cases h : t.span.stop ≤ p
    · obtain ⟨a, b, rfl, ha, hb⟩ := ih (fun u hu => each u (List.mem_cons_of_mem _ hu))
      refine ⟨t :: a, b, rfl, fun u hu => ?_, hb⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · exact h
      · exact ha u hu
    · have here := each t (by simp)
      refine ⟨[], t :: l, rfl, by simp, fun u hu => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · omega
      · have := first u hu
        omega

theorem byte_in_slice {text : Bytes} {s : Span} {i : Nat} {c : UInt8} (low : s.start ≤ i)
    (high : i < s.stop) (byte : text[i]? = some c) : c ∈ slice text s := by
  have read := slice_reads_the_bytes_of_the_span text s (i - s.start)
  rw [ite_eq_left (by omega), show s.start + (i - s.start) = i by omega, byte] at read
  exact List.mem_of_getElem? read

theorem line_end_byte (ok : lineOk text r = true) : text[lineEnd text r]? ≠ some 41 := by
  intro byte
  have box := box_inside ok
  have ends := line_end_bounds ok
  have len := slice_length text (a := r.checkbox.stop) (b := r.lineStop text) box.2
  by_cases h : lineEnd text r < r.lineStop text
  · obtain ⟨c, hc, blank⟩ := blank_tail (slice text ⟨r.checkbox.stop, r.lineStop text⟩)
      (lineEnd text r - r.checkbox.stop) (by simp only [lineEnd]; omega) (by omega)
    have read := slice_reads_the_bytes_of_the_span text ⟨r.checkbox.stop, r.lineStop text⟩
      (lineEnd text r - r.checkbox.stop)
    simp only at read
    rw [ite_eq_left (by omega), show r.checkbox.stop + (lineEnd text r - r.checkbox.stop) =
      lineEnd text r by omega, hc, byte] at read
    cases read
    simp [isBlank] at blank
  · have same : lineEnd text r = r.lineStop text := by omega
    have whole := (line_is_the_whole_line text r.checkbox.start).1 (by
      have := (checkbox_bounds ok).2; omega)
    have tail := whole.1.2.2.2.1
    rw [show lineStart text r.checkbox.start + (lineAt text r.checkbox.start).length =
      r.lineStop text from lineStop_eq text r.checkbox.start, ← same, List.head?_drop, byte] at tail
    simp [isEol] at tail

theorem blank_from_end (ok : lineOk text r = true) : BlankFrom text r (lineEnd text r) := by
  intro i c low high _ byte
  have box := box_inside ok
  have ends := line_end_bounds ok
  have len := slice_length text (a := r.checkbox.stop) (b := r.lineStop text) box.2
  obtain ⟨c', hc, blank⟩ := blank_tail (slice text ⟨r.checkbox.stop, r.lineStop text⟩)
    (i - r.checkbox.stop) (by simp only [lineEnd] at low ends; omega) (by omega)
  have read := slice_reads_the_bytes_of_the_span text ⟨r.checkbox.stop, r.lineStop text⟩
    (i - r.checkbox.stop)
  simp only at read
  rw [ite_eq_left (by omega), show r.checkbox.stop + (i - r.checkbox.stop) = i by omega, hc,
    byte] at read
  cases read
  exact blank

theorem change_is_on_the_line (ok : taskOk text r = true) (puts : Puts text r x m) {u : Token}
    (hu : u ∈ r.tokens) (change : u.arg = x.span ∨ u.span = x.span) :
    r.holds text u.span = true := by
  obtain ⟨facts, order⟩ := ok_facts ok
  have line : lineOk text r = true := by
    simp only [taskOk, Bool.and_eq_true] at ok
    exact ok.1.1.1
  have uo := facts u hu
  have ub := tokenOk_boundaries uo.1
  have uc := tokenOk_bounds uo.1
  rcases puts with ⟨_, p, hp, rfl⟩ | ⟨t, rest, list, h⟩
  · exfalso
    rcases change with h | h <;> simp only [insertAt] at h
    · have one : u.arg.start = p := by rw [h]
      have two : u.arg.stop = p := by rw [h]
      have open_ := ub.2.2.2.2.2.2.2.1
      have close := uc.2.2.2.2.2
      rw [two] at close
      rw [one] at open_
      rcases hp with rfl | rfl
      · exact line_end_byte line close
      · have bytes := lineOk_checkbox_bytes line
        rw [show r.checkbox.stop - 1 = r.checkbox.start + 2 by omega, bytes.2.2.2.2] at open_
        cases open_
    · have := uo.2
      rw [h] at this
      simp at this
  · have on := (valid_on_line (show t ∈ validTokens text r m by rw [list]; simp)).1
    obtain ⟨mem, holds⟩ := List.mem_filter.1 on
    have tc := tokenOk_bounds (facts t mem).1
    have spans : x.span = t.span ∨ x.span = t.arg := by
      rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
    have same : u = t := by
      rcases all_apart order hu mem with h' | h' | h'
      · exact h'
      all_goals
        exfalso
        have starts : u.arg.start = x.span.start ∨ u.span.start = x.span.start :=
          change.imp (fun h => by rw [h]) (fun h => by rw [h])
        have starts' : x.span.start = t.span.start ∨ x.span.start = t.arg.start :=
          spans.imp (fun h => by rw [h]) (fun h => by rw [h])
        omega
    rw [same]
    exact holds

theorem prio_bytes {s : Span} {p : Priority} (read : slice text s = priorityText p)
    (proper : s.start < s.stop) (inside : s.stop ≤ text.length) :
    text[s.start]? = some 33 ∧ ∀ i, s.start ≤ i → i < s.stop → text[i]? ≠ some 64 := by
  have len := slice_length text (a := s.start) (b := s.stop) inside
  have first := slice_reads_the_bytes_of_the_span text s 0
  rw [ite_eq_left (by omega), Nat.add_zero, read] at first
  refine ⟨?_, fun i low high byte => ?_⟩
  · rw [← first]
    cases p with
    | none_ =>
      have : (slice text s).length = 0 := by rw [read]; rfl
      have : (slice text ⟨s.start, s.stop⟩).length = 0 := this
      omega
    | _ => rfl
  · have mem := byte_in_slice low high byte
    rw [read] at mem
    revert mem
    cases p <;> decide

theorem prio_apart {t : Token} {s : Span} {p : Priority} {put : Bytes} (ok : tokenOk text t = true)
    (read : slice text s = priorityText p) (clear : clearOf text [⟨t.arg, put⟩] s = true) :
    s.start = s.stop ∨ Apart ⟨t.span, put⟩ s := by
  simp only [clearOf, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at clear
  obtain ⟨⟨proper, inside⟩, sides⟩ := clear
  by_cases empty : s.start = s.stop
  · exact Or.inl empty
  refine Or.inr ?_
  obtain ⟨bang, noAt⟩ := prio_bytes read (by omega) inside
  have b := tokenOk_boundaries ok
  have c := tokenOk_bounds ok
  have name : (slice text t.name).all lowercase = true := by
    simp only [tokenOk, Bool.and_eq_true] at ok
    first | exact ok.1.2 | exact ok.1.1.2 | exact ok.1.1.1.2 | exact ok.1.1.1.1.2 | exact ok.2
  unfold Apart
  dsimp only
  have start64 : text[t.span.start]? = some 64 := b.2.2.2.2.2.2.1
  have open40 : text[t.arg.start - 1]? = some 40 := b.2.2.2.2.2.2.2.1
  have close41 : text[t.arg.stop]? = some 41 := c.2.2.2.2.2
  have n0 : s.start ≠ t.span.start := by
    intro h; rw [h, start64] at bang; cases bang
  have n1 : s.start ≠ t.arg.start - 1 := by
    intro h; rw [h, open40] at bang; cases bang
  have n2 : s.start ≠ t.arg.stop := by
    intro h; rw [h, close41] at bang; cases bang
  have n3 : ¬ (t.name.start ≤ s.start ∧ s.start < t.name.stop) := by
    intro h
    have := List.all_eq_true.1 name 33 (byte_in_slice h.1 h.2 bang)
    revert this
    decide
  have n4 : ¬ (s.start ≤ t.span.start ∧ t.span.start < s.stop) :=
    fun h => noAt _ h.1 h.2 start64
  omega

theorem puts_aim (ok : taskOk text r = true) (range : meaningInRange m) (puts : Puts text r x m)
    (tokens : ∀ u ∈ r.tokens, r.holds text u.span = false →
      x.span.stop ≤ u.span.start ∨ u.span.stop ≤ x.span.start)
    (prios : ∀ p ∈ r.priorities, clearOf text [x] p.1 = true) :
    ∃ before mid after at_ hat, Lay text m x mid at_ hat ∧ Aim text r hat m before mid after at_ ∧
      NoneOf m (readsOf text r before) ∧ (mid = [] → NoneOf m (readsOf text r r.tokens)) := by
  obtain ⟨facts, order⟩ := ok_facts ok
  have line : lineOk text r = true := by
    simp only [taskOk, Bool.and_eq_true] at ok
    exact ok.1.1.1
  have texts : ∀ p ∈ r.priorities, slice text p.1 = priorityText p.2 := by
    simp only [taskOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ok
    exact ok.2
  have clear : ∀ p ∈ r.priorities, p.1.start ≤ p.1.stop ∧ p.1.stop ≤ text.length ∧ Apart x p.1 := by
    intro p hp
    have h := prios p hp
    simp only [clearOf, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, h.2.symm⟩
  have ends := line_end_bounds line
  rcases puts with ⟨none_, p, hp, rfl⟩ | ⟨t, rest, list, h⟩
  · have each : ∀ t ∈ r.tokens, t.span.start < t.span.stop ∧
        (t.span.stop ≤ p ∨ p ≤ t.span.start) := by
      intro t ht
      refine ⟨(facts t ht).2, ?_⟩
      cases on : r.holds text t.span with
      | false => exact (tokens t ht on).symm
      | true =>
        have := line_token line (List.mem_filter.2 ⟨ht, on⟩)
        rcases hp with rfl | rfl
        · exact Or.inl this.2.2
        · exact Or.inr this.2.1
    obtain ⟨a, b, whole, left, right⟩ := split_sorted p order each
    have lone : NoneOf m (readsOf text r r.tokens) := by
      intro k hk
      cases h : k.any (sameKind m) with
      | false => rfl
      | true =>
        have count := valid_count text r m
        rw [none_] at count
        exact absurd h (List.countP_eq_zero.1 count.symm k hk)
    refine ⟨a, [], b, p + 1, _, .insert p, ⟨ok, range, .insert ?_ ?_ ?_, by rw [whole]; simp,
      left, right, fun p hp => ⟨(clear p hp).1, (clear p hp).2.1, Or.inl (clear p hp).2.2⟩⟩, ?_,
      fun _ => lone⟩
    · rcases hp with rfl | rfl <;> omega
    · rcases hp with rfl | rfl <;> omega
    · rcases hp with rfl | rfl
      · exact Or.inr (blank_from_end line)
      · exact Or.inl rfl
    · intro k hk
      refine lone k ?_
      rw [whole, reads_append]
      exact List.mem_append_left _ hk
  · obtain ⟨on, k, read, same⟩ := valid_on_line (show t ∈ validTokens text r m by rw [list]; simp)
    obtain ⟨mem, holds⟩ := List.mem_filter.1 on
    obtain ⟨a, b, whole⟩ := List.append_of_mem mem
    have parts := order
    rw [whole] at parts
    obtain ⟨_, tail, cross⟩ := List.pairwise_append.1 parts
    have left : ∀ u ∈ a, u.span.stop ≤ t.span.start := fun u hu => cross u hu t (by simp)
    have right := (List.pairwise_cons.1 tail).1
    have first : NoneOf m (readsOf text r a) := by
      intro k hk
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hk
      cases kind : (meaning text u).any (sameKind m) with
      | false => rfl
      | true =>
        exfalso
        have split : validTokens text r m =
            (a.filter (fun t => r.holds text t.span)).filter (fun t => (meaning text t).any (sameKind m)) ++
            ((t :: b).filter (fun t => r.holds text t.span)).filter
              (fun t => (meaning text t).any (sameKind m)) := by
          unfold validTokens meaningTokens TaskSyntax.lineTokens
          rw [whole, List.filter_append, List.filter_append]
        have mem' : u ∈ (a.filter (fun t => r.holds text t.span)).filter
            (fun t => (meaning text t).any (sameKind m)) := List.mem_filter.2 ⟨hu, kind⟩
        cases hf : (a.filter (fun t => r.holds text t.span)).filter
            (fun t => (meaning text t).any (sameKind m)) with
        | nil => rw [hf] at mem'; cases mem'
        | cons v vs =>
          rw [hf, list] at split
          simp only [List.cons_append, List.cons.injEq] at split
          have hv : v ∈ a := by
            have : v ∈ (a.filter (fun t => r.holds text t.span)).filter
                (fun t => (meaning text t).any (sameKind m)) := by rw [hf]; simp
            exact (List.mem_filter.1 (List.mem_filter.1 this).1).1
          rw [← split.1] at hv
          have := left t hv
          have := (facts t mem).2
          omega
    have tokens_ : r.tokens = a ++ [t] ++ b := by rw [whole]; simp
    have one := facts t mem
    rcases h with ⟨_, rfl⟩ | ⟨d, date, rfl⟩
    · exact ⟨a, [t], b, _, _, .whole t, ⟨ok, range, .replace holds read same, tokens_, left, right,
        fun p hp => ⟨(clear p hp).1, (clear p hp).2.1, Or.inl (clear p hp).2.2⟩⟩, first, by simp⟩
    · refine ⟨a, [t], b, _, _, .date one.1 read same date,
        ⟨ok, range, .replace holds read same, tokens_, left, right,
          fun p hp => ⟨(clear p hp).1, (clear p hp).2.1, ?_⟩⟩, first, by simp⟩
      have len := (date_same one.1 read same date).2.1
      rcases prio_apart one.1 (texts p hp) (prios p hp) with h | h
      · exact Or.inr ⟨h, len⟩
      · exact Or.inl h

theorem hats_in_order {a midx rest l midy c : List Token} {atx aty : Nat}
    (lx : Lay text mx x midx atx xh) (ly : Lay text my y midy aty yh)
    (ax : Aim text r xh mx a midx rest atx) (ay : Aim text r yh my l midy c aty)
    (order : x.span.stop ≤ y.span.start) : xh.span.stop ≤ yh.span.start := by
  have facts := (ok_facts ax.ok).1
  have ix := lx.inside
  have iy := ly.inside
  have ox := ax.edges.order
  have oy := ay.edges.order
  have px : x.span.start ≤ x.span.stop := ix.2.2.elim id (fun h => by rw [h]; exact ox)
  have py : y.span.start ≤ y.span.stop := iy.2.2.elim id (fun h => by rw [h]; exact oy)
  have after_ : ∀ t ∈ r.tokens, t.arg.stop ≤ y.span.start → t.span.stop ≤ yh.span.start := by
    intro t ht h
    have b := tokenOk_bounds (facts t ht).1
    have mem := ht
    rw [ay.tokens] at mem
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_append.1 mem with mem | mem
      · exact ay.left t mem
      · exfalso
        cases ly with
        | insert _ => cases mem
        | whole u => rw [List.mem_singleton] at mem; subst mem; dsimp only at h; omega
        | date ok read same date =>
          rw [List.mem_singleton] at mem; subst mem
          have := (date_same ok read same date).1
          dsimp only at h
          omega
    · have := ay.right t mem
      omega
  have before_ : ∀ t ∈ r.tokens, x.span.stop ≤ t.arg.start → x = xh → xh.span.stop ≤ t.span.start := by
    intro t ht h eq_
    have b := tokenOk_bounds (facts t ht).1
    have mem := ht
    rw [ax.tokens] at mem
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_append.1 mem with mem | mem
      · exfalso
        have := ax.left t mem
        rw [← eq_] at this
        omega
      · exfalso
        cases lx with
        | insert _ => cases mem
        | whole u => rw [List.mem_singleton] at mem; subst mem; dsimp only at h; omega
        | date ok read same date =>
          rw [List.mem_singleton] at mem; subst mem
          have := (date_same ok read same date).1
          simp only [Splice.mk.injEq] at eq_
          have s := congrArg Span.start eq_.1
          omega
    · exact ax.right t mem
  cases lx with
  | date ok read same date =>
    exact after_ _ (by rw [ax.tokens]; simp) order
  | insert p =>
    cases ly with
    | insert _ | whole _ => exact order
    | date ok read same date => exact before_ _ (by rw [ay.tokens]; simp) order rfl
  | whole t =>
    cases ly with
    | insert _ | whole _ => exact order
    | date ok read same date => exact before_ _ (by rw [ay.tokens]; simp) order rfl

def setTask (a : Action) (t : Task) : Task := (asked a).foldl (fun t m => setMeaning m t) t

structure Lands (path : Nat) (text : Bytes) (r : TaskSyntax) (a : Action) (next : Bytes)
    (r' : TaskSyntax) : Prop where
  task : taskOf path next r' = reflag (setTask a (taskOf path text r))
  box : r'.checkbox = r.checkbox
  counts : ∀ m ∈ asked a, (validTokens next r' m).length = max 1 (validTokens text r m).length

theorem reflag_set (m : Meaning) (t : Task) :
    reflag (setMeaning m (reflag t)) = reflag (setMeaning m t) := by
  cases m <;> exact reflag_eq_of_fields rfl rfl rfl rfl rfl rfl rfl rfl

theorem edits_clear {a : Action} {edits : List Splice} (ok : taskOk text r = true)
    (hset : setsTokens a = true) {parsed : Parsed}
    (puts : ∀ x ∈ edits, ∃ m ∈ asked a, Puts text r x m)
    (alone : editStandsAlone text parsed r a edits = true) : ∀ x ∈ edits,
      (∀ u ∈ r.tokens, r.holds text u.span = false →
        x.span.stop ≤ u.span.start ∨ u.span.stop ≤ x.span.start) ∧
      ∀ p ∈ r.priorities, clearOf text [x] p.1 = true := by
  intro x hx
  simp only [editStandsAlone, Bool.and_eq_true] at alone
  obtain ⟨⟨⟨_, prios⟩, tokens⟩, _⟩ := alone
  have single : ∀ s, clearOf text edits s = true → clearOf text [x] s = true := by
    intro s h
    simp only [clearOf, Bool.and_eq_true, List.all_eq_true] at h ⊢
    exact ⟨h.1, fun e he => by rw [List.mem_singleton] at he; rw [he]; exact h.2 x hx⟩
  refine ⟨fun u hu off => ?_, fun p hp => single _ (List.all_eq_true.1 prios p hp)⟩
  have h := List.all_eq_true.1 tokens u hu
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exfalso
    obtain ⟨e, he, change⟩ := List.any_eq_true.1 h
    obtain ⟨m, _, put⟩ := puts e he
    simp only [changesToken, hset, ite_true, Bool.or_eq_true, beq_iff_eq] at change
    rw [change_is_on_the_line ok put hu change] at off
    cases off
  · have clear := single _ (List.all_eq_true.1 h u.span (by simp [tokenSpans]))
    simp only [clearOf, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] at clear
    omega

theorem lands_two (path : Nat) (ok : taskOk text r = true) (rx : meaningInRange mx)
    (ry : meaningInRange my) (px : Puts text r x mx) (py : Puts text r y my)
    (order : x.span.stop ≤ y.span.start)
    (xy : ∀ k, sameKind mx k = true → sameKind my k = false)
    (yx : ∀ k, sameKind my k = true → sameKind mx k = false)
    (clear : ∀ z ∈ [x, y], (∀ u ∈ r.tokens, r.holds text u.span = false →
        z.span.stop ≤ u.span.start ∨ u.span.stop ≤ z.span.start) ∧
      ∀ p ∈ r.priorities, clearOf text [z] p.1 = true) :
    let next := splice text [x, y]
    let r' := setSyntax r [x, y]
    taskOf path next r' = reflag (setMeaning mx (setMeaning my (taskOf path text r))) ∧
      r'.checkbox = r.checkbox ∧
      (validTokens next r' mx).length = max 1 (validTokens text r mx).length ∧
      (validTokens next r' my).length = max 1 (validTokens text r my).length := by
  have cx := clear x (by simp)
  have cy := clear y (by simp)
  obtain ⟨a, midx, rest, atx, xh, lx, ax, fx, nx⟩ := puts_aim ok rx px cx.1 cx.2
  obtain ⟨l, midy, c, aty, yh, ly, ay, fy, ny⟩ := puts_aim ok ry py cy.1 cy.2
  have le := hats_in_order lx ly ax ay order
  obtain ⟨b, hl, hr⟩ := second_split ax ay le
  have second := second_aim ax ay le hl hr
  obtain ⟨bytes, syntax_⟩ := set_two lx ly ax ay le hl hr
  dsimp only
  rw [bytes, syntax_]
  have sub : ∀ t ∈ a, t ∈ l := fun t h => by rw [hl]; simp [h]
  have same : readsOf (splice text [yh]) (stepped r yh my l c aty) a = readsOf text r a := by
    unfold readsOf
    rw [List.filter_congr (fun t h => (ay.left_same (sub t h)).2.2.2)]
    exact List.map_congr_left (fun t h => (ay.left_same (sub t (List.mem_filter.1 h).1)).2.2.1)
  have other := ay.count_other (sameKind mx) yx
  refine ⟨?_, rfl, ?_, ?_⟩
  · rw [second.task path (by rw [same]; exact fx), ay.task path fy, reflag_set]
  · rw [valid_count, valid_count, ← other]
    refine second.count_same (fun empty k hk => ?_)
    have none_ : (readsOf text r r.tokens).countP (fun k => k.any (sameKind mx)) = 0 :=
      List.countP_eq_zero.2 (fun k hk => by rw [nx empty k hk]; exact Bool.false_ne_true)
    rw [← other] at none_
    cases h : k.any (sameKind mx) with
    | false => rfl
    | true => exact absurd h (List.countP_eq_zero.1 none_ k hk)
  · rw [valid_count, valid_count, second.count_other (sameKind my) xy]
    exact ay.count_same ny

theorem set_lands {path : Nat} {new : Task} {a : Action} {edits : List Splice} {parsed : Parsed}
    (ok : taskOk text r = true) (range : actionInRange a) (hset : setsTokens a = true)
    (planned : edits ∈ permitted text r (taskOf path text r) new a)
    (alone : editStandsAlone text parsed r a edits = true) :
    Lands path text r a (splice text edits) (setSyntax r edits) := by
  have line : lineOk text r = true := by
    simp only [taskOk, Bool.and_eq_true] at ok
    exact ok.1.1.1
  have plan := set_cases line hset planned
  have clear := edits_clear ok hset (set_edits_put plan) alone
  have sched_rule : ∀ (rule : Rule) (d : Date) (k : Meaning),
      sameKind (.sched d) k = true → sameKind (.repeats rule) k = false := by
    intro rule d k h
    cases k <;> first | rfl | cases h
  cases plan with
  | @one a m x only puts =>
    have rm : meaningInRange m := by
      cases a with
      | done | cancel | defer _ | deferDay | removeInvalid | removeRepeat => cases hset
      | setDue d => cases only; exact range
      | setRepeat rule to =>
        cases to with
        | none => cases only; exact range.1
        | some d => cases only
    have cx := clear x (by simp)
    obtain ⟨before, mid, after, at_, hat, lay, aim, first, lone⟩ := puts_aim ok rm puts cx.1 cx.2
    rw [lay.same_splice, set_one lay aim]
    refine ⟨by rw [aim.task path first]; unfold setTask; rw [only]; rfl, rfl, fun k hk => ?_⟩
    rw [only, List.mem_singleton] at hk
    subst hk
    rw [valid_count, valid_count]
    exact aim.count_same lone
  | @ruleFirst rule d x y px py order =>
    obtain ⟨task, box, one, two⟩ := lands_two path ok (mx := .repeats rule) (my := .sched d)
      range.1 (range.2 d rfl) px py order (rule_or_sched rule d) (sched_rule rule d) clear
    refine ⟨task, box, fun m hm => ?_⟩
    simp only [asked, Option.toList_some, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact one
    · exact two
  | @dateFirst rule d x y px py order =>
    obtain ⟨task, box, one, two⟩ := lands_two path ok (mx := .sched d) (my := .repeats rule)
      (range.2 d rfl) range.1 py px order (sched_rule rule d) (rule_or_sched rule d) clear
    refine ⟨task, box, fun m hm => ?_⟩
    simp only [asked, Option.toList_some, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact two
    · exact one

theorem set_keeps (a : Action) (t : Task) : let new := setTask a t
    (new.loc, new.status, new.prio, new.invalid, new.text) =
      (t.loc, t.status, t.prio, t.invalid, t.text) := by
  cases a with
  | setRepeat rule to => cases to <;> rfl
  | _ => rfl

theorem acts_as_asked {today : Date} {a : Action} {t new : Task} (hset : setsTokens a = true)
    (acted : applyAction true true today t a = .updated new) : new = setTask a t := by
  cases a with
  | done | cancel | defer _ | deferDay | removeInvalid | removeRepeat => cases hset
  | setDue d => cases acted; rfl
  | setRepeat rule to => cases to <;> cases acted <;> rfl

end AnthologyWriteback
