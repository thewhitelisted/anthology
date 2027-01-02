import AnthologyWriteback.RunFacts
import AnthologyWriteback.HelperFacts

namespace AnthologyWriteback

open Anthology AnthologyAgenda
open AnthologyParse (Span)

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

def dateOf : Meaning → Option Date
  | .sched d => some d
  | .due d => some d
  | _ => none

def Puts (text : Bytes) (r : TaskSyntax) (x : Splice) (m : Meaning) : Prop :=
  (validTokens text r m = [] ∧ ∃ p, (p = lineEnd text r ∨ p = r.checkbox.stop) ∧ x = insertAt m p) ∨
    ∃ t rest, validTokens text r m = t :: rest ∧
      (((∃ rule, m = .repeats rule) ∧ x = ⟨t.span, tokenText m⟩) ∨
        ∃ d, dateOf m = some d ∧ x = ⟨t.arg, formatDate d⟩)

theorem head_is_none {α : Type} (l : List (Token × α)) (h : (l.head?.map (·.2)).isSome = false) :
    l = [] := by
  cases l with
  | nil => rfl
  | cons _ _ => cases h

theorem head_is_some {α : Type} (l : List (Token × α)) (h : (l.head?.map (·.2)).isSome = true) :
    ∃ x rest, l = x :: rest := by
  cases l with
  | nil => cases h
  | cons x rest => exact ⟨x, rest, rfl⟩

theorem rule_puts {path : Nat} {text : Bytes} {r : TaskSyntax} (ok : lineOk text r = true)
    {rule : Rule} {x : Splice} (h : x ∈ ruleEdits text r (taskOf path text r) rule) :
    Puts text r x (.repeats rule) := by
  have tokens := repeat_tokens text r
  have read : (taskOf path text r).rule = (repeatTokens text r).head?.map (·.2) := rfl
  unfold ruleEdits at h
  rw [read] at h
  cases has : ((repeatTokens text r).head?.map (·.2)).isSome with
  | false =>
    rw [head_is_none _ has] at tokens
    rw [has] at h
    simp only [Bool.false_eq_true, ite_false, places_are ok, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h
    refine Or.inl ⟨tokens.symm, ?_⟩
    rcases h with rfl | rfl
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩
  | true =>
    obtain ⟨first, rest, list⟩ := head_is_some _ has
    rw [has] at h
    rw [list] at tokens
    simp only [ite_true, ← tokens, List.map_cons, List.take_succ_cons, List.take_zero,
      List.map_nil, List.mem_singleton] at h
    exact Or.inr ⟨first.1, rest.map (·.1), tokens.symm.trans rfl, Or.inl ⟨⟨rule, rfl⟩, h⟩⟩

theorem sched_puts {path : Nat} {text : Bytes} {r : TaskSyntax} (ok : lineOk text r = true)
    {d : Date} {x : Splice} (h : x ∈ schedEdits text r (taskOf path text r) d) :
    Puts text r x (.sched d) := by
  have tokens := sched_tokens text r
  have read : (taskOf path text r).sched = (schedTokens text r).head?.map (·.2) := rfl
  unfold schedEdits at h
  rw [read] at h
  cases has : ((schedTokens text r).head?.map (·.2)).isSome with
  | false =>
    rw [head_is_none _ has] at tokens
    rw [has] at h
    simp only [Bool.false_eq_true, ite_false, one_place_at_the_end text r (box_inside ok).1
      (box_inside ok).2, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h
    refine Or.inl ⟨tokens.symm, ?_⟩
    rcases h with rfl | rfl
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩
  | true =>
    obtain ⟨first, rest, list⟩ := head_is_some _ has
    rw [has] at h
    rw [list] at tokens
    simp only [ite_true, ← tokens, List.map_cons, List.take_succ_cons, List.take_zero,
      List.map_nil, List.mem_singleton] at h
    exact Or.inr ⟨first.1, rest.map (·.1), tokens.symm.trans rfl, Or.inr ⟨d, rfl, h⟩⟩

theorem due_puts {path : Nat} {text : Bytes} {r : TaskSyntax} (ok : lineOk text r = true)
    {d : Date} {x : Splice} (h : x ∈ (if (taskOf path text r).due.isSome then dueEdits text r d
      else (places text r).map (insertAt (.due d)))) : Puts text r x (.due d) := by
  have tokens := due_tokens text r
  have read : (taskOf path text r).due = (dueTokens text r).head?.map (·.2) := rfl
  rw [read] at h
  cases has : ((dueTokens text r).head?.map (·.2)).isSome with
  | false =>
    rw [head_is_none _ has] at tokens
    rw [has] at h
    simp only [Bool.false_eq_true, ite_false, places_are ok, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h
    refine Or.inl ⟨tokens.symm, ?_⟩
    rcases h with rfl | rfl
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩
  | true =>
    obtain ⟨first, rest, list⟩ := head_is_some _ has
    rw [has] at h
    rw [list] at tokens
    simp only [ite_true, dueEdits, ← tokens, List.map_cons, List.take_succ_cons, List.take_zero,
      List.map_nil, List.mem_singleton] at h
    exact Or.inr ⟨first.1, rest.map (·.1), tokens.symm.trans rfl, Or.inr ⟨d, rfl, h⟩⟩

theorem line_end_bounds {text : Bytes} {r : TaskSyntax} (ok : lineOk text r = true) :
    r.checkbox.stop ≤ lineEnd text r ∧ lineEnd text r ≤ r.lineStop text := by
  have box := box_inside ok
  have len := slice_length text (a := r.checkbox.stop) (b := r.lineStop text) box.2
  simp only [lineEnd]
  omega

theorem line_token {text : Bytes} {r : TaskSyntax} {t : Token} (ok : lineOk text r = true)
    (ht : t ∈ r.lineTokens text) : tokenOk text t = true ∧ r.checkbox.stop ≤ t.span.start ∧
      t.span.stop ≤ lineEnd text r := by
  have box := box_inside ok
  obtain ⟨_, htoks, _⟩ := (checks_an_open_task_line text r).1 ok
  have hholds := (List.mem_filter.1 ht).2
  simp only [TaskSyntax.holds, Bool.and_eq_true, decide_eq_true_eq] at hholds
  have tok := htoks t (List.mem_filter.1 ht).1 hholds.1 hholds.2
  refine ⟨tok, hholds.1, ?_⟩
  have b := tokenOk_bounds tok
  have len := slice_length text (a := r.checkbox.stop) (b := r.lineStop text) box.2
  by_cases h : t.span.stop ≤ lineEnd text r
  · exact h
  · exfalso
    obtain ⟨c, hc, blank⟩ := blank_tail (slice text ⟨r.checkbox.stop, r.lineStop text⟩)
      (t.arg.stop - r.checkbox.stop) (by simp only [lineEnd] at h; omega) (by omega)
    have byte := slice_reads_the_bytes_of_the_span text ⟨r.checkbox.stop, r.lineStop text⟩
      (t.arg.stop - r.checkbox.stop)
    simp only at byte
    rw [ite_eq_left (by omega), show r.checkbox.stop + (t.arg.stop - r.checkbox.stop) = t.arg.stop by
      omega, hc, b.2.2.2.2.2] at byte
    cases byte
    simp [isBlank] at blank

theorem valid_on_line {text : Bytes} {r : TaskSyntax} {m : Meaning} {t : Token}
    (h : t ∈ validTokens text r m) : t ∈ r.lineTokens text ∧
      ∃ m', meaning text t = some m' ∧ sameKind m m' = true := by
  obtain ⟨on, kind⟩ := List.mem_filter.1 h
  refine ⟨on, ?_⟩
  cases hm : meaning text t with
  | none => rw [hm] at kind; cases kind
  | some m' => rw [hm] at kind; exact ⟨m', rfl, kind⟩

theorem puts_bounds {text : Bytes} {r : TaskSyntax} {x : Splice} {m : Meaning}
    (ok : lineOk text r = true) (h : Puts text r x m) :
    r.checkbox.stop ≤ x.span.start ∧ x.span.start ≤ x.span.stop ∧
      x.span.stop ≤ lineEnd text r := by
  have ends := line_end_bounds ok
  rcases h with ⟨_, p, rfl | rfl, rfl⟩ | ⟨t, rest, list, h⟩
  · exact ⟨ends.1, Nat.le_refl _, Nat.le_refl _⟩
  · exact ⟨Nat.le_refl _, Nat.le_refl _, ends.1⟩
  · obtain ⟨on, _⟩ := valid_on_line (show t ∈ validTokens text r m by rw [list]; simp)
    obtain ⟨tok, low, high⟩ := line_token ok on
    have b := tokenOk_bounds tok
    rcases h with ⟨_, rfl⟩ | ⟨d, _, rfl⟩ <;> dsimp only <;> omega

theorem tokens_apart {text : Bytes} {r : TaskSyntax} {a b : Token} (ok : lineOk text r = true)
    (ha : a ∈ r.lineTokens text) (hb : b ∈ r.lineTokens text) (ne : a ≠ b) :
    a.span.stop ≤ b.span.start ∨ b.span.stop ≤ a.span.start := by
  have all : ∀ l : List Token, l.Pairwise (fun a b => a.span.stop ≤ b.span.start) →
      a ∈ l → b ∈ l → a.span.stop ≤ b.span.start ∨ b.span.stop ≤ a.span.start := by
    intro l hl
    induction hl with
    | nil => intro h; cases h
    | cons first _ ih =>
      intro h1 h2
      rcases List.mem_cons.1 h1 with rfl | h1' <;> rcases List.mem_cons.1 h2 with rfl | h2'
      · exact absurd rfl ne
      · exact Or.inl (first b h2')
      · exact Or.inr (first a h1')
      · exact ih h1' h2'
  exact all _ ((checks_an_open_task_line text r).1 ok).2.2 ha hb

theorem puts_apart {text : Bytes} {r : TaskSyntax} {x y : Splice} {m m' : Meaning}
    (ok : lineOk text r = true) (hx : Puts text r x m) (hy : Puts text r y m')
    (kinds : ∀ k, sameKind m k = true → sameKind m' k = false) :
    x.span.stop ≤ y.span.start ∨ y.span.stop ≤ x.span.start := by
  have bx := puts_bounds ok hx
  have by_ := puts_bounds ok hy
  rcases hx with ⟨none, p, hp, rfl⟩ | ⟨t, rest, list, h⟩
  · rcases hp with rfl | rfl
    · exact Or.inr by_.2.2
    · exact Or.inl by_.1
  · rcases hy with ⟨none, p, hp, rfl⟩ | ⟨t', rest', list', h'⟩
    · rcases hp with rfl | rfl
      · exact Or.inl bx.2.2
      · exact Or.inr bx.1
    · obtain ⟨on, k, hk, same⟩ := valid_on_line (show t ∈ validTokens text r m by rw [list]; simp)
      obtain ⟨on', k', hk', same'⟩ :=
        valid_on_line (show t' ∈ validTokens text r m' by rw [list']; simp)
      have ne : t ≠ t' := by
        rintro rfl
        rw [hk] at hk'
        cases hk'
        rw [kinds k same] at same'
        cases same'
      have b := tokenOk_bounds (line_token ok on).1
      have b' := tokenOk_bounds (line_token ok on').1
      have apart := tokens_apart ok on on' ne
      rcases h with ⟨_, rfl⟩ | ⟨d, _, rfl⟩ <;> rcases h' with ⟨_, rfl⟩ | ⟨d', _, rfl⟩ <;>
        dsimp only <;> omega

inductive SetCase (text : Bytes) (r : TaskSyntax) : Action → List Splice → Prop where
  | one {a : Action} {m : Meaning} {x : Splice} (only : asked a = [m]) (puts : Puts text r x m) :
    SetCase text r a [x]
  | ruleFirst {rule : Rule} {d : Date} {x y : Splice} (px : Puts text r x (.repeats rule))
    (py : Puts text r y (.sched d)) (order : x.span.stop ≤ y.span.start) :
    SetCase text r (.setRepeat rule (some d)) [x, y]
  | dateFirst {rule : Rule} {d : Date} {x y : Splice} (px : Puts text r x (.repeats rule))
    (py : Puts text r y (.sched d)) (order : y.span.stop ≤ x.span.start) :
    SetCase text r (.setRepeat rule (some d)) [y, x]

theorem rule_or_sched (rule : Rule) (d : Date) (k : Meaning)
    (h : sameKind (.repeats rule) k = true) : sameKind (.sched d) k = false := by
  cases k <;> first | rfl | cases h

theorem set_cases {path : Nat} {text : Bytes} {r : TaskSyntax} {new : Task} {a : Action}
    {edits : List Splice} (ok : lineOk text r = true) (hset : setsTokens a = true)
    (hed : edits ∈ permitted text r (taskOf path text r) new a) : SetCase text r a edits := by
  cases a with
  | done | cancel | defer _ | deferDay | removeInvalid | removeRepeat => cases hset
  | setDue d =>
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hed
    exact .one rfl (due_puts ok hx)
  | setRepeat rule to =>
    cases to with
    | none =>
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hed
      exact .one rfl (rule_puts ok hx)
    | some d =>
      have noRule : (taskOf path text r).rule.isNone = true →
          validTokens text r (.repeats rule) = [] := by
        intro h
        have tokens := repeat_tokens text r
        rw [head_is_none (repeatTokens text r) (by
          rw [show (taskOf path text r).rule = (repeatTokens text r).head?.map (·.2) from rfl] at h
          cases hs : (repeatTokens text r).head?.map (·.2) with
          | none => rfl
          | some _ => rw [hs] at h; cases h)] at tokens
        exact tokens.symm
      have noSched : (taskOf path text r).sched.isNone = true →
          validTokens text r (.sched d) = [] := by
        intro h
        have tokens := sched_tokens text r
        rw [head_is_none (schedTokens text r) (by
          rw [show (taskOf path text r).sched = (schedTokens text r).head?.map (·.2) from rfl] at h
          cases hs : (schedTokens text r).head?.map (·.2) with
          | none => rfl
          | some _ => rw [hs] at h; cases h)] at tokens
        exact tokens.symm
      simp only [permitted] at hed
      split at hed
      · rename_i bare
        rw [Bool.and_eq_true] at bare
        rw [places_are ok] at hed
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hed
        have hp' : p = lineEnd text r ∨ p = r.checkbox.stop := by simpa using hp
        exact .ruleFirst (Or.inl ⟨noRule bare.1, p, hp', rfl⟩) (Or.inl ⟨noSched bare.2, p, hp', rfl⟩)
          (Nat.le_refl _)
      · rename_i bare
        obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hed
        obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hy
        have px := rule_puts ok hx
        have py := sched_puts ok hy'
        split
        · rename_i order
          exact .ruleFirst px py order
        · rename_i order
          exact .dateFirst px py ((puts_apart ok px py (rule_or_sched rule d)).resolve_left order)

theorem set_edits_put {text : Bytes} {r : TaskSyntax} {a : Action} {edits : List Splice}
    (h : SetCase text r a edits) : ∀ x ∈ edits, ∃ m ∈ asked a, Puts text r x m := by
  cases h with
  | one only puts => intro x hx; rw [List.mem_singleton] at hx; subst hx; exact ⟨_, by simp [only], puts⟩
  | ruleFirst px py _ | dateFirst px py _ =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · first | exact ⟨_, by simp [asked], px⟩ | exact ⟨_, by simp [asked], py⟩
    · rw [List.mem_singleton] at hx
      subst hx
      first | exact ⟨_, by simp [asked], py⟩ | exact ⟨_, by simp [asked], px⟩

theorem set_edits_in_order {text : Bytes} {r : TaskSyntax} {a : Action} {edits : List Splice}
    (h : SetCase text r a edits) : edits ≠ [] ∧
      edits.Pairwise (fun a b => a.span.stop ≤ b.span.start) := by
  cases h <;> simp_all

def plainByte (b : UInt8) : Bool := !isEol b && b != 41 && b != 64 && decide (b.toNat < 128)

theorem digit_plain : ∀ n < 10, plainByte (digitByte n) = true := by decide

theorem decimal_plain (n : Nat) : (decimal n).all plainByte = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold decimal
    split
    · simp [digit_plain n (by omega)]
    · rw [List.all_append, ih (n / 10) (by omega)]
      simp [digit_plain (n % 10) (by omega)]

theorem formatInterval_plain (i : Interval) : (formatInterval i).all plainByte = true := by
  rw [formatInterval, toDigits_is_decimal, List.all_append, decimal_plain]
  cases i.unit <;> decide

theorem formatDate_plain (d : Date) : (formatDate d).all plainByte = true := by
  have dash : plainByte 45 = true := by decide
  have one : ∀ n : Int, plainByte (digit n) = true := fun n =>
    digit_plain (n % 10).toNat (by have := Int.emod_lt_of_pos n (show (0 : Int) < 10 by omega); omega)
  simp only [formatDate, List.all_cons, List.all_nil, one, dash, Bool.and_self]

def nameOf : Meaning → Bytes
  | .sched _ => schedName
  | .due _ => dueName
  | .repeats (.every _) => everyName
  | .repeats (.after _) => afterName
  | .invalid => []

def argOf : Meaning → Bytes
  | .sched d => formatDate d
  | .due d => formatDate d
  | .repeats (.every i) => formatInterval i
  | .repeats (.after i) => formatInterval i
  | .invalid => []

theorem token_text {m : Meaning} (valid : m ≠ .invalid) :
    tokenText m = 64 :: nameOf m ++ 40 :: argOf m ++ [41] := by
  rcases m with _ | _ | (_ | _) | _ <;> first | rfl | exact absurd rfl valid

theorem name_plain (m : Meaning) : (nameOf m).all lowercase = true ∧
    (nameOf m).all plainByte = true := by
  have all : ∀ n ∈ [schedName, dueName, everyName, afterName, []],
      n.all lowercase = true ∧ n.all plainByte = true := by decide
  rcases m with _ | _ | (_ | _) | _ <;> exact all _ (by simp [nameOf])

theorem arg_plain (m : Meaning) : (argOf m).all plainByte = true := by
  rcases m with _ | _ | (_ | _) | _ <;>
    first | exact formatDate_plain _ | exact formatInterval_plain _ | rfl

theorem all_weaken {p q : UInt8 → Bool} {l : Bytes} (h : l.all p = true)
    (w : ∀ b, p b = true → q b = true) : l.all q = true :=
  List.all_eq_true.2 (fun b hb => w b (List.all_eq_true.1 h b hb))

def lineByte (b : UInt8) : Bool := !isEol b && decide (b.toNat < 128)

theorem plain_is_line (b : UInt8) (h : plainByte b = true) : lineByte b = true := by
  simp only [plainByte, lineByte, Bool.and_eq_true] at h ⊢
  exact ⟨h.1.1.1, h.2⟩

theorem token_text_line (m : Meaning) : (tokenText m).all lineByte = true := by
  by_cases valid : m = .invalid
  · subst valid; rfl
  · have name := all_weaken (name_plain m).2 plain_is_line
    have arg := all_weaken (arg_plain m) plain_is_line
    have marks : lineByte 64 = true ∧ lineByte 40 = true ∧ lineByte 41 = true := by decide
    simp only [token_text valid, List.all_append, List.all_cons, List.all_nil, name, arg, marks,
      Bool.and_self]

theorem puts_line {text : Bytes} {r : TaskSyntax} {x : Splice} {m : Meaning}
    (h : Puts text r x m) : x.put.all lineByte = true := by
  have blank : lineByte 32 = true := by decide
  rcases h with ⟨_, p, _, rfl⟩ | ⟨t, rest, _, ⟨_, rfl⟩ | ⟨d, _, rfl⟩⟩
  · simp only [insertAt, List.all_cons, blank, token_text_line, Bool.and_self]
  · exact token_text_line m
  · exact all_weaken (formatDate_plain d) plain_is_line

theorem checkbox_bounds {text : Bytes} {r : TaskSyntax} (ok : lineOk text r = true) :
    r.lineStart text ≤ r.checkbox.start ∧ r.checkbox.stop = r.checkbox.start + 3 := by
  obtain ⟨⟨_, _, htxt, hcb⟩, _, _⟩ := (checks_an_open_task_line text r).1 ok
  have hlen : r.checkbox.start ≤ text.length := by
    have := congrArg List.length htxt
    simp [hcb] at this ⊢
    omega
  refine ⟨?_, by simp [hcb]⟩
  simp [TaskSyntax.lineStart, lineStart]
  omega

theorem set_tokens_insideLine {path : Nat} {text : Bytes} {r : TaskSyntax} {new : Task} {a : Action}
    {edits : List Splice} (ok : lineOk text r = true) (hset : setsTokens a = true)
    (hed : edits ∈ permitted text r (taskOf path text r) new a) :
    insideLine text (r.lineStart text) edits = true := by
  have same := set_cases ok hset hed
  have hstop_eq : lineStop text (r.lineStart text) = r.lineStop text := by
    show lineStop text (lineStart text r.checkbox.start) = lineStop text r.checkbox.start
    have h1 := isLineAt_everywhere text r.checkbox.start
    have h2 := isLineAt_is_lineAt h1
    rw [← lineStop_eq text (lineStart text r.checkbox.start), ← lineStop_eq text r.checkbox.start,
      h2.1, h2.2]
  have box := checkbox_bounds ok
  have ends := line_end_bounds ok
  obtain ⟨ne, order⟩ := set_edits_in_order same
  simp only [insideLine, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff]
  refine ⟨⟨ne, fun x hx => ?_⟩, order⟩
  obtain ⟨m, _, puts⟩ := set_edits_put same x hx
  have b := puts_bounds ok puts
  refine ⟨⟨⟨by omega, b.2.1⟩, by omega⟩, fun c hc => ?_⟩
  have line := List.all_eq_true.1 (puts_line puts) c hc
  simp only [lineByte, Bool.and_eq_true, Bool.not_eq_true'] at line
  exact line.1

end AnthologyWriteback
