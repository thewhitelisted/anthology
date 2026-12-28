import AnthologyWriteback.RunFacts

namespace AnthologyWriteback

open Anthology AnthologyAgenda
open AnthologyParse (Span)

theorem follows_locate_rule_proof : FollowsLocateRule locate := by
  intro file entries s
  let matches_ := entries.filter (fun o => decide (Candidate file s o))
  have hloc := locate_finds_the_only_match file entries s matches_ rfl
  have hcount : entries.countP (fun o => decide (Candidate file s o)) = matches_.length :=
    List.countP_eq_length_filter
  constructor
  · intro e
    constructor
    · intro h
      have hne : matches_ ≠ [] := by
        intro hempty
        rw [hloc.1 hempty] at h
        cases h
      have hcert_len : (file = s.seen.file ∨
          s.seen.lines.count s.line = 1 ∧ copies (bodyOf file) s.line = 1) ∧
          matches_.length = 1 := by
        by_cases hcond : (file = s.seen.file ∨
            s.seen.lines.count s.line = 1 ∧ copies (bodyOf file) s.line = 1) ∧
            matches_.length = 1
        · exact hcond
        · rw [hloc.2.2 hne hcond] at h
          cases h
      obtain ⟨hcert, hlen⟩ := hcert_len
      match hm : matches_ with
      | [] => exact absurd rfl hne
      | [x] =>
        have hfound := hloc.2.1 x rfl hcert
        rw [hfound] at h
        cases h
        have hmem : e ∈ matches_ := by rw [hm]; simp
        have ⟨he, hcand⟩ := List.mem_filter.1 hmem
        refine ⟨he, of_decide_eq_true hcand, by rw [hcount, hlen], fun hne_file => ?_⟩
        rcases hcert with hEq | hUniq
        · exact absurd hEq hne_file
        · exact hUniq
      | _ :: _ :: _ => simp at hlen
    · rintro ⟨he, hcand, hone, hdiff⟩
      have hlen : matches_.length = 1 := by rw [← hcount]; exact hone
      have hmem : e ∈ matches_ := List.mem_filter.2 ⟨he, decide_eq_true hcand⟩
      have hcert : file = s.seen.file ∨
          s.seen.lines.count s.line = 1 ∧ copies (bodyOf file) s.line = 1 := by
        by_cases hEq : file = s.seen.file
        · exact Or.inl hEq
        · exact Or.inr (hdiff hEq)
      match hm : matches_ with
      | [] => simp at hlen
      | [x] =>
        rw [List.mem_singleton] at hmem
        subst hmem
        exact hloc.2.1 e rfl hcert
      | _ :: _ :: _ => simp at hlen
  · constructor
    · intro h e he hcand
      have hmem : e ∈ matches_ := List.mem_filter.2 ⟨he, decide_eq_true hcand⟩
      have hne : matches_ ≠ [] := List.ne_nil_of_mem hmem
      by_cases hcond : (file = s.seen.file ∨
          s.seen.lines.count s.line = 1 ∧ copies (bodyOf file) s.line = 1) ∧
          matches_.length = 1
      · match hm : matches_ with
        | [] => exact absurd rfl hne
        | [x] =>
          rw [hloc.2.1 x rfl hcond.1] at h
          cases h
        | _ :: _ :: _ => simp at hcond
      · rw [hloc.2.2 hne hcond] at h
        cases h
    · intro hnone
      have hempty : matches_ = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        simp [hnone e he]
      exact hloc.1 hempty

theorem entry_is_its_whole_line_proof : EntryIsItsWholeLine entriesOf := by
  intro parse path text
  obtain ⟨hsrc, hmem⟩ := reads_every_task parse path text
  refine ⟨hsrc, fun e he => ?_⟩
  have h := hmem e he
  exact ⟨h.1, entry_line he, fun hle => ⟨(h.2.2.2.2.2.2.2.1 hle).2.1, (h.2.2.2.2.2.2.2.1 hle).2.2⟩⟩

theorem list_first_some {α β : Type} (l : List α) (f : α → Option β) :
    (∀ x ∈ l, f x = none) ∨
      ∃ pre x post v, l = pre ++ x :: post ∧ (∀ o ∈ pre, f o = none) ∧ f x = some v := by
  induction l with
  | nil => exact Or.inl (fun _ h => nomatch h)
  | cons a rest ih =>
    cases ha : f a with
    | some v => exact Or.inr ⟨[], a, rest, v, rfl, (fun _ h => nomatch h), ha⟩
    | none =>
      rcases ih with hnone | ⟨pre, x, post, v, hsplit, hpre, hx⟩
      · exact Or.inl (fun y hy => by
          rcases List.mem_cons.1 hy with rfl | hrest
          · exact ha
          · exact hnone y hrest)
      · exact Or.inr ⟨a :: pre, x, post, v, by rw [hsplit]; rfl, fun o ho => by
          rcases List.mem_cons.1 ho with rfl | hopre
          · exact ha
          · exact hpre o hopre, hx⟩

theorem firstCounts_of_firstOf {α : Type} (text : Bytes) (tokens : List Token)
    (wanted : Meaning → Bool) (extract : Meaning → Option α) (wrap : α → Meaning)
    (hmatch : ∀ m, (extract m = none → wanted m = false) ∧
      ∀ v, extract m = some v → m = wrap v ∧ wanted m = true)
    (hpw : tokens.Pairwise (fun a b => a.span.start < b.span.start))
    {opt : Option α} (hfirst : FirstOf tokens (fun t => (meaning text t).bind extract) opt) :
    FirstCounts text tokens wanted (opt.map wrap) := by
  rcases list_first_some tokens (fun t => (meaning text t).bind extract) with hnone |
      ⟨pre, t, post, v, hsplit, hpre, ht⟩
  · have hopt := hfirst.1 hnone
    rw [hopt]
    simp only [Option.map_none, FirstCounts]
    intro x hx
    have hnx := hnone x hx
    cases hm : meaning text x with
    | none => rfl
    | some m =>
      rw [hm] at hnx
      exact (hmatch m).1 hnx
  · have hopt := hfirst.2 pre t post v hsplit hpre ht
    rw [hopt]
    simp only [Option.map_some, FirstCounts]
    cases hm : meaning text t with
    | none => simp [hm] at ht
    | some m =>
      rw [hm] at ht
      obtain ⟨rfl, hw⟩ := (hmatch m).2 v ht
      refine ⟨hw, t, by rw [hsplit]; simp, hm, fun o ho hlt => ?_⟩
      rw [hsplit] at ho hpw
      have hpw' := List.pairwise_append.1 hpw
      rcases List.mem_append.1 ho with hopre | hotpost
      · have hno := hpre o hopre
        cases hmo : meaning text o with
        | none => rfl
        | some mo =>
          rw [hmo] at hno
          exact (hmatch mo).1 hno
      · rcases List.mem_cons.1 hotpost with rfl | hopost
        · omega
        · have hgt := (List.pairwise_cons.1 hpw'.2.1).1 o hopost
          omega

theorem first_valid_token_counts_proof : FirstValidTokenCounts entriesOf := by
  intro parse path text e he
  have h := (reads_every_task parse path text).2 e he
  dsimp only at h ⊢
  refine ⟨h.2.1, ?_, fun hpw => ⟨?_, ?_, ?_⟩, fun hpw => ⟨?_, ?_⟩⟩
  · rw [h.2.2.2.2.2.1, List.countP_eq_length_filter]
    congr 1
    refine List.filter_congr (fun t _ => ?_)
    cases meaning text t with
    | none => rfl
    | some m => cases m <;> rfl
  · refine firstCounts_of_firstOf text _ Meaning.isSched asSched Meaning.sched (fun m => ?_) hpw h.2.2.1
    cases m <;> simp [asSched, Meaning.isSched]
  · refine firstCounts_of_firstOf text _ Meaning.isDue asDue Meaning.due (fun m => ?_) hpw h.2.2.2.1
    cases m <;> simp [asDue, Meaning.isDue]
  · refine firstCounts_of_firstOf text _ Meaning.isRepeat asRepeat Meaning.repeats (fun m => ?_) hpw h.2.2.2.2.1
    cases m <;> simp [asRepeat, Meaning.isRepeat]
  · intro hempty
    rw [h.2.2.2.2.2.2.1, hempty]
    rfl
  · intro p hp hmin
    rw [h.2.2.2.2.2.2.1]
    cases hps : e.source.priorities.filter (fun p => onLine e p.1) with
    | nil => rw [hps] at hp; cases hp
    | cons a rest =>
      rw [hps] at hp hpw hmin
      rcases List.mem_cons.1 hp with rfl | hrest
      · rfl
      · have hlt := (List.pairwise_cons.1 hpw).1 p hrest
        have hle := hmin a List.mem_cons_self
        omega

theorem repeat_flag_is_one_step_past_max_proof : RepeatFlagIsOneStepPastMax entriesOf := by
  intro parse path text e he
  have hre := (reads_every_task parse path text).2 e he
  have hflag : e.task.pastMax = stepPastMax e.task := by
    have h := congrArg Task.pastMax hre.2.2.2.2.2.2.2.2.2.2.2
    exact h.symm
  rw [hflag]
  unfold stepPastMax Task.placement stepOnce
  cases hr : e.task.rule with
  | none => simp
  | some rule =>
    cases hp : e.task.sched.or e.task.due with
    | none => simp
    | some placed => simp

theorem title_is_the_visible_words_proof : TitleIsTheVisibleWords entriesOf := by
  intro parse path text e he
  obtain ⟨r, _, rfl⟩ := List.mem_map.1 he
  have htitle := title_shows_the_visible_words text r
  show (entryOf path text r).task.text = textKey ([32].intercalate (words (visible text (entryOf path text r))))
  have htext : (entryOf path text r).task.text = textKey (title text r) := rfl
  rw [htext, htitle]
  congr 3
  unfold visible
  have hstop : (entryOf path text r).offset + (entryOf path text r).line.length = r.lineStop text := by
    show AnthologyWriteback.lineStart text r.checkbox.start + (lineAt text r.checkbox.start).length =
      AnthologyWriteback.lineStop text r.checkbox.start
    exact lineStop_eq text r.checkbox.start
  have hrange : List.range' r.checkbox.stop (AnthologyWriteback.lineStop text r.checkbox.start - r.checkbox.stop) =
      (List.range ((entryOf path text r).offset + (entryOf path text r).line.length)).drop r.checkbox.stop := by
    rw [hstop, List.range_eq_range', List.drop_range']
    simp [TaskSyntax.lineStop]
  rw [hrange]
  congr 2
  funext pos
  have htok : r.lineTokens text = r.tokens.filter (fun t => onLine (entryOf path text r) t.span) :=
    List.filter_congr (fun t _ => holds_is_onLine path text r t.span)
  have hpri : r.linePriorities text = r.priorities.filter (fun p => onLine (entryOf path text r) p.1) :=
    List.filter_congr (fun p _ => holds_is_onLine path text r p.1)
  rw [htok, hpri]
  simp only [List.any_filter, entryOf, onLine, Bool.decide_and]
  congr 1
  · congr 1
    refine List.any_congr rfl (fun t => ?_)
    cases meaning text t <;> grind
  · congr 1
    refine List.any_congr rfl (fun p => ?_)
    grind

theorem dates_round_trip_proof : DatesRoundTrip parseDate formatDate := by
  constructor
  · intro d hd
    obtain ⟨a, b, c, d', e, f, g, h, small, hfmt, hy, hm, hday⟩ := writes_year_month_day d hd
    rw [hfmt, (reads_year_month_day _ d).2 ⟨hd.1, a, b, c, d', e, f, g, h, small, rfl, by
      cases d; simp_all⟩]
  · intro arg d hread
    obtain ⟨hvalid, a, b, c, d', e, f, g, h, small, rfl, rfl⟩ := (reads_year_month_day arg d).1 hread
    obtain ⟨ha, hb, hc, hd', he, hf, hg, hh⟩ := small
    have hin : InRange ⟨1000 * a + 100 * b + 10 * c + d', 10 * e + f, 10 * g + h⟩ :=
      ⟨hvalid, by simp only; omega, by simp only; omega⟩
    refine ⟨hin, ?_⟩
    obtain ⟨a', b', c', d'', e', f', g', h', small', hfmt, hy, hm, hday⟩ := writes_year_month_day _ hin
    obtain ⟨ha', hb', hc', hd'', he', hf', hg', hh'⟩ := small'
    simp only at hy hm hday
    have : a' = a ∧ b' = b ∧ c' = c ∧ d'' = d' ∧ e' = e ∧ f' = f ∧ g' = g ∧ h' = h := by omega
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := this
    exact hfmt

end AnthologyWriteback
