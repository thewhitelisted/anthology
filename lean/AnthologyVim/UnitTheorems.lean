import AnthologyVim.UnitSpec
import AnthologyVim.SelectionProof

namespace AnthologyVim

theorem emoji_presentation_is_emoji : EmojiPresentationIsEmoji .correct := by
  intro f he ht hp
  rcases f with ⟨fe, fp, fm, ft, fw, fs⟩
  simp only at he ht hp
  cases fe <;> cases fp <;> cases fm <;> cases ft <;>
    simp_all [ClusterFacts.classWith, ClusterFacts.showsAsEmoji, ClassPolicy.correct]

theorem text_presentation_keeps_scalar_class : TextPresentationKeepsScalarClass .correct := by
  intro f h
  rcases f with ⟨fe, fp, fm, ft, fw, fs⟩
  simp only at h
  cases fe <;> cases fp <;> cases fm <;> cases ft <;>
    simp_all [ClusterFacts.classWith, ClusterFacts.showsAsEmoji, ClassPolicy.correct]

private theorem takeWhile_length_le {α : Type} (q : α → Bool) (l : List α) :
    (l.takeWhile q).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    simp only [List.takeWhile_cons]
    split <;> simp <;> omega

private theorem takeWhile_holds {α : Type} (q : α → Bool) :
    ∀ (l : List α) (i : Nat), i < (l.takeWhile q).length → ∃ x, l[i]? = some x ∧ q x = true
  | [], i, h => by simp at h
  | x :: rest, i, h => by
    simp only [List.takeWhile_cons] at h
    split at h
    · rename_i hx
      cases i with
      | zero => exact ⟨x, rfl, hx⟩
      | succ i =>
        simp only [List.length_cons] at h
        simpa using takeWhile_holds q rest i (by omega)
    · simp at h

private theorem takeWhile_stops {α : Type} (q : α → Bool) :
    ∀ (l : List α) (x : α), l[(l.takeWhile q).length]? = some x → q x = false
  | [], x, h => by simp at h
  | y :: rest, x, h => by
    simp only [List.takeWhile_cons] at h
    split at h
    · simpa using takeWhile_stops q rest x (by simpa using h)
    · rename_i hy
      simp at h
      subst h
      simpa using hy

private theorem rev_take_get {α : Type} (l : List α) (hit i : Nat) (hi : i < hit) (hh : hit ≤ l.length) :
    (l.take hit).reverse[i]? = l[hit - 1 - i]? := by
  rw [List.getElem?_reverse (by simp; omega)]
  simp only [List.length_take]
  rw [List.getElem?_take]
  have : min hit l.length = hit := by omega
  rw [this]
  simp [show hit - 1 - i < hit by omega]

private theorem drop_get {α : Type} (l : List α) (hit i : Nat) :
    (l.drop hit)[i]? = l[hit + i]? := by
  simp [List.getElem?_drop]

private abbrev leftLen (cls : List WordClass) (hit : Nat) (c : WordClass) : Nat :=
  ((cls.take hit).reverse.takeWhile (fun x => decide (c = x))).length

private abbrev rightLen (cls : List WordClass) (hit : Nat) (c : WordClass) : Nat :=
  ((cls.drop hit).takeWhile (fun x => decide (c = x))).length

private theorem runStart_correct (cls : List WordClass) (hit : Nat) (c : WordClass) :
    runStartWith .correct cls hit c = hit - leftLen cls hit c := rfl

private theorem runEnd_correct (cls : List WordClass) (hit : Nat) (c : WordClass) :
    runEndWith .correct cls hit c = hit + rightLen cls hit c := rfl

private theorem left_len_le (cls : List WordClass) (hit : Nat) (c : WordClass) (hh : hit < cls.length) :
    leftLen cls hit c ≤ hit := by
  have := takeWhile_length_le (fun x => decide (c = x)) (cls.take hit).reverse
  simp only [List.length_reverse, List.length_take] at this
  simp only [leftLen]
  omega

private theorem right_len_pos (cls : List WordClass) (hit : Nat) (c : WordClass)
    (h : cls[hit]? = some c) : 0 < rightLen cls hit c := by
  have hd : (cls.drop hit)[0]? = some c := by rw [drop_get]; simpa using h
  simp only [rightLen]
  match hl : cls.drop hit, hd with
  | x :: rest, hd =>
    simp at hd
    subst hd
    simp

private theorem right_len_le (cls : List WordClass) (hit : Nat) (c : WordClass) :
    hit + rightLen cls hit c ≤ cls.length ∨ cls.length ≤ hit := by
  have := takeWhile_length_le (fun x => decide (c = x)) (cls.drop hit)
  simp only [List.length_drop] at this
  simp only [rightLen]
  omega

theorem word_run_contains_hit : WordRunContainsHit .correct := by
  intro cls hit c h
  have hh : hit < cls.length := (List.getElem?_eq_some_iff.mp h).1
  have hpos := right_len_pos cls hit c h
  have hle := right_len_le cls hit c
  rw [runStart_correct, runEnd_correct]
  exact ⟨by omega, by omega, by omega⟩

theorem word_run_uniform : WordRunUniform .correct := by
  intro cls hit c j h hs he
  have hh : hit < cls.length := (List.getElem?_eq_some_iff.mp h).1
  rw [runStart_correct] at hs
  rw [runEnd_correct] at he
  by_cases hj : j < hit
  · have hll := left_len_le cls hit c hh
    have hi : hit - 1 - j < leftLen cls hit c := by omega
    obtain ⟨x, hx, hq⟩ := takeWhile_holds _ _ _ hi
    rw [rev_take_get cls hit _ (by omega) (by omega)] at hx
    have : hit - 1 - (hit - 1 - j) = j := by omega
    rw [this] at hx
    simp at hq
    rw [hx, hq]
  · have hi : j - hit < rightLen cls hit c := by omega
    obtain ⟨x, hx, hq⟩ := takeWhile_holds _ _ _ hi
    rw [drop_get, show hit + (j - hit) = j by omega] at hx
    simp at hq
    rw [hx, hq]

theorem word_run_maximal : WordRunMaximal .correct := by
  intro cls hit c h
  have hh : hit < cls.length := (List.getElem?_eq_some_iff.mp h).1
  rw [runStart_correct, runEnd_correct]
  constructor
  · intro j hj hcj
    have hll := left_len_le cls hit c hh
    have hx : (cls.take hit).reverse[leftLen cls hit c]? = some c := by
      rw [rev_take_get cls hit _ (by omega) (by omega)]
      rw [← hcj]
      congr 1
      omega
    have := takeWhile_stops _ _ _ hx
    simp at this
  · intro hce
    have hx : (cls.drop hit)[rightLen cls hit c]? = some c := by
      rw [drop_get]
      exact hce
    have := takeWhile_stops _ _ _ hx
    simp at this

theorem units_reject_non_boundary : UnitsRejectNonBoundary .correct := by
  intro b at_ h
  simp [ClassedBuffer.wordAtWith, ClassedBuffer.lineAtWith, UnitPolicy.correct, h]

theorem span_covers_both_units : SpanCoversBothUnits .correct := by
  intro o t ht
  rcases o with ⟨os, oe⟩
  rcases t with ⟨ts, te⟩
  rcases ht with ⟨ho, htt, hrel⟩
  simp only at ho htt
  simp only [spanningUnitsWith, SpanPolicy.correct, ↓reduceIte]
  rcases hrel with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [ByteRange.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [Nat.lt_irrefl, ↓reduceIte]
    exact ⟨by omega, by omega, by trivial⟩
  · simp only at h1 h2
    simp only [h2, ↓reduceIte]
    exact ⟨by omega, by omega, by trivial⟩
  · simp only at h1 h2
    simp only [show ¬ ts < os by omega, ↓reduceIte]
    exact ⟨by omega, by omega, by trivial⟩

theorem span_head_follows_target : SpanHeadFollowsTarget .correct := by
  intro o t ht
  rcases o with ⟨os, oe⟩
  rcases t with ⟨ts, te⟩
  rcases ht with ⟨ho, htt, hrel⟩
  simp only at ho htt
  simp only [spanningUnitsWith, SpanPolicy.correct, ↓reduceIte]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp [h]
  · simp only [show ¬ ts < os by omega, ↓reduceIte, true_and]
    rcases hrel with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [ByteRange.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp
    · simp only at h1 h2
      omega
    · simp only at h1 h2
      omega

theorem enter_visual_from_allowed_modes : EnterVisualFromAllowedModes .correct := by
  intro s kind sel hc hm
  rcases hm with hm | hm | ⟨k, hm⟩ <;>
    simp [enterVisualWith, VisualEntryPolicy.correct, VisualEntryPolicy.entryMode, hm, hc]

theorem enter_visual_refuses_other_modes : EnterVisualRefusesOtherModes .correct := by
  intro s kind sel h
  rcases h with hm | hc
  · have hmode : VisualEntryPolicy.correct.entryMode s.mode = false := by
      cases hs : s.mode with
      | normal => exact absurd (Or.inl hs) hm
      | operatorPending => exact absurd (Or.inr (Or.inl hs)) hm
      | visual k => exact absurd (Or.inr (Or.inr ⟨k, hs⟩)) hm
      | insert => rfl
      | replace => rfl
      | search => rfl
      | commandLine => rfl
    simp [enterVisualWith, hmode]
  · simp [enterVisualWith, VisualEntryPolicy.correct, hc]

theorem leave_visual_returns_to_normal : LeaveVisualReturnsToNormal .correct := by
  intro s k at_ hm hc
  simp [leaveVisualWith, VisualEntryPolicy.correct, Mode.isVisual, hm, hc]

theorem leave_visual_refuses_outside_visual : LeaveVisualRefusesOutsideVisual .correct := by
  intro s at_ h
  rcases h with hm | hc
  · have hv : s.mode.isVisual = false := by
      cases hs : s.mode with
      | visual k => exact absurd hs (hm k)
      | _ => rfl
    simp [leaveVisualWith, VisualEntryPolicy.correct, hv]
  · simp [leaveVisualWith, hc]

theorem total_shift (ls : List LineSpec) (acc : Nat) :
    ls.foldl (fun a l => a + l.totalLen) acc =
      acc + ls.foldl (fun a l => a + l.totalLen) 0 := by
  induction ls generalizing acc with
  | nil => simp
  | cons l rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (acc + l.totalLen), ih l.totalLen]
    omega

theorem lineOf_lands (o : Nat) :
    ∀ (ls : List LineSpec) (base idx : Nat), ls ≠ [] → base ≤ o →
      o ≤ base + ls.foldl (fun a l => a + l.totalLen) 0 →
      ∃ k lb, lineOfAux idx o (lineBoundsAux base ls) = idx + k ∧
        (lineBoundsAux base ls)[k]? = some lb ∧ lb.start ≤ o ∧
        (o < lb.end_ ∨
          (k + 1 = ls.length ∧ o = lb.end_ ∧ o = base + ls.foldl (fun a l => a + l.totalLen) 0))
  | [], _, _, h, _, _ => absurd rfl h
  | [l], base, idx, _, hb, hl => by
    refine ⟨0, ⟨base, base + l.contentLen, base + l.contentLen + l.breakLen⟩,
      by simp [lineBoundsAux, lineOfAux],
      by simp [lineBoundsAux], hb, ?_⟩
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, List.length_singleton,
      LineSpec.totalLen] at hl ⊢
    by_cases h : o < base + l.contentLen + l.breakLen
    · exact Or.inl h
    · exact Or.inr ⟨trivial, by omega, by omega⟩
  | l :: l2 :: rest, base, idx, _, hb, hl => by
    have hsplit : lineBoundsAux base (l :: l2 :: rest) =
        { start := base, contentEnd := base + l.contentLen,
          end_ := base + l.contentLen + l.breakLen } ::
          lineBoundsAux (base + l.contentLen + l.breakLen) (l2 :: rest) := rfl
    have htail : lineBoundsAux (base + l.contentLen + l.breakLen) (l2 :: rest) =
        { start := base + l.contentLen + l.breakLen,
          contentEnd := base + l.contentLen + l.breakLen + l2.contentLen,
          end_ := base + l.contentLen + l.breakLen + l2.contentLen + l2.breakLen } ::
          lineBoundsAux (base + l.contentLen + l.breakLen + l2.contentLen + l2.breakLen) rest := rfl
    have htot : base + (l :: l2 :: rest).foldl (fun a l => a + l.totalLen) 0 =
        (base + l.contentLen + l.breakLen) + (l2 :: rest).foldl (fun a l => a + l.totalLen) 0 := by
      simp only [List.foldl_cons, Nat.zero_add]
      rw [total_shift rest (l.totalLen + l2.totalLen), total_shift rest l2.totalLen]
      simp only [LineSpec.totalLen]
      omega
    rw [htot]
    by_cases hlt : o < base + l.contentLen + l.breakLen
    · refine ⟨0, _, ?_, by rw [hsplit]; rfl, by simpa using hb, Or.inl (by simpa using hlt)⟩
      rw [hsplit, htail]
      simp [lineOfAux, hlt]
    · obtain ⟨k, lb, hk, hlb, hs, he⟩ :=
        lineOf_lands o (l2 :: rest) (base + l.contentLen + l.breakLen) (idx + 1)
          (by simp) (by omega) (by rw [htot] at hl; exact hl)
      refine ⟨k + 1, lb, ?_, ?_, hs, ?_⟩
      · rw [hsplit, htail]
        simp only [lineOfAux, hlt, ↓reduceIte]
        rw [← htail, hk]
        omega
      · rw [hsplit]
        simpa using hlb
      · rcases he with he | ⟨hk1, he⟩
        · exact Or.inl he
        · exact Or.inr ⟨by simp only [List.length_cons] at hk1 ⊢; omega, he⟩

theorem line_at_is_containing_line : LineAtIsContainingLine .correct := by
  intro b at_ hwf hbd
  have hle := mem_boundaries_le_len hwf (by simpa [BufferModel.isGraphemeBoundary] using hbd)
  have hne : b.toBuffer.lines ≠ [] := by
    intro h
    simp [BufferModel.wf, h, linesWF] at hwf
  obtain ⟨k, lb, hk, hlb, hs, he⟩ :=
    lineOf_lands at_ b.toBuffer.lines 0 0 hne (Nat.zero_le _) (by simpa [BufferModel.len] using hle)
  have hof : b.toBuffer.lineOf at_ = k := by
    simp only [BufferModel.lineOf, BufferModel.lineBounds]
    rw [hk]
    omega
  refine ⟨lb, List.mem_of_getElem? hlb, ?_, hs, ?_⟩
  · simp only [ClassedBuffer.lineAtWith, UnitPolicy.correct, hbd, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, hof]
    simp only [BufferModel.lineBounds] at hlb ⊢
    simp [hlb]
  · rcases he with he | ⟨_, _, he⟩
    · exact Or.inl he
    · exact Or.inr (by simpa [BufferModel.len] using he)

end AnthologyVim
