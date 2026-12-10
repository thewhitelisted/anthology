import AnthologyParse.Blocks
import AnthologyParse.WrongModels

namespace AnthologyParse.Model

theorem build_defs_setext : (buildText "[a]: /u\nb\n=\n".toList).map Tree.span = [⟨0, 8⟩, ⟨8, 12⟩] := by
  decide +kernel

theorem build_gap : (buildText "a\n\nb\n".toList).map Tree.span = [⟨0, 2⟩, ⟨3, 5⟩] := by decide +kernel

theorem t2a_witness :
    tiles 5 ((buildText "a\n\nb\n".toList).map Tree.span) = [⟨0, 2⟩, ⟨2, 3⟩, ⟨3, 5⟩] ∧
      gaps 5 ((buildText "a\n\nb\n".toList).map Tree.span) = [⟨2, 3⟩] := by
  rw [build_gap]; decide

def defsIntoNext : List Span → List Span
  | a :: b :: rest => ⟨a.start, b.stop⟩ :: b :: rest
  | l => l

theorem t2a_wrong_model_fails :
    ¬ ∀ s : List Char, Covers 0 s.length (tiles s.length (defsIntoNext ((buildText s).map Tree.span))) := by
  intro h
  have := h "[a]: /u\nb\n=\n".toList
  rw [build_defs_setext] at this
  revert this
  decide

def twoItems : List Char := "- a\n- b\n".toList

theorem t3b_witness : ∃ t, Reach (buildText twoItems) t ∧ t.children.length = 2 := by
  have h : (buildText twoItems).map (fun t => t.children.length) = [2] := by decide +kernel
  cases hb : buildText twoItems with
  | nil => rw [hb] at h; simp at h
  | cons t ts => rw [hb] at h; simp at h; exact ⟨t, .top (by simp), h.1⟩

def Tree.endAtFirstChild : Tree → Tree
  | .mk tg s _ (c :: cs) ls => .mk tg s c.stop (c :: cs) ls
  | t => t

theorem t3b_inside_wrong_model_fails :
    ¬ ∀ s t, Reach ((buildText s).map Tree.endAtFirstChild) t → ∀ c ∈ t.children, c.stop ≤ t.stop := by
  intro h
  have : ((buildText twoItems).map Tree.endAtFirstChild).all
      (fun t => t.children.all (fun c => decide (c.stop ≤ t.stop))) = true := by
    simp only [List.all_eq_true, decide_eq_true_eq]
    exact fun t ht => h _ t (.top ht)
  revert this
  decide +kernel

def Tree.reverseChildren : Tree → Tree
  | .mk tg s e cs ls => .mk tg s e cs.reverse ls

def adjacentB : List Tree → Bool
  | a :: b :: rest => decide (a.stop ≤ b.start) && adjacentB (b :: rest)
  | _ => true

theorem adjacentB_of {ts : List Tree}
    (h : ∀ i (hi : i + 1 < ts.length), (ts[i]'(by omega)).stop ≤ (ts[i + 1]'hi).start) : adjacentB ts = true := by
  induction ts with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b r =>
      simp only [adjacentB, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨h 0 (by simp), ih fun i hi => ?_⟩
      have := h (i + 1) (by simp at hi ⊢; omega)
      simpa using this

theorem t3b_order_wrong_model_fails :
    ¬ ∀ s t, Reach ((buildText s).map Tree.reverseChildren) t →
      ∀ i (hi : i + 1 < t.children.length), (t.children[i]'(by omega)).stop ≤ (t.children[i + 1]'hi).start := by
  intro h
  have : ((buildText twoItems).map Tree.reverseChildren).all (fun t => adjacentB t.children) = true := by
    simp only [List.all_eq_true]
    exact fun t ht => adjacentB_of (h _ t (.top ht))
  revert this
  decide +kernel

end AnthologyParse.Model
