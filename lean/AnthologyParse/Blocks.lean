import AnthologyParse.ShapeOB

namespace AnthologyParse.Model

def Tree.children : Tree → List Tree
  | .mk _ _ _ cs _ => cs

def Tree.span (t : Tree) : Span := ⟨t.start, t.stop⟩

theorem toLines_flatten (s : List Char) : (toLines s).flatten = s := by
  fun_induction toLines s with
  | case1 => rfl
  | case2 s h ih => simp only [List.flatten_cons, ih, breakLine_append]

theorem toLines_length (s : List Char) : ((toLines s).map List.length).sum = s.length := by
  rw [← toLines_flatten s, List.length_flatten]
  simp [toLines_flatten]

theorem fits_ordered {lo hi : Nat} {ts : List Tree} (h : Fits lo hi ts) (hl : lo ≤ hi) :
    Ordered hi lo (ts.map Tree.span) := by
  induction h with
  | nil => exact hl
  | cons h1 h2 _ h4 _ _ ih => exact ⟨h1, h2, ih h4⟩

theorem t2a_blocks_and_gaps_tile (s : List Char) :
    Covers 0 s.length (tiles s.length ((buildText s).map Tree.span)) ∧
      Interleave ((buildText s).map Tree.span) (gaps s.length ((buildText s).map Tree.span))
        (tiles s.length ((buildText s).map Tree.span)) := by
  have h := build_fits (toLines s)
  rw [toLines_length] at h
  exact document_partitions _ _ (fits_ordered h (Nat.zero_le _))

inductive Reach : List Tree → Tree → Prop
  | top {t : Tree} {ts : List Tree} : t ∈ ts → Reach ts t
  | sub {u t : Tree} {ts : List Tree} : u ∈ ts → Reach u.children t → Reach ts t

theorem Fits.mem {lo hi : Nat} {ts : List Tree} (h : Fits lo hi ts) {t : Tree} (ht : t ∈ ts) :
    lo ≤ t.start ∧ t.start < t.stop ∧ t.stop ≤ hi ∧ Fits t.start t.stop t.children := by
  induction h with
  | nil => simp at ht
  | cons h1 h2 h3 h4 h5 _ ih =>
    rcases List.mem_cons.mp ht with e | e
    · subst e; exact ⟨h1, h2, h4, h3⟩
    · obtain ⟨a, b, c, d⟩ := ih e
      exact ⟨by omega, b, c, d⟩

theorem Fits.adjacent {lo hi : Nat} {ts : List Tree} (h : Fits lo hi ts) :
    ∀ i (hi : i + 1 < ts.length), (ts[i]'(by omega)).stop ≤ (ts[i + 1]'hi).start := by
  induction h with
  | nil => intro i hi; simp at hi
  | @cons lo hi s e tg cs ts ls h1 h2 h3 h4 h5 _ ih =>
    intro i hi
    cases i with
    | zero =>
      cases h5 with
      | nil => simp at hi
      | cons g1 _ _ _ _ => simpa [Tree.stop, Tree.start] using g1
    | succ i => simpa using ih i (by simpa using hi)

theorem Fits.reach {lo hi : Nat} {ts : List Tree} (h : Fits lo hi ts) {t : Tree} (ht : Reach ts t) :
    t.start < t.stop ∧ Fits t.start t.stop t.children := by
  induction ht generalizing lo hi with
  | top hm => exact ⟨(h.mem hm).2.1, (h.mem hm).2.2.2⟩
  | sub hu _ ih => exact ih (h.mem hu).2.2.2

theorem t2c_t3b_children_nested (s : List Char) (t : Tree) (ht : Reach (buildText s) t) :
    t.start < t.stop ∧
      (∀ c ∈ t.children, t.start ≤ c.start ∧ c.start < c.stop ∧ c.stop ≤ t.stop) ∧
      ∀ i (hi : i + 1 < t.children.length), (t.children[i]'(by omega)).stop ≤ (t.children[i + 1]'hi).start := by
  have h := build_fits (toLines s)
  obtain ⟨hlt, hf⟩ := h.reach ht
  exact ⟨hlt, fun c hc => let m := hf.mem hc; ⟨m.1, m.2.1, m.2.2.1⟩, hf.adjacent⟩

end AnthologyParse.Model
