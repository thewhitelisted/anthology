import StrataParse.Blocks
import StrataParse.Ranges

namespace StrataParse.Model

def Tree.tag : Tree → Tag
  | .mk t _ _ _ => t

def lineStart (lines : List (List Char)) (k : Nat) : Nat := ((lines.take k).map List.length).sum

def lineEnd (lines : List (List Char)) (k : Nat) : Nat := lineStart lines (k + 1)

def textOf (lines : List (List Char)) (j : Nat) : List Char := lineText (lines.getD j [])

def isBlank (b : List Char) : Bool := b.all isSpace

def lineAt (b : List Char) : Nat := (nonspace b ⟨0, 0, false⟩).1

def lineIndent (b : List Char) : Nat := indentOf b ⟨0, 0, false⟩

def restOf (b : List Char) : List Char := b.drop (lineAt b)

def stateAfter (lines : List (List Char)) (j : Nat) : State :=
  (lines.take (j + 1)).foldl (fun st l => step st (lineText l)) State.init

def stateBefore (lines : List (List Char)) (j : Nat) : State :=
  (lines.take j).foldl (fun st l => step st (lineText l)) State.init

def keepsBlank : Leaf → Bool
  | .fence _ _ _ => true
  | .math => true
  | .html _ => true
  | _ => false

def contentLine (lines : List (List Char)) (j : Nat) : Bool :=
  !isBlank (textOf lines j) || keepsBlank (stateAfter lines j).leaf

inductive Top where
  | none
  | quote
  | list (k : ListKind)
  | item
  | para
  | fence
  | math
  | html
  | indented
  | limit
  deriving DecidableEq, Repr

def topOf (st : State) : Top :=
  match st.containers with
  | .quote :: _ => .quote
  | .list k :: _ => .list k
  | .item _ _ :: _ => .item
  | [] =>
    match st.leaf with
    | .none => .none
    | .para _ => .para
    | .fence _ _ _ => .fence
    | .math => .math
    | .html _ => .html
    | .indented => .indented
    | .limit => .limit

def Run (lines : List (List Char)) (x : Top) (k J : Nat) : Prop :=
  k ≤ J ∧ J < lines.length ∧ (∀ j < J + 1, k ≤ j → topOf (stateAfter lines j) = x) ∧
    (k = 0 ∨ topOf (stateAfter lines (k - 1)) ≠ x) ∧
    (J + 1 = lines.length ∨ topOf (stateAfter lines (J + 1)) ≠ x)

instance (lines : List (List Char)) (x : Top) (k J : Nat) : Decidable (Run lines x k J) := by
  unfold Run; infer_instance

def atxLine (b : List Char) (level : Nat) : Prop :=
  lineIndent b ≤ 3 ∧ isAtx (restOf b) = true ∧ runOf (restOf b) '#' = level

def thematicLine (b : List Char) : Prop := lineIndent b ≤ 3 ∧ isThematic (restOf b) = true

def underline (b : List Char) : Prop := lineIndent b ≤ 3 ∧ isSetext (restOf b) = true

def oneLineMath (b : List Char) : Prop := lineIndent b ≤ 3 ∧ mathOpen b (lineAt b) = some .closed

def oneLineHtml (b : List Char) : Prop :=
  lineIndent b ≤ 3 ∧
    match htmlStartAt b (lineAt b) true with
    | some h => h.endsOn (restOf b) = true
    | none => False

instance (b : List Char) : Decidable (oneLineHtml b) := by
  unfold oneLineHtml
  cases htmlStartAt b (lineAt b) true <;> infer_instance

instance (b : List Char) (level : Nat) : Decidable (atxLine b level) := by unfold atxLine; infer_instance

instance (b : List Char) : Decidable (thematicLine b) := by unfold thematicLine; infer_instance

instance (b : List Char) : Decidable (underline b) := by unfold underline; infer_instance

instance (b : List Char) : Decidable (oneLineMath b) := by unfold oneLineMath; infer_instance

def paraTexts (lines : List (List Char)) (k J : Nat) : List (List Char) :=
  (List.range (J + 1 - k)).map fun i => restOf (textOf lines (k + i))

def defsCount (lines : List (List Char)) (k J : Nat) : Nat := definitionLines (paraTexts lines k J)

def ordered : ListKind → Bool
  | .bullet _ => false
  | .ordered _ => true

def KindRule (lines : List (List Char)) : Tag → Nat → Nat → Prop
  | .quote, k, k' => Run lines .quote k k'
  | .list o, k, k' =>
    match topOf (stateAfter lines k) with
    | .list K =>
      ordered K = o ∧ ∃ J < lines.length, Run lines (.list K) k J ∧ k' ≤ J ∧
        (k' = k ∨ contentLine lines k' = true) ∧ ∀ j < J + 1, k' < j → contentLine lines j = false
    | _ => False
  | .para, k, k' =>
    ∃ k₀ < lines.length, Run lines .para k₀ k' ∧ defsCount lines k₀ k' < k' + 1 - k₀ ∧
      k = k₀ + defsCount lines k₀ k' ∧ ¬ (k' + 1 < lines.length ∧ underline (textOf lines (k' + 1)))
  | .defs, k, k' =>
    ∃ J < lines.length, Run lines .para k J ∧ 0 < defsCount lines k J ∧ k' + 1 = k + defsCount lines k J ∧ k' ≤ J
  | .heading level, k, k' =>
    (k = k' ∧ atxLine (textOf lines k) level) ∨
      (∃ k₀ < k', Run lines .para k₀ (k' - 1) ∧ defsCount lines k₀ (k' - 1) < k' - k₀ ∧
        k = k₀ + defsCount lines k₀ (k' - 1) ∧ underline (textOf lines k') ∧
        setextLevel (restOf (textOf lines k')) = level)
  | .rule, k, k' => k = k' ∧ thematicLine (textOf lines k)
  | .fence, k, k' => ∃ J < lines.length, Run lines .fence k J ∧ k' = min (J + 1) (lines.length - 1)
  | .indented, k, k' =>
    ∃ J < lines.length, Run lines .indented k J ∧ k' ≤ J ∧ isBlank (textOf lines k') = false ∧
      ∀ j < J + 1, k' < j → isBlank (textOf lines j) = true
  | .math closed, k, k' =>
    (k = k' ∧ oneLineMath (textOf lines k) ∧ closed = true) ∨
      (∃ J < lines.length, Run lines .math k J ∧ k' = min (J + 1) (lines.length - 1) ∧
        closed = decide (J + 1 < lines.length))
  | .html, k, k' =>
    (k = k' ∧ oneLineHtml (textOf lines k)) ∨
      (∃ J < lines.length, Run lines .html k J ∧
        k' = if J + 1 < lines.length ∧ isBlank (textOf lines (J + 1)) = false then J + 1 else J)
  | .item, _, _ => False
  | .limit, _, _ => False

instance (lines : List (List Char)) (t : Tag) (k k' : Nat) : Decidable (KindRule lines t k k') := by
  cases t <;> dsimp only [KindRule]
  case list o => split <;> infer_instance
  all_goals infer_instance

abbrev Builder : Type := List (List Char) → List Tree

def StartLeStop (B : Builder) : Prop := ∀ lines, ∀ t ∈ B lines, t.start ≤ t.stop

def OrderedDisjoint (B : Builder) : Prop :=
  ∀ lines, ∀ i (h : i + 1 < (B lines).length), ((B lines)[i]'(by omega)).stop ≤ ((B lines)[i + 1]'h).start

def AlignedAt (lines : List (List Char)) (t : Tree) : Prop :=
  ∃ k < lines.length, ∃ k' < lines.length, k ≤ k' ∧ t.start = lineStart lines k ∧ t.stop = lineEnd lines k'

def LineAligned (B : Builder) : Prop := ∀ lines, ∀ t ∈ B lines, AlignedAt lines t

def CoveredAt (B : Builder) (lines : List (List Char)) : Prop :=
  ∀ j < lines.length, isBlank (textOf lines j) = false →
    ∃ t ∈ B lines, t.start ≤ lineStart lines j ∧ lineEnd lines j ≤ t.stop

def Covered (B : Builder) : Prop := ∀ lines, CoveredAt B lines

def KindAt (lines : List (List Char)) (t : Tree) : Prop :=
  ∃ k < lines.length, ∃ k' < lines.length, k ≤ k' ∧ t.start = lineStart lines k ∧
    t.stop = lineEnd lines k' ∧ KindRule lines t.tag k k'

def KindRules (B : Builder) : Prop := ∀ lines, ∀ t ∈ B lines, KindAt lines t

instance (lines : List (List Char)) (t : Tree) : Decidable (AlignedAt lines t) := by
  unfold AlignedAt; infer_instance

instance (lines : List (List Char)) (t : Tree) : Decidable (KindAt lines t) := by
  unfold KindAt; infer_instance

instance (B : Builder) (lines : List (List Char)) : Decidable (CoveredAt B lines) := by
  unfold CoveredAt; infer_instance

def isPush : Event → Bool
  | .quote _ => true
  | .list _ _ => true
  | .item _ _ _ => true
  | _ => false

def eventsAt (lines : List (List Char)) (j : Nat) : List Event := (advance (stateBefore lines j) (textOf lines j)).2

def kept (lines : List (List Char)) (j : Nat) : Nat :=
  (stateAfter lines j).containers.length - (eventsAt lines j).countP isPush

def contentAt (lines : List (List Char)) (p j : Nat) : Bool :=
  let r := matchContainers (textOf lines j) ((stateBefore lines j).containers.take p) ⟨0, 0, false⟩ 0
  !(r.2 == p && blankAt (textOf lines j) r.1) || keepsBlank (stateAfter lines j).leaf

def tagOf : Container → Tag
  | .quote => .quote
  | .list K => .list (ordered K)
  | .item _ _ => .item

def ContainerRule (lines : List (List Char)) (t : Tree) (p : Nat) : Prop :=
  ∃ k < lines.length, ∃ J < lines.length, ∃ k' < J + 1,
    kept lines k ≤ p ∧ ((stateAfter lines k).containers[p]?.map tagOf) = some t.tag ∧
    (∀ j < J + 1, k < j → p < kept lines j) ∧ (J + 1 = lines.length ∨ kept lines (J + 1) ≤ p) ∧
    lineStart lines k ≤ t.start ∧ t.start < lineEnd lines k ∧ k ≤ k' ∧
    (k' = k ∨ contentAt lines p k' = true) ∧ (∀ j < J + 1, k' < j → contentAt lines p j = false) ∧
    t.stop = lineEnd lines k'

instance (lines : List (List Char)) (t : Tree) (p : Nat) : Decidable (ContainerRule lines t p) := by
  unfold ContainerRule; infer_instance

mutual
def Tree.depths : Nat → Tree → List (Tree × Nat)
  | p, .mk tg s e cs => (.mk tg s e cs, p) :: forestDepths (p + 1) cs
def forestDepths : Nat → List Tree → List (Tree × Nat)
  | _, [] => []
  | p, t :: ts => t.depths p ++ forestDepths p ts
end

def isContainer : Tag → Bool
  | .quote => true
  | .list _ => true
  | .item => true
  | _ => false

def ContainersAt (lines : List (List Char)) (ts : List Tree) : Prop :=
  ∀ q ∈ forestDepths 0 ts, isContainer q.1.tag = true → ContainerRule lines q.1 q.2

instance (lines : List (List Char)) (ts : List Tree) : Decidable (ContainersAt lines ts) := by
  unfold ContainersAt; infer_instance

def ContainerRules (B : Builder) : Prop := ∀ lines, ContainersAt lines (B lines)

def leafTop : Leaf → Top
  | .none => .none
  | .para _ => .para
  | .fence _ _ _ => .fence
  | .math => .math
  | .html _ => .html
  | .indented => .indented
  | .limit => .limit

def topAt (st : State) (p : Nat) : Top :=
  match st.containers.drop p with
  | .quote :: _ => .quote
  | .list k :: _ => .list k
  | .item _ _ :: _ => .item
  | [] => if st.containers.length = p then leafTop st.leaf else .none

def RunAt (lines : List (List Char)) (p : Nat) (x : Top) (k J : Nat) : Prop :=
  k ≤ J ∧ J < lines.length ∧ (∀ j < J + 1, k ≤ j → topAt (stateAfter lines j) p = x) ∧
    (∀ j < J + 1, k < j → p ≤ kept lines j) ∧
    (k = 0 ∨ kept lines k < p ∨ topAt (stateAfter lines (k - 1)) p ≠ x) ∧
    (J + 1 = lines.length ∨ kept lines (J + 1) < p ∨ topAt (stateAfter lines (J + 1)) p ≠ x)

instance (lines : List (List Char)) (p : Nat) (x : Top) (k J : Nat) : Decidable (RunAt lines p x k J) := by
  unfold RunAt; infer_instance

def curAt (lines : List (List Char)) (p j : Nat) : Cur × Nat :=
  matchContainers (textOf lines j) ((stateBefore lines j).containers.take p) ⟨0, 0, false⟩ 0

def restAt (lines : List (List Char)) (p j : Nat) : List Char :=
  (textOf lines j).drop (nonspace (textOf lines j) (curAt lines p j).1).1

def underlineAt (lines : List (List Char)) (p j : Nat) : Prop :=
  (curAt lines p j).2 = p ∧ indentOf (textOf lines j) (curAt lines p j).1 ≤ 3 ∧ isSetext (restAt lines p j) = true

instance (lines : List (List Char)) (p j : Nat) : Decidable (underlineAt lines p j) := by
  unfold underlineAt; infer_instance

def paraSlice (b : List Char) : Event → Option (List Char)
  | .para p q => some ((b.drop p).take (q - p))
  | .paraLine p q => some ((b.drop p).take (q - p))
  | _ => none

def paraTextsAt (lines : List (List Char)) (k J : Nat) : List (List Char) :=
  (List.range (J + 1 - k)).map fun i => ((eventsAt lines (k + i)).findSome? (paraSlice (textOf lines (k + i)))).getD []

def defsAt (lines : List (List Char)) (k J : Nat) : Nat := definitionLines (paraTextsAt lines k J)

def endAt (lines : List (List Char)) (p J : Nat) : Nat :=
  if J + 1 < lines.length ∧ p ≤ kept lines (J + 1) then J + 1 else J

def htmlOneLine (s : List Char) : Prop :=
  match htmlStartAt s 0 true with
  | some h => h.endsOn s = true
  | none => False

instance (s : List Char) : Decidable (htmlOneLine s) := by
  unfold htmlOneLine
  cases htmlStartAt s 0 true <;> infer_instance

def LeafKind (lines : List (List Char)) (p : Nat) (s : List Char) : Tag → Nat → Nat → Prop
  | .para, k, k' =>
    ∃ k₀ < lines.length, RunAt lines p .para k₀ k' ∧ defsAt lines k₀ k' < k' + 1 - k₀ ∧
      k = k₀ + defsAt lines k₀ k' ∧ ¬ (k' + 1 < lines.length ∧ underlineAt lines p (k' + 1))
  | .defs, k, k' =>
    ∃ J < lines.length, RunAt lines p .para k J ∧ 0 < defsAt lines k J ∧ k' + 1 = k + defsAt lines k J ∧ k' ≤ J
  | .heading level, k, k' =>
    (k = k' ∧ isAtx s = true ∧ runOf s '#' = level) ∨
      (∃ k₀ < k', RunAt lines p .para k₀ (k' - 1) ∧ defsAt lines k₀ (k' - 1) < k' - k₀ ∧
        k = k₀ + defsAt lines k₀ (k' - 1) ∧ underlineAt lines p k' ∧ setextLevel (restAt lines p k') = level)
  | .rule, k, k' => k = k' ∧ isThematic s = true
  | .fence, k, k' => ∃ J < lines.length, RunAt lines p .fence k J ∧ k' = endAt lines p J
  | .indented, k, k' =>
    ∃ J < lines.length, RunAt lines p .indented k J ∧ k' ≤ J ∧ contentAt lines p k' = true ∧
      ∀ j < J + 1, k' < j → contentAt lines p j = false
  | .math closed, k, k' =>
    (k = k' ∧ mathOpen s 0 = some .closed ∧ closed = true) ∨
      (∃ J < lines.length, RunAt lines p .math k J ∧ k' = endAt lines p J ∧
        closed = decide (J + 1 < lines.length ∧ p ≤ kept lines (J + 1)))
  | .html, k, k' =>
    (k = k' ∧ htmlOneLine s) ∨
      (∃ J < lines.length, RunAt lines p .html k J ∧
        k' = if J + 1 < lines.length ∧ p ≤ kept lines (J + 1) ∧ contentAt lines p (J + 1) = true then J + 1 else J)
  | .limit, k, k' => ∃ J < lines.length, RunAt lines p .limit k J ∧ k' = J
  | .quote, _, _ => False
  | .list _, _, _ => False
  | .item, _, _ => False

instance (lines : List (List Char)) (p : Nat) (s : List Char) (t : Tag) (k k' : Nat) :
    Decidable (LeafKind lines p s t k k') := by
  cases t <;> dsimp only [LeafKind] <;> infer_instance

def LeafRule (lines : List (List Char)) (t : Tree) (p : Nat) : Prop :=
  ∃ k < lines.length, ∃ k' < lines.length, k ≤ k' ∧ lineStart lines k ≤ t.start ∧ t.start < lineEnd lines k ∧
    t.stop = lineEnd lines k' ∧ LeafKind lines p ((textOf lines k).drop (t.start - lineStart lines k)) t.tag k k'

instance (lines : List (List Char)) (t : Tree) (p : Nat) : Decidable (LeafRule lines t p) := by
  unfold LeafRule; infer_instance

def LeavesAt (lines : List (List Char)) (ts : List Tree) : Prop :=
  ∀ q ∈ forestDepths 0 ts, 0 < q.2 → isContainer q.1.tag = false → LeafRule lines q.1 q.2

instance (lines : List (List Char)) (ts : List Tree) : Decidable (LeavesAt lines ts) := by
  unfold LeavesAt; infer_instance

def LeafRules (B : Builder) : Prop := ∀ lines, LeavesAt lines (B lines)

def T2bAt (B : Builder) (lines : List (List Char)) : Prop :=
  (∀ t ∈ B lines, t.start ≤ t.stop) ∧ (∀ t ∈ B lines, AlignedAt lines t) ∧ CoveredAt B lines ∧
    (∀ t ∈ B lines, KindAt lines t) ∧ ContainersAt lines (B lines) ∧ LeavesAt lines (B lines)

instance (B : Builder) (lines : List (List Char)) : Decidable (T2bAt B lines) := by
  unfold T2bAt; infer_instance

theorem t2b_start_le_stop : StartLeStop build := by
  intro lines t ht
  exact Nat.le_of_lt ((build_fits lines).mem ht).2.1

theorem t2b_ordered_disjoint : OrderedDisjoint build := fun lines => (build_fits lines).adjacent

set_option warningAsError false in
theorem t2b_kind_rules : KindRules build := by
  sorry

set_option warningAsError false in
theorem t2b_container_rules : ContainerRules build := by
  sorry

set_option warningAsError false in
theorem t2b_leaf_rules : LeafRules build := by
  sorry

set_option warningAsError false in
theorem t2b_covered : Covered build := by
  sorry

theorem kindAt_aligned {lines : List (List Char)} {t : Tree} (h : KindAt lines t) : AlignedAt lines t := by
  obtain ⟨k, hk, k', hk', hle, hs, he, _⟩ := h
  exact ⟨k, hk, k', hk', hle, hs, he⟩

theorem t2b_line_aligned : LineAligned build := fun lines t ht => kindAt_aligned (t2b_kind_rules lines t ht)

end StrataParse.Model
