import AnthologyParse.Cover
import AnthologyParse.Splice

namespace AnthologyParse.Model

structure FlatNode where
  tag : Tag
  start : Nat
  stop : Nat
  parent : Option Nat
  firstChild : Option Nat
  nextSibling : Option Nat
  lines : List LineSpan
  deriving DecidableEq, Repr

structure FlatTree where
  nodes : List FlatNode
  firstRoot : Option Nat
  deriving DecidableEq, Repr

def FlatTree.empty : FlatTree := ⟨[], none⟩

def ascendNext (f : FlatTree) (i : Nat) : Option Nat :=
  match f.nodes[i]? with
  | none => none
  | some n =>
    match n.nextSibling with
    | some s => some s
    | none =>
      match n.parent with
      | some p => if _h : p < i then ascendNext f p else none
      | none => none
termination_by i

def preorderNext (f : FlatTree) (i : Nat) : Option Nat :=
  match f.nodes[i]? with
  | none => none
  | some n =>
    match n.firstChild with
    | some c => some c
    | none => ascendNext f i

def ancestors (f : FlatTree) (i : Nat) : List Nat :=
  match f.nodes[i]? with
  | none => []
  | some n =>
    match n.parent with
    | some p => if _h : p < i then p :: ancestors f p else []
    | none => []
termination_by i

def siblingsFrom (f : FlatTree) (cur : Nat) : List Nat :=
  match _h : f.nodes[cur]? with
  | none => []
  | some n =>
    match n.nextSibling with
    | some s => if _hs : cur < s ∧ s < f.nodes.length then cur :: siblingsFrom f s else [cur]
    | none => [cur]
termination_by f.nodes.length - cur

def children (f : FlatTree) (i : Nat) : List Nat :=
  match f.nodes[i]? with
  | none => []
  | some n =>
    match n.firstChild with
    | some c => siblingsFrom f c
    | none => []

def roots (f : FlatTree) : List Nat :=
  match f.firstRoot with
  | some r => siblingsFrom f r
  | none => []

def preorderFrom (f : FlatTree) (cur : Nat) : List Nat :=
  match _h : f.nodes[cur]? with
  | none => []
  | some _ =>
    match preorderNext f cur with
    | some nxt => if _hn : cur < nxt ∧ nxt < f.nodes.length then cur :: preorderFrom f nxt else [cur]
    | none => [cur]
termination_by f.nodes.length - cur

def preorder (f : FlatTree) : List Nat :=
  match f.firstRoot with
  | some r => preorderFrom f r
  | none => []

def WfNode (f : FlatTree) (i : Nat) (hi : i < f.nodes.length) : Prop :=
  let n := f.nodes[i]'hi
  n.start < n.stop ∧
    (match n.parent with
      | none => True
      | some p => ∃ hp : p < i, (f.nodes[p]'(Nat.lt_trans hp hi)).start ≤ n.start ∧
          n.stop ≤ (f.nodes[p]'(Nat.lt_trans hp hi)).stop) ∧
    (match n.firstChild with
      | none => True
      | some c => c = i + 1 ∧ ∃ hc : c < f.nodes.length, (f.nodes[c]'hc).parent = some i) ∧
    (match n.nextSibling with
      | none => True
      | some s => i < s ∧ ∃ hs : s < f.nodes.length, (f.nodes[s]'hs).parent = n.parent ∧
          n.stop ≤ (f.nodes[s]'hs).start) ∧
    preorderNext f i = (if i + 1 < f.nodes.length then some (i + 1) else none) ∧
    (∀ ls ∈ n.lines, ls.start ≤ ls.stop ∧ ls.leftover < 4 ∧ n.start ≤ ls.start ∧ ls.stop ≤ n.stop)

instance (f : FlatTree) (i : Nat) (hi : i < f.nodes.length) : Decidable (WfNode f i hi) := by
  unfold WfNode
  dsimp only
  cases (f.nodes[i]'hi).parent <;> cases (f.nodes[i]'hi).firstChild <;> cases (f.nodes[i]'hi).nextSibling <;>
    infer_instance

def WfFlat (f : FlatTree) : Prop :=
  f.firstRoot = (if f.nodes.isEmpty then none else some 0) ∧
    (∀ h0 : 0 < f.nodes.length, (f.nodes[0]'h0).parent = none) ∧
    ∀ i (hi : i < f.nodes.length), WfNode f i hi

instance (f : FlatTree) : Decidable (WfFlat f) := by
  unfold WfFlat
  infer_instance

mutual
def treeSize : Tree → Nat
  | .mk _ _ _ cs _ => 1 + forestSize cs
def forestSize : List Tree → Nat
  | [] => 0
  | t :: ts => treeSize t + forestSize ts
end

mutual
def ofTreeGo (parent nextSib : Option Nat) (idx : Nat) : Tree → List FlatNode
  | .mk tg s e cs ls =>
    let fc := if cs.isEmpty then none else some (idx + 1)
    ⟨tg, s, e, parent, fc, nextSib, ls⟩ :: ofForestGo (some idx) (idx + 1) cs
def ofForestGo (parent : Option Nat) (idx : Nat) : List Tree → List FlatNode
  | [] => []
  | [t] => ofTreeGo parent none idx t
  | t :: u :: ts =>
    let sz := treeSize t
    ofTreeGo parent (some (idx + sz)) idx t ++ ofForestGo parent (idx + sz) (u :: ts)
end

def ofTree (ts : List Tree) : FlatTree :=
  ⟨ofForestGo none 0 ts, if ts.isEmpty then none else some 0⟩

mutual
def toTreeAt (f : FlatTree) (i : Nat) : Tree :=
  match _h : f.nodes[i]? with
  | none => .mk .rule 0 0 [] []
  | some n =>
    let cs := match n.firstChild with
      | some c => if _hc : i < c ∧ c < f.nodes.length then toForestAt f c else []
      | none => []
    .mk n.tag n.start n.stop cs n.lines
termination_by 2 * (f.nodes.length - i)
decreasing_by
  omega

def toForestAt (f : FlatTree) (i : Nat) : List Tree :=
  match _h : f.nodes[i]? with
  | none => []
  | some n =>
    let rest := match n.nextSibling with
      | some s => if _hs : i < s ∧ s < f.nodes.length then toForestAt f s else []
      | none => []
    toTreeAt f i :: rest
termination_by 2 * (f.nodes.length - i) + 1
decreasing_by
  all_goals omega
end

def toTree (f : FlatTree) : List Tree :=
  match f.firstRoot with
  | some r => toForestAt f r
  | none => []

def Tree.beq : Tree → Tree → Bool
  | .mk t1 s1 e1 cs1 ls1, .mk t2 s2 e2 cs2 ls2 =>
    t1 == t2 && s1 == s2 && e1 == e2 && ls1 == ls2 && forestBeq cs1 cs2
where
  forestBeq : List Tree → List Tree → Bool
    | [], [] => true
    | a :: as, b :: bs => Tree.beq a b && forestBeq as bs
    | _, _ => false

def nodeSummary (f : FlatTree) (i : Nat) : Option (Tag × Nat × Nat) :=
  (f.nodes[i]?).map fun n => (n.tag, n.start, n.stop)

mutual
def recPreorderTree : Tree → List (Tag × Nat × Nat)
  | .mk tg s e cs _ => (tg, s, e) :: recPreorder cs
def recPreorder : List Tree → List (Tag × Nat × Nat)
  | [] => []
  | t :: ts => recPreorderTree t ++ recPreorder ts
end

mutual
def recChildrenTree (idx : Nat) : Tree → Option (List (Tag × Nat × Nat))
  | .mk _ _ _ cs _ =>
    if idx == 0 then some (cs.map fun c => (c.tag, c.start, c.stop))
    else recChildrenAt cs (idx - 1)
def recChildrenAt : List Tree → Nat → Option (List (Tag × Nat × Nat))
  | [], _ => none
  | t :: ts, idx =>
    let sz := treeSize t
    if idx < sz then recChildrenTree idx t else recChildrenAt ts (idx - sz)
end

mutual
def recAncestorsTree (anc : List (Tag × Nat × Nat)) (idx : Nat) : Tree → Option (List (Tag × Nat × Nat))
  | .mk tg s e cs _ =>
    if idx == 0 then some anc
    else recAncestorsGo ((tg, s, e) :: anc) cs (idx - 1)
def recAncestorsGo (anc : List (Tag × Nat × Nat)) : List Tree → Nat → Option (List (Tag × Nat × Nat))
  | [], _ => none
  | t :: ts, idx =>
    let sz := treeSize t
    if idx < sz then recAncestorsTree anc idx t else recAncestorsGo anc ts (idx - sz)
end

def recAncestorsAt (ts : List Tree) (idx : Nat) : Option (List (Tag × Nat × Nat)) :=
  recAncestorsGo [] ts idx

def FlatNode.shift (d : Int) (n : FlatNode) : FlatNode :=
  { n with
    start := (n.start + d).toNat
    stop := (n.stop + d).toNat
    lines := n.lines.map (LineSpan.shift d) }

def FlatTree.shift (d : Int) (f : FlatTree) : FlatTree :=
  { f with nodes := f.nodes.map (FlatNode.shift d) }

def ShiftOk (d : Int) (f : FlatTree) : Prop :=
  ∀ n ∈ f.nodes, 0 ≤ (n.start : Int) + d ∧ ∀ ls ∈ n.lines, 0 ≤ (ls.start : Int) + d

instance (d : Int) (f : FlatTree) : Decidable (ShiftOk d f) := by
  unfold ShiftOk
  infer_instance

def shiftOpt (d : Int) : Option Nat → Option Nat
  | none => none
  | some x => some (x + d).toNat

def FlatNode.rebase (d : Int) (n : FlatNode) : FlatNode :=
  { n with
    parent := shiftOpt d n.parent
    firstChild := shiftOpt d n.firstChild
    nextSibling := shiftOpt d n.nextSibling }

def FlatTree.rebase (d : Int) (f : FlatTree) : FlatTree :=
  ⟨f.nodes.map (FlatNode.rebase d), shiftOpt d f.firstRoot⟩

def setNextSibling (nodes : List FlatNode) (idx : Nat) (ns : Option Nat) : List FlatNode :=
  match nodes[idx]? with
  | none => nodes
  | some n => nodes.set idx { n with nextSibling := ns }

def FlatTree.takeRoots (f : FlatTree) (k : Nat) : FlatTree :=
  let rs := roots f
  if k == 0 || rs.isEmpty then FlatTree.empty
  else if rs.length ≤ k then f
  else
    let cut := rs.getD k f.nodes.length
    let last := rs.getD (k - 1) 0
    ⟨setNextSibling (f.nodes.take cut) last none, f.firstRoot⟩

def FlatTree.dropRoots (f : FlatTree) (k : Nat) : FlatTree :=
  let rs := roots f
  if k == 0 then f
  else if rs.length ≤ k then FlatTree.empty
  else
    let start := rs.getD k f.nodes.length
    let sub : FlatTree := ⟨f.nodes.drop start, some start⟩
    sub.rebase (-(start : Int))

def FlatTree.concat (a b : FlatTree) : FlatTree :=
  if a.nodes.isEmpty then b
  else if b.nodes.isEmpty then a
  else
    let off := a.nodes.length
    let b' := b.rebase (off : Int)
    let aNodes := match (roots a).getLast? with
      | some last => setNextSibling a.nodes last (some off)
      | none => a.nodes
    ⟨aNodes ++ b'.nodes, a.firstRoot⟩

def FlatTree.splice (old : FlatTree) (keep : Nat) (fresh : FlatTree) (resume : Option Nat) (d : Int) : FlatTree :=
  let pre := old.takeRoots keep
  let suf := match resume with
    | some i => (old.dropRoots i).shift d
    | none => FlatTree.empty
  (pre.concat fresh).concat suf

def buildAt (pos : Nat) (lines : List (List Char)) : List Tree :=
  (buildFrom State.init ⟨[], []⟩ pos lines).closeAll.out

def buildFlat (lines : List (List Char)) : FlatTree := ofTree (build lines)

def buildFlatAt (pos : Nat) (lines : List (List Char)) : FlatTree := ofTree (buildAt pos lines)

def buildFlatText (s : List Char) : FlatTree := buildFlat (toLines s)

def flatRootSpans (f : FlatTree) : List Span :=
  (roots f).filterMap fun i => (f.nodes[i]?).map fun n => ⟨n.start, n.stop⟩

def countRootsBefore (f : FlatTree) (pos : Nat) : Nat :=
  ((roots f).filter fun i => match f.nodes[i]? with
    | some n => decide (n.stop ≤ pos)
    | none => false).length

def resumeInit (e : LineEdit (List Char)) (oldStates : List State) :
    Nat → State → List (List Char) → List (List Char) × Option Nat
  | _, _, [] => ([], none)
  | j, s, l :: ls =>
    if e.endLine ≤ j ∧ s == State.init ∧ oldStates[e.toOld j]? = some State.init then
      ([], some j)
    else
      let rest := resumeInit e oldStates (j + 1) (step s (lineText l)) ls
      (l :: rest.1, rest.2)

def stepLineOut (st : State) (line : List Char) : State × List Unit :=
  (step st (lineText line), [])

def reparseFlat (e : LineEdit (List Char)) (r : Nat) : FlatTree :=
  let old := buildFlat e.old
  let oldStates := AnthologyParse.states stepLineOut State.init e.old
  let keep := countRootsBefore old (lineStart e.old r)
  let (freshLines, stop) := resumeInit e oldStates r State.init (e.new.drop r)
  let fresh := buildFlatAt (lineStart e.new r) freshLines
  let resumeRoot := stop.map fun j => countRootsBefore old (lineStart e.old (e.toOld j))
  FlatTree.splice old keep fresh resumeRoot (deltaOf List.length e)

def FlatNode.depth (f : FlatTree) (i : Nat) : Nat := (ancestors f i).length

def FlatKindRules (f : FlatTree) (lines : List (List Char)) : Prop :=
  ∀ t ∈ toTree f, KindAt lines t

def FlatCovered (f : FlatTree) (lines : List (List Char)) : Prop :=
  ∀ j < lines.length, isBlank (textOf lines j) = false →
    ∃ i ∈ roots f, ∃ n, f.nodes[i]? = some n ∧ n.start ≤ lineStart lines j ∧ lineEnd lines j ≤ n.stop

def FlatLineAligned (f : FlatTree) (lines : List (List Char)) : Prop :=
  ∀ i ∈ roots f, ∀ n, f.nodes[i]? = some n →
    ∃ k < lines.length, ∃ k' < lines.length, k ≤ k' ∧ n.start = lineStart lines k ∧ n.stop = lineEnd lines k'

def FlatContainerRules (f : FlatTree) (lines : List (List Char)) : Prop :=
  ContainersAt lines (toTree f)

def FlatLeafRules (f : FlatTree) (lines : List (List Char)) : Prop :=
  LeavesAt lines (toTree f)

instance (f : FlatTree) (lines : List (List Char)) : Decidable (FlatKindRules f lines) := by
  unfold FlatKindRules; infer_instance

instance (f : FlatTree) (lines : List (List Char)) : Decidable (FlatCovered f lines) := by
  unfold FlatCovered; infer_instance

instance (f : FlatTree) (lines : List (List Char)) : Decidable (FlatLineAligned f lines) := by
  unfold FlatLineAligned; infer_instance

instance (f : FlatTree) (lines : List (List Char)) : Decidable (FlatContainerRules f lines) := by
  unfold FlatContainerRules; infer_instance

instance (f : FlatTree) (lines : List (List Char)) : Decidable (FlatLeafRules f lines) := by
  unfold FlatLeafRules; infer_instance

mutual
def TreeLinesOKTree : Tree → Prop
  | .mk _ s e cs ls =>
    (∀ x ∈ ls, x.start ≤ x.stop ∧ x.leftover < 4 ∧ s ≤ x.start ∧ x.stop ≤ e) ∧
      TreeLinesOK cs
def TreeLinesOK : List Tree → Prop
  | [] => True
  | t :: ts => TreeLinesOKTree t ∧ TreeLinesOK ts
end

end AnthologyParse.Model
