import AnthologyParse.Flat

namespace AnthologyParse.Model

def isBlankStop : Container → Bool
  | .quote => true
  | .item _ true => true
  | _ => false

def blankStopsOf (cs : List Container) : List Nat :=
  (List.range cs.length).filter fun i => match cs[i]? with
    | some c => isBlankStop c
    | none => false

structure FastState where
  st : State
  blankStops : List Nat
  deriving DecidableEq, Repr

def FastState.init : FastState := ⟨State.init, []⟩

def FastState.ofState (st : State) : FastState := ⟨st, blankStopsOf st.containers⟩

def BlankStopsOk (fs : FastState) : Prop := fs.blankStops = blankStopsOf fs.st.containers

instance (fs : FastState) : Decidable (BlankStopsOk fs) := by
  unfold BlankStopsOk; infer_instance

def dropLt (m : Nat) : List Nat → List Nat
  | [] => []
  | k :: ks => if k < m then dropLt m ks else k :: ks

def fastMatchGo (b : List Char) : List Container → List Nat → Cur → Nat → Cur × Nat × Nat
  | [], _, c, m => (c, m, 1)
  | x :: rest, stops, c, m =>
    if c.pos == b.length then
      match stops with
      | k :: _ => (c, k, 1)
      | [] => (c, m + (x :: rest).length, 1)
    else
      let stops' := match stops with
        | k :: ks => if k == m then ks else stops
        | [] => []
      match x with
      | .quote =>
        let at_ := (nonspace b c).1
        if indentOf b c ≤ 3 && b[at_]? == some '>' then
          let c := advBytes (toNonspace b c) 1
          let c := if peekSpace b c then advCols b 1 c else c
          let r := fastMatchGo b rest stops' c (m + 1)
          (r.1, r.2.1, r.2.2 + 1)
        else (c, m, 1)
      | .list _ =>
        let r := fastMatchGo b rest stops' c (m + 1)
        (r.1, r.2.1, r.2.2 + 1)
      | .item w e =>
        if e && blankAt b c then (c, m, 1)
        else if w ≤ indentOf b c then
          let r := fastMatchGo b rest stops' (advCols b w c) (m + 1)
          (r.1, r.2.1, r.2.2 + 1)
        else if blankAt b c && !e then
          let r := fastMatchGo b rest stops' (toNonspace b c) (m + 1)
          (r.1, r.2.1, r.2.2 + 1)
        else (c, m, 1)

def fastMatchContainers (b : List Char) (fs : FastState) : Cur × Nat × Nat :=
  fastMatchGo b fs.st.containers fs.blankStops ⟨0, 0, false⟩ 0

def naiveMatchGo (b : List Char) : List Container → Cur → Nat → Cur × Nat × Nat
  | [], c, m => (c, m, 1)
  | .quote :: rest, c, m =>
    let at_ := (nonspace b c).1
    if indentOf b c ≤ 3 && b[at_]? == some '>' then
      let c := advBytes (toNonspace b c) 1
      let c := if peekSpace b c then advCols b 1 c else c
      let r := naiveMatchGo b rest c (m + 1)
      (r.1, r.2.1, r.2.2 + 1)
    else (c, m, 1)
  | .list _ :: rest, c, m =>
    let r := naiveMatchGo b rest c (m + 1)
    (r.1, r.2.1, r.2.2 + 1)
  | .item w e :: rest, c, m =>
    if e && blankAt b c then (c, m, 1)
    else if w ≤ indentOf b c then
      let r := naiveMatchGo b rest (advCols b w c) (m + 1)
      (r.1, r.2.1, r.2.2 + 1)
    else if blankAt b c && !e then
      let r := naiveMatchGo b rest (toNonspace b c) (m + 1)
      (r.1, r.2.1, r.2.2 + 1)
    else (c, m, 1)

structure FastBld where
  stack : List Node
  out : List Tree
  prevEnd : Nat

def FastBld.empty : FastBld := ⟨[], [], 0⟩

def FastBld.attach (t : Tree) (lstart : Nat) : FastBld → FastBld
  | ⟨[], out, pe⟩ => ⟨[], out ++ [t.snap lstart], pe⟩
  | ⟨n :: ns, out, pe⟩ => ⟨{ n with children := n.children ++ [t] } :: ns, out, pe⟩

def FastBld.mapTop (f : Node → Node) (bl : FastBld) : FastBld :=
  match bl.stack with
  | [] => bl
  | n :: ns => ⟨f n :: ns, bl.out, bl.prevEnd⟩

def FastBld.defsBlock (n : Node) (lines : List PLine) (d : Nat) (bl : FastBld) : FastBld :=
  match bl.stack, lines[d - 1]? with
  | [], some last => if 0 < d then bl.attach (.mk .defs n.start last.stop []) n.lstart else bl
  | _ :: _, some last => if 0 < d then bl.mapTop (bumpItem last.stop) else bl
  | _, none => bl

def FastBld.paraBlock (le : Nat) (setext : Option Nat) (bl : FastBld) : List PLine → FastBld
  | [] => bl
  | first :: rest =>
    let stop := match setext with
      | some _ => le
      | none => ((first :: rest).getLast (by simp)).stop
    let tag := match setext with
      | some level => .heading level
      | none => .para
    bl.attach (.mk tag first.start stop []) first.lstart

def FastBld.paragraph (le : Nat) (n : Node) (lines : List PLine) (setext : Option Nat) (bl : FastBld) : FastBld :=
  let d := definitionLines (lines.map (·.text))
  (bl.defsBlock n lines d).paraBlock le setext (lines.drop d)

def FastBld.closeTop (bl : FastBld) : FastBld :=
  match bl.stack with
  | [] => bl
  | n :: ns =>
    let rest : FastBld := ⟨ns, bl.out, bl.prevEnd⟩
    let stop := max n.stop bl.prevEnd
    match n.kind with
    | .para lines => rest.paragraph 0 n lines none
    | .quote => rest.attach (.mk .quote n.start stop n.children) n.lstart
    | .list o =>
      rest.attach (.mk (.list o) n.start ((n.children.getLast?.map Tree.stop).getD stop) n.children) n.lstart
    | .item last =>
      rest.attach (.mk .item n.start (max last ((n.children.getLast?.map Tree.stop).getD last)) n.children) n.lstart
    | .fence lines => rest.attach (.mk .fence n.start stop [] lines) n.lstart
    | .indented last lines _ => rest.attach (.mk .indented n.start last [] lines) n.lstart
    | .math closed lines => rest.attach (.mk (.math closed) n.start stop [] lines) n.lstart
    | .html => rest.attach (.mk .html n.start stop []) n.lstart

def FastBld.push (c : Ctx) (k : Kind) (p : Nat) (bl : FastBld) : FastBld :=
  ⟨⟨k, c.ls, c.ls + p, c.le, []⟩ :: bl.stack, bl.out, bl.prevEnd⟩

def FastBld.closeLine (le : Nat) (bl : FastBld) : FastBld :=
  (bl.mapTop fun n => { n with stop := le }).closeTop

def FastBld.setext (le level : Nat) (bl : FastBld) : FastBld :=
  match bl.stack with
  | [] => bl
  | n :: ns =>
    match n.kind with
    | .para lines => FastBld.paragraph le n lines (some level) ⟨ns, bl.out, bl.prevEnd⟩
    | _ => ⟨ns, bl.out, bl.prevEnd⟩

def FastBld.apply (c : Ctx) (bl : FastBld) : Event → FastBld
  | .close => bl.closeTop
  | .quote p => bl.push c .quote p
  | .list p o => bl.push c (.list o) p
  | .item p _ _ => bl.push c (.item c.le) p
  | .para p q => bl.push c (.para [⟨c.ls, c.ls + p, c.le, (c.b.drop p).take (q - p)⟩]) p
  | .paraLine p q => bl.mapTop (addLine ⟨c.ls, c.ls + p, c.le, (c.b.drop p).take (q - p)⟩)
  | .setext level => bl.setext c.le level
  | .atx p level _ _ => bl.attach (.mk (.heading level) (c.ls + p) c.le []) c.ls
  | .rule p => bl.attach (.mk .rule (c.ls + p) c.le []) c.ls
  | .fence p _ => bl.push c (.fence []) p
  | .code p q lo _ =>
    let ls : LineSpan := ⟨c.ls + p, c.ls + max p q, lo⟩
    bl.mapTop (codeLine c.le (((c.b.drop p).take (q - p)).all isSpace) ls)
  | .blank => bl.mapTop (blankCodeLine ⟨c.ls + c.b.length, c.ls + c.b.length, 0⟩)
  | .fenceEnd => bl.closeLine c.le
  | .htmlEnd => bl.closeLine c.le
  | .indented p q lo =>
    let ls : LineSpan := ⟨c.ls + p, c.ls + max p q, lo⟩
    bl.push c (.indented c.le [ls] []) p
  | .math p => bl.push c (.math false []) p
  | .mathLine p q lo => bl.mapTop (mathLine ⟨c.ls + p, c.ls + max p q, lo⟩)
  | .mathEnd _ => (bl.mapTop closeMath).closeLine c.le
  | .html p => bl.push c .html p

def FastBld.applyAll (c : Ctx) (bl : FastBld) (evs : List Event) : FastBld := evs.foldl (FastBld.apply c) bl

def FastBld.endLine (le : Nat) (bl : FastBld) : FastBld := { bl with prevEnd := le }

theorem FastBld.attach_length (t : Tree) (l : Nat) (bl : FastBld) : (bl.attach t l).stack.length = bl.stack.length := by
  unfold FastBld.attach; split <;> simp

theorem FastBld.mapTop_length (f : Node → Node) (bl : FastBld) : (bl.mapTop f).stack.length = bl.stack.length := by
  unfold FastBld.mapTop; split <;> simp_all

theorem FastBld.defsBlock_length (n : Node) (lines : List PLine) (d : Nat) (bl : FastBld) :
    (bl.defsBlock n lines d).stack.length = bl.stack.length := by
  unfold FastBld.defsBlock; split <;> (try split) <;> simp [FastBld.attach_length, FastBld.mapTop_length]

theorem FastBld.paraBlock_length (le : Nat) (s : Option Nat) (bl : FastBld) (lines : List PLine) :
    (bl.paraBlock le s lines).stack.length = bl.stack.length := by
  unfold FastBld.paraBlock; split <;> simp [FastBld.attach_length]

theorem FastBld.paragraph_length (le : Nat) (n : Node) (lines : List PLine) (s : Option Nat) (bl : FastBld) :
    (bl.paragraph le n lines s).stack.length = bl.stack.length := by
  unfold FastBld.paragraph; simp [FastBld.paraBlock_length, FastBld.defsBlock_length]

theorem FastBld.closeTop_length (bl : FastBld) (h : bl.stack ≠ []) : bl.closeTop.stack.length < bl.stack.length := by
  unfold FastBld.closeTop
  split
  · contradiction
  · rename_i heq
    split <;> simp [FastBld.attach_length, FastBld.paragraph_length, heq]

def FastBld.closeAll (bl : FastBld) : FastBld :=
  if _h : bl.stack = [] then bl else FastBld.closeAll bl.closeTop
termination_by bl.stack.length
decreasing_by exact FastBld.closeTop_length bl _h

def buildFastFrom : State → FastBld → Nat → List (List Char) → FastBld
  | _, bl, _, [] => bl
  | st, bl, pos, line :: rest =>
    let b := lineText line
    let le := pos + line.length
    let r := advance st b
    buildFastFrom r.1 ((bl.applyAll ⟨pos, le, b⟩ r.2).endLine le) le rest

def buildFast (lines : List (List Char)) : List Tree :=
  (buildFastFrom State.init FastBld.empty 0 lines).closeAll.out

def totalBytes (lines : List (List Char)) : Nat := (lines.map List.length).sum

def docCostFrom : FastState → FastBld → Nat → List (List Char) → Nat
  | _, bl, _, [] => bl.stack.length
  | fs, bl, pos, line :: rest =>
    let b := lineText line
    let le := pos + line.length
    let matchCost := (fastMatchContainers b fs).2.2
    let r := advance fs.st b
    let evCost := r.2.length
    let endLineCost := 1
    let lineScanCost := b.length + 1
    let bl' := (bl.applyAll ⟨pos, le, b⟩ r.2).endLine le
    matchCost + evCost + endLineCost + lineScanCost + docCostFrom (FastState.ofState r.1) bl' le rest

def docCost (lines : List (List Char)) : Nat :=
  docCostFrom FastState.init FastBld.empty 0 lines

def linearConst : Nat := 16

end AnthologyParse.Model
