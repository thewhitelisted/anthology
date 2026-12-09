import AnthologyParse.Step
import AnthologyParse.Lines

namespace AnthologyParse.Model

inductive Tag where
  | quote
  | list (ordered : Bool)
  | item
  | para
  | heading (level : Nat)
  | rule
  | fence
  | indented
  | math (closed : Bool)
  | html
  | defs
  deriving DecidableEq, Repr

structure LineSpan where
  start : Nat
  stop : Nat
  leftover : Nat
  deriving DecidableEq, Repr

def LineSpan.shift (d : Int) (ls : LineSpan) : LineSpan :=
  ⟨(ls.start + d).toNat, (ls.stop + d).toNat, ls.leftover⟩

def LineSpan.render (src : List Char) (ls : LineSpan) : List Char :=
  List.replicate ls.leftover ' ' ++ (src.drop ls.start).take (ls.stop - ls.start)

inductive Tree where
  | mk (tag : Tag) (start stop : Nat) (children : List Tree) (lines : List LineSpan := [])
  deriving Repr

def Tree.start : Tree → Nat
  | .mk _ s _ _ _ => s

def Tree.stop : Tree → Nat
  | .mk _ _ e _ _ => e

def Tree.lines : Tree → List LineSpan
  | .mk _ _ _ _ ls => ls

def Tree.snap (lstart : Nat) : Tree → Tree
  | .mk t _ e cs ls => .mk t lstart e cs ls

structure PLine where
  lstart : Nat
  start : Nat
  stop : Nat
  text : List Char

inductive Kind where
  | quote
  | list (ordered : Bool)
  | item (last : Nat)
  | para (lines : List PLine)
  | fence (lines : List LineSpan)
  | indented (last : Nat) (lines blanks : List LineSpan)
  | math (closed : Bool) (lines : List LineSpan)
  | html

structure Node where
  kind : Kind
  lstart : Nat
  start : Nat
  stop : Nat
  children : List Tree

structure Bld where
  stack : List Node
  out : List Tree

def maxOpt (c : Nat) : Option Nat → Nat
  | some w => max c w
  | none => c

def defLines : Defs → Nat → Option Nat → Nat → List (List Char) → Nat
  | st, committed, wt, k, [] =>
    match st with
    | .start | .dest => k
    | .title _ true => maxOpt committed wt
    | _ => committed
  | st, committed, wt, k, line :: rest =>
    let noTitle := st == .dest && ((line[skipSpaces line 0]?).bind titleClose).isNone
    let committed := if noTitle then k else committed
    let wt := if noTitle || st == .start || st == .text then none else wt
    match st.feed line with
    | .start => defLines .start (k + 1) none (k + 1) rest
    | .dest => defLines .dest committed (some (k + 1)) (k + 1) rest
    | .text => maxOpt committed wt
    | next => defLines next committed wt (k + 1) rest

def definitionLines (texts : List (List Char)) : Nat := defLines .start 0 none 0 texts

def Bld.attach (t : Tree) (lstart : Nat) : Bld → Bld
  | ⟨[], out⟩ => ⟨[], out ++ [t.snap lstart]⟩
  | ⟨n :: ns, out⟩ => ⟨{ n with children := n.children ++ [t] } :: ns, out⟩

def bumpItem (stop : Nat) (n : Node) : Node :=
  match n.kind with
  | .item last => { n with kind := .item (max last stop) }
  | _ => n

def Bld.mapTop (f : Node → Node) (bl : Bld) : Bld :=
  match bl.stack with
  | [] => bl
  | n :: ns => ⟨f n :: ns, bl.out⟩

def Bld.defsBlock (n : Node) (lines : List PLine) (d : Nat) (bl : Bld) : Bld :=
  match bl.stack, lines[d - 1]? with
  | [], some last => if 0 < d then bl.attach (.mk .defs n.start last.stop []) n.lstart else bl
  | _ :: _, some last => if 0 < d then bl.mapTop (bumpItem last.stop) else bl
  | _, none => bl

def Bld.paraBlock (le : Nat) (setext : Option Nat) (bl : Bld) : List PLine → Bld
  | [] => bl
  | first :: rest =>
    let stop := match setext with
      | some _ => le
      | none => ((first :: rest).getLast (by simp)).stop
    let tag := match setext with
      | some level => .heading level
      | none => .para
    bl.attach (.mk tag first.start stop []) first.lstart

def Bld.paragraph (le : Nat) (n : Node) (lines : List PLine) (setext : Option Nat) (bl : Bld) : Bld :=
  let d := definitionLines (lines.map (·.text))
  (bl.defsBlock n lines d).paraBlock le setext (lines.drop d)

def Bld.closeTop (bl : Bld) : Bld :=
  match bl.stack with
  | [] => bl
  | n :: ns =>
    let rest : Bld := ⟨ns, bl.out⟩
    match n.kind with
    | .para lines => rest.paragraph 0 n lines none
    | .quote => rest.attach (.mk .quote n.start n.stop n.children) n.lstart
    | .list o =>
      rest.attach (.mk (.list o) n.start ((n.children.getLast?.map Tree.stop).getD n.stop) n.children) n.lstart
    | .item last =>
      rest.attach (.mk .item n.start (max last ((n.children.getLast?.map Tree.stop).getD last)) n.children) n.lstart
    | .fence lines => rest.attach (.mk .fence n.start n.stop [] lines) n.lstart
    | .indented last lines _ => rest.attach (.mk .indented n.start last [] lines) n.lstart
    | .math closed lines => rest.attach (.mk (.math closed) n.start n.stop [] lines) n.lstart
    | .html => rest.attach (.mk .html n.start n.stop []) n.lstart

structure Ctx where
  ls : Nat
  le : Nat
  b : List Char

def Bld.push (c : Ctx) (k : Kind) (p : Nat) (bl : Bld) : Bld :=
  ⟨⟨k, c.ls, c.ls + p, c.le, []⟩ :: bl.stack, bl.out⟩

def Bld.closeLine (le : Nat) (bl : Bld) : Bld :=
  (bl.mapTop fun n => { n with stop := le }).closeTop

def addLine (l : PLine) (n : Node) : Node :=
  match n.kind with
  | .para lines => { n with kind := .para (lines ++ [l]) }
  | _ => n

def codeLine (le : Nat) (blank : Bool) (ls : LineSpan) (n : Node) : Node :=
  match n.kind with
  | .fence lines => { n with kind := .fence (lines ++ [ls]) }
  | .indented last lines blanks =>
    if blank then { n with kind := .indented last lines (blanks ++ [ls]) }
    else { n with kind := .indented le (lines ++ blanks ++ [ls]) [] }
  | _ => n

def blankCodeLine (ls : LineSpan) (n : Node) : Node :=
  match n.kind with
  | .indented last lines blanks => { n with kind := .indented last lines (blanks ++ [ls]) }
  | _ => n

def mathLine (ls : LineSpan) (n : Node) : Node :=
  match n.kind with
  | .math closed lines => { n with kind := .math closed (lines ++ [ls]) }
  | _ => n

def closeMath (n : Node) : Node :=
  match n.kind with
  | .math _ lines => { n with kind := .math true lines }
  | _ => n

def Bld.setext (le level : Nat) (bl : Bld) : Bld :=
  match bl.stack with
  | [] => bl
  | n :: ns =>
    match n.kind with
    | .para lines => Bld.paragraph le n lines (some level) ⟨ns, bl.out⟩
    | _ => ⟨ns, bl.out⟩

def Bld.apply (c : Ctx) (bl : Bld) : Event → Bld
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

def Bld.applyAll (c : Ctx) (bl : Bld) (evs : List Event) : Bld := evs.foldl (Bld.apply c) bl

def Bld.endLine (le : Nat) (bl : Bld) : Bld := ⟨bl.stack.map fun n => { n with stop := le }, bl.out⟩

theorem Bld.attach_length (t : Tree) (l : Nat) (bl : Bld) : (bl.attach t l).stack.length = bl.stack.length := by
  unfold Bld.attach
  split <;> simp

theorem Bld.mapTop_length (f : Node → Node) (bl : Bld) : (bl.mapTop f).stack.length = bl.stack.length := by
  unfold Bld.mapTop
  split <;> simp_all

theorem Bld.defsBlock_length (n : Node) (lines : List PLine) (d : Nat) (bl : Bld) :
    (bl.defsBlock n lines d).stack.length = bl.stack.length := by
  unfold Bld.defsBlock
  split <;> (try split) <;> simp [Bld.attach_length, Bld.mapTop_length]

theorem Bld.paraBlock_length (le : Nat) (s : Option Nat) (bl : Bld) (lines : List PLine) :
    (bl.paraBlock le s lines).stack.length = bl.stack.length := by
  unfold Bld.paraBlock
  split <;> simp [Bld.attach_length]

theorem Bld.paragraph_length (le : Nat) (n : Node) (lines : List PLine) (s : Option Nat) (bl : Bld) :
    (bl.paragraph le n lines s).stack.length = bl.stack.length := by
  unfold Bld.paragraph
  simp [Bld.paraBlock_length, Bld.defsBlock_length]

theorem Bld.closeTop_length (bl : Bld) (h : bl.stack ≠ []) : bl.closeTop.stack.length < bl.stack.length := by
  unfold Bld.closeTop
  split
  · contradiction
  · rename_i heq
    split <;> simp [Bld.attach_length, Bld.paragraph_length, heq]

def Bld.closeAll (bl : Bld) : Bld :=
  if _h : bl.stack = [] then bl else Bld.closeAll bl.closeTop
termination_by bl.stack.length
decreasing_by exact Bld.closeTop_length bl _h

def lineText : List Char → List Char
  | [] => []
  | ['\n'] => []
  | ['\r'] => []
  | ['\r', '\n'] => []
  | c :: r => c :: lineText r

def buildFrom : State → Bld → Nat → List (List Char) → Bld
  | _, bl, _, [] => bl
  | st, bl, pos, line :: rest =>
    let b := lineText line
    let le := pos + line.length
    let r := advance st b
    buildFrom r.1 ((bl.applyAll ⟨pos, le, b⟩ r.2).endLine le) le rest

def build (lines : List (List Char)) : List Tree := (buildFrom State.init ⟨[], []⟩ 0 lines).closeAll.out

def buildText (s : List Char) : List Tree := build (toLines s)

def showTag : Tag → String
  | .quote => "q"
  | .list o => s!"l{if o then 1 else 0}"
  | .item => "i"
  | .para => "p"
  | .heading n => s!"h{n}"
  | .rule => "r"
  | .fence => "f"
  | .indented => "c"
  | .math cl => s!"m{if cl then 1 else 0}"
  | .html => "H"
  | .defs => "d"

mutual
def showTree : Tree → String
  | .mk t s e [] _ => s!"{showTag t}:{s}:{e}"
  | .mk t s e cs _ => s!"{showTag t}:{s}:{e}(" ++ showTrees cs ++ ")"
def showTrees : List Tree → String
  | [] => ""
  | [t] => showTree t
  | t :: ts => showTree t ++ " " ++ showTrees ts
end

def showForest (ts : List Tree) : String := showTrees ts

end AnthologyParse.Model
