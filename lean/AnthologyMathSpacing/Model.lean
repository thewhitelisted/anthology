namespace AnthologyMathSpacing

inductive Cls where
  | ord
  | op
  | bin
  | rel
  | opening
  | closing
  | punct
  | inner
  deriving Repr, DecidableEq

inductive Size where
  | display
  | text
  | script
  | scriptScript
  deriving Repr, DecidableEq

structure Style where
  size : Size
  cramped : Bool := false
  deriving Repr, DecidableEq

inductive Part where
  | sup
  | sub
  | num
  | den
  | radical
  | accent
  | underline
  | rootIndex
  deriving Repr, DecidableEq

structure Metrics where
  textMu : Nat
  scriptMu : Nat
  scriptScriptMu : Nat
  deriving Repr, DecidableEq

def Metrics.mu (m : Metrics) : Size → Nat
  | .display => m.textMu
  | .text => m.textMu
  | .script => m.scriptMu
  | .scriptScript => m.scriptScriptMu

inductive Item where
  | atom (cls : Cls) (width : Int)
  | mu (n : Int)
  | kern (n : Int)
  | style (size : Size)
  deriving Repr, DecidableEq

structure Placed where
  cls : Cls
  style : Style
  gap : Nat
  x : Int
  width : Int
  deriving Repr, DecidableEq

structure Row where
  placed : List Placed
  width : Int
  deriving Repr, DecidableEq

structure Policy where
  after : List Cls := [.bin, .op, .rel, .opening, .punct]
  before : List Cls := [.rel, .closing, .punct]
  atStart : Bool := true
  atEnd : Bool := true
  resolvedPrevious : Bool := true
  everyBin : Bool := true
  thin : Nat := 3
  medium : Nat := 4
  thick : Nat := 5
  relRel : Nat := 0
  leftThenRight : Bool := true
  scriptDrops : Bool := true
  scriptKeepsOps : Bool := true
  crampedDrops : Bool := false
  displayNumIsText : Bool := true
  scriptShrinks : Bool := true
  floorHolds : Bool := true
  radicalKeepsSize : Bool := true
  rootIndexSmallest : Bool := true
  rootIndexUncramps : Bool := true
  supKeepsCramped : Bool := true
  cramping : List Part := [.sub, .den, .radical, .accent]
  demotesRow : Bool := true
  demotesAcrossSpace : Bool := true
  gapAcrossSpace : Bool := true
  gapUsesRightStyle : Bool := true
  gapMuFollowsStyle : Bool := true
  spaceMuFollowsStyle : Bool := true
  switchUncramps : Bool := true
  styleFillsStart : Bool := false
  leading : Nat := 0
  trailing : Nat := 0

def Policy.correct : Policy := {}

def blockedBefore (p : Policy) : Option Cls → Bool
  | none => p.atStart
  | some c => p.after.contains c

def blockedAfter (p : Policy) : Option Cls → Bool
  | none => p.atEnd
  | some c => p.before.contains c

def demoteFrom (p : Policy) (previous : Option Cls) : List Cls → List Cls
  | [] => []
  | c :: rest =>
    if c = .bin ∧ (blockedBefore p previous || blockedAfter p rest.head?) then
      .ord :: (if p.everyBin then
        demoteFrom p (some (if p.resolvedPrevious then .ord else c)) rest else rest)
    else c :: demoteFrom p (some c) rest

def demote (p : Policy) (cs : List Cls) : List Cls := demoteFrom p none cs

structure Gap where
  mu : Nat
  inScript : Bool

def gapBetween (p : Policy) : Cls → Cls → Gap
  | .ord, .op | .op, .ord | .op, .op | .closing, .op | .inner, .op => ⟨p.thin, p.scriptKeepsOps⟩
  | .ord, .inner | .op, .inner | .closing, .inner => ⟨p.thin, false⟩
  | .inner, .ord | .inner, .opening | .inner, .punct | .inner, .inner => ⟨p.thin, false⟩
  | .punct, .bin => ⟨0, false⟩
  | .punct, _ => ⟨p.thin, false⟩
  | .ord, .bin | .closing, .bin | .inner, .bin => ⟨p.medium, false⟩
  | .bin, .ord | .bin, .op | .bin, .opening | .bin, .inner => ⟨p.medium, false⟩
  | .ord, .rel | .op, .rel | .closing, .rel | .inner, .rel => ⟨p.thick, false⟩
  | .rel, .ord | .rel, .op | .rel, .opening | .rel, .inner => ⟨p.thick, false⟩
  | .rel, .rel => ⟨p.relRel, false⟩
  | _, _ => ⟨0, false⟩

def Size.isScript : Size → Bool
  | .display | .text => false
  | .script | .scriptScript => true

def spacing (p : Policy) (left right : Cls) (s : Style) : Nat :=
  let g := if p.leftThenRight then gapBetween p left right else gapBetween p right left
  let drops := (p.scriptDrops && s.size.isScript) || (p.crampedDrops && s.cramped)
  if drops && !g.inScript then 0 else g.mu

def smaller (p : Policy) : Size → Size
  | .display | .text => .script
  | .script => if p.scriptShrinks then .scriptScript else .script
  | .scriptScript => if p.floorHolds then .scriptScript else .script

def childSize (p : Policy) (part : Part) (size : Size) : Size :=
  match part with
  | .sup | .sub => smaller p size
  | .num | .den => if p.displayNumIsText && size = .display then .text else smaller p size
  | .radical => if p.radicalKeepsSize then size else .text
  | .accent | .underline => size
  | .rootIndex => if p.rootIndexSmallest then .scriptScript else smaller p size

def child (p : Policy) (part : Part) (s : Style) : Style :=
  { size := childSize p part s.size
    cramped := p.cramping.contains part ||
      (s.cramped && (p.supKeepsCramped || part != .sup) &&
        !(p.rootIndexUncramps && part == .rootIndex)) }

def descend (p : Policy) (parts : List Part) (s : Style) : Style :=
  parts.foldl (fun t part => child p part t) s

def classes (items : List Item) : List Cls :=
  items.filterMap fun
    | .atom c _ => some c
    | _ => none

def Item.isSpace : Item → Bool
  | .mu _ | .kern _ => true
  | _ => false

def segments : List Item → List (List Item)
  | [] => [[]]
  | i :: rest =>
    match segments rest with
    | [] => [[i]]
    | s :: more => if i.isSpace then [] :: s :: more else (i :: s) :: more

def rowClasses (p : Policy) (items : List Item) : List Cls :=
  if !p.demotesRow then classes items
  else if p.demotesAcrossSpace then demote p (classes items)
  else (segments items).flatMap fun s => demote p (classes s)

def gapAfter (p : Policy) (previous : Option (Cls × Style)) (c : Cls) (s : Style) : Nat :=
  match previous with
  | none => p.leading
  | some (l, t) => spacing p l c (if p.gapUsesRightStyle then s else t)

def place (p : Policy) (m : Metrics) (base : Style) (s : Style) (previous : Option (Cls × Style))
    (x : Int) : List Item → List Cls → Row
  | [], _ => { placed := [], width := x + p.trailing * m.mu s.size }
  | .mu n :: rest, cs =>
    place p m base s (if p.gapAcrossSpace then previous else none)
      (x + n * m.mu (if p.spaceMuFollowsStyle then s else base).size) rest cs
  | .kern n :: rest, cs =>
    place p m base s (if p.gapAcrossSpace then previous else none) (x + n) rest cs
  | .style size :: rest, cs =>
    let s := { size, cramped := !p.switchUncramps && s.cramped }
    place p m base s (if p.styleFillsStart && previous.isNone then some (.ord, s) else previous)
      x rest cs
  | .atom c w :: rest, cs =>
    let c := cs.headD c
    let gap := gapAfter p previous c s
    let x := x + gap * m.mu (if p.gapMuFollowsStyle then s else base).size
    let more := place p m base s (some (c, s)) (x + w) rest cs.tail
    { placed := { cls := c, style := s, gap, x, width := w } :: more.placed, width := more.width }

def row (p : Policy) (m : Metrics) (s : Style) (items : List Item) : Row :=
  place p m s s none 0 items (rowClasses p items)

end AnthologyMathSpacing
