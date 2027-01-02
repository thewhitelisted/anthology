namespace AnthologyMathPlacement

structure Extent where
  width : Int
  height : Int
  depth : Int
  deriving Repr, DecidableEq

structure ByStyle where
  display : Int
  text : Int
  deriving Repr, DecidableEq

structure Staircase where
  heights : List Int := []
  kerns : List Int := []
  deriving Repr, DecidableEq

structure Corners where
  topRight : Staircase := {}
  bottomRight : Staircase := {}
  topLeft : Staircase := {}
  bottomLeft : Staircase := {}
  deriving Repr, DecidableEq

structure Base where
  box : Extent
  italic : Int := 0
  glyph : Option Corners := none
  deriving Repr, DecidableEq

structure FirstGlyph where
  height : Int
  depth : Int
  corners : Corners := {}
  deriving Repr, DecidableEq

structure Script where
  box : Extent
  first : Option FirstGlyph := none
  deriving Repr, DecidableEq

structure ScriptConstants where
  supShift : Int
  supShiftCramped : Int
  supBottomMin : Int
  supDrop : Int
  subShift : Int
  subTopMax : Int
  subDrop : Int
  gapMin : Int
  supBottomMaxWithSub : Int
  space : Int
  deriving Repr, DecidableEq

structure Spot where
  x : Int
  y : Int
  deriving Repr, DecidableEq

structure PlacedScripts where
  sup : Option Spot
  sub : Option Spot
  extent : Extent
  deriving Repr, DecidableEq

structure FractionConstants where
  numShift : ByStyle
  denShift : ByStyle
  numGap : ByStyle
  denGap : ByStyle
  rule : Int
  axis : Int
  pad : Int
  deriving Repr, DecidableEq

structure PlacedFraction where
  num : Spot
  den : Spot
  ruleX : Int
  ruleWidth : Int
  ruleBottom : Int
  ruleTop : Int
  extent : Extent
  deriving Repr, DecidableEq

structure RadicalConstants where
  gap : ByStyle
  rule : Int
  extra : Int
  kernBefore : Int
  kernAfter : Int
  raisePercent : Int
  deriving Repr, DecidableEq

structure PlacedRadical where
  degree : Option Spot
  surd : Spot
  bodyX : Int
  ruleBottom : Int
  ruleTop : Int
  extent : Extent
  deriving Repr, DecidableEq

structure LimitConstants where
  upperGap : Int
  upperRise : Int
  lowerGap : Int
  lowerDrop : Int
  deriving Repr, DecidableEq

structure PlacedLimits where
  opX : Int
  sup : Option Spot
  sub : Option Spot
  extent : Extent
  deriving Repr, DecidableEq

structure Policy where
  crampedLowers : Bool := true
  supKeepsBottomMin : Bool := true
  boxBaseDrops : Bool := true
  glyphBaseDrops : Bool := false
  subKeepsTopMax : Bool := true
  topMaxBesideSup : Bool := false
  pairKeepsGap : Bool := true
  pairLiftsSup : Bool := true
  liftStopsAtGap : Bool := false
  stepIncludesHeight : Bool := true
  pairMovesTogether : Bool := true
  boxesKern : Bool := false
  kernTakesLeast : Bool := true
  kernAtScriptEdge : Bool := true
  kernAtBaseEdge : Bool := true
  kernTranslates : Bool := true
  supAfterItalic : Bool := true
  subAfterItalic : Bool := false
  spaceAfter : Bool := true
  advanceCoversSub : Bool := true
  extentCoversScripts : Bool := true
  displayConstants : Bool := true
  ruleOnAxis : Bool := true
  gapFromRule : Bool := true
  partsCentred : Bool := true
  fractionPads : Bool := true
  surplusIsHalved : Bool := true
  radicalExtra : Bool := true
  surdMeetsRule : Bool := true
  kernsWithoutDegree : Bool := false
  degreeStaysInside : Bool := true
  degreeFromSurdBottom : Bool := true
  limitKeepsGap : Bool := true
  limitKeepsRise : Bool := true
  limitFollowsItalic : Bool := true
  limitsWiden : Bool := true
  limitsExtendBox : Bool := true

def Policy.correct : Policy := {}

def atLeastIf (on : Bool) (bound value : Int) : Int := if on then max bound value else value

def pick (p : Policy) (display : Bool) (v : ByStyle) : Int :=
  if p.displayConstants && display then v.display else v.text

def dropsWithBase (p : Policy) (b : Base) : Bool :=
  if b.glyph.isSome then p.glyphBaseDrops else p.boxBaseDrops

def supRise (p : Policy) (c : ScriptConstants) (cramped : Bool) (b : Base) (sup : Extent) : Int :=
  let shift := if p.crampedLowers && cramped then c.supShiftCramped else c.supShift
  atLeastIf (dropsWithBase p b) (b.box.height - c.supDrop)
    (atLeastIf p.supKeepsBottomMin (sup.depth + c.supBottomMin) shift)

def subStart (p : Policy) (c : ScriptConstants) (b : Base) : Int :=
  atLeastIf (dropsWithBase p b) (b.box.depth + c.subDrop) c.subShift

def subFall (p : Policy) (c : ScriptConstants) (b : Base) (sub : Extent) : Int :=
  atLeastIf p.subKeepsTopMax (sub.height - c.subTopMax) (subStart p c b)

structure Shifts where
  up : Int
  down : Int
  deriving Repr, DecidableEq

def pairShifts (p : Policy) (c : ScriptConstants) (cramped : Bool) (b : Base) (sup sub : Extent) :
    Shifts :=
  let up := supRise p c cramped b sup
  let down := if p.topMaxBesideSup then subFall p c b sub else subStart p c b
  let lack := c.gapMin - ((up - sup.depth) - (sub.height - down))
  if p.pairKeepsGap && decide (0 < lack) then
    let room := max 0 (c.supBottomMaxWithSub - (up - sup.depth))
    let lift := if p.pairLiftsSup then (if p.liftStopsAtGap then min lack room else room) else 0
    ⟨up + lift, down + lack - lift⟩
  else ⟨up, down⟩

def climb (p : Policy) : List Int → List Int → Int → Int
  | h :: hs, k :: ks, v =>
    if v < h ∨ (p.stepIncludesHeight = false ∧ v = h) then k else climb p hs ks v
  | _, ks, _ => ks.headD 0

def Staircase.at (p : Policy) (s : Staircase) (v : Int) : Int := climb p s.heights s.kerns v

def cornerKern (p : Policy) (base script : Staircase) (scriptEdge baseEdge baseline : Int) : Int :=
  let sum := fun v => base.at p v + script.at p (if p.kernTranslates then v - baseline else v)
  if p.kernAtScriptEdge && p.kernAtBaseEdge then
    if p.kernTakesLeast then min (sum scriptEdge) (sum baseEdge)
    else max (sum scriptEdge) (sum baseEdge)
  else if p.kernAtScriptEdge then sum scriptEdge
  else sum baseEdge

def kernGlyph (p : Policy) (s : Script) : Option FirstGlyph :=
  if p.boxesKern then some (s.first.getD ⟨s.box.height, s.box.depth, {}⟩) else s.first

def supKern (p : Policy) (b : Base) (sup : Script) (up : Int) : Int :=
  match b.glyph, kernGlyph p sup with
  | some corners, some g =>
    cornerKern p corners.topRight g.corners.bottomLeft (up - g.depth) b.box.height up
  | _, _ => 0

def subKern (p : Policy) (b : Base) (sub : Script) (down : Int) : Int :=
  match b.glyph, kernGlyph p sub with
  | some corners, some g =>
    cornerKern p corners.bottomRight g.corners.topLeft (g.height - down) (-b.box.depth) (-down)
  | _, _ => 0

def supX (p : Policy) (b : Base) (sup : Script) (up : Int) : Int :=
  b.box.width + (if p.supAfterItalic then b.italic else 0) + supKern p b sup up

def subX (p : Policy) (b : Base) (sub : Script) (down : Int) : Int :=
  b.box.width + (if p.subAfterItalic then b.italic else 0) + subKern p b sub down

def spaceOf (p : Policy) (c : ScriptConstants) : Int := if p.spaceAfter then c.space else 0

def covering (p : Policy) (width : Int) (own : Extent) (parts : List (Int × Extent)) : Extent :=
  if p.extentCoversScripts then
    { width
      height := parts.foldl (fun top part => max top (part.1 + part.2.height)) own.height
      depth := parts.foldl (fun bottom part => max bottom (part.2.depth - part.1)) own.depth }
  else { own with width }

def scripts (p : Policy) (c : ScriptConstants) (cramped : Bool) (b : Base) :
    Option Script → Option Script → PlacedScripts
  | none, none => ⟨none, none, b.box⟩
  | some sup, none =>
    let up := supRise p c cramped b sup.box
    let x := supX p b sup up
    ⟨some ⟨x, up⟩, none, covering p (x + sup.box.width + spaceOf p c) b.box [(up, sup.box)]⟩
  | none, some sub =>
    let down := subFall p c b sub.box
    let x := subX p b sub down
    ⟨none, some ⟨x, -down⟩, covering p (x + sub.box.width + spaceOf p c) b.box [(-down, sub.box)]⟩
  | some sup, some sub =>
    let s :=
      if p.pairMovesTogether then pairShifts p c cramped b sup.box sub.box
      else ⟨supRise p c cramped b sup.box, subFall p c b sub.box⟩
    let over := supX p b sup s.up
    let under := subX p b sub s.down
    let edge := atLeastIf p.advanceCoversSub (under + sub.box.width) (over + sup.box.width)
    ⟨some ⟨over, s.up⟩, some ⟨under, -s.down⟩,
      covering p (edge + spaceOf p c) b.box [(s.up, sup.box), (-s.down, sub.box)]⟩

def centred (p : Policy) (outer inner : Int) : Int :=
  if p.partsCentred then (outer - inner) / 2 else 0

def fraction (p : Policy) (c : FractionConstants) (display : Bool) (num den : Extent) :
    PlacedFraction :=
  let ruleBottom := if p.ruleOnAxis then c.axis - c.rule / 2 else c.axis
  let ruleTop := ruleBottom + c.rule
  let above := if p.gapFromRule then ruleTop else c.axis
  let below := if p.gapFromRule then ruleBottom else c.axis
  let up := max (pick p display c.numShift) (above + pick p display c.numGap + num.depth)
  let down := max (pick p display c.denShift) (den.height + pick p display c.denGap - below)
  let width := max num.width den.width
  let pad := if p.fractionPads then c.pad else 0
  { num := ⟨pad + centred p width num.width, up⟩
    den := ⟨pad + centred p width den.width, -down⟩
    ruleX := pad
    ruleWidth := width
    ruleBottom
    ruleTop
    extent := ⟨width + 2 * pad, up + num.height, down + den.depth⟩ }

def surdNeeded (p : Policy) (c : RadicalConstants) (display : Bool) (body : Extent) : Int :=
  body.height + body.depth + pick p display c.gap + c.rule

def radical (p : Policy) (c : RadicalConstants) (display : Bool) (surd body : Extent)
    (degree : Option Extent) : PlacedRadical :=
  let surplus := max 0 (surd.height + surd.depth - surdNeeded p c display body)
  let gap := pick p display c.gap + if p.surplusIsHalved then surplus / 2 else 0
  let ruleBottom := body.height + gap
  let ruleTop := ruleBottom + c.rule
  let surdY := (if p.surdMeetsRule then ruleTop else ruleBottom) - surd.height
  let surdBottom := surdY - surd.depth
  let top := ruleTop + if p.radicalExtra then c.extra else 0
  let bottom := max body.depth (-surdBottom)
  match degree with
  | none =>
    let x := if p.kernsWithoutDegree then c.kernBefore else 0
    { degree := none
      surd := ⟨x, surdY⟩
      bodyX := x + surd.width
      ruleBottom
      ruleTop
      extent := ⟨x + surd.width + body.width, top, bottom⟩ }
  | some d =>
    let raise := (surd.height + surd.depth) * c.raisePercent / 100
    let y := raise + if p.degreeFromSurdBottom then surdBottom else 0
    let end' := c.kernBefore + d.width + c.kernAfter
    let x := if p.degreeStaysInside then max 0 end' else end'
    { degree := some ⟨c.kernBefore, y⟩
      surd := ⟨x, surdY⟩
      bodyX := x + surd.width
      ruleBottom
      ruleTop
      extent := ⟨x + surd.width + body.width, max top (y + d.height), max bottom (d.depth - y)⟩ }

def limitGap (p : Policy) (least reach ink : Int) : Int :=
  if p.limitKeepsGap && p.limitKeepsRise then max least (reach - ink)
  else if p.limitKeepsGap then least
  else reach - ink

def limits (p : Policy) (c : LimitConstants) (op : Extent) (italic : Int) (sup sub : Option Extent) :
    PlacedLimits :=
  let widthOf := fun (part : Option Extent) => (part.map (·.width)).getD op.width
  let width :=
    if p.limitsWiden then max op.width (max (widthOf sup) (widthOf sub)) else op.width
  let lean := if p.limitFollowsItalic then italic / 2 else 0
  let up := fun (s : Extent) => op.height + limitGap p c.upperGap c.upperRise s.depth + s.depth
  let down := fun (s : Extent) => op.depth + limitGap p c.lowerGap c.lowerDrop s.height + s.height
  { opX := centred p width op.width
    sup := sup.map fun s => ⟨centred p width s.width + lean, up s⟩
    sub := sub.map fun s => ⟨centred p width s.width - lean, -(down s)⟩
    extent :=
      if p.limitsExtendBox then
        ⟨width, (sup.map fun s => up s + s.height).getD op.height,
          (sub.map fun s => down s + s.depth).getD op.depth⟩
      else { op with width } }

end AnthologyMathPlacement
