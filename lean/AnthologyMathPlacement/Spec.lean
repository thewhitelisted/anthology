import AnthologyMathPlacement.Model

namespace AnthologyMathPlacement

def IsLeast (ok : Int → Prop) (v : Int) : Prop := ok v ∧ ∀ w, ok w → v ≤ w

def IsGreatest (ok : Int → Prop) (v : Int) : Prop := ok v ∧ ∀ w, ok w → w ≤ v

def SupHighEnough (c : ScriptConstants) (cramped : Bool) (b : Base) (sup : Extent) (up : Int) :
    Prop :=
  (if cramped then c.supShiftCramped else c.supShift) ≤ up ∧
    c.supBottomMin ≤ up - sup.depth ∧
    (b.glyph = none → b.box.height - up ≤ c.supDrop)

def SubLowEnough (c : ScriptConstants) (b : Base) (down : Int) : Prop :=
  c.subShift ≤ down ∧ (b.glyph = none → c.subDrop ≤ down - b.box.depth)

def LoneSubLowEnough (c : ScriptConstants) (b : Base) (sub : Extent) (down : Int) : Prop :=
  SubLowEnough c b down ∧ sub.height - down ≤ c.subTopMax

def SupIsAsLowAsAllowed (p : Policy) : Prop :=
  ∀ c cramped b sup, IsLeast (SupHighEnough c cramped b sup) (supRise p c cramped b sup)

def LoneSubIsAsHighAsAllowed (p : Policy) : Prop :=
  ∀ c b sub, IsLeast (LoneSubLowEnough c b sub) (subFall p c b sub)

structure PairRule (c : ScriptConstants) (sup sub : Extent) (up₀ down₀ : Int) (s : Shifts) :
    Prop where
  kept : c.gapMin ≤ (up₀ - sup.depth) - (sub.height - down₀) → s = ⟨up₀, down₀⟩
  gap : (up₀ - sup.depth) - (sub.height - down₀) < c.gapMin →
    (s.up - sup.depth) - (sub.height - s.down) = c.gapMin
  lift : (up₀ - sup.depth) - (sub.height - down₀) < c.gapMin →
    IsLeast (fun v => up₀ - sup.depth ≤ v ∧ c.supBottomMaxWithSub ≤ v) (s.up - sup.depth)

def PairFollowsRule (p : Policy) : Prop :=
  ∀ c cramped b sup sub up₀ down₀, IsLeast (SupHighEnough c cramped b sup) up₀ →
    IsLeast (SubLowEnough c b) down₀ →
    PairRule c sup sub up₀ down₀ (pairShifts p c cramped b sup sub)

def PairNeverTooClose (p : Policy) : Prop :=
  ∀ c cramped b sup sub, c.gapMin ≤
    ((pairShifts p c cramped b sup sub).up - sup.depth) -
      (sub.height - (pairShifts p c cramped b sup sub).down)

def GlyphHeightIsIgnored (p : Policy) : Prop :=
  ∀ c cramped (b b' : Base) sup sub, b.glyph.isSome → b'.glyph.isSome →
    supRise p c cramped b sup = supRise p c cramped b' sup ∧
      subFall p c b sub = subFall p c b' sub ∧
      pairShifts p c cramped b sup sub = pairShifts p c cramped b' sup sub

def Staircase.WellFormed (s : Staircase) : Prop :=
  s.heights.Pairwise (· < ·) ∧
    (s.kerns.length = s.heights.length + 1 ∨ s = {})

def StepHolds (s : Staircase) (v : Int) (i : Nat) : Prop :=
  (∀ j h, j < i → s.heights[j]? = some h → h ≤ v) ∧
    (∀ h, s.heights[i]? = some h → v < h) ∧ i ≤ s.heights.length

def StaircaseFollowsSpec (p : Policy) : Prop :=
  ∀ (s : Staircase) v i, s.WellFormed → StepHolds s v i → s.at p v = s.kerns[i]?.getD 0

def step (s : Staircase) (v : Int) : Int :=
  s.kerns[(s.heights.filter (· ≤ v)).length]?.getD 0

def IsSmallerOf (a b v : Int) : Prop := v ≤ a ∧ v ≤ b ∧ (v = a ∨ v = b)

def SupKernFollowsSpec (p : Policy) : Prop :=
  ∀ (b : Base) (box : Extent) (corners : Corners) (g : FirstGlyph) up, b.glyph = some corners →
    corners.topRight.WellFormed → g.corners.bottomLeft.WellFormed →
    IsSmallerOf
      (step corners.topRight (up - g.depth) + step g.corners.bottomLeft (-g.depth))
      (step corners.topRight b.box.height + step g.corners.bottomLeft (b.box.height - up))
      (supKern p b ⟨box, some g⟩ up)

def SubKernFollowsSpec (p : Policy) : Prop :=
  ∀ (b : Base) (box : Extent) (corners : Corners) (g : FirstGlyph) down, b.glyph = some corners →
    corners.bottomRight.WellFormed → g.corners.topLeft.WellFormed →
    IsSmallerOf
      (step corners.bottomRight (g.height - down) + step g.corners.topLeft g.height)
      (step corners.bottomRight (-b.box.depth) + step g.corners.topLeft (down - b.box.depth))
      (subKern p b ⟨box, some g⟩ down)

def BoxesHaveNoKern (p : Policy) : Prop :=
  ∀ (b : Base) (s : Script) shift, b.glyph = none ∨ s.first = none →
    supKern p b s shift = 0 ∧ subKern p b s shift = 0

def ScriptsStartAfterBase (p : Policy) : Prop :=
  ∀ c cramped b sup sub,
    (∀ spot, (scripts p c cramped b sup sub).sup = some spot →
      ∃ s, sup = some s ∧ spot.x = b.box.width + b.italic + supKern p b s spot.y) ∧
    (∀ spot, (scripts p c cramped b sup sub).sub = some spot →
      ∃ s, sub = some s ∧ spot.x = b.box.width + subKern p b s (-spot.y))

def ScriptsUseShifts (p : Policy) : Prop :=
  ∀ c cramped b (sup sub : Script),
    (scripts p c cramped b none none).sup = none ∧
    (scripts p c cramped b none none).sub = none ∧
    (scripts p c cramped b none none).extent = b.box ∧
    (scripts p c cramped b (some sup) none).sub = none ∧
    (scripts p c cramped b none (some sub)).sup = none ∧
    (scripts p c cramped b (some sup) none).sup.map Spot.y =
      some (supRise p c cramped b sup.box) ∧
    (scripts p c cramped b none (some sub)).sub.map Spot.y = some (-subFall p c b sub.box) ∧
    (scripts p c cramped b (some sup) (some sub)).sup.map Spot.y =
      some (pairShifts p c cramped b sup.box sub.box).up ∧
    (scripts p c cramped b (some sup) (some sub)).sub.map Spot.y =
      some (-(pairShifts p c cramped b sup.box sub.box).down)

def placedParts (sup sub : Option Extent) (at₁ at₂ : Option Spot) : List (Spot × Extent) :=
  (match at₁, sup with | some s, some e => [(s, e)] | _, _ => []) ++
    (match at₂, sub with | some s, some e => [(s, e)] | _, _ => [])

def EndsAfterWidest (parts : List (Spot × Extent)) (space width : Int) : Prop :=
  parts ≠ [] → IsLeast (fun w => ∀ q ∈ parts, q.1.x + q.2.width + space ≤ w) width

def CoversHeights (own : Extent) (parts : List (Spot × Extent)) (e : Extent) : Prop :=
  IsLeast (fun h => own.height ≤ h ∧ ∀ q ∈ parts, q.1.y + q.2.height ≤ h) e.height ∧
    IsLeast (fun d => own.depth ≤ d ∧ ∀ q ∈ parts, q.2.depth - q.1.y ≤ d) e.depth

def ScriptsExtentIsTight (p : Policy) : Prop :=
  ∀ c cramped (b : Base) (sup sub : Option Script),
    let r := scripts p c cramped b sup sub
    let parts := placedParts (sup.map (·.box)) (sub.map (·.box)) r.sup r.sub
    EndsAfterWidest parts c.space r.extent.width ∧ CoversHeights b.box parts r.extent

def HalfUp (whole part : Int) : Prop := 0 ≤ whole - 2 * part ∧ whole - 2 * part ≤ 1

def RuleSitsOnAxis (p : Policy) : Prop :=
  ∀ c display num den,
    let r := fraction p c display num den
    r.ruleTop - r.ruleBottom = c.rule ∧ HalfUp c.rule (c.axis - r.ruleBottom)

def styled (display : Bool) (v : ByStyle) : Int := if display then v.display else v.text

def FractionPartsAreClose (p : Policy) : Prop :=
  ∀ c display num den,
    let r := fraction p c display num den
    IsLeast (fun y => styled display c.numShift ≤ y ∧
      styled display c.numGap ≤ (y - num.depth) - r.ruleTop) r.num.y ∧
    IsGreatest (fun y => y ≤ -styled display c.denShift ∧
      styled display c.denGap ≤ r.ruleBottom - (y + den.height)) r.den.y

def FractionIsCentred (p : Policy) : Prop :=
  ∀ c display num den,
    let r := fraction p c display num den
    r.ruleX = c.pad ∧
    IsLeast (fun w => num.width ≤ w ∧ den.width ≤ w) r.ruleWidth ∧
    HalfUp (r.ruleWidth - num.width) (r.num.x - r.ruleX) ∧
    HalfUp (r.ruleWidth - den.width) (r.den.x - r.ruleX) ∧
    r.extent = ⟨r.ruleWidth + 2 * c.pad, r.num.y + num.height, den.depth - r.den.y⟩

def RadicalRuleMeetsSurd (p : Policy) : Prop :=
  ∀ c display surd body degree,
    let r := radical p c display surd body degree
    r.ruleTop = r.surd.y + surd.height ∧ r.ruleTop - r.ruleBottom = c.rule ∧
      r.bodyX = r.surd.x + surd.width

def RadicalClearsBody (p : Policy) : Prop :=
  ∀ c display surd body degree,
    let r := radical p c display surd body degree
    styled display c.gap ≤ r.ruleBottom - body.height ∧
    (surd.height + surd.depth ≤ body.height + body.depth + styled display c.gap + c.rule →
      r.ruleBottom - body.height = styled display c.gap) ∧
    (body.height + body.depth + styled display c.gap + c.rule ≤ surd.height + surd.depth →
      HalfUp (surd.height + surd.depth - (body.height + body.depth + styled display c.gap + c.rule))
        (r.ruleBottom - body.height - styled display c.gap))

def RadicalSurdReachesBody (p : Policy) : Prop :=
  ∀ c display surd body degree,
    body.height + body.depth + styled display c.gap + c.rule ≤ surd.height + surd.depth →
    body.depth ≤ surd.depth - (radical p c display surd body degree).surd.y

def RadicalDegreeRule (p : Policy) : Prop :=
  ∀ c display surd body d,
    let r := radical p c display surd body (some d)
    ∃ spot, r.degree = some spot ∧ spot.x = c.kernBefore ∧
      (let above := 100 * (spot.y - (r.surd.y - surd.depth))
       let share := (surd.height + surd.depth) * c.raisePercent
       above ≤ share ∧ share < above + 100) ∧
      IsLeast (fun x => 0 ≤ x ∧ c.kernBefore + d.width + c.kernAfter ≤ x) r.surd.x

def RadicalWithoutDegree (p : Policy) : Prop :=
  ∀ c display surd body,
    (radical p c display surd body none).degree = none ∧
      (radical p c display surd body none).surd.x = 0

def RadicalExtentIsTight (p : Policy) : Prop :=
  ∀ c display surd body (degree : Option Extent),
    let r := radical p c display surd body degree
    let parts := placedParts degree none r.degree none
    r.extent.width = r.bodyX + body.width ∧
      CoversHeights ⟨0, r.ruleTop + c.extra, max body.depth (surd.depth - r.surd.y)⟩ parts r.extent

def LimitsAreClose (p : Policy) : Prop :=
  ∀ c (op : Extent) italic (sup sub : Option Extent),
    let r := limits p c op italic sup sub
    (r.sup.isSome = sup.isSome ∧ r.sub.isSome = sub.isSome) ∧
    (∀ spot s, r.sup = some spot → sup = some s →
      IsLeast (fun y => op.height + c.upperRise ≤ y ∧ op.height + c.upperGap ≤ y - s.depth)
        spot.y) ∧
    (∀ spot s, r.sub = some spot → sub = some s →
      IsGreatest (fun y => y ≤ -op.depth - c.lowerDrop ∧ y + s.height ≤ -op.depth - c.lowerGap)
        spot.y)

def LimitsAreCentred (p : Policy) : Prop :=
  ∀ c (op : Extent) italic (sup sub : Option Extent),
    let r := limits p c op italic sup sub
    IsLeast (fun w => op.width ≤ w ∧ (∀ s, sup = some s → s.width ≤ w) ∧
      ∀ s, sub = some s → s.width ≤ w) r.extent.width ∧
    HalfUp (r.extent.width - op.width) r.opX ∧
    ∃ lean, HalfUp italic lean ∧
      (∀ spot s, r.sup = some spot → sup = some s →
        HalfUp (r.extent.width - s.width) (spot.x - lean)) ∧
      (∀ spot s, r.sub = some spot → sub = some s →
        HalfUp (r.extent.width - s.width) (spot.x + lean))

def LimitsExtent (p : Policy) : Prop :=
  ∀ c (op : Extent) italic (sup sub : Option Extent),
    let r := limits p c op italic sup sub
    (sup = none → r.extent.height = op.height) ∧ (sub = none → r.extent.depth = op.depth) ∧
    (∀ spot s, r.sup = some spot → sup = some s → r.extent.height = spot.y + s.height) ∧
    (∀ spot s, r.sub = some spot → sub = some s → r.extent.depth = s.depth - spot.y)

end AnthologyMathPlacement
