import AnthologyVim.UnitSpec

namespace AnthologyVim

structure EmphasisSpan where
  span : ByteRange
  content : ByteRange
  deriving Repr, DecidableEq, BEq

def EmphasisSpan.delimiterAt (e : EmphasisSpan) (o : Nat) : Bool :=
  (decide (e.span.start ≤ o) && decide (o < e.content.start)) ||
    (decide (e.content.end_ ≤ o) && decide (o < e.span.end_))

inductive DelimiterSource where
  | parserSpans
  | ignored
  | everyUnderscore
  | pairedUnderscores
  deriving Repr, DecidableEq, BEq

structure EmphasisWordPolicy where
  source : DelimiterSource := .parserSpans
  maskFacts : ClusterFacts := {}
  nestedSpansCount : Bool := true
  contentStartIsDelimiter : Bool := false
  absoluteOffsets : Bool := true
  masksByClusterIndex : Bool := false
  checksBoundary : Bool := true
  deriving Repr, DecidableEq, BEq

def EmphasisWordPolicy.correct : EmphasisWordPolicy := {}

def EmphasisSpan.delimiterAtWith (p : EmphasisWordPolicy) (e : EmphasisSpan) (o : Nat) : Bool :=
  if p.contentStartIsDelimiter then
    (decide (e.span.start ≤ o) && decide (o ≤ e.content.start)) ||
      (decide (e.content.end_ ≤ o) && decide (o < e.span.end_))
  else e.delimiterAt o

def EmphasisSpan.within (inner outer : EmphasisSpan) : Bool :=
  inner != outer && decide (outer.span.start ≤ inner.span.start) &&
    decide (inner.span.end_ ≤ outer.span.end_)

def pairUp : List Nat → List Nat
  | a :: b :: rest => a :: b :: pairUp rest
  | _ => []

def EmphasisWordPolicy.isDelimiter (p : EmphasisWordPolicy) (spans : List EmphasisSpan)
    (underscores : List Nat) (o : Nat) : Bool :=
  match p.source with
  | .parserSpans =>
    let kept := if p.nestedSpansCount then spans else spans.filter fun e => !spans.any e.within
    kept.any (·.delimiterAtWith p o)
  | .ignored => false
  | .everyUnderscore => underscores.contains o
  | .pairedUnderscores => (pairUp underscores).contains o

def maskClusters (masked : ClusterFacts) (delim : Nat → Bool) (byIndex : Bool) :
    Nat → List (Nat × ClusterFacts) → List (Nat × ClusterFacts)
  | _, [] => []
  | o, (w, f) :: rest =>
    (w, if delim o then masked else f) ::
      maskClusters masked delim byIndex (o + if byIndex then 1 else w) rest

def ClassedBuffer.maskDelimitersWith (p : EmphasisWordPolicy) (b : ClassedBuffer)
    (spans : List EmphasisSpan) (underscores : List Nat) : ClassedBuffer :=
  { lines := (b.toBuffer.lineBounds.zip b.lines).map fun (lb, l) =>
      { l with
        clusters := maskClusters p.maskFacts (p.isDelimiter spans underscores)
          p.masksByClusterIndex (if p.absoluteOffsets then lb.start else 0) l.clusters } }

def ClassedBuffer.emphasisWordAtWith (p : EmphasisWordPolicy) (b : ClassedBuffer)
    (spans : List EmphasisSpan) (underscores : List Nat) (at_ : Nat) : Option ByteRange :=
  (b.maskDelimitersWith p spans underscores).wordAtWith { checksBoundary := p.checksBoundary } at_

def ClassedBuffer.emphasisWordAt (b : ClassedBuffer) (spans : List EmphasisSpan) (at_ : Nat) :
    Option ByteRange :=
  b.emphasisWordAtWith .correct spans [] at_

def emphasisClasses (spans : List EmphasisSpan) (start : Nat) (cl : ClassedLine) : List WordClass :=
  let ws := cl.clusters.map (·.1)
  cl.clusters.mapIdx fun j c =>
    if spans.any (·.delimiterAt (start + widthBefore ws j)) then .other else c.2.wordClass

def EmphasisWordIsClickRun (p : EmphasisWordPolicy) : Prop :=
  ∀ (b : ClassedBuffer) (spans : List EmphasisSpan) (underscores : List Nat) (at_ k : Nat)
    (lb : LineBounds) (cl : ClassedLine),
    b.toBuffer.wf = true →
    b.toBuffer.isGraphemeBoundary at_ = true →
    b.toBuffer.lineOf at_ = k →
    b.toBuffer.lineBounds[k]? = some lb →
    b.lines[k]? = some cl →
    let ws := cl.clusters.map (·.1)
    let cls := emphasisClasses spans lb.start cl
    (cls = [] → b.emphasisWordAtWith p spans underscores at_ = some ⟨at_, at_⟩) ∧
    (cls ≠ [] → ∃ h c, cls[h]? = some c ∧ ClickCluster ws cls.length lb.start at_ h) ∧
    ∀ h c, cls[h]? = some c → ClickCluster ws cls.length lb.start at_ h →
      ∃ s e,
        b.emphasisWordAtWith p spans underscores at_ =
          some ⟨lb.start + widthBefore ws s, lb.start + widthBefore ws e⟩ ∧
        s ≤ h ∧ h < e ∧ e ≤ cls.length ∧
        (∀ j, s ≤ j → j < e → cls[j]? = some c) ∧
        (∀ j, s = j + 1 → cls[j]? ≠ some c) ∧
        cls[e]? ≠ some c

def EmphasisWordRejectsNonBoundary (p : EmphasisWordPolicy) : Prop :=
  ∀ (b : ClassedBuffer) (spans : List EmphasisSpan) (underscores : List Nat) (at_ : Nat),
    b.toBuffer.isGraphemeBoundary at_ = false →
    b.emphasisWordAtWith p spans underscores at_ = none

def EmphasisWordWithoutSpansIsWordAt (p : EmphasisWordPolicy) : Prop :=
  ∀ (b : ClassedBuffer) (underscores : List Nat) (at_ : Nat),
    b.emphasisWordAtWith p [] underscores at_ = b.wordAt at_

end AnthologyVim
