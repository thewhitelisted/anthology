import AnthologyVim.Selection

namespace AnthologyVim

inductive WordClass where
  | word
  | space
  | emoji
  | other
  deriving Repr, DecidableEq, BEq

structure ClusterFacts where
  firstEmoji : Bool := false
  firstPresentation : Bool := false
  emojiMark : Bool := false
  textSelector : Bool := false
  firstWord : Bool := false
  firstSpace : Bool := false
  deriving Repr, DecidableEq, BEq

structure ClassPolicy where
  emojiBeforeWord : Bool := true
  marksMakeEmoji : Bool := true
  textSelectorWins : Bool := true
  deriving Repr, DecidableEq, BEq

def ClassPolicy.correct : ClassPolicy := {}

def ClusterFacts.plainClass (f : ClusterFacts) : WordClass :=
  if f.firstWord then .word else if f.firstSpace then .space else .other

def ClusterFacts.showsAsEmoji (p : ClassPolicy) (f : ClusterFacts) : Bool :=
  f.firstEmoji &&
    (!p.textSelectorWins || !f.textSelector) &&
    (f.firstPresentation || (p.marksMakeEmoji && f.emojiMark))

def ClusterFacts.classWith (p : ClassPolicy) (f : ClusterFacts) : WordClass :=
  if p.emojiBeforeWord then
    if f.showsAsEmoji p then .emoji else f.plainClass
  else if f.firstWord then .word
  else if f.showsAsEmoji p then .emoji
  else f.plainClass

def ClusterFacts.wordClass (f : ClusterFacts) : WordClass :=
  f.classWith .correct

structure UnitPolicy where
  extendLeft : Bool := true
  extendRight : Bool := true
  endCountsFromHit : Bool := true
  splitNonWordClasses : Bool := true
  lineEndTakesLastCluster : Bool := true
  lineUnitKeepsBreak : Bool := true
  checksBoundary : Bool := true
  hitStartsAtClick : Bool := true
  deriving Repr, DecidableEq, BEq

def UnitPolicy.correct : UnitPolicy := {}

def UnitPolicy.sameUnit (p : UnitPolicy) (a b : WordClass) : Bool :=
  if p.splitNonWordClasses then decide (a = b) else decide ((a = .word) = (b = .word))

def runStartWith (p : UnitPolicy) (cls : List WordClass) (hit : Nat) (c : WordClass) : Nat :=
  if p.extendLeft then hit - ((cls.take hit).reverse.takeWhile (p.sameUnit c)).length else hit

def runEndWith (p : UnitPolicy) (cls : List WordClass) (hit : Nat) (c : WordClass) : Nat :=
  if p.extendRight then
    hit + ((cls.drop (if p.endCountsFromHit then hit else hit + 1)).takeWhile (p.sameUnit c)).length
  else hit + 1

def widthBefore (ws : List Nat) (i : Nat) : Nat :=
  (ws.take i).foldl (· + ·) 0

def lineWordWith (p : UnitPolicy) (cs : List (Nat × ClusterFacts)) (rel : Nat) : ByteRange :=
  let ws := cs.map (·.1)
  let cls := cs.map (·.2.wordClass)
  let before := countClustersBefore 0 rel ws
  let hit :=
    if !p.hitStartsAtClick then before - 1
    else if before < cls.length then before
    else if p.lineEndTakesLastCluster then cls.length - 1
    else before
  match cls[hit]? with
  | none => { start := rel, end_ := rel }
  | some c =>
    { start := widthBefore ws (runStartWith p cls hit c)
      end_ := widthBefore ws (runEndWith p cls hit c) }

structure ClassedLine where
  clusters : List (Nat × ClusterFacts)
  breakLen : Nat
  deriving Repr, DecidableEq, BEq

structure ClassedBuffer where
  lines : List ClassedLine
  deriving Repr, DecidableEq, BEq

def ClassedBuffer.toBuffer (b : ClassedBuffer) : BufferModel :=
  { lines := b.lines.map fun l => { clusters := l.clusters.map (·.1), breakLen := l.breakLen } }

def ClassedBuffer.wordAtWith (p : UnitPolicy) (b : ClassedBuffer) (at_ : Nat) : Option ByteRange :=
  let buf := b.toBuffer
  if p.checksBoundary && !buf.isGraphemeBoundary at_ then none
  else
    let line := buf.lineOf at_
    match buf.lineBounds[line]?, b.lines[line]? with
    | some lb, some l =>
      let r := lineWordWith p l.clusters (at_ - lb.start)
      some { start := lb.start + r.start, end_ := lb.start + r.end_ }
    | _, _ => none

def ClassedBuffer.lineAtWith (p : UnitPolicy) (b : ClassedBuffer) (at_ : Nat) : Option ByteRange :=
  let buf := b.toBuffer
  if p.checksBoundary && !buf.isGraphemeBoundary at_ then none
  else
    (buf.lineBounds[buf.lineOf at_]?).map fun lb =>
      { start := lb.start, end_ := if p.lineUnitKeepsBreak then lb.end_ else lb.contentEnd }

def ClassedBuffer.wordAt (b : ClassedBuffer) (at_ : Nat) : Option ByteRange :=
  b.wordAtWith .correct at_

def ClassedBuffer.lineAt (b : ClassedBuffer) (at_ : Nat) : Option ByteRange :=
  b.lineAtWith .correct at_

structure SpanPolicy where
  backwardAnchorsOriginEnd : Bool := true
  forwardAnchorsOriginStart : Bool := true
  forwardReachesTargetEnd : Bool := true
  headFollowsTarget : Bool := true
  deriving Repr, DecidableEq, BEq

def SpanPolicy.correct : SpanPolicy := {}

def spanningUnitsWith (p : SpanPolicy) (origin target : ByteRange) : Selection :=
  let (anchor, head) :=
    if target.start < origin.start then
      (if p.backwardAnchorsOriginEnd then origin.end_ else origin.start, target.start)
    else
      (if p.forwardAnchorsOriginStart then origin.start else origin.end_,
       if p.forwardReachesTargetEnd then max origin.end_ target.end_ else target.start)
  if p.headFollowsTarget then
    { anchor := anchor, head := head, kind := .exclusive }
  else
    { anchor := head, head := anchor, kind := .exclusive }

def spanningUnits (origin target : ByteRange) : Selection :=
  spanningUnitsWith .correct origin target

end AnthologyVim
