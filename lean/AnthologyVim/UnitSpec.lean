import AnthologyVim.Units
import AnthologyVim.Visual

namespace AnthologyVim

def EmojiPresentationIsEmoji (p : ClassPolicy) : Prop :=
  ∀ f : ClusterFacts,
    f.firstEmoji = true →
    f.textSelector = false →
    (f.firstPresentation = true ∨ f.emojiMark = true) →
    f.classWith p = .emoji

def TextPresentationKeepsScalarClass (p : ClassPolicy) : Prop :=
  ∀ f : ClusterFacts,
    (f.firstEmoji = false ∨ f.textSelector = true ∨
      (f.firstPresentation = false ∧ f.emojiMark = false)) →
    f.classWith p = f.plainClass

def WordRunContainsHit (p : UnitPolicy) : Prop :=
  ∀ (cls : List WordClass) (hit : Nat) (c : WordClass),
    cls[hit]? = some c →
    runStartWith p cls hit c ≤ hit ∧
    hit < runEndWith p cls hit c ∧
    runEndWith p cls hit c ≤ cls.length

def WordRunUniform (p : UnitPolicy) : Prop :=
  ∀ (cls : List WordClass) (hit : Nat) (c : WordClass) (j : Nat),
    cls[hit]? = some c →
    runStartWith p cls hit c ≤ j →
    j < runEndWith p cls hit c →
    cls[j]? = some c

def WordRunMaximal (p : UnitPolicy) : Prop :=
  ∀ (cls : List WordClass) (hit : Nat) (c : WordClass),
    cls[hit]? = some c →
    (∀ j, runStartWith p cls hit c = j + 1 → cls[j]? ≠ some c) ∧
    cls[runEndWith p cls hit c]? ≠ some c

def UnitsRejectNonBoundary (p : UnitPolicy) : Prop :=
  ∀ (b : ClassedBuffer) (at_ : Nat),
    b.toBuffer.isGraphemeBoundary at_ = false →
    b.wordAtWith p at_ = none ∧ b.lineAtWith p at_ = none

def WordAtCoversClick (p : UnitPolicy) : Prop :=
  ∀ (b : ClassedBuffer) (at_ : Nat),
    b.toBuffer.wf = true →
    b.toBuffer.isGraphemeBoundary at_ = true →
    ∃ r lb,
      b.wordAtWith p at_ = some r ∧
      lb ∈ b.toBuffer.lineBounds ∧
      lb.start ≤ r.start ∧ r.start ≤ at_ ∧ at_ ≤ r.end_ ∧ r.end_ ≤ lb.contentEnd ∧
      (lb.start < lb.contentEnd → r.start < r.end_) ∧
      b.toBuffer.isGraphemeBoundary r.start = true ∧
      b.toBuffer.isGraphemeBoundary r.end_ = true

def ClickCluster (ws : List Nat) (n start at_ h : Nat) : Prop :=
  start + widthBefore ws h = at_ ∨ (h + 1 = n ∧ at_ = start + widthBefore ws n)

def WordAtIsClickRun (p : UnitPolicy) : Prop :=
  ∀ (b : ClassedBuffer) (at_ k : Nat) (lb : LineBounds) (cl : ClassedLine),
    b.toBuffer.wf = true →
    b.toBuffer.isGraphemeBoundary at_ = true →
    b.toBuffer.lineOf at_ = k →
    b.toBuffer.lineBounds[k]? = some lb →
    b.lines[k]? = some cl →
    let ws := cl.clusters.map (·.1)
    let cls := cl.clusters.map (·.2.wordClass)
    (cls = [] → b.wordAtWith p at_ = some ⟨at_, at_⟩) ∧
    (cls ≠ [] → ∃ h c, cls[h]? = some c ∧ ClickCluster ws cls.length lb.start at_ h) ∧
    ∀ h c, cls[h]? = some c → ClickCluster ws cls.length lb.start at_ h →
      ∃ s e,
        b.wordAtWith p at_ = some ⟨lb.start + widthBefore ws s, lb.start + widthBefore ws e⟩ ∧
        s ≤ h ∧ h < e ∧ e ≤ cls.length ∧
        (∀ j, s ≤ j → j < e → cls[j]? = some c) ∧
        (∀ j, s = j + 1 → cls[j]? ≠ some c) ∧
        cls[e]? ≠ some c

def LineAtIsContainingLine (p : UnitPolicy) : Prop :=
  ∀ (b : ClassedBuffer) (at_ : Nat),
    b.toBuffer.wf = true →
    b.toBuffer.isGraphemeBoundary at_ = true →
    ∃ lb,
      lb ∈ b.toBuffer.lineBounds ∧
      b.lineAtWith p at_ = some { start := lb.start, end_ := lb.end_ } ∧
      lb.start ≤ at_ ∧
      (at_ < lb.end_ ∨ at_ = b.toBuffer.len)

def UnitsTile (o t : ByteRange) : Prop :=
  o.start ≤ o.end_ ∧ t.start ≤ t.end_ ∧
  (t = o ∨ (t.end_ ≤ o.start ∧ t.start < o.start) ∨ (o.end_ ≤ t.start ∧ o.start < t.start))

def SpanCoversBothUnits (p : SpanPolicy) : Prop :=
  ∀ o t : ByteRange,
    UnitsTile o t →
    let s := spanningUnitsWith p o t
    min s.anchor s.head = min o.start t.start ∧
    max s.anchor s.head = max o.end_ t.end_ ∧
    s.kind = .exclusive

def SpanHeadFollowsTarget (p : SpanPolicy) : Prop :=
  ∀ o t : ByteRange,
    UnitsTile o t →
    let s := spanningUnitsWith p o t
    (t.start < o.start → s.anchor = o.end_ ∧ s.head = t.start) ∧
    (o.start ≤ t.start → s.anchor = o.start ∧ s.head = t.end_)

def VisualEntryAllowed (m : Mode) : Prop :=
  m = .normal ∨ m = .operatorPending ∨ ∃ k, m = .visual k

def EnterVisualFromAllowedModes (p : VisualEntryPolicy) : Prop :=
  ∀ (s : ModalState) (kind : VisualKind) (sel : Selection),
    s.confirmActive = false →
    VisualEntryAllowed s.mode →
    enterVisualWith p s kind sel =
      some ({ s with mode := .visual kind, pending := .empty },
            { anchor := sel.anchor, head := sel.head, kind := .visual kind })

def EnterVisualRefusesOtherModes (p : VisualEntryPolicy) : Prop :=
  ∀ (s : ModalState) (kind : VisualKind) (sel : Selection),
    (¬ VisualEntryAllowed s.mode ∨ s.confirmActive = true) →
    enterVisualWith p s kind sel = none

def LeaveVisualReturnsToNormal (p : VisualEntryPolicy) : Prop :=
  ∀ (s : ModalState) (k : VisualKind) (at_ : Nat),
    s.mode = .visual k →
    s.confirmActive = false →
    leaveVisualWith p s at_ =
      some ({ s with mode := .normal, pending := .empty }, Selection.caret at_)

def LeaveVisualRefusesOutsideVisual (p : VisualEntryPolicy) : Prop :=
  ∀ (s : ModalState) (at_ : Nat),
    ((∀ k, s.mode ≠ .visual k) ∨ s.confirmActive = true) →
    leaveVisualWith p s at_ = none

end AnthologyVim
