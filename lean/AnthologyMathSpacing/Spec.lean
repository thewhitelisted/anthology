import AnthologyMathSpacing.Model

namespace AnthologyMathSpacing

inductive Cell where
  | always (space : Nat)
  | notInScript (space : Nat)
  | impossible
  deriving Repr, DecidableEq

def Cls.index : Cls → Nat
  | .ord => 0
  | .op => 1
  | .bin => 2
  | .rel => 3
  | .opening => 4
  | .closing => 5
  | .punct => 6
  | .inner => 7

def bookRow : Cls → List Cell
  | .ord => [.always 0, .always 1, .notInScript 2, .notInScript 3, .always 0, .always 0, .always 0, .notInScript 1]
  | .op => [.always 1, .always 1, .impossible, .notInScript 3, .always 0, .always 0, .always 0, .notInScript 1]
  | .bin => [.notInScript 2, .notInScript 2, .impossible, .impossible, .notInScript 2, .impossible, .impossible, .notInScript 2]
  | .rel => [.notInScript 3, .notInScript 3, .impossible, .always 0, .notInScript 3, .always 0, .always 0, .notInScript 3]
  | .opening => [.always 0, .always 0, .impossible, .always 0, .always 0, .always 0, .always 0, .always 0]
  | .closing => [.always 0, .always 1, .notInScript 2, .notInScript 3, .always 0, .always 0, .always 0, .notInScript 1]
  | .punct => [.notInScript 1, .notInScript 1, .impossible, .notInScript 1, .notInScript 1, .notInScript 1, .notInScript 1, .notInScript 1]
  | .inner => [.notInScript 1, .always 1, .notInScript 2, .notInScript 3, .notInScript 1, .always 0, .notInScript 1, .notInScript 1]

def bookCell (left right : Cls) : Cell := (bookRow left).getD right.index .impossible

def spaceMu (space : Nat) : Nat := [0, 3, 4, 5].getD space 0

def Cell.mu : Cell → Style → Nat
  | .always n, _ => spaceMu n
  | .notInScript n, s => if s.size = .script ∨ s.size = .scriptScript then 0 else spaceMu n
  | .impossible, _ => 0

def programTable : List Char :=
  "0234000122*4000133**3**344*0400400*000000234000111*1111112341011".toList

def programMu (left right : Cls) (s : Style) : Nat :=
  let aboveScript := s.size = .display ∨ s.size = .text
  match programTable.getD (left.index * 8 + right.index) '*' with
  | '1' => if aboveScript then 3 else 0
  | '2' => 3
  | '3' => if aboveScript then 4 else 0
  | '4' => if aboveScript then 5 else 0
  | _ => 0

def SpacingMatchesBook (p : Policy) : Prop :=
  ∀ l r s, spacing p l r s = (bookCell l r).mu s

def SpacingMatchesProgram (p : Policy) : Prop :=
  ∀ l r s, spacing p l r s = programMu l r s

def SpacingRange (p : Policy) : Prop := ∀ l r s, spacing p l r s ∈ [0, 3, 4, 5]

def keptInScript : List (Cls × Cls) :=
  [(.ord, .op), (.op, .ord), (.op, .op), (.closing, .op), (.inner, .op)]

def ScriptKeepsOnlyOperatorSpaces (p : Policy) : Prop :=
  ∀ l r size cramped, size = .script ∨ size = .scriptScript →
    spacing p l r { size, cramped } = if (l, r) ∈ keptInScript then 3 else 0

def ordAfter : Option Cls → Bool
  | none | some .bin | some .op | some .rel | some .opening | some .punct => true
  | _ => false

def ordBefore : Option Cls → Bool
  | none | some .rel | some .closing | some .punct => true
  | _ => false

def DemotionRule (p : Policy) : Prop :=
  ∀ cs i, (demote p cs)[i]? = cs[i]?.map fun c =>
    if c = .bin ∧
        (ordAfter (if i = 0 then none else (demote p cs)[i - 1]?) || ordBefore cs[i + 1]?) then .ord
    else c

def texStep : List Cls → Cls → List Cls
  | done, .bin => (if ordAfter done.head? then .ord else .bin) :: done
  | .bin :: done, c => if ordBefore (some c) then c :: .ord :: done else c :: .bin :: done
  | done, c => c :: done

def texFinish : List Cls → List Cls
  | .bin :: done => .ord :: done
  | done => done

def texDemote (cs : List Cls) : List Cls := (texFinish (cs.foldl texStep [])).reverse

def DemotionFollowsTex (p : Policy) : Prop := ∀ cs, demote p cs = texDemote cs

def DemotionIdempotent (p : Policy) : Prop := ∀ cs, demote p (demote p cs) = demote p cs

def NoImpossiblePair (p : Policy) : Prop :=
  ∀ cs i l r, (demote p cs)[i]? = some l → (demote p cs)[i + 1]? = some r →
    bookCell l r ≠ .impossible

def D : Style := ⟨.display, false⟩
def D' : Style := ⟨.display, true⟩
def T : Style := ⟨.text, false⟩
def T' : Style := ⟨.text, true⟩
def S : Style := ⟨.script, false⟩
def S' : Style := ⟨.script, true⟩
def SS : Style := ⟨.scriptScript, false⟩
def SS' : Style := ⟨.scriptScript, true⟩

def styles : List Style := [D, D', T, T', S, S', SS, SS']

def bookStyles : Part → List Style
  | .sup => [S, S', S, S', SS, SS', SS, SS']
  | .sub => [S', S', S', S', SS', SS', SS', SS']
  | .num => [T, T', S, S', SS, SS', SS, SS']
  | .den => [T', T', S', S', SS', SS', SS', SS']
  | .radical => [D', D', T', T', S', S', SS', SS']
  | .accent => [D', D', T', T', S', S', SS', SS']
  | .underline => [D, D', T, T', S, S', SS, SS']
  | .rootIndex => [SS, SS, SS, SS, SS, SS, SS, SS]

def StylesMatchBook (p : Policy) : Prop := ∀ part, styles.map (child p part) = bookStyles part

def Size.depth : Size → Nat
  | .display => 0
  | .text => 1
  | .script => 2
  | .scriptScript => 3

def shrinks : Part → Bool
  | .sup | .sub | .num | .den | .rootIndex => true
  | .radical | .accent | .underline => false

def cramps : Part → Bool
  | .sub | .den | .radical | .accent => true
  | .sup | .num | .underline | .rootIndex => false

def StylesNeverGrow (p : Policy) : Prop :=
  ∀ parts s, s.size.depth ≤ (descend p parts s).size.depth

def StylesSettle (p : Policy) : Prop :=
  ∀ parts s, 3 ≤ parts.countP shrinks ∨ .rootIndex ∈ parts →
    (descend p parts s).size = .scriptScript

def CrampedStays (p : Policy) : Prop :=
  ∀ parts s, .rootIndex ∉ parts →
    (descend p parts s).cramped = (s.cramped || parts.any cramps)

def RootIndexStartsAfresh (p : Policy) : Prop :=
  ∀ outer inner s, descend p (outer ++ .rootIndex :: inner) s = descend p inner SS

def styleAfter (s : Style) (items : List Item) : Style :=
  items.foldl (fun t i => match i with
    | .style size => { size, cramped := false }
    | _ => t) s

def atomWidth : Item → Int
  | .atom _ w => w
  | _ => 0

def atomWidths (items : List Item) : Int := (items.map atomWidth).sum

def explicitAt (m : Metrics) (s : Style) : Option Item → Int
  | some (.mu n) => n * m.mu s.size
  | some (.kern n) => n
  | _ => 0

def explicitWidth (m : Metrics) (s : Style) (items : List Item) : Int :=
  ((List.range items.length).map fun i => explicitAt m (styleAfter s (items.take i)) items[i]?).sum

def gapWidths (m : Metrics) (placed : List Placed) : Int :=
  (placed.map fun a => (a.gap : Int) * m.mu a.style.size).sum

def RowClassesResolved (p : Policy) : Prop :=
  ∀ m s items, (row p m s items).placed.map Placed.cls = texDemote (classes items)

def GapsFollowBook (p : Policy) : Prop :=
  ∀ m s items i l r, (row p m s items).placed[i]? = some l →
    (row p m s items).placed[i + 1]? = some r → r.gap = (bookCell l.cls r.cls).mu r.style

def AtomsPlaced (p : Policy) : Prop :=
  ∀ m s pre c w post,
    let placed := (row p m s (pre ++ .atom c w :: post)).placed
    let n := (classes pre).length
    ∃ a, placed[n]? = some a ∧ a.style = styleAfter s pre ∧ a.width = w ∧
      a.x = atomWidths pre + explicitWidth m s pre + gapWidths m (placed.take (n + 1))

def WidthIsSum (p : Policy) : Prop :=
  ∀ m s items, (row p m s items).width =
    atomWidths items + explicitWidth m s items + gapWidths m (row p m s items).placed

def NoOuterSpace (p : Policy) : Prop :=
  (∀ m s items a, (row p m s items).placed.head? = some a → a.gap = 0) ∧
  (∀ m s c w rest, ∃ a, (row p m s (.atom c w :: rest)).placed.head? = some a ∧ a.x = 0) ∧
  ∀ m s pre c w, ∃ a, (row p m s (pre ++ [.atom c w])).placed.getLast? = some a ∧
    (row p m s (pre ++ [.atom c w])).width = a.x + w

abbrev RowFunction := Metrics → Style → List Item → Row

structure DeterminesRow (f : RowFunction) : Prop where
  classes : ∀ m s items, (f m s items).placed.map Placed.cls = texDemote (classes items)
  gaps : ∀ m s items i l r, (f m s items).placed[i]? = some l →
    (f m s items).placed[i + 1]? = some r → r.gap = (bookCell l.cls r.cls).mu r.style
  first : ∀ m s items a, (f m s items).placed.head? = some a → a.gap = 0
  atoms : ∀ m s pre c w post,
    let placed := (f m s (pre ++ .atom c w :: post)).placed
    let n := (AnthologyMathSpacing.classes pre).length
    ∃ a, placed[n]? = some a ∧ a.style = styleAfter s pre ∧ a.width = w ∧
      a.x = atomWidths pre + explicitWidth m s pre + gapWidths m (placed.take (n + 1))
  width : ∀ m s items, (f m s items).width =
    atomWidths items + explicitWidth m s items + gapWidths m (f m s items).placed

def ExplicitSpaceIsTransparent (p : Policy) : Prop :=
  ∀ m s items,
    (row p m s items).placed.map (fun a => (a.cls, a.style, a.gap)) =
      (row p m s (items.filter fun i => !i.isSpace)).placed.map fun a => (a.cls, a.style, a.gap)

def sample : Metrics := { textMu := 10, scriptMu := 7, scriptScriptMu := 5 }

def unit (c : Cls) : Item := .atom c 100

def gapsOf (p : Policy) (s : Style) (items : List Item) : List Nat :=
  (row p sample s items).placed.map Placed.gap

def gapsOfClasses (p : Policy) (s : Style) (cs : List Cls) : List Nat := gapsOf p s (cs.map unit)

def DocumentedExamples (p : Policy) : Prop :=
  gapsOfClasses p T [.ord, .bin, .ord] = [0, 4, 4] ∧
  gapsOfClasses p T [.ord, .rel, .ord] = [0, 5, 5] ∧
  gapsOfClasses p T [.bin, .ord] = [0, 0] ∧
  gapsOfClasses p T [.ord, .rel, .bin, .ord] = [0, 5, 5, 0] ∧
  gapsOfClasses p T [.ord, .bin, .bin, .ord] = [0, 4, 4, 0] ∧
  gapsOfClasses p T [.bin, .bin, .bin, .ord] = [0, 4, 4, 0] ∧
  gapsOfClasses p T [.ord, .opening, .bin, .ord, .punct, .ord, .closing] = [0, 0, 0, 0, 0, 3, 0] ∧
  gapsOfClasses p T [.ord, .rel, .rel, .ord] = [0, 5, 0, 5] ∧
  gapsOfClasses p D [.op, .ord, .bin, .op, .opening, .ord, .closing] = [0, 3, 4, 4, 0, 0, 0] ∧
  gapsOfClasses p (child p .sup T) [.ord, .bin, .op, .ord] = [0, 0, 0, 3] ∧
  gapsOfClasses p (child p .num D) [.ord, .bin, .ord] = [0, 4, 4] ∧
  gapsOf p T [unit .ord, .mu 3, unit .bin, unit .ord] = [0, 4, 4] ∧
  gapsOf p T [.style .display, unit .op, unit .ord] = [0, 3] ∧
  gapsOf p T [unit .ord, .style .script, unit .rel, .style .text, unit .ord] = [0, 0, 5] ∧
  (row p sample T [unit .ord, .mu (-3), unit .rel, .style .script, .mu 4, .kern 9, unit .ord]).width =
    357 ∧
  row p sample T [] = { placed := [], width := 0 }

end AnthologyMathSpacing
