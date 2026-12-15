namespace AnthologyTaskLine

abbrev Bytes := List UInt8

def isUtf8 (text : Bytes) : Bool := text.toByteArray.validateUTF8

def bytes (s : String) : Bytes := s.toList.flatMap String.utf8EncodeChar

inductive Block where
  | prose
  | verbatim
  | heading
  | rule
  deriving Repr, DecidableEq

structure Line where
  text : Bytes
  block : Block := .prose
  quoteLen : Nat := 0
  quoteOuterLen : Nat := 0
  parentIndent : Option Bytes := none
  parsedItem : Bool := false
  convertsToItem : Bool := true
  deriving Repr, DecidableEq

def Line.quote (l : Line) : Bytes := l.text.take l.quoteLen

def Line.content (l : Line) : Bytes := l.text.drop l.quoteLen

inductive Kind where
  | task
  | bullet
  deriving Repr, DecidableEq

inductive Shape where
  | blank (ws : Bytes)
  | numbered (indent rest : Bytes)
  | plain (indent body : Bytes)
  | bullet (indent : Bytes) (marker : UInt8) (sep body : Bytes)
  | task (indent : Bytes) (marker : UInt8) (sep box gap body : Bytes)
  deriving Repr, DecidableEq

def space : UInt8 := 32
def tab : UInt8 := 9
def dash : UInt8 := 45
def openBox : Bytes := [91, 32, 93]

def isWs (b : UInt8) : Bool := b == space || b == tab

def isMarker (b : UInt8) : Bool := b == 45 || b == 42 || b == 43

def isDigit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

def isBox (bs : Bytes) : Bool :=
  bs == [91, 32, 93] || bs == [91, 120, 93] || bs == [91, 88, 93] || bs == [91, 45, 93]

def atBreak : Bytes → Bool
  | [] => true
  | b :: _ => isWs b

def isNumberedRest (rest : Bytes) : Bool :=
  let digits := rest.takeWhile isDigit
  match rest.dropWhile isDigit with
  | d :: tail => 1 ≤ digits.length && digits.length ≤ 9 && (d == 46 || d == 41) && atBreak tail
  | [] => false

def classifyRest (indent : Bytes) : Bytes → Shape
  | [] => .blank indent
  | m :: afterMarker =>
    if isMarker m && atBreak afterMarker then
      let sep := afterMarker.takeWhile isWs
      let afterSep := afterMarker.dropWhile isWs
      let box := afterSep.take 3
      let afterBox := afterSep.drop 3
      if isBox box && atBreak afterBox then
        .task indent m sep box (afterBox.takeWhile isWs) (afterBox.dropWhile isWs)
      else
        .bullet indent m sep afterSep
    else if isNumberedRest (m :: afterMarker) then
      .numbered indent (m :: afterMarker)
    else
      .plain indent (m :: afterMarker)

def classify (text : Bytes) : Shape :=
  classifyRest (text.takeWhile isWs) (text.dropWhile isWs)

def Shape.kind? : Shape → Option Kind
  | .task .. => some .task
  | .bullet .. => some .bullet
  | _ => none

def Shape.indent : Shape → Bytes
  | .blank ws => ws
  | .numbered i _ => i
  | .plain i _ => i
  | .bullet i _ _ _ => i
  | .task i _ _ _ _ _ => i

def Shape.body : Shape → Bytes
  | .blank _ => []
  | .numbered _ r => r
  | .plain _ b => b
  | .bullet _ _ _ b => b
  | .task _ _ _ _ _ b => b

def Shape.marker? : Shape → Option UInt8
  | .bullet _ m _ _ => some m
  | .task _ m _ _ _ _ => some m
  | _ => none

def Shape.sep? : Shape → Option Bytes
  | .bullet _ _ s _ => some s
  | .task _ _ s _ _ _ => some s
  | _ => none

def Shape.gap? : Shape → Option Bytes
  | .task _ _ _ _ g _ => some g
  | _ => none

def Shape.box? : Shape → Option Bytes
  | .task _ _ _ box _ _ => some box
  | _ => none

def Shape.isBlank : Shape → Bool
  | .blank _ => true
  | _ => false

def Shape.isEligible : Shape → Bool
  | .plain .. | .bullet .. | .task .. => true
  | _ => false

def lacks (k : Kind) (s : Shape) : Bool := s.kind? != some k

def unparsedMarker (l : Line) : Bool := (classify l.content).kind?.isSome && !l.parsedItem

def quoteWellFormed (l : Line) : Bool :=
  !l.text.contains 13 && l.quoteLen ≤ l.text.length &&
  (if l.quoteLen = 0 then l.quoteOuterLen == 0 else l.quoteOuterLen < l.quoteLen)

def startsWithBox (body : Bytes) : Bool :=
  isBox (body.take 3) && atBreak (body.drop 3)

structure Policy where
  respectCode : Bool := true
  respectBlocks : Bool := true
  keepQuote : Bool := true
  skipNumbered : Bool := true
  skipBlank : Bool := true
  stripToPlain : Bool := true
  keepIndent : Bool := true
  keepMarker : Bool := true
  singleSpace : Bool := true
  alignSelection : Bool := true
  extraLines : Nat := 0
  noUndoOnNoop : Bool := true
  continueOpenBox : Bool := true
  continueKeepsIndent : Bool := true
  dropMovedSpaces : Bool := true
  plainBeforeText : Bool := true
  exitOnMarkerOnly : Bool := true
  outdentNested : Bool := true
  outdentToParent : Bool := true
  continueRespectsBlock : Bool := true
  splitAtCaret : Bool := true
  exitQuoteLine : Bool := true
  quoteOneLevel : Bool := true
  continueQuote : Bool := true
  quoteKeepsNested : Bool := true
  quotedBlocksKeepQuote : Bool := true
  caretFollowsText : Bool := true
  quoteCaretToText : Bool := true
  indentCaretToText : Bool := true
  prefixCaretPlain : Bool := true
  quoteAboveText : Bool := true
  blankAboveProseOnly : Bool := true
  gapAfterBox : Bool := true
  beforeTextStrict : Bool := true
  emptyBeforeQuote : Bool := true
  parserGatesToggle : Bool := true
  parserGatesContinue : Bool := true
  parserGatesConversion : Bool := true
  guardKeepsProse : Bool := true
  parserGatesQuotedContinue : Bool := true
  unparsedKeepsQuote : Bool := true
  parentByColumn : Bool := true
  tabStop : Nat := 4
  tabsFromLineStart : Bool := true
  sequential : Bool := true
  topDown : Bool := true
  quoteSpacesAbove : Bool := true
  stripParallel : Bool := true
  caretOnTurn : Bool := true
  guardKeepsQuote : Bool := true
  deriving Repr, DecidableEq

def Policy.correct : Policy := {}

def columnsFrom (p : Policy) (col : Nat) : Bytes → Nat
  | [] => col
  | b :: rest => columnsFrom p (if b == tab then col + (p.tabStop - col % p.tabStop) else col + 1) rest

def parentLeft (p : Policy) (l : Line) (parent : Bytes) : Bool :=
  let indent := (classify l.content).indent
  if p.parentByColumn then
    let q := if p.tabsFromLineStart then columnsFrom p 0 l.quote else 0
    columnsFrom p q parent < columnsFrom p q indent
  else parent.length < indent.length

def wellFormedWith (p : Policy) (l : Line) : Bool :=
  quoteWellFormed l &&
  match l.parentIndent with
  | none => true
  | some parent => parentLeft p l parent

def wellFormed (l : Line) : Bool := wellFormedWith .correct l

def quoteWith (p : Policy) (l : Line) : Bytes := if p.keepQuote then l.quote else []

def contentWith (p : Policy) (l : Line) : Bytes := if p.keepQuote then l.content else l.text

def effectiveShape (p : Policy) (l : Line) : Option Shape :=
  if p.respectCode && l.block == .verbatim then none
  else if p.respectBlocks && (l.block == .heading || l.block == .rule) then none
  else if p.parserGatesToggle && unparsedMarker l then none
  else
    match classify (contentWith p l) with
    | .blank ws => if p.skipBlank then none else some (.plain ws [])
    | .numbered i r => if p.skipNumbered then none else some (.plain i r)
    | s => some s

def keptIndent (p : Policy) (i : Bytes) : Bytes := if p.keepIndent then i else []

def keptMarker (p : Policy) (m : UInt8) : UInt8 := if p.keepMarker then m else dash

def keptSep (p : Policy) (sep : Bytes) : Bytes :=
  if p.singleSpace || sep.isEmpty then [space] else sep

def boxGap (p : Policy) (b : Bytes) : Bytes :=
  if p.gapAfterBox || !b.isEmpty then [space] else []

def setKindWith (p : Policy) (k : Kind) (text : Bytes) : Shape → Bytes
  | .plain i b =>
    match k with
    | .task => keptIndent p i ++ [dash, space] ++ openBox ++ boxGap p b ++ b
    | .bullet => keptIndent p i ++ [dash, space] ++ b
  | .bullet i m sep b =>
    match k with
    | .task => keptIndent p i ++ [keptMarker p m] ++ keptSep p sep ++ openBox ++ boxGap p b ++ b
    | .bullet => text
  | .task i m sep _ _ b =>
    match k with
    | .task => text
    | .bullet => keptIndent p i ++ [keptMarker p m] ++ keptSep p sep ++ b
  | _ => text

def stripWith (p : Policy) (text : Bytes) : Shape → Bytes
  | .bullet i _ _ b => keptIndent p i ++ b
  | .task i m sep _ _ b =>
    if p.stripToPlain then keptIndent p i ++ b else keptIndent p i ++ [keptMarker p m] ++ sep ++ b
  | _ => text

abbrev Parser := List Bytes → Nat → Line

def lineAt (P : Parser) (doc : List Bytes) (i : Nat) : Line := { P doc i with text := doc.getD i [] }

def staticParser (lines : List Line) : Parser := fun doc i =>
  let l := lines.getD i { text := [] }
  if doc.getD i [] == l.text then l else { l with parsedItem := l.convertsToItem }

def keepsReading (before after : Line) : Bool :=
  after.block == .prose && after.quoteLen == before.quoteLen

def accepts (p : Policy) (before after : Line) : Bool :=
  !p.parserGatesConversion || (after.parsedItem && (!p.guardKeepsProse ||
    (after.block == .prose && (!p.guardKeepsQuote || after.quoteLen == before.quoteLen))))

def inSpan (p : Policy) (lo hi i : Nat) : Bool := lo ≤ i && i ≤ hi + p.extraLines

def convertAt (p : Policy) (P : Parser) (k : Kind) (doc : List Bytes) (i : Nat) : Option Bytes :=
  let l := lineAt P doc i
  match effectiveShape p l with
  | some s =>
    if lacks k s then
      let c := quoteWith p l ++ setKindWith p k (contentWith p l) s
      if accepts p l (lineAt P (doc.set i c) i) then some c else none
    else none
  | none => none

def stripAt (p : Policy) (P : Parser) (k : Kind) (doc : List Bytes) (i : Nat) : Bytes :=
  let l := lineAt P doc i
  match effectiveShape p l with
  | some s => if lacks k s then l.text else quoteWith p l ++ stripWith p (contentWith p l) s
  | none => l.text

def hasKindAt (P : Parser) (k : Kind) (doc : List Bytes) (i : Nat) : Bool :=
  match effectiveShape .correct (lineAt P doc i) with
  | some s => !lacks k s
  | none => false

def eligibleAt (P : Parser) (k : Kind) (doc : List Bytes) (i : Nat) : Bool :=
  (convertAt .correct P k doc i).isSome || hasKindAt P k doc i

def spannedLacking (p : Policy) (P : Parser) (k : Kind) (lo hi : Nat) (doc : List Bytes) : Bool :=
  (List.range doc.length).any fun i => inSpan p lo hi i && (convertAt p P k doc i).isSome

def setStep (p : Policy) (P : Parser) (k : Kind) (lo hi : Nat) (doc W : List Bytes) (i : Nat) :
    List Bytes :=
  if inSpan p lo hi i then
    match convertAt p P k (if p.sequential then W else doc) i with
    | some c => W.set i c
    | none => W
  else W

def setLines (p : Policy) (P : Parser) (k : Kind) (lo hi : Nat) (doc : List Bytes) : List Bytes :=
  let order := if p.topDown then List.range doc.length else (List.range doc.length).reverse
  order.foldl (setStep p P k lo hi doc) doc

def toggleLineAt (p : Policy) (P : Parser) (k : Kind) (doc : List Bytes) (i : Nat) : Bytes :=
  (convertAt p P k doc i).getD (stripAt p P k doc i)

structure ToggleResult where
  texts : List Bytes
  undoSteps : Nat
  caret : Nat × Nat
  deriving Repr, DecidableEq

def caretAfter (p : Policy) (l : Line) (t : Bytes) (col : Nat) : Nat :=
  if !p.caretFollowsText || t == l.text then col
  else
    let body := (classify l.content).body.length
    let oldStart := l.text.length - body
    let newStart := t.length - body
    if oldStart ≤ col then col - oldStart + newStart
    else if !p.quoteCaretToText && col < l.quoteLen then col
    else if !p.indentCaretToText && col < l.quoteLen + (classify l.content).indent.length then col
    else newStart

def toggleWith (p : Policy) (P : Parser) (k : Kind) (doc : List Bytes) (lo hi : Nat)
    (caret : Nat × Nat := (0, 0)) : ToggleResult :=
  let setAll := spannedLacking p P k lo hi doc
  let texts :=
    if !p.alignSelection then
      doc.mapIdx fun i t => if inSpan p lo hi i then toggleLineAt p P k doc i else t
    else if setAll then setLines p P k lo hi doc
    else if !p.stripParallel then
      (List.range doc.length).foldl
        (fun W i => if inSpan p lo hi i then W.set i (stripAt p P k W i) else W) doc
    else doc.mapIdx fun i t => if inSpan p lo hi i then stripAt p P k doc i else t
  let judged := if p.caretOnTurn && p.alignSelection && setAll && p.sequential then
    texts.take caret.1 ++ doc.drop caret.1 else doc
  let col := match doc[caret.1]?, texts[caret.1]? with
    | some _, some t => caretAfter p (lineAt P judged caret.1) t caret.2
    | _, _ => caret.2
  { texts := texts
    undoSteps := if p.noUndoOnNoop && texts == doc then 0 else 1
    caret := (caret.1, col) }

def toggle (P : Parser) (k : Kind) (doc : List Bytes) (lo hi : Nat) (caret : Nat × Nat := (0, 0)) :
    ToggleResult :=
  toggleWith .correct P k doc lo hi caret

def toggleLinesWith (p : Policy) (k : Kind) (lines : List Line) (lo hi : Nat)
    (caret : Nat × Nat := (0, 0)) : ToggleResult :=
  toggleWith p (staticParser lines) k (lines.map Line.text) lo hi caret

def toggleLines (k : Kind) (lines : List Line) (lo hi : Nat) (caret : Nat × Nat := (0, 0)) :
    ToggleResult :=
  toggleLinesWith .correct k lines lo hi caret

def withTexts (lines : List Line) (texts : List Bytes) : List Line :=
  (lines.zip texts).map fun (l, t) => { l with text := t }

def stripped (s : Shape) : Bytes := s.indent ++ s.body

structure ReturnResult where
  lines : List Bytes
  caretLine : Nat
  caretCol : Nat
  deriving Repr, DecidableEq

def taskPrefix (i : Bytes) (m : UInt8) : Bytes := i ++ [m, space] ++ openBox ++ [space]

def bulletPrefix (i : Bytes) (m : UInt8) : Bytes := i ++ [m, space]

def bodyStart (l : Line) (s : Shape) : Nat := l.text.length - s.body.length

def quoteMark : UInt8 := 62

def beforeQuote (l : Line) (caret : Nat) : Bool := !(l.text.take caret).contains quoteMark

def endMarkerOnly (p : Policy) (l : Line) (i : Bytes) : ReturnResult :=
  let exit : ReturnResult := { lines := [l.quote], caretLine := 0, caretCol := l.quote.length }
  match l.parentIndent with
  | none => exit
  | some parent =>
    if p.outdentNested then
      let indent := if p.outdentToParent then parent else i.drop 2
      let line := l.quote ++ indent ++ l.content.drop i.length
      { lines := [line], caretLine := 0, caretCol := line.length }
    else exit

def continueWith (p : Policy) (l : Line) (caret : Nat) : ReturnResult :=
  let cut := if p.splitAtCaret then caret else caret + 1
  let before := l.text.take cut
  let after := l.text.drop cut
  let moved := if p.dropMovedSpaces then after.dropWhile isWs else after
  let plainSplit : ReturnResult := { lines := [before, after], caretLine := 1, caretCol := 0 }
  let ind (i : Bytes) : Bytes := if p.continueKeepsIndent then i else []
  let listLine (s : Shape) (i pre : Bytes) : ReturnResult :=
    if p.plainBeforeText &&
        (if p.beforeTextStrict then caret < bodyStart l s else caret ≤ bodyStart l s) then
      { lines := [l.quote, l.text], caretLine := 1, caretCol := caret }
    else if p.exitOnMarkerOnly && s.body.isEmpty then endMarkerOnly p l i
    else
      let full := l.quote ++ pre
      { lines := [before, full ++ moved], caretLine := 1, caretCol := full.length }
  if p.prefixCaretPlain && caret < l.quoteLen then
    let blankProse :=
      (!p.blankAboveProseOnly || l.block == .prose) && (classify l.content).isBlank
    let outside := p.emptyBeforeQuote && beforeQuote l caret
    let above := if p.quoteAboveText && !blankProse && !outside then l.quote else []
    { lines := [above, l.text], caretLine := 1, caretCol := caret }
  else if p.continueRespectsBlock && l.block != .prose then
    if p.quotedBlocksKeepQuote && 0 < l.quoteLen then
      { lines := [before, l.quote ++ after], caretLine := 1, caretCol := l.quote.length }
    else plainSplit
  else if 0 < l.quoteLen && (classify l.content).isBlank then
    if p.exitQuoteLine then
      let outer := if p.quoteOneLevel then l.text.take l.quoteOuterLen else []
      { lines := [outer], caretLine := 0, caretCol := outer.length }
    else { lines := [l.text, l.quote], caretLine := 1, caretCol := l.quote.length }
  else
    let listed := !p.parserGatesContinue || l.parsedItem ||
      (!p.parserGatesQuotedContinue && 0 < l.quoteLen)
    let textLine (s : Shape) : ReturnResult :=
      if p.continueQuote && 0 < l.quoteLen && !s.isBlank then
        if caret < l.quoteLen ||
            (p.quoteSpacesAbove && ((l.text.take caret).drop l.quoteLen).all isWs) then
          { lines := [l.quote, l.text], caretLine := 1, caretCol := caret }
        else
          let q := if p.quoteKeepsNested then l.quote else l.text.take l.quoteOuterLen
          { lines := [before, q ++ moved], caretLine := 1, caretCol := q.length }
      else plainSplit
    let unlisted (s : Shape) : ReturnResult := if p.unparsedKeepsQuote then textLine s else plainSplit
    match classify l.content with
    | s@(.task i m _ box _ _) =>
      if listed then
        listLine s i (ind i ++ [m, space] ++ (if p.continueOpenBox then openBox else box) ++ [space])
      else unlisted s
    | s@(.bullet i m _ _) => if listed then listLine s i (ind i ++ [m, space]) else unlisted s
    | s => textLine s

def continueLine (l : Line) (caret : Nat) : ReturnResult :=
  continueWith .correct l caret

end AnthologyTaskLine
