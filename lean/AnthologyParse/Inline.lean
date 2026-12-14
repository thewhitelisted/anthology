import AnthologyParse.Document
import AnthologyParse.InlineUnicode

namespace AnthologyParse.Inline

inductive DelimChar where
  | star
  | underscore
  | tilde
  deriving DecidableEq, Repr

inductive InlineKind where
  | code
  | math
  | link
  | autolink
  | emailAutolink
  | html
  | tag
  | taskToken
  | priority
  | emphasis
  | strong
  deriving DecidableEq, Repr

structure InlineSpan where
  kind : InlineKind
  span : Span
  content : Span
  marker : Option DelimChar := none
  deriving DecidableEq, Repr

inductive TagTrailing where
  | closesOpen
  | keep
  | drop
  | anyOpener
  | counting
  deriving DecidableEq, Repr

structure EmphasisPolicy where
  enforceIntrawordUnderscore : Bool := true
  enforceRuleOfThree : Bool := true
  preferStrong : Bool := true
  checkFlanking : Bool := true
  respectEscapes : Bool := true
  respectAtomicPrecedence : Bool := true
  scopeLinkLabels : Bool := true
  allowStrikethrough : Bool := false
  sortOutput : Bool := true
  dropInnerDelims : Bool := true
  nonEmptyOnly : Bool := true
  exactCloseStop : Bool := true
  keepEmphasis : Bool := true
  afterAtRunEnd : Bool := true
  findChecksRuleOfThree : Bool := true
  nearestOpener : Bool := true
  ruleOfThreeOverBlocks : Bool := false
  escapeByPrevChar : Bool := false
  resumeAtDestEnd : Bool := true
  tagTrailing : TagTrailing := .closesOpen
  boundarySkipsDelims : Bool := true
  emailAutolinks : Bool := true
  unicodeDestSpace : Bool := false
  deriving DecidableEq, Repr

def EmphasisPolicy.correct : EmphasisPolicy := {}

def DelimChar.toChar : DelimChar → Char
  | .star => '*'
  | .underscore => '_'
  | .tilde => '~'

def inRanges : List (Nat × Nat) → Nat → Bool
  | [], _ => false
  | (lo, hi) :: rs, n => if n < lo then false else if n ≤ hi then true else inRanges rs n

def isInlineWhitespace (c : Char) : Bool :=
  let n := c.toNat
  n == 9 || n == 10 || n == 12 || n == 13 || n == 32 ||
  (128 ≤ n && inRanges spaceRanges n)

def isSpaceTabOrEol (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

def isAsciiPunct (c : Char) : Bool :=
  let n := c.toNat
  (33 ≤ n && n ≤ 47) || (58 ≤ n && n ≤ 64) ||
  (91 ≤ n && n ≤ 96) || (123 ≤ n && n ≤ 126)

def isInlinePunct (c : Char) : Bool :=
  let n := c.toNat
  isAsciiPunct c || (128 ≤ n && inRanges punctRanges n)

def isAsciiAlpha (c : Char) : Bool :=
  let n := c.toNat
  (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122)

def isAsciiDigit (c : Char) : Bool :=
  let n := c.toNat
  48 ≤ n && n ≤ 57

def isAsciiAlnum (c : Char) : Bool :=
  isAsciiAlpha c || isAsciiDigit c

def isAsciiLower (c : Char) : Bool :=
  let n := c.toNat
  97 ≤ n && n ≤ 122

def isAsciiControl (c : Char) : Bool :=
  let n := c.toNat
  n < 32 || n == 127

def isLetter (c : Char) : Bool :=
  isAsciiAlpha c || (128 ≤ c.toNat && inRanges letterRanges c.toNat)

def isTagChar (c : Char) : Bool :=
  c == '_' || c == '-' || c == '/' || isAsciiAlnum c ||
  (128 ≤ c.toNat && (inRanges letterRanges c.toNat || inRanges markDigitRanges c.toNat))

def optWhitespace : Option Char → Bool
  | none => true
  | some c => isInlineWhitespace c

def optPunct : Option Char → Bool
  | none => false
  | some c => isInlinePunct c

def leftFlanking (before after : Option Char) : Bool :=
  !optWhitespace after && (!optPunct after || optWhitespace before || optPunct before)

def rightFlanking (before after : Option Char) : Bool :=
  !optWhitespace before && (!optPunct before || optWhitespace after || optPunct after)

def canOpenWith (p : EmphasisPolicy) (ch : DelimChar) (before after : Option Char) : Bool :=
  if !p.checkFlanking then true
  else
    let lf := leftFlanking before after
    let rf := rightFlanking before after
    match ch with
    | .star => lf
    | .underscore =>
      if p.enforceIntrawordUnderscore then lf && (!rf || optPunct before)
      else lf
    | .tilde => lf

def canCloseWith (p : EmphasisPolicy) (ch : DelimChar) (before after : Option Char) : Bool :=
  if !p.checkFlanking then true
  else
    let lf := leftFlanking before after
    let rf := rightFlanking before after
    match ch with
    | .star => rf
    | .underscore =>
      if p.enforceIntrawordUnderscore then rf && (!lf || optPunct after)
      else rf
    | .tilde => rf

structure DelimRun where
  ch : DelimChar
  start : Nat
  len : Nat
  origLen : Nat
  canOpen : Bool
  canClose : Bool
  tail : Bool := false
  deriving DecidableEq, Repr

def ruleOfThreeAllowsWith (p : EmphasisPolicy) (opener closer : DelimRun) : Bool :=
  if !p.enforceRuleOfThree then true
  else if p.ruleOfThreeOverBlocks &&
      ((opener.canOpen && opener.canClose) || (closer.canOpen && closer.canClose)) then false
  else if opener.canClose || closer.canOpen then
    (opener.origLen + closer.origLen) % 3 != 0 ||
    (opener.origLen % 3 == 0 && closer.origLen % 3 == 0)
  else true

def openerMatches (p : EmphasisPolicy) (d closer : DelimRun) : Bool :=
  d.canOpen && !d.tail && d.ch == closer.ch && d.len > 0 &&
    (!p.findChecksRuleOfThree || ruleOfThreeAllowsWith p d closer)

def findNearestOpenerIdx (p : EmphasisPolicy) (stack : List DelimRun) (closer : DelimRun) :
    Nat → Option Nat
  | 0 => none
  | k + 1 =>
    match stack[k]? with
    | some d =>
      if openerMatches p d closer then some k
      else findNearestOpenerIdx p stack closer k
    | none => findNearestOpenerIdx p stack closer k

def findLowestOpenerIdx (p : EmphasisPolicy) (stack : List DelimRun) (closer : DelimRun)
    (k : Nat) : Option Nat :=
  (List.range k).find? (fun j =>
    match stack[j]? with
    | some d => openerMatches p d closer
    | none => false)

def findOpenerIdx (p : EmphasisPolicy) (stack : List DelimRun) (closer : DelimRun) (k : Nat) :
    Option Nat :=
  if p.nearestOpener then findNearestOpenerIdx p stack closer k
  else findLowestOpenerIdx p stack closer k

def totalDelimChars : List DelimRun → Nat
  | [] => 0
  | d :: ds => d.len + totalDelimChars ds

def processEmphasisFuel (p : EmphasisPolicy) :
    Nat → List DelimRun → Nat → List InlineSpan → List DelimRun × List InlineSpan
  | 0, stack, _, acc => (stack, acc.reverse)
  | fuel + 1, stack, closerIdx, acc =>
    match stack[closerIdx]? with
    | none => (stack, acc.reverse)
    | some closer =>
      if closer.canClose && closer.len > 0 then
        match findOpenerIdx p stack closer closerIdx with
        | none =>
          processEmphasisFuel p fuel stack (closerIdx + 1) acc
        | some openIdx =>
          match stack[openIdx]? with
          | none => processEmphasisFuel p fuel stack (closerIdx + 1) acc
          | some opener =>
            let use := if p.preferStrong && opener.len ≥ 2 && closer.len ≥ 2 then 2 else 1
            let openStop := opener.start + opener.len
            let openStart := openStop - use
            let closeStart := closer.start
            let closeStop := if p.exactCloseStop then closer.start + use else closer.start + use + 1
            let kind := if use == 2 then InlineKind.strong else InlineKind.emphasis
            let span : InlineSpan :=
              { kind := kind
                span := ⟨openStart, closeStop⟩
                content := ⟨openStop, closeStart⟩
                marker := some opener.ch }
            let before := stack.take openIdx
            let middle := if p.dropInnerDelims then [] else (stack.drop (openIdx + 1)).take (closerIdx - (openIdx + 1))
            let openerRest := if opener.len > use then [{ opener with len := opener.len - use }] else []
            let closerRest := if closer.len > use then [{ closer with start := closer.start + use, len := closer.len - use, tail := false }] else []
            let after := stack.drop (closerIdx + 1)
            let newStack := before ++ openerRest ++ middle ++ closerRest ++ after
            let nextCloser := openIdx + openerRest.length + middle.length
            processEmphasisFuel p fuel newStack nextCloser (span :: acc)
      else
        processEmphasisFuel p fuel stack (closerIdx + 1) acc

def processEmphasisWith (p : EmphasisPolicy) (stack : List DelimRun) :
    List DelimRun × List InlineSpan :=
  let fuel := (totalDelimChars stack + 1) * (stack.length + 1)
  processEmphasisFuel p fuel stack 0 []

def runLenFuel (chars : List Char) (ch : Char) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i =>
    match chars[i]? with
    | some c => if c == ch then 1 + runLenFuel chars ch fuel (i + 1) else 0
    | none => 0

def runLen (chars : List Char) (i : Nat) (ch : Char) : Nat :=
  runLenFuel chars ch (chars.length - i) i

def startsWithAt (chars : List Char) (i : Nat) : List Char → Bool
  | [] => true
  | c :: cs => chars[i]? == some c && startsWithAt chars (i + 1) cs

def skipWsFuel (chars : List Char) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    match chars[i]? with
    | some c => if isSpaceTabOrEol c then skipWsFuel chars fuel (i + 1) else i
    | none => i

def skipWs (chars : List Char) (i : Nat) : Nat :=
  skipWsFuel chars (chars.length - i) i

def findSeqFuel (chars : List Char) (seq : List Char) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
    if i < chars.length then
      if startsWithAt chars i seq then some (i + seq.length)
      else findSeqFuel chars seq fuel (i + 1)
    else none

def findSeq (chars : List Char) (seq : List Char) (i : Nat) : Option Nat :=
  findSeqFuel chars seq (chars.length - i) i

def findCodeCloseFuel (chars : List Char) (openLen : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
    match chars[i]? with
    | none => none
    | some c =>
      if c == '`' then
        let len := runLen chars i '`'
        if len == openLen then some i
        else findCodeCloseFuel chars openLen fuel (i + len)
      else
        findCodeCloseFuel chars openLen fuel (i + 1)

def findCodeClose (chars : List Char) (openLen i : Nat) : Option Nat :=
  findCodeCloseFuel chars openLen (chars.length - i) i

def findDisplayMathCloseFuel (chars : List Char) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
    match chars[i]? with
    | none => none
    | some '\\' => findDisplayMathCloseFuel chars fuel (i + 2)
    | some '$' =>
      if chars[i + 1]? == some '$' then some i
      else findDisplayMathCloseFuel chars fuel (i + 1)
    | some _ => findDisplayMathCloseFuel chars fuel (i + 1)

def findDisplayMathClose (chars : List Char) (i : Nat) : Option Nat :=
  findDisplayMathCloseFuel chars (chars.length - i) i

def findInlineMathCloseFuel (chars : List Char) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
    match chars[i]? with
    | none => none
    | some '\\' => findInlineMathCloseFuel chars fuel (i + 2)
    | some '$' =>
      let prevOk := match chars[i - 1]? with
        | some c => !isInlineWhitespace c
        | none => false
      let nextOk := match chars[i + 1]? with
        | some c => !isAsciiDigit c
        | none => true
      if i > 0 && prevOk && nextOk then some i
      else findInlineMathCloseFuel chars fuel (i + 1)
    | some _ => findInlineMathCloseFuel chars fuel (i + 1)

def findInlineMathClose (chars : List Char) (i : Nat) : Option Nat :=
  findInlineMathCloseFuel chars (chars.length - i) i

def autolinkSchemeEndFuel (chars : List Char) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    match chars[i]? with
    | some c =>
      if isAsciiAlnum c || c == '+' || c == '.' || c == '-' then
        autolinkSchemeEndFuel chars fuel (i + 1)
      else i
    | none => i

def autolinkBodyEndFuel (chars : List Char) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
    match chars[i]? with
    | none => none
    | some '>' => some (i + 1)
    | some c =>
      if c == '<' || c == ' ' || isAsciiControl c then none
      else autolinkBodyEndFuel chars fuel (i + 1)

def autolinkEnd (chars : List Char) (i : Nat) : Option Nat :=
  match chars[i + 1]? with
  | some c =>
    if !isAsciiAlpha c then none
    else
      let j := autolinkSchemeEndFuel chars (chars.length - (i + 1)) (i + 1)
      let scheme := j - (i + 1)
      if 2 ≤ scheme && scheme ≤ 32 && chars[j]? == some ':' then
        autolinkBodyEndFuel chars (chars.length - (j + 1)) (j + 1)
      else none
  | none => none

def isEmailLocalChar (c : Char) : Bool :=
  isAsciiAlnum c ||
  ['.', '!', '#', '$', '%', '&', '\'', '*', '+', '/', '=', '?', '^', '_', '`', '{', '|', '}', '~', '-'].contains c

def emailLocalEndFuel (chars : List Char) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    match chars[i]? with
    | some c => if isEmailLocalChar c then emailLocalEndFuel chars fuel (i + 1) else i
    | none => i

def emailLabelEndFuel (chars : List Char) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    match chars[i]? with
    | some c => if isAsciiAlnum c || c == '-' then emailLabelEndFuel chars fuel (i + 1) else i
    | none => i

def emailLabelOk (chars : List Char) (start stop : Nat) : Bool :=
  start < stop && stop - start ≤ 63 && chars[start]? != some '-' && chars[stop - 1]? != some '-'

def emailDomainEndFuel (chars : List Char) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, j =>
    let e := emailLabelEndFuel chars (chars.length - j) j
    if emailLabelOk chars j e then
      match chars[e]? with
      | some '>' => some (e + 1)
      | some '.' => emailDomainEndFuel chars fuel (e + 1)
      | _ => none
    else none

def emailAutolinkEnd (chars : List Char) (i : Nat) : Option Nat :=
  let j := emailLocalEndFuel chars (chars.length - (i + 1)) (i + 1)
  if i + 1 < j && chars[j]? == some '@' then
    emailDomainEndFuel chars (chars.length - (j + 1)) (j + 1)
  else none

def tagNameLoopFuel (chars : List Char) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    match chars[i]? with
    | some c => if isAsciiAlnum c || c == '-' then tagNameLoopFuel chars fuel (i + 1) else i
    | none => i

def tagNameEnd (chars : List Char) (i : Nat) : Option Nat :=
  match chars[i]? with
  | some c => if isAsciiAlpha c then some (tagNameLoopFuel chars (chars.length - (i + 1)) (i + 1)) else none
  | none => none

def unquotedAttrEndFuel (chars : List Char) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    match chars[i]? with
    | some c =>
      if !isSpaceTabOrEol c && c != '"' && c != '\'' && c != '=' && c != '<' && c != '>' && c != '`' then
        unquotedAttrEndFuel chars fuel (i + 1)
      else i
    | none => i

def attrNameLoopFuel (chars : List Char) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    match chars[i]? with
    | some c =>
      if isAsciiAlnum c || c == '_' || c == '.' || c == ':' || c == '-' then
        attrNameLoopFuel chars fuel (i + 1)
      else i
    | none => i

def attributeEnd (chars : List Char) (i : Nat) : Option Nat :=
  match chars[i]? with
  | none => none
  | some first =>
    if !(isAsciiAlpha first || first == '_' || first == ':') then none
    else
      let j := attrNameLoopFuel chars (chars.length - (i + 1)) (i + 1)
      let k := skipWs chars j
      if chars[k]? != some '=' then some j
      else
        let v := skipWs chars (k + 1)
        match chars[v]? with
        | none => none
        | some '"' => findSeq chars ['"'] (v + 1)
        | some '\'' => findSeq chars ['\''] (v + 1)
        | some _ =>
          let e := unquotedAttrEndFuel chars (chars.length - v) v
          if e > v then some e else none

def htmlOpenTagLoopFuel (chars : List Char) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, j =>
    let k := skipWs chars j
    if chars[k]? == some '>' then some (k + 1)
    else if startsWithAt chars k ['/', '>'] then some (k + 2)
    else if k == j then none
    else
      match attributeEnd chars k with
      | none => none
      | some j' => htmlOpenTagLoopFuel chars fuel j'

def htmlEnd (chars : List Char) (i : Nat) : Option Nat :=
  if startsWithAt chars i ['<', '!', '-', '-'] then
    if startsWithAt chars i ['<', '!', '-', '-', '>'] then some (i + 5)
    else if startsWithAt chars i ['<', '!', '-', '-', '-', '>'] then some (i + 6)
    else findSeq chars ['-', '-', '>'] (i + 4)
  else if startsWithAt chars i ['<', '!', '[', 'C', 'D', 'A', 'T', 'A', '['] then
    findSeq chars [']', ']', '>'] (i + 9)
  else if startsWithAt chars i ['<', '!'] then
    match chars[i + 2]? with
    | some c => if isAsciiAlpha c then findSeq chars ['>'] (i + 2) else none
    | none => none
  else if startsWithAt chars i ['<', '?'] then
    findSeq chars ['?', '>'] (i + 2)
  else if startsWithAt chars i ['<', '/'] then
    match tagNameEnd chars (i + 2) with
    | none => none
    | some tn =>
      let j := skipWs chars tn
      if chars[j]? == some '>' then some (j + 1) else none
  else
    match tagNameEnd chars (i + 1) with
    | none => none
    | some j => htmlOpenTagLoopFuel chars (chars.length + 1 - j) j

def escapedLen (chars : List Char) (i : Nat) : Nat :=
  match chars[i + 1]? with
  | some c => if isAsciiPunct c then 2 else 1
  | none => 1

def angleTargetEndFuel (chars : List Char) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
    match chars[i]? with
    | none => none
    | some '\\' => angleTargetEndFuel chars fuel (i + escapedLen chars i)
    | some '>' => some i
    | some '<' => none
    | some '\n' => none
    | some _ => angleTargetEndFuel chars fuel (i + 1)

def destinationBreak (p : EmphasisPolicy) (c : Char) : Bool :=
  (if p.unicodeDestSpace then isInlineWhitespace c else c == ' ') || isAsciiControl c

def bareTargetEndFuel (p : EmphasisPolicy) (chars : List Char) : Nat → Nat → Nat → Option Nat
  | 0, i, depth => if depth == 0 then some i else none
  | fuel + 1, i, depth =>
    match chars[i]? with
    | none => if depth == 0 then some i else none
    | some '\\' => bareTargetEndFuel p chars fuel (i + escapedLen chars i) depth
    | some '(' => if depth ≥ 32 then none else bareTargetEndFuel p chars fuel (i + 1) (depth + 1)
    | some ')' => if depth == 0 then some i else bareTargetEndFuel p chars fuel (i + 1) (depth - 1)
    | some c =>
      if destinationBreak p c then
        if depth == 0 then some i else none
      else bareTargetEndFuel p chars fuel (i + 1) depth

def titleEndFuel (chars : List Char) (openQ closeQ : Char) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
    match chars[i]? with
    | none => none
    | some '\\' => titleEndFuel chars openQ closeQ fuel (i + escapedLen chars i)
    | some c =>
      if c == closeQ then some i
      else if openQ == '(' && c == '(' then none
      else titleEndFuel chars openQ closeQ fuel (i + 1)

def linkTarget (p : EmphasisPolicy) (chars : List Char) (paren : Nat) : Option (Span × Nat) :=
  let j0 := skipWs chars (paren + 1)
  if chars[j0]? == some '<' then
    (angleTargetEndFuel chars (chars.length - (j0 + 1)) (j0 + 1)).map fun k => (⟨j0 + 1, k⟩, k + 1)
  else
    (bareTargetEndFuel p chars (chars.length - j0) j0 0).map fun e => (⟨j0, e⟩, e)

def destinationEnd (p : EmphasisPolicy) (chars : List Char) (paren : Nat) : Option Nat :=
  if chars[paren]? != some '(' then none
  else
    match linkTarget p chars paren with
    | none => none
    | some (_, atEnd) =>
      let j1 := skipWs chars atEnd
      let j2 :=
        if j1 > atEnd then
          match chars[j1]? with
          | some '"' => (titleEndFuel chars '"' '"' (chars.length - (j1 + 1)) (j1 + 1)).map (fun k => skipWs chars (k + 1))
          | some '\'' => (titleEndFuel chars '\'' '\'' (chars.length - (j1 + 1)) (j1 + 1)).map (fun k => skipWs chars (k + 1))
          | some '(' => (titleEndFuel chars '(' ')' (chars.length - (j1 + 1)) (j1 + 1)).map (fun k => skipWs chars (k + 1))
          | _ => some j1
        else some j1
      match j2 with
      | some jClose => if chars[jClose]? == some ')' then some (jClose + 1) else none
      | none => none

def wordEndFuel (chars : List Char) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    match chars[i]? with
    | some c => if isTagChar c then wordEndFuel chars fuel (i + 1) else i
    | none => i

def wordEnd (chars : List Char) (i : Nat) : Nat :=
  wordEndFuel chars (chars.length - i) i

def trimTrailingUnderscoresFuel (chars : List Char) (start : Nat) : Nat → Nat → Nat
  | 0, stop => stop
  | fuel + 1, stop =>
    if stop > start && chars[stop - 1]? == some '_' then
      trimTrailingUnderscoresFuel chars start fuel (stop - 1)
    else stop

def trailingUnderscoreStart (chars : List Char) (start stop : Nat) : Nat :=
  trimTrailingUnderscoresFuel chars start (stop - start) stop

def hasOpenUnderscore (delims : List DelimRun) : Bool :=
  delims.any (fun d => d.ch == .underscore && d.canOpen)

def underscoreOpenersOutnumberClosers (delims : List DelimRun) : Bool :=
  (delims.filter (fun d => d.ch == .underscore && d.canClose)).length <
    (delims.filter (fun d => d.ch == .underscore && d.canOpen)).length

def runNeighbours (p : EmphasisPolicy) (chars : List Char) (i len : Nat) :
    Option Char × Option Char :=
  (if i == 0 then none else chars[i - 1]?,
   if p.afterAtRunEnd then chars[i + len]? else chars[i + 1]?)

def tailCandidate (p : EmphasisPolicy) (chars : List Char) (r stop : Nat) : DelimRun :=
  let nb := runNeighbours p chars r (stop - r)
  { ch := .underscore, start := r, len := stop - r, origLen := stop - r,
    canOpen := canOpenWith p .underscore nb.1 nb.2,
    canClose := canCloseWith p .underscore nb.1 nb.2,
    tail := true }

def isEmphasisKind : InlineKind → Bool
  | .emphasis => true
  | .strong => true
  | _ => false

def emphasisClosesAt (r : Nat) (xs : List InlineSpan) : Bool :=
  xs.any (fun s => isEmphasisKind s.kind && s.content.stop == r)


def lowerEndFuel (chars : List Char) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    match chars[i]? with
    | some c => if isAsciiLower c then lowerEndFuel chars fuel (i + 1) else i
    | none => i

def lowerEnd (chars : List Char) (i : Nat) : Nat :=
  lowerEndFuel chars (chars.length - i) i

def findTokenCloseFuel (chars : List Char) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
    match chars[i]? with
    | none => none
    | some ')' => some i
    | some '\n' => none
    | some _ => findTokenCloseFuel chars fuel (i + 1)

def findTokenClose (chars : List Char) (i : Nat) : Option Nat :=
  findTokenCloseFuel chars (chars.length - i) i

def boundaryBeforeFuel (skip : Bool) (chars : List Char) : Nat → Nat → Bool
  | _, 0 => true
  | 0, _ => false
  | fuel + 1, k + 1 =>
    match chars[k]? with
    | none => true
    | some c =>
      if isInlineWhitespace c then true
      else if skip && (c == '*' || c == '_') then boundaryBeforeFuel skip chars fuel k
      else false

def boundaryBefore (skip : Bool) (chars : List Char) (i : Nat) : Bool :=
  boundaryBeforeFuel skip chars i i

def sliceHasLetter (chars : List Char) (start stop : Nat) : Bool :=
  ((chars.drop start).take (stop - start)).any isLetter

def sliceEqWord (chars : List Char) (start stop : Nat) (w : List Char) : Bool :=
  ((chars.drop start).take (stop - start)) == w

def isPriorityWord (chars : List Char) (start stop : Nat) : Bool :=
  sliceEqWord chars start stop ['h', 'i', 'g', 'h'] ||
  sliceEqWord chars start stop ['m', 'e', 'd'] ||
  sliceEqWord chars start stop ['l', 'o', 'w']

structure BracketOpener where
  bracketIdx : Nat
  image : Bool
  delimStackLen : Nat
  active : Bool
  deriving DecidableEq, Repr

def deactivateLinks : List BracketOpener → List BracketOpener
  | [] => []
  | b :: bs => (if b.image then b else { b with active := false }) :: deactivateLinks bs

def inlineLt (a b : InlineSpan) : Bool :=
  a.span.start < b.span.start ||
  (a.span.start == b.span.start && b.span.stop < a.span.stop)

def insertInlineSorted (x : InlineSpan) : List InlineSpan → List InlineSpan
  | [] => [x]
  | y :: ys =>
    if inlineLt x y then x :: y :: ys
    else y :: insertInlineSorted x ys

def sortInlines : List InlineSpan → List InlineSpan
  | [] => []
  | x :: xs => insertInlineSorted x (sortInlines xs)

def finishScan (p : EmphasisPolicy) (delims : List DelimRun) (out : List InlineSpan) :
    List InlineSpan :=
  let emph := if p.keepEmphasis then (processEmphasisWith p delims).2 else []
  let combined := out.reverse ++ emph
  if p.sortOutput then sortInlines combined else combined

def scanLoopFuel (p : EmphasisPolicy) (tokens : Bool) (chars : List Char) :
    Nat → Nat → List BracketOpener → List DelimRun → List InlineSpan → List InlineSpan
  | 0, _, _, delims, out => finishScan p delims out
  | fuel + 1, i, brackets, delims, out =>
    match chars[i]? with
    | none => finishScan p delims out
    | some c =>
      if c == '\\' then
        let step := if p.respectEscapes then escapedLen chars i else 1
        scanLoopFuel p tokens chars fuel (i + step) brackets delims out
      else if c == '`' then
        let openLen := runLen chars i '`'
        match findCodeClose chars openLen (i + openLen) with
        | some close =>
          let item : InlineSpan :=
            { kind := .code
              span := ⟨i, close + openLen⟩
              content := ⟨i + openLen, close⟩
              marker := none }
          let next := if p.respectAtomicPrecedence then close + openLen else i + openLen
          scanLoopFuel p tokens chars fuel next brackets delims (item :: out)
        | none =>
          scanLoopFuel p tokens chars fuel (i + openLen) brackets delims out
      else if c == '$' then
        if chars[i + 1]? == some '$' then
          match findDisplayMathClose chars (i + 2) with
          | some close =>
            let item : InlineSpan :=
              { kind := .math
                span := ⟨i, close + 2⟩
                content := ⟨i + 2, close⟩
                marker := none }
            let next := if p.respectAtomicPrecedence then close + 2 else i + 2
            scanLoopFuel p tokens chars fuel next brackets delims (item :: out)
          | none =>
            scanLoopFuel p tokens chars fuel (i + 2) brackets delims out
        else
          match chars[i + 1]? with
          | some nc =>
            if isInlineWhitespace nc then
              scanLoopFuel p tokens chars fuel (i + 1) brackets delims out
            else
              match findInlineMathClose chars (i + 1) with
              | some close =>
                let item : InlineSpan :=
                  { kind := .math
                    span := ⟨i, close + 1⟩
                    content := ⟨i + 1, close⟩
                    marker := none }
                let next := if p.respectAtomicPrecedence then close + 1 else i + 1
                scanLoopFuel p tokens chars fuel next brackets delims (item :: out)
              | none =>
                scanLoopFuel p tokens chars fuel (i + 1) brackets delims out
          | none =>
            scanLoopFuel p tokens chars fuel (i + 1) brackets delims out
      else if c == '<' then
        match autolinkEnd chars i with
        | some stop =>
          let item : InlineSpan :=
            { kind := .autolink
              span := ⟨i, stop⟩
              content := ⟨i + 1, stop - 1⟩
              marker := none }
          let next := if p.respectAtomicPrecedence then stop else i + 1
          scanLoopFuel p tokens chars fuel next brackets delims (item :: out)
        | none =>
          match (if p.emailAutolinks then emailAutolinkEnd chars i else none) with
          | some stop =>
            let item : InlineSpan :=
              { kind := .emailAutolink
                span := ⟨i, stop⟩
                content := ⟨i + 1, stop - 1⟩
                marker := none }
            let next := if p.respectAtomicPrecedence then stop else i + 1
            scanLoopFuel p tokens chars fuel next brackets delims (item :: out)
          | none =>
            match htmlEnd chars i with
            | some stop =>
              let item : InlineSpan :=
                { kind := .html
                  span := ⟨i, stop⟩
                  content := ⟨i, stop⟩
                  marker := none }
              let next := if p.respectAtomicPrecedence then stop else i + 1
              scanLoopFuel p tokens chars fuel next brackets delims (item :: out)
            | none =>
              scanLoopFuel p tokens chars fuel (i + 1) brackets delims out
      else if c == '[' then
        let b : BracketOpener :=
          { bracketIdx := i, image := false, delimStackLen := delims.length, active := true }
        scanLoopFuel p tokens chars fuel (i + 1) (b :: brackets) delims out
      else if c == '!' && chars[i + 1]? == some '[' then
        let b : BracketOpener :=
          { bracketIdx := i + 1, image := true, delimStackLen := delims.length, active := true }
        scanLoopFuel p tokens chars fuel (i + 2) (b :: brackets) delims out
      else if c == ']' then
        match brackets with
        | [] => scanLoopFuel p tokens chars fuel (i + 1) [] delims out
        | opener :: rest =>
          if !opener.active then
            scanLoopFuel p tokens chars fuel (i + 1) rest delims out
          else
            match destinationEnd p chars (i + 1) with
            | none =>
              scanLoopFuel p tokens chars fuel (i + 1) rest delims out
            | some destEnd =>
              let linkStart := if opener.image then opener.bracketIdx - 1 else opener.bracketIdx
              let linkItem : InlineSpan :=
                { kind := .link
                  span := ⟨linkStart, destEnd⟩
                  content := ⟨opener.bracketIdx + 1, i⟩
                  marker := none }
              let rest' := if opener.image then rest else deactivateLinks rest
              let next := if p.resumeAtDestEnd then destEnd else i + 1
              if p.scopeLinkLabels then
                let below := delims.take opener.delimStackLen
                let above := delims.drop opener.delimStackLen
                let labelEmph := (processEmphasisWith p above).2
                scanLoopFuel p tokens chars fuel next rest' below (labelEmph ++ (linkItem :: out))
              else
                scanLoopFuel p tokens chars fuel next rest' delims (linkItem :: out)
      else if c == '!' && tokens && boundaryBefore p.boundarySkipsDelims chars i then
        let rawStop := wordEnd chars (i + 1)
        let r := trailingUnderscoreStart chars (i + 1) rawStop
        let cand := tailCandidate p chars r rawStop
        let closes : Bool :=
          match p.tagTrailing with
          | .keep => false
          | .drop => r < rawStop
          | .anyOpener => r < rawStop && hasOpenUnderscore delims
          | .counting => r < rawStop && underscoreOpenersOutnumberClosers delims
          | .closesOpen =>
            r < rawStop && cand.canClose && isPriorityWord chars (i + 1) r &&
              emphasisClosesAt r
                (scanLoopFuel p tokens chars fuel rawStop brackets (delims ++ [cand]) out)
        let stop := if closes then r else rawStop
        if isPriorityWord chars (i + 1) stop then
          let item : InlineSpan :=
            { kind := .priority, span := ⟨i, stop⟩, content := ⟨i, stop⟩, marker := none }
          let next := if p.respectAtomicPrecedence then stop else i + 1
          scanLoopFuel p tokens chars fuel next brackets delims (item :: out)
        else
          scanLoopFuel p tokens chars fuel (i + 1) brackets delims out
      else if c == '#' && boundaryBefore p.boundarySkipsDelims chars i then
        let rawStop := wordEnd chars (i + 1)
        let r := trailingUnderscoreStart chars (i + 1) rawStop
        let cand := tailCandidate p chars r rawStop
        let closes : Bool :=
          match p.tagTrailing with
          | .keep => false
          | .drop => r < rawStop
          | .anyOpener => r < rawStop && hasOpenUnderscore delims
          | .counting => r < rawStop && underscoreOpenersOutnumberClosers delims
          | .closesOpen =>
            r < rawStop && cand.canClose && sliceHasLetter chars (i + 1) r &&
              emphasisClosesAt r
                (scanLoopFuel p tokens chars fuel rawStop brackets (delims ++ [cand]) out)
        let stop := if closes then r else rawStop
        if sliceHasLetter chars (i + 1) stop then
          let item : InlineSpan :=
            { kind := .tag, span := ⟨i, stop⟩, content := ⟨i + 1, stop⟩, marker := none }
          let next := if p.respectAtomicPrecedence then stop else i + 1
          scanLoopFuel p tokens chars fuel next brackets delims (item :: out)
        else
          scanLoopFuel p tokens chars fuel (i + 1) brackets delims out
      else if c == '@' && tokens && boundaryBefore p.boundarySkipsDelims chars i then
        let nameEnd := lowerEnd chars (i + 1)
        if nameEnd > i + 1 && chars[nameEnd]? == some '(' then
          match findTokenClose chars (nameEnd + 1) with
          | some close =>
            let item : InlineSpan :=
              { kind := .taskToken
                span := ⟨i, close + 1⟩
                content := ⟨nameEnd + 1, close⟩
                marker := none }
            let next := if p.respectAtomicPrecedence then close + 1 else i + 1
            scanLoopFuel p tokens chars fuel next brackets delims (item :: out)
          | none =>
            scanLoopFuel p tokens chars fuel (i + 1) brackets delims out
        else
          scanLoopFuel p tokens chars fuel (i + 1) brackets delims out
      else if c == '*' || c == '_' || (p.allowStrikethrough && c == '~') then
        let dch := if c == '*' then DelimChar.star else if c == '_' then DelimChar.underscore else DelimChar.tilde
        let len := runLen chars i c
        let nb := runNeighbours p chars i len
        let escaped := p.escapeByPrevChar && i > 0 && chars[i - 1]? == some '\\'
        let co := !escaped && canOpenWith p dch nb.1 nb.2
        let cc := !escaped && canCloseWith p dch nb.1 nb.2
        let extraOut :=
          if !p.nonEmptyOnly && len ≥ 2 then
            [{ kind := .emphasis
               span := ⟨i, i + 2⟩
               content := ⟨i + 1, i + 1⟩
               marker := some dch }]
          else []
        let delims' :=
          if co || cc then
            delims ++ [{ ch := dch, start := i, len := len, origLen := len, canOpen := co, canClose := cc }]
          else delims
        scanLoopFuel p tokens chars fuel (i + len) brackets delims' (extraOut ++ out)
      else
        scanLoopFuel p tokens chars fuel (i + 1) brackets delims out

def scanInlinesWith (p : EmphasisPolicy) (tokens : Bool) (chars : List Char) : List InlineSpan :=
  scanLoopFuel p tokens chars (chars.length + 1) 0 [] [] []

def scanInlines (tokens : Bool) (chars : List Char) : List InlineSpan :=
  scanInlinesWith .correct tokens chars

end AnthologyParse.Inline
