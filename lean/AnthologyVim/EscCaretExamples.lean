import AnthologyVim.Spec
import AnthologyVim.EmphasisWordExamples
import AnthologyVim.Witnesses

namespace AnthologyVim.Examples

def splitLinesFrom (cur : List Char) : List Char → List (List Char × Nat)
  | [] => [(cur.reverse, 0)]
  | '\n' :: rest =>
    (if cur.head? = some '\r' then (cur.tail.reverse, 2) else (cur.reverse, 1)) :: splitLinesFrom [] rest
  | c :: rest => splitLinesFrom (c :: cur) rest

def bufOfChars (cs : List Char) : BufferModel :=
  { lines := (splitLinesFrom [] cs).map fun (l, b) =>
      { clusters := (graphemes l).map fun g => (g.map Char.utf8Size).sum, breakLen := b } }

def withCaret (s : String) : List Char × Nat :=
  let cs := s.toList
  let i := cs.idxOf '|'
  (cs.eraseIdx i, i)

def caretBuf (s : String) : BufferModel × Nat :=
  let (cs, i) := withCaret s
  (bufOfChars cs, byteAt cs i)

def typingState (m : Mode) : ModalState :=
  { mode := m, undoSessionOpen := true }

def leave (m : Mode) (k : Key) (s : String) : Option Nat :=
  let (buf, o) := caretBuf s
  escCaret {} (typingState m) k { caret := o, typed := 0, count := 1 } buf

def leaveWith (p : EscCaretPolicy) (m : Mode) (k : Key) (s : String) : Option Nat :=
  let (buf, o) := caretBuf s
  escCaretWith p {} (typingState m) k { caret := o, typed := 0, count := 1 } buf

def overwriteAt (cs : List Char) (i : Nat) (rep : List Char) (skipClusters : Nat) : List Char :=
  let rest := cs.drop i
  let lineRest := rest.takeWhile (· ≠ '\n')
  let contentRest := if lineRest.getLast? = some '\r' then lineRest.dropLast else lineRest
  let tail := rest.drop contentRest.length
  let kept := ((graphemes contentRest).drop skipClusters).flatten
  cs.take i ++ rep ++ kept ++ tail

def applyRepeat (cs typed : List Char) : Option InsertRepeat → List Char
  | none => cs
  | some r =>
    let i := ((List.range (cs.length + 1)).find? fun i => byteAt cs i = r.at_).getD cs.length
    let inserted := (List.replicate r.copies typed).flatten
    if r.overwrite then
      overwriteAt cs i inserted (r.copies * (graphemes typed).length)
    else
      cs.take i ++ inserted ++ cs.drop i

structure CountedRun where
  text : String
  again : Option InsertRepeat
  caret : Option Nat
  deriving Repr, DecidableEq

def countedWith (p : EscCaretPolicy) (m : Mode) (k : Key) (s typed : String) (count : Nat) :
    CountedRun :=
  let (cs, i) := withCaret s
  let x : InsertExit := { caret := byteAt cs i, typed := typed.utf8ByteSize, count := count }
  let e := escExitWith p {} (typingState m) k x
  let after := applyRepeat cs typed.toList e.again
  { text := String.ofList after
    again := e.again
    caret := escCaretWith p {} (typingState m) k x (bufOfChars after) }

def counted (m : Mode) (k : Key) (s typed : String) (count : Nat) : CountedRun :=
  countedWith .correct m k s typed count

theorem owner_cases :
    leave .insert Key.esc "foo|" = some 2 ∧
    leave .insert Key.esc "fo|o" = some 1 ∧
    leave .insert Key.esc "|foo" = some 0 ∧
    leave .insert Key.esc "|" = some 0 ∧
    leave .insert Key.esc "a\n|\nb" = some 2 ∧
    leave .insert Key.esc "f|oo" = some 0 ∧
    leave .insert Key.esc "foo|" = some 2 ∧
    leave .insert Key.esc "日本|" = some 3 ∧
    leave .replace Key.esc "foo|" = some 2 ∧
    leave .replace Key.esc "fo|o" = some 1 ∧
    leave .replace Key.esc "日本|" = some 3 ∧
    counted .insert Key.esc "x|" "x" 3 =
      { text := "xxx", again := some { at_ := 1, bytes := 1, copies := 2 }, caret := some 2 } ∧
    counted .insert Key.ctrlC "x|" "x" 3 = counted .insert Key.esc "x|" "x" 3 ∧
    counted .insert Key.ctrlLeftBracket "x|" "x" 3 = counted .insert Key.esc "x|" "x" 3 ∧
    counted .replace Key.esc "xy|cdefghij" "xy" 3 =
      { text := "xyxyxyghij"
        again := some { at_ := 2, bytes := 2, copies := 2, overwrite := true }
        caret := some 5 } ∧
    counted .replace Key.ctrlC "xy|cdefghij" "xy" 3 =
      counted .replace Key.esc "xy|cdefghij" "xy" 3 ∧
    counted .replace Key.ctrlLeftBracket "xy|cdefghij" "xy" 3 =
      counted .replace Key.esc "xy|cdefghij" "xy" 3 := by
  decide +kernel

theorem alias_cases :
    leave .insert Key.ctrlC "fo|o" = some 1 ∧
    leave .insert Key.ctrlLeftBracket "fo|o" = some 1 ∧
    leave .insert Key.ctrlC "|foo" = some 0 ∧
    leave .replace Key.ctrlC "日本|" = some 3 ∧
    leave .replace Key.ctrlLeftBracket "f|oo" = some 0 := by
  decide +kernel

theorem cluster_cases :
    leave .insert Key.esc "é|" = some 0 ∧
    leave .insert Key.esc "aé|" = some 1 ∧
    leave .insert Key.esc "é|x" = some 0 ∧
    leave .insert Key.esc "日|本" = some 0 ∧
    leave .insert Key.esc "́|" = some 0 ∧
    leave .insert Key.esc "a\n|b" = some 2 ∧
    leave .insert Key.esc "ab\r\n|c" = some 4 ∧
    leave .insert Key.esc "ab\r\nc|" = some 4 ∧
    leave .insert Key.esc "ab\r\n|" = some 4 ∧
    leave .insert Key.esc "a\n日|" = some 2 := by
  decide +kernel

theorem counted_cases :
    counted .insert Key.esc "ab|" "ab" 2 =
      { text := "abab", again := some { at_ := 2, bytes := 2, copies := 1 }, caret := some 3 } ∧
    counted .insert Key.esc "日|" "日" 3 =
      { text := "日日日", again := some { at_ := 3, bytes := 3, copies := 2 }, caret := some 6 } ∧
    counted .insert Key.esc "x|y" "x" 2 =
      { text := "xxy", again := some { at_ := 1, bytes := 1, copies := 1 }, caret := some 1 } ∧
    counted .insert Key.esc "a\n|" "a\n" 2 =
      { text := "a\na\n", again := some { at_ := 2, bytes := 2, copies := 1 }, caret := some 4 } ∧
    counted .insert Key.esc "|" "" 3 = { text := "", again := none, caret := some 0 } ∧
    counted .insert Key.esc "x|" "x" 1 = { text := "x", again := none, caret := some 0 } ∧
    counted .insert Key.esc "a|́" "a" 2 =
      { text := "aá", again := some { at_ := 1, bytes := 1, copies := 1 }, caret := some 1 } ∧
    counted .replace Key.esc "x|" "x" 3 =
      { text := "xxx"
        again := some { at_ := 1, bytes := 1, copies := 2, overwrite := true }
        caret := some 2 } ∧
    counted .replace Key.esc "xy|cd" "xy" 3 =
      { text := "xyxyxy"
        again := some { at_ := 2, bytes := 2, copies := 2, overwrite := true }
        caret := some 5 } ∧
    counted .replace Key.esc "xy|c\ndef" "xy" 3 =
      { text := "xyxyxy\ndef"
        again := some { at_ := 2, bytes := 2, copies := 2, overwrite := true }
        caret := some 5 } ∧
    counted .replace Key.esc "xy|c\r\ndef" "xy" 3 =
      { text := "xyxyxy\r\ndef"
        again := some { at_ := 2, bytes := 2, copies := 2, overwrite := true }
        caret := some 5 } := by
  decide +kernel

theorem pending_in_insert_keeps_caret :
    escCaret {} { typingState .insert with pending := pendingPrefix } Key.esc
      { caret := 2, typed := 1, count := 3 } (bufOfChars "foo".toList) = none ∧
    (escExit {} { typingState .insert with pending := pendingPrefix } Key.esc
      { caret := 2, typed := 1, count := 3 }).modal.state.mode = .insert := by
  decide +kernel

theorem other_modes_and_keys_do_not_step :
    leave (.visual .char) Key.esc "fo|o" = none ∧
    leave .search Key.esc "fo|o" = none ∧
    leave .commandLine Key.esc "fo|o" = none ∧
    leave .normal Key.esc "fo|o" = none ∧
    leave .insert { code := .char 'x' } "fo|o" = none := by
  decide +kernel

def landBuf : BufferModel := (caretBuf "日本|").1
def secondLineBuf : BufferModel := (caretBuf "a\n|b").1
def crlfBuf : BufferModel := (caretBuf "ab\r\n|c").1

theorem sat_lands_one_cluster_back :
    LandWF landBuf 6 { start := 0, contentEnd := 6, end_ := 6 } ∧ 0 < 6 ∧ 6 ≤ 6 ∧
    LandWF landBuf 4 { start := 0, contentEnd := 6, end_ := 6 } ∧ 0 < 4 ∧
      landBuf.isGraphemeBoundary 4 = false := by
  decide +kernel

theorem sat_stays_at_line_start :
    LandWF secondLineBuf 2 { start := 2, contentEnd := 3, end_ := 3 } ∧
    LandWF ((caretBuf "|").1) 0 { start := 0, contentEnd := 0, end_ := 0 } := by
  decide +kernel

theorem sat_in_line_break_lands_on_last_cluster :
    LandWF crlfBuf 3 { start := 0, contentEnd := 2, end_ := 4 } ∧ 2 < 3 := by
  decide +kernel

theorem sat_exit_repeats_count :
    (typingState .insert).wf = true ∧ ({ caret := 1, typed := 1, count := 3 } : InsertExit).wf = true ∧
    (typingState .insert).mode.isTyping = true ∧ (typingState .replace).mode.isTyping = true ∧
    (typingState .insert).pending.isActive = false ∧
    isEscKey .correct Key.esc = true ∧ isEscKey .correct Key.ctrlC = true ∧
    isEscKey .correct Key.ctrlLeftBracket = true := by
  decide

theorem sat_no_exit_no_step :
    (typingState (.visual .char)).wf = true ∧ (typingState (.visual .char)).mode.isTyping = false ∧
    ({ typingState .insert with pending := pendingPrefix }).wf = true ∧
    ({ typingState .insert with pending := pendingPrefix }).pending.isActive = true ∧
    isEscKey .correct { code := .char 'x' } = false := by
  decide

def letters : List Char := ['a', '日', '́']

def wordsUpTo : Nat → List (List Char)
  | 0 => [[]]
  | n + 1 => [] :: (letters.flatMap fun c => (wordsUpTo n).map (c :: ·))

def boundTexts : List (List Char) :=
  let ws := (wordsUpTo 3).eraseDups
  ws ++ (ws.flatMap fun a => ws.flatMap fun b => [a ++ ['\n'] ++ b, a ++ ['\r', '\n'] ++ b])

def landCases : List (BufferModel × Nat × LineBounds) :=
  boundTexts.flatMap fun cs =>
    let buf := bufOfChars cs
    (List.range (buf.len + 1)).filterMap fun t =>
      (buf.lineBounds[buf.lineOf t]?).map fun lb => (buf, t, lb)

def landHolds (p : EscCaretPolicy) : Bool :=
  landCases.all fun (buf, t, lb) =>
    decide (LandsOneClusterBackCase p buf t lb) &&
    decide (StaysAtLineStartCase p buf t lb) &&
    decide (InLineBreakCase p buf t lb)

#guard boundTexts.length = 3240
#guard landCases.length = 40884
#guard landHolds .correct
#guard !landHolds { stepsBack := false }
#guard !landHolds { stepsByCluster := false }
#guard !landHolds { staysOnLine := false }

def allModes : List Mode :=
  [.normal, .insert, .visual .char, .visual .line, .visual (.block false), .operatorPending,
    .replace, .search, .commandLine]

def allPending : List PendingState :=
  [.empty, pendingPrefix, pendingOp, { count := some 3 }]

def allStates : List ModalState :=
  allModes.flatMap fun m => allPending.flatMap fun pd =>
    [false, true].flatMap fun c => [false, true].flatMap fun sh => [false, true].map fun u =>
      { mode := m, confirmActive := c, pending := pd, searchHighlightActive := sh,
        undoSessionOpen := u }

def allKeys : List Key :=
  [Key.esc, Key.ctrlLeftBracket, Key.ctrlC, { code := .char 'x' }, { code := .char 'c' },
    { code := .esc, modifiers := { shift := true } }, { code := .enter }]

def allExits : List InsertExit :=
  (List.range 4).flatMap fun c => (List.range 4).flatMap fun t => (List.range 4).map fun n =>
    { caret := c, typed := t, count := n }

def exitHolds (p : EscCaretPolicy) : Bool :=
  [cfgKeep, cfgClear].all fun cfg => allStates.all fun s => allExits.all fun x =>
    decide (ExitAliasesAgreeCase p cfg s x) &&
    allKeys.all fun k =>
      decide (ExitRepeatsCountCase p cfg s k x) &&
      decide (ReplaceExitsAsInsertCase p cfg s k x) &&
      decide (NoExitNoStepCase p cfg s k x)

#guard allStates.length * allKeys.length * allExits.length * 2 = 258048
#guard exitHolds .correct
#guard !exitHolds { aliasesRepeat := false }
#guard !exitHolds { replaceStepsBack := false }
#guard !exitHolds { replaceOverwrites := false }
#guard !exitHolds { landsAfterRepeat := false }

def referenceCaretAfter (after : List Char) (prefixLen : Nat) : Nat :=
  let prefix_ := after.take prefixLen
  let lineStart := match prefix_.reverse.idxOf? '\n' with
    | none => 0
    | some j => prefix_.length - j
  if prefix_.length = lineStart then byteAt after lineStart
  else
    let line := (after.drop lineStart).takeWhile (· ≠ '\n')
    let content := if line.getLast? = some '\r' then line.dropLast else line
    let want := prefix_.length - 1 - lineStart
    let starts := (graphemes content).foldl (fun (acc : List Nat × Nat) g => (acc.2 :: acc.1, acc.2 + g.length)) ([], 0)
    let start := (starts.1.find? (· ≤ want)).getD 0
    byteAt after (lineStart + start)

def referenceCaret (base : List Char) (c : Nat) (typed : List Char) (count : Nat) : Nat :=
  let prefix_ := base.take c ++ (List.replicate count typed).flatten
  let after := prefix_ ++ base.drop c
  referenceCaretAfter after prefix_.length

def typedWords : List (List Char) :=
  let cs := ['a', '日', '́', '\n']
  [[]] ++ cs.map ([·]) ++ cs.flatMap fun a => cs.map fun b => [a, b]

def replaceTypedWords : List (List Char) :=
  let cs := ['a', '日', '́']
  [[]] ++ cs.map ([·]) ++ cs.flatMap fun a => cs.map fun b => [a, b]

def sessionTexts : List (List Char) :=
  let ws := (wordsUpTo 2).eraseDups
  ws ++ (ws.flatMap fun a => ws.map fun b => a ++ ['\n'] ++ b)

def sessionCases : List (List Char × Nat × List Char × Nat) :=
  sessionTexts.flatMap fun base =>
    let buf := bufOfChars base
    ((List.range (base.length + 1)).filter fun c => buf.isGraphemeBoundary (byteAt base c)).flatMap fun c =>
      typedWords.flatMap fun typed => [1, 2, 3].map fun n => (base, c, typed, n)

def replaceSessionCases : List (List Char × Nat × List Char × Nat) :=
  sessionTexts.flatMap fun base =>
    let buf := bufOfChars base
    ((List.range (base.length + 1)).filter fun c => buf.isGraphemeBoundary (byteAt base c)).flatMap fun c =>
      replaceTypedWords.flatMap fun typed => [1, 2, 3].map fun n => (base, c, typed, n)

def sessionAgrees (p : EscCaretPolicy) (m : Mode) (k : Key) : Bool :=
  sessionCases.all fun (base, c, typed, n) =>
    let before := base.take c ++ typed ++ base.drop c
    let x : InsertExit :=
      { caret := byteAt before (c + typed.length), typed := (typed.map Char.utf8Size).sum, count := n }
    let e := escExitWith p {} (typingState m) k x
    let after := applyRepeat before typed e.again
    after = base.take c ++ (List.replicate n typed).flatten ++ base.drop c &&
      escCaretWith p {} (typingState m) k x (bufOfChars after) = some (referenceCaret base c typed n)

def replaceSessionAgrees (p : EscCaretPolicy) (k : Key) : Bool :=
  replaceSessionCases.all fun (base, c, typed, n) =>
    let clusters := (graphemes typed).length
    let before := overwriteAt base c typed clusters
    let x : InsertExit :=
      { caret := byteAt before (c + typed.length), typed := (typed.map Char.utf8Size).sum, count := n }
    let e := escExitWith p {} (typingState .replace) k x
    let after := applyRepeat before typed e.again
    let want := overwriteAt base c (List.replicate n typed).flatten (n * clusters)
    after = want &&
      escCaretWith p {} (typingState .replace) k x (bufOfChars after) =
        some (referenceCaretAfter want (c + n * typed.length))

#guard sessionTexts.length = 182
#guard sessionCases.length = 52731
#guard sessionAgrees .correct .insert Key.esc
#guard sessionAgrees .correct .insert Key.ctrlC
#guard sessionAgrees .correct .insert Key.ctrlLeftBracket
#guard replaceSessionAgrees .correct Key.esc
#guard replaceSessionAgrees .correct Key.ctrlC
#guard replaceSessionAgrees .correct Key.ctrlLeftBracket
#guard !sessionAgrees { stepsBack := false } .insert Key.esc
#guard !sessionAgrees { stepsByCluster := false } .insert Key.esc
#guard !sessionAgrees { staysOnLine := false } .insert Key.esc
#guard !sessionAgrees { aliasesRepeat := false } .insert Key.ctrlC
#guard !replaceSessionAgrees { replaceStepsBack := false } Key.esc
#guard !replaceSessionAgrees { replaceOverwrites := false } Key.esc
#guard !sessionAgrees { landsAfterRepeat := false } .insert Key.esc

end AnthologyVim.Examples
