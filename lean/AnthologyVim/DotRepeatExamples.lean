import AnthologyVim.DotRepeat
import AnthologyVim.EmphasisWordExamples

namespace AnthologyVim.Examples

def splitBreaks : List Char → List (List Char)
  | [] => [[]]
  | c :: rest =>
    match splitBreaks rest with
    | l :: ls => if c = '\n' then [] :: l :: ls else (c :: l) :: ls
    | [] => [[c]]

abbrev Doc := List (List (List Char))

def docOf (cs : List Char) : Doc := (splitBreaks cs).map graphemes

def Doc.flat (d : Doc) : List Char := (d.map List.flatten).intersperse ['\n'] |>.flatten

def dotBuf (cs : List Char) : BufferModel :=
  (textBuf ((splitBreaks cs).map String.ofList)).toBuffer

def Doc.lineLen (d : Doc) (l : Nat) : Nat := ((d[l]?).map List.length).getD 0

def Doc.index (d : Doc) (pos : Nat × Nat) : Nat :=
  ((d.take pos.1).map fun l => l.flatten.length + 1).sum +
    ((((d[pos.1]?).getD []).take pos.2).map List.length).sum

def Doc.offset (d : Doc) (pos : Nat × Nat) : Nat := byteAt d.flat (d.index pos)

def Doc.positions (d : Doc) : List (Nat × Nat) :=
  (List.range d.length).flatMap fun l => (List.range (d.lineLen l + 1)).map fun c => (l, c)

def Doc.endPos (d : Doc) : Nat × Nat := (d.length - 1, d.lineLen (d.length - 1))

def idxOfByte (cs : List Char) (b : Nat) : Nat :=
  ((List.range (cs.length + 1)).find? fun i => byteAt cs i = b).getD cs.length

def posBefore (x y : Nat × Nat) : Bool := x.1 < y.1 || (x.1 = y.1 && x.2 < y.2)

def toggleChar (c : Char) : Char :=
  if c.isLower then c.toUpper else if c.isUpper then c.toLower else c

def shiftLines (op : PlanOp) (cs : List Char) (first last : Nat) : List Char :=
  let ls := (splitBreaks cs).zipIdx.map fun (l, k) =>
    if first ≤ k ∧ k ≤ last then
      if op = .indent then ' ' :: ' ' :: l
      else if l.take 2 = [' ', ' '] then l.drop 2
      else if l.head? = some ' ' ∨ l.head? = some '\t' then l.drop 1
      else l
    else l
  (ls.intersperse ['\n']).flatten

def applyOp (op : PlanOp) (linewise : Bool) (cs : List Char) (i j : Nat) (ins : List Char) : List Char :=
  match op with
  | .delete | .overwrite => cs.take i ++ ins ++ cs.drop j
  | .change =>
    let j := if linewise && i < j && cs[j - 1]? = some '\n' then j - 1 else j
    cs.take i ++ ins ++ cs.drop j
  | .toggleCase => cs.take i ++ ((cs.drop i).take (j - i)).map toggleChar ++ cs.drop j
  | .indent | .dedent =>
    if i = j then cs
    else shiftLines op cs ((cs.take i).count '\n') ((cs.take (j - 1)).count '\n')

def applyPlan (cs : List Char) (pl : DotPlan) (ins : List Char) : List Char :=
  applyOp pl.op pl.linewise cs (idxOfByte cs pl.range.start) (idxOfByte cs pl.range.end_) ins

def visualOpOf (op : PlanOp) (typed : List Char) : VisualOp :=
  match op with
  | .change => .change (typed.map Char.utf8Size).sum
  | .indent => .indent
  | .dedent => .dedent
  | .toggleCase => .toggleCase
  | _ => .delete

def keyboardVisual (cs : List Char) (a h : Nat) (kind : VisualKind) (op : PlanOp) (typed : List Char) :
    List Char :=
  let buf := dotBuf cs
  match selectionRanges buf { anchor := byteAt cs a, head := byteAt cs h, kind := .visual kind } with
  | some [r] => applyOp op (kind == .line) cs (idxOfByte cs r.start) (idxOfByte cs r.end_) typed
  | _ => cs

def visualThenDotWith (p : DotPolicy) (s : String) (a h : Nat) (kind : VisualKind) (op : PlanOp)
    (typed : String) (c : Nat) (origin : SelectionOrigin := .keyboard) : String × String :=
  let cs := s.toList
  let ts := typed.toList
  let mid := keyboardVisual cs a h kind op ts
  let after :=
    match recordVisualWith p (dotBuf cs)
        { anchor := byteAt cs a, head := byteAt cs h, kind := .visual kind } (visualOpOf op ts) origin with
    | some d => applyPlan mid (repeatVisualWith p (dotBuf mid) d (byteAt mid c)) ts
    | none => mid
  (String.ofList mid, String.ofList after)

def visualThenDot (s : String) (a h : Nat) (kind : VisualKind) (op : PlanOp) (typed : String) (c : Nat)
    (origin : SelectionOrigin := .keyboard) : String × String :=
  visualThenDotWith .correct s a h kind op typed c origin

def keyOf (c : Char) : ReplaceKey :=
  if c = '\x08' then .backspace else .type c.utf8Size

def applySessionEdits (start cs : List Char) : List (SessionEdit × Char) → List Char
  | [] => cs
  | (.typeOver r _, c) :: rest =>
    applySessionEdits start (cs.take (idxOfByte cs r.start) ++ [c] ++ cs.drop (idxOfByte cs r.end_)) rest
  | (.restore r orig, _) :: rest =>
    let back := match orig with
      | some o => (start.drop (idxOfByte start o.start)).take (idxOfByte start o.end_ - idxOfByte start o.start)
      | none => []
    applySessionEdits start (cs.take (idxOfByte cs r.start) ++ back ++ cs.drop (idxOfByte cs r.end_)) rest

structure SessionRun where
  text : List Char
  session : ReplaceSession
  deriving Repr, DecidableEq

def runSessionWith (p : DotPolicy) (cs : List Char) (c : Nat) (keys : List Char) : SessionRun :=
  let start := dotBuf cs
  let go := fun (acc : List Char × ReplaceSession) (k : Char) =>
    let r := stepReplaceWith p start acc.2 (keyOf k)
    (applySessionEdits cs acc.1 (r.2.map (·, k)), r.1)
  let fin := keys.foldl go (cs, .begin (byteAt cs c))
  { text := fin.1, session := fin.2 }

def replaceSessionWith (p : DotPolicy) (s : String) (c : Nat) (keys : String) (count : Nat := 1) : String :=
  let cs := s.toList
  let run := runSessionWith p cs c keys.toList
  let net := run.session.netWith p
  let netChars := (keys.toList.foldl (fun (acc : List Char) k => if k = '\x08' then acc.dropLast else acc ++ [k]) [])
  let chars := if p.recordsNetText then netChars else keys.toList.filter (· ≠ '\x08')
  match (replaceExitWith p (dotBuf run.text) run.session count none).1 with
  | some pl =>
    if net.isEmpty then String.ofList run.text
    else String.ofList (applyPlan run.text pl (List.replicate (count - 1) chars).flatten)
  | none => String.ofList run.text

def replaceSession (s : String) (c : Nat) (keys : String) (count : Nat := 1) : String :=
  replaceSessionWith .correct s c keys count

def replaceThenDotWith (p : DotPolicy) (s : String) (c : Nat) (keys : String) (c2 : Nat)
    (count : Option Nat := none) (count1 : Nat := 1) : String × String :=
  let cs := s.toList
  let run := runSessionWith p cs c keys.toList
  let netChars := (keys.toList.foldl (fun (acc : List Char) k => if k = '\x08' then acc.dropLast else acc ++ [k]) [])
  let chars := if p.recordsNetText then netChars else keys.toList.filter (· ≠ '\x08')
  let exit := replaceExitWith p (dotBuf run.text) run.session count1 none
  let mid := match exit.1 with
    | some pl => applyPlan run.text pl (List.replicate (count1 - 1) chars).flatten
    | none => run.text
  match exit.2 with
  | some (.replace r) =>
    let (pl, r') := dotWith p (dotBuf mid) (.replace r) (byteAt mid c2) count
    let copies := match r' with
      | .replace r2 => match count with
        | some k => if p.countRepeatsText then k else r2.count
        | none => r2.count
      | _ => 1
    (String.ofList mid, String.ofList (applyPlan mid pl (List.replicate copies chars).flatten))
  | _ => (String.ofList mid, String.ofList mid)

def replaceThenDot (s : String) (c : Nat) (keys : String) (c2 : Nat) (count : Option Nat := none)
    (count1 : Nat := 1) : String × String :=
  replaceThenDotWith .correct s c keys c2 count count1

theorem owner_visual_cases :
    visualThenDot "abc def ghi" 0 2 .char .delete "" 0 = (" def ghi", "f ghi") ∧
    visualThenDot "a\nb\nc\nd\ne" 0 2 .line .delete "" 0 = ("c\nd\ne", "e") ∧
    visualThenDot "abcd\nefgh\nijkl\nmnop" 1 6 .char .delete "" 1 = ("agh\nijkl\nmnop", "akl\nmnop") ∧
    visualThenDot "abc def ghi" 0 2 .char .change "XY" 3 = ("XY def ghi", "XY XY ghi") ∧
    visualThenDot "a\nb\nc\nd" 0 2 .line .indent "" 8 = ("  a\n  b\nc\nd", "  a\n  b\n  c\n  d") ∧
    visualThenDot "  a\n  b\n  c\n  d" 0 4 .line .dedent "" 4 = ("a\nb\n  c\n  d", "a\nb\nc\nd") ∧
    visualThenDot "abc def ghi" 0 2 .char .delete "" 0 .mouse = visualThenDot "abc def ghi" 0 2 .char .delete "" 0 ∧
    visualThenDot "a\nb\nc\nd\ne" 0 2 .line .delete "" 0 .mouse =
      visualThenDot "a\nb\nc\nd\ne" 0 2 .line .delete "" 0 ∧
    visualThenDot "abc def ghi" 0 2 .char .change "XY" 3 .mouse =
      visualThenDot "abc def ghi" 0 2 .char .change "XY" 3 := by
  decide +kernel

theorem visual_clamp_cases :
    visualThenDot "abcdef" 0 1 .char .delete "" 3 = ("cdef", "cde") ∧
    visualThenDot "a\nb\nc" 0 2 .line .delete "" 0 = ("c", "") ∧
    visualThenDot "a\nb\nc" 0 2 .line .indent "" 8 = ("  a\n  b\nc", "  a\n  b\n  c") ∧
    visualThenDot "  a\n  b\n  c" 0 4 .line .dedent "" 4 = ("a\nb\n  c", "a\nb\nc") ∧
    visualThenDot "ab\nc" 1 3 .char .delete "" 0 = ("a", "") ∧
    visualThenDot "ab\ncd\nef" 0 3 .char .delete "" 0 = ("d\nef", "f") ∧
    visualThenDot "ab\n\ncd" 1 3 .char .delete "" 0 = ("acd", "") ∧
    visualThenDot "abcd\nefgh" 1 6 .char .change "X" 3 = ("aXgh", "aXgX") := by
  decide +kernel

theorem visual_clamp_vim_differences :
    visualThenDot "abcd\nefgh\nij\nmnop" 1 8 .char .delete "" 0 = ("a\nij\nmnop", "\nmnop") ∧
    visualThenDot "abcd\nefgh\nijkl\nmnop" 1 6 .char .delete "" 12 = ("agh\nijkl\nmnop", "agh\nijkl\nmno") := by
  decide +kernel

theorem visual_cluster_cases :
    visualThenDot "日本語x" 0 1 .char .delete "" 0 = ("語x", "") ∧
    visualThenDot "a\u0301b\u0301cd" 0 2 .char .delete "" 0 = ("cd", "") ∧
    visualThenDot "ab\n日本語" 1 4 .char .delete "" 0 = ("a語", "") ∧
    visualThenDot "日本\nab" 0 1 .char .toggleCase "" 3 = ("日本\nab", "日本\nAB") ∧
    visualThenDot "x日本" 1 2 .char .change "é" 0 = ("xé", "é") := by
  decide +kernel

theorem owner_replace_cases :
    replaceThenDot "abcdefghij" 0 "xy" 4 = ("xycdefghij", "xycdxyghij") ∧
    replaceThenDot "abc" 1 "xyz" 0 = ("axyz", "xyzz") ∧
    replaceThenDot "abcdef" 0 "xyz\x08\x08" 2 = ("xbcdef", "xbxdef") ∧
    replaceSession "abcdef" 1 "x\x08\x08\x08q" = "aqcdef" ∧
    replaceSession "abcdef" 2 "x\x08\x08q" = "abqdef" ∧
    replaceThenDot "abcdefghij" 0 "xy" 3 (some 3) = ("xycdefghij", "xycxyxyxyj") ∧
    replaceSession "abcdefghij" 0 "xy" 3 = "xyxyxyghij" ∧
    replaceSession "abc" 0 "xy" 3 = "xyxyxy" ∧
    replaceThenDot "abcdefghij" 0 "xy" 6 none 3 = ("xyxyxyghij", "xyxyxyxyxyxy") ∧
    replaceSession "abcdefgh" 0 "xy\x08" 2 = "xxcdefgh" := by
  decide +kernel

theorem replace_line_and_cluster_cases :
    replaceThenDot "ab\ncd" 1 "xyz\x08\x08" 3 = ("ax\ncd", "ax\nxd") ∧
    replaceThenDot "abc\nde" 1 "xyz" 5 = ("axyz\nde", "axyz\nxyz") ∧
    replaceThenDot "日本語" 0 "x" 1 = ("x本語", "xx語") ∧
    replaceThenDot "a\u0301b\u0301c" 0 "日" 1 = ("日b\u0301c", "日日c") ∧
    replaceThenDot "abc" 0 "日x" 2 (some 2) = ("日xc", "日x日x日x") ∧
    replaceSession "ab" 2 "xy\x08" = "abx" ∧
    replaceSession "ab\ncd" 1 "xyz\x08\x08\x08\x08" = "ab\ncd" := by
  decide +kernel

theorem replace_count_kept :
    (dot (dotBuf "abcdef".toList) (.replace { typed := [1, 1], count := 1 }) 0 (some 3)).2 =
      .replace { typed := [1, 1], count := 3 } ∧
    (dot (dotBuf "abcdef".toList) (.replace { typed := [1, 1], count := 3 }) 0 none).2 =
      .replace { typed := [1, 1], count := 3 } := by
  decide +kernel

theorem replace_empty_keeps_previous :
    replaceExitWith .correct (dotBuf "ab".toList) (.begin 0) 1
      (some (.replace { typed := [1], count := 1 })) =
      (none, some (.replace { typed := [1], count := 1 })) ∧
    replaceExitWith .correct (dotBuf "ab".toList) (.begin 0) 3
      (some (.visual { op := .delete, linewise := false, extent := ⟨0, 2⟩ })) =
      (none, some (.visual { op := .delete, linewise := false, extent := ⟨0, 2⟩ })) ∧
    let run := runSessionWith .correct "abcd".toList 0 "xy\x08\x08".toList
    String.ofList run.text = "abcd" ∧
    replaceExitWith .correct (dotBuf run.text) run.session 1
      (some (.replace { typed := [1, 1], count := 2 })) =
      (none, some (.replace { typed := [1, 1], count := 2 })) := by
  decide +kernel

theorem visual_count_ignored :
    (dot (dotBuf "abcdefghij".toList) (.visual { op := .delete, linewise := false, extent := ⟨0, 2⟩ }) 0
      (some 3)).1 =
      (dot (dotBuf "abcdefghij".toList) (.visual { op := .delete, linewise := false, extent := ⟨0, 2⟩ }) 0
        none).1 := by
  decide +kernel

def crlfDotBuf : BufferModel :=
  { lines := [{ clusters := [1, 1], breakLen := 2 }, { clusters := [1], breakLen := 0 }] }

theorem crlf_cases :
    (repeatReplace crlfDotBuf { typed := [1, 1, 1], count := 1 } 1).range = ⟨1, 2⟩ ∧
    (repeatVisual crlfDotBuf { op := .delete, linewise := false, extent := ⟨0, 5⟩ } 0).range = ⟨0, 2⟩ ∧
    (repeatVisual crlfDotBuf { op := .delete, linewise := false, extent := ⟨1, 1⟩ } 0).range = ⟨0, 5⟩ ∧
    (repeatVisual crlfDotBuf { op := .delete, linewise := true, extent := ⟨0, 0⟩ } 1).range = ⟨0, 4⟩ ∧
    recordVisual crlfDotBuf { anchor := 1, head := 2, kind := .visual .char } .delete .keyboard =
      some { op := .delete, linewise := false, extent := ⟨1, 0⟩ } := by
  decide

def dotLetters : List Char := ['a', '日', '\u0301']

def dotWords : Nat → List (List Char)
  | 0 => [[]]
  | n + 1 => [] :: (dotLetters.flatMap fun c => (dotWords n).map (c :: ·))

def dotTexts (letters lines : Nat) : List (List Char) :=
  let ws := (dotWords letters).eraseDups
  let rec go : Nat → List (List Char)
    | 0 => []
    | 1 => ws
    | n + 1 => ws ++ (go n).flatMap fun t => ws.map fun w => t ++ ['\n'] ++ w
  (go lines).eraseDups

end AnthologyVim.Examples
