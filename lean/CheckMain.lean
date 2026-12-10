import AnthologyParse
open AnthologyParse.Model

def unesc : List Char → List Char
  | '\\' :: 'n' :: r => '\n' :: unesc r
  | '\\' :: 't' :: r => '\t' :: unesc r
  | '\\' :: 'r' :: r => '\r' :: unesc r
  | '\\' :: c :: r => c :: unesc r
  | c :: r => c :: unesc r
  | [] => []

def findK (lines : List (List Char)) (p : Nat) : Nat :=
  ((List.range lines.length).find? fun k => lineStart lines k == p).getD 999

def findK' (lines : List (List Char)) (p : Nat) : Nat :=
  ((List.range lines.length).find? fun k => lineEnd lines k == p).getD 999

def findIn (lines : List (List Char)) (p : Nat) : Nat :=
  ((List.range lines.length).find? fun k => decide (lineStart lines k ≤ p ∧ p < lineEnd lines k)).getD 999

def containerFast (lines : List (List Char)) (t : Tree) (p : Nat) : Bool :=
  let n := lines.length
  let k := findIn lines t.start
  if k ≥ n then false else
  let J := ((List.range n).find? fun j => decide (k < j ∧ kept lines j ≤ p)).map (· - 1) |>.getD (n - 1)
  let k' := ((List.range (J + 1)).reverse.find? fun j => decide (k < j) && contentAt lines p j).getD k
  decide (k ≤ J ∧ J < n ∧ k' < J + 1 ∧ kept lines k ≤ p ∧ ((stateAfter lines k).containers[p]?.map tagOf) = some t.tag ∧
    (∀ j < J + 1, k < j → p < kept lines j) ∧ (J + 1 = n ∨ kept lines (J + 1) ≤ p) ∧
    lineStart lines k ≤ t.start ∧ t.start < lineEnd lines k ∧ k ≤ k' ∧
    (k' = k ∨ contentAt lines p k' = true) ∧ (∀ j < J + 1, k' < j → contentAt lines p j = false) ∧
    t.stop = lineEnd lines k')

def containersFast (lines : List (List Char)) (ts : List Tree) : List Tree :=
  ((forestDepths 0 ts).filter fun q => isContainer q.1.tag && !containerFast lines q.1 q.2).map (·.1)

def leafFast (lines : List (List Char)) (t : Tree) (p : Nat) : Bool :=
  let k := findIn lines t.start
  let k' := findK' lines t.stop
  k < lines.length && k' < lines.length && decide (k ≤ k') &&
    decide (LeafKind lines p ((textOf lines k).drop (t.start - lineStart lines k)) t.tag k k')

def leavesFast (lines : List (List Char)) (ts : List Tree) : List Tree :=
  ((forestDepths 0 ts).filter fun q => 0 < q.2 && !isContainer q.1.tag && !leafFast lines q.1 q.2).map (·.1)

def checkB (B : Builder) (lines : List (List Char)) : Option String :=
  let ts := B lines
  if !(ts.all fun t => decide (t.start ≤ t.stop)) then some "inverted" else
  if !(ts.all fun t => decide (AlignedAt lines t)) then some "unaligned" else
  let bad := ts.filter fun t =>
    let k := findK lines t.start
    let k' := findK' lines t.stop
    !(k < lines.length && k' < lines.length && k ≤ k' && decide (KindRule lines t.tag k k'))
  if !bad.isEmpty then some ("kind " ++ showForest bad)
  else if !decide (CoveredAt B lines) then some "cover"
  else
    let cb := containersFast lines ts
    if !cb.isEmpty then some ("container " ++ showForest cb) else
    let lb := leavesFast lines ts
    if !lb.isEmpty then some ("leaf " ++ showForest lb) else none

def check := checkB build

def bugs : List Bug := [.listOwnStop, .paraKeepsBlank, .atxContent, .noSnap, .dropDefs, .headingOverDefs,
  .indentedKeepsBlank, .itemKeepsBlank, .itemIgnoresDefs, .nestedParaKeepsBlank]

def wits : List String := ["[a]: /u\n===\n", "- > [b]:\n  ===\n  > -\n", "a\n> b\n", "-\n\nx\n", "#  ", "# ",
  "a\n\nb\n", "  a\n", "[a]: /u\n", "[a]: /u\nb\n===\n", "    a\n\n    b\n\nc\n", "- a\n\nb\n", "- a\n\n- b\n",
  "- a\n  - b\n\nc\n", "> - a\n>\n> b\n", "- a\n\n  [x]: /u\n\nb\n", "- ```\n  a\n\nb\n", "> - a\n>\n>   [x]: /u\n",
  "> a\nb\n\n> c\n", "- a\n  ===\n", "> # h\n> ***\n", "> ```\n> x\n> ```\n", ">     a\n>\n>     b\n>\nc\n",
  "- $$\n  x\n  $$\n- $$y$$\n", "> $$\n> x\nb\n", "> <div>\n> a\n>\nb\n", "> <!--\n> b\n> -->\n>\n", "- <!-- c -->\n",
  "- [x]: /u\n  a\n", "- [x]: /u\n  b\n  ===\n", "- a\n\n  b\n\nc\n", "> ```\n>\n\nb\n", "- ```\n  a\n  ```\n\n"]

def templates : List String :=
  ["a", "", " ", "> a", ">", "- a", "-", "  b", "    c", "# h", "***", "---", "===", "```", "~~~", "$$",
   "$$x$$", "<div>", "<!--", "-->", "[a]: /u", "1. a", "2) b", "* x", "  - y", "> - z", "  > w", "\t\tq",
   "<!-- c -->", "> [b]:", "  ===", "  > -", "\"t\"", "#", "    ",
   "- [x]: /u", "> - [x]: /u", "  - [x]: /u"]

def seqs : Nat → List (List String)
  | 0 => [[]]
  | n + 1 => (seqs n) ++ ((seqs n).filter (·.length == n)).flatMap fun s => templates.map fun t => s ++ [t]

def report (s : List Char) (fails : Nat) : Option String → IO Nat
  | some m => do
    if fails < 40 then IO.println s!"FAIL {repr (String.ofList s)} {m} :: {showForest (buildText s)}"
    pure (fails + 1)
  | none => pure fails

def wrong : IO Nat := do
  let mut missed := 0
  for bug in bugs do
    let mut nf := 0
    for sq in seqs 2 do
      let s := String.join (sq.map (· ++ "\n"))
      if (checkB (W.build bug) (toLines s.toList)).isSome then nf := nf + 1
    for w in wits do
      if (checkB (W.build bug) (toLines w.toList)).isSome then nf := nf + 1
    IO.println s!"{repr bug}: {nf} failing inputs"
    if nf == 0 then missed := missed + 1
  pure missed

partial def readAll (stdin : IO.FS.Stream) (acc : Array String) : IO (Array String) := do
  let line ← stdin.getLine
  if line.isEmpty then pure acc else readAll stdin (acc.push line)

def main (args : List String) : IO UInt32 := do
  let mode := args.headD "spec"
  if mode == "wrong" then
    let missed ← wrong
    IO.println s!"wrong builders not caught {missed}"
    return if missed == 0 then 0 else 1
  let texts ← if mode == "spec" then do
      let ls ← readAll (← IO.getStdin) #[]
      pure (ls.toList.map fun l => unesc (l.toList.filter (· != '\n')))
    else
      pure ((seqs (args.getD 1 "2").toNat!).map fun sq => (String.join (sq.map (· ++ "\n"))).toList)
  let mut fails := 0
  for s in texts do
    fails ← report s fails (check (toLines s))
  IO.println s!"total {texts.length} fails {fails}"
  return if fails == 0 then 0 else 1
