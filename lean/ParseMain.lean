import StrataParse

open StrataParse

def nums (words : List String) : Option (List Nat) :=
  words.mapM String.toNat?

def spans : List Nat → Option (List Span)
  | [] => some []
  | a :: b :: rest => (spans rest).map (⟨a, b⟩ :: ·)
  | _ => none

def blks : Nat → List Nat → Option (List Blk × List Nat)
  | 0, rest => some ([], rest)
  | n + 1, s :: t :: d :: rest => do
    let (bs, rest) ← blks n rest
    pure (⟨s, t, d == 1⟩ :: bs, rest)
  | _, _ => none

def showSpans (ss : List Span) : String :=
  String.intercalate " " (ss.map fun s => s!"{s.start} {s.stop}")

def showBlks (bs : List Blk) : String :=
  String.intercalate " " (bs.map fun b => s!"{b.start} {b.stop} {if b.defs then 1 else 0}")

def runDocument (args : List Nat) : Option String := do
  let len :: rest := args | none
  let blocks ← spans rest
  pure ("gaps " ++ showSpans (gaps len blocks))

def runSplice (args : List Nat) : Option String := do
  let bodyStart :: start :: oldEnd :: newEnd :: n :: rest := args | none
  let (old, rest) ← blks n rest
  let m :: rest := rest | none
  let (fresh, rest) ← blks m rest
  if !rest.isEmpty then none
  let e : Edit := ⟨start, oldEnd, newEnd⟩
  pure (s!"restart {restartOf old bodyStart e} keep {keepOf old e} blocks " ++
    showBlks (reparseBody old e fresh))

def answer (line : String) : String :=
  match line.trimAscii.toString.splitOn " " |>.filter (· ≠ "") with
  | "D" :: rest => ((nums rest).bind runDocument).getD "ERR"
  | "S" :: rest => ((nums rest).bind runSplice).getD "ERR"
  | _ => "ERR"

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  stdout.putStrLn (answer line)
  stdout.flush
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
