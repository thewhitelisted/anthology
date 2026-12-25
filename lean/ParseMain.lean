import AnthologyParse

open AnthologyParse

def nums (words : List String) : Option (List Nat) :=
  words.mapM String.toNat?

def spans : List Nat → Option (List Span)
  | [] => some []
  | a :: b :: rest => (spans rest).map (⟨a, b⟩ :: ·)
  | _ => none

def blks : Nat → List Nat → Option (List Blk × List Nat)
  | 0, rest => some ([], rest)
  | n + 1, s :: t :: rest => do
    let (bs, rest) ← blks n rest
    pure (⟨s, t⟩ :: bs, rest)
  | _, _ => none

def showSpans (ss : List Span) : String :=
  String.intercalate " " (ss.map fun s => s!"{s.start} {s.stop}")

def showBlks (bs : List Blk) : String :=
  String.intercalate " " (bs.map fun b => s!"{b.start} {b.stop}")

def runDocument (args : List Nat) : Option String := do
  let len :: rest := args | none
  let blocks ← spans rest
  pure ("gaps " ++ showSpans (gaps len blocks))

def runSplice (args : List Nat) : Option String := do
  let up :: down :: keep :: stopped :: resume :: n :: rest := args | none
  let (old, rest) ← blks n rest
  let m :: rest := rest | none
  let (fresh, rest) ← blks m rest
  if !rest.isEmpty then none
  let d : Int := (up : Int) - down
  let r := if stopped = 1 then some resume else none
  pure ("blocks " ++ showBlks (spliceBlocks old keep fresh r d))

def runStep (args : List Nat) : Option String := do
  let lines ← Model.decode args
  pure (Model.showStates (Model.trace lines))

def runEvents (args : List Nat) : Option String := do
  let lines ← Model.decode args
  pure (Model.showEventTrace lines)

def runBuild (args : List Nat) : Option String := do
  let n :: rest := args | none
  if rest.length != n then none
  pure ("tree " ++ Model.showForest (Model.buildText (rest.map Char.ofNat)))

def showPairs (ps : List (Nat × Nat)) : String :=
  String.intercalate " " (ps.map fun (a, b) => s!"{a} {b}")

def runLines (args : List Nat) : Option String := do
  let n :: rest := args | none
  if rest.length != n then none
  pure ("lines " ++ showPairs (Model.lineSpans (rest.map Char.ofNat) 0))

def runEdit (args : List Nat) : Option String := do
  let n :: rest := args | none
  let o := (rest.take n).map Char.ofNat
  let s :: oe :: m :: ins := rest.drop n | none
  if ins.length != m || o.length != n || !(decide (s ≤ oe) && decide (oe ≤ n)) then none
  let le := Model.edit o ⟨s, oe, ins.map Char.ofNat⟩
  pure ("edit " ++ showPairs (Model.spansOf 0 le.old) ++ " | " ++ showPairs (Model.spansOf 0 le.new))

def showInlineKind : Inline.InlineKind → String
  | .code => "code"
  | .math => "math"
  | .link => "link"
  | .autolink => "autolink"
  | .emailAutolink => "email"
  | .html => "html"
  | .tag => "tag"
  | .taskToken => "token"
  | .priority => "prio"
  | .emphasis => "em"
  | .strong => "strong"

def showInlineMarker : Option Inline.DelimChar → String
  | some .star => "*"
  | some .underscore => "_"
  | some .tilde => "~"
  | none => "-"

def showTarget (chars : List Char) (x : Inline.InlineSpan) : String :=
  if x.kind = .link then
    match Inline.linkTarget .correct chars (x.content.stop + 1) with
    | some (t, _) => s!" {t.start} {t.stop}"
    | none => " ERR"
  else ""

def showInlines (chars : List Char) (xs : List Inline.InlineSpan) : String :=
  String.intercalate " " (xs.map fun x =>
    s!"{showInlineKind x.kind} {x.span.start} {x.span.stop} {x.content.start} {x.content.stop} {showInlineMarker x.marker}{showTarget chars x}")

def runInline (args : List Nat) : Option String := do
  let tok :: n :: rest := args | none
  if rest.length != n then none
  let chars := rest.map Char.ofNat
  let res := Inline.scanInlines (tok != 0) chars
  pure (if res.isEmpty then "inlines" else "inlines " ++ showInlines chars res)

def classBit (b : Bool) : Char := if b then '1' else '0'

def classBits (c : Char) : String :=
  String.ofList [classBit (Inline.isInlineWhitespace c), classBit (Inline.isInlinePunct c),
    classBit (Inline.isLetter c), classBit (Inline.isTagChar c)]

def runClasses (args : List Nat) : Option String :=
  some (String.intercalate " " ("classes" :: args.map fun n => classBits (Char.ofNat n)))

def answer (line : String) : String :=
  match line.trimAscii.toString.splitOn " " |>.filter (· ≠ "") with
  | "D" :: rest => ((nums rest).bind runDocument).getD "ERR"
  | "S" :: rest => ((nums rest).bind runSplice).getD "ERR"
  | "T" :: rest => ((nums rest).bind runStep).getD "ERR"
  | "E" :: rest => ((nums rest).bind runEvents).getD "ERR"
  | "B" :: rest => ((nums rest).bind runBuild).getD "ERR"
  | "N" :: rest => ((nums rest).bind runLines).getD "ERR"
  | "G" :: rest => ((nums rest).bind runEdit).getD "ERR"
  | "I" :: rest => ((nums rest).bind runInline).getD "ERR"
  | "C" :: rest => ((nums rest).bind runClasses).getD "ERR"
  | _ => "ERR"

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  stdout.putStrLn (answer line)
  stdout.flush
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
