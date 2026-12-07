namespace StrataLinks

abbrev Bytes := List UInt8
abbrev Name := Bytes
abbrev Path := List Name

def newline : UInt8 := 10
def hash : UInt8 := 35
def dollar : UInt8 := 36
def percent : UInt8 := 37
def dot : UInt8 := 46
def slash : UInt8 := 47
def colon : UInt8 := 58
def lt : UInt8 := 60
def gt : UInt8 := 62
def backslash : UInt8 := 92
def backtick : UInt8 := 96

def isPunct (b : UInt8) : Bool :=
  (33 ≤ b && b ≤ 47) || (58 ≤ b && b ≤ 64) || (91 ≤ b && b ≤ 96) || (123 ≤ b && b ≤ 126)

def isAlpha (b : UInt8) : Bool := (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)

def isDigit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

def isSchemeByte (b : UInt8) : Bool := isAlpha b || isDigit b || b == 43 || b == 45 || b == dot

structure Volume where
  caseSensitive : Bool
  nfc : Name → Name
  folded : Name → Name

def Volume.key (v : Volume) (p : Path) : Path := p.map (if v.caseSensitive then v.nfc else v.folded)

def unescape : Bytes → Bytes
  | [] => []
  | [b] => [b]
  | b :: c :: rest =>
    if b == backslash && isPunct c then c :: unescape rest else b :: unescape (c :: rest)

def splitFragment : Bytes → Bytes × Bytes
  | [] => ([], [])
  | [b] => if b == hash then ([], [b]) else ([b], [])
  | b :: c :: rest =>
    if b == hash || (b == backslash && c == hash) then ([], b :: c :: rest)
    else if b == backslash && isPunct c then
      (b :: c :: (splitFragment rest).1, (splitFragment rest).2)
    else (b :: (splitFragment (c :: rest)).1, (splitFragment (c :: rest)).2)

def segments : Bytes → List Bytes
  | [] => [[]]
  | b :: rest =>
    if b == slash then [] :: segments rest
    else match segments rest with
      | [] => [[b]]
      | s :: ss => (b :: s) :: ss

def hexValue (b : UInt8) : Option UInt8 :=
  if isDigit b then some (b - 48)
  else if 65 ≤ b && b ≤ 70 then some (b - 55)
  else if 97 ≤ b && b ≤ 102 then some (b - 87)
  else none

def percentDecode : Bytes → Bytes
  | [] => []
  | [b] => [b]
  | [b, c] => [b, c]
  | b :: h :: l :: rest =>
    if b == percent then
      match hexValue h, hexValue l with
      | some x, some y => (x * 16 + y) :: percentDecode rest
      | _, _ => b :: percentDecode (h :: l :: rest)
    else b :: percentDecode (h :: l :: rest)

def hasScheme : Bytes → Bool
  | [] => false
  | b :: rest => isAlpha b && (rest.dropWhile isSchemeByte).head? == some colon

def walk (folder : Path) : List Bytes → Option Path
  | [] => none
  | s :: rest =>
    if s == [] || s == [dot] then walk folder rest
    else if s == [dot, dot] then
      if folder.isEmpty then none else walk folder.dropLast rest
    else if s.contains slash then none
    else if rest.isEmpty then some (folder ++ [s])
    else walk (folder ++ [s]) rest

def namesFile (p : Bytes) : Bool := !p.isEmpty && p.head? != some slash && !hasScheme p

def locate (src : Path) (raw : Bytes) : Option Path :=
  let p := unescape (splitFragment raw).1
  if namesFile p then walk src.dropLast ((segments p).map percentDecode) else none

def nameLe : Name → Name → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && nameLe as bs)

def pathLe : Path → Path → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then pathLe as bs else nameLe a b

def least : List Path → Option Path
  | [] => none
  | p :: ps => match least ps with
    | none => some p
    | some q => if pathLe p q then some p else some q

def pick (v : Volume) (files : List Path) (w : Path) : Option Path :=
  if files.contains w then some w else least (files.filter (fun p => v.key p == v.key w))

def resolve (v : Volume) (files : List Path) (src : Path) (raw : Bytes) : Option Path :=
  (locate src raw).bind (pick v files)

def needsEncoding (b : UInt8) : Bool :=
  b < 32 || b == 127 || [hash, dollar, percent, colon, lt, gt, backslash, backtick].contains b

def hexDigit (n : UInt8) : UInt8 := if n < 10 then 48 + n else 55 + n

def encodeName (n : Name) : Bytes :=
  n.flatMap (fun b => if needsEncoding b then [percent, hexDigit (b / 16), hexDigit (b % 16)] else [b])

def joinSegments : List Bytes → Bytes
  | [] => []
  | [s] => s
  | s :: rest => s ++ slash :: joinSegments rest

def relative : Path → Path → List Bytes
  | d :: ds, n :: m :: ns =>
    if d == n then relative ds (m :: ns)
    else List.replicate (ds.length + 1) [dot, dot] ++ (n :: m :: ns).map encodeName
  | ds, ns => List.replicate ds.length [dot, dot] ++ ns.map encodeName

def writeTarget (src dst : Path) : Bytes := joinSegments (relative src.dropLast dst)

def closeFragment : Bytes → Bytes
  | [] => []
  | [b] => if b == lt || b == gt || b == backslash then [backslash, b] else [b]
  | b :: c :: rest =>
    if b == backslash && isPunct c then b :: c :: closeFragment rest
    else if b == lt || b == gt then backslash :: b :: closeFragment (c :: rest)
    else b :: closeFragment (c :: rest)

def angleEnd : Bytes → Option Nat
  | [] => none
  | [b] => if b == gt then some 0 else none
  | b :: c :: rest =>
    if b == backslash && isPunct c then (angleEnd rest).map (· + 2)
    else if b == gt then some 0
    else if b == lt || b == newline then none
    else (angleEnd (c :: rest)).map (· + 1)

structure Move where
  old : Path
  new : Path
deriving DecidableEq, Repr

structure Change where
  before : List Path
  after : List Path
  moves : List Move
deriving DecidableEq, Repr

def moveAll (moves : List Move) (p : Path) : Path :=
  match moves.find? (fun m => m.old == p) with
  | some m => m.new
  | none => p

def Change.move (c : Change) (p : Path) : Path := moveAll c.moves p

def Change.reverse (c : Change) : Change :=
  ⟨c.after, c.before, c.moves.map (fun m => ⟨m.new, m.old⟩)⟩

def renames (files : List Path) (moves : List Move) : Change :=
  ⟨files, files.map (moveAll moves), moves⟩

def folderMoves (files : List Path) (old new : Path) : List Move :=
  (files.filter (fun p => old.isPrefixOf p && old.length < p.length)).map
    (fun p => ⟨p, new ++ p.drop old.length⟩)

structure Dest where
  angle : Bool
  raw : Bytes
deriving DecidableEq, Repr

def Dest.render (d : Dest) : Bytes := if d.angle then lt :: d.raw ++ [gt] else d.raw

def canonical (src dst : Path) (d : Dest) : Bool :=
  d.angle && d.raw == writeTarget src dst ++ (splitFragment d.raw).2

def written (src dst : Path) (d : Dest) : Dest :=
  ⟨true, writeTarget src dst ++ closeFragment (splitFragment d.raw).2⟩

def rewriteDest (v : Volume) (c : Change) (src : Path) (d : Dest) : Dest :=
  match resolve v c.before src d.raw with
  | none => d
  | some dst =>
    if !c.after.contains (c.move dst) then d
    else if !canonical src dst d && resolve v c.after (c.move src) d.raw == some (c.move dst) then d
    else written (c.move src) (c.move dst) d

structure LinkSpan where
  start : Nat
  stop : Nat
  angle : Bool
deriving DecidableEq, Repr

def LinkSpan.outerStart (s : LinkSpan) : Nat := if s.angle then s.start - 1 else s.start

def LinkSpan.outerStop (s : LinkSpan) : Nat := if s.angle then s.stop + 1 else s.stop

def slice (text : Bytes) (start stop : Nat) : Bytes := (text.drop start).take (stop - start)

def destAt (text : Bytes) (s : LinkSpan) : Dest := ⟨s.angle, slice text s.start s.stop⟩

def rebuild (text : Bytes) (pos : Nat) : List (LinkSpan × Dest) → Bytes
  | [] => text.drop pos
  | (s, d) :: rest => slice text pos s.outerStart ++ d.render ++ rebuild text s.outerStop rest

def respan (pos out : Nat) : List (LinkSpan × Dest) → List LinkSpan
  | [] => []
  | (s, d) :: rest =>
    let outer := out + (s.outerStart - pos)
    let start := if d.angle then outer + 1 else outer
    ⟨start, start + d.raw.length, d.angle⟩ :: respan s.outerStop (outer + d.render.length) rest

abbrev Scan := Bytes → List LinkSpan

structure File where
  path : Path
  text : Bytes
deriving DecidableEq, Repr

def newDests (scan : Scan) (v : Volume) (c : Change) (f : File) : List (LinkSpan × Dest) :=
  (scan f.text).map (fun s => (s, rewriteDest v c f.path (destAt f.text s)))

def rewriteFile (scan : Scan) (v : Volume) (c : Change) (f : File) : File :=
  ⟨c.move f.path, rebuild f.text 0 (newDests scan v c f)⟩

def linkTarget (scan : Scan) (v : Volume) (files : List Path) (f : File) (i : Nat) : Option Path :=
  (scan f.text)[i]?.bind (fun s => resolve v files f.path (destAt f.text s).raw)

def backlinks (scan : Scan) (v : Volume) (vault : List File) (dst : Path) : List (Path × Nat) :=
  vault.flatMap (fun f =>
    ((List.range (scan f.text).length).filter
      (fun i => linkTarget scan v (vault.map (·.path)) f i == some dst)).map (fun i => (f.path, i)))

end StrataLinks
