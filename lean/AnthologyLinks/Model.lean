namespace AnthologyLinks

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

def lowerAscii (b : UInt8) : UInt8 := if 65 ≤ b && b ≤ 90 then b + 32 else b

def startsWithWww (p : Bytes) : Bool := (p.take 4).map lowerAscii == [119, 119, 119, dot]

structure Location where
  above : Nat
  path : Path
deriving DecidableEq, Repr

def here (p : Path) : Location := ⟨0, p⟩

def Location.parent (l : Location) : Location :=
  if l.path.isEmpty then ⟨l.above + 1, []⟩ else ⟨l.above, l.path.dropLast⟩

def walk (folder : Location) : List Bytes → Option Location
  | [] => none
  | s :: rest =>
    if s == [] || s == [dot] then walk folder rest
    else if s == [dot, dot] then walk folder.parent rest
    else if s.contains slash then none
    else if rest.isEmpty then some ⟨folder.above, folder.path ++ [s]⟩
    else walk ⟨folder.above, folder.path ++ [s]⟩ rest

def namesFile (p : Bytes) : Bool :=
  !p.isEmpty && p.head? != some slash && !hasScheme p && !startsWithWww p

def locate (src : Path) (raw : Bytes) : Option Location :=
  let p := unescape (splitFragment raw).1
  if namesFile p then walk (here src.dropLast) ((segments p).map percentDecode) else none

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
  (locate src raw).bind (fun l => if l.above == 0 then pick v files l.path else none)

def needsEncoding (b : UInt8) : Bool :=
  b < 32 || b == 127 || [hash, dollar, percent, colon, lt, gt, backslash, backtick].contains b

def hexDigit (n : UInt8) : UInt8 := if n < 10 then 48 + n else 55 + n

def charLength (text : Bytes) : Nat :=
  ((text.toByteArray.utf8DecodeChar? 0).map Char.utf8Size).getD 0

def encodeFrom (inside : Nat) : Name → Bytes
  | [] => []
  | b :: rest =>
    let length := if inside == 0 then charLength (b :: rest) else inside
    (if length == 0 || needsEncoding b then [percent, hexDigit (b / 16), hexDigit (b % 16)] else [b]) ++
      encodeFrom (length - 1) rest

def encodeName (n : Name) : Bytes := encodeFrom 0 n

def joinSegments : List Bytes → Bytes
  | [] => []
  | [s] => s
  | s :: rest => s ++ slash :: joinSegments rest

def relative : Path → Path → List Bytes
  | d :: ds, n :: m :: ns =>
    if d == n then relative ds (m :: ns)
    else List.replicate (ds.length + 1) [dot, dot] ++ (n :: m :: ns).map encodeName
  | ds, ns => List.replicate ds.length [dot, dot] ++ ns.map encodeName

def asPath (p : Bytes) : Bytes := if startsWithWww p then dot :: slash :: p else p

def writeTarget (src : Path) (l : Location) : Bytes :=
  asPath (joinSegments (if l.above == 0 then relative src.dropLast l.path
    else List.replicate (src.dropLast.length + l.above) [dot, dot] ++ l.path.map encodeName))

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
  folders : List Move
deriving DecidableEq, Repr

def moveAll (moves : List Move) (p : Path) : Path :=
  match moves.find? (fun m => m.old == p) with
  | some m => m.new
  | none => p

def Change.move (c : Change) (p : Path) : Path := moveAll c.moves p

def Change.follow (c : Change) (p : Path) : Option Path :=
  match c.moves.find? (fun m => m.old == p) with
  | some m => if c.after.contains m.new then some m.new else none
  | none => if c.after.contains p && !c.moves.any (fun m => m.new == p) then some p else none

def ancestors (p : Path) : List Path :=
  (List.range p.length).filterMap (fun k => if k == 0 then none else some (p.take k))

def Change.knownFolders (c : Change) : List Path :=
  c.folders.map (·.old) ++ c.before.flatMap ancestors

def renamedFolder (v : Volume) (c : Change) (u : Path) : Option Path :=
  (pick v c.knownFolders u).bind (fun g =>
    (c.folders.find? (fun m => m.old == g)).map (·.new))

def carryFrom (v : Volume) (c : Change) (w : Path) : Nat → Path
  | 0 => w
  | n + 1 =>
    match renamedFolder v c (w.take (n + 1)) with
    | some new => new ++ w.drop (n + 1)
    | none => carryFrom v c w n

def carry (v : Volume) (c : Change) (l : Location) : Location :=
  if l.above == 0 then here (carryFrom v c l.path l.path.length) else l

def reverseMoves (moves : List Move) : List Move := moves.map (fun m => ⟨m.new, m.old⟩)

def Change.reverse (c : Change) : Change :=
  ⟨c.after, c.before, reverseMoves c.moves, reverseMoves c.folders⟩

def renames (files : List Path) (moves folders : List Move) : Change :=
  ⟨files, files.map (moveAll moves), moves, folders⟩

def inside (folder p : Path) : Bool := folder.isPrefixOf p && folder.length < p.length

def intoFolder (old new p : Path) : Move := ⟨p, new ++ p.drop old.length⟩

def folderMoves (files : List Path) (old new : Path) : List Move :=
  (files.filter (inside old)).map (intoFolder old new)

def renameFile (files : List Path) (old new : Path) : Change := renames files [⟨old, new⟩] []

def renameFolder (files : List Path) (old new : Path) : Change :=
  renames files (folderMoves files old new)
    ((old :: ((files.flatMap ancestors).filter (inside old)).eraseDups).map (intoFolder old new))

structure Dest where
  angle : Bool
  raw : Bytes
deriving DecidableEq, Repr

def Dest.render (d : Dest) : Bytes := if d.angle then lt :: d.raw ++ [gt] else d.raw

def canonical (src : Path) (l : Location) (d : Dest) : Bool :=
  d.angle && d.raw == writeTarget src l ++ (splitFragment d.raw).2

def written (src : Path) (l : Location) (d : Dest) : Dest :=
  ⟨true, writeTarget src l ++ closeFragment (splitFragment d.raw).2⟩

def names (v : Volume) (src : Path) (raw : Bytes) (l : Location) : Bool :=
  match locate src raw with
  | some m => m.above == l.above && v.key m.path == v.key l.path
  | none => false

def followed (v : Volume) (c : Change) (src : Path) (raw : Bytes) : Option (Path × Path) :=
  (resolve v c.before src raw).bind (fun dst => (c.follow dst).map (fun dst' => (dst, dst')))

def vacant (v : Volume) (c : Change) (src : Path) (raw : Bytes) : Option Location :=
  match resolve v c.before src raw with
  | some dst => if (c.follow dst).isSome then none else some (here dst)
  | none => locate src raw

def revise (src : Path) (was now : Location) (stillAims : Bool) (src' : Path) (d : Dest) : Dest :=
  if !canonical src was d && stillAims then d else written src' now d

def rewriteDest (v : Volume) (c : Change) (src : Path) (d : Dest) : Dest :=
  match followed v c src d.raw with
  | some (dst, dst') =>
    revise src (here dst) (here dst') (resolve v c.after (c.move src) d.raw == some dst')
      (c.move src) d
  | none =>
    match vacant v c src d.raw with
    | none => d
    | some l =>
      if c.move src == src then d
      else revise src l (carry v c l) (names v (c.move src) d.raw (carry v c l)) (c.move src) d

structure LinkSpan where
  start : Nat
  stop : Nat
  angle : Bool
deriving DecidableEq, Repr

def LinkSpan.outerStart (s : LinkSpan) : Nat := if s.angle then s.start - 1 else s.start

def LinkSpan.outerStop (s : LinkSpan) : Nat := if s.angle then s.stop + 1 else s.stop

def slice (text : Bytes) (start stop : Nat) : Bytes := (text.drop start).take (stop - start)

def destAt (text : Bytes) (s : LinkSpan) : Dest := ⟨s.angle, slice text s.start s.stop⟩

def spanLe (s t : LinkSpan) : Bool :=
  s.start < t.start ||
    (s.start == t.start && (s.stop < t.stop || (s.stop == t.stop && (!s.angle || t.angle))))

def insertSpan (s : LinkSpan) : List LinkSpan → List LinkSpan
  | [] => [s]
  | t :: rest =>
    if spanLe s t then s :: t :: rest
    else t :: insertSpan s rest

def sortSpans : List LinkSpan → List LinkSpan
  | [] => []
  | s :: rest => insertSpan s (sortSpans rest)

def rebuild (text : Bytes) (pos : Nat) : List (LinkSpan × Dest) → Bytes
  | [] => text.drop pos
  | (s, d) :: rest => slice text pos s.outerStart ++ d.render ++ rebuild text s.outerStop rest

def respan (pos out : Nat) : List (LinkSpan × Dest) → List LinkSpan
  | [] => []
  | (s, d) :: rest =>
    let outer := out + (s.outerStart - pos)
    let start := if d.angle then outer + 1 else outer
    ⟨start, start + d.raw.length, d.angle⟩ :: respan s.outerStop (outer + d.render.length) rest

def angleSafe (raw : Bytes) : Bool := angleEnd (raw ++ [gt]) == some raw.length

def destOk (d : Dest) : Bool :=
  if d.angle then angleSafe d.raw else !d.raw.contains newline && d.raw.head? != some lt

def spansOk (text : Bytes) (pos : Nat) : List LinkSpan → Bool
  | [] => pos ≤ text.length
  | s :: rest =>
    pos ≤ s.outerStart && s.start ≤ s.stop && s.outerStop ≤ text.length &&
    (!s.angle ||
      (1 ≤ s.start && text[s.start - 1]? == some lt && text[s.stop]? == some gt)) &&
    destOk (destAt text s) && spansOk text s.outerStop rest

abbrev Scan := Bytes → List LinkSpan

def linksOf (scan : Scan) (text : Bytes) : List LinkSpan := sortSpans (scan text)

structure Note where
  path : Path
  text : Bytes
  indexed : Option Bytes
  onlineOnly : Bool
deriving DecidableEq, Repr

inductive Skip where
  | contentChanged
  | linksWouldChange
  | noteMissing
  | onlineOnly
deriving DecidableEq, Repr

inductive Outcome where
  | unchanged
  | rewritten (text : Bytes)
  | skipped (why : Skip)
deriving DecidableEq, Repr

def newDests (scan : Scan) (v : Volume) (c : Change) (n : Note) : List (LinkSpan × Dest) :=
  (linksOf scan n.text).map (fun s => (s, rewriteDest v c n.path (destAt n.text s)))

def newText (scan : Scan) (v : Volume) (c : Change) (n : Note) : Bytes :=
  rebuild n.text 0 (newDests scan v c n)

def needsEdit (scan : Scan) (v : Volume) (c : Change) (n : Note) : Bool :=
  (newDests scan v c n).any (fun e => e.2 != destAt n.text e.1)

def linksSurvive (scan : Scan) (v : Volume) (c : Change) (n : Note) : Bool :=
  spansOk n.text 0 (linksOf scan n.text) &&
    linksOf scan (newText scan v c n) == respan 0 0 (newDests scan v c n)

def inUndoRecord (c : Change) (n : Note) : Bool := n.indexed.isSome && (c.follow n.path).isSome

def inRenameScope (c : Change) (n : Note) : Bool := c.before.contains n.path && inUndoRecord c n

def plan (scan : Scan) (v : Volume) (c : Change) (n : Note) : Outcome :=
  if !inRenameScope c n || !needsEdit scan v c n then .unchanged
  else if n.onlineOnly then .skipped .onlineOnly
  else if n.indexed != some n.text then .skipped .contentChanged
  else if linksSurvive scan v c n then .rewritten (newText scan v c n)
  else .skipped .linksWouldChange

def Note.settle (c : Change) (n : Note) : Outcome → Note
  | .rewritten text => { n with path := c.move n.path, text := text, indexed := some text }
  | _ => { n with path := c.move n.path }

structure Edit where
  old : Path
  new : Path
  was : Bytes
  wrote : Bytes
deriving DecidableEq, Repr

structure Stray where
  note : Path
  target : Bytes
  withoutRename : Option Path
deriving DecidableEq, Repr

structure Result where
  notes : List Note
  skipped : List (Path × Skip)
  edits : List Edit
  strays : List Stray
deriving DecidableEq, Repr

def skipOf (c : Change) (n : Note) : Outcome → Option (Path × Skip)
  | .skipped why => some (c.move n.path, why)
  | _ => none

def editOf (c : Change) (n : Note) : Outcome → Option Edit
  | .rewritten text => some ⟨n.path, c.move n.path, n.text, text⟩
  | _ => none

def undoPath (v : Volume) (c : Change) (p : Path) : Path :=
  match c.moves.find? (fun m => m.new == p) with
  | some m => m.old
  | none =>
    if c.before.contains p && c.follow p == some p then p
    else (carry v c.reverse (here p)).path

def linkTarget (scan : Scan) (v : Volume) (files : List Path) (n : Note) (i : Nat) : Option Path :=
  (linksOf scan n.text)[i]?.bind (fun s => resolve v files n.path (destAt n.text s).raw)

def strays (scan : Scan) (v : Volume) (c : Change) (files : List Path) (n : Note)
    (files' : List Path) (n' : Note) : List Stray :=
  (linksOf scan n.text).zipIdx.filterMap (fun e =>
    (linkTarget scan v files n e.2).bind (fun dst =>
      if linkTarget scan v files' n' e.2 == some (undoPath v c dst) then none
      else some ⟨n.path, (destAt n.text e.1).raw, linkTarget scan v files' n' e.2⟩))

def rewriteVault (scan : Scan) (v : Volume) (c : Change) (notes : List Note) : Result :=
  ⟨notes.map (fun n => n.settle c (plan scan v c n)),
    notes.filterMap (fun n => skipOf c n (plan scan v c n)),
    notes.filterMap (fun n => editOf c n (plan scan v c n)),
    (notes.filter (inUndoRecord c)).flatMap (fun n =>
      strays scan v c c.after (n.settle c (plan scan v c n)) c.before n)⟩

def returns (v : Volume) (c : Change) (p : Path) : Bool :=
  c.before.contains (undoPath v c p) && c.follow (undoPath v c p) == some p

def blocks (v : Volume) (c : Change) (p q : Path) : Bool :=
  p != q && (undoPath v c p != p || undoPath v c q != q) && !(returns v c p && returns v c q) &&
    (v.key (undoPath v c p)).isPrefixOf (v.key (undoPath v c q))

def Edit.intact (e : Edit) (n : Note) : Bool :=
  e.new == n.path && e.wrote == n.text && !n.onlineOnly

def undoNote (v : Volume) (c : Change) (edits : List Edit) (n : Note) : Note :=
  match edits.find? (fun e => e.intact n) with
  | some e =>
    { n with path := undoPath v c n.path, text := e.was, indexed := n.indexed.map (fun _ => e.was) }
  | none => { n with path := undoPath v c n.path }

def undoSkip (notes : List Note) (e : Edit) : Option (Path × Skip) :=
  if notes.any e.intact then none
  else if notes.any (fun n => n.path == e.new && n.onlineOnly) then some (e.old, .onlineOnly)
  else if notes.any (fun n => n.path == e.new) then some (e.old, .contentChanged)
  else some (e.old, .noteMissing)

structure Undone where
  files : List Path
  notes : List Note
  skipped : List (Path × Skip)
  broken : List Path
deriving DecidableEq, Repr

def newlyStray (recorded lost : List Stray) : Bool :=
  lost.any (fun s => recorded.count s < lost.count s)

def breaksLinks (scan : Scan) (v : Volume) (c : Change) (edits : List Edit) (recorded : List Stray)
    (visible visible' : List Path) (n : Note) : Bool :=
  n.indexed.isSome && visible.contains n.path &&
    newlyStray recorded (strays scan v c visible n visible' (undoNote v c edits n))

def undo (scan : Scan) (v : Volume) (c : Change) (edits : List Edit) (recorded : List Stray)
    (files visible visible' : List Path) (notes : List Note) : Option Undone :=
  if files.any (fun p => files.any (blocks v c p)) then none
  else some ⟨files.map (undoPath v c), notes.map (undoNote v c edits),
    edits.filterMap (undoSkip notes),
    (notes.filter (breaksLinks scan v c edits recorded visible visible')).map (fun n =>
      undoPath v c n.path)⟩

def backlinks (scan : Scan) (v : Volume) (visible : List Path) (notes : List Note) (dst : Path) :
    List (Path × Nat) :=
  if notes.any (fun n => n.path == dst) then
    notes.flatMap (fun n =>
      ((List.range (linksOf scan n.text).length).filter
        (fun i => linkTarget scan v visible n i == some dst)).map (fun i => (n.path, i)))
  else []

end AnthologyLinks
