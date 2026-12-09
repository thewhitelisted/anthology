import AnthologyLinks.Model

namespace AnthologyLinks

abbrev Locator := Path → Bytes → Option Location
abbrev Resolver := Volume → List Path → Path → Bytes → Option Path
abbrev Writer := Path → Location → Bytes
abbrev Mover := List Move → Path → Path
abbrev Follower := Change → Path → Option Path
abbrev Carrier := Volume → Change → Location → Location
abbrev FolderRenamer := List Path → Path → Path → Change
abbrev DestRewriter := Volume → Change → Path → Dest → Dest
abbrev Planner := Scan → Volume → Change → Note → Outcome
abbrev VaultRewriter := Scan → Volume → Change → List Note → Result
abbrev Returner := Volume → Change → Path → Path
abbrev Undoer :=
  Scan → Volume → Change → List Edit → List Stray → List Path → List Path → List Path → List Note →
    Option Undone
abbrev BacklinkFinder := Scan → Volume → List Path → List Note → Path → List (Path × Nat)

def nameOk (n : Name) : Bool := n != [] && n != [dot] && n != [dot, dot] && !n.contains slash

def pathOk (p : Path) : Bool := !p.isEmpty && p.all nameOk

def fragmentOk (frag : Bytes) : Bool :=
  frag.isEmpty || [hash].isPrefixOf frag || [backslash, hash].isPrefixOf frag

def relativeTarget (raw : Bytes) : Bool := namesFile (unescape (splitFragment raw).1)

inductive Form where
  | plain
  | escaped
  | upperHex
  | lowerHex
deriving DecidableEq, Repr

def lowerHexDigit (n : UInt8) : UInt8 := if n < 10 then 48 + n else 87 + n

def spellByte : UInt8 × Form → Bytes
  | (b, .plain) => [b]
  | (b, .escaped) => [backslash, b]
  | (b, .upperHex) => [percent, hexDigit (b / 16), hexDigit (b % 16)]
  | (b, .lowerHex) => [percent, lowerHexDigit (b / 16), lowerHexDigit (b % 16)]

abbrev Spelling := List (UInt8 × Form)

def Spelling.name (s : Spelling) : Name := s.map (·.1)

def Spelling.bytes (s : Spelling) : Bytes := s.flatMap spellByte

def startsWithHexPair : Bytes → Bool
  | h :: l :: _ => (hexValue h).isSome && (hexValue l).isSome
  | _ => false

def formOk (b : UInt8) (f : Form) (next : Bytes) : Bool :=
  match f with
  | .plain =>
    b != hash && (b != percent || !startsWithHexPair (unescape next)) &&
      (b != backslash || !next.head?.any isPunct)
  | .escaped => isPunct b && b != hash && (b != percent || !startsWithHexPair (unescape next))
  | .upperHex => true
  | .lowerHex => true

def Spelling.readsAsName : Spelling → Bytes → Bool
  | [], _ => true
  | (b, f) :: rest, after =>
    formOk b f (Spelling.bytes rest ++ after) && Spelling.readsAsName rest after

def Spelling.names (s : Spelling) (after : Bytes) : Bool := s.readsAsName after && nameOk s.name

def climb : Nat → Bytes
  | 0 => []
  | n + 1 => dot :: dot :: slash :: climb n

def AnySpellingNamesTheFile (l : Locator) : Prop :=
  ∀ (folder : Path) (note : Name) (s : Spelling) (frag : Bytes), fragmentOk frag = true →
    s.names frag = true →
    l (folder ++ [note]) (dot :: slash :: s.bytes ++ frag) = some (here (folder ++ [s.name])) ∧
    (relativeTarget (s.bytes ++ frag) = true →
      l (folder ++ [note]) (s.bytes ++ frag) = some (here (folder ++ [s.name])))

def FoldersAreWalked (l : Locator) : Prop :=
  ∀ (folder : Path) (x note : Name) (s : Spelling) (raw : Bytes),
    (relativeTarget raw = true →
      l (folder ++ [note]) (dot :: slash :: raw) = l (folder ++ [note]) raw) ∧
    l (folder ++ [note]) (dot :: slash :: slash :: raw) = l (folder ++ [note]) (dot :: slash :: raw) ∧
    (s.readsAsName (slash :: raw) = true → s.name = [dot] →
      l (folder ++ [note]) (s.bytes ++ slash :: raw) = l (folder ++ [note]) (dot :: slash :: raw)) ∧
    (s.readsAsName (slash :: raw) = true → s.name = [dot, dot] →
      l (folder ++ [note]) (s.bytes ++ slash :: raw) =
        l (folder ++ [note]) (dot :: dot :: slash :: raw)) ∧
    l (folder ++ [x, note]) (dot :: dot :: slash :: raw) =
      l (folder ++ [note]) (dot :: slash :: raw) ∧
    (s.names (slash :: raw) = true → relativeTarget (s.bytes ++ slash :: raw) = true →
      l (folder ++ [note]) (s.bytes ++ slash :: raw) =
        l (folder ++ [s.name, note]) (dot :: slash :: raw))

def OutsideTargetsAreNamed (l : Locator) : Prop :=
  ∀ (folder : Path) (note : Name) (n : Nat) (raw : Bytes), 0 < folder.length + n →
    l (folder ++ [note]) (climb (folder.length + n) ++ raw) =
      (l [note] (dot :: slash :: raw)).map (fun m => ⟨m.above + n, m.path⟩)

def EscapesAreTransparent (l : Locator) : Prop :=
  ∀ (src : Path) (raw raw' : Bytes), unescape raw = unescape raw' → l src raw = l src raw'

def NeverLeavesVault (r : Resolver) : Prop :=
  ∀ (v : Volume) (files : List Path) (src : Path) (n : Nat) (rest : Bytes), src ≠ [] →
    src.length ≤ n → r v files src (climb n ++ rest) = none

def startsFragment (frag : Bytes) : Prop := frag = [] ∨ frag.head? = some hash

inductive NotAFile : Bytes → Prop
  | empty : NotAFile []
  | fragment (rest : Bytes) : NotAFile (hash :: rest)
  | absolute (rest : Bytes) : NotAFile (slash :: rest)
  | url (a : UInt8) (scheme rest : Bytes) (ha : isAlpha a = true)
      (hs : scheme.all isSchemeByte = true) : NotAFile (a :: scheme ++ colon :: rest)
  | web (x y z : UInt8) (rest : Bytes) (h : ∀ w ∈ [x, y, z], w = 87 ∨ w = 119) :
      NotAFile (x :: y :: z :: dot :: rest)
  | folder (p frag : Bytes) (hp : p.contains hash = false) (hf : startsFragment frag) :
      NotAFile (p ++ slash :: frag)
  | dots (p name frag : Bytes) (hp : p.contains hash = false) (hs : p = [] ∨ p.getLast? = some slash)
      (hn : percentDecode name = [dot] ∨ percentDecode name = [dot, dot])
      (hf : startsFragment frag) : NotAFile (p ++ name ++ frag)
  | encodedSlash (p rest : Bytes) (f : UInt8) (hp : p.contains hash = false)
      (hf : f = 70 ∨ f = 102) : NotAFile (p ++ percent :: 50 :: f :: rest)

def EveryOtherTargetIsAPath (l : Locator) : Prop :=
  ∀ (src : Path) (raw : Bytes), l src raw = none ↔ NotAFile (unescape raw)

def NonFilesNeverResolve (r : Resolver) : Prop :=
  ∀ (v : Volume) (files : List Path) (src : Path) (raw : Bytes), NotAFile (unescape raw) →
    r v files src raw = none

def Best (v : Volume) (files : List Path) (w dst : Path) : Prop :=
  dst ∈ files ∧
    (v.caseSensitive = true → dst.map v.nfc = w.map v.nfc) ∧
    (v.caseSensitive = false → dst.map v.folded = w.map v.folded) ∧
    (w ∈ files → dst = w) ∧
    (w ∉ files → ∀ q ∈ files, v.key q = v.key w → pathLe dst q = true)

instance (v : Volume) (files : List Path) (w dst : Path) : Decidable (Best v files w dst) := by
  unfold Best
  infer_instance

def ResolvesToBestMatch (r : Resolver) : Prop :=
  ∀ (v : Volume) (files : List Path) (src : Path) (raw : Bytes) (dst : Path),
    r v files src raw = some dst ↔ ∃ w, locate src raw = some (here w) ∧ Best v files w dst

def DiscoveryOrderIrrelevant (r : Resolver) : Prop :=
  ∀ (v : Volume) (files files' : List Path) (src : Path) (raw : Bytes),
    (∀ p, p ∈ files ↔ p ∈ files') → r v files src raw = r v files' src raw

def NarrowerSetAgrees (r : Resolver) : Prop :=
  ∀ (v : Volume) (visible indexed : List Path) (src : Path) (raw : Bytes) (dst : Path),
    (∀ p ∈ indexed, p ∈ visible) → r v visible src raw = some dst → dst ∈ indexed →
    r v indexed src raw = some dst

def locationOk (l : Location) : Bool := pathOk l.path

def WrittenTargetNamesLocation (w : Writer) : Prop :=
  ∀ (src : Path) (l : Location) (frag : Bytes), locationOk l = true → fragmentOk frag = true →
    locate src (w src l ++ frag) = some l

def WrittenTargetResolves (w : Writer) : Prop :=
  ∀ (v : Volume) (files : List Path) (src dst : Path) (frag : Bytes), pathOk dst = true →
    dst ∈ files → fragmentOk frag = true →
    resolve v files src (w src (here dst) ++ frag) = some dst

def WrittenTargetReadsBack (w : Writer) : Prop :=
  ∀ (src : Path) (l : Location) (frag rest : Bytes), angleSafe frag = true →
    angleEnd (w src l ++ frag ++ gt :: rest) = some (w src l ++ frag).length

def WrittenTargetIsShortest (w : Writer) : Prop :=
  (∀ (shared up down : Path) (note : Name), down ≠ [] →
    (up.head? ≠ down.head? ∨ down.length = 1) →
    w (shared ++ up ++ [note]) (here (shared ++ down)) =
      asPath (climb up.length ++ joinSegments (down.map encodeName))) ∧
  (∀ (folder p : Path) (note : Name) (n : Nat), p ≠ [] →
    w (folder ++ [note]) ⟨n + 1, p⟩ =
      climb (folder.length + n + 1) ++ joinSegments (p.map encodeName))

def MovesApplyAsASet (m : Mover) : Prop :=
  ∀ (moves : List Move), (moves.map (·.old)).Nodup →
    (∀ x ∈ moves, m moves x.old = x.new) ∧
    (∀ p, (∀ x ∈ moves, x.old ≠ p) → m moves p = p)

def FollowsTheFile (f : Follower) : Prop :=
  ∀ (c : Change), (c.moves.map (·.old)).Nodup →
    (∀ x ∈ c.moves, f c x.old = if x.new ∈ c.after then some x.new else none) ∧
    (∀ p, (∀ x ∈ c.moves, x.old ≠ p) →
      f c p = if p ∈ c.after ∧ ∀ x ∈ c.moves, x.new ≠ p then some p else none)

def CarriedByDeepestRenamedFolder (k : Carrier) : Prop :=
  ∀ (v : Volume) (c : Change), (c.folders.map (·.old)).Nodup →
    (∀ l, l.above ≠ 0 → k v c l = l) ∧
    (∀ w, ∀ g ∈ c.folders, ∀ n, 0 < n → n ≤ w.length →
      pick v c.knownFolders (w.take n) = some g.old →
      (∀ j, n < j → j ≤ w.length → ∀ h ∈ c.folders,
        pick v c.knownFolders (w.take j) ≠ some h.old) →
      k v c (here w) = here (g.new ++ w.drop n)) ∧
    (∀ w, (∀ j, 0 < j → j ≤ w.length → ∀ h ∈ c.folders,
        pick v c.knownFolders (w.take j) ≠ some h.old) →
      k v c (here w) = here w)

def under (v : Volume) (folder p : Path) : Bool := (v.key folder).isPrefixOf (v.key p)

structure RenameOk (v : Volume) (c : Change) : Prop where
  beforeNodup : c.before.Nodup
  afterNodup : c.after.Nodup
  oldsNodup : (c.moves.map (·.old)).Nodup
  oldsExist : ∀ m ∈ c.moves, m.old ∈ c.before
  afterIsMoved : c.after.Perm (c.before.map c.move)
  beforePaths : ∀ p ∈ c.before, pathOk p = true
  afterPaths : ∀ p ∈ c.after, pathOk p = true
  folderOldsNodup : (c.folders.map (·.old)).Nodup
  folderNewsNodup : (c.folders.map (·.new)).Nodup
  folderPaths : ∀ g ∈ c.folders, pathOk g.old = true ∧ pathOk g.new = true
  foldersFresh : ∀ g ∈ c.folders, ∀ p ∈ c.before, c.follow p = some p → under v g.new p = false

instance (v : Volume) (c : Change) : Decidable (RenameOk v c) :=
  decidable_of_iff
    ((c.before.Nodup ∧ c.after.Nodup ∧ (c.moves.map (·.old)).Nodup ∧
      (∀ m ∈ c.moves, m.old ∈ c.before) ∧ c.after.Perm (c.before.map c.move)) ∧
      (∀ p ∈ c.before, pathOk p = true) ∧ (∀ p ∈ c.after, pathOk p = true) ∧
      (c.folders.map (·.old)).Nodup ∧ (c.folders.map (·.new)).Nodup ∧
      (∀ g ∈ c.folders, pathOk g.old = true ∧ pathOk g.new = true) ∧
      (∀ g ∈ c.folders, ∀ p ∈ c.before, c.follow p = some p → under v g.new p = false))
    ⟨fun ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, h10, h11⟩ =>
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩,
      fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ =>
        ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, h10, h11⟩⟩

structure FolderRenameOk (v : Volume) (files : List Path) (old new : Path) : Prop where
  filesNodup : files.Nodup
  filePaths : ∀ p ∈ files, pathOk p = true
  oldPath : pathOk old = true
  newPath : pathOk new = true
  differ : old ≠ new
  fresh : ∀ p ∈ files, under v new p = true → inside old p = true

instance (v : Volume) (files : List Path) (old new : Path) :
    Decidable (FolderRenameOk v files old new) :=
  decidable_of_iff
    (files.Nodup ∧ (∀ p ∈ files, pathOk p = true) ∧ pathOk old = true ∧ pathOk new = true ∧
      old ≠ new ∧ (∀ p ∈ files, under v new p = true → inside old p = true))
    ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩,
      fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩

def FolderRenameMovesEveryFile (e : FolderRenamer) : Prop :=
  ∀ (v : Volume) (files : List Path) (old new : Path), FolderRenameOk v files old new →
    RenameOk v (e files old new) ∧ (e files old new).before.Perm files ∧
    (∀ p ∈ files, (e files old new).move p =
      if inside old p then new ++ p.drop old.length else p) ∧
    (∀ rest, (carry v (e files old new) (here (old ++ rest))).above = 0 ∧
      v.key (carry v (e files old new) (here (old ++ rest))).path = v.key (new ++ rest)) ∧
    (∀ w, under v old w = false → carry v (e files old new) (here w) = here w)

structure WellFormed (c : Change) : Prop where
  beforePaths : ∀ p ∈ c.before, pathOk p = true
  afterPaths : ∀ p ∈ c.after, pathOk p = true
  movePaths : ∀ m ∈ c.moves, pathOk m.old = true ∧ pathOk m.new = true
  folderPaths : ∀ g ∈ c.folders, pathOk g.old = true ∧ pathOk g.new = true

instance (c : Change) : Decidable (WellFormed c) :=
  decidable_of_iff
    ((∀ p ∈ c.before, pathOk p = true) ∧ (∀ p ∈ c.after, pathOk p = true) ∧
      (∀ m ∈ c.moves, pathOk m.old = true ∧ pathOk m.new = true) ∧
      (∀ g ∈ c.folders, pathOk g.old = true ∧ pathOk g.new = true))
    ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

def RenameKeepsTarget (r : DestRewriter) : Prop :=
  ∀ (v : Volume) (c : Change) (src : Path) (d : Dest) (dst dst' : Path), WellFormed c →
    resolve v c.before src d.raw = some dst → c.follow dst = some dst' →
    resolve v c.after (c.move src) (r v c src d).raw = some dst'

def MovedNoteKeepsVacantLocation (r : DestRewriter) : Prop :=
  ∀ (v : Volume) (c : Change) (src : Path) (d : Dest) (l : Location), WellFormed c →
    pathOk src = true → c.move src ≠ src → vacant v c src d.raw = some l →
    names v (c.move src) (r v c src d).raw (carry v c l) = true

def UnmovedNoteLeavesVacantLinks (r : DestRewriter) : Prop :=
  ∀ (v : Volume) (c : Change) (src : Path) (d : Dest), c.move src = src →
    followed v c src d.raw = none → r v c src d = d

def NonFilesUntouched (r : DestRewriter) : Prop :=
  ∀ (v : Volume) (c : Change) (src : Path) (d : Dest), NotAFile (unescape d.raw) →
    r v c src d = d

def DanglingCapturedOnlyByArrival (r : DestRewriter) : Prop :=
  ∀ (v : Volume) (c : Change) (src : Path) (d : Dest) (dst : Path), WellFormed c →
    pathOk src = true →
    (∀ g ∈ c.folders, ∀ p ∈ c.before, c.follow p = some p → under v g.new p = false) →
    resolve v c.before src d.raw = none →
    resolve v c.after (c.move src) (r v c src d).raw = some dst →
    ¬ (dst ∈ c.before ∧ c.follow dst = some dst)

inductive Aim (v : Volume) (c : Change) (src : Path) (raw : Bytes) : Location → Location → Bool → Prop
  | file (dst dst' : Path) (hr : resolve v c.before src raw = some dst)
      (hf : c.follow dst = some dst') :
      Aim v c src raw (here dst) (here dst') (resolve v c.after (c.move src) raw == some dst')
  | location (l : Location) (hm : c.move src ≠ src) (hl : vacant v c src raw = some l) :
      Aim v c src raw l (carry v c l) (names v (c.move src) raw (carry v c l))

def EditedOnlyWhenNeeded (r : DestRewriter) : Prop :=
  ∀ (v : Volume) (c : Change) (src : Path) (d : Dest), WellFormed c → pathOk src = true →
    destOk d = true →
    (r v c src d ≠ d ↔ ∃ was now stillAims, Aim v c src d.raw was now stillAims ∧
      if canonical src was d then writeTarget (c.move src) now ≠ writeTarget src was
      else stillAims = false)

def EditedLinkIsCanonical (r : DestRewriter) : Prop :=
  ∀ (v : Volume) (c : Change) (src : Path) (d : Dest) (was now : Location) (stillAims : Bool),
    destOk d = true → Aim v c src d.raw was now stillAims →
    (canonical src was d = true ∨ r v c src d ≠ d) →
    canonical (c.move src) now (r v c src d) = true

def FragmentKept (r : DestRewriter) : Prop :=
  ∀ (v : Volume) (c : Change) (src : Path) (d : Dest), destOk d = true →
    (angleSafe (splitFragment d.raw).2 = true →
      (splitFragment (r v c src d).raw).2 = (splitFragment d.raw).2) ∧
    (d.angle = true → (splitFragment (r v c src d).raw).2 = (splitFragment d.raw).2) ∧
    unescape (splitFragment (r v c src d).raw).2 = unescape (splitFragment d.raw).2

def RewrittenDestinationReadsBack (r : DestRewriter) : Prop :=
  ∀ (v : Volume) (c : Change) (src : Path) (d : Dest), destOk d = true →
    destOk (r v c src d) = true

def Settled (c : Change) (p : Path) : Prop := p ∈ c.before ∧ c.follow p = some p

instance (c : Change) (p : Path) : Decidable (Settled c p) :=
  inferInstanceAs (Decidable (p ∈ c.before ∧ c.follow p = some p))

def UnaffectedUntouched (r : DestRewriter) : Prop :=
  ∀ (v : Volume) (c : Change) (src : Path) (d : Dest), destOk d = true → c.move src = src →
    (∀ w, locate src d.raw = some (here w) →
      ∀ p, p ∈ c.before ∨ p ∈ c.after → v.key p = v.key w → Settled c p) →
    r v c src d = d

def outside (text : Bytes) (pos : Nat) : List LinkSpan → List Bytes
  | [] => [text.drop pos]
  | s :: rest => slice text pos s.outerStart :: outside text s.outerStop rest

def weave : List Bytes → List Bytes → Bytes
  | [], _ => []
  | p :: ps, [] => p ++ weave ps []
  | p :: ps, d :: ds => p ++ d ++ weave ps ds

def OnlyDestinationsChange (pl : Planner) : Prop :=
  ∀ (scan : Scan) (v : Volume) (c : Change) (n : Note) (text : Bytes),
    pl scan v c n = .rewritten text →
    n.text = weave (outside n.text 0 (linksOf scan n.text))
      ((linksOf scan n.text).map (fun s => (destAt n.text s).render)) ∧
    text = weave (outside n.text 0 (linksOf scan n.text))
      ((linksOf scan n.text).map (fun s => (rewriteDest v c n.path (destAt n.text s)).render))

def RewrittenLinksReadBack (pl : Planner) : Prop :=
  ∀ (scan : Scan) (v : Volume) (c : Change) (n : Note) (text : Bytes),
    pl scan v c n = .rewritten text →
    (linksOf scan text).map (destAt text) =
      (linksOf scan n.text).map (fun s => rewriteDest v c n.path (destAt n.text s))

def isUtf8 (text : Bytes) : Bool := text.toByteArray.validateUTF8

def RewrittenTextIsUtf8 (pl : Planner) : Prop :=
  ∀ (scan : Scan) (v : Volume) (c : Change) (n : Note) (text : Bytes), isUtf8 n.text = true →
    (∀ s ∈ linksOf scan n.text, isUtf8 (destAt n.text s).raw = true) →
    pl scan v c n = .rewritten text → isUtf8 text = true

def EveryLinkSettled (scan : Scan) (v : Volume) (c : Change) (n : Note) : Prop :=
  ∀ s ∈ linksOf scan n.text, rewriteDest v c n.path (destAt n.text s) = destAt n.text s

def LinksReadBack (scan : Scan) (v : Volume) (c : Change) (n : Note) : Prop :=
  spansOk n.text 0 (linksOf scan n.text) = true ∧
  spansOk (newText scan v c n) 0 (linksOf scan (newText scan v c n)) = true ∧
  outside (newText scan v c n) 0 (linksOf scan (newText scan v c n)) =
    outside n.text 0 (linksOf scan n.text) ∧
  (linksOf scan (newText scan v c n)).map (destAt (newText scan v c n)) =
    (linksOf scan n.text).map (fun s => rewriteDest v c n.path (destAt n.text s))

instance (scan : Scan) (v : Volume) (c : Change) (n : Note) :
    Decidable (LinksReadBack scan v c n) := by
  unfold LinksReadBack
  infer_instance

def InUndoRecord (c : Change) (n : Note) : Prop := n.indexed ≠ none ∧ c.follow n.path ≠ none

instance (c : Change) (n : Note) : Decidable (InUndoRecord c n) :=
  inferInstanceAs (Decidable (n.indexed ≠ none ∧ c.follow n.path ≠ none))

def InRenameScope (c : Change) (n : Note) : Prop :=
  n.indexed ≠ none ∧ n.path ∈ c.before ∧ c.follow n.path ≠ none

instance (c : Change) (n : Note) : Decidable (InRenameScope c n) :=
  inferInstanceAs (Decidable (n.indexed ≠ none ∧ n.path ∈ c.before ∧ c.follow n.path ≠ none))

def OutcomeIsJustified (pl : Planner) : Prop :=
  ∀ (scan : Scan) (v : Volume) (c : Change) (n : Note),
    (pl scan v c n = .unchanged ↔ ¬ InRenameScope c n ∨ EveryLinkSettled scan v c n) ∧
    (pl scan v c n = .skipped .contentChanged ↔
      InRenameScope c n ∧ ¬ EveryLinkSettled scan v c n ∧ n.onlineOnly = false ∧
        n.indexed ≠ some n.text) ∧
    (pl scan v c n = .skipped .linksWouldChange ↔
      InRenameScope c n ∧ ¬ EveryLinkSettled scan v c n ∧ n.onlineOnly = false ∧
        n.indexed = some n.text ∧ ¬ LinksReadBack scan v c n) ∧
    (pl scan v c n = .skipped .onlineOnly ↔
      InRenameScope c n ∧ ¬ EveryLinkSettled scan v c n ∧ n.onlineOnly = true) ∧
    pl scan v c n ≠ .skipped .noteMissing

def renamedNote (scan : Scan) (v : Volume) (c : Change) (n : Note) : Note :=
  match plan scan v c n with
  | .rewritten text => { n with path := c.move n.path, text := text, indexed := some text }
  | _ => { n with path := c.move n.path }

def WholeVaultAfterRename (r : VaultRewriter) : Prop :=
  ∀ (scan : Scan) (v : Volume) (c : Change) (notes : List Note),
    (r scan v c notes).notes.Perm (notes.map (renamedNote scan v c)) ∧
    (r scan v c notes).skipped.Perm (notes.filterMap (fun n =>
      match plan scan v c n with
      | .skipped why => some (c.move n.path, why)
      | _ => none)) ∧
    (r scan v c notes).edits.Perm (notes.filterMap (fun n =>
      match plan scan v c n with
      | .rewritten text => some ⟨n.path, c.move n.path, n.text, text⟩
      | _ => none))

def linkText (scan : Scan) (n : Note) (i : Nat) : Option Bytes :=
  (linksOf scan n.text)[i]?.map (fun s => (destAt n.text s).raw)

def losesFile (scan : Scan) (v : Volume) (c : Change) (files : List Path) (n : Note)
    (files' : List Path) (n' : Note) (i : Nat) : Bool :=
  match linkTarget scan v files n i with
  | some dst => linkTarget scan v files' n' i != some (undoPath v c dst)
  | none => false

def losses (scan : Scan) (v : Volume) (c : Change) (files : List Path) (n : Note)
    (files' : List Path) (n' : Note) (s : Stray) : Nat :=
  ((List.range (linksOf scan n.text).length).filter (fun i =>
    losesFile scan v c files n files' n' i && s.note == n.path &&
      linkText scan n i == some s.target && linkTarget scan v files' n' i == s.withoutRename)).length

def RecordsRedirectedLinks (r : VaultRewriter) : Prop :=
  ∀ (scan : Scan) (v : Volume) (c : Change) (notes : List Note) (s : Stray),
    (r scan v c notes).strays.count s =
      ((notes.filter (fun n => InUndoRecord c n)).map (fun n =>
        losses scan v c c.after (renamedNote scan v c n) c.before n s)).sum

def NotesStayDistinct (r : VaultRewriter) : Prop :=
  ∀ (scan : Scan) (v : Volume) (c : Change) (notes : List Note),
    (c.moves.map (·.new)).Nodup → (notes.map (·.path)).Nodup →
    (∀ n ∈ notes, n.path ∈ c.before ∧ c.follow n.path ≠ none) →
    ((r scan v c notes).notes.map (·.path)).Nodup ∧
    ∀ n ∈ (r scan v c notes).notes, n.path ∈ c.after

def NoLinkSilentlyBroken (r : VaultRewriter) : Prop :=
  ∀ (scan : Scan) (v : Volume) (c : Change) (notes : List Note) (n : Note) (i : Nat)
    (dst dst' : Path), WellFormed c → n ∈ notes → InRenameScope c n →
    linkTarget scan v c.before n i = some dst → c.follow dst = some dst' →
    (∃ why, (c.move n.path, why) ∈ (r scan v c notes).skipped ∧
      (n.onlineOnly = true → why = .onlineOnly)) ∨
    ∃ n' ∈ (r scan v c notes).notes, n'.path = c.move n.path ∧
      (n.onlineOnly = true → n'.text = n.text) ∧ linkTarget scan v c.after n' i = some dst'

def MoveOrderIrrelevant (pl : Planner) : Prop :=
  ∀ (scan : Scan) (v : Volume) (c : Change) (n : Note) (moves folders : List Move),
    (c.moves.map (·.old)).Nodup → (c.folders.map (·.old)).Nodup → moves.Perm c.moves →
    folders.Perm c.folders →
    pl scan v { c with moves := moves, folders := folders } n = pl scan v c n

def ScanOrderIrrelevant (pl : Planner) : Prop :=
  ∀ (scan scan' : Scan) (v : Volume) (c : Change) (n : Note), (∀ t, (scan' t).Perm (scan t)) →
    pl scan' v c n = pl scan v c n

def isSkip : Outcome → Bool
  | .skipped _ => true
  | _ => false

def renamed (pl : Planner) (scan : Scan) (v : Volume) (c : Change) (n : Note) : Note :=
  n.settle c (pl scan v c n)

def thereAndBack (pl : Planner) (scan : Scan) (v : Volume) (c : Change) (n : Note) : Note :=
  renamed pl scan v c.reverse (renamed pl scan v c n)

def arrivesWithIt (v : Volume) (c : Change) (l : Location) : Bool :=
  l.above != 0 ||
    (c.moves.all (fun m => v.key m.new != v.key (carry v c l).path) &&
      c.folders.all (fun g => !under v g.new (carry v c l).path ||
        g.old ++ (carry v c l).path.drop g.new.length == l.path))

def restorable (v : Volume) (c : Change) (src : Path) (d : Dest) : Bool :=
  match resolve v c.before src d.raw, locate src d.raw with
  | some dst, _ => canonical src (here dst) d
  | none, none => true
  | none, some l =>
    if c.move src == src then l.above != 0 || c.moves.all (fun m => v.key m.new != v.key l.path)
    else canonical src l d && arrivesWithIt v c l

def ReverseRenameRestoresBytes (pl : Planner) : Prop :=
  ∀ (scan : Scan) (v : Volume) (c : Change) (n : Note), RenameOk v c → n.path ∈ c.before →
    (∀ s ∈ linksOf scan n.text, restorable v c n.path (destAt n.text s) = true) →
    isSkip (pl scan v c n) = false →
    isSkip (pl scan v c.reverse (renamed pl scan v c n)) = false ∧
    (thereAndBack pl scan v c n).path = n.path ∧ (thereAndBack pl scan v c n).text = n.text

def HiddenNoteReturnsUntouched (pl : Planner) : Prop :=
  ∀ (scan : Scan) (v : Volume) (c back : Change) (n : Note), c.move n.path ∉ c.after →
    c.move n.path ∉ back.before → back.move (c.move n.path) = n.path →
    isSkip (pl scan v c n) = false ∧ isSkip (pl scan v back (renamed pl scan v c n)) = false ∧
    renamed pl scan v back (renamed pl scan v c n) = n

def folderSpelling (v : Volume) (files : List Path) (l : Location) : Bool :=
  l.above != 0 || (List.range (l.path.length + 1)).all (fun k =>
    match pick v (files.flatMap ancestors) (l.path.take k) with
    | some g => g == l.path.take k
    | none => true)

def canonicalLink (v : Volume) (files : List Path) (src : Path) (d : Dest) : Bool :=
  match resolve v files src d.raw, locate src d.raw with
  | some dst, _ => canonical src (here dst) d
  | none, some l => canonical src l d && folderSpelling v files l
  | none, none => true

def danglingAt (v : Volume) (files : List Path) (src : Path) (d : Dest) (place : Path → Bool) : Bool :=
  match resolve v files src d.raw, locate src d.raw with
  | none, some l => l.above == 0 && place l.path
  | _, _ => false

def ReverseFileRenameRestoresBytes (pl : Planner) : Prop :=
  ∀ (scan : Scan) (v : Volume) (files : List Path) (old new : Path) (n : Note), files.Nodup →
    (∀ p ∈ files, pathOk p = true) → pathOk new = true → old ∈ files → new ∉ files →
    n.path ∈ files →
    (∀ s ∈ linksOf scan n.text, canonicalLink v files n.path (destAt n.text s) = true ∧
      danglingAt v files n.path (destAt n.text s) (fun w => v.key w == v.key new) = false) →
    isSkip (pl scan v (renameFile files old new) n) = false →
    isSkip (pl scan v (renameFile files old new).reverse
      (renamed pl scan v (renameFile files old new) n)) = false ∧
    (thereAndBack pl scan v (renameFile files old new) n).path = n.path ∧
    (thereAndBack pl scan v (renameFile files old new) n).text = n.text

def ReverseFolderRenameRestoresBytes (pl : Planner) : Prop :=
  ∀ (scan : Scan) (v : Volume) (files : List Path) (old new : Path) (n : Note),
    FolderRenameOk v files old new → n.path ∈ files →
    (∀ s ∈ linksOf scan n.text, canonicalLink v files n.path (destAt n.text s) = true ∧
      danglingAt v files n.path (destAt n.text s)
        (fun w => under v new w && v.key old != v.key new) = false) →
    isSkip (pl scan v (renameFolder files old new) n) = false →
    isSkip (pl scan v (renameFolder files old new).reverse
      (renamed pl scan v (renameFolder files old new) n)) = false ∧
    (thereAndBack pl scan v (renameFolder files old new) n).path = n.path ∧
    (thereAndBack pl scan v (renameFolder files old new) n).text = n.text

def ReverseRenameKeepsTargets (pl : Planner) : Prop :=
  ∀ (scan : Scan) (v : Volume) (c : Change) (n : Note) (i : Nat) (dst : Path), RenameOk v c →
    n.path ∈ c.before → isSkip (pl scan v c n) = false →
    isSkip (pl scan v c.reverse (renamed pl scan v c n)) = false →
    linkTarget scan v c.before n i = some dst →
    (thereAndBack pl scan v c n).path = n.path ∧
    linkTarget scan v c.before (thereAndBack pl scan v c n) i = some dst

def EveryFileReturns (b : Returner) : Prop :=
  ∀ (v : Volume) (c : Change) (p : Path), (c.moves.map (·.new)).Nodup →
    (∀ m ∈ c.moves, m.new = p → b v c p = m.old) ∧
    ((∀ m ∈ c.moves, m.new ≠ p) →
      (Settled c p → b v c p = p) ∧
      (¬ Settled c p → here (b v c p) = carry v c.reverse (here p)))

def Returns (v : Volume) (c : Change) (p : Path) : Prop :=
  undoPath v c p ∈ c.before ∧ c.follow (undoPath v c p) = some p

instance (v : Volume) (c : Change) (p : Path) : Decidable (Returns v c p) :=
  inferInstanceAs (Decidable (undoPath v c p ∈ c.before ∧ c.follow (undoPath v c p) = some p))

def UndoNeverOverwrites (u : Undoer) : Prop :=
  ∀ (scan : Scan) (v : Volume) (c : Change) (edits : List Edit) (recorded : List Stray)
    (files visible visible' : List Path) (notes : List Note),
    (u scan v c edits recorded files visible visible' notes = none ↔
      ∃ p ∈ files, ∃ q ∈ files, p ≠ q ∧ (undoPath v c p ≠ p ∨ undoPath v c q ≠ q) ∧
        ¬ (Returns v c p ∧ Returns v c q) ∧
        under v (undoPath v c p) (undoPath v c q) = true) ∧
    ∀ after, u scan v c edits recorded files visible visible' notes = some after →
      after.files.Perm (files.map (undoPath v c)) ∧ (files.Nodup → after.files.Nodup)

def UndoInvertsOnlyOwnEdits (u : Undoer) : Prop :=
  ∀ (scan : Scan) (v : Volume) (c : Change) (edits : List Edit) (recorded : List Stray)
    (files visible visible' : List Path) (notes : List Note) (after : Undone),
    u scan v c edits recorded files visible visible' notes = some after → (edits.map (·.new)).Nodup →
    after.notes.length = notes.length ∧
    (∀ (k : Nat) (n : Note), notes[k]? = some n →
      (∀ e ∈ edits, e.new = n.path → e.wrote = n.text → n.onlineOnly = false →
        after.notes[k]? = some { n with
          path := undoPath v c n.path, text := e.was, indexed := n.indexed.map (fun _ => e.was) }) ∧
      ((∀ e ∈ edits, ¬ (e.new = n.path ∧ e.wrote = n.text ∧ n.onlineOnly = false)) →
        after.notes[k]? = some { n with path := undoPath v c n.path })) ∧
    after.skipped.Perm
      ((edits.filter (fun e => notes.all (fun n =>
        !(e.new == n.path && e.wrote == n.text && !n.onlineOnly)))).map (fun e =>
          (e.old, if ∃ n ∈ notes, n.path = e.new ∧ n.onlineOnly = true then .onlineOnly
            else if e.new ∈ notes.map (·.path) then .contentChanged else .noteMissing)))

def UndoReportsBrokenNotes (u : Undoer) : Prop :=
  ∀ (scan : Scan) (v : Volume) (c : Change) (edits : List Edit) (recorded : List Stray)
    (files visible visible' : List Path) (notes : List Note) (after : Undone),
    u scan v c edits recorded files visible visible' notes = some after →
    (∀ p, p ∈ after.broken ↔ ∃ e ∈ notes.zip after.notes, e.2.path = p ∧ e.1.indexed ≠ none ∧
      e.1.path ∈ visible ∧ ∃ s, recorded.count s < losses scan v c visible e.1 visible' e.2 s) ∧
    ((after.notes.map (·.path)).Nodup → after.broken.Nodup)

def NoLinkSilentlyBrokenByUndo (u : Undoer) : Prop :=
  ∀ (scan : Scan) (v : Volume) (c : Change) (notes : List Note) (files visible visible' : List Path)
    (later : List Note) (after : Undone) (n : Note) (i : Nat) (dst : Path),
    u scan v c (rewriteVault scan v c notes).edits (rewriteVault scan v c notes).strays files visible
      visible' later = some after →
    n ∈ later → n.indexed ≠ none → n.path ∈ visible → linkTarget scan v visible n i = some dst →
    undoPath v c n.path ∈ after.broken ∨
    ∃ n' ∈ after.notes, n'.path = undoPath v c n.path ∧
      (linkTarget scan v visible' n' i = some (undoPath v c dst) ∨
        ∃ m ∈ notes, ∃ j, InUndoRecord c m ∧ c.move m.path = n.path ∧
          linkText scan (renamedNote scan v c m) j = linkText scan n i ∧
          losesFile scan v c c.after (renamedNote scan v c m) c.before m j = true ∧
          linkTarget scan v visible' n' i = linkTarget scan v c.before m j)

def StaysVisible (c : Change) (p : Path) : Prop := p ∈ c.before ∧ c.move p ∈ c.after

instance (c : Change) (p : Path) : Decidable (StaysVisible c p) :=
  inferInstanceAs (Decidable (p ∈ c.before ∧ c.move p ∈ c.after))

structure DiskRenameOk (v : Volume) (c : Change) (files files' : List Path) : Prop where
  disk : RenameOk v { c with before := files, after := files' }
  beforeOnDisk : ∀ p ∈ c.before, p ∈ files
  afterOnDisk : ∀ p ∈ c.after, p ∈ files'
  sharedKeysVisible : ∀ p ∈ files, ∀ q ∈ files,
    p ≠ q ∧ (c.move p ≠ p ∨ c.move q ≠ q) ∧ under v p q = true → StaysVisible c p ∧ StaysVisible c q

instance (v : Volume) (c : Change) (files files' : List Path) :
    Decidable (DiskRenameOk v c files files') :=
  decidable_of_iff
    (RenameOk v { c with before := files, after := files' } ∧ (∀ p ∈ c.before, p ∈ files) ∧
      (∀ p ∈ c.after, p ∈ files') ∧
      (∀ p ∈ files, ∀ q ∈ files, p ≠ q ∧ (c.move p ≠ p ∨ c.move q ≠ q) ∧ under v p q = true →
        StaysVisible c p ∧ StaysVisible c q))
    ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

def UndoRestoresTheVault (u : Undoer) : Prop :=
  ∀ (scan : Scan) (v : Volume) (c : Change) (files files' : List Path) (notes : List Note),
    DiskRenameOk v c files files' → (notes.map (·.path)).Nodup → (∀ n ∈ notes, n.path ∈ files) →
    ∃ after, u scan v c (rewriteVault scan v c notes).edits (rewriteVault scan v c notes).strays
        files' c.after c.before (rewriteVault scan v c notes).notes = some after ∧
      after.files.Perm files ∧ after.notes.Perm notes ∧ after.skipped = [] ∧ after.broken = []

def BacklinksAreLinksBetweenNotes (b : BacklinkFinder) : Prop :=
  ∀ (scan : Scan) (v : Volume) (visible : List Path) (notes : List Note) (dst : Path),
    (∀ (src : Path) (i : Nat), (src, i) ∈ b scan v visible notes dst ↔
      dst ∈ notes.map (·.path) ∧
      ∃ n ∈ notes, n.path = src ∧ linkTarget scan v visible n i = some dst) ∧
    ((notes.map (·.path)).Nodup → (b scan v visible notes dst).Nodup)

end AnthologyLinks
