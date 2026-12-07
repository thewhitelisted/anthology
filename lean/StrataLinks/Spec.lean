import StrataLinks.Model

namespace StrataLinks

abbrev Locator := Path → Bytes → Option Path
abbrev Resolver := Volume → List Path → Path → Bytes → Option Path
abbrev Writer := Path → Path → Bytes
abbrev Mover := List Move → Path → Path
abbrev FolderExpander := List Path → Path → Path → List Move
abbrev DestRewriter := Volume → Change → Path → Dest → Dest
abbrev FileRewriter := Scan → Volume → Change → File → File
abbrev BacklinkFinder := Scan → Volume → List File → Path → List (Path × Nat)

def nameOk (n : Name) : Bool := n != [] && n != [dot] && n != [dot, dot] && !n.contains slash

def pathOk (p : Path) : Bool := !p.isEmpty && p.all nameOk

def fragmentOk (frag : Bytes) : Bool :=
  frag.isEmpty || [hash].isPrefixOf frag || [backslash, hash].isPrefixOf frag

def angleSafe (raw : Bytes) : Bool := angleEnd (raw ++ [gt]) == some raw.length

def destOk (d : Dest) : Bool :=
  if d.angle then angleSafe d.raw else !d.raw.contains newline && d.raw.head? != some lt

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

def formOk : UInt8 × Form → Bool
  | (b, .plain) => ![percent, hash, colon, backslash].contains b
  | (b, .escaped) => isPunct b && ![percent, hash, colon].contains b
  | (_, .upperHex) => true
  | (_, .lowerHex) => true

abbrev Spelling := List (UInt8 × Form)

def Spelling.name (s : Spelling) : Name := s.map (·.1)

def Spelling.bytes (s : Spelling) : Bytes := s.flatMap spellByte

def Spelling.ok (s : Spelling) : Bool := s.all formOk && nameOk s.name

def relativeTarget (raw : Bytes) : Bool := namesFile (unescape (splitFragment raw).1)

def AnySpellingNamesTheFile (l : Locator) : Prop :=
  ∀ (folder : Path) (note : Name) (s : Spelling) (frag : Bytes), s.ok = true →
    fragmentOk frag = true → l (folder ++ [note]) (s.bytes ++ frag) = some (folder ++ [s.name])

def DotSegments (l : Locator) : Prop :=
  ∀ (folder : Path) (note : Name) (s : Spelling) (raw : Bytes), s.ok = true →
    relativeTarget raw = true →
    l (folder ++ [note]) (dot :: slash :: raw) = l (folder ++ [note]) raw ∧
    l (folder ++ [s.name, note]) (dot :: dot :: slash :: raw) = l (folder ++ [note]) raw ∧
    l (folder ++ [note]) (s.bytes ++ slash :: raw) = l (folder ++ [s.name, note]) raw

def climb : Nat → Bytes
  | 0 => []
  | n + 1 => dot :: dot :: slash :: climb n

def NeverLeavesVault (r : Resolver) : Prop :=
  ∀ (v : Volume) (files : List Path) (src : Path) (n : Nat) (rest : Bytes), src ≠ [] →
    src.length ≤ n → r v files src (climb n ++ rest) = none

inductive NotAFile : Bytes → Prop
  | empty : NotAFile []
  | fragment (rest : Bytes) : NotAFile (hash :: rest)
  | absolute (rest : Bytes) : NotAFile (slash :: rest)
  | url (a : UInt8) (scheme rest : Bytes) (ha : isAlpha a = true)
      (hs : scheme.all isSchemeByte = true) : NotAFile (a :: scheme ++ colon :: rest)
  | folder (rest : Bytes) (h : rest.contains hash = false) : NotAFile (rest ++ [slash])

def NonFilesNeverResolve (r : Resolver) : Prop :=
  ∀ (v : Volume) (files : List Path) (src : Path) (raw : Bytes), NotAFile raw →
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
    r v files src raw = some dst ↔ ∃ w, locate src raw = some w ∧ Best v files w dst

def DiscoveryOrderIrrelevant (r : Resolver) : Prop :=
  ∀ (v : Volume) (files files' : List Path) (src : Path) (raw : Bytes),
    (∀ p, p ∈ files ↔ p ∈ files') → r v files src raw = r v files' src raw

def WrittenTargetResolves (w : Writer) : Prop :=
  ∀ (v : Volume) (files : List Path) (src dst : Path) (frag : Bytes), pathOk dst = true →
    dst ∈ files → fragmentOk frag = true → resolve v files src (w src dst ++ frag) = some dst

def WrittenTargetReadsBack (w : Writer) : Prop :=
  ∀ (src dst : Path) (frag rest : Bytes), angleSafe frag = true →
    angleEnd (w src dst ++ frag ++ gt :: rest) = some (w src dst ++ frag).length

def MovesApplyAsASet (m : Mover) : Prop :=
  ∀ (moves : List Move), (moves.map (·.old)).Nodup →
    (∀ x ∈ moves, m moves x.old = x.new) ∧
    (∀ p, (∀ x ∈ moves, x.old ≠ p) → m moves p = p)

structure RenameOk (c : Change) : Prop where
  beforeNodup : c.before.Nodup
  afterNodup : c.after.Nodup
  oldsNodup : (c.moves.map (·.old)).Nodup
  oldsExist : ∀ m ∈ c.moves, m.old ∈ c.before
  afterIsMoved : c.after.Perm (c.before.map c.move)
  beforePaths : ∀ p ∈ c.before, pathOk p = true
  afterPaths : ∀ p ∈ c.after, pathOk p = true

instance (c : Change) : Decidable (RenameOk c) :=
  decidable_of_iff
    (c.before.Nodup ∧ c.after.Nodup ∧ (c.moves.map (·.old)).Nodup ∧
      (∀ m ∈ c.moves, m.old ∈ c.before) ∧ c.after.Perm (c.before.map c.move) ∧
      (∀ p ∈ c.before, pathOk p = true) ∧ (∀ p ∈ c.after, pathOk p = true))
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩,
      fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

def inside (folder p : Path) : Bool := folder.isPrefixOf p && folder.length < p.length

def FolderRenameMovesEveryFile (e : FolderExpander) : Prop :=
  ∀ (files : List Path) (old new : Path), files.Nodup → (∀ p ∈ files, pathOk p = true) →
    pathOk new = true → (∀ p ∈ files, new.isPrefixOf p = true → inside old p = true) →
    RenameOk (renames files (e files old new)) ∧
    ∀ p ∈ files, moveAll (e files old new) p =
      if inside old p then new ++ p.drop old.length else p

def RenameKeepsTarget (r : DestRewriter) : Prop :=
  ∀ (v : Volume) (c : Change) (src : Path) (d : Dest) (dst : Path),
    (∀ p ∈ c.after, pathOk p = true) → resolve v c.before src d.raw = some dst →
    c.move dst ∈ c.after →
    resolve v c.after (c.move src) (r v c src d).raw = some (c.move dst)

def EditedOnlyWhenNeeded (r : DestRewriter) : Prop :=
  ∀ (v : Volume) (c : Change) (src : Path) (d : Dest), (∀ p ∈ c.after, pathOk p = true) →
    destOk d = true →
    (r v c src d ≠ d ↔ ∃ dst, resolve v c.before src d.raw = some dst ∧ c.move dst ∈ c.after ∧
      (if canonical src dst d then writeTarget (c.move src) (c.move dst) ≠ writeTarget src dst
        else resolve v c.after (c.move src) d.raw ≠ some (c.move dst)))

def EditedLinkIsCanonical (r : DestRewriter) : Prop :=
  ∀ (v : Volume) (c : Change) (src : Path) (d : Dest) (dst : Path),
    (∀ p ∈ c.after, pathOk p = true) → destOk d = true →
    resolve v c.before src d.raw = some dst → c.move dst ∈ c.after →
    (canonical src dst d = true ∨ r v c src d ≠ d) →
    canonical (c.move src) (c.move dst) (r v c src d) = true

def FragmentKept (r : DestRewriter) : Prop :=
  ∀ (v : Volume) (c : Change) (src : Path) (d : Dest), destOk d = true →
    (angleSafe (splitFragment d.raw).2 = true →
      (splitFragment (r v c src d).raw).2 = (splitFragment d.raw).2) ∧
    (d.angle = true → (splitFragment (r v c src d).raw).2 = (splitFragment d.raw).2) ∧
    unescape (splitFragment (r v c src d).raw).2 = unescape (splitFragment d.raw).2

def RewrittenDestinationReadsBack (r : DestRewriter) : Prop :=
  ∀ (v : Volume) (c : Change) (src : Path) (d : Dest), destOk d = true →
    destOk (r v c src d) = true

def DanglingUntouched (r : DestRewriter) : Prop :=
  ∀ (v : Volume) (c : Change) (src : Path) (d : Dest), resolve v c.before src d.raw = none →
    r v c src d = d

def LostTargetUntouched (r : DestRewriter) : Prop :=
  ∀ (v : Volume) (c : Change) (src : Path) (d : Dest) (dst : Path),
    resolve v c.before src d.raw = some dst → c.move dst ∉ c.after → r v c src d = d

def DanglingCapturedOnlyByArrival (r : DestRewriter) : Prop :=
  ∀ (v : Volume) (c : Change) (src : Path) (d : Dest) (dst : Path), c.move src = src →
    resolve v c.before src d.raw = none → resolve v c.after src (r v c src d).raw = some dst →
    dst ∉ c.before

def Settled (c : Change) (p : Path) : Prop := (p ∈ c.before ↔ p ∈ c.after) ∧ c.move p = p

instance (c : Change) (p : Path) : Decidable (Settled c p) :=
  inferInstanceAs (Decidable ((p ∈ c.before ↔ p ∈ c.after) ∧ c.move p = p))

def UnaffectedUntouched (r : DestRewriter) : Prop :=
  ∀ (v : Volume) (c : Change) (src : Path) (d : Dest), destOk d = true → c.move src = src →
    (∀ w, locate src d.raw = some w →
      ∀ p, p ∈ c.before ∨ p ∈ c.after → v.key p = v.key w → Settled c p) →
    r v c src d = d

def spansOk (text : Bytes) (pos : Nat) : List LinkSpan → Bool
  | [] => pos ≤ text.length
  | s :: rest =>
    pos ≤ s.outerStart && s.start ≤ s.stop && s.outerStop ≤ text.length &&
    (!s.angle ||
      (1 ≤ s.start && text[s.start - 1]? == some lt && text[s.stop]? == some gt)) &&
    destOk (destAt text s) && spansOk text s.outerStop rest

def outside (text : Bytes) (pos : Nat) : List LinkSpan → List Bytes
  | [] => [text.drop pos]
  | s :: rest => slice text pos s.outerStart :: outside text s.outerStop rest

def weave : List Bytes → List Bytes → Bytes
  | [], _ => []
  | p :: ps, [] => p ++ weave ps []
  | p :: ps, d :: ds => p ++ d ++ weave ps ds

def OnlyDestinationsChange (r : FileRewriter) : Prop :=
  ∀ (scan : Scan) (v : Volume) (c : Change) (f : File), spansOk f.text 0 (scan f.text) = true →
    f.text = weave (outside f.text 0 (scan f.text))
      ((scan f.text).map (fun s => (destAt f.text s).render)) ∧
    (r scan v c f).text = weave (outside f.text 0 (scan f.text))
      ((scan f.text).map (fun s => (rewriteDest v c f.path (destAt f.text s)).render)) ∧
    (r scan v c f).path = c.move f.path

def Rescans (scan : Scan) (v : Volume) (c : Change) (f : File) : Prop :=
  scan (rewriteFile scan v c f).text = respan 0 0 (newDests scan v c f)

instance (scan : Scan) (v : Volume) (c : Change) (f : File) : Decidable (Rescans scan v c f) :=
  inferInstanceAs (Decidable (scan (rewriteFile scan v c f).text = respan 0 0 (newDests scan v c f)))

def FileRenameKeepsTargets (r : FileRewriter) : Prop :=
  ∀ (scan : Scan) (v : Volume) (c : Change) (f : File) (i : Nat) (dst : Path),
    (∀ p ∈ c.after, pathOk p = true) → spansOk f.text 0 (scan f.text) = true →
    Rescans scan v c f → linkTarget scan v c.before f i = some dst → c.move dst ∈ c.after →
    linkTarget scan v c.after (r scan v c f) i = some (c.move dst)

def MoveOrderIrrelevant (r : FileRewriter) : Prop :=
  ∀ (scan : Scan) (v : Volume) (c : Change) (f : File) (moves : List Move),
    (c.moves.map (·.old)).Nodup → moves.Perm c.moves →
    r scan v { c with moves := moves } f = r scan v c f

def returns (v : Volume) (c : Change) (src : Path) (d : Dest) : Bool :=
  match resolve v c.before src d.raw with
  | some dst => canonical src dst d
  | none => resolve v c.after (c.move src) d.raw == none

def ReverseRenameRestoresBytes (r : FileRewriter) : Prop :=
  ∀ (scan : Scan) (v : Volume) (c : Change) (f : File), RenameOk c → f.path ∈ c.before →
    spansOk f.text 0 (scan f.text) = true → Rescans scan v c f →
    (∀ s ∈ scan f.text, returns v c f.path (destAt f.text s) = true) →
    r scan v c.reverse (r scan v c f) = f

def ReverseRenameKeepsTargets (r : FileRewriter) : Prop :=
  ∀ (scan : Scan) (v : Volume) (c : Change) (f : File) (i : Nat) (dst : Path), RenameOk c →
    f.path ∈ c.before → spansOk f.text 0 (scan f.text) = true → Rescans scan v c f →
    Rescans scan v c.reverse (rewriteFile scan v c f) →
    linkTarget scan v c.before f i = some dst →
    (r scan v c.reverse (r scan v c f)).path = f.path ∧
    linkTarget scan v c.before (r scan v c.reverse (r scan v c f)) i = some dst

def BacklinksAreLinksToFile (b : BacklinkFinder) : Prop :=
  ∀ (scan : Scan) (v : Volume) (vault : List File) (dst : Path),
    (∀ (src : Path) (i : Nat), (src, i) ∈ b scan v vault dst ↔
      ∃ f ∈ vault, f.path = src ∧ linkTarget scan v (vault.map (·.path)) f i = some dst) ∧
    ((vault.map (·.path)).Nodup → (b scan v vault dst).Nodup)

end StrataLinks
