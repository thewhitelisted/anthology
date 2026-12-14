import AnthologyLinks.Witnesses

namespace AnthologyLinks.Examples

def locateWithoutPercent : Locator := fun src raw =>
  let p := unescape (splitFragment raw).1
  if namesFile p then walk (here src.dropLast) (segments p) else none

def validPercent : Bytes → Bool
  | [] => true
  | x :: rest => (x != percent || startsWithHexPair rest) && validPercent rest

def locateStrictPercent : Locator := fun src raw =>
  if validPercent (splitFragment raw).1 then locate src raw else none

def locateFromRoot : Locator := fun src raw => locate (src.drop (src.length - 1)) raw

def locateInsideOnly : Locator := fun src raw => (locate src raw).filter (fun l => l.above == 0)

def locateUnescaped : Locator := fun src raw =>
  let p := (splitFragment raw).1
  if namesFile p then walk (here src.dropLast) ((segments p).map percentDecode) else none

def anyWwwSegment (raw : Bytes) : Bool :=
  (segments (unescape (splitFragment raw).1)).any startsWithWww

def locateRejectsWwwSegments : Locator := fun src raw =>
  if anyWwwSegment raw then none else locate src raw

def locateLiteralDots : Locator := fun src raw =>
  let p := unescape (splitFragment raw).1
  if namesFile p &&
      (segments p).all (fun s => s == percentDecode s || percentDecode s != [dot, dot]) then
    walk (here src.dropLast) ((segments p).map percentDecode)
  else none

def stripSlash (p : Bytes) : Bytes := if p.getLast? == some slash then p.dropLast else p

def locateFolders : Locator := fun src raw => locate src (stripSlash (splitFragment raw).1)

def locateDecodingFirst : Locator := fun src raw =>
  let p := unescape (splitFragment raw).1
  if namesFile p then walk (here src.dropLast) (segments (percentDecode p)) else none

def locateLowercaseWww : Locator := fun src raw =>
  if [119, 119, 119, dot].isPrefixOf raw then none else locate src (dot :: slash :: raw)

def resolveFolders : Resolver := fun v files src raw =>
  (locateFolders src raw).bind (fun l => if l.above == 0 then pick v files l.path else none)

def resolveWebAddresses : Resolver := fun v files src raw =>
  resolve v files src (if startsWithWww raw then dot :: slash :: raw else raw)

def walkClamped (folder : Path) : List Bytes → Option Path
  | [] => none
  | s :: rest =>
    if s == [] || s == [dot] then walkClamped folder rest
    else if s == [dot, dot] then walkClamped folder.dropLast rest
    else if rest.isEmpty then some (folder ++ [s])
    else walkClamped (folder ++ [s]) rest

def resolveClamped : Resolver := fun v files src raw =>
  (walkClamped src.dropLast ((segments (unescape (splitFragment raw).1)).map percentDecode)).bind
    (pick v files)

def resolveUrls : Resolver := fun v files src raw =>
  (walk (here src.dropLast) ((segments (unescape (splitFragment raw).1)).map percentDecode)).bind
    (fun l => pick v files l.path)

def resolveIgnoringCase : Resolver := fun v => resolve { v with caseSensitive := false }

def resolveWith (choose : Volume → List Path → Path → Option Path) : Resolver :=
  fun v files src raw =>
    (locate src raw).bind (fun l => if l.above == 0 then choose v files l.path else none)

def resolveLeastKey : Resolver :=
  resolveWith (fun v files w => least (files.filter (fun p => v.key p == v.key w)))

def resolveFirstFound : Resolver :=
  resolveWith (fun v files w => files.find? (fun p => v.key p == v.key w))

def rawRelative : Path → Path → List Bytes
  | d :: ds, n :: m :: ns =>
    if d == n then rawRelative ds (m :: ns)
    else List.replicate (ds.length + 1) [dot, dot] ++ n :: m :: ns
  | ds, ns => List.replicate ds.length [dot, dot] ++ ns

def leadLength (x : UInt8) : Nat :=
  if x < 128 then 1 else if x < 192 then 0 else if x < 224 then 2 else if x < 240 then 3
  else if x < 248 then 4 else 0

def countsFrom : Nat → Bytes → Bool
  | k, [] => k == 0
  | 0, x :: rest => leadLength x != 0 && countsFrom (leadLength x - 1) rest
  | k + 1, x :: rest => 128 ≤ x && x < 192 && countsFrom k rest

def countsBytes (text : Bytes) : Bool := countsFrom 0 text

def encodeEachByte (n : Name) : Bytes :=
  n.flatMap (fun x => if needsEncoding x then [percent, hexDigit (x / 16), hexDigit (x % 16)] else [x])

def encodeNonAscii (n : Name) : Bytes :=
  n.flatMap (fun x =>
    if needsEncoding x || 128 ≤ x then [percent, hexDigit (x / 16), hexDigit (x % 16)] else [x])

def encodeByLeadByteFrom (inside : Nat) : Name → Bytes
  | [] => []
  | x :: rest =>
    let length := if inside == 0 then leadLength x else inside
    (if length == 0 || needsEncoding x then [percent, hexDigit (x / 16), hexDigit (x % 16)] else [x]) ++
      encodeByLeadByteFrom (length - 1) rest

def encodeByLeadByte (n : Name) : Bytes := encodeByLeadByteFrom 0 n

def writeWith (encode : Name → Bytes) : Writer := fun src l =>
  asPath (joinSegments ((if l.above == 0 then rawRelative src.dropLast l.path
    else List.replicate (src.dropLast.length + l.above) [dot, dot] ++ l.path).map encode))

theorem default_encoder_is_write : writeWith encodeName = writeTarget := by
  have dots : encodeName [dot, dot] = [dot, dot] := by decide +kernel
  have same : ∀ ds ns, (rawRelative ds ns).map encodeName = relative ds ns := by
    intro ds
    induction ds with
    | nil => intro ns; cases ns <;> simp [rawRelative, relative]
    | cons d ds ih =>
      rintro (_ | ⟨n, _ | ⟨m, ns⟩⟩)
      · simp [rawRelative, relative, dots]
      · simp [rawRelative, relative, dots]
      · simp only [rawRelative, relative]
        split
        · exact ih (m :: ns)
        · simp [dots]
  funext src l
  simp only [writeWith, writeTarget]
  split
  · rw [same]
  · simp [dots]

def writeUnencoded : Writer := fun src l => joinSegments (rawRelative src.dropLast l.path)

def writeUnguarded : Writer := fun src l => joinSegments (relative src.dropLast l.path)

def writeThroughRoot : Writer := fun src l =>
  climb (src.length - 1 + l.above) ++ asPath (joinSegments (l.path.map encodeName))

def writeFromRoot : Writer := fun _ l => joinSegments (l.path.map encodeName)

def writeInsideOnly : Writer := fun src l => writeTarget src (here l.path)

def moveInSequence : Mover := fun moves p =>
  moves.foldl (fun q m => if m.old == q then m.new else q) p

def followOccupancy : Follower := fun c p =>
  if c.after.contains (c.move p) then some (c.move p) else none

def carryNever : Carrier := fun _ _ l => l

def carryExact : Carrier := fun _ c l =>
  match c.folders.find? (fun g => g.old.isPrefixOf l.path) with
  | some g => ⟨l.above, g.new ++ l.path.drop g.old.length⟩
  | none => l

def carryShallowest : Carrier := fun v c l =>
  match (List.range (l.path.length + 1)).findSome? (fun k =>
      (renamedFolder v c (l.path.take k)).map (fun new => new ++ l.path.drop k)) with
  | some w => ⟨l.above, w⟩
  | none => l

def renameFolderByText : FolderRenamer := fun files old new =>
  renames files
    ((files.filter (fun p => (joinSegments old).isPrefixOf (joinSegments p))).map (fun p =>
      ⟨p, segments (joinSegments new ++ (joinSegments p).drop (joinSegments old).length)⟩))
    [⟨old, new⟩]

def renameFolderTopLevel : FolderRenamer := fun files old new =>
  renames files ((folderMoves files old new).filter (fun m => m.old.length == old.length + 1))
    [⟨old, new⟩]

def renameFolderFilesOnly : FolderRenamer := fun files old new =>
  renames files (folderMoves files old new) []

def renameFolderForgetsOthers : FolderRenamer := fun files old new =>
  renameFolder (files.filter (inside old)) old new

def renameFolderWithSiblings : FolderRenamer := fun files old new =>
  { renameFolder files old new with
    folders := (renameFolder files old new).folders ++ [⟨path "elsewhere", path "lost"⟩] }

structure Variant where
  mover : Mover := moveAll
  follow : Follower := Change.follow
  considers : Change → Path → Path → Bool := fun _ _ _ => true
  leaveReaching : Path → Location → Dest → Bool := fun src was d => !canonical src was d
  write : Path → Location → Dest → Dest := written
  onVacant : Volume → Change → Path → Location → Dest → Option Dest := fun _ _ _ _ _ => none

def rewriteDestWith (x : Variant) : DestRewriter := fun v c src d =>
  let revised := fun (was now : Location) (stillAims : Bool) =>
    if x.leaveReaching src was d && stillAims then d else x.write (x.mover c.moves src) now d
  match (resolve v c.before src d.raw).bind (fun dst => (x.follow c dst).map (fun e => (dst, e))) with
  | some (dst, dst') =>
    if x.considers c src dst then
      revised (here dst) (here dst') (resolve v c.after (x.mover c.moves src) d.raw == some dst')
    else d
  | none =>
    match vacant v c src d.raw with
    | none => d
    | some l =>
      match x.onVacant v c src l d with
      | some e => e
      | none =>
        if x.mover c.moves src == src then d
        else revised l (carry v c l) (names v (x.mover c.moves src) d.raw (carry v c l))

theorem default_variant_is_dest_model : rewriteDestWith {} = rewriteDest := by
  funext v c src d
  simp only [rewriteDestWith, rewriteDest, followed, revise, Change.move, ite_true]
  rfl

structure Guards where
  scope : Change → Note → Bool := inRenameScope
  online : Bool := true
  content : Bool := true
  rescan : Bool := true
  sorted : Bool := true

def planWith (x : Variant) (g : Guards) : Planner := fun scan v c n =>
  let spans := fun t => if g.sorted then linksOf scan t else scan t
  let dests := (spans n.text).map (fun s => (s, rewriteDestWith x v c n.path (destAt n.text s)))
  let text := rebuild n.text 0 dests
  if !g.scope c n || !dests.any (fun e => e.2 != destAt n.text e.1) then .unchanged
  else if g.online && n.onlineOnly then .skipped .onlineOnly
  else if g.content && n.indexed != some n.text then .skipped .contentChanged
  else if !g.rescan || (spansOk n.text 0 (spans n.text) && spans text == respan 0 0 dests) then
    .rewritten text
  else .skipped .linksWouldChange

theorem default_variant_is_plan : planWith {} {} = plan := by
  funext scan v c n
  simp only [planWith, default_variant_is_dest_model, plan, needsEdit, linksSurvive, newText,
    newDests, ite_true, Bool.true_and, Bool.not_true, Bool.false_or]
  rfl

def inboundOnly : Variant := { considers := fun c _ dst => c.move dst != dst }

def movedFilesOnly : Variant :=
  { considers := fun c src dst => c.move src != src || c.move dst != dst }

def sequential : Variant :=
  { mover := moveInSequence
    follow := fun c p =>
      if c.after.contains (moveInSequence c.moves p) then some (moveInSequence c.moves p) else none }

def alwaysRewrites : Variant := { leaveReaching := fun _ _ _ => false }

def leavesWhateverReaches : Variant := { leaveReaching := fun _ _ _ => true }

def staysBare : Variant := { write := fun src l d => { written src l d with angle := d.angle } }

def dropsFragment : Variant := { write := fun src l _ => ⟨true, writeTarget src l⟩ }

def copiesFragment : Variant :=
  { write := fun src l d => ⟨true, writeTarget src l ++ (splitFragment d.raw).2⟩ }

def encodesWith (encode : Name → Bytes) : Variant :=
  { write := fun src l d => ⟨true, writeWith encode src l ++ closeFragment (splitFragment d.raw).2⟩ }

def leavesDangling : Variant := { onVacant := fun _ _ _ _ d => some d }

def carriesForEveryNote : Variant :=
  { onVacant := fun v c src l d => some (written (c.move src) (carry v c l) d) }

def ignoresFolders : Variant :=
  { onVacant := fun _ c src l d =>
      if c.move src == src then some d else some (written (c.move src) l d) }

def repairsByName : Variant :=
  { onVacant := fun _ c src l d =>
      (c.after.find? (fun p => p.getLast? == l.path.getLast?)).map
        (fun dst => written (c.move src) (here dst) d) }

def rewriteNamesOwnFile : DestRewriter := fun v c src d =>
  if d.raw.head? == some hash && c.move src != src then written (c.move src) (here (c.move src)) d
  else rewriteDest v c src d

def rewriteFolderLinks : DestRewriter := fun v c src d =>
  match locateFolders src d.raw with
  | some l => if c.move src == src then d else written (c.move src) (carry v c l) d
  | none => d

def rewriteWebAddresses : DestRewriter := fun v c src d =>
  if startsWithWww d.raw then rewriteDest v c src { d with raw := dot :: slash :: d.raw }
  else rewriteDest v c src d

def replaceAt (text : Bytes) (s : LinkSpan) (d : Dest) : Bytes :=
  text.take s.outerStart ++ d.render ++ text.drop s.outerStop

def planStaleOffsets : Planner := fun scan v c n =>
  .rewritten ((newDests scan v c n).foldl (fun text e => replaceAt text e.1 e.2) n.text)

def planSkipsDeadLinks : Planner := fun scan v c n =>
  match planWith (encodesWith encodeEachByte) {} scan v c n with
  | .rewritten text => if isUtf8 text then .rewritten text else .skipped .linksWouldChange
  | o => o

def planTimid : Planner := fun scan v c n =>
  match plan scan v c n with
  | .rewritten _ => .skipped .linksWouldChange
  | o => o

def planOnlineOnlyAsChanged : Planner := fun scan v c n =>
  match plan scan v c n with
  | .skipped .onlineOnly => .skipped .contentChanged
  | o => o

def planReportsEveryOnlineOnly : Planner := fun scan v c n =>
  if inRenameScope c n && n.onlineOnly then .skipped .onlineOnly else plan scan v c n

def rewriteVaultWith (pl : Planner) : VaultRewriter := fun scan v c notes =>
  ⟨notes.map (fun n => n.settle c (pl scan v c n)),
    notes.filterMap (fun n => skipOf c n (pl scan v c n)),
    notes.filterMap (fun n => editOf c n (pl scan v c n)),
    (notes.filter (inUndoRecord c)).flatMap (fun n =>
      strays scan v c c.after (n.settle c (pl scan v c n)) c.before n)⟩

def rewriteVaultForgetsStrays : VaultRewriter := fun scan v c notes =>
  { rewriteVault scan v c notes with strays := [] }

def rewriteVaultRecordsCapturesOnly : VaultRewriter := fun scan v c notes =>
  { rewriteVault scan v c notes with
    strays := (rewriteVault scan v c notes).strays.filter (fun s => s.withoutRename == none) }

def rewriteVaultRecordsRenameScopeOnly : VaultRewriter := fun scan v c notes =>
  { rewriteVault scan v c notes with
    strays := (rewriteVault scan v c (notes.filter (inRenameScope c))).strays }

def rewriteVaultRecordsEachTargetOnce : VaultRewriter := fun scan v c notes =>
  { rewriteVault scan v c notes with strays := (rewriteVault scan v c notes).strays.eraseDups }

def rewriteVaultEmptiesLinkless : VaultRewriter := fun scan v c notes =>
  { rewriteVault scan v c notes with
    notes := (rewriteVault scan v c notes).notes.map (fun n =>
      if (linksOf scan n.text).isEmpty then { n with text := [], indexed := some [] } else n) }

def rewriteVaultDropsUnchanged : VaultRewriter := fun scan v c notes =>
  { rewriteVault scan v c notes with
    notes := (notes.filter (fun n => plan scan v c n != .unchanged)).map
      (fun n => n.settle c (plan scan v c n)) }

def rewriteVaultKeepsOldCopies : VaultRewriter := fun scan v c notes =>
  { rewriteVault scan v c notes with
    notes := (rewriteVault scan v c notes).notes ++ notes.filter (fun n => c.move n.path != n.path) }

def rewriteVaultWithoutLog : VaultRewriter := fun scan v c notes =>
  { rewriteVault scan v c notes with edits := [] }

def rewriteVaultInSequence : VaultRewriter := fun scan v c notes =>
  { rewriteVault scan v c notes with
    notes := notes.map (fun n => { n with path := moveInSequence c.moves n.path }) }

def rewriteVaultSilently : VaultRewriter := fun scan v c notes =>
  { rewriteVault scan v c notes with skipped := [] }

def rewriteVaultDespiteSkip : VaultRewriter := fun scan v c notes =>
  { rewriteVault scan v c notes with
    notes := notes.map (fun n => n.settle c (.rewritten (newText scan v c n))) }

def rewriteVaultClearsOnlineOnly : VaultRewriter := fun scan v c notes =>
  { rewriteVault scan v c notes with
    notes := (rewriteVault scan v c notes).notes.map (fun n => { n with onlineOnly := false }) }

def returnMovedFilesOnly : Returner := fun _ c p =>
  match c.moves.find? (fun m => m.new == p) with
  | some m => m.old
  | none => p

def undoByReverseRename : Undoer := fun scan v c _ _ files _ _ notes =>
  some ⟨files.map (undoPath v c), (rewriteVault scan v c.reverse notes).notes,
    (rewriteVault scan v c.reverse notes).skipped, []⟩

def undoEditedSince : Undoer := fun scan v c edits recorded files visible visible' notes =>
  (undo scan v c edits recorded files visible visible' notes).map (fun u =>
    { u with notes := notes.map (fun n =>
        match edits.find? (fun e => e.new == n.path && !n.onlineOnly) with
        | some e => { n with path := undoPath v c n.path, text := e.was, indexed := some e.was }
        | none => { n with path := undoPath v c n.path }) })

def undoWritesOnlineOnly : Undoer := fun scan v c edits recorded files visible visible' notes =>
  (undo scan v c edits recorded files visible visible'
    (notes.map (fun n => { n with onlineOnly := false }))).map (fun u => { u with
      notes := (u.notes.zip notes).map (fun e => { e.1 with onlineOnly := e.2.onlineOnly }) })

def undoRecreatesDeleted : Undoer := fun scan v c edits recorded files visible visible' notes =>
  let deleted := edits.filter (fun e => !notes.any (fun n => n.path == e.new))
  (undo scan v c edits recorded files visible visible' notes).map (fun u =>
    { u with notes := u.notes ++ deleted.map (fun e => ⟨e.old, e.was, some e.was, false⟩) })

def undoSilently : Undoer := fun scan v c edits recorded files visible visible' notes =>
  (undo scan v c edits recorded files visible visible' notes).map (fun u => { u with skipped := [] })

def undoOnlineOnlyAsChanged : Undoer := fun scan v c edits recorded files visible visible' notes =>
  (undo scan v c edits recorded files visible visible' notes).map (fun u =>
    { u with skipped := u.skipped.map (fun e =>
        (e.1, if e.2 == .onlineOnly then .contentChanged else e.2)) })

def undoClearsOnlineOnly : Undoer := fun scan v c edits recorded files visible visible' notes =>
  (undo scan v c edits recorded files visible visible' notes).map (fun u =>
    { u with notes := u.notes.map (fun n => { n with onlineOnly := false }) })

def undoReportsOwnEditsOnly : Undoer := fun scan v c edits recorded files visible visible' notes =>
  (undo scan v c edits recorded files visible visible' notes).map (fun u => { u with broken := [] })

def undoReporting (breaks : Scan → Volume → Change → List Edit → List Stray → List Path →
    List Path → Note → Bool) : Undoer := fun scan v c edits recorded files visible visible' notes =>
  (undo scan v c edits recorded files visible visible' notes).map (fun u =>
    { u with broken := (notes.filter (breaks scan v c edits recorded visible visible')).map (fun n =>
        undoPath v c n.path) })

theorem default_reporting_is_undo : undoReporting breaksLinks = undo := by
  funext scan v c edits recorded files visible visible' notes
  simp only [undoReporting, undo]
  split <;> rfl

def lostLinks (scan : Scan) (v : Volume) (c : Change) (edits : List Edit)
    (visible visible' : List Path) (n : Note) : List Stray :=
  if visible.contains n.path then strays scan v c visible n visible' (undoNote v c edits n) else []

def undoIgnoresRecord : Undoer := undoReporting (fun scan v c edits _ visible visible' n =>
  breaksLinks scan v c edits [] visible visible' n)

def undoForgetsRevealedNotes : Undoer := fun scan v c edits recorded files visible visible' notes =>
  undo scan v c edits (recorded.filter (fun s => c.before.contains (undoPath v c s.note))) files visible
    visible' notes

def undoExcusesAnyCopy : Undoer := undoReporting (fun scan v c edits recorded visible visible' n =>
  n.indexed.isSome &&
    (lostLinks scan v c edits visible visible' n).any (fun s => !recorded.contains s))

def undoExcusesOldResolution : Undoer := undoReporting (fun scan v c edits _ visible visible' n =>
  n.indexed.isSome && (lostLinks scan v c edits visible visible' n).any (fun s =>
    s.withoutRename != resolve v c.before (undoPath v c n.path) s.target))

def undoReportsUnindexed : Undoer := undoReporting (fun scan v c edits recorded visible visible' n =>
  newlyStray recorded (lostLinks scan v c edits visible visible' n))

def undoReportsIgnoredNotes : Undoer := undoReporting (fun scan v c edits recorded visible visible' n =>
  n.indexed.isSome &&
    newlyStray recorded (strays scan v c visible n visible' (undoNote v c edits n)))

def undoAssumesVisibilityStays : Undoer := fun scan v c edits recorded files visible _ notes =>
  undo scan v c edits recorded files visible (visible.map (undoPath v c)) notes

def undoResolvesEveryEntry : Undoer := fun scan v c edits recorded files _ _ notes =>
  undo scan v c edits recorded files files (files.map (undoPath v c)) notes

def undoOverExisting : Undoer := fun scan v c edits recorded files visible visible' notes =>
  some ⟨files.map (undoPath v c), notes.map (undoNote v c edits), edits.filterMap (undoSkip notes),
    (notes.filter (breaksLinks scan v c edits recorded visible visible')).map (fun n =>
      undoPath v c n.path)⟩

def undoOverHidden : Undoer := fun scan v c edits recorded files visible visible' notes =>
  (undo scan v c edits recorded visible visible visible' notes).map (fun u =>
    { u with files := files.map (undoPath v c) })

def undoTimid : Undoer := fun scan v c edits recorded files visible visible' notes =>
  if files.any (fun p => files.any (fun q => p != q && v.key p == v.key q)) then none
  else undo scan v c edits recorded files visible visible' notes

def undoComparingSpellings : Undoer := fun scan v c edits recorded files visible visible' notes =>
  if (files.map (undoPath v c)).eraseDups.length < files.length then none
  else undoOverExisting scan v c edits recorded files visible visible' notes

def backlinksByKey : BacklinkFinder := fun scan v _ notes dst =>
  if notes.any (fun n => n.path == dst) then
    notes.flatMap (fun n =>
      ((List.range (linksOf scan n.text).length).filter (fun i =>
        ((linksOf scan n.text)[i]?.bind (fun s => locate n.path (destAt n.text s).raw)).map
          (fun l => v.key l.path) == some (v.key dst))).map (fun i => (n.path, i)))
  else []

def backlinksFromOthers : BacklinkFinder := fun scan v visible notes dst =>
  (backlinks scan v visible notes dst).filter (fun e => e.1 != dst)

def backlinksAmongNotes : BacklinkFinder := fun scan v _ notes dst =>
  backlinks scan v (notes.map (·.path)) notes dst

def backlinksOfAttachments : BacklinkFinder := fun scan v visible notes dst =>
  notes.flatMap (fun n =>
    ((List.range (linksOf scan n.text).length).filter
      (fun i => linkTarget scan v visible n i == some dst)).map (fun i => (n.path, i)))

theorem wrong_no_percent_breaks_any_spelling : ¬ AnySpellingNamesTheFile locateWithoutPercent := by
  intro h
  have := (h [] (b "a.md") [(97, .plain), (32, .upperHex), (98, .plain)] [] (by decide +kernel)
    (by decide +kernel)).1
  revert this
  decide +kernel

theorem wrong_strict_percent_breaks_any_spelling : ¬ AnySpellingNamesTheFile locateStrictPercent := by
  intro h
  have := (h [] (b "a.md") (plainly "100% done.md") [] (by decide +kernel) (by decide +kernel)).1
  revert this
  decide +kernel

theorem wrong_from_root_breaks_any_spelling : ¬ AnySpellingNamesTheFile locateFromRoot := by
  intro h
  have := (h (path "d") (b "a.md") [(98, .plain)] [] (by decide +kernel) (by decide +kernel)).1
  revert this
  decide +kernel

theorem wrong_rejects_www_segments_breaks_any_spelling :
    ¬ AnySpellingNamesTheFile locateRejectsWwwSegments := by
  intro h
  have := (h [] (b "a.md") (plainly "www.b.md") [] (by decide +kernel) (by decide +kernel)).1
  revert this
  decide +kernel

theorem wrong_from_root_breaks_folders_are_walked : ¬ FoldersAreWalked locateFromRoot := by
  intro h
  have := (h [] (b "x") (b "a.md") [(100, .plain)] (b "b.md")).2.2.2.2.2 (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_literal_dots_breaks_folders_are_walked : ¬ FoldersAreWalked locateLiteralDots := by
  intro h
  have := (h [] (b "x") (b "a.md") [(dot, .upperHex), (dot, .upperHex)] (b "b.md")).2.2.2.1
    (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_inside_only_breaks_outside_targets : ¬ OutsideTargetsAreNamed locateInsideOnly := by
  intro h
  have := h (path "d") (b "a.md") 1 (b "x/y.png") (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_unescaped_breaks_escapes_are_transparent : ¬ EscapesAreTransparent locateUnescaped := by
  intro h
  have := h (path "n.md") (b "a\\/b.md") (b "a/b.md") (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_folders_breaks_every_other_target_is_a_path : ¬ EveryOtherTargetIsAPath locateFolders := by
  intro h
  have := (h (path "n.md") (b "dir/#h")).mpr
    (.folder (b "dir") (b "#h") (by decide +kernel) (has_fragment (b "h")))
  revert this
  decide +kernel

theorem wrong_decoding_first_breaks_every_other_target_is_a_path :
    ¬ EveryOtherTargetIsAPath locateDecodingFirst := by
  intro h
  have := (h (path "n.md") (b "dir%2Fb.md")).mpr
    (.encodedSlash (b "dir") (b "b.md") 70 (by decide +kernel) (.inl rfl))
  revert this
  decide +kernel

theorem wrong_lowercase_www_breaks_every_other_target_is_a_path :
    ¬ EveryOtherTargetIsAPath locateLowercaseWww := by
  intro h
  have := (h (path "n.md") (b "WWW.x.org")).mpr (.web 87 87 87 (b "x.org") (by decide))
  revert this
  decide +kernel

theorem wrong_clamp_breaks_never_leaves_vault : ¬ NeverLeavesVault resolveClamped := by
  intro h
  have := h insensitive (files ["b.md"]) (path "a.md") 1 (b "b.md") (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_no_scheme_breaks_non_files : ¬ NonFilesNeverResolve resolveUrls := by
  intro h
  have := h insensitive (files ["mailto:b.md"]) (path "a.md") (b "mailto:b.md")
    (.url 109 (b "ailto") (b "b.md") (by decide) (by decide +kernel))
  revert this
  decide +kernel

theorem wrong_folders_breaks_non_files : ¬ NonFilesNeverResolve resolveFolders := by
  intro h
  have := h insensitive (files ["dir"]) (path "a.md") (b "dir/#h")
    (.folder (b "dir") (b "#h") (by decide +kernel) (has_fragment (b "h")))
  revert this
  decide +kernel

theorem wrong_web_addresses_breaks_non_files : ¬ NonFilesNeverResolve resolveWebAddresses := by
  intro h
  have := h insensitive (files ["www.b.md"]) (path "a.md") (b "www.b.md")
    (.web 119 119 119 (b "b.md") (by decide))
  revert this
  decide +kernel

theorem wrong_ignoring_case_breaks_best_match : ¬ ResolvesToBestMatch resolveIgnoringCase := by
  intro h
  obtain ⟨w, hw, hb⟩ := (h sensitive (files ["B.md"]) (path "a.md") (b "b.md") (path "B.md")).mp
    (by decide +kernel)
  have hl : locate (path "a.md") (b "b.md") = some (here (path "b.md")) := by decide +kernel
  rw [hl] at hw
  cases hw
  have := hb.2.1 rfl
  revert this
  decide +kernel

theorem wrong_least_key_breaks_best_match : ¬ ResolvesToBestMatch resolveLeastKey := by
  intro h
  obtain ⟨w, hw, hb⟩ := (h insensitive sharedKey (path "a.md") (b "straße.md")
    (path "strasse.md")).mp (by decide +kernel)
  have hl : locate (path "a.md") (b "straße.md") = some (here (path "straße.md")) := by
    decide +kernel
  rw [hl] at hw
  cases hw
  have := hb.2.2.2.1 (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_first_found_breaks_discovery_order : ¬ DiscoveryOrderIrrelevant resolveFirstFound := by
  intro h
  have := h insensitive sharedKey sharedKey.reverse (path "a.md") (b "STRASSE.md")
    (fun _ => List.mem_reverse.symm)
  revert this
  decide +kernel

theorem wrong_first_found_breaks_narrower_set : ¬ NarrowerSetAgrees resolveFirstFound := by
  intro h
  have := h insensitive sharedKey sharedKey.reverse (path "a.md") (b "STRASSE.md")
    (path "straße.md") (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_inside_only_breaks_written_target_names_location :
    ¬ WrittenTargetNamesLocation writeInsideOnly := by
  intro h
  have := h (path "d/a.md") ⟨1, path "x.png"⟩ [] (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_unguarded_breaks_written_target_names_location :
    ¬ WrittenTargetNamesLocation writeUnguarded := by
  intro h
  have := h (path "a.md") (here (path "www.b.md")) [] (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_through_root_breaks_written_target_is_shortest :
    ¬ WrittenTargetIsShortest writeThroughRoot := by
  intro h
  have := h.1 (path "d") [] (path "b.md") (b "a.md") (by decide +kernel) (.inr (by decide +kernel))
  revert this
  decide +kernel

theorem wrong_decoded_bytes_breaks_written_target_is_shortest :
    ¬ WrittenTargetIsShortest (writeWith encodeEachByte) := by
  intro h
  have := h.1 [] [] [[233]] (b "a.md") (by decide +kernel) (.inr (by decide +kernel))
  revert this
  decide +kernel

theorem wrong_encoded_accents_breaks_written_target_is_shortest :
    ¬ WrittenTargetIsShortest (writeWith encodeNonAscii) := by
  intro h
  have := h.1 [] [] (path "é.md") (b "a.md") (by decide +kernel) (.inr (by decide +kernel))
  revert this
  decide +kernel

theorem wrong_unencoded_breaks_written_target_resolves : ¬ WrittenTargetResolves writeUnencoded := by
  intro h
  have := h insensitive (files ["C# notes.md"]) (path "a.md") (path "C# notes.md") []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_from_root_breaks_written_target_resolves : ¬ WrittenTargetResolves writeFromRoot := by
  intro h
  have := h insensitive (files ["d/a.md", "d/b.md"]) (path "d/a.md") (path "d/b.md") []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_unencoded_breaks_written_target_reads_back :
    ¬ WrittenTargetReadsBack writeUnencoded := by
  intro h
  have := h (path "a.md") (here (path "x>y.md")) [] [] (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_sequence_breaks_moves_apply_as_a_set : ¬ MovesApplyAsASet moveInSequence := by
  intro h
  have := (h chain (by decide +kernel)).1 (move "a.md" "b.md") (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_occupancy_breaks_follows_the_file : ¬ FollowsTheFile followOccupancy := by
  intro h
  have := (h replaced (by decide +kernel)).2 (path "p/a.md") (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_never_carries_breaks_carried : ¬ CarriedByDeepestRenamedFolder carryNever := by
  intro h
  have := (h insensitive nested (by decide +kernel)).2.1 (path "p/x.md") (move "p" "q")
    (by decide +kernel) 1 (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro j h1 h2
      have : j = 2 := by
        have : (path "p/x.md").length = 2 := by decide +kernel
        omega
      subst this
      decide +kernel)
  revert this
  decide +kernel

theorem nested_deepest :
    ∀ j, 2 < j → j ≤ (path "P/Sub/x.md").length → ∀ h ∈ nested.folders,
      pick insensitive nested.knownFolders ((path "P/Sub/x.md").take j) ≠ some h.old := by
  intro j h1 h2
  have : j = 3 := by
    have : (path "P/Sub/x.md").length = 3 := by decide +kernel
    omega
  subst this
  decide +kernel

theorem wrong_exact_breaks_carried : ¬ CarriedByDeepestRenamedFolder carryExact := by
  intro h
  have := (h insensitive nested (by decide +kernel)).2.1 (path "P/Sub/x.md") (move "p/sub" "r")
    (by decide +kernel) 2 (by decide) (by decide +kernel) (by decide +kernel) nested_deepest
  revert this
  decide +kernel

theorem wrong_shallowest_breaks_carried : ¬ CarriedByDeepestRenamedFolder carryShallowest := by
  intro h
  have := (h insensitive nested (by decide +kernel)).2.1 (path "P/Sub/x.md") (move "p/sub" "r")
    (by decide +kernel) 2 (by decide) (by decide +kernel) (by decide +kernel) nested_deepest
  revert this
  decide +kernel

theorem wrong_text_prefix_breaks_folder_rename :
    ¬ FolderRenameMovesEveryFile renameFolderByText := by
  intro h
  have := (h insensitive folderFiles (path "Old") (path "New") (by decide +kernel)).2.2.1
    (path "Older/c.md") (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_top_level_breaks_folder_rename :
    ¬ FolderRenameMovesEveryFile renameFolderTopLevel := by
  intro h
  have := (h insensitive folderFiles (path "Old") (path "New") (by decide +kernel)).2.2.1
    (path "Old/sub/b.md") (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_files_only_breaks_folder_rename :
    ¬ FolderRenameMovesEveryFile renameFolderFilesOnly := by
  intro h
  have := ((h insensitive folderFiles (path "Old") (path "New") (by decide +kernel)).2.2.2.1
    (path "gone.md")).2
  revert this
  decide +kernel

theorem wrong_forgets_others_breaks_folder_rename :
    ¬ FolderRenameMovesEveryFile renameFolderForgetsOthers := by
  intro h
  have := (h insensitive folderFiles (path "Old") (path "New") (by decide +kernel)).2.1
  revert this
  decide +kernel

theorem wrong_with_siblings_breaks_folder_rename :
    ¬ FolderRenameMovesEveryFile renameFolderWithSiblings := by
  intro h
  have := (h insensitive folderFiles (path "Old") (path "New") (by decide +kernel)).2.2.2.2
    (path "elsewhere/x.md") (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_inbound_only_breaks_rename_keeps_target :
    ¬ RenameKeepsTarget (rewriteDestWith inboundOnly) := by
  intro h
  have := h insensitive basic (path "a.md") (angle "d/n.md") (path "d/n.md") (path "d/n.md")
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

def shadowing : Change :=
  change ["strasse.md", "other.md", "n.md"] [("other.md", "straße.md")]

theorem wrong_moved_files_only_breaks_rename_keeps_target :
    ¬ RenameKeepsTarget (rewriteDestWith movedFilesOnly) := by
  intro h
  have := h insensitive shadowing (path "n.md") (angle "straße.md") (path "strasse.md")
    (path "strasse.md") (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_sequence_breaks_rename_keeps_target :
    ¬ RenameKeepsTarget (rewriteDestWith sequential) := by
  intro h
  have := h insensitive chained (path "n.md") (angle "a.md") (path "a.md") (path "b.md")
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_leaves_dangling_breaks_moved_note_keeps_vacant_location :
    ¬ MovedNoteKeepsVacantLocation (rewriteDestWith leavesDangling) := by
  intro h
  have := h insensitive relocated (path "p/a.md") (angle "x.md") (here (path "p/x.md"))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_ignores_folders_breaks_moved_note_keeps_vacant_location :
    ¬ MovedNoteKeepsVacantLocation (rewriteDestWith ignoresFolders) := by
  intro h
  have := h insensitive nested (path "p/a.md") (angle "x.md") (here (path "p/x.md"))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_carries_for_every_note_breaks_unmoved_note :
    ¬ UnmovedNoteLeavesVacantLinks (rewriteDestWith carriesForEveryNote) := by
  intro h
  have := h insensitive (renameFolder (files ["p/a.md", "n.md"]) (path "p") (path "q"))
    (path "n.md") (angle "p/x.md") (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_names_own_file_breaks_non_files_untouched :
    ¬ NonFilesUntouched rewriteNamesOwnFile := by
  intro h
  have := h insensitive basic (path "a.md") (angle "#h") (.fragment (b "h"))
  revert this
  decide +kernel

theorem wrong_folder_links_breaks_non_files_untouched : ¬ NonFilesUntouched rewriteFolderLinks := by
  intro h
  have := h insensitive basic (path "a.md") (angle "d/#h")
    (.folder (b "d") (b "#h") (by decide +kernel) (has_fragment (b "h")))
  revert this
  decide +kernel

theorem wrong_web_addresses_breaks_non_files_untouched :
    ¬ NonFilesUntouched rewriteWebAddresses := by
  intro h
  have := h insensitive basic (path "a.md") (bare "www.x.org")
    (.web 119 119 119 (b "x.org") (by decide))
  revert this
  decide +kernel

theorem wrong_leaves_dangling_breaks_dangling_captured_only_by_arrival :
    ¬ DanglingCapturedOnlyByArrival (rewriteDestWith leavesDangling) := by
  intro h
  have := h insensitive relocated (path "p/a.md") (angle "x.md") (path "q/x.md")
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

def namesake : Change := change ["a.md", "n.md", "q/x.md"] [("a.md", "b.md")]

theorem wrong_repairs_by_name_breaks_dangling_captured_only_by_arrival :
    ¬ DanglingCapturedOnlyByArrival (rewriteDestWith repairsByName) := by
  intro h
  have := h insensitive namesake (path "n.md") (angle "x.md") (path "q/x.md") (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_always_rewrites_breaks_edited_only_when_needed :
    ¬ EditedOnlyWhenNeeded (rewriteDestWith alwaysRewrites) := by
  intro h
  obtain ⟨was, now, stillAims, ha, hn⟩ := (h insensitive basic (path "d/n.md") (bare "../d/m.md")
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).mp (by decide +kernel)
  cases ha with
  | file dst dst' hr hf =>
    have e1 : resolve insensitive basic.before (path "d/n.md") (bare "../d/m.md").raw =
        some (path "d/m.md") := by decide +kernel
    rw [e1] at hr
    cases hr
    have e2 : basic.follow (path "d/m.md") = some (path "d/m.md") := by decide +kernel
    rw [e2] at hf
    cases hf
    revert hn
    decide +kernel
  | location _ hm _ =>
    revert hm
    decide +kernel

theorem wrong_stays_bare_breaks_edited_link_is_canonical :
    ¬ EditedLinkIsCanonical (rewriteDestWith staysBare) := by
  intro h
  obtain ⟨h1, h2, _⟩ := sat_edited_link_is_canonical
  have := h insensitive basic (path "d/n.md") (bare "../a.md") _ _ _ h1 h2 (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_drops_fragment_breaks_fragment_kept :
    ¬ FragmentKept (rewriteDestWith dropsFragment) := by
  intro h
  have := (h insensitive basic (path "d/n.md") (angle "../a.md#h") (by decide +kernel)).2.1
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_copies_fragment_breaks_rewritten_destination_reads_back :
    ¬ RewrittenDestinationReadsBack (rewriteDestWith copiesFragment) := by
  intro h
  have := h insensitive basic (path "d/n.md") (bare "../a.md#x>y") (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_always_rewrites_breaks_unaffected_untouched :
    ¬ UnaffectedUntouched (rewriteDestWith alwaysRewrites) := by
  intro h
  obtain ⟨h1, h2, h3, h4, _⟩ := sat_unaffected_untouched
  have := h insensitive basic (path "d/n.md") (bare "m.md") h1 h2 (by
    intro w hw
    rw [h3] at hw
    cases hw
    exact h4)
  revert this
  decide +kernel

theorem wrong_stale_offsets_breaks_only_destinations_change :
    ¬ OnlyDestinationsChange planStaleOffsets := by
  intro h
  have := (h scan insensitive basic inbound _ rfl).2
  revert this
  decide +kernel

theorem wrong_parser_order_breaks_only_destinations_change :
    ¬ OnlyDestinationsChange (planWith {} { sorted := false, rescan := false }) := by
  intro h
  have := (h scan insensitive basic linkedImage (rebuild linkedImage.text 0 ((scan linkedImage.text).map
    (fun s => (s, rewriteDest insensitive basic (path "d/n.md") (destAt linkedImage.text s)))))
    (by decide +kernel)).2
  revert this
  decide +kernel

theorem wrong_no_rescan_breaks_rewritten_links_read_back :
    ¬ RewrittenLinksReadBack (planWith {} { rescan := false }) := by
  intro h
  have := h scan insensitive basic declared (newText scan insensitive basic declared)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_decoded_bytes_breaks_rewritten_text_is_utf8 :
    ¬ RewrittenTextIsUtf8 (planWith (encodesWith encodeEachByte) {}) := by
  intro h
  have := h scan insensitive movesN (note "d/n.md" "[p](<caf%E9.pdf>)")
    (b "[p](<../d/caf" ++ 233 :: b ".pdf>)") (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_lead_byte_breaks_rewritten_text_is_utf8 :
    ¬ RewrittenTextIsUtf8 (planWith (encodesWith encodeByLeadByte) {}) := by
  intro h
  have := h scan insensitive movesN (note "d/n.md" "[p](<a%C3>)")
    (b "[p](<../d/a" ++ 195 :: b ">)") (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_skips_dead_links_breaks_outcome_is_justified : ¬ OutcomeIsJustified planSkipsDeadLinks := by
  intro h
  exact absurd (((h scan insensitive movesN notText).2.2.1).1 (by decide +kernel)).2.2.2.2
    (by decide +kernel)

theorem basic_unsettled (n : Note) (h : needsEdit scan insensitive basic n = true) :
    ¬ EveryLinkSettled scan insensitive basic n := by
  intro hs
  have he : ∀ e ∈ newDests scan insensitive basic n, ¬ (e.2 != destAt n.text e.1) = true := by
    intro e he
    obtain ⟨s, hm, rfl⟩ := List.mem_map.mp he
    simp [hs s hm]
  obtain ⟨e, hm, hd⟩ := List.any_eq_true.mp h
  exact he e hm hd

theorem wrong_no_rescan_breaks_outcome_is_justified :
    ¬ OutcomeIsJustified (planWith {} { rescan := false }) := by
  intro h
  have := (h scan insensitive basic declared).2.2.1.mpr
    ⟨by decide +kernel, basic_unsettled declared (by decide +kernel), by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  revert this
  decide +kernel

theorem wrong_no_content_check_breaks_outcome_is_justified :
    ¬ OutcomeIsJustified (planWith {} { content := false }) := by
  intro h
  have := (h scan insensitive basic retyped).2.1.mpr
    ⟨by decide +kernel, basic_unsettled retyped (by decide +kernel), by decide +kernel,
      by decide +kernel⟩
  revert this
  decide +kernel

theorem wrong_reports_unindexed_breaks_outcome_is_justified :
    ¬ OutcomeIsJustified (planWith {} { scope := fun _ _ => true }) := by
  intro h
  have := (h scan insensitive basic unindexed).1.mpr (.inl (by decide +kernel))
  revert this
  decide +kernel

theorem wrong_rewrites_revealed_breaks_outcome_is_justified :
    ¬ OutcomeIsJustified (planWith {} { scope := inUndoRecord }) := by
  intro h
  have := (h scan insensitive archivesN.reverse (note ".archive/n.md" "[a](<a.md>)")).1.mpr
    (.inl (by decide +kernel))
  revert this
  decide +kernel

theorem wrong_timid_breaks_outcome_is_justified : ¬ OutcomeIsJustified planTimid := by
  intro h
  have := ((h scan insensitive basic inbound).2.2.1.mp (by decide +kernel)).2.2.2.2
  exact this (by decide +kernel)

theorem wrong_writes_online_only_breaks_outcome_is_justified :
    ¬ OutcomeIsJustified (planWith {} { online := false }) := by
  intro h
  have := (h scan insensitive basic cloudNote).2.2.2.1.mpr
    ⟨by decide +kernel, basic_unsettled cloudNote (by decide +kernel), by decide +kernel⟩
  revert this
  decide +kernel

theorem wrong_online_only_as_changed_breaks_outcome_is_justified :
    ¬ OutcomeIsJustified planOnlineOnlyAsChanged := by
  intro h
  have := ((h scan insensitive basic cloudNote).2.1.mp (by decide +kernel)).2.2.1
  revert this
  decide +kernel

theorem wrong_reports_every_online_only_breaks_outcome_is_justified :
    ¬ OutcomeIsJustified planReportsEveryOnlineOnly := by
  intro h
  have := ((h scan insensitive basic (neverRead "d/m.md")).2.2.2.1.mp (by decide +kernel)).2.1
  refine this (fun s hs => ?_)
  have e : linksOf scan (neverRead "d/m.md").text = [] := by decide +kernel
  rw [e] at hs
  cases hs

theorem wrong_empties_linkless_breaks_whole_vault_after_rename :
    ¬ WholeVaultAfterRename rewriteVaultEmptiesLinkless := by
  intro h
  have := (h scan insensitive basic [note "d/m.md" "no links"]).1
  revert this
  decide +kernel

theorem wrong_drops_unchanged_breaks_whole_vault_after_rename :
    ¬ WholeVaultAfterRename rewriteVaultDropsUnchanged := by
  intro h
  have := (h scan insensitive basic [note "d/m.md" "no links"]).1
  revert this
  decide +kernel

theorem wrong_old_copies_breaks_whole_vault_after_rename :
    ¬ WholeVaultAfterRename rewriteVaultKeepsOldCopies := by
  intro h
  have := (h scan insensitive basic [note "a.md" "no links"]).1
  revert this
  decide +kernel

theorem wrong_silent_skip_breaks_whole_vault_after_rename :
    ¬ WholeVaultAfterRename rewriteVaultSilently := by
  intro h
  have := (h scan insensitive basic [declared]).2.1
  revert this
  decide +kernel

theorem wrong_write_despite_skip_breaks_whole_vault_after_rename :
    ¬ WholeVaultAfterRename rewriteVaultDespiteSkip := by
  intro h
  have := (h scan insensitive basic [declared]).1
  revert this
  decide +kernel

theorem wrong_without_log_breaks_whole_vault_after_rename :
    ¬ WholeVaultAfterRename rewriteVaultWithoutLog := by
  intro h
  have := (h scan insensitive basic [inbound]).2.2
  revert this
  decide +kernel

theorem wrong_clears_online_only_breaks_whole_vault_after_rename :
    ¬ WholeVaultAfterRename rewriteVaultClearsOnlineOnly := by
  intro h
  have := (h scan insensitive basic [cloudNote]).1
  revert this
  decide +kernel

theorem wrong_forgets_strays_breaks_records_redirected_links :
    ¬ RecordsRedirectedLinks rewriteVaultForgetsStrays := by
  intro h
  have := h scan insensitive renameBesideM [note "m.md" "[b](<b.md>)"] ⟨path "m.md", b "b.md", none⟩
  revert this
  decide +kernel

theorem wrong_captures_only_breaks_records_redirected_links :
    ¬ RecordsRedirectedLinks rewriteVaultRecordsCapturesOnly := by
  intro h
  have := h scan insensitive swapFiles recapturing ⟨path "n.md", b "a.md", some (path "a.md")⟩
  revert this
  decide +kernel

theorem wrong_rename_scope_only_breaks_records_redirected_links :
    ¬ RecordsRedirectedLinks rewriteVaultRecordsRenameScopeOnly := by
  intro h
  have := h scan insensitive archivesN.reverse [note ".archive/n.md" "[a](<a.md>)"]
    ⟨path "n.md", b "a.md", none⟩
  revert this
  decide +kernel

theorem wrong_each_target_once_breaks_records_redirected_links :
    ¬ RecordsRedirectedLinks rewriteVaultRecordsEachTargetOnce := by
  intro h
  have := h scan insensitive swapFiles recapturing ⟨path "n.md", b "a.md", some (path "a.md")⟩
  revert this
  decide +kernel

theorem wrong_in_sequence_breaks_notes_stay_distinct : ¬ NotesStayDistinct rewriteVaultInSequence := by
  intro h
  have := (h scan insensitive chained [note "a.md" "", note "b.md" ""] (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).1
  revert this
  decide +kernel

theorem wrong_no_rescan_breaks_no_link_silently_broken :
    ¬ NoLinkSilentlyBroken (rewriteVaultWith (planWith {} { rescan := false })) := by
  intro h
  have hs : (rewriteVaultWith (planWith {} { rescan := false }) scan insensitive basic
      [declared]).skipped = [] := by decide +kernel
  have hn : ∀ n' ∈ (rewriteVaultWith (planWith {} { rescan := false }) scan insensitive basic
      [declared]).notes, linkTarget scan insensitive basic.after n' 0 ≠ some (path "x/b c.md") := by
    decide +kernel
  rcases h scan insensitive basic [declared] declared 0 (path "a.md") (path "x/b c.md")
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) with ⟨why, hw, _⟩ | ⟨n', hm, _, _, ht⟩
  · rw [hs] at hw
    cases hw
  · exact hn n' hm ht

theorem wrong_writes_online_only_breaks_no_link_silently_broken :
    ¬ NoLinkSilentlyBroken (rewriteVaultWith (planWith {} { online := false })) := by
  intro h
  have hs : (rewriteVaultWith (planWith {} { online := false }) scan insensitive basic
      [cloudNote]).skipped = [] := by decide +kernel
  have hn : ∀ n' ∈ (rewriteVaultWith (planWith {} { online := false }) scan insensitive basic
      [cloudNote]).notes, n'.text ≠ cloudNote.text := by
    decide +kernel
  rcases h scan insensitive basic [cloudNote] cloudNote 0 (path "a.md") (path "x/b c.md")
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) with ⟨why, hw, _⟩ | ⟨n', hm, _, ht, _⟩
  · rw [hs] at hw
    cases hw
  · exact hn n' hm (ht (by decide +kernel))

theorem wrong_online_only_as_changed_breaks_no_link_silently_broken :
    ¬ NoLinkSilentlyBroken (rewriteVaultWith planOnlineOnlyAsChanged) := by
  intro h
  have hs : ∀ e ∈ (rewriteVaultWith planOnlineOnlyAsChanged scan insensitive basic
      [cloudNote]).skipped, e.2 ≠ .onlineOnly := by decide +kernel
  have hn : ∀ n' ∈ (rewriteVaultWith planOnlineOnlyAsChanged scan insensitive basic
      [cloudNote]).notes, linkTarget scan insensitive basic.after n' 0 ≠ some (path "x/b c.md") := by
    decide +kernel
  rcases h scan insensitive basic [cloudNote] cloudNote 0 (path "a.md") (path "x/b c.md")
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) with ⟨why, hw, ho⟩ | ⟨n', hm, _, _, ht⟩
  · exact hs _ hw (ho (by decide +kernel))
  · exact hn n' hm ht

theorem wrong_sequence_breaks_move_order_irrelevant :
    ¬ MoveOrderIrrelevant (planWith sequential {}) := by
  intro h
  have := h scan insensitive chained (note "n.md" "[a](<a.md>)") chain.reverse []
    (by decide +kernel) (by decide +kernel) (List.reverse_perm chain) (List.Perm.refl _)
  revert this
  decide +kernel

theorem wrong_parser_order_breaks_scan_order_irrelevant :
    ¬ ScanOrderIrrelevant (planWith {} { sorted := false }) := by
  intro h
  have := h scan destinationOrder insensitive basic linkedImage sat_scan_order_irrelevant.1
  revert this
  decide +kernel

theorem old_condition_rewrites_returning_notes :
    planWith {} { scope := inUndoRecord } scan insensitive archivesN.reverse
      (note ".archive/n.md" "[a](<a.md>)") = .rewritten (b "[a](<.archive/a.md>)") ∧
    planWith {} { scope := inUndoRecord } scan insensitive archivesNote.reverse
      (note ".archive/n.md" "[r](<../r.md>)") = .rewritten (b "[r](<../../r.md>)") := by
  decide +kernel

theorem wrong_rewrites_revealed_breaks_hidden_note_returns_untouched :
    ¬ HiddenNoteReturnsUntouched (planWith {} { scope := inUndoRecord }) := by
  intro h
  have := (h scan insensitive archivesNote archivesNote.reverse (note "p/s/n.md" "[r](<../r.md>)")
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).2.2
  revert this
  decide +kernel

def visibleBefore (c : Change) (n : Note) : Bool := n.indexed.isSome && c.before.contains n.path

theorem wrong_rewrites_departing_breaks_hidden_note_returns_untouched :
    ¬ HiddenNoteReturnsUntouched (planWith {} { scope := visibleBefore }) := by
  intro h
  have := (h scan insensitive archivesNote archivesNote.reverse (note "p/s/n.md" "[r](<../r.md>)")
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).2.2
  revert this
  decide +kernel

def outAndBackPlain : Note := note "b/x.md" "[y](<y.md>)"

theorem wrong_leaves_whatever_reaches_breaks_reverse_rename_restores_bytes :
    ¬ ReverseRenameRestoresBytes (planWith leavesWhateverReaches {}) := by
  intro h
  have := (h scan insensitive outAndBack outAndBackPlain (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).2.2
  revert this
  decide +kernel

theorem wrong_ignores_folders_breaks_reverse_rename_restores_bytes :
    ¬ ReverseRenameRestoresBytes (planWith ignoresFolders {}) := by
  intro h
  have := (h scan insensitive
    (renames (files ["p/a.md", "z.md"]) [move "p/a.md" "q/a.md", move "z.md" "p/x.md"] [move "p" "q"])
    (note "p/a.md" "[x](<x.md>)") (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).2.2
  revert this
  decide +kernel

theorem wrong_leaves_dangling_breaks_reverse_file_rename_restores_bytes :
    ¬ ReverseFileRenameRestoresBytes (planWith leavesDangling {}) := by
  intro h
  obtain ⟨_, h1, h2, h3, h4, h5, h6, h7, _⟩ := sat_reverse_file_rename_restores_bytes
  have := (h scan insensitive outAndBack.before (path "b/x.md") (path "a/x.md") settledNote h1 h2
    h3 h4 h5 h6 h7 (by decide +kernel)).2.2
  revert this
  decide +kernel

theorem wrong_leaves_whatever_reaches_breaks_reverse_folder_rename_restores_bytes :
    ¬ ReverseFolderRenameRestoresBytes (planWith leavesWhateverReaches {}) := by
  intro h
  have := (h scan insensitive (files ["b/p/a.md", "b/c.md"]) (path "b/p") (path "a/p")
    (note "b/p/a.md" "[c](<../c.md>)") (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).2.2
  revert this
  decide +kernel

theorem wrong_moved_files_only_breaks_reverse_rename_keeps_targets :
    ¬ ReverseRenameKeepsTargets (planWith movedFilesOnly {}) := by
  intro h
  have := (h scan insensitive shadowing (note "n.md" "[s](<straße.md>)") 0 (path "strasse.md")
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).2
  revert this
  decide +kernel

theorem wrong_moved_files_only_breaks_every_file_returns : ¬ EveryFileReturns returnMovedFilesOnly := by
  intro h
  have := ((h insensitive folderChange (path "q/sub/new.md") (by decide +kernel)).2
    (by decide +kernel)).2 (by decide +kernel)
  revert this
  decide +kernel

theorem renameA_taken : ∃ p ∈ files ["b.md", "n.md", "A.md"], ∃ q ∈ files ["b.md", "n.md", "A.md"],
    p ≠ q ∧ (undoPath insensitive renameA p ≠ p ∨ undoPath insensitive renameA q ≠ q) ∧
      ¬ (Returns insensitive renameA p ∧ Returns insensitive renameA q) ∧
      under insensitive (undoPath insensitive renameA p) (undoPath insensitive renameA q) = true := by
  decide +kernel

theorem wrong_over_existing_breaks_undo_never_overwrites : ¬ UndoNeverOverwrites undoOverExisting := by
  intro h
  have := (h scan insensitive renameA [] [] (files ["b.md", "n.md", "A.md"]) [] [] []).1.mpr
    renameA_taken
  revert this
  decide +kernel

theorem wrong_over_hidden_breaks_undo_never_overwrites : ¬ UndoNeverOverwrites undoOverHidden := by
  intro h
  have := ((h scan insensitive renameA [] [] (files ["b.md", "n.md", "a.md"]) renameA.after
    renameA.before []).2 ⟨files ["a.md", "n.md", "a.md"], [], [], []⟩ (by decide +kernel)).2
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_comparing_spellings_breaks_undo_never_overwrites :
    ¬ UndoNeverOverwrites undoComparingSpellings := by
  intro h
  have := (h scan insensitive renameA [] [] (files ["b.md", "n.md", "A.md"]) [] [] []).1.mpr
    renameA_taken
  revert this
  decide +kernel

theorem wrong_timid_breaks_undo_never_overwrites : ¬ UndoNeverOverwrites undoTimid := by
  intro h
  obtain ⟨p, hp, q, hq, hn⟩ := (h scan insensitive renameA [] []
    (files ["b.md", "n.md", "strasse.md", "straße.md"]) [] [] []).1.mp (by decide +kernel)
  have hall : ∀ p ∈ files ["b.md", "n.md", "strasse.md", "straße.md"],
      ∀ q ∈ files ["b.md", "n.md", "strasse.md", "straße.md"], ¬ (p ≠ q ∧
        (undoPath insensitive renameA p ≠ p ∨ undoPath insensitive renameA q ≠ q) ∧
        ¬ (Returns insensitive renameA p ∧ Returns insensitive renameA q) ∧
        under insensitive (undoPath insensitive renameA p) (undoPath insensitive renameA q) =
          true) := by
    decide +kernel
  exact hall p hp q hq hn

theorem wrong_edited_since_breaks_undo_inverts_only_own_edits :
    ¬ UndoInvertsOnlyOwnEdits undoEditedSince := by
  intro h
  have := ((h scan insensitive renameAmongFour fourEdits [] laterFiles laterFiles
    laterUndone.files laterNotes
    { laterUndone with notes := [note "n.md" "[a](<a.md>)", note "m.md" "[a](a.md)",
        evicted "o.md" "[a](<b.md>)", note "a.md" ""] }
    (by decide +kernel) (by decide +kernel)).2.1 1 (note "m.md" "more") (by decide +kernel)).2
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_writes_online_only_breaks_undo_inverts_only_own_edits :
    ¬ UndoInvertsOnlyOwnEdits undoWritesOnlineOnly := by
  intro h
  have := ((h scan insensitive renameAmongFour fourEdits [] laterFiles laterFiles
    laterUndone.files laterNotes
    ⟨laterUndone.files, [note "n.md" "[a](<a.md>)", note "m.md" "more", evicted "o.md" "[a](<a.md>)",
        note "a.md" ""], [(path "m.md", .contentChanged), (path "k.md", .noteMissing)], []⟩
    (by decide +kernel) (by decide +kernel)).2.1 2 (evicted "o.md" "[a](<b.md>)")
    (by decide +kernel)).2 (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_online_only_as_changed_breaks_undo_inverts_only_own_edits :
    ¬ UndoInvertsOnlyOwnEdits undoOnlineOnlyAsChanged := by
  intro h
  have := (h scan insensitive renameAmongFour fourEdits [] laterFiles laterFiles
    laterUndone.files laterNotes
    { laterUndone with skipped := [(path "m.md", .contentChanged), (path "k.md", .noteMissing),
        (path "o.md", .contentChanged)] } (by decide +kernel) (by decide +kernel)).2.2
  revert this
  decide +kernel

theorem wrong_clears_online_only_breaks_undo_inverts_only_own_edits :
    ¬ UndoInvertsOnlyOwnEdits undoClearsOnlineOnly := by
  intro h
  have := ((h scan insensitive renameAmongFour fourEdits [] laterFiles laterFiles
    laterUndone.files laterNotes
    { laterUndone with notes := [note "n.md" "[a](<a.md>)", note "m.md" "more",
        note "o.md" "[a](<b.md>)", note "a.md" ""] }
    (by decide +kernel) (by decide +kernel)).2.1 2 (evicted "o.md" "[a](<b.md>)")
    (by decide +kernel)).2 (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_recreates_deleted_breaks_undo_inverts_only_own_edits :
    ¬ UndoInvertsOnlyOwnEdits undoRecreatesDeleted := by
  intro h
  have := (h scan insensitive renameAmongFour fourEdits [] laterFiles laterFiles
    laterUndone.files laterNotes
    { laterUndone with notes := laterUndone.notes ++ [note "k.md" "[a](<a.md>)"] }
    (by decide +kernel) (by decide +kernel)).1
  revert this
  decide +kernel

theorem wrong_silent_breaks_undo_inverts_only_own_edits : ¬ UndoInvertsOnlyOwnEdits undoSilently := by
  intro h
  have := (h scan insensitive renameAmongFour fourEdits [] laterFiles laterFiles
    laterUndone.files laterNotes
    { laterUndone with skipped := [] } (by decide +kernel) (by decide +kernel)).2.2
  revert this
  decide +kernel

theorem wrong_reverse_rename_breaks_undo_inverts_only_own_edits :
    ¬ UndoInvertsOnlyOwnEdits undoByReverseRename := by
  intro h
  have := ((h scan insensitive swapFiles [] [] swapFiles.after swapFiles.after
    swapFiles.before [note "n.md" "[a](<a.md>)"] ⟨swapFiles.before, [note "n.md" "[a](<b.md>)"], [], []⟩
    (by decide +kernel) (by decide +kernel)).2.1 0 (note "n.md" "[a](<a.md>)") (by decide +kernel)).2
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_own_edits_only_breaks_undo_reports_broken_notes :
    ¬ UndoReportsBrokenNotes undoReportsOwnEditsOnly := by
  intro h
  have := ((h scan insensitive renameBesideM [] [] seen seen seen' [note "m.md" "[b](<b.md>)"]
    ⟨files ["a.md", "m.md", "k.md"], [note "m.md" "[b](<b.md>)"], [], []⟩ (by decide +kernel)).1
    (path "m.md")).mpr ⟨(note "m.md" "[b](<b.md>)", note "m.md" "[b](<b.md>)"), by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, ⟨path "m.md", b "b.md", none⟩,
      by decide +kernel⟩
  revert this
  decide +kernel

theorem wrong_excuses_any_copy_breaks_undo_reports_broken_notes :
    ¬ UndoReportsBrokenNotes undoExcusesAnyCopy := by
  intro h
  have := ((h scan insensitive renameBesideM [] captured seen seen seen'
    [note "m.md" "[b](<b.md>) [again](<b.md>)"]
    ⟨files ["a.md", "m.md", "k.md"], [note "m.md" "[b](<b.md>) [again](<b.md>)"], [], []⟩
    (by decide +kernel)).1 (path "m.md")).mpr
    ⟨(note "m.md" "[b](<b.md>) [again](<b.md>)", note "m.md" "[b](<b.md>) [again](<b.md>)"),
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      ⟨path "m.md", b "b.md", none⟩, by decide +kernel⟩
  revert this
  decide +kernel

theorem wrong_reports_unindexed_breaks_undo_reports_broken_notes :
    ¬ UndoReportsBrokenNotes undoReportsUnindexed := by
  intro h
  obtain ⟨e, he, _, hi, _⟩ := ((h scan insensitive renameBesideM [] [] seen seen seen'
    [unlisted "m.md" "[b](<b.md>)"]
    ⟨files ["a.md", "m.md", "k.md"], [unlisted "m.md" "[b](<b.md>)"], [], [path "m.md"]⟩
    (by decide +kernel)).1 (path "m.md")).mp (by decide +kernel)
  have hall : ∀ e ∈ [unlisted "m.md" "[b](<b.md>)"].zip [unlisted "m.md" "[b](<b.md>)"],
      ¬ e.1.indexed ≠ none := by decide +kernel
  exact hall e he hi

theorem wrong_reports_ignored_notes_breaks_undo_reports_broken_notes :
    ¬ UndoReportsBrokenNotes undoReportsIgnoredNotes := by
  intro h
  obtain ⟨e, he, _, _, hv, _⟩ := ((h scan insensitive archivesNote [] []
    (files [".archive/n.md", "p/r.md", "r.md"]) archivesNote.after archivesNote.before
    [note ".archive/n.md" "[r](<../r.md>)"]
    ⟨archivesNote.before, [note "p/s/n.md" "[r](<../r.md>)"], [], [path "p/s/n.md"]⟩
    (by decide +kernel)).1 (path "p/s/n.md")).mp (by decide +kernel)
  have hall : ∀ e ∈ [note ".archive/n.md" "[r](<../r.md>)"].zip [note "p/s/n.md" "[r](<../r.md>)"],
      e.1.path ∉ archivesNote.after := by decide +kernel
  exact hall e he hv

theorem wrong_assumes_visibility_stays_breaks_undo_reports_broken_notes :
    ¬ UndoReportsBrokenNotes undoAssumesVisibilityStays := by
  intro h
  have := ((h scan insensitive draftsTurnVisible [] [] draftsTurnVisible.after draftsTurnVisible.after
    draftsTurnVisible.before [note "q/n.md" "[d](<drafts/d.md>)"]
    ⟨draftFiles, [note "p/n.md" "[d](<drafts/d.md>)"], [], []⟩ (by decide +kernel)).1
    (path "p/n.md")).mpr
    ⟨(note "q/n.md" "[d](<drafts/d.md>)", note "p/n.md" "[d](<drafts/d.md>)"), by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      ⟨path "q/n.md", b "drafts/d.md", none⟩, by decide +kernel⟩
  revert this
  decide +kernel

def besideHidden : Change := renameFolder (files ["p/a.md", "n.md"]) (path "p") (path "q")

def linksToHidden : Note := note "n.md" "[x](<q/.x.md>)"

theorem wrong_resolves_every_entry_breaks_undo_reports_broken_notes :
    ¬ UndoReportsBrokenNotes undoResolvesEveryEntry := by
  intro h
  obtain ⟨e, he, _, _, _, s, hs⟩ := ((h scan insensitive besideHidden [] []
    (files ["q/a.md", "n.md", "q/.x.md"]) (files ["q/a.md", "n.md"]) besideHidden.before
    [linksToHidden]
    ⟨files ["p/a.md", "n.md", "p/.x.md"], [linksToHidden], [], [path "n.md"]⟩
    (by decide +kernel)).1 (path "n.md")).mp (by decide +kernel)
  have hall : ∀ e ∈ [linksToHidden].zip [linksToHidden],
      (linksOf scan e.1.text).length = 1 ∧
      losesFile scan insensitive besideHidden (files ["q/a.md", "n.md"]) e.1
        besideHidden.before e.2 0 = false := by
    decide +kernel
  obtain ⟨h1, h2⟩ := hall e he
  rw [losses, h1] at hs
  simp [List.range_succ, h2] at hs

theorem no_link_to_excuse (j : Nat) :
    losesFile scan insensitive draftsTurnVisible draftsTurnVisible.after
      (renamedNote scan insensitive draftsTurnVisible (note "p/n.md" "hi")) draftsTurnVisible.before
      (note "p/n.md" "hi") j = false := by
  have e : linksOf scan (renamedNote scan insensitive draftsTurnVisible (note "p/n.md" "hi")).text = [] := by
    decide +kernel
  simp [losesFile, linkTarget, e]

theorem unreported_addition_breaks_no_link_silently_broken_by_undo (u : Undoer)
    (hu : u scan insensitive draftsTurnVisible [] [] draftsTurnVisible.after draftsTurnVisible.after
      draftsTurnVisible.before [note "q/n.md" "[d](<drafts/d.md>)"] =
      some ⟨draftFiles, [note "p/n.md" "[d](<drafts/d.md>)"], [], []⟩) :
    ¬ NoLinkSilentlyBrokenByUndo u := by
  intro h
  have he : (rewriteVault scan insensitive draftsTurnVisible [note "p/n.md" "hi"]).edits = [] := by
    decide +kernel
  have hs : (rewriteVault scan insensitive draftsTurnVisible [note "p/n.md" "hi"]).strays = [] := by
    decide +kernel
  have hn : ∀ n' ∈ [note "p/n.md" "[d](<drafts/d.md>)"],
      linkTarget scan insensitive draftsTurnVisible.before n' 0 ≠
        some (undoPath insensitive draftsTurnVisible (path "q/drafts/d.md")) := by
    decide +kernel
  rcases h scan insensitive draftsTurnVisible [note "p/n.md" "hi"] draftsTurnVisible.after draftsTurnVisible.after
    draftsTurnVisible.before [note "q/n.md" "[d](<drafts/d.md>)"] _ (note "q/n.md" "[d](<drafts/d.md>)") 0 (path "q/drafts/d.md")
    (by rw [he, hs]; exact hu) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) with
    hb | ⟨n', hm, _, ht | ⟨m, hm', j, _, _, _, hl, _⟩⟩
  · cases hb
  · exact hn n' hm ht
  · have := List.mem_singleton.mp hm'
    subst this
    rw [no_link_to_excuse j] at hl
    cases hl

theorem wrong_own_edits_only_breaks_no_link_silently_broken_by_undo :
    ¬ NoLinkSilentlyBrokenByUndo undoReportsOwnEditsOnly :=
  unreported_addition_breaks_no_link_silently_broken_by_undo _ (by decide +kernel)

theorem wrong_excuses_old_resolution_breaks_no_link_silently_broken_by_undo :
    ¬ NoLinkSilentlyBrokenByUndo undoExcusesOldResolution :=
  unreported_addition_breaks_no_link_silently_broken_by_undo _ (by decide +kernel)

theorem wrong_assumes_visibility_stays_breaks_no_link_silently_broken_by_undo :
    ¬ NoLinkSilentlyBrokenByUndo undoAssumesVisibilityStays :=
  unreported_addition_breaks_no_link_silently_broken_by_undo _ (by decide +kernel)

theorem wrong_assumes_visibility_stays_breaks_undo_restores_the_vault :
    ¬ UndoRestoresTheVault undoAssumesVisibilityStays := by
  intro h
  obtain ⟨after, hu, _, _, _, hb⟩ := h scan insensitive archivesA archivesA.before archivedFiles
    [note "n.md" "[a](<a.md>)"] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : undoAssumesVisibilityStays scan insensitive archivesA
      (rewriteVault scan insensitive archivesA [note "n.md" "[a](<a.md>)"]).edits
      (rewriteVault scan insensitive archivesA [note "n.md" "[a](<a.md>)"]).strays archivedFiles
      archivesA.after archivesA.before
      (rewriteVault scan insensitive archivesA [note "n.md" "[a](<a.md>)"]).notes =
      some ⟨archivesA.before, [note "n.md" "[a](<a.md>)"], [], [path "n.md"]⟩ := by
    decide +kernel
  rw [e] at hu
  cases hu
  cases hb

theorem wrong_ignores_record_breaks_undo_restores_the_vault :
    ¬ UndoRestoresTheVault undoIgnoresRecord := by
  intro h
  obtain ⟨after, hu, _, _, _, hb⟩ := h scan insensitive renameBesideM
    renameBesideM.before renameBesideM.after [note "m.md" "[b](<b.md>)"] (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have e : undoIgnoresRecord scan insensitive renameBesideM
      (rewriteVault scan insensitive renameBesideM [note "m.md" "[b](<b.md>)"]).edits
      (rewriteVault scan insensitive renameBesideM [note "m.md" "[b](<b.md>)"]).strays
      renameBesideM.after renameBesideM.after renameBesideM.before
      (rewriteVault scan insensitive renameBesideM [note "m.md" "[b](<b.md>)"]).notes =
      some ⟨renameBesideM.before, [note "m.md" "[b](<b.md>)"], [], [path "m.md"]⟩ := by
    decide +kernel
  rw [e] at hu
  cases hu
  cases hb

theorem wrong_forgets_revealed_breaks_undo_restores_the_vault :
    ¬ UndoRestoresTheVault undoForgetsRevealedNotes := by
  intro h
  obtain ⟨after, hu, _, _, _, hb⟩ := h scan insensitive archivesN.reverse
    (files ["a.md", ".archive/n.md"]) archivesN.before [note ".archive/n.md" "[a](<a.md>)"]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : undoForgetsRevealedNotes scan insensitive archivesN.reverse
      (rewriteVault scan insensitive archivesN.reverse [note ".archive/n.md" "[a](<a.md>)"]).edits
      (rewriteVault scan insensitive archivesN.reverse [note ".archive/n.md" "[a](<a.md>)"]).strays
      archivesN.before archivesN.reverse.after archivesN.reverse.before
      (rewriteVault scan insensitive archivesN.reverse [note ".archive/n.md" "[a](<a.md>)"]).notes =
      some ⟨files ["a.md", ".archive/n.md"], [note ".archive/n.md" "[a](<a.md>)"], [],
        [path ".archive/n.md"]⟩ := by
    decide +kernel
  rw [e] at hu
  cases hu
  cases hb

theorem wrong_reverse_rename_breaks_undo_restores_the_vault :
    ¬ UndoRestoresTheVault undoByReverseRename := by
  intro h
  obtain ⟨after, hu, _, hn, _⟩ := h scan insensitive renameA renameA.before renameA.after
    [note "n.md" "[b](<b.md>)"] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : undoByReverseRename scan insensitive renameA
      (rewriteVault scan insensitive renameA [note "n.md" "[b](<b.md>)"]).edits
      (rewriteVault scan insensitive renameA [note "n.md" "[b](<b.md>)"]).strays renameA.after
      renameA.after renameA.before
      (rewriteVault scan insensitive renameA [note "n.md" "[b](<b.md>)"]).notes =
      some ⟨renameA.before, [note "n.md" "[b](<a.md>)"], [], []⟩ := by decide +kernel
  rw [e] at hu
  cases hu
  revert hn
  decide +kernel

theorem wrong_by_key_breaks_backlinks : ¬ BacklinksAreLinksBetweenNotes backlinksByKey := by
  intro h
  obtain ⟨_, n, hn, ht⟩ := ((h scan insensitive visibleFiles indexedNotes (path "strasse.md")).1
    (path "a.md") 0).mp (by decide +kernel)
  have hall : ∀ n ∈ indexedNotes, ¬ (n.path = path "a.md" ∧
      linkTarget scan insensitive visibleFiles n 0 = some (path "strasse.md")) := by
    decide +kernel
  exact hall n hn ht

theorem wrong_among_notes_breaks_backlinks : ¬ BacklinksAreLinksBetweenNotes backlinksAmongNotes := by
  intro h
  obtain ⟨_, n, hn, ht⟩ := ((h scan insensitive visibleFiles indexedNotes (path "strasse.md")).1
    (path "a.md") 0).mp (by decide +kernel)
  have hall : ∀ n ∈ indexedNotes, ¬ (n.path = path "a.md" ∧
      linkTarget scan insensitive visibleFiles n 0 = some (path "strasse.md")) := by
    decide +kernel
  exact hall n hn ht

theorem wrong_from_others_breaks_backlinks : ¬ BacklinksAreLinksBetweenNotes backlinksFromOthers := by
  intro h
  have := ((h scan insensitive visibleFiles indexedNotes (path "strasse.md")).1
    (path "strasse.md") 0).mpr
    ⟨by decide +kernel, indexedNotes[0], by decide +kernel, by decide +kernel, by decide +kernel⟩
  revert this
  decide +kernel

theorem wrong_of_attachments_breaks_backlinks :
    ¬ BacklinksAreLinksBetweenNotes backlinksOfAttachments := by
  intro h
  have := (((h scan insensitive visibleFiles indexedNotes (path "pic.png")).1
    (path "strasse.md") 1).mp (by decide +kernel)).1
  revert this
  decide +kernel

end AnthologyLinks.Examples
