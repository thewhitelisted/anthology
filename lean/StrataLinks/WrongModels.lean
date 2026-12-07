import StrataLinks.Witnesses

namespace StrataLinks.Examples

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

def writeUnencoded : Writer := fun src l => joinSegments (rawRelative src.dropLast l.path)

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
  content : Bool := true
  rescan : Bool := true
  sorted : Bool := true

def planWith (x : Variant) (g : Guards) : Planner := fun scan v c n =>
  let spans := fun t => if g.sorted then linksOf scan t else scan t
  let dests := (spans n.text).map (fun s => (s, rewriteDestWith x v c n.path (destAt n.text s)))
  let text := rebuild n.text 0 dests
  if !dests.any (fun e => e.2 != destAt n.text e.1) then .unchanged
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

def replaceAt (text : Bytes) (s : LinkSpan) (d : Dest) : Bytes :=
  text.take s.outerStart ++ d.render ++ text.drop s.outerStop

def planStaleOffsets : Planner := fun scan v c n =>
  .rewritten ((newDests scan v c n).foldl (fun text e => replaceAt text e.1 e.2) n.text)

def rewriteVaultWith (pl : Planner) : VaultRewriter := fun scan v c notes =>
  ⟨notes.map (fun n => n.settle c (pl scan v c n)),
    notes.filterMap (fun n => skipOf c n (pl scan v c n))⟩

def rewriteVaultSilently : VaultRewriter := fun scan v c notes =>
  { rewriteVault scan v c notes with skipped := [] }

def rewriteVaultDespiteSkip : VaultRewriter := fun scan v c notes =>
  { rewriteVault scan v c notes with
    notes := notes.map (fun n => ⟨c.move n.path, newText scan v c n, some (newText scan v c n)⟩) }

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
  have := h [] (b "a.md") [(97, .plain), (32, .upperHex), (98, .plain)] [] (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_strict_percent_breaks_any_spelling : ¬ AnySpellingNamesTheFile locateStrictPercent := by
  intro h
  have := h [] (b "a.md") (plainly "100% done.md") [] (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_from_root_breaks_any_spelling : ¬ AnySpellingNamesTheFile locateFromRoot := by
  intro h
  have := h (path "d") (b "a.md") [(98, .plain)] [] (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_from_root_breaks_dot_segments : ¬ DotSegments locateFromRoot := by
  intro h
  have := (h [] (b "a.md") [(100, .plain)] (b "b.md") (by decide +kernel)).2.1
  revert this
  decide +kernel

theorem wrong_inside_only_breaks_outside_targets : ¬ OutsideTargetsAreNamed locateInsideOnly := by
  intro h
  have := h (path "d/a.md") 1 (plainly "x.png") [] (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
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
  have := (h insensitive folderFiles (path "Old") (path "New") (by decide +kernel)).2.1
    (path "Older/c.md") (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_top_level_breaks_folder_rename :
    ¬ FolderRenameMovesEveryFile renameFolderTopLevel := by
  intro h
  have := (h insensitive folderFiles (path "Old") (path "New") (by decide +kernel)).2.1
    (path "Old/sub/b.md") (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_files_only_breaks_folder_rename :
    ¬ FolderRenameMovesEveryFile renameFolderFilesOnly := by
  intro h
  have := ((h insensitive folderFiles (path "Old") (path "New") (by decide +kernel)).2.2
    (path "gone.md")).2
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
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_ignores_folders_breaks_moved_note_keeps_vacant_location :
    ¬ MovedNoteKeepsVacantLocation (rewriteDestWith ignoresFolders) := by
  intro h
  have := h insensitive nested (path "p/a.md") (angle "x.md") (here (path "p/x.md"))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

theorem wrong_leaves_dangling_breaks_dangling_captured_only_by_arrival :
    ¬ DanglingCapturedOnlyByArrival (rewriteDestWith leavesDangling) := by
  intro h
  have := h insensitive relocated (path "p/a.md") (angle "x.md") (path "q/x.md")
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

def namesake : Change := change ["a.md", "n.md", "q/x.md"] [("a.md", "b.md")]

theorem wrong_repairs_by_name_breaks_dangling_captured_only_by_arrival :
    ¬ DanglingCapturedOnlyByArrival (rewriteDestWith repairsByName) := by
  intro h
  have := h insensitive namesake (path "n.md") (angle "x.md") (path "q/x.md") (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_always_rewrites_breaks_edited_only_when_needed :
    ¬ EditedOnlyWhenNeeded (rewriteDestWith alwaysRewrites) := by
  intro h
  obtain ⟨was, now, stillAims, ha, hn⟩ := (h insensitive basic (path "d/n.md") (bare "../d/m.md")
    (by decide +kernel) (by decide +kernel)).mp (by decide +kernel)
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

theorem wrong_no_rescan_breaks_outcome_is_justified :
    ¬ OutcomeIsJustified (planWith {} { rescan := false }) := by
  intro h
  have hs : ¬ EveryLinkSettled scan insensitive basic declared := by
    unfold EveryLinkSettled
    decide +kernel
  have := (h scan insensitive basic declared).2.2.mpr ⟨hs, by decide +kernel, by decide +kernel⟩
  revert this
  decide +kernel

theorem wrong_no_content_check_breaks_outcome_is_justified :
    ¬ OutcomeIsJustified (planWith {} { content := false }) := by
  intro h
  have hs : ¬ EveryLinkSettled scan insensitive basic retyped := by
    unfold EveryLinkSettled
    decide +kernel
  have := (h scan insensitive basic retyped).2.1.mpr ⟨hs, by decide +kernel⟩
  revert this
  decide +kernel

theorem wrong_silent_skip_breaks_skipped_notes_kept_and_reported :
    ¬ SkippedNotesKeptAndReported rewriteVaultSilently := by
  intro h
  have := ((h scan insensitive basic [declared]).2.1 0 declared .linksWouldChange rfl
    (by decide +kernel)).2
  revert this
  decide +kernel

theorem wrong_write_despite_skip_breaks_skipped_notes_kept_and_reported :
    ¬ SkippedNotesKeptAndReported rewriteVaultDespiteSkip := by
  intro h
  have := ((h scan insensitive basic [declared]).2.1 0 declared .linksWouldChange rfl
    (by decide +kernel)).1
  revert this
  decide +kernel

theorem wrong_no_rescan_breaks_no_link_silently_broken :
    ¬ NoLinkSilentlyBroken (rewriteVaultWith (planWith {} { rescan := false })) := by
  intro h
  have := h scan insensitive basic [declared] 0 declared 0 (path "a.md") (path "x/b c.md")
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
  rcases this with ⟨why, hw⟩ | ⟨n', hn, _, ht⟩
  · revert hw
    cases why <;> decide +kernel
  · have e : (rewriteVaultWith (planWith {} { rescan := false }) scan insensitive basic
        [declared]).notes[0]? =
        some ⟨path "d/n.md", newText scan insensitive basic declared,
          some (newText scan insensitive basic declared)⟩ := by decide +kernel
    rw [e] at hn
    cases hn
    revert ht
    decide +kernel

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

def scanMissingBang : Scan := fun text => if text.contains 33 then [] else scan text

theorem wrong_always_rewrites_breaks_skipped_unmoved_note_restored :
    ¬ SkippedUnmovedNoteRestored (planWith alwaysRewrites {}) := by
  intro h
  have := h scanMissingBang insensitive (change ["a.md", "n.md"] [("a.md", "b!.md")])
    (note "n.md" "[a](a.md) [me](n.md)") (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  revert this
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

end StrataLinks.Examples
