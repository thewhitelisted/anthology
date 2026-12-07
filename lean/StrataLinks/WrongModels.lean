import StrataLinks.Witnesses

namespace StrataLinks.Examples

def locateWithoutPercent : Locator := fun src raw =>
  let p := unescape (splitFragment raw).1
  if namesFile p then walk src.dropLast (segments p) else none

def locateFromRoot : Locator := fun src raw => locate (src.drop (src.length - 1)) raw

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
  (walk src.dropLast ((segments (unescape (splitFragment raw).1)).map percentDecode)).bind
    (pick v files)

def resolveIgnoringCase : Resolver := fun v => resolve { v with caseSensitive := false }

def resolveLeastKey : Resolver := fun v files src raw =>
  (locate src raw).bind (fun w => least (files.filter (fun p => v.key p == v.key w)))

def resolveFirstFound : Resolver := fun v files src raw =>
  (locate src raw).bind (fun w => files.find? (fun p => v.key p == v.key w))

def rawRelative : Path → Path → List Bytes
  | d :: ds, n :: m :: ns =>
    if d == n then rawRelative ds (m :: ns)
    else List.replicate (ds.length + 1) [dot, dot] ++ n :: m :: ns
  | ds, ns => List.replicate ds.length [dot, dot] ++ ns

def writeUnencoded : Writer := fun src dst => joinSegments (rawRelative src.dropLast dst)

def writeFromRoot : Writer := fun _ dst => joinSegments (dst.map encodeName)

def moveInSequence : Mover := fun moves p =>
  moves.foldl (fun q m => if m.old == q then m.new else q) p

def folderMovesByText : FolderExpander := fun files old new =>
  (files.filter (fun p => (joinSegments old).isPrefixOf (joinSegments p))).map (fun p =>
    ⟨p, segments (joinSegments new ++ (joinSegments p).drop (joinSegments old).length)⟩)

def folderMovesTopLevel : FolderExpander := fun files old new =>
  (folderMoves files old new).filter (fun m => m.old.length == old.length + 1)

structure Variant where
  mover : Mover := moveAll
  considers : Change → Path → Path → Bool := fun _ _ _ => true
  needsSurvivor : Bool := true
  leaveReaching : Path → Path → Dest → Bool := fun src dst d => !canonical src dst d
  write : Path → Path → Dest → Dest := written
  onDangling : Change → Path → Dest → Dest := fun _ _ d => d

def rewriteDestWith (x : Variant) : DestRewriter := fun v c src d =>
  match resolve v c.before src d.raw with
  | none => x.onDangling c src d
  | some dst =>
    if !x.considers c src dst || (x.needsSurvivor && !c.after.contains (x.mover c.moves dst)) then d
    else if x.leaveReaching src dst d &&
        resolve v c.after (x.mover c.moves src) d.raw == some (x.mover c.moves dst) then d
    else x.write (x.mover c.moves src) (x.mover c.moves dst) d

def rewriteFileWith (x : Variant) : FileRewriter := fun scan v c f =>
  ⟨x.mover c.moves f.path, rebuild f.text 0
    ((scan f.text).map (fun s => (s, rewriteDestWith x v c f.path (destAt f.text s))))⟩

theorem default_variant_is_dest_model : rewriteDestWith {} = rewriteDest := by
  funext v c src d
  simp only [rewriteDestWith, rewriteDest, Change.move]
  cases resolve v c.before src d.raw <;> simp

theorem default_variant_is_file_model : rewriteFileWith {} = rewriteFile := by
  funext scan v c f
  simp only [rewriteFileWith, default_variant_is_dest_model]
  rfl

def inboundOnly : Variant := { considers := fun c _ dst => c.move dst != dst }

def movedFilesOnly : Variant :=
  { considers := fun c src dst => c.move src != src || c.move dst != dst }

def sequential : Variant := { mover := moveInSequence }

def alwaysRewrites : Variant := { leaveReaching := fun _ _ _ => false }

def leavesWhateverReaches : Variant := { leaveReaching := fun _ _ _ => true }

def staysBare : Variant := { write := fun src dst d => { written src dst d with angle := d.angle } }

def dropsFragment : Variant := { write := fun src dst _ => ⟨true, writeTarget src dst⟩ }

def copiesFragment : Variant :=
  { write := fun src dst d => ⟨true, writeTarget src dst ++ (splitFragment d.raw).2⟩ }

def ignoresSurvival : Variant := { needsSurvivor := false }

def repairsByName : Variant :=
  { onDangling := fun c src d =>
      match (locate src d.raw).bind (fun w =>
          c.after.find? (fun p => p.getLast? == w.getLast?)) with
      | some dst => written (c.move src) dst d
      | none => d }

def replaceAt (text : Bytes) (s : LinkSpan) (d : Dest) : Bytes :=
  text.take s.outerStart ++ d.render ++ text.drop s.outerStop

def rewriteStaleOffsets : FileRewriter := fun scan v c f =>
  ⟨c.move f.path, (newDests scan v c f).foldl (fun text e => replaceAt text e.1 e.2) f.text⟩

def backlinksByKey : BacklinkFinder := fun scan v vault dst =>
  vault.flatMap (fun f =>
    ((List.range (scan f.text).length).filter (fun i =>
      ((scan f.text)[i]?.bind (fun s => locate f.path (destAt f.text s).raw)).map v.key ==
        some (v.key dst))).map (fun i => (f.path, i)))

def backlinksFromOthers : BacklinkFinder := fun scan v vault dst =>
  (backlinks scan v vault dst).filter (fun e => e.1 != dst)

theorem wrong_no_percent_breaks_any_spelling : ¬ AnySpellingNamesTheFile locateWithoutPercent := by
  intro h
  have := h [] (b "a.md") [(97, .plain), (32, .upperHex), (98, .plain)] [] (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_from_root_breaks_any_spelling : ¬ AnySpellingNamesTheFile locateFromRoot := by
  intro h
  have := h (path "d") (b "a.md") [(98, .plain)] [] (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_from_root_breaks_dot_segments : ¬ DotSegments locateFromRoot := by
  intro h
  have := (h [] (b "a.md") [(100, .plain)] (b "b.md") (by decide +kernel) (by decide +kernel)).2.1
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
  have hl : locate (path "a.md") (b "b.md") = some (path "b.md") := by decide +kernel
  rw [hl] at hw
  cases hw
  have := hb.2.1 rfl
  revert this
  decide +kernel

theorem wrong_least_key_breaks_best_match : ¬ ResolvesToBestMatch resolveLeastKey := by
  intro h
  obtain ⟨w, hw, hb⟩ := (h insensitive sharedKey (path "a.md") (b "straße.md")
    (path "strasse.md")).mp (by decide +kernel)
  have hl : locate (path "a.md") (b "straße.md") = some (path "straße.md") := by decide +kernel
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
  have := h (path "a.md") (path "x>y.md") [] [] (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_sequence_breaks_moves_apply_as_a_set : ¬ MovesApplyAsASet moveInSequence := by
  intro h
  have := (h chain (by decide +kernel)).1 (move "a.md" "b.md") (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_text_prefix_breaks_folder_rename :
    ¬ FolderRenameMovesEveryFile folderMovesByText := by
  intro h
  have := (h folderFiles (path "Old") (path "New") (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).2 (path "Older/c.md") (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_top_level_breaks_folder_rename :
    ¬ FolderRenameMovesEveryFile folderMovesTopLevel := by
  intro h
  have := (h folderFiles (path "Old") (path "New") (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).2 (path "Old/sub/b.md") (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_inbound_only_breaks_rename_keeps_target :
    ¬ RenameKeepsTarget (rewriteDestWith inboundOnly) := by
  intro h
  have := h insensitive basic (path "a.md") (angle "d/n.md") (path "d/n.md") (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

def shadowing : Change :=
  renames (files ["strasse.md", "other.md", "n.md"]) [move "other.md" "straße.md"]

theorem wrong_moved_files_only_breaks_rename_keeps_target :
    ¬ RenameKeepsTarget (rewriteDestWith movedFilesOnly) := by
  intro h
  have := h insensitive shadowing (path "n.md") (angle "straße.md") (path "strasse.md")
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_sequence_breaks_rename_keeps_target :
    ¬ RenameKeepsTarget (rewriteDestWith sequential) := by
  intro h
  have := h insensitive chained (path "n.md") (angle "a.md") (path "a.md") (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_always_rewrites_breaks_edited_only_when_needed :
    ¬ EditedOnlyWhenNeeded (rewriteDestWith alwaysRewrites) := by
  intro h
  obtain ⟨dst, hd, _, hn⟩ := (h insensitive basic (path "d/n.md") (bare "../d/m.md")
    (by decide +kernel) (by decide +kernel)).mp (by decide +kernel)
  have hr : resolve insensitive basic.before (path "d/n.md") (bare "../d/m.md").raw =
      some (path "d/m.md") := by decide +kernel
  rw [hr] at hd
  cases hd
  revert hn
  decide +kernel

theorem wrong_stays_bare_breaks_edited_link_is_canonical :
    ¬ EditedLinkIsCanonical (rewriteDestWith staysBare) := by
  intro h
  have := h insensitive basic (path "d/n.md") (bare "../a.md") (path "a.md") (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

def namesake : Change := renames (files ["a.md", "n.md", "q/x.md"]) [move "a.md" "b.md"]

theorem wrong_repairs_by_name_breaks_dangling_untouched :
    ¬ DanglingUntouched (rewriteDestWith repairsByName) := by
  intro h
  have := h insensitive namesake (path "n.md") (angle "x.md") (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_ignores_survival_breaks_lost_target_untouched :
    ¬ LostTargetUntouched (rewriteDestWith ignoresSurvival) := by
  intro h
  have := h insensitive lost (path "p/n.md") (angle "a.md") (path "p/a.md") (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_repairs_by_name_breaks_dangling_captured_only_by_arrival :
    ¬ DanglingCapturedOnlyByArrival (rewriteDestWith repairsByName) := by
  intro h
  have := h insensitive namesake (path "n.md") (angle "x.md") (path "q/x.md") (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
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
    ¬ OnlyDestinationsChange rewriteStaleOffsets := by
  intro h
  have := (h scan insensitive basic inbound (by decide +kernel)).2.1
  revert this
  decide +kernel

theorem wrong_stale_offsets_breaks_file_rename_keeps_targets :
    ¬ FileRenameKeepsTargets rewriteStaleOffsets := by
  intro h
  have := h scan insensitive basic inbound 1 (path "a.md") (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_sequence_breaks_move_order_irrelevant :
    ¬ MoveOrderIrrelevant (rewriteFileWith sequential) := by
  intro h
  have := h scan insensitive chained (file "n.md" "[a](<a.md>)") chain.reverse (by decide +kernel)
    (List.reverse_perm chain)
  revert this
  decide +kernel

theorem wrong_leaves_whatever_reaches_breaks_reverse_rename_restores_bytes :
    ¬ ReverseRenameRestoresBytes (rewriteFileWith leavesWhateverReaches) := by
  intro h
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := sat_reverse_rename_restores_bytes
  have := h scan insensitive outAndBack settledNote h1 h2 h3 h4 h5
  revert this
  decide +kernel

theorem wrong_moved_files_only_breaks_reverse_rename_keeps_targets :
    ¬ ReverseRenameKeepsTargets (rewriteFileWith movedFilesOnly) := by
  intro h
  have := (h scan insensitive shadowing (file "n.md" "[s](<straße.md>)") 0 (path "strasse.md")
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).2
  revert this
  decide +kernel

theorem wrong_by_key_breaks_backlinks : ¬ BacklinksAreLinksToFile backlinksByKey := by
  intro h
  obtain ⟨f, hf, ht⟩ := ((h scan insensitive sharedVault (path "strasse.md")).1
    (path "a.md") 0).mp (by decide +kernel)
  have hall : ∀ f ∈ sharedVault, ¬ (f.path = path "a.md" ∧
      linkTarget scan insensitive (sharedVault.map (·.path)) f 0 = some (path "strasse.md")) := by
    decide +kernel
  exact hall f hf ht

theorem wrong_from_others_breaks_backlinks : ¬ BacklinksAreLinksToFile backlinksFromOthers := by
  intro h
  have := ((h scan insensitive sharedVault (path "strasse.md")).1 (path "strasse.md") 0).mpr
    ⟨file "strasse.md" "[me](<strasse.md>)", by decide +kernel, by decide +kernel,
      by decide +kernel⟩
  revert this
  decide +kernel

end StrataLinks.Examples
