import AnthologyLinks.WrongModels
import AnthologyLinks.NoteFacts

namespace AnthologyLinks.Examples

theorem agree_at {α β : Type} {right wrong : α} (input : α → β) (same : wrong = right) :
    input wrong = input right := same ▸ rfl

theorem wrong_newline_is_a_carriage_return :
    ¬ IsTheCharacter '\n' 13 := (by decide +kernel : ¬ charOf 13 = '\n')

theorem wrong_hash_is_a_dollar_sign :
    ¬ IsTheCharacter '#' 36 := (by decide +kernel : ¬ charOf 36 = '#')

theorem wrong_dollar_is_an_ampersand :
    ¬ IsTheCharacter '$' 38 := (by decide +kernel : ¬ charOf 38 = '$')

theorem wrong_percent_is_an_ampersand :
    ¬ IsTheCharacter '%' 38 := (by decide +kernel : ¬ charOf 38 = '%')

theorem wrong_dot_is_a_hyphen :
    ¬ IsTheCharacter '.' 45 := (by decide +kernel : ¬ charOf 45 = '.')

theorem wrong_slash_is_a_backslash :
    ¬ IsTheCharacter '/' 92 := (by decide +kernel : ¬ charOf 92 = '/')

theorem wrong_colon_is_a_semicolon :
    ¬ IsTheCharacter ':' 59 := (by decide +kernel : ¬ charOf 59 = ':')

theorem wrong_lt_is_a_parenthesis :
    ¬ IsTheCharacter '<' 40 := (by decide +kernel : ¬ charOf 40 = '<')

theorem wrong_gt_is_a_parenthesis :
    ¬ IsTheCharacter '>' 41 := (by decide +kernel : ¬ charOf 41 = '>')

theorem wrong_backslash_is_a_slash :
    ¬ IsTheCharacter '\\' 47 := (by decide +kernel : ¬ charOf 47 = '\\')

theorem wrong_backtick_is_an_apostrophe :
    ¬ IsTheCharacter '`' 39 := (by decide +kernel : ¬ charOf 39 = '`')

theorem wrong_tilde_is_not_punctuation :
    ¬ IsAsciiPunctuation (fun x => isPunct x && x != 126) := fun h =>
  absurd (agree_at (fun f => f 126) h.only) (by decide +kernel)

theorem wrong_space_is_punctuation :
    ¬ IsAsciiPunctuation (fun x => isPunct x || x == 32) := fun h =>
  absurd (agree_at (fun f => f 32) h.only) (by decide +kernel)

theorem wrong_z_is_not_a_letter :
    ¬ IsAnAsciiLetter (fun x => isAlpha x && x != 122) := fun h =>
  absurd (agree_at (fun f => f 122) h.only) (by decide +kernel)

theorem wrong_zero_is_not_a_digit :
    ¬ IsADigit (fun x => isDigit x && x != 48) := fun h =>
  absurd (agree_at (fun f => f 48) h.only) (by decide +kernel)

theorem wrong_plus_is_not_in_a_scheme :
    ¬ MayStandInAScheme (fun x => isSchemeByte x && x != 43) := fun h =>
  absurd (agree_at (fun f => f 43) h.only) (by decide +kernel)

theorem wrong_space_is_in_a_scheme :
    ¬ MayStandInAScheme (fun x => isSchemeByte x || x == 32) := fun h =>
  absurd (agree_at (fun f => f 32) h.only) (by decide +kernel)

theorem wrong_capitals_stay :
    ¬ LowersAsciiCapitals (fun x => x) := fun h =>
  absurd (agree_at (fun f => f 87) h.only) (by decide +kernel)

theorem wrong_dollar_is_written_as_it_is :
    ¬ MustBeEncoded (fun x => needsEncoding x && x != dollar) := fun h =>
  absurd (agree_at (fun f => f dollar) h.only) (by decide +kernel)

theorem wrong_small_hex_digits :
    ¬ WritesCapitalHexDigits lowerHexDigit := fun h => absurd (h 10 (by decide)) (by decide +kernel)

theorem wrong_g_is_a_hex_digit :
    ¬ ReadsHexDigits (fun x => if x = 71 then some 16 else hexValue x) := fun h =>
  absurd (agree_at (fun f => f 71) h.only) (by decide +kernel)

theorem wrong_colon_anywhere_is_a_scheme :
    ¬ HasAScheme (fun p => p.head?.any isAlpha && p.contains colon) := fun h =>
  absurd (agree_at (fun f => f (b "notes/10:30.md")) h.only) (by decide +kernel)

theorem wrong_capital_www_is_a_file :
    ¬ StartsWithWwwInAnyCase (fun p => p.take 4 == b "www.") := fun h =>
  absurd (agree_at (fun f => f (b "WWW.example.com")) h.only) (by decide +kernel)

def mutUnescape : Bytes → Bytes
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if x == backslash && isPunct y && y != dot then y :: mutUnescape rest else x :: mutUnescape (y ::
      rest)

theorem wrong_backslash_before_a_dot_stays :
    ¬ DropsBackslashesBeforePunctuation mutUnescape := fun h =>
  absurd (agree_at (fun f => f [backslash, dot]) h.only) (by decide +kernel)

theorem wrong_escaped_hash_is_a_name :
    ¬ CutsAtTheFirstHash (fun raw => (raw.takeWhile (· != hash), raw.dropWhile (· != hash))) := fun h =>
  absurd (agree_at (fun f => f [backslash, hash]) h.only) (by decide +kernel)

theorem wrong_backslash_separates_folders :
    ¬ CutsAtEverySlash (fun p => segments (p.map (fun x => if x == backslash then slash else x)))
      := fun h =>
  absurd (agree_at (fun f => f [backslash]) h.only) (by decide +kernel)

theorem wrong_no_slashes_between :
    ¬ PutsSlashesBetween List.flatten := fun h =>
  absurd (agree_at (fun f => f [b "a", b "b"]) h.only) (by decide +kernel)

theorem wrong_decodes_twice :
    ¬ DecodesHexPairsOnce (fun t => percentDecode (percentDecode t)) := fun h =>
  absurd (agree_at (fun f => f (b "%2541")) h.only) (by decide +kernel)

theorem wrong_every_byte_is_text : ¬ IsEncodedText (fun _ => true) := fun h =>
  absurd (agree_at (fun f => f [233]) h.only) (by decide +kernel)

theorem wrong_only_ascii_is_text : ¬ IsEncodedText (fun text => text.all (· < 128)) := fun h =>
  absurd (agree_at (fun f => f (b "é")) h.only) (by decide +kernel)

theorem wrong_overlong_forms_are_text : ¬ IsEncodedText countsBytes := fun h =>
  absurd (agree_at (fun f => f [192, 175]) h.only) (by decide +kernel)

theorem wrong_surrogates_are_text : ¬ IsEncodedText countsBytes := fun h =>
  absurd (agree_at (fun f => f [237, 160, 128]) h.only) (by decide +kernel)

theorem wrong_values_beyond_unicode_are_text : ¬ IsEncodedText countsBytes := fun h =>
  absurd (agree_at (fun f => f [244, 144, 128, 128]) h.only) (by decide +kernel)

theorem wrong_second_digit_repeats :
    ¬ EncodesWhatMustBeEncoded (fun n => n.flatMap (fun x => if needsEncoding x then [percent, hexDigit
      (x / 16), hexDigit (x / 16)] else [x])) := fun h =>
  absurd (agree_at (fun f => f (b "#")) h.only) (by decide +kernel)

theorem wrong_bytes_that_are_not_text_stay : ¬ EncodesWhatMustBeEncoded encodeEachByte := fun h =>
  absurd (agree_at (fun f => f [99, 97, 102, 233]) h.only) (by decide +kernel)

theorem wrong_accents_are_encoded : ¬ EncodesWhatMustBeEncoded encodeNonAscii := fun h =>
  absurd (agree_at (fun f => f (b "é")) h.only) (by decide +kernel)

theorem wrong_cut_characters_stay : ¬ EncodesWhatMustBeEncoded encodeByLeadByte := fun h =>
  absurd (agree_at (fun f => f [97, 195]) h.only) (by decide +kernel)

theorem wrong_open_bracket_in_a_fragment :
    ¬ ClosesAngleBracketsInTheFragment (fun t => if t = b "#<a" then t else closeFragment t) := fun h =>
  absurd (agree_at (fun f => f (b "#<a")) h.only) (by decide +kernel)

def mutAngleEnd : Bytes → Option Nat
  | [] => none
  | [x] => if x == gt then some 0 else none
  | x :: y :: rest =>
    if x == backslash && isPunct y then (mutAngleEnd rest).map (· + 2)
    else if x == gt then some 0
    else if x == lt then none
    else (mutAngleEnd (y :: rest)).map (· + 1)

theorem wrong_target_in_the_next_line :
    ¬ FindsTheClosingBracket mutAngleEnd := fun h =>
  absurd (agree_at (fun f => f (b "a\nb>")) h.only) (by decide +kernel)

theorem wrong_closing_bracket_inside_is_safe :
    ¬ StaysInsideAngleBrackets (fun raw => (angleEnd (raw ++ [gt])).isSome) := fun h =>
  absurd (agree_at (fun f => f (b "a>b")) h.only) (by decide +kernel)

theorem wrong_absolute_path_is_in_the_vault :
    ¬ NamesAFile (fun p => !p.isEmpty && !hasScheme p && !startsWithWww p) := fun h =>
  absurd (agree_at (fun f => f (b "/a.md")) h.only) (by decide +kernel)

theorem wrong_web_address_is_not_guarded :
    ¬ GuardsWebAddresses (fun p => p) := fun h =>
  absurd (agree_at (fun f => f (b "www.a.md")) h.only) (by decide +kernel)

theorem wrong_vault_is_the_folder_above :
    ¬ StandsInTheVault (fun p => ⟨1, p⟩) := fun h =>
  absurd (agree_at (fun f => f []) h.only) (by decide +kernel)

theorem wrong_climbing_stops_at_the_vault :
    ¬ GoesOneFolderUp (fun l => ⟨l.above, l.path.dropLast⟩) := fun h =>
  absurd (agree_at (fun f => f ⟨0, []⟩) h.only) (by decide +kernel)

theorem wrong_empty_name_is_a_folder :
    ¬ WalksFromFolderToFile (fun l ss => walk l (if ss.head? = some [] then [] else ss)) := fun h =>
  absurd (agree_at (fun f => f (here []) [[], b "a.md"]) h.only) (by decide +kernel)

theorem wrong_starts_from_the_note :
    ¬ ReadsATargetFromTheNote (fun src raw => locate (src ++ [[]]) raw) := fun h =>
  absurd (agree_at (fun f => f (path "d/n.md") (b "a.md")) h.only) (by decide +kernel)

theorem wrong_names_the_other_way_round :
    ¬ OrdersNamesByBytes (fun x y => nameLe y x) := fun h =>
  absurd (agree_at (fun f => f (b "a") (b "b")) h.only) (by decide +kernel)

theorem wrong_paths_the_other_way_round :
    ¬ OrdersPathsByNames (fun p q => pathLe q p) := fun h =>
  absurd (agree_at (fun f => f (path "a") (path "b")) h.only) (by decide +kernel)

theorem wrong_takes_the_last_path :
    ¬ TakesTheFirstPath (fun l => l.foldl (fun x p => if x.any (pathLe p) then x else some p) none)
      := fun h =>
  absurd (agree_at (fun f => f (files ["a", "b"])) h.only) (by decide +kernel)

theorem wrong_case_is_always_ignored :
    ¬ ComparesLikeTheVolume (fun v p => p.map v.folded) := fun h =>
  absurd (agree_at (fun f => f sensitive (path "A.md")) h.only) (by decide +kernel)

theorem wrong_exact_match_is_not_preferred :
    ¬ PicksTheBestMatch (fun v files w => least (files.filter (fun p => v.key p == v.key w)))
      := fun h =>
  absurd (agree_at (fun f => f insensitive (files ["A.md", "a.md"]) (path "a.md")) h.only)
    (by decide +kernel)

theorem wrong_above_the_vault_leads_into_it :
    ¬ ResolvesToBestMatch (fun v files src raw => (locate src raw).bind (fun l => pick v files l.path))
      := fun h =>
  absurd (agree_at (fun f => f sensitive (files ["a.md"]) (path "n.md") (b "../a.md")) h.only)
    (by decide +kernel)

theorem wrong_climbs_to_the_vault :
    ¬ ClimbsToTheSharedFolder (fun folder p => List.replicate folder.length [dot, dot] ++ p.map
      encodeName) := fun h =>
  absurd (agree_at (fun f => f (path "d") (path "d/a.md")) h.only) (by decide +kernel)

theorem wrong_forgets_the_folder_of_the_note :
    ¬ WritesTheShortestTarget (fun src l => if l.above = 0 then writeTarget src l else asPath
      (joinSegments (List.replicate l.above [dot, dot] ++ l.path.map encodeName))) := fun h =>
  absurd (agree_at (fun f => f (path "d/n.md") ⟨1, path "a.md"⟩) h.only) (by decide +kernel)

theorem wrong_last_move_counts :
    ¬ MovesWhatTheFirstMoveNames (fun moves p => moveAll moves.reverse p) := fun h =>
  absurd (agree_at (fun f => f [move "a" "b", move "a" "c"] (path "a")) h.only) (by decide +kernel)

theorem wrong_folders_move_like_files :
    ¬ UsesTheMovesOfTheChange (fun c p => moveAll (c.moves ++ c.folders) p) := fun h =>
  absurd (agree_at (fun f => f ⟨[], [], [], [move "a" "b"]⟩ (path "a")) h.only) (by decide +kernel)

theorem wrong_replaced_file_is_followed :
    ¬ FollowsAFileThatIsStillThere (fun c p => if c.after.contains (c.move p) then some (c.move p) else
      none) := fun h =>
  absurd (agree_at (fun f => f ⟨files ["a", "b"], files ["b"], [move "a" "b"], []⟩ (path "b")) h.only)
    (by decide +kernel)

theorem wrong_top_folder_is_missing :
    ¬ ListsFoldersAbove (fun p => (ancestors p).drop 1) := fun h =>
  absurd (agree_at (fun f => f (path "d/a.md")) h.only) (by decide +kernel)

theorem wrong_only_renamed_folders_are_known :
    ¬ KnowsEveryFolder (fun c => c.folders.map (·.old)) := fun h => absurd ((h (change ["d/a.md"] [])
      (path "d")).2 (.inr ⟨path "d/a.md", by decide +kernel, by decide +kernel⟩)) (by decide +kernel)

theorem wrong_folder_keeps_its_name :
    ¬ FindsTheRenamedFolder (fun v c u => (pick v c.knownFolders u).bind (fun g => (c.folders.find?
      (fun m => m.old == g)).map (·.old))) := fun h =>
  absurd (agree_at (fun f => f sensitive ⟨[], [], [], [move "a" "b"]⟩ (path "a")) h.only)
    (by decide +kernel)

theorem wrong_folder_name_is_doubled :
    ¬ CarriesWithTheDeepestFolder (fun v c l => if l.above = 0 ∧ 0 < l.path.length ∧ (renamedFolder v c
      (l.path.take 1)).isSome then here (((renamedFolder v c (l.path.take 1)).getD []) ++ l.path) else
      carry v c l) := fun h =>
  absurd (agree_at (fun f => f sensitive ⟨[], [], [], [move "a" "b"]⟩ (here (path "a/x"))) h.only)
    (by decide +kernel)

theorem wrong_nothing_is_carried :
    ¬ CarriesWithTheDeepestFolder (fun _ _ l => l) := fun h =>
  absurd (agree_at (fun f => f sensitive ⟨[], [], [], [move "a" "b"]⟩ (here (path "a/x"))) h.only)
    (by decide +kernel)

theorem wrong_moves_are_not_turned_around :
    ¬ SwapsEveryMove (fun moves => moves) := fun h =>
  absurd (agree_at (fun f => f [move "a" "b"]) h.only) (by decide +kernel)

theorem wrong_folders_are_not_turned_around :
    ¬ TurnsTheChangeAround (fun c => ⟨c.after, c.before, reverseMoves c.moves, c.folders⟩) := fun h =>
  absurd (agree_at (fun f => f ⟨[], [], [], [move "a" "b"]⟩) h.only) (by decide +kernel)

theorem wrong_files_stay :
    ¬ AppliesTheMoves (fun files moves folders => ⟨files, files, moves, folders⟩) := fun h =>
  absurd (agree_at (fun f => f (files ["a"]) [move "a" "b"] []) h.only) (by decide +kernel)

theorem wrong_folder_is_inside_itself :
    ¬ IsStrictlyInside (fun folder p => folder.isPrefixOf p) := fun h =>
  absurd (agree_at (fun f => f (path "a") (path "a")) h.only) (by decide +kernel)

theorem wrong_subfolders_are_flattened :
    ¬ ReplacesTheFolder (fun _ new p => ⟨p, new ++ p.drop (p.length - 1)⟩) := fun h => absurd (h (path
      "a") (path "b") (path "c/d")) (by decide +kernel)

theorem wrong_subfolders_stay_behind :
    ¬ MovesEveryFileInside (fun files old new => ((files.filter (inside old)).filter (fun p => p.length
      == old.length + 1)).map (intoFolder old new)) := fun h =>
  absurd (agree_at (fun f => f (files ["a/b/c"]) (path "a") (path "d")) h.only) (by decide +kernel)

theorem wrong_subfolders_are_not_listed :
    ¬ RenamesTheFolderAndAllInside (fun files old new => renames files (folderMoves files old new)
      [intoFolder old new old]) := by
  intro h
  obtain ⟨folders, same, _, members⟩ := h (files ["a/b/c"]) (path "a") (path "d")
  have listed : [intoFolder (path "a") (path "d") (path "a")] = folders := congrArg Change.folders same
  have := (members (intoFolder (path "a") (path "d") (path "a/b"))).2
    ⟨path "a/b", rfl, .inr (by decide +kernel)⟩
  rw [← listed] at this
  exact absurd this (by decide +kernel)

theorem wrong_closing_bracket_is_lost :
    ¬ PutsAngleBracketsAround (fun x => if x.angle then lt :: x.raw else x.raw) := fun h =>
  absurd (agree_at (fun f => f (angle "a")) h.only) (by decide +kernel)

theorem wrong_bare_target_is_canonical :
    ¬ IsWhatAnthologyWrites (fun src l x => x.raw == writeTarget src l ++ (splitFragment x.raw).2)
      := fun h =>
  absurd (agree_at (fun f => f (path "n.md") (here (path "a.md")) (bare "a.md")) h.only)
    (by decide +kernel)

theorem wrong_fragment_is_lost :
    ¬ WritesTargetAndFragment (fun src l _ => ⟨true, writeTarget src l⟩) := fun h =>
  absurd (agree_at (fun f => f (path "n.md") (here (path "a.md")) (angle "b.md#x")) h.only)
    (by decide +kernel)

theorem wrong_height_above_the_vault_is_ignored :
    ¬ NamesTheLocation (fun v src raw l => (locate src raw).any (fun x => v.key x.path == v.key
      l.path)) := fun h =>
  absurd (agree_at (fun f => f sensitive (path "n.md") (b "../a.md") (here (path "a.md"))) h.only)
    (by decide +kernel)

theorem wrong_links_are_read_after_the_rename :
    ¬ FindsFileAndNewPlace (fun v c src raw => (resolve v c.after src raw).bind (fun dst => (c.follow
      dst).map (fun dst' => (dst, dst')))) := fun h =>
  absurd (agree_at (fun f => f sensitive (change ["a.md"] [("a.md", "b.md")]) (path "n.md") (b "a.md"))
    h.only) (by decide +kernel)

theorem wrong_hidden_note_leaves_no_place :
    ¬ FindsThePlaceWithoutAFile (fun v c src raw => if (resolve v c.before src raw).isSome then none
      else locate src raw) := fun h =>
  absurd (agree_at (fun f => f sensitive ⟨files ["a.md"], [], [], []⟩ (path "n.md") (b "a.md")) h.only)
    (by decide +kernel)

theorem wrong_written_target_is_kept :
    ¬ RewritesOnlyWhenNeeded (fun _ _ now still src' x => if still then x else written src' now x)
      := fun h =>
  absurd (agree_at (fun f => f (path "n.md") (here (path "a.md")) (here (path "b.md")) true (path
    "n.md") (angle "a.md")) h.only) (by decide +kernel)

theorem wrong_moved_note_keeps_its_missing_links :
    ¬ RewritesWhatTheLinkAimsAt (fun v c src x => if (followed v c src x.raw).isSome then rewriteDest v
      c src x else x) := fun h =>
  absurd (agree_at (fun f => f sensitive (change ["d/n.md"] [("d/n.md", "n.md")]) (path "d/n.md")
    (angle "x.md")) h.only) (by decide +kernel)

theorem wrong_opening_bracket_is_not_counted :
    ¬ CountsTheBrackets LinkSpan.start LinkSpan.outerStop := fun h => absurd (h 0 0).2.2.1 (by decide)

theorem wrong_closing_bracket_is_not_counted :
    ¬ CountsTheBrackets LinkSpan.outerStart LinkSpan.stop := fun h => absurd (h 0 0).2.2.2 (by decide)

theorem wrong_one_byte_too_many :
    ¬ ReadsTheBytesBetween (fun text x y => slice text x (y + 1)) := fun h =>
  absurd (agree_at (fun f => f (b "ab") 0 1) h.only) (by decide +kernel)

theorem wrong_brackets_are_part_of_the_target :
    ¬ ReadsTheDestination (fun text s => ⟨s.angle, slice text s.outerStart s.outerStop⟩) := fun h =>
  absurd (agree_at (fun f => f (b "<a>") ⟨1, 2, true⟩) h.only) (by decide +kernel)

theorem wrong_links_from_the_end :
    ¬ ComparesWhereLinksStand (fun s t => spanLe t s) := fun h =>
  absurd (agree_at (fun f => f ⟨0, 1, false⟩ ⟨2, 3, false⟩) h.only) (by decide +kernel)

theorem wrong_a_link_is_lost :
    ¬ PutsLinksInOrder (fun l => (sortSpans l).take 1) := fun h =>
  absurd (agree_at (fun f => f [⟨0, 1, false⟩, ⟨2, 3, false⟩]) h.only) (by decide +kernel)

theorem wrong_links_stay_unsorted :
    ¬ PutsLinksInOrder (fun l => l) := fun h =>
  absurd (agree_at (fun f => f [⟨2, 3, false⟩, ⟨0, 1, false⟩]) h.only) (by decide +kernel)

theorem wrong_only_the_first_links :
    ¬ ListsEveryLinkInOrder (fun scan text => (linksOf scan text).take 100) := fun h =>
  absurd (agree_at (fun f => f (fun _ => List.replicate 101 ⟨0, 0, false⟩) []) h.only)
    (by decide +kernel)

theorem wrong_links_lose_their_brackets :
    ¬ PutsTheDestinationsIn (fun text pos es => rebuild text pos (es.map (fun x => (x.1, ⟨false,
      x.2.raw⟩)))) := fun h =>
  absurd (agree_at (fun f => f (b "a") 0 [(⟨0, 1, false⟩, angle "b")]) h.only) (by decide +kernel)

theorem wrong_empty_link_is_not_a_destination :
    ¬ CanBeADestination (fun x => destOk x && (x.angle || !x.raw.isEmpty)) := fun h =>
  absurd (agree_at (fun f => f (bare "")) h.only) (by decide +kernel)

theorem wrong_bare_links_do_not_fit :
    ¬ LinksFollowEachOther (fun text pos spans => spans.all (·.angle) && spansOk text pos spans)
      := fun h =>
  absurd (agree_at (fun f => f (b "a") 0 [⟨0, 1, false⟩]) h.only) (by decide +kernel)

theorem wrong_last_link_at_the_end_does_not_fit :
    ¬ LinksFollowEachOther (fun text pos spans => spansOk text pos spans && !text.isEmpty) := fun h =>
  absurd (agree_at (fun f => f [] 0 []) h.only) (by decide +kernel)

theorem wrong_new_bracket_is_not_counted :
    ¬ FindsTheLinksAgain (fun pos out es => (respan pos out es).map (fun s => ⟨s.start - 1, s.stop - 1,
      s.angle⟩)) := fun h => absurd (h (b "[a](b)") 0 [] [(⟨4, 5, false⟩, angle "c")]
      (by decide +kernel) (by decide +kernel)).1 (by decide +kernel)

theorem wrong_links_are_read_from_the_new_place :
    ¬ RewritesEveryLink (fun scan v c n => newDests scan v c { n with path := c.move n.path })
      := fun h =>
  absurd (agree_at (fun f => f scan sensitive (change ["d/n.md", "d/a.md"] [("d/n.md", "n.md")]) (note
    "d/n.md" "[a](<a.md>)")) h.only) (by decide +kernel)

theorem wrong_only_the_first_link_changes :
    ¬ ChangesOnlyTheDestinations (fun scan v c n => rebuild n.text 0 ((newDests scan v c n).take 1))
      := fun h =>
  absurd (agree_at (fun f => f scan sensitive (change ["a.md", "n.md"] [("a.md", "b.md")]) (note "n.md"
    "[a](<a.md>) [a](<a.md>)")) h.only) (by decide +kernel)

theorem wrong_same_length_is_no_edit :
    ¬ HasALinkToChange (fun scan v c n => (newDests scan v c n).any (fun x => x.2.raw.length != (destAt
      n.text x.1).raw.length)) := fun h =>
  absurd (agree_at (fun f => f scan sensitive (change ["a.md", "n.md"] [("a.md", "b.md")]) (note "n.md"
    "[a](<a.md>)")) h.only) (by decide +kernel)

theorem wrong_new_links_are_not_checked :
    ¬ ReadsTheNewLinksBack (fun scan _ _ n => spansOk n.text 0 (linksOf scan n.text)) := fun h =>
  absurd (agree_at (fun f => f (fun t => if t = b "a.md" then [⟨0, 4, false⟩] else []) sensitive
    (change ["a.md", "n.md"] [("a.md", "b c.md")]) (note "n.md" "a.md")) h.only) (by decide +kernel)

theorem wrong_unread_notes_are_recorded :
    ¬ IsInTheUndoRecord (fun c n => (c.follow n.path).isSome) := fun h =>
  absurd (agree_at (fun f => f (change ["n.md"] []) (unlisted "n.md" "")) h.only) (by decide +kernel)

theorem wrong_hidden_notes_are_rewritten :
    ¬ MayBeRewritten inUndoRecord := fun h =>
  absurd (agree_at (fun f => f ⟨[], files ["n.md"], [], []⟩ (note "n.md" "")) h.only)
    (by decide +kernel)

theorem wrong_changed_notes_are_rewritten :
    ¬ PlansTheRewrite (fun scan v c n => plan scan v c { n with indexed := n.indexed.map (fun _ =>
      n.text) }) := fun h =>
  absurd (agree_at (fun f => f scan sensitive (change ["a.md", "n.md"] [("a.md", "b.md")]) (edited
    "n.md" "" "[a](<a.md>)")) h.only) (by decide +kernel)

theorem wrong_new_text_is_not_indexed :
    ¬ LeavesTheNoteAs (fun c n o => { n.settle c o with indexed := n.indexed }) := fun h =>
  absurd (agree_at (fun f => f (change [] []) (note "n.md" "a") (.rewritten (b "b"))) h.only)
    (by decide +kernel)

theorem wrong_skipped_note_has_its_old_name :
    ¬ ReportsSkippedNotes (fun c n o => (skipOf c n o).map (fun x => (n.path, x.2))) := fun h =>
  absurd (agree_at (fun f => f (change ["a.md"] [("a.md", "b.md")]) (note "a.md" "") (.skipped
    .onlineOnly)) h.only) (by decide +kernel)

theorem wrong_edit_has_the_old_name :
    ¬ RecordsRewrittenNotes (fun c n o => (editOf c n o).map (fun x => { x with new := n.path }))
      := fun h =>
  absurd (agree_at (fun f => f (change ["a.md"] [("a.md", "b.md")]) (note "a.md" "") (.rewritten []))
    h.only) (by decide +kernel)

theorem wrong_new_file_stays :
    ¬ GoesBackWhereItWas (fun v c p => if c.before.contains p then p else undoPath v c p) := fun h =>
  absurd (agree_at (fun f => f sensitive (change ["a.md"] [("b.md", "a.md")]) (path "a.md")) h.only)
    (by decide +kernel)

theorem wrong_links_are_counted_from_one :
    ¬ ResolvesTheNthLink (fun scan v files n i => linkTarget scan v files n (i - 1)) := fun h =>
  absurd (agree_at (fun f => f scan sensitive (files ["a.md"]) (note "n.md" "[a](a.md)") 1) h.only)
    (by decide +kernel)

theorem wrong_redirected_links_are_not_lost :
    ¬ ListsEveryLostLink (fun scan v c files n files' n' => (strays scan v c files n files' n').filter
      (fun s => s.withoutRename.isNone)) := fun h => absurd (h scan insensitive (change [] []) (files
      ["a.md"]) (note "n.md" "[a](a.md)") (files ["A.md"]) (note "n.md" "[a](a.md)") ⟨path "n.md", b
      "a.md", some (path "A.md")⟩) (by decide +kernel)

theorem wrong_revealed_notes_are_not_recorded :
    ¬ RewritesTheVault (fun scan v c notes => { rewriteVault scan v c notes with strays :=
      (rewriteVault scan v c (notes.filter (inRenameScope c))).strays }) := fun h => absurd (h.2 scan
      sensitive ⟨files ["a.md"], files ["a.md", "n.md"], [], []⟩
    [note "n.md" "[a](a.md) [n](n.md)"] ⟨path "n.md", b "n.md", none⟩) (by decide +kernel)

end AnthologyLinks.Examples
