import StrataWriteback.Witnesses

namespace StrataWriteback.Examples

open Strata StrataAgenda StrataWriteback
open StrataParse (Span)

def toLocated (tie : Located) : List Entry → Located
  | [] => .notFound
  | [e] => .found e
  | _ => tie

def sameLine (es : List Entry) (s : Stored) : List Entry := es.filter (fun e => e.line == s.line)

def nearestOf (es : List Entry) (s : Stored) : List Entry :=
  es.filter (fun e => es.all (fun o => decide (distance s e ≤ distance s o)))

def locateFirstMatch : LocateFn := fun es s =>
  toLocated .ambiguous ((sameLine es s).take 1)

def locateTrustsOffset : LocateFn := fun es s =>
  match es.filter (fun e => e.offset == s.offset) with
  | [e] => .found e
  | _ => locate es s

def locateHeadingFirst : LocateFn := fun es s =>
  match (sameLine es s).filter (fun e => e.heading == s.heading) with
  | [] => locate es s
  | under => toLocated .ambiguous (nearestOf under s)

def locateGuessesOnTie : LocateFn := fun es s =>
  toLocated .ambiguous ((nearestOf (sameLine es s) s).take 1)

def locateIgnoresHeading : LocateFn := fun es s =>
  toLocated .ambiguous (nearestOf (sameLine es s) s)

def locateAbortsOnSeveral : LocateFn := fun es s =>
  match (sameLine es s).filter (fun e => e.offset == s.offset) with
  | [e] => .found e
  | _ => toLocated .ambiguous (sameLine es s)

def locateForwardOnly : LocateFn := fun es s =>
  locate (es.filter (fun e => decide (s.offset ≤ e.offset))) s

def entryAt (file : Bytes) (offset : Nat) : Entry :=
  ((entries file).find? (fun e => e.offset == offset)).getD
    ⟨⟨⟨0, 0⟩, .open_, .none_, none, none, none, 0, false, 0⟩, [], none⟩

theorem wrong_first_match_fails_offset_wins : ¬ OffsetWins locateFirstMatch := fun h =>
  absurd (h (entries week) (gym 22 "Tue") (entryAt week 22) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem wrong_trusts_offset_fails_chosen_has_line : ¬ ChosenHasLine locateTrustsOffset := fun h =>
  absurd (h (entries week) ⟨22, b "- [ ] Swim", some (b "Tue")⟩ (entryAt week 22) (by decide +kernel))
    (by decide +kernel)

theorem wrong_heading_first_fails_locate_rule : ¬ FollowsLocateRule locateHeadingFirst := fun h =>
  absurd ((h (entries weekWithoutMonday) (gym 22 "Tue") (by decide +kernel)).2.1 (entryAt weekWithoutMonday 6))
    (by decide +kernel)

theorem wrong_guess_on_tie_fails_locate_rule : ¬ FollowsLocateRule locateGuessesOnTie := fun h =>
  absurd (h (entries twoGyms) (gym 14 "Fri") (by decide +kernel)).2.2 (by decide +kernel)

theorem wrong_ignores_heading_fails_locate_rule : ¬ FollowsLocateRule locateIgnoresHeading :=
  fun h => absurd (h (entries twoGyms) (gym 14 "Tue") (by decide +kernel)).2.2 (by decide +kernel)

theorem wrong_aborts_on_several_fails_locate_rule : ¬ FollowsLocateRule locateAbortsOnSeveral :=
  fun h => absurd (h (entries twoGyms) (gym 13 "Tue") (by decide +kernel)).2.2 (by decide +kernel)

theorem wrong_guess_on_tie_fails_scan_order : ¬ IgnoresScanOrder locateGuessesOnTie := fun h =>
  absurd (h (entries twoGyms) (entries twoGyms).reverse (gym 14 "Fri") (by decide +kernel)
    (List.reverse_perm _).symm) (by decide +kernel)

theorem wrong_forward_only_fails_any_offset : ¬ UniqueLineFoundAtAnyOffset locateForwardOnly :=
  fun h => absurd (h [entryAt week 22] (gym 22 "Tue") (entryAt week 22) 100000 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

def literalParse : Parser := fun text => readFrom false 0 false none (text.length + 1) text

def searchesRawLines : WriteFn := fun rules _ => writeBack rules literalParse

theorem wrong_raw_lines_fails_open_task_line : ¬ ChangesOnlyAnOpenTaskLine searchesRawLines := by
  intro h
  have := h {} parse 1 fencedThenTask ⟨4, b "- [ ] Water", none⟩ today .done (by decide +kernel)
    (by decide +kernel)
  revert this
  dsimp only
  decide +kernel

theorem wrong_raw_lines_edits_the_code_block :
    (searchesRawLines {} parse 1 fencedThenTask ⟨4, b "- [ ] Water", none⟩ today .done).file =
      b "```\n- [x] Water\n```\n- [ ] Water\n" := by
  decide +kernel

def trusting : Parts := { accept := fun _ _ => true }

def partsIgnoreBom : Parts := { rebuild := splice }

def dropReturns (file : Bytes) : Bytes := file.filter (· != 13)

def partsJoinWithNewlines : Parts := { rebuild := fun file edits => dropReturns (rebuild file edits) }

def partsAddFinalNewline : Parts := { rebuild := fun file edits => rebuild file edits ++ [10] }

def planAnyParagraphToken (_ : Rules) (text : Bytes) (r : TaskSyntax) (_ new : Task) (_ : Action) :
    List Splice :=
  (r.tokens.filter (fun t => slice text t.name == schedName)).flatMap (fun t =>
    new.sched.toList.map (fun x => ⟨t.arg, formatDate x⟩))

def partsAnyParagraphToken : Parts := { trusting with plan := planAnyParagraphToken }

theorem wrong_joins_with_newlines_fails_only_line :
    ¬ OnlyChosenLineChanges (writeBackWith partsJoinWithNewlines) := by
  intro h
  have := h {} parse 1 rent (storedAt rent 8) today .cancel (by decide +kernel) (by decide +kernel)
  revert this
  dsimp only
  decide +kernel

theorem wrong_final_newline_fails_only_line :
    ¬ OnlyChosenLineChanges (writeBackWith partsAddFinalNewline) := by
  intro h
  have := h {} parse 1 rent (storedAt rent 8) today .cancel (by decide +kernel) (by decide +kernel)
  revert this
  dsimp only
  decide +kernel

theorem wrong_paragraph_token_fails_only_line :
    ¬ OnlyChosenLineChanges (writeBackWith partsAnyParagraphToken) := by
  intro h
  have := h {} parse 1 wrapped (storedAt wrapped 0) today .deferDay (by decide +kernel)
    (by decide +kernel)
  revert this
  dsimp only
  decide +kernel

def planMovesDue (rules : Rules) (text : Bytes) (r : TaskSyntax) (old new : Task) (a : Action) :
    List Splice :=
  inOrder (plan rules text r old new a) (setDue rules text r new.sched)

def partsDeferMovesDue : Parts := { trusting with plan := planMovesDue }

def planRemovesEveryInvalid (_ : Rules) (text : Bytes) (r : TaskSyntax) (_ _ : Task) (_ : Action) :
    List Splice :=
  (invalidTokens text r).map (cutToken text)

def partsRemovesEveryInvalid : Parts := { trusting with plan := planRemovesEveryInvalid }

def planRemovesRestOfLine (_ : Rules) (text : Bytes) (r : TaskSyntax) (_ _ : Task) (_ : Action) :
    List Splice :=
  ((invalidTokens text r).take 1).map (fun t => ⟨⟨t.span.start, r.lineStop text⟩, []⟩)

def partsRemovesRestOfLine : Parts := { trusting with plan := planRemovesRestOfLine }

def planAppends (rules : Rules) (text : Bytes) (r : TaskSyntax) (old new : Task) (a : Action) :
    List Splice :=
  match a, old.sched with
  | .deferDay, none =>
    new.sched.toList.map (fun x => ⟨⟨r.lineStop text, r.lineStop text⟩, schedText x⟩)
  | _, _ => plan rules text r old new a

def partsAppend : Parts := { plan := planAppends }

def planLeavesGap (rules : Rules) (text : Bytes) (r : TaskSyntax) (old new : Task) (a : Action) :
    List Splice :=
  match a with
  | .removeInvalid => ((invalidTokens text r).take 1).map (fun t => ⟨t.span, []⟩)
  | _ => plan rules text r old new a

def partsLeaveGap : Parts := { plan := planLeavesGap }

def planRemovesLastInvalid (rules : Rules) (text : Bytes) (r : TaskSyntax) (old new : Task)
    (a : Action) : List Splice :=
  match a with
  | .removeInvalid => (invalidTokens text r).getLast?.toList.map (cutToken text)
  | _ => plan rules text r old new a

def partsRemoveLastInvalid : Parts := { plan := planRemovesLastInvalid }

theorem wrong_appends_after_blanks_fails_touches_only :
    ¬ TouchesOnlyCheckboxAndTokens (writeBackWith partsAppend) := fun h =>
  absurd (h {} parse 1 hardBreak (storedAt hardBreak 0) today .deferDay (by decide +kernel)
    (by decide +kernel)) (by decide +kernel)

theorem wrong_leaves_gap_fails_touches_only :
    ¬ TouchesOnlyCheckboxAndTokens (writeBackWith partsLeaveGap) := fun h =>
  absurd (h {} parse 1 twoInvalid (storedAt twoInvalid 0) today .removeInvalid (by decide +kernel)
    (by decide +kernel)) (by decide +kernel)

theorem wrong_removes_last_invalid_fails_touches_only :
    ¬ TouchesOnlyCheckboxAndTokens (writeBackWith partsRemoveLastInvalid) := fun h =>
  absurd (h {} parse 1 twoInvalid (storedAt twoInvalid 0) today .removeInvalid (by decide +kernel)
    (by decide +kernel)) (by decide +kernel)

theorem wrong_ignores_bom_fails_touches_only :
    ¬ TouchesOnlyCheckboxAndTokens (writeBackWith partsIgnoreBom) := fun h =>
  absurd (h {} parse 1 rent (storedAt rent 8) today .cancel (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem wrong_defer_moves_due_fails_touches_only :
    ¬ TouchesOnlyCheckboxAndTokens (writeBackWith partsDeferMovesDue) := fun h =>
  absurd (h {} parse 1 rent (storedAt rent 8) today .deferDay (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem wrong_removes_every_invalid_fails_touches_only :
    ¬ TouchesOnlyCheckboxAndTokens (writeBackWith partsRemovesEveryInvalid) := fun h =>
  absurd (h {} parse 1 twoInvalid (storedAt twoInvalid 0) today .removeInvalid (by decide +kernel)
    (by decide +kernel)) (by decide +kernel)

theorem wrong_removes_rest_of_line_fails_touches_only :
    ¬ TouchesOnlyCheckboxAndTokens (writeBackWith partsRemovesRestOfLine) := fun h =>
  absurd (h {} parse 1 twoInvalid (storedAt twoInvalid 0) today .removeInvalid (by decide +kernel)
    (by decide +kernel)) (by decide +kernel)

theorem wrong_no_reparse_check_fails_reparse :
    ¬ ReparseGivesActedTask (writeBackWith trusting) := by
  intro h
  have := h {} parse 1 unclosed (storedAt unclosed 0) today .deferDay
    (editOf (writeBackWith trusting {} parse 1
      unclosed (storedAt unclosed 0) today .deferDay).verdict)
    (afterOf (writeBackWith trusting {} parse 1
      unclosed (storedAt unclosed 0) today .deferDay).verdict)
    (by decide +kernel) (by decide +kernel)
  revert this
  dsimp only
  decide +kernel

def partsReportFirstSplice : Parts := { report := fun _ edits => hull (edits.take 1) }

def partsReportRawOffset : Parts :=
  { report := fun file edits =>
      { hull edits with start := (bomOf file).length + (hull edits).start } }

def partsReportWholeFile : Parts :=
  { report := fun file edits => ⟨0, (bodyOf file).length, (splice (bodyOf file) edits).length⟩ }

def partsReportNothing : Parts := { report := fun _ _ => ⟨0, 0, 0⟩ }

theorem wrong_first_splice_fails_edit_exact :
    ¬ EditIsExact (writeBackWith partsReportFirstSplice) := by
  intro h
  have := h {} parse 1 rent (storedAt rent 8) today .done
    (editOf (writeBackWith partsReportFirstSplice {} parse 1
      rent (storedAt rent 8) today .done).verdict)
    (afterOf (writeBackWith partsReportFirstSplice {} parse 1
      rent (storedAt rent 8) today .done).verdict)
    (by decide +kernel) (by decide +kernel)
  revert this
  dsimp only
  decide +kernel

theorem wrong_raw_offset_fails_edit_exact : ¬ EditIsExact (writeBackWith partsReportRawOffset) := by
  intro h
  have := h {} parse 1 rent (storedAt rent 8) today .cancel
    (editOf (writeBackWith partsReportRawOffset {} parse 1
      rent (storedAt rent 8) today .cancel).verdict)
    (afterOf (writeBackWith partsReportRawOffset {} parse 1
      rent (storedAt rent 8) today .cancel).verdict)
    (by decide +kernel) (by decide +kernel)
  revert this
  dsimp only
  decide +kernel

theorem wrong_whole_file_fails_pending :
    ¬ PendingActionsSurvive (writeBackWith partsReportWholeFile) := by
  intro h
  have := h {} parse 1 week (storedAt week 6) today .done
    (editOf (writeBackWith partsReportWholeFile {} parse 1
      week (storedAt week 6) today .done).verdict)
    (afterOf (writeBackWith partsReportWholeFile {} parse 1
      week (storedAt week 6) today .done).verdict)
    ⟨0, (entryAt week 22).task.loc, .done, today, (entryAt week 22).task.text⟩
    (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_stale_offsets_fails_queued :
    ¬ QueuedWritesStillFound (writeBackWith partsReportNothing) := by
  intro h
  have := h {} parse 1 three (storedAt three 0) today .deferDay
    (editOf (writeBackWith partsReportNothing {} parse 1
      three (storedAt three 0) today .deferDay).verdict)
    (afterOf (writeBackWith partsReportNothing {} parse 1
      three (storedAt three 0) today .deferDay).verdict)
    (by decide +kernel) (by decide +kernel)
  revert this
  dsimp only
  decide +kernel

def partsWriteThenCheck : Parts := { unsafeFile := fun _ written => written }

theorem wrong_write_then_check_fails_unchanged :
    ¬ UnchangedUnlessWritten (writeBackWith partsWriteThenCheck) := fun h =>
  absurd (h {} parse 1 unclosed (storedAt unclosed 0) today .deferDay (by decide +kernel))
    (by decide +kernel)

def partsSkipDueCheck : Parts := { act := actOn false true }

def partsGuessOnTie : Parts := { locate := locateGuessesOnTie }

theorem wrong_skips_due_check_fails_verdict :
    ¬ VerdictIsExact (writeBackWith partsSkipDueCheck) := by
  intro h
  have := (h {} parse 1 dueOverflow (storedAt dueOverflow 0) today .done (by decide +kernel)).2.2.2
    .repeatPastMax
  revert this
  decide +kernel

theorem wrong_guess_on_tie_fails_verdict : ¬ VerdictIsExact (writeBackWith partsGuessOnTie) := by
  intro h
  have := (h {} parse 1 twoGyms (gym 14 "Fri") today .done (by decide +kernel)).2.2.1
  revert this
  decide +kernel

def partsDropBom : Parts := { rebuild := fun file edits => splice (bodyOf file) edits }

theorem wrong_drops_bom_fails_bom_transparent : ¬ BomIsTransparent (writeBackWith partsDropBom) :=
  fun h => absurd (h {} parse 1 (bodyOf rent) (storedAt rent 8) today .cancel (by decide +kernel))
    (by decide +kernel)

def partsKeepOldFlag : Parts := { settle := fun t => t }

def partsNeverWrite : Parts := { accept := fun _ _ => false }

theorem wrong_keeps_old_flag_fails_writes :
    ¬ WritesWhenParserSeesOnlyTheEdit (writeBackWith partsKeepOldFlag) := by
  intro h
  have := h {} parse 1 lastYears (storedAt lastYears 0) today .done
    ((parse lastYears).headD ⟨⟨0, 0⟩, .open_, [], [], none⟩)
    { taskOf {} 1 lastYears ((parse lastYears).headD ⟨⟨0, 0⟩, .open_, [], [], none⟩) with
      sched := some (d 9999 1 1) }
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_never_writes_fails_writes :
    ¬ WritesWhenParserSeesOnlyTheEdit (writeBackWith partsNeverWrite) := by
  intro h
  have := h {} parse 1 three (storedAt three 0) today .cancel
    ((parse three).headD ⟨⟨0, 0⟩, .open_, [], [], none⟩)
    { taskOf {} 1 three ((parse three).headD ⟨⟨0, 0⟩, .open_, [], [], none⟩) with
      status := .cancelled }
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

def formatUnpadded (x : Date) : Bytes := b s!"{x.y}-{x.m}-{x.d}"

def parseLoose (arg : Bytes) : Option Date :=
  (parseDate arg).or (parseDate (arg.take 5 ++ [48] ++ arg.drop 5))

theorem wrong_unpadded_fails_round_trip : ¬ DatesRoundTrip parseDate formatUnpadded := fun h =>
  absurd (h.1 (d 2026 1 5) (by decide +kernel)) (by decide +kernel)

theorem wrong_loose_parse_fails_round_trip : ¬ DatesRoundTrip parseLoose formatDate := fun h =>
  absurd (h.2 (b "2026-1-05") (d 2026 1 5) (by decide +kernel)) (by decide +kernel)

end StrataWriteback.Examples
