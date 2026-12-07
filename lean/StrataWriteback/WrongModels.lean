import StrataWriteback.Witnesses

namespace StrataWriteback.Examples

open Strata StrataAgenda StrataWriteback
open StrataParse (Span)

def sameLine (n : Note) (s : Stored) : List Entry := n.entries.filter (fun e => e.line == s.line)

def underHeading (n : Note) (s : Stored) : List Entry :=
  (sameLine n s).filter (fun e => e.heading == s.heading)

def locateFirstMatch : LocateFn := fun n s => toLocated ((counted n s).take 1)

def locateTrustsOffset : LocateFn := fun n s =>
  match n.entries.filter (fun e => e.offset == s.offset) with
  | [e] => .found e
  | _ => locate n s

def locateOffsetFirst : LocateFn := fun n s =>
  match nearestOf (sameLine n s) s with
  | [] => .notFound
  | [e] => .found e
  | nearest => toLocated (nearest.filter (fun e => e.heading == s.heading))

def locateFallsBack : LocateFn := fun n s =>
  match underHeading n s with
  | [] => toLocated (nearestOf (sameLine n s) s)
  | under => toLocated (nearestOf under s)

def locateNeverFallsBack : LocateFn := fun n s => toLocated (nearestOf (underHeading n s) s)

def locateGuessesOnTie : LocateFn := fun n s => toLocated ((nearestOf (counted n s) s).take 1)

def locateAbortsOnSeveral : LocateFn := fun n s =>
  match (counted n s).filter (fun e => e.offset == s.offset) with
  | [e] => .found e
  | _ => toLocated (counted n s)

def locateForwardOnly : LocateFn := fun n s =>
  locate { n with entries := n.entries.filter (fun e => decide (s.offset ≤ e.offset)) } s

def entryAt (file : Bytes) (offset : Nat) : Entry :=
  ((note file).entries.find? (fun e => e.offset == offset)).getD
    ⟨⟨⟨⟨0, 0⟩, .open_, .none_, none, none, none, 0, false, 0⟩, [], none⟩, ⟨⟨0, 0⟩, .open_, [], []⟩⟩

theorem wrong_offset_first_fails_locate_rule : ¬ FollowsLocateRule locateOffsetFirst := fun h =>
  absurd ((h (note weekWithoutMonday) (gym 22 "Tue") (by decide +kernel)).2.1
    (entryAt weekWithoutMonday 6)) (by decide +kernel)

theorem wrong_falls_back_fails_locate_rule : ¬ FollowsLocateRule locateFallsBack := fun h =>
  absurd (h (note tuesdayDone) (gym 22 "Tue") (by decide +kernel)).1 (by decide +kernel)

theorem wrong_never_falls_back_fails_locate_rule : ¬ FollowsLocateRule locateNeverFallsBack :=
  fun h => absurd (h (note tuesdayRenamed) (gym 22 "Tue") (by decide +kernel)).1 (by decide +kernel)

theorem wrong_guess_on_tie_fails_locate_rule : ¬ FollowsLocateRule locateGuessesOnTie := fun h =>
  absurd (h (note twice) (gym 11 "Mon") (by decide +kernel)).2.2 (by decide +kernel)

theorem wrong_aborts_on_several_fails_locate_rule : ¬ FollowsLocateRule locateAbortsOnSeveral :=
  fun h => absurd (h (note twice) (gym 12 "Mon") (by decide +kernel)).2.2 (by decide +kernel)

theorem wrong_falls_back_fails_stays_under_heading : ¬ ChosenStaysUnderHeading locateFallsBack :=
  fun h => absurd (h (note tuesdayDone) (gym 22 "Tue") (entryAt tuesdayDone 6)) (by decide +kernel)

theorem wrong_trusts_offset_fails_stays_under_heading :
    ¬ ChosenStaysUnderHeading locateTrustsOffset := fun h =>
  absurd (h (note week) ⟨22, b "- [ ] Swim", some (b "Tue")⟩ (entryAt week 22) (by decide +kernel))
    (by decide +kernel)

theorem wrong_offset_first_fails_other_sections : ¬ IgnoresOtherSections locateOffsetFirst :=
  fun h => absurd (h (note week) ⟨[b "Mon"], [entryAt week 6]⟩ (gym 22 "Mon") (by decide +kernel)
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem wrong_first_match_fails_offset_wins : ¬ OffsetWins locateFirstMatch := fun h =>
  absurd (h (note twice) (gym 16 "Mon") (entryAt twice 16) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)) (by decide +kernel)

theorem wrong_guess_on_tie_fails_scan_order : ¬ IgnoresScanOrder locateGuessesOnTie := fun h =>
  absurd (h (note twice).headings (note twice).entries (note twice).entries.reverse (gym 11 "Mon")
    (List.reverse_perm _).symm) (by decide +kernel)

theorem wrong_forward_only_fails_any_offset : ¬ UniqueLineFoundAtAnyOffset locateForwardOnly :=
  fun h => absurd (h (note week) (gym 22 "Tue") (entryAt week 22) 100000 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)

def readWith (fix : Bytes → List HeadingSyntax → Entry → Entry) : NoteFn := fun parse path text =>
  let n := noteOf parse path text
  { n with entries := n.entries.map (fix text (parse text).headings) }

def readNoHeading : NoteFn := readWith (fun _ _ e => { e with heading := none })

def readFirstHeading : NoteFn := readWith (fun text hs e =>
  { e with heading := (hs.find? (fun h => decide (h.span.start < e.offset))).map (headingText text) })

def readCheckboxOffset : NoteFn := readWith (fun _ _ e =>
  { e with task := { e.task with loc := ⟨e.task.loc.path, e.source.checkbox.start⟩ } })

def readLineWithEnding : NoteFn := readWith (fun _ _ e => { e with line := e.line ++ [10] })

def readLastDate : NoteFn := readWith (fun text _ e =>
  { e with task := { e.task with sched := (schedTokens text e.source).getLast?.map (·.2) } })

def readWrappedTokens : NoteFn := readWith (fun text _ e =>
  { e with task := { e.task with sched := (e.source.tokens.filterMap (fun t =>
    match meaning text t with
    | some (.sched x) => some x
    | _ => none)).head? } })

def readWholeLineAsTitle : NoteFn := readWith (fun _ _ e =>
  { e with task := { e.task with text := textKey e.line } })

theorem wrong_no_heading_fails_nearest_above : ¬ HeadingIsNearestAbove readNoHeading := fun h =>
  absurd (h parse 1 week).2 (by decide +kernel)

theorem wrong_first_heading_fails_nearest_above : ¬ HeadingIsNearestAbove readFirstHeading :=
  fun h => absurd (h parse 1 week).2 (by decide +kernel)

theorem wrong_checkbox_offset_fails_whole_line : ¬ EntryIsItsWholeLine readCheckboxOffset := fun h =>
  absurd (h parse 1 week).2 (by decide +kernel)

theorem wrong_line_with_ending_fails_whole_line : ¬ EntryIsItsWholeLine readLineWithEnding :=
  fun h => absurd (h parse 1 week).2 (by decide +kernel)

theorem wrong_last_date_fails_first_counts : ¬ FirstValidTokenCounts readLastDate := by
  intro h
  have := h parse 1 twoDates
  revert this
  dsimp only
  decide +kernel

theorem wrong_wrapped_tokens_fails_first_counts : ¬ FirstValidTokenCounts readWrappedTokens := by
  intro h
  have := h parse 1 wrapped
  revert this
  dsimp only
  decide +kernel

theorem wrong_whole_line_fails_title : ¬ TitleIsTheVisibleWords readWholeLineAsTitle := fun h =>
  absurd (h parse 1 week) (by decide +kernel)

def literalParse : Parser := fun text => readFrom false 0 false (text.length + 1) text

def searchesRawLines : RunFn := fun _ => run literalParse

def anyTasks : Parts := { sameTasks := fun _ _ => true }

def trusting : Parts := { anyTasks with sameMarks := fun _ _ => true }

def partsIgnoreBom : Parts := { rebuild := splice }

def rebuilt (file : Bytes) (edits : List Splice) : Bytes := bomOf file ++ splice (bodyOf file) edits

def partsJoinWithNewlines : Parts :=
  { rebuild := fun file edits => (rebuilt file edits).filter (· != 13) }

def partsAddFinalNewline : Parts := { rebuild := fun file edits => rebuilt file edits ++ [10] }

def planWrappedToken (text : Bytes) (r : TaskSyntax) (_ new : Task) (_ : Action) :
    List (List Splice) :=
  [(r.tokens.filter (fun t => slice text t.name == schedName)).flatMap (fun t =>
    new.sched.toList.map (fun x => ⟨t.arg, formatDate x⟩))]

def partsWrappedToken : Parts :=
  { trusting with insideLine := fun _ _ _ => true, plans := planWrappedToken }

theorem wrong_raw_lines_fails_only_line : ¬ OnlyTheTargetLineChanges searchesRawLines := by
  intro h
  have := h parse 1 fencedThenTask (.act ⟨4, b "- [ ] Water", none⟩ today .done) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_raw_lines_edits_the_code_block :
    (searchesRawLines parse 1 fencedThenTask (.act ⟨4, b "- [ ] Water", none⟩ today .done)).file =
      b "```\n- [x] Water\n```\n- [ ] Water\n" := by
  decide +kernel

theorem wrong_joins_with_newlines_fails_only_line :
    ¬ OnlyTheTargetLineChanges (runWith partsJoinWithNewlines) := by
  intro h
  have := h parse 1 rent (.act (storedAt rent 8) today .cancel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_final_newline_fails_only_line :
    ¬ OnlyTheTargetLineChanges (runWith partsAddFinalNewline) := by
  intro h
  have := h parse 1 rent (.act (storedAt rent 8) today .cancel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_wrapped_token_fails_only_line :
    ¬ OnlyTheTargetLineChanges (runWith partsWrappedToken) := by
  intro h
  have := h parse 1 wrapped (.act (storedAt wrapped 0) today .deferDay) (by decide +kernel)
  revert this
  decide +kernel

def partsOffsetFirst : Parts := { locate := locateOffsetFirst }

def partsFallBack : Parts := { locate := locateFallsBack }

theorem wrong_offset_first_fails_stays_under_stored_heading :
    ¬ StaysUnderTheStoredHeading (runWith partsOffsetFirst) := by
  intro h
  have := h parse 1 weekWithoutMonday (gym 22 "Tue") today .done (by decide +kernel)
  revert this
  dsimp only
  decide +kernel

theorem wrong_falls_back_fails_stays_under_stored_heading :
    ¬ StaysUnderTheStoredHeading (runWith partsFallBack) := by
  intro h
  have := h parse 1 tuesdayDone (gym 22 "Tue") today .done (by decide +kernel)
  revert this
  dsimp only
  decide +kernel

abbrev PlanFn := Bytes → TaskSyntax → Task → Task → Action → List (List Splice)

def planMovesDue : PlanFn := fun text r old new a =>
  (plans text r old new a).map (fun x => inOrder x (setDue text r new.sched))

def partsDeferMovesDue : Parts := { trusting with plans := planMovesDue }

def planRemovesEveryInvalid : PlanFn := fun text r _ _ _ =>
  [(invalidTokens text r).map (cutToken text)]

def partsRemoveEveryInvalid : Parts := { trusting with plans := planRemovesEveryInvalid }

def planRemovesRestOfLine : PlanFn := fun text r _ _ _ =>
  [((invalidTokens text r).take 1).map (fun t => ⟨⟨t.span.start, r.lineStop text⟩, []⟩)]

def partsRemoveRestOfLine : Parts := { trusting with plans := planRemovesRestOfLine }

def planAppends : PlanFn := fun text r old new a =>
  match a, old.sched with
  | .deferDay, none =>
    [new.sched.toList.map (fun x => ⟨⟨r.lineStop text, r.lineStop text⟩, schedText x⟩)]
  | _, _ => plans text r old new a

def partsAppend : Parts := { plans := planAppends }

def partsCheckboxFirst : Parts := { plans := fun text r old new a => (plans text r old new a).reverse }

def planLeavesGap : PlanFn := fun text r _ _ _ =>
  [((invalidTokens text r).take 1).map (fun t => ⟨t.span, []⟩)]

def partsLeaveGap : Parts := { plans := planLeavesGap }

def planRemovesLastInvalid : PlanFn := fun text r _ _ _ =>
  [(invalidTokens text r).getLast?.toList.map (cutToken text)]

def partsRemoveLastInvalid : Parts := { plans := planRemovesLastInvalid }

def planRemovesOneRepeat : PlanFn := fun text r _ _ _ =>
  [((repeatTokens text r).take 1).map (fun t => cutToken text t.1)]

def partsRemoveOneRepeat : Parts := { trusting with plans := planRemovesOneRepeat }

def planLastDate : PlanFn := fun text r _ new _ =>
  [(schedTokens text r).getLast?.toList.flatMap (fun t =>
    new.sched.toList.map (fun x => ⟨t.1.arg, formatDate x⟩))]

def partsLastDate : Parts := { trusting with plans := planLastDate }

def breaksTouchesOnly (parts : Parts) (file : Bytes) (offset : Nat) (a : Action) : Prop :=
  (runWith parts parse 1 file (.act (storedAt file offset) today a)).verdict.isWritten = true ∧
    ∀ e ∈ (note file).entries, ∀ new ∈ outcomes e today a,
      ∀ edits ∈ permitted (bodyOf file) e.source e.task new a,
        (permitted (bodyOf file) e.source e.task new a).find?
          (faithful parse 1 (bodyOf file) e (reflag new)) = some edits →
        (runWith parts parse 1 file (.act (storedAt file offset) today a)).file ≠
          bomOf file ++ splice (bodyOf file) edits

instance (parts : Parts) (file : Bytes) (offset : Nat) (a : Action) :
    Decidable (breaksTouchesOnly parts file offset a) := by
  unfold breaksTouchesOnly
  infer_instance

theorem fails_touches_only (parts : Parts) (file : Bytes) (offset : Nat) (a : Action)
    (wrong : breaksTouchesOnly parts file offset a) :
    ¬ TouchesOnlyCheckboxAndTokens (runWith parts) := by
  intro h
  obtain ⟨e, he, _, _, new, hnew, edits, hedits, hfirst, hfile⟩ :=
    h parse 1 file (storedAt file offset) today a wrong.1
  exact wrong.2 e he new hnew edits hedits hfirst hfile

theorem wrong_appends_after_blanks_fails_touches_only :
    ¬ TouchesOnlyCheckboxAndTokens (runWith partsAppend) :=
  fails_touches_only _ hardBreak 0 .deferDay (by decide +kernel)

theorem wrong_checkbox_first_fails_touches_only :
    ¬ TouchesOnlyCheckboxAndTokens (runWith partsCheckboxFirst) :=
  fails_touches_only _ three 0 .deferDay (by decide +kernel)

theorem wrong_leaves_gap_fails_touches_only :
    ¬ TouchesOnlyCheckboxAndTokens (runWith partsLeaveGap) :=
  fails_touches_only _ twoInvalid 0 .removeInvalid (by decide +kernel)

theorem wrong_removes_last_invalid_fails_touches_only :
    ¬ TouchesOnlyCheckboxAndTokens (runWith partsRemoveLastInvalid) :=
  fails_touches_only _ twoInvalid 0 .removeInvalid (by decide +kernel)

theorem wrong_removes_one_repeat_fails_touches_only :
    ¬ TouchesOnlyCheckboxAndTokens (runWith partsRemoveOneRepeat) :=
  fails_touches_only _ twoRepeats 0 .removeRepeat (by decide +kernel)

theorem wrong_last_date_fails_touches_only :
    ¬ TouchesOnlyCheckboxAndTokens (runWith partsLastDate) :=
  fails_touches_only _ twoDates 0 .deferDay (by decide +kernel)

theorem wrong_ignores_bom_fails_touches_only :
    ¬ TouchesOnlyCheckboxAndTokens (runWith partsIgnoreBom) :=
  fails_touches_only _ rent 8 .cancel (by decide +kernel)

theorem wrong_defer_moves_due_fails_touches_only :
    ¬ TouchesOnlyCheckboxAndTokens (runWith partsDeferMovesDue) :=
  fails_touches_only _ rent 8 .deferDay (by decide +kernel)

theorem wrong_removes_every_invalid_fails_touches_only :
    ¬ TouchesOnlyCheckboxAndTokens (runWith partsRemoveEveryInvalid) :=
  fails_touches_only _ twoInvalid 0 .removeInvalid (by decide +kernel)

theorem wrong_removes_rest_of_line_fails_touches_only :
    ¬ TouchesOnlyCheckboxAndTokens (runWith partsRemoveRestOfLine) :=
  fails_touches_only _ twoInvalid 0 .removeInvalid (by decide +kernel)

def writtenBy (w : RunFn) (file : Bytes) (q : Request) : Written :=
  writtenOf (w parse 1 file q).verdict

theorem wrong_no_task_check_fails_reparse :
    ¬ ReparseGivesTheActedTask (runWith anyTasks) := by
  intro h
  have := h parse 1 unclosed (storedAt unclosed 0) today .deferDay
    (writtenBy (runWith anyTasks) unclosed (.act (storedAt unclosed 0) today .deferDay))
    (by decide +kernel)
  revert this
  dsimp only
  decide +kernel

def partsIgnoreMarks : Parts := { sameMarks := fun _ _ => true }

theorem wrong_ignores_marks_destroys_the_link :
    ¬ EverythingElseSurvives (runWith partsIgnoreMarks) := by
  intro h
  have := h parse 1 splitLink (.act (storedAt splitLink 0) today .deferDay)
    (writtenBy (runWith partsIgnoreMarks) splitLink (.act (storedAt splitLink 0) today .deferDay))
    (by decide +kernel)
  revert this
  dsimp only
  decide +kernel

theorem wrong_ignores_marks_creates_a_tag :
    ¬ EverythingElseSurvives (runWith partsIgnoreMarks) := by
  intro h
  have := h parse 1 gluedTag (.act (storedAt gluedTag 0) today .removeInvalid)
    (writtenBy (runWith partsIgnoreMarks) gluedTag (.act (storedAt gluedTag 0) today .removeInvalid))
    (by decide +kernel)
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

def reportsNewFileAsBase : RunFn := fun parse path file q =>
  { run parse path file q with base := (run parse path file q).file }

theorem wrong_first_splice_fails_edit_exact : ¬ EditIsExact (runWith partsReportFirstSplice) := by
  intro h
  have := h parse 1 twoRepeats (.act (storedAt twoRepeats 0) today .removeRepeat)
    (writtenBy (runWith partsReportFirstSplice) twoRepeats
      (.act (storedAt twoRepeats 0) today .removeRepeat)) (by decide +kernel)
  revert this
  dsimp only
  decide +kernel

theorem wrong_raw_offset_fails_edit_exact : ¬ EditIsExact (runWith partsReportRawOffset) := by
  intro h
  have := h parse 1 rent (.act (storedAt rent 8) today .cancel)
    (writtenBy (runWith partsReportRawOffset) rent (.act (storedAt rent 8) today .cancel))
    (by decide +kernel)
  revert this
  dsimp only
  decide +kernel

theorem wrong_base_fails_edit_exact : ¬ EditIsExact reportsNewFileAsBase := fun h =>
  absurd (h parse 1 three (.act (storedAt three 0) today .done)
    (writtenBy reportsNewFileAsBase three (.act (storedAt three 0) today .done))
    (by decide +kernel)).1 (by decide +kernel)

theorem wrong_undo_reports_nothing_fails_edit_exact :
    ¬ EditIsExact (runWith partsReportNothing) := by
  intro h
  have := h parse 1 rentDone.file (.undo (writtenOf rentDone.verdict).receipt)
    (writtenBy (runWith partsReportNothing) rentDone.file
      (.undo (writtenOf rentDone.verdict).receipt)) (by decide +kernel)
  revert this
  dsimp only
  decide +kernel

theorem wrong_whole_file_fails_pending :
    ¬ PendingActionsFollowTheirTask (runWith partsReportWholeFile) := by
  intro h
  have := h parse 1 week (.act (storedAt week 6) today .done)
    (writtenBy (runWith partsReportWholeFile) week (.act (storedAt week 6) today .done))
    (pendingOn (entryAt week 22)) (by decide +kernel)
  revert this
  dsimp only
  decide +kernel

theorem wrong_stale_offsets_fails_pending :
    ¬ PendingActionsFollowTheirTask (runWith partsReportNothing) := by
  intro h
  have := h parse 1 three (.act (storedAt three 0) today .deferDay)
    (writtenBy (runWith partsReportNothing) three (.act (storedAt three 0) today .deferDay))
    (pendingOn (entryAt three 21)) (by decide +kernel)
  revert this
  dsimp only
  decide +kernel

theorem wrong_stale_offsets_fails_queued :
    ¬ QueuedWritesStillFound (runWith partsReportNothing) := by
  intro h
  have := h parse 1 three (.act (storedAt three 0) today .deferDay)
    (writtenBy (runWith partsReportNothing) three (.act (storedAt three 0) today .deferDay))
    (by decide +kernel)
  revert this
  dsimp only
  decide +kernel

def feedIgnoresOutsideChange : FeedFn := fun parse path _ id r => feed parse path r.base id r

def feedAlwaysExternal : FeedFn := fun parse path _ _ r =>
  [.file path (tasksIn parse path (bodyOf r.file))]

def payHeld : Bytes := b "- [ ] Pay\n- [ ] Run\n"

def payOnDisk : Bytes := b "- [ ] Pay\n- [ ] Pay @due(2027-01-01)\n- [ ] Run\n"

theorem wrong_ignores_outside_change_fails_agenda :
    ¬ AgendaFollowsTheFile feedIgnoresOutsideChange := by
  intro h
  have := (h parse 1 payHeld payOnDisk (.act ⟨10, b "- [ ] Run", none⟩ today .done) 0
    (agendaState payHeld [pendingOn (entryAt payHeld 0)]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).2.2.1
  revert this
  decide +kernel

def statusesAfter (f : FeedFn) : List Status :=
  ((f parse 1 payHeld 0 (act payOnDisk ⟨10, b "- [ ] Run", none⟩ .done)).foldl specStep
    (agendaState payHeld [pendingOn (entryAt payHeld 0)])).display.map (·.status)

theorem wrong_ignores_outside_change_keeps_a_stale_action :
    statusesAfter feedIgnoresOutsideChange = [.done, .open_, .done] ∧
      statusesAfter feed = [.open_, .open_, .done] := by
  decide +kernel

theorem wrong_always_external_fails_agenda : ¬ AgendaFollowsTheFile feedAlwaysExternal := by
  intro h
  have := (h parse 1 three three (.act (storedAt three 0) today .deferDay) 0
    (stateOf three) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2.2.2 rfl
  revert this
  decide +kernel

def partsWriteThenCheck : Parts := { unsafeFile := fun _ written => written }

theorem wrong_write_then_check_fails_unchanged :
    ¬ UnchangedUnlessWritten (runWith partsWriteThenCheck) := fun h =>
  absurd ((h parse 1 gluedTag (.act (storedAt gluedTag 0) today .removeInvalid)).2
    (by decide +kernel)) (by decide +kernel)

def partsSkipDueCheck : Parts := { act := actOn false true }

def partsGuessOnTie : Parts := { locate := locateGuessesOnTie }

def partsOnlyAtTheEnd : Parts :=
  { plans := fun text r old new a => (plans text r old new a).take 1 }

theorem wrong_skips_due_check_fails_act_verdict :
    ¬ ActVerdictIsExact (runWith partsSkipDueCheck) := by
  intro h
  have := (h parse 1 dueOverflow (storedAt dueOverflow 0) today .done).2.2.2.1 .repeatPastMax
  revert this
  decide +kernel

theorem wrong_guess_on_tie_fails_act_verdict : ¬ ActVerdictIsExact (runWith partsGuessOnTie) := by
  intro h
  have := (h parse 1 twice (gym 11 "Mon") today .done).2.2.1
  revert this
  decide +kernel

theorem wrong_only_at_the_end_fails_act_verdict :
    ¬ ActVerdictIsExact (runWith partsOnlyAtTheEnd) := by
  intro h
  have := (h parse 1 unclosed (storedAt unclosed 0) today .deferDay).2.2.2.2
  revert this
  decide +kernel

def partsKeepOldFlag : Parts := { settle := fun t => t }

def partsNeverWrite : Parts := { sameTasks := fun _ _ => false }

def newTask (file : Bytes) (offset : Nat) (a : Action) : Task :=
  (outcomes (entryAt file offset) today a).headD (entryAt file offset).task

def firstPlan (file : Bytes) (offset : Nat) (a : Action) : List Splice :=
  (permitted (bodyOf file) (entryAt file offset).source (entryAt file offset).task
    (newTask file offset a) a).headD []

theorem wrong_keeps_old_flag_fails_writes :
    ¬ WritesWhenTheParserSeesOnlyTheEdit (runWith partsKeepOldFlag) := fun h =>
  absurd (h parse 1 lastYears (storedAt lastYears 0) today .done (entryAt lastYears 0)
    (newTask lastYears 0 .done) (firstPlan lastYears 0 .done) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem wrong_never_writes_fails_writes :
    ¬ WritesWhenTheParserSeesOnlyTheEdit (runWith partsNeverWrite) := fun h =>
  absurd (h parse 1 three (storedAt three 0) today .cancel (entryAt three 0)
    (newTask three 0 .cancel) (firstPlan three 0 .cancel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

def partsRememberOneSplice : Parts :=
  { receipt := fun text next e edits => ⟨next, e.offset, e.task, (invert text 0 0 edits).take 1⟩ }

def partsTrustingOneSplice : Parts :=
  { trusting with
    receipt := fun text next e edits => ⟨next, e.offset, e.task, (invert text 0 0 edits).take 1⟩ }

def searchPlace (rc : Receipt) (text : Bytes) : Option Nat :=
  match nearestOf ((noteOf parse 1 text).entries.filter (fun e =>
      e.line == lineAt rc.text rc.offset)) ⟨rc.offset, [], none⟩ with
  | [e] => some e.offset
  | _ => none

def partsUndoBySearch : Parts := { place := searchPlace }

def partsUndoNeedsSameFile : Parts :=
  { place := fun rc text => if text = rc.text then some rc.offset else none }

theorem wrong_remembers_one_splice_fails_undo_file :
    ¬ UndoRestoresTheFile (runWith partsRememberOneSplice) := by
  intro h
  have := h parse 1 rent (storedAt rent 8) today .done
    (writtenBy (runWith partsRememberOneSplice) rent (.act (storedAt rent 8) today .done))
    (by decide +kernel)
  revert this
  dsimp only
  decide +kernel

theorem wrong_undo_by_search_fails_own_line :
    ¬ UndoRestoresOnlyItsOwnLine (runWith partsUndoBySearch) := by
  intro h
  have := h parse parse 1 1 gymLater (b "- [x] Gym\n- [ ] Run\n- [x] Gym 5\n")
    ⟨20, b "- [ ] Gym", none⟩ today .done (writtenOf gymDone.verdict) (by decide +kernel)
    (by decide +kernel)
  revert this
  dsimp only
  decide +kernel

theorem wrong_undo_by_search_reopens_another_task :
    (runWith partsUndoBySearch parse 1 (b "- [x] Gym\n- [ ] Run\n- [x] Gym 5\n")
      (.undo (writtenOf gymDone.verdict).receipt)).file = b "- [ ] Gym\n- [ ] Run\n- [x] Gym 5\n" := by
  decide +kernel

theorem wrong_trusting_one_splice_fails_gives_back :
    ¬ UndoGivesBackTheTask (runWith partsTrustingOneSplice) := by
  intro h
  let first := runWith partsTrustingOneSplice parse 1 rent (.act (storedAt rent 8) today .done)
  have := h parse parse 1 1 rent first.file (storedAt rent 8) today .done (writtenOf first.verdict)
    (writtenBy (runWith partsTrustingOneSplice) first.file
      (.undo (writtenOf first.verdict).receipt)) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_undo_needs_same_file_fails_undo_verdict :
    ¬ UndoVerdictIsExact (runWith partsUndoNeedsSameFile) := by
  intro h
  have := (h parse 1 (gymDone.file ++ b "# New\n") (writtenOf gymDone.verdict).receipt).2.1
  revert this
  decide +kernel

def partsDropBom : Parts := { rebuild := fun file edits => splice (bodyOf file) edits }

theorem wrong_drops_bom_fails_bom_transparent : ¬ BomIsTransparent (runWith partsDropBom) :=
  fun h => absurd (h parse 1 (bodyOf rent) (.act (storedAt rent 8) today .cancel) (by decide +kernel))
    (by decide +kernel)

def formatUnpadded (x : Date) : Bytes := b s!"{x.y}-{x.m}-{x.d}"

def parseLoose (arg : Bytes) : Option Date :=
  (parseDate arg).or (parseDate (arg.take 5 ++ [48] ++ arg.drop 5))

theorem wrong_unpadded_fails_round_trip : ¬ DatesRoundTrip parseDate formatUnpadded := fun h =>
  absurd (h.1 (d 2026 1 5) (by decide +kernel)) (by decide +kernel)

theorem wrong_loose_parse_fails_round_trip : ¬ DatesRoundTrip parseLoose formatDate := fun h =>
  absurd (h.2 (b "2026-1-05") (d 2026 1 5) (by decide +kernel)) (by decide +kernel)

end StrataWriteback.Examples
