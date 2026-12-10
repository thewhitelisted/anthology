import AnthologyWriteback.Witnesses

namespace AnthologyWriteback.Examples

open Anthology AnthologyAgenda AnthologyWriteback
open AnthologyParse (Span)

def copiesOf (entries : List Entry) (s : Stored) : List Entry :=
  entries.filter (fun e => e.line == s.line)

def distance (offset : Nat) (e : Entry) : Nat := (e.offset - offset) + (offset - e.offset)

def nearest (offset : Nat) (es : List Entry) : List Entry :=
  es.filter (fun e => es.all (fun o => decide (distance offset e ≤ distance offset o)))

def locateNearest : LocateFn := fun _ entries s => toLocated (nearest s.offset (copiesOf entries s))

def locateOnlyCountsNow : LocateFn := fun file entries s =>
  if file = s.seen.file then locate file entries s else toLocated (copiesOf entries s)

def locateOnlyCountsBefore : LocateFn := fun file entries s =>
  if file = s.seen.file then locate file entries s
  else if s.seen.lines.count s.line = 1 then toLocated ((copiesOf entries s).take 1)
  else .ambiguous

def locateTrustsOffset : LocateFn := fun file entries s =>
  match (copiesOf entries s).filter (fun e => e.offset == s.offset) with
  | [e] => .found e
  | _ => locate file entries s

def locateNeverUsesOffset : LocateFn := fun _ entries s => toLocated (copiesOf entries s)

def locateSkipsLineCheck : LocateFn := fun file entries s =>
  if file = s.seen.file then toLocated (entries.filter (fun e => e.offset == s.offset))
  else locate file entries s

def locateNothing : LocateFn := fun _ _ _ => .notFound

def locateCountsTaskLines : LocateFn := fun file entries s =>
  if file = s.seen.file then locate file entries s
  else if ((Examples.entries s.seen.file).map (·.line)).count s.line = 1 then
    toLocated (copiesOf entries s)
  else .ambiguous

def entryAt (file : Bytes) (offset : Nat) : Entry :=
  ((entries file).find? (fun e => e.offset == offset)).getD
    ⟨⟨⟨⟨0, 0⟩, .open_, .none_, none, none, none, 0, false, 0⟩, []⟩, ⟨⟨0, 0⟩, .open_, [], []⟩⟩

def breaksRule (loc : LocateFn) (held file : Bytes) (offset at_ : Nat) : Prop :=
  ¬ (loc file (entries file) (storedAt held offset) = .found (entryAt file at_) ↔
    IsStoredTask file (entries file) (storedAt held offset) (entryAt file at_))

instance (loc : LocateFn) (held file : Bytes) (offset at_ : Nat) :
    Decidable (breaksRule loc held file offset at_) := by
  unfold breaksRule
  infer_instance

theorem fails_rule (loc : LocateFn) (held file : Bytes) (offset at_ : Nat)
    (wrong : breaksRule loc held file offset at_) : ¬ FollowsLocateRule loc := fun h =>
  wrong ((h file (entries file) (storedAt held offset)).1 (entryAt file at_))

theorem wrong_nearest_fails_locate_rule : ¬ FollowsLocateRule locateNearest :=
  fails_rule _ three oneGymLeft 21 11 (by decide +kernel)

theorem wrong_only_counts_now_fails_locate_rule : ¬ FollowsLocateRule locateOnlyCountsNow :=
  fails_rule _ three oneGymLeft 21 11 (by decide +kernel)

theorem wrong_only_counts_before_fails_locate_rule : ¬ FollowsLocateRule locateOnlyCountsBefore :=
  fails_rule _ three planTwice 0 0 (by decide +kernel)

theorem wrong_trusts_offset_fails_locate_rule : ¬ FollowsLocateRule locateTrustsOffset :=
  fails_rule _ three threeGyms 21 21 (by decide +kernel)

theorem wrong_never_uses_offset_fails_locate_rule : ¬ FollowsLocateRule locateNeverUsesOffset :=
  fails_rule _ three three 21 21 (by decide +kernel)

theorem wrong_finds_nothing_fails_locate_rule : ¬ FollowsLocateRule locateNothing :=
  fails_rule _ three threeMoved 0 37 (by decide +kernel)

theorem wrong_skips_line_check_fails_locate_rule : ¬ FollowsLocateRule locateSkipsLineCheck :=
  fun h => absurd ((h three (entries three) { storedAt three 21 with line := b "- [ ] Swim" }).1
    (entryAt three 21)) (by decide +kernel)

theorem wrong_counts_task_lines_fails_locate_rule : ¬ FollowsLocateRule locateCountsTaskLines :=
  fails_rule _ taskThenFenced (b "```\n" ++ taskThenFenced) 0 20 (by decide +kernel)

def readWith (fix : Bytes → Entry → Entry) : ReadFn := fun parse path text =>
  (entriesOf parse path text).map (fix text)

def readCheckboxOffset : ReadFn := readWith (fun _ e =>
  { e with task := { e.task with loc := ⟨e.task.loc.path, e.source.checkbox.start⟩ } })

def readLineWithEnding : ReadFn := readWith (fun _ e => { e with line := e.line ++ [10] })

def readLastDate : ReadFn := readWith (fun text e =>
  { e with task := { e.task with sched := (schedTokens text e.source).getLast?.map (·.2) } })

def readWrappedTokens : ReadFn := readWith (fun text e =>
  { e with task := { e.task with sched := (e.source.tokens.filterMap (fun t =>
    match meaning text t with
    | some (.sched x) => some x
    | _ => none)).head? } })

def readWholeLineAsTitle : ReadFn := readWith (fun _ e =>
  { e with task := { e.task with text := textKey e.line } })

def readLastPriority : ReadFn := readWith (fun text e =>
  { e with task := { e.task with
    prio := ((e.source.linePriorities text).getLast?.map (·.2)).getD .none_ } })

def readNoPriorityOrFlag : ReadFn := readWith (fun _ e =>
  { e with task := { e.task with prio := .none_, pastMax := false } })

def readFlagFromDue : ReadFn := readWith (fun _ e =>
  { e with task := { e.task with pastMax := stepPastMax { e.task with sched := none } } })

theorem wrong_checkbox_offset_fails_whole_line : ¬ EntryIsItsWholeLine readCheckboxOffset := fun h =>
  absurd (h parse 1 three).2 (by decide +kernel)

theorem wrong_line_with_ending_fails_whole_line : ¬ EntryIsItsWholeLine readLineWithEnding :=
  fun h => absurd (h parse 1 three).2 (by decide +kernel)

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

theorem wrong_last_priority_fails_first_counts : ¬ FirstValidTokenCounts readLastPriority := by
  intro h
  have := h parse 1 priorities
  revert this
  dsimp only
  decide +kernel

theorem wrong_no_priority_fails_first_counts : ¬ FirstValidTokenCounts readNoPriorityOrFlag := by
  intro h
  have := h parse 1 (bodyOf rent)
  revert this
  dsimp only
  decide +kernel

theorem wrong_no_flag_fails_repeat_flag : ¬ RepeatFlagIsOneStepPastMax readNoPriorityOrFlag :=
  fun h => absurd (h parse 1 pastMax) (by decide +kernel)

theorem wrong_flag_from_due_fails_repeat_flag : ¬ RepeatFlagIsOneStepPastMax readFlagFromDue :=
  fun h => absurd (h parse 1 dueOverflow) (by decide +kernel)

theorem wrong_whole_line_fails_title : ¬ TitleIsTheVisibleWords readWholeLineAsTitle := fun h =>
  absurd (h parse 1 three) (by decide +kernel)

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
  have := h parse 1 fencedThenTask (.act (storedAt fencedThenTask 4) today .done) (by decide +kernel)
  revert this
  decide +kernel

theorem wrong_raw_lines_edits_the_code_block :
    (searchesRawLines parse 1 fencedThenTask (.act (storedAt fencedThenTask 4) today .done)).file =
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

def locatesWith (loc : LocateFn) : Parts := { locate := loc }

def breaksCopies (parts : Parts) (held file : Bytes) (offset : Nat) : Prop :=
  let line := (entryAt held offset).line
  entryAt held offset ∈ entries held ∧ file ≠ held ∧
    (runWith parts parse 1 file (.act (storedAt held (entryAt held offset).offset) today
      .done)).verdict.isWritten = true ∧
    ¬ (copies (bodyOf held) line = 1 ∧ copies (bodyOf file) line = 1)

instance (parts : Parts) (held file : Bytes) (offset : Nat) :
    Decidable (breaksCopies parts held file offset) := by
  unfold breaksCopies
  infer_instance

theorem fails_copies (parts : Parts) (held file : Bytes) (offset : Nat)
    (wrong : breaksCopies parts held file offset) : ¬ NeverLandsOnAnotherCopy (runWith parts) := by
  intro h
  obtain ⟨clicked, changed, written, several⟩ := wrong
  obtain ⟨_, _, _, _, _, both⟩ := h parse 1 held file today .done _ clicked written
  exact several (both changed)

theorem wrong_nearest_lands_on_another_copy :
    ¬ NeverLandsOnAnotherCopy (runWith (locatesWith locateNearest)) :=
  fails_copies _ three oneGymLeft 21 (by decide +kernel)

theorem wrong_only_counts_now_lands_on_another_copy :
    ¬ NeverLandsOnAnotherCopy (runWith (locatesWith locateOnlyCountsNow)) :=
  fails_copies _ three oneGymLeft 21 (by decide +kernel)

theorem wrong_only_counts_before_lands_on_another_copy :
    ¬ NeverLandsOnAnotherCopy (runWith (locatesWith locateOnlyCountsBefore)) :=
  fails_copies _ three planTwice 0 (by decide +kernel)

theorem wrong_trusts_offset_lands_on_another_copy :
    ¬ NeverLandsOnAnotherCopy (runWith (locatesWith locateTrustsOffset)) :=
  fails_copies _ three threeGyms 21 (by decide +kernel)

theorem wrong_counts_task_lines_lands_on_the_former_code_line :
    ¬ NeverLandsOnAnotherCopy (runWith (locatesWith locateCountsTaskLines)) :=
  fails_copies _ taskThenFenced (b "```\n" ++ taskThenFenced) 0 (by decide +kernel)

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
    ∀ e ∈ entries file, ∀ new ∈ outcomes e today a,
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

def linksAndTags (marks : Marks) : Marks :=
  marks.filter (fun m => [MarkKind.link, .image, .autolink, .tag].contains m.1)

def partsLinksAndTagsOnly : Parts :=
  { sameMarks := fun reparsed wanted => linksAndTags reparsed == linksAndTags wanted
    sameTitle := fun _ _ => true }

def fileFails (w : RunFn) (parser : Parser) (file : Bytes) (q : Request) : Prop :=
  let r := w parser 1 file q
  let next := bodyOf r.file
  r.verdict.isWritten = true ∧
    (isUtf8 r.file = false ∨ (writtenOf r.verdict).after ≠ entriesOf parser 1 next ∨
      marksIn next (parser next) ≠ marksIn (bodyOf file) (parser (bodyOf file)))

instance (w : RunFn) (parser : Parser) (file : Bytes) (q : Request) :
    Decidable (fileFails w parser file q) := by
  unfold fileFails
  infer_instance

theorem writtenOf_eq {v : Verdict} (h : v.isWritten = true) : v = .written (writtenOf v) := by
  cases v <;> simp_all [Verdict.isWritten, writtenOf]

theorem fails_survives (w : RunFn) (parser : Parser) (file : Bytes) (q : Request)
    (wrong : fileFails w parser file q) : ¬ EverythingElseSurvives w := by
  intro h
  obtain ⟨_, _, _, utf8, after, marks, _⟩ := h parser 1 file q _ (writtenOf_eq wrong.1)
  rcases wrong.2 with bad | bad | bad
  · exact absurd utf8 (by rw [bad]; decide)
  · exact bad after
  · exact bad marks

theorem wrong_links_and_tags_only_creates_an_element :
    ¬ EverythingElseSurvives (runWith partsLinksAndTagsOnly) :=
  fails_survives _ parse brokenHtml (.act (storedAt brokenHtml 0) today .removeInvalid)
    (by decide +kernel)

theorem wrong_links_and_tags_only_changes_a_code_span :
    ¬ EverythingElseSurvives (runWith partsLinksAndTagsOnly) :=
  fails_survives _ parse codeClosed (.undo (writtenOf (deferred openCode).verdict).receipt)
    (by decide +kernel)

theorem wrong_links_and_tags_only_changes_a_math_span :
    ¬ EverythingElseSurvives (runWith partsLinksAndTagsOnly) :=
  fails_survives _ parse mathClosed (.undo (writtenOf (deferred openMath).verdict).receipt)
    (by decide +kernel)

def partsSkipBomCheck : Parts := { sameEncoding := fun _ next => isUtf8 next }

def partsSkipUtf8Check : Parts := { sameEncoding := fun text next => bomOf next == bomOf text }

def invalidReceipt : Receipt :=
  let file := b "ab [ ] x\n"
  ⟨file, 0, taskOf 1 file ⟨⟨3, 6⟩, .open_, [], []⟩, [⟨⟨1, 2⟩, [255]⟩]⟩

def makesBom : Result := runWith partsSkipBomCheck alwaysOneTask 1 almostBom (.undo bomReceipt)

theorem wrong_skips_bom_check_makes_a_bom :
    makesBom.file = bom ++ b "[ ] x\n" ∧ makesBom.verdict.isWritten = true := by
  decide +kernel

theorem wrong_skips_bom_check_fails_survives :
    ¬ EverythingElseSurvives (runWith partsSkipBomCheck) :=
  fails_survives _ alwaysOneTask almostBom (.undo bomReceipt) (by decide +kernel)

theorem wrong_skips_utf8_check_fails_survives :
    ¬ EverythingElseSurvives (runWith partsSkipUtf8Check) :=
  fails_survives _ alwaysOneTask (b "ab [ ] x\n") (.undo invalidReceipt) (by decide +kernel)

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

theorem wrong_skips_bom_check_fails_edit_exact : ¬ EditIsExact (runWith partsSkipBomCheck) := by
  intro h
  have := h alwaysOneTask 1 almostBom (.undo bomReceipt) (writtenOf makesBom.verdict)
    (by decide +kernel)
  revert this
  dsimp only
  decide +kernel

theorem wrong_whole_file_fails_pending :
    ¬ PendingActionsFollowTheirTask (runWith partsReportWholeFile) := by
  intro h
  have := h parse 1 three (.act (storedAt three 11) today .done)
    (writtenBy (runWith partsReportWholeFile) three (.act (storedAt three 11) today .done))
    (pendingOn (entryAt three 21)) (by decide +kernel)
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

def queuedFails (w : RunFn) (f : FollowFn) (parser : Parser) (file : Bytes) (q : Request)
    (i : Nat) : Prop :=
  let r := w parser 1 file q
  r.verdict.isWritten = true ∧
    ∃ y ∈ ((entriesOf parser 1 (bodyOf file)).zip (writtenOf r.verdict).after)[i]?,
      IsStoredTask file (entriesOf parser 1 (bodyOf file)) (storedAt file y.1.offset) y.1 ∧
        f parser 1 (storedAt file y.1.offset) r ≠
          some ⟨⟨r.file, linesOf (bodyOf r.file)⟩, y.2.offset, y.2.line⟩

instance (w : RunFn) (f : FollowFn) (parser : Parser) (file : Bytes) (q : Request) (i : Nat) :
    Decidable (queuedFails w f parser file q i) := by
  unfold queuedFails
  infer_instance

theorem fails_queued (w : RunFn) (f : FollowFn) (parser : Parser) (file : Bytes) (q : Request)
    (i : Nat) (wrong : queuedFails w f parser file q i) : ¬ QueuedWritesFollowTheirTask w f := by
  intro h
  obtain ⟨written, y, hy, stored, differs⟩ := wrong
  exact differs (((h parser 1 file q _).2 _ (writtenOf_eq written)).1 y
    (List.mem_of_getElem? hy) stored)

def followKeepsOffset : FollowFn := fun parse path s r =>
  (follow parse path s r).map (fun moved => { moved with offset := s.offset })

def followKeepsLine : FollowFn := fun parse path s r =>
  (follow parse path s r).map (fun moved => { moved with line := s.line })

def followNever : FollowFn := fun _ _ s _ => some s

def followOnlyUnchanged : FollowFn := fun parse path s r =>
  if r.base = s.seen.file then follow parse path s r else some s

def followAnyChange : FollowFn := fun _ _ s r =>
  match r.verdict with
  | .written w => (w.edit.remap s.offset).map (storedAt r.file)
  | _ => some s

def followCancels : FollowFn := fun _ _ s r => if r.verdict.isWritten then none else some s

def deferPlan : Request := .act (storedAt three 0) today .deferDay

theorem wrong_stale_offsets_fails_queued :
    ¬ QueuedWritesFollowTheirTask (runWith partsReportNothing) follow :=
  fails_queued _ _ parse three deferPlan 2 (by decide +kernel)

theorem wrong_keeps_offset_fails_queued : ¬ QueuedWritesFollowTheirTask run followKeepsOffset :=
  fails_queued _ _ parse three deferPlan 2 (by decide +kernel)

theorem wrong_keeps_line_fails_queued : ¬ QueuedWritesFollowTheirTask run followKeepsLine :=
  fails_queued _ _ parse three deferPlan 0 (by decide +kernel)

theorem wrong_never_follows_fails_queued : ¬ QueuedWritesFollowTheirTask run followNever :=
  fails_queued _ _ parse three deferPlan 1 (by decide +kernel)

theorem wrong_skips_bom_check_fails_queued :
    ¬ QueuedWritesFollowTheirTask (runWith partsSkipBomCheck) follow :=
  fails_queued _ _ alwaysOneTask almostBom (.undo bomReceipt) 0 (by decide +kernel)

def gymOnTop : Bytes := b "- [ ] Gym\n- [ ] Plan\n- [ ] Gym\n- [ ] Gym\n"

theorem wrong_follows_outside_change_fails_queued :
    ¬ QueuedWritesFollowTheirTask run followAnyChange := fun h =>
  absurd (((h parse 1 gymOnTop (.act (storedAt three 0) today .done) (storedAt three 21)).2 _
    (writtenOf_eq (by decide +kernel))).2 (by decide +kernel)) (by decide +kernel)

theorem wrong_follows_outside_change_edits_another_copy :
    (let first := act gymOnTop (storedAt three 0) .done;
      (followAnyChange parse 1 (storedAt three 21) first).map (fun s => (act first.file s .done).file) =
          some (b "- [ ] Gym\n- [x] Plan\n- [x] Gym\n- [ ] Gym\n") ∧
        follow parse 1 (storedAt three 21) first = none) := by
  decide +kernel

theorem wrong_only_unchanged_fails_queued :
    ¬ QueuedWritesFollowTheirTask run followOnlyUnchanged := fun h =>
  absurd (((h parse 1 gymOnTop (.act (storedAt three 0) today .done) (storedAt three 21)).2 _
    (writtenOf_eq (by decide +kernel))).2 (by decide +kernel)) (by decide +kernel)

theorem wrong_cancels_everything_fails_queued : ¬ QueuedWritesFollowTheirTask run followCancels :=
  fails_queued _ _ parse three deferPlan 1 (by decide +kernel)

def breaksClickedFrom (start : State) (next : StepFn) (file : Bytes) (events : List Event)
    (disk : Bytes) (told : List (Nat × Bool)) : Prop :=
  let s := sessionWith next parse 1 file start events
  let h := history parse 1 file start events
  StartsFrom parse 1 file start ∧ s.disk = disk ∧ s.told = told ∧
    ¬ (s.path = h.path ∧ s.disk = h.disk ∧ s.saves = h.saves ∧ s.told = h.told)

instance (start : State) (next : StepFn) (file : Bytes) (events : List Event) (disk : Bytes)
    (told : List (Nat × Bool)) : Decidable (breaksClickedFrom start next file events disk told) := by
  unfold breaksClickedFrom
  infer_instance

theorem fails_clicked_from (start : State) (next : StepFn) (file : Bytes) (events : List Event)
    (disk : Bytes) (told : List (Nat × Bool))
    (wrong : breaksClickedFrom start next file events disk told) :
    ¬ DoesExactlyWhatWasClicked (sessionWith next) := fun h =>
  wrong.2.2.2 (h parse 1 file start events wrong.1)

theorem fails_clicked (next : StepFn) (file : Bytes) (events : List Event) (disk : Bytes)
    (told : List (Nat × Bool)) (wrong : breaksClickedFrom (alone file) next file events disk told) :
    ¬ DoesExactlyWhatWasClicked (sessionWith next) :=
  fails_clicked_from _ _ _ _ _ _ wrong

def rowsShown (s : State) : List (Status × Option Date) := s.display.map (fun t => (t.status, t.sched))

def breaksShown (next : StepFn) (parser : Parser) (file : Bytes) (events : List Event)
    (rows : List (Status × Option Date)) : Prop :=
  let start := onlyNote parser 1 file today
  let shown := (sessionWith next parser 1 file start events).agenda
  let h := history parser 1 file start events
  StartsFrom parser 1 file start ∧ rowsShown shown = rows ∧ rows ≠ rowsShown (h.agenda parser) ∧
    ¬ SameAgenda shown (h.agenda parser)

instance (next : StepFn) (parser : Parser) (file : Bytes) (events : List Event)
    (rows : List (Status × Option Date)) : Decidable (breaksShown next parser file events rows) := by
  unfold breaksShown
  infer_instance

theorem fails_shown (next : StepFn) (parser : Parser) (file : Bytes) (events : List Event)
    (rows : List (Status × Option Date)) (wrong : breaksShown next parser file events rows) :
    ¬ ShowsTheFileAndWhatWaits (sessionWith next) := fun h =>
  wrong.2.2.2 (h parser 1 file _ events wrong.1)

def breaksShownElsewhere (next : StepFn) (events : List Event) (waiting : List Nat)
    (rows : List (Loc × Status × Option Date)) : Prop :=
  let shown := (sessionWith next parse 1 twoTasks (vault twoTasks) events).agenda
  let h := history parse 1 twoTasks (vault twoTasks) events
  StartsFrom parse 1 twoTasks (vault twoTasks) ∧ (otherPending shown).map (·.1) = waiting ∧
    otherRows shown = rows ∧ ¬ SameAgenda shown (h.agenda parse)

instance (next : StepFn) (events : List Event) (waiting : List Nat)
    (rows : List (Loc × Status × Option Date)) :
    Decidable (breaksShownElsewhere next events waiting rows) := by
  unfold breaksShownElsewhere
  infer_instance

theorem fails_shown_elsewhere (next : StepFn) (events : List Event) (waiting : List Nat)
    (rows : List (Loc × Status × Option Date))
    (wrong : breaksShownElsewhere next events waiting rows) :
    ¬ ShowsTheFileAndWhatWaits (sessionWith next) := fun h =>
  wrong.2.2.2 (h parse 1 twoTasks _ events wrong.1)

def keepWith (f : FollowFn) : KeepFn := fun parse path first r q =>
  match q.job with
  | .undo _ => some q
  | .act s today a =>
    if r.verdict.isWritten = false ∧ first.row = q.row then none
    else (f parse path s r).map (fun moved => { q with job := .act moved today a })

def follows (f : FollowFn) : StepFn := step { keep := keepWith f }

def rewrites (f : Date → Date) (g : Action → Action) (q : Queued) : Queued :=
  match q.job with
  | .undo _ => q
  | .act s today a => { q with job := .act s (f today) (g a) }

def keepThen (f : Queued → Queued) : KeepFn := fun parse path first r q =>
  (keep parse path first r q).map (fun kept => if r.verdict.isWritten then f kept else kept)

def waitingBecomeCancel : StepFn := step { keep := keepThen (rewrites (fun x => x) (fun _ => .cancel)) }

def waitingGetADayLater : StepFn := step { keep := keepThen (rewrites nextDay (fun a => a)) }

theorem wrong_waiting_become_cancel_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith waitingBecomeCancel) :=
  fails_clicked _ twoTasks deferBoth (b "- [ ] A @sched(2026-12-08)\n- [-] B\n") [(0, true), (1, true)]
    (by decide +kernel)

theorem wrong_waiting_get_a_day_later_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith waitingGetADayLater) :=
  fails_clicked _ twoTasks deferBoth
    (b "- [ ] A @sched(2026-12-08)\n- [ ] B @sched(2026-12-09)\n") [(0, true), (1, true)]
    (by decide +kernel)

def atTurn (f : Session → Session) : StepFn := fun parse s e =>
  match e with
  | .write => step {} parse (f s) .write
  | _ => step {} parse s e

def writesTheShownFile : StepFn := atTurn (fun s => { s with disk := s.held })

def usesTheDateOfTheWrite : StepFn :=
  atTurn (fun s => { s with queue := s.queue.map (rewrites (fun _ => s.agenda.today) (fun a => a)) })

theorem wrong_writes_the_shown_file_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith writesTheShownFile) :=
  fails_clicked _ twoTasks lineAppended (b "- [x] A\n- [ ] B\n") [(0, true)] (by decide +kernel)

theorem wrong_uses_the_date_of_the_write_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith usesTheDateOfTheWrite) :=
  fails_clicked _ twoTasks (dateChanges.take 5)
    (b "- [ ] A @sched(2026-12-21)\n- [ ] B @sched(2026-12-21)\n") [(0, true), (1, true)]
    (by decide +kernel)

def ignoresDateChanges : StepFn := fun parse s e =>
  match e with
  | .date _ => s
  | _ => step {} parse s e

theorem wrong_ignores_date_changes_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith ignoresDateChanges) :=
  fails_clicked _ twoTasks dateChanges
    (b "- [ ] A @sched(2026-12-09)\n- [ ] B @sched(2026-12-08)\n") [(0, true), (1, true), (2, true)]
    (by decide +kernel)

def cancelsAfterOutsideChange : KeepFn := fun parse path first r q =>
  match q.job with
  | .undo _ => some q
  | .act s _ _ => if r.base = s.seen.file then keep parse path first r q else none

theorem wrong_cancels_after_outside_change_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith (step { keep := cancelsAfterOutsideChange })) :=
  fails_clicked _ twoTasks headingOnTop (b "# T\n- [x] A\n- [ ] B\n") [(0, true), (1, false)]
    (by decide +kernel)

def neverWrites : StepFn := step { run := fun _ _ file _ => stopped file .unsafeEdit }

theorem wrong_never_writes_fails_clicked : ¬ DoesExactlyWhatWasClicked (sessionWith neverWrites) :=
  fails_clicked _ twoTasks deferBoth twoTasks [(0, false), (1, false)] (by decide +kernel)

def givesUpWithNoRows : StepFn :=
  step { giveUp := fun gone => gone.map (fun q => .resolve q.id .fail) ++ [.file 1 []] }

theorem wrong_gives_up_with_no_rows_fails_shown :
    ¬ ShowsTheFileAndWhatWaits (sessionWith givesUpWithNoRows) :=
  fails_shown _ parse twoTasks doneElsewhere [] (by decide +kernel)

theorem wrong_only_unchanged_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith (follows followOnlyUnchanged)) :=
  fails_clicked _ waterTwice deferBeforeDone
    (b "- [x] Water @sched(2026-12-07)\n- [ ] Water @sched(2026-12-10)\nnote\n")
    [(0, true), (1, true), (2, true)] (by decide +kernel)

theorem wrong_only_unchanged_edits_instead_of_cancelling :
    ¬ DoesExactlyWhatWasClicked (sessionWith (follows followOnlyUnchanged)) :=
  fails_clicked _ waterNext completedElsewhere
    (b "- [x] Water @sched(2026-12-08)\n- [x] Water @sched(2026-12-08)\n") [(0, true), (1, true)]
    (by decide +kernel)

def gymMovedUp : List Event := [.click 0 .done, .click 21 .done, .outside gymOnTop, .write, .write]

theorem wrong_follows_outside_change_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith (follows followAnyChange)) :=
  fails_clicked _ three gymMovedUp (b "- [ ] Gym\n- [x] Plan\n- [x] Gym\n- [ ] Gym\n")
    [(0, true), (1, true)] (by decide +kernel)

theorem wrong_cancels_everything_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith (follows followCancels)) :=
  fails_clicked _ twoTasks deferBoth (b "- [ ] A @sched(2026-12-08)\n- [ ] B\n")
    [(0, true), (1, false)] (by decide +kernel)

theorem wrong_keeps_line_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith (follows followKeepsLine)) :=
  fails_clicked _ payRent [.click 0 .deferDay, .click 0 .done, .write, .write]
    (b "- [ ] Pay rent @sched(2026-12-08)\n") [(0, true), (1, false)] (by decide +kernel)

def predictedReceipt (parse : Parser) (path : Nat) (s : Session) (id : Nat) : List Done :=
  s.queue.filterMap (fun q =>
    match q.job with
    | .act stored today a =>
      if q.id = id then
        (newFile (run parse path stored.seen.file (.act stored today a))).map
          (fun x => ⟨id, x.2, some stored⟩)
      else none
    | .undo _ => none)

def onUndo (f : Parser → Nat → Session → Session → Session) : StepFn := fun parse s e =>
  match e with
  | .undo id => f parse id s (step {} parse s e)
  | _ => step {} parse s e

def predictsTheReceipt : StepFn := onUndo (fun parse id s next =>
  { next with done := next.done ++ predictedReceipt parse 1 s id })

def keepsReceipts : StepFn := fun parse s e =>
  let next := step {} parse s e
  { next with done := next.done ++ s.done.filter (fun x => next.done.all (fun y => y.id != x.id)) }

def undoGoesFirst : StepFn := onUndo (fun _ _ s next =>
  { next with queue := next.queue.drop s.queue.length ++ s.queue })

theorem wrong_predicts_the_receipt_reopens_a_task_completed_elsewhere :
    ¬ DoesExactlyWhatWasClicked (sessionWith predictsTheReceipt) :=
  fails_clicked _ payRent undoOfNoWrite payRent [(0, false), (1, true)] (by decide +kernel)

theorem wrong_keeps_receipts_undoes_a_later_action :
    ¬ DoesExactlyWhatWasClicked (sessionWith keepsReceipts) :=
  fails_clicked _ payRent undoneThenDoneAgain payRent [(0, true), (1, true), (2, true), (3, true)]
    (by decide +kernel)

theorem wrong_undo_goes_first_undoes_nothing :
    ¬ DoesExactlyWhatWasClicked (sessionWith undoGoesFirst) :=
  fails_clicked _ payRent (deferUndoDone.take 5) (b "- [ ] Pay rent @sched(2026-12-08)\n")
    [(1, false), (0, true)] (by decide +kernel)

theorem wrong_undo_goes_first_undoes_too_early :
    ¬ DoesExactlyWhatWasClicked (sessionWith undoGoesFirst) :=
  fails_clicked _ payRent doneThenUndoDefer paid [(0, true), (2, true), (1, true)] (by decide +kernel)

def keepUnless (same : Queued → Queued → Bool) : KeepFn := fun parse path first r q =>
  match q.job with
  | .undo _ => some q
  | .act s today a =>
    if r.verdict.isWritten = false ∧ same first q then none
    else (follow parse path s r).map (fun moved => { q with job := .act moved today a })

def sameStored (first q : Queued) : Bool :=
  match first.job, q.job with
  | .act x _ _, .act y _ _ => x == y
  | _, _ => false

def dropsByStored : StepFn := step { keep := keepUnless sameStored }

def dropsByLine : StepFn := step { keep := keepUnless (fun first q => first.row.line == q.row.line) }

def dropsNothing : StepFn := step { keep := keepUnless (fun _ _ => false) }

def dropsEverything : StepFn := step { keep := keepUnless (fun _ _ => true) }

theorem wrong_drops_by_stored_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith dropsByStored) :=
  fails_clicked _ twoTasks failureAfterRefreshAndWrite (b "- [ ] A\n- [x] B\nnote\n")
    [(0, true), (1, false), (2, false)] (by decide +kernel)

theorem wrong_drops_by_line_fails_clicked : ¬ DoesExactlyWhatWasClicked (sessionWith dropsByLine) :=
  fails_clicked _ twoTasks failureAfterRefresh (b "- [ ] A\n- [ ] B\nnote\n")
    [(0, false), (1, false)] (by decide +kernel)

theorem wrong_drops_nothing_fails_clicked : ¬ DoesExactlyWhatWasClicked (sessionWith dropsNothing) :=
  fails_clicked _ twoTasks (failureSameRow ++ [.write]) (b "- [x] A\n- [x] B\n")
    [(0, false), (1, true), (2, true)] (by decide +kernel)

theorem wrong_drops_everything_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith dropsEverything) :=
  fails_clicked _ twoTasks failureSameRow twoTasks [(0, false), (1, false), (2, false)]
    (by decide +kernel)

theorem wrong_drops_nothing_after_an_undo_advances_twice :
    ¬ DoesExactlyWhatWasClicked (sessionWith dropsByStored) :=
  fails_clicked _ weekly undoFailsThenDone (b "- [ ] Pay rent @sched(2026-12-15) @every(1w)\n")
    [(0, true), (1, false), (2, true)] (by decide +kernel)

def undoKeepsTheOldRow : StepFn := onUndo (fun _ _ s next =>
  { next with queue := s.queue ++
      (next.queue.drop s.queue.length).map (fun q => { q with row := ⟨0, some 0⟩ }) })

theorem wrong_undo_keeps_the_old_row_advances_twice :
    ¬ DoesExactlyWhatWasClicked (sessionWith undoKeepsTheOldRow) :=
  fails_clicked _ weekly undoFailsOnTheRefreshedRow
    (b "# T\n- [ ] Pay rent @sched(2026-12-15) @every(1w)\n") [(0, true), (1, false), (2, true)]
    (by decide +kernel)

def silent : StepFn := step { giveUp := fun _ => [] }

def givesUpAsDone : StepFn :=
  step { giveUp := fun gone => gone.map (fun q => .resolve q.id (.ok 1 [] ⟨0, 0, 0⟩)) }

theorem wrong_silent_fails_clicked : ¬ DoesExactlyWhatWasClicked (sessionWith silent) :=
  fails_clicked _ twoTasks doneElsewhere (b "- [ ] A @sched(2026-12-08)\n- [x] B\n") [(0, true)]
    (by decide +kernel)

theorem wrong_silent_shows_the_dropped_action_for_ever :
    ¬ ShowsTheFileAndWhatWaits (sessionWith silent) :=
  fails_shown _ parse weekly undoFailsThenDone [(.open_, some (d 2026 12 15))] (by decide +kernel)

theorem wrong_gives_up_as_done_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith givesUpAsDone) :=
  fails_clicked _ twoTasks doneElsewhere (b "- [ ] A @sched(2026-12-08)\n- [x] B\n")
    [(0, true), (1, true)] (by decide +kernel)

def undoRevertsTheRowAtOnce : StepFn := onUndo (fun _ id _ next =>
  { next with agenda :=
      { next.agenda with pending := next.agenda.pending.filter (fun p => p.id != id) } })

theorem wrong_undo_reverts_the_row_at_once_fails_shown :
    ¬ ShowsTheFileAndWhatWaits (sessionWith undoRevertsTheRowAtOnce) :=
  fails_shown _ parse payRent (undoOfNoWrite.take 2) [(.open_, none)] (by decide +kernel)

def showsInvalidFiles : StepFn := fun parse s e =>
  match e, s.path with
  | .noticed, some path =>
    { step {} parse s e with
      agenda := specStep s.agenda (.file path ((entriesOf parse path (bodyOf s.disk)).map (·.task))) }
  | _, _ => step {} parse s e

theorem wrong_shows_invalid_files_fails_shown :
    ¬ ShowsTheFileAndWhatWaits (sessionWith showsInvalidFiles) :=
  fails_shown _ parse twoTasks (invalidForAWhile.take 4) [(.open_, none), (.open_, none)]
    (by decide +kernel)

def forgetsFailedUndos (f : Done → Option Done) : StepFn := fun parse s e =>
  let next := step {} parse s e
  let job := (s.queue.head?).map (·.job)
  if e matches .write | .writeError then
    { next with done := next.done.filterMap (fun x => if job = some (.undo x.id) then f x else some x) }
  else next

def neverTriesAnUndoAgain : StepFn := forgetsFailedUndos (fun _ => none)

def forgetsTheRowAfterAFailedUndo : StepFn := forgetsFailedUndos (fun x => some { x with stored := none })

def undoesWhileOneIsQueued : StepFn := fun parse s e =>
  match e with
  | .undo id =>
    let others := s.queue.filter (fun q => q.job != .undo id)
    let next := step {} parse { s with queue := others } e
    { next with queue := s.queue ++ next.queue.drop others.length }
  | _ => step {} parse s e

theorem wrong_never_tries_an_undo_again_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith neverTriesAnUndoAgain) :=
  fails_clicked _ payRent undoTriedAgain paid [(0, true), (1, false)] (by decide +kernel)

theorem wrong_undoes_while_one_is_queued_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith undoesWhileOneIsQueued) :=
  fails_clicked _ payRent (undoTriedAgain.take 5 ++ [.write]) payRent
    [(0, true), (1, false), (2, true)] (by decide +kernel)

theorem wrong_undoes_again_after_success_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith keepsReceipts) :=
  fails_clicked _ payRent (undoTriedAgain ++ [.write]) payRent
    [(0, true), (1, false), (2, true), (3, false)] (by decide +kernel)

theorem wrong_forgets_the_row_after_a_failed_undo_advances_twice :
    ¬ DoesExactlyWhatWasClicked (sessionWith forgetsTheRowAfterAFailedUndo) :=
  fails_clicked _ weekly (undoFailsTwiceThenDone.take 8)
    (b "- [ ] Pay rent @sched(2026-12-15) @every(1w)\n")
    [(0, true), (1, false), (2, false), (3, true)] (by decide +kernel)

def attempts (f : Session → Queued → Option Result → Option Result) : StepFn := fun parse s e =>
  match e, s.path, s.queue with
  | .write, some path, q :: rest =>
    finish {} parse path s q rest s.disk (f s q ((s.request q.job).map (run parse path s.disk)))
  | .writeError, some path, q :: rest =>
    finish {} parse path s q rest s.disk
      (f s q ((s.request q.job).map (fun _ => stopped s.disk .unsafeEdit)))
  | _, _, _ => step {} parse s e

def dropsForAnUndoOfNoWrite : StepFn :=
  attempts (fun s _ r => some (r.getD (stopped s.disk .notFound)))

def dropsNothingWhenUndoFindsNothing : StepFn := attempts (fun _ q r =>
  match q.job with
  | .undo _ => r.filter (fun x => x.verdict != .aborted .notFound)
  | .act _ _ _ => r)

theorem wrong_drops_for_an_undo_of_no_write_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith dropsForAnUndoOfNoWrite) :=
  fails_clicked _ payRent undoOfNoWriteOnTheRefreshedRow (b "- [ ] Pay rent\nnote\n")
    [(0, false), (1, false), (2, false)] (by decide +kernel)

theorem wrong_drops_nothing_when_undo_finds_nothing_advances_twice :
    ¬ DoesExactlyWhatWasClicked (sessionWith dropsNothingWhenUndoFindsNothing) :=
  fails_clicked _ weekly undoFindsNothing
    (b "# A\n- [ ] Pay rent @sched(2026-12-15) @every(1w)\n# B\n")
    [(0, true), (1, false), (2, true)] (by decide +kernel)

def onAgenda (f : Option Nat → Event → State → State) : StepFn := fun parse s e =>
  let next := step {} parse s e
  { next with agenda := f next.path e next.agenda }

def wipesOtherNotes : StepFn := onAgenda (fun path _ st =>
  { st with
    disk := st.disk.filter (fun t => some t.loc.path == path)
    pending := st.pending.filter (fun p => some p.loc.path == path) })

def noticedClearsEveryPending : StepFn := onAgenda (fun _ e st =>
  if e matches .noticed then { st with pending := [] } else st)

def givesUpOnAnotherNote : StepFn :=
  step { giveUp := fun gone => gone.map (fun q => .resolve q.id .fail) ++ [.file 2 []] }

def failureDropsTheFirstPending : StepFn := onAgenda (fun _ e st =>
  if e matches .writeError then { st with pending := st.pending.drop 1 } else st)

def undoTakesAnyId : StepFn := onAgenda (fun _ e st =>
  match e with
  | .undo id => { st with pending := st.pending.filter (fun p => p.id != id) }
  | _ => st)

def dateChangesWhatWaits : StepFn := onAgenda (fun _ e st =>
  match e with
  | .date today => { st with pending := st.pending.map (fun p => { p with today := today }) }
  | _ => st)

def writeForgetsOtherTickets : StepFn := onAgenda (fun path e st =>
  if e matches .write then { st with tickets := st.tickets.filter (fun t => some t.2 == path) } else st)

def ignoresElsewhere : StepFn := fun parse s e =>
  if e matches .elsewhere _ then s else step {} parse s e

def countsItsOwnIds : StepFn := fun parse s e =>
  let last := (s.told.map (·.1) ++ s.queue.map (·.id)).max?
  if e matches .click _ _ then
    step {} parse
      { s with agenda := { s.agenda with nextId := (last.map (· + 1)).getD s.agenda.nextId } } e
  else step {} parse s e

def elsewhereRefreshesThisNote : StepFn := fun parse s e =>
  if e matches .elsewhere _ then { step {} parse s e with refreshes := s.refreshes + 1 }
  else step {} parse s e

def shownInVault (second : Status) (rentOn : Date) : List (Loc × Status × Option Date) :=
  [(⟨2, 0⟩, .open_, some (d 2026 12 6)), (⟨2, 31⟩, second, some (d 2026 12 7)),
    (⟨0, 8⟩, .open_, some rentOn), (⟨0, 73⟩, .done, none)]

theorem wrong_wipes_other_notes_fails_shown :
    ¬ ShowsTheFileAndWhatWaits (sessionWith wipesOtherNotes) :=
  fails_shown_elsewhere _ [.click 0 .done] [] [] (by decide +kernel)

theorem wrong_noticed_clears_every_pending_fails_shown :
    ¬ ShowsTheFileAndWhatWaits (sessionWith noticedClearsEveryPending) :=
  fails_shown_elsewhere _ [.noticed] [] (shownInVault .open_ (d 2026 12 1)) (by decide +kernel)

theorem wrong_gives_up_on_another_note_fails_shown :
    ¬ ShowsTheFileAndWhatWaits (sessionWith givesUpOnAnotherNote) :=
  fails_shown_elsewhere _ doneElsewhere [6] ((shownInVault .open_ (d 2026 12 8)).drop 2)
    (by decide +kernel)

theorem wrong_failure_drops_the_first_pending_fails_shown :
    ¬ ShowsTheFileAndWhatWaits (sessionWith failureDropsTheFirstPending) :=
  fails_shown_elsewhere _ [.click 0 .done, .writeError] [6] (shownInVault .open_ (d 2026 12 8))
    (by decide +kernel)

theorem wrong_undo_takes_any_id_fails_shown :
    ¬ ShowsTheFileAndWhatWaits (sessionWith undoTakesAnyId) :=
  fails_shown_elsewhere _ [.undo 5] [6] (shownInVault .open_ (d 2026 12 8)) (by decide +kernel)

theorem wrong_date_changes_what_waits_fails_shown :
    ¬ ShowsTheFileAndWhatWaits (sessionWith dateChangesWhatWaits) :=
  fails_shown_elsewhere _ [.date (d 2026 12 20)] [5, 6] (shownInVault .done (d 2026 12 21))
    (by decide +kernel)

theorem wrong_write_forgets_other_tickets_fails_shown :
    ¬ ShowsTheFileAndWhatWaits (sessionWith writeForgetsOtherTickets) :=
  fails_shown_elsewhere _ [.click 0 .done, .write] [5, 6] (shownInVault .done (d 2026 12 8))
    (by decide +kernel)

theorem wrong_ignores_elsewhere_fails_shown :
    ¬ ShowsTheFileAndWhatWaits (sessionWith ignoresElsewhere) :=
  fails_shown_elsewhere _ [.elsewhere (.act ⟨2, 0⟩ .cancel)] [5, 6] (shownInVault .done (d 2026 12 8))
    (by decide +kernel)

theorem wrong_counts_its_own_ids_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith countsItsOwnIds) :=
  fails_clicked_from (vault twoTasks) _ twoTasks (clicksElsewhere.take 3 ++ [.write, .write])
    (b "- [x] A\n- [x] B\n") [(7, true), (8, true)] (by decide +kernel)

theorem wrong_elsewhere_refreshes_this_note_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith elsewhereRefreshesThisNote) :=
  fails_clicked_from (vault weekly) _ weekly
    [.click 0 .done, .elsewhere (.file 2 []), .click 0 .done, .writeError, .write]
    (b "- [ ] Pay rent @sched(2026-12-08) @every(1w)\n") [(7, false), (8, true)] (by decide +kernel)

def insteadOf (f : Event → Event) : StepFn := fun parse s e => step {} parse s (f e)

def failedReadRefreshes : StepFn := insteadOf (fun e => if e matches .readError then .writeError else e)

def failedReadIsADeletion : StepFn := insteadOf (fun e => if e matches .readError then .deleted none else e)

def readErrorWith (f : Parser → Nat → Session → Queued → List Queued → Session) : StepFn :=
  fun parse s e =>
    match e, s.path, s.queue with
    | .readError, some path, q :: rest => f parse path s q rest
    | _, _, _ => step {} parse s e

def failedReadDropsNothing : StepFn := readErrorWith (fun parse path s q rest =>
  { finish {} parse path s q rest s.held none with disk := s.disk })

def failedReadIsForgotten : StepFn := readErrorWith (fun _ _ s _ rest => { s with queue := rest })

def failedReadWritesTheShownFile : StepFn := readErrorWith (fun parse path s q rest =>
  finish {} parse path s q rest s.held ((s.request q.job).map (run parse path s.held)))

def failedReadClearsTheRows : StepFn := onAgenda (fun path e st =>
  match e, path with
  | .readError, some own => specStep st (.file own [])
  | _, _ => st)

theorem wrong_failed_read_refreshes_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith failedReadRefreshes) :=
  fails_clicked _ twoTasks failedReadThenClick (aDone ++ b "note\n")
    [(0, false), (1, false), (2, true)] (by decide +kernel)

theorem wrong_failed_read_refreshes_fails_shown :
    ¬ ShowsTheFileAndWhatWaits (sessionWith failedReadRefreshes) :=
  fails_shown _ parse twoTasks (failedReadThenClick.take 4) [(.open_, none), (.open_, none)]
    (by decide +kernel)

theorem wrong_failed_read_drops_nothing_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith failedReadDropsNothing) :=
  fails_clicked _ twoTasks (failedRead ++ [.write]) (b "- [x] A\n- [x] B\n")
    [(0, false), (1, true), (2, true)] (by decide +kernel)

theorem wrong_failed_read_is_a_deletion_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith failedReadIsADeletion) :=
  fails_clicked _ twoTasks failedRead twoTasks [(0, false), (1, false), (2, false)] (by decide +kernel)

theorem wrong_failed_read_is_forgotten_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith failedReadIsForgotten) :=
  fails_clicked _ twoTasks [.click 0 .done, .readError] twoTasks [] (by decide +kernel)

theorem wrong_failed_read_writes_the_shown_file_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith failedReadWritesTheShownFile) :=
  fails_clicked _ twoTasks [.click 0 .done, .outside (twoTasks ++ b "note\n"), .readError] aDone
    [(0, true)] (by decide +kernel)

theorem wrong_failed_read_clears_the_rows_fails_shown :
    ¬ ShowsTheFileAndWhatWaits (sessionWith failedReadClearsTheRows) :=
  fails_shown _ parse twoTasks (failedRead.take 4) [] (by decide +kernel)

def onDeleted (f : Session → Session → Session) : StepFn := fun parse s e =>
  match e, s.path with
  | .deleted _, some _ => f s (step {} parse s e)
  | _, _ => step {} parse s e

def deletionFailsOnlyTheFirst : StepFn := onDeleted (fun s next =>
  { next with told := next.told.take (s.told.length + 1) })

def deletionReportsTwice : StepFn := onDeleted (fun s next =>
  { next with told := next.told ++ next.told.drop s.told.length })

def deletionLeavesTheQueue : StepFn := onDeleted (fun s next =>
  { next with path := s.path, queue := s.queue, told := s.told })

def deletionKeepsTheRows : StepFn := onDeleted (fun s next =>
  { next with agenda := { next.agenda with disk := s.agenda.disk } })

def deletionFailsOtherNotes : StepFn := onDeleted (fun _ next =>
  { next with agenda := { next.agenda with pending := [] } })

def deletionKeepsThePath : StepFn := onDeleted (fun s next => { next with path := s.path })

def noUndoAfterADeletion : StepFn := fun parse s e =>
  match e, s.path with
  | .undo _, none => s
  | _, _ => step {} parse s e

theorem wrong_deletion_fails_only_the_first_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith deletionFailsOnlyTheFirst) :=
  fails_clicked _ twoTasks (deletedWithAQueue.take 5) aDone [(0, true), (1, false)] (by decide +kernel)

theorem wrong_deletion_reports_twice_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith deletionReportsTwice) :=
  fails_clicked _ twoTasks [.click 0 .done, .deleted] twoTasks [(0, false), (0, false)]
    (by decide +kernel)

theorem wrong_deletion_leaves_the_queue_writes_a_new_file :
    ¬ DoesExactlyWhatWasClicked (sessionWith deletionLeavesTheQueue) :=
  fails_clicked _ twoTasks [.click 0 .done, .deleted, .outside (twoTasks ++ b "new\n"), .write]
    (aDone ++ b "new\n") [(0, true)] (by decide +kernel)

theorem wrong_deletion_keeps_the_path_undoes_in_a_new_file :
    ¬ DoesExactlyWhatWasClicked (sessionWith deletionKeepsThePath) :=
  fails_clicked _ twoTasks [.click 0 .done, .write, .deleted, .outside aDone, .undo 0, .write] twoTasks
    [(0, true), (1, true)] (by decide +kernel)

theorem wrong_no_undo_after_a_deletion_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith noUndoAfterADeletion) :=
  fails_clicked _ twoTasks [.click 0 .done, .write, .deleted, .undo 0] aDone [(0, true)]
    (by decide +kernel)

theorem wrong_deletion_keeps_the_rows_fails_shown :
    ¬ ShowsTheFileAndWhatWaits (sessionWith deletionKeepsTheRows) :=
  fails_shown _ parse twoTasks [.click 0 .done, .deleted] [(.open_, none), (.open_, none)]
    (by decide +kernel)

theorem wrong_deletion_fails_other_notes_fails_shown :
    ¬ ShowsTheFileAndWhatWaits (sessionWith deletionFailsOtherNotes) :=
  fails_shown_elsewhere _ [.click 0 .done, .deleted] [] (shownInVault .open_ (d 2026 12 1))
    (by decide +kernel)

def onRenamed (f : Parser → Nat → Nat → Session → Session → Session) : StepFn := fun parse s e =>
  match e, s.path with
  | .renamed to _, some path => f parse path to s (step {} parse s e)
  | _, _ => step {} parse s e

def renameLosesTheQueue : StepFn := onRenamed (fun _ _ _ _ next => { next with queue := [] })

def renameFailsTheQueue : StepFn := onRenamed (fun _ _ _ s next =>
  { next with queue := [], told := s.told ++ s.queue.map (fun q => (q.id, false)) })

def renameForgetsUndo : StepFn := onRenamed (fun _ _ _ _ next => { next with done := [] })

def renameIsNoRefresh : StepFn := onRenamed (fun _ _ _ s next => { next with refreshes := s.refreshes })

def renameKeepsTheOldRows : StepFn := onRenamed (fun parse _ to s next =>
  { next with agenda := specStep s.agenda (.file to (tasksOf parse to s.held)) })

def renameShowsTheUnreadFile : StepFn := onRenamed (fun parse _ to s next =>
  { next with agenda := specStep next.agenda (.file to (tasksOf parse to s.disk)) })

def renameFailsNothing : StepFn := fun parse s e =>
  match e, s.path with
  | .renamed to left, some path =>
    { step {} parse s e with
      agenda := reload (reload s.agenda path (left.toList.flatMap (tasksOf parse path))) to
        (tasksOf parse to s.held) }
  | _, _ => step {} parse s e

def renameFailsOnlyItsOwn : StepFn := fun parse s e =>
  match e, s.path with
  | .renamed to left, some path =>
    { step {} parse s e with
      agenda := reload (reload (failAll s.agenda path) path
        (left.toList.flatMap (tasksOf parse path))) to (tasksOf parse to s.held) }
  | _, _ => step {} parse s e

def renameTellsTheUser : StepFn := onRenamed (fun _ _ _ s next =>
  { next with told := s.told ++ s.queue.map (fun q => (q.id, false)) })

def deletionFailsNothing : StepFn := fun parse s e =>
  match e, s.path with
  | .deleted left, some path =>
    { step {} parse s e with
      agenda := reload s.agenda path (left.toList.flatMap (tasksOf parse path)) }
  | _, _ => step {} parse s e

def renameShowsNothing : StepFn := onRenamed (fun _ path _ s next =>
  { next with agenda := specStep s.agenda (.file path []) })

def renameKeepsTheReplacedRows : StepFn := onRenamed (fun parse path to s next =>
  { next with agenda :=
      { next.agenda with
        disk := s.agenda.disk.filter (fun t => t.loc.path != path) ++ tasksOf parse to s.held } })

def renameKeepsTheReplacedPending : StepFn := onRenamed (fun _ path _ s next =>
  { next with agenda :=
      { next.agenda with pending := s.agenda.pending.filter (fun p => p.loc.path != path) } })

def renameClearsOtherPending : StepFn := onRenamed (fun _ _ _ _ next =>
  { next with agenda := { next.agenda with pending := [] } })

def clickedAt (s : Session) : Option Nat :=
  (s.queue.head?).bind (fun q => s.agenda.tickets.lookup q.id)

def writesToTheOldPath : StepFn := fun parse s e =>
  let next := step {} parse s e
  match clickedAt s with
  | some old =>
    if next.saves.length = s.saves.length ∨ some old = s.path then next
    else { next with disk := s.disk, saves := s.saves ++ [(old, next.disk)] }
  | none => next

def reportsUnderTheOldTicket : StepFn := step { ticketFor := fun _ q => q.id }

def alwaysTakesATicket : StepFn := step { ticketFor := fun st _ => st.nextId }

def tellsTheUserTheTicket : StepFn := fun parse s e =>
  let next := step {} parse s e
  match s.queue, e with
  | q :: _, .write =>
    { next with told := next.told.map (fun x =>
        if x.1 = q.id then (ticketFor s.agenda q, x.2) else x) }
  | _, _ => next

def forgetsTheTicketItTook : StepFn := fun parse s e =>
  let next := step {} parse s e
  if e matches .write then { next with agenda := { next.agenda with nextId := s.agenda.nextId } }
  else next

def ignoresTicketsTakenElsewhere : StepFn := fun parse s e =>
  if e matches .countedElsewhere then s else step {} parse s e

def reportsAsAnOutsideChange : StepFn := fun parse s e =>
  let next := step {} parse s e
  match s.path with
  | some path =>
    if next.saves.length = s.saves.length ∨ clickedAt s = s.path then next
    else { next with agenda := specStep next.agenda (.file path (tasksOf parse path next.disk)) }
  | none => next

theorem wrong_rename_loses_the_queue_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith renameLosesTheQueue) :=
  fails_clicked _ twoTasks renamedThenWritten twoTasks [] (by decide +kernel)

theorem wrong_rename_fails_the_queue_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith renameFailsTheQueue) :=
  fails_clicked _ twoTasks renamedThenWritten twoTasks [(0, false)] (by decide +kernel)

theorem wrong_rename_forgets_undo_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith renameForgetsUndo) :=
  fails_clicked _ twoTasks renamedBeforeItsUndo aDone [(0, true)] (by decide +kernel)

theorem wrong_rename_is_no_refresh_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith renameIsNoRefresh) :=
  fails_clicked _ twoTasks failedAfterRename twoTasks [(0, false), (1, false)] (by decide +kernel)

theorem wrong_writes_to_the_old_path_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith writesToTheOldPath) :=
  fails_clicked _ twoTasks renamedThenWritten twoTasks [(0, true)] (by decide +kernel)

theorem wrong_tells_the_user_the_ticket_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith tellsTheUserTheTicket) :=
  fails_clicked _ twoTasks renamedThenWritten aDone [(1, true)] (by decide +kernel)

theorem wrong_forgets_the_ticket_it_took_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith forgetsTheTicketItTook) :=
  fails_clicked _ twoTasks (renamedThenWritten ++ [.click 8 .done, .write]) (b "- [x] A\n- [x] B\n")
    [(0, true), (1, true)] (by decide +kernel)

theorem wrong_ignores_tickets_taken_elsewhere_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith ignoresTicketsTakenElsewhere) :=
  fails_clicked _ twoTasks [.countedElsewhere, .click 0 .done, .write] aDone [(0, true)]
    (by decide +kernel)

theorem wrong_reports_under_the_old_ticket_fails_shown :
    ¬ ShowsTheFileAndWhatWaits (sessionWith reportsUnderTheOldTicket) :=
  fails_shown _ parse twoTasks renamedThenWritten [(.open_, none), (.open_, none)] (by decide +kernel)

theorem wrong_always_takes_a_ticket_fails_shown :
    ¬ ShowsTheFileAndWhatWaits (sessionWith alwaysTakesATicket) :=
  fails_shown _ parse weekly [.click 0 .done, .write] [(.open_, some (d 2026 12 15))] (by decide +kernel)

theorem wrong_reports_as_an_outside_change_fails_shown :
    ¬ ShowsTheFileAndWhatWaits (sessionWith reportsAsAnOutsideChange) :=
  fails_shown _ parse twoTasks (clickAfterRename.take 4) [(.done, none), (.open_, none)]
    (by decide +kernel)

theorem wrong_rename_keeps_the_old_rows_fails_shown :
    ¬ ShowsTheFileAndWhatWaits (sessionWith renameKeepsTheOldRows) :=
  fails_shown _ parse twoTasks (renamedThenWritten.take 2)
    [(.done, none), (.open_, none), (.open_, none), (.open_, none)] (by decide +kernel)

theorem wrong_rename_shows_the_unread_file_fails_shown :
    ¬ ShowsTheFileAndWhatWaits (sessionWith renameShowsTheUnreadFile) :=
  fails_shown _ parse twoTasks [.outside aDone, .renamed 4] [(.done, none), (.open_, none)]
    (by decide +kernel)

theorem wrong_rename_fails_nothing_changes_an_identical_new_file :
    ¬ ShowsTheFileAndWhatWaits (sessionWith renameFailsNothing) :=
  fails_shown _ parse twoTasks (identicalFileLeft.take 2)
    [(.done, none), (.open_, none), (.open_, none), (.open_, none)] (by decide +kernel)

theorem wrong_rename_fails_only_its_own_changes_the_moved_note :
    ¬ ShowsTheFileAndWhatWaits (sessionWith renameFailsOnlyItsOwn) := fun h =>
  absurd (h parse 1 twoTasks twins [.renamed 2] (by decide +kernel)) (by decide +kernel)

theorem wrong_deletion_fails_nothing_changes_an_identical_new_file :
    ¬ ShowsTheFileAndWhatWaits (sessionWith deletionFailsNothing) :=
  fails_shown _ parse twoTasks [.click 0 .done, .deleted (some twoTasks)]
    [(.done, none), (.open_, none)] (by decide +kernel)

theorem wrong_rename_tells_the_user_fails_clicked :
    ¬ DoesExactlyWhatWasClicked (sessionWith renameTellsTheUser) :=
  fails_clicked _ twoTasks renamedThenWritten aDone [(0, false), (0, true)] (by decide +kernel)

theorem wrong_rename_shows_nothing_fails_shown :
    ¬ ShowsTheFileAndWhatWaits (sessionWith renameShowsNothing) :=
  fails_shown _ parse twoTasks (renamedThenWritten.take 2) [] (by decide +kernel)

theorem wrong_rename_keeps_the_replaced_rows_fails_shown :
    ¬ ShowsTheFileAndWhatWaits (sessionWith renameKeepsTheReplacedRows) :=
  fails_shown_elsewhere _ [.renamed 2] [6] (shownInVault .open_ (d 2026 12 8) ++
    [(⟨2, 0⟩, .open_, none), (⟨2, 8⟩, .open_, none)]) (by decide +kernel)

theorem wrong_rename_keeps_the_replaced_pending_fails_shown :
    ¬ ShowsTheFileAndWhatWaits (sessionWith renameKeepsTheReplacedPending) :=
  fails_shown_elsewhere _ [.renamed 2] [5, 6] ((shownInVault .open_ (d 2026 12 8)).drop 2 ++
    [(⟨2, 0⟩, .open_, none), (⟨2, 8⟩, .open_, none)]) (by decide +kernel)

theorem wrong_rename_clears_other_pending_fails_shown :
    ¬ ShowsTheFileAndWhatWaits (sessionWith renameClearsOtherPending) :=
  fails_shown_elsewhere _ [.renamed 4] [] (shownInVault .open_ (d 2026 12 1) ++
    [(⟨4, 0⟩, .open_, none), (⟨4, 8⟩, .open_, none)]) (by decide +kernel)

def partsRename : Parts := { sameTitle := fun _ _ => true }

def hidesALetter : Parser := fun text =>
  if text.contains 36 then
    { parse text with tasks := (parse text).tasks.map (fun r =>
      if r.tokens.isEmpty then r
      else { r with priorities := [(⟨r.checkbox.stop + 1, r.checkbox.stop + 2⟩, .low)] }) }
  else parse text

def undoRenames : List Event :=
  [.click 0 .deferDay, .write, .outside (b "- [ ] Pay rent @sched(2026-12-08)\n$\n"), .noticed, .undo 0,
    .click 0 .done, .write]

theorem wrong_rename_hides_an_action_that_still_runs :
    ¬ ShowsTheFileAndWhatWaits (sessionWith (step { run := runWith partsRename })) :=
  fails_shown _ hidesALetter payRent undoRenames [(.open_, none)] (by decide +kernel)

theorem wrong_rename_then_completes_the_open_row :
    (sessionWith (step { run := runWith partsRename }) hidesALetter 1 payRent
      (onlyNote hidesALetter 1 payRent today) (undoRenames ++ [.write])).disk = b "- [x] Pay rent\n$\n" := by
  decide +kernel

def feedIgnoresOutsideChange : FeedFn := fun parse path _ id r => feed parse path r.base id r

def feedAlwaysExternal : FeedFn := fun parse path _ _ r =>
  [.file path (tasksOf parse path r.file)]

def feedHidesInvalidFile : FeedFn := fun parse path held id r =>
  feed parse path (if isUtf8 r.base then held else r.base) id r

def feedSilentOnInvalidFile : FeedFn := fun parse path held id r =>
  if isUtf8 r.base then feed parse path held id r else []

def feedSuccessOnInvalidFile : FeedFn := fun parse path held id r =>
  if isUtf8 r.base then feed parse path held id r else [.resolve id (.ok path [] ⟨0, 0, 0⟩)]

def feedFailsNextAction : FeedFn := fun parse path held id r =>
  feed parse path held id r ++ (if held = r.base then [] else [.resolve (id + 1) .fail])

def feedListsTasksTwice : FeedFn := fun parse path held id r =>
  (if held = r.base then [] else
    [.file path (tasksOf parse path r.base ++ tasksOf parse path r.base)]) ++ feed parse path held id r

def payHeld : Bytes := b "- [ ] Pay\n- [ ] Run\n"

def payOnDisk : Bytes := b "- [ ] Pay\n- [ ] Pay @due(2027-01-01)\n- [ ] Run\n"

theorem wrong_ignores_outside_change_fails_agenda :
    ¬ AgendaFollowsTheFile run feedIgnoresOutsideChange := by
  intro h
  have := (h parse 1 payHeld payOnDisk (.act (storedAt payHeld 10) today .done) 0
    (agendaState payHeld [pendingOn (entryAt payHeld 0)]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).2.2.2.2.1
  revert this
  decide +kernel

def statusesAfter (f : FeedFn) : List Status :=
  ((f parse 1 payHeld 0 (act payOnDisk (storedAt payHeld 10) .done)).foldl specStep
    (agendaState payHeld [pendingOn (entryAt payHeld 0)])).display.map (·.status)

theorem wrong_ignores_outside_change_keeps_a_stale_action :
    statusesAfter feedIgnoresOutsideChange = [.done, .done, .open_, .done] ∧
      statusesAfter feed = [.done, .open_, .open_, .done] := by
  decide +kernel

theorem wrong_always_external_fails_agenda : ¬ AgendaFollowsTheFile run feedAlwaysExternal := by
  intro h
  have := (h parse 1 three three (.act (storedAt three 0) today .deferDay) 0
    (stateOf .deferDay three) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).2.2.2.2.2 rfl
  revert this
  decide +kernel

def invalidDone : Request := .act (storedAt twoTasks 0) today .done

theorem wrong_hides_invalid_file_fails_agenda :
    ¬ AgendaFollowsTheFile run feedHidesInvalidFile := by
  intro h
  have := (h parse 1 twoTasks twoTasksNotUtf8 invalidDone 0 (stateOf .done twoTasks)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).2.2.2.2.1
  revert this
  decide +kernel

theorem wrong_hides_invalid_file_still_shows_b_as_done :
    ((feedHidesInvalidFile parse 1 twoTasks 0 (run parse 1 twoTasksNotUtf8 invalidDone)).foldl specStep
      (stateOf .done twoTasks)).display.map (·.status) = [.open_, .done, .done] := by
  decide +kernel

theorem wrong_silent_on_invalid_file_fails_agenda :
    ¬ AgendaFollowsTheFile run feedSilentOnInvalidFile := by
  intro h
  have := (h parse 1 twoTasks twoTasksNotUtf8 invalidDone 0 (stateOf .done twoTasks)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).2.2.2.2.1
  revert this
  decide +kernel

theorem wrong_silent_on_invalid_file_fails_reported :
    ¬ EveryResultIsReportedOnce run feedSilentOnInvalidFile := fun h =>
  absurd (h parse 1 twoTasks twoTasksNotUtf8 invalidDone 0).1 (by decide +kernel)

theorem wrong_success_on_invalid_file_fails_reported :
    ¬ EveryResultIsReportedOnce run feedSuccessOnInvalidFile := fun h =>
  absurd (h parse 1 twoTasks twoTasksNotUtf8 invalidDone 0).1 (by decide +kernel)

theorem wrong_fails_next_action_drops_another_notes_action :
    ¬ AgendaFollowsTheFile run feedFailsNextAction := by
  intro h
  have := (h parse 1 three threeMoved deferPlan 0 (stateOf .deferDay three)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).2.2.2.1
  revert this
  decide +kernel

theorem wrong_fails_next_action_fails_reported :
    ¬ EveryResultIsReportedOnce run feedFailsNextAction := fun h =>
  absurd (h parse 1 three threeMoved deferPlan 0).1 (by decide +kernel)

theorem wrong_lists_tasks_twice_fails_reported :
    ¬ EveryResultIsReportedOnce run feedListsTasksTwice := fun h =>
  absurd ((h parse 1 three threeMoved deferPlan 0).2 (by decide +kernel)) (by decide +kernel)

theorem wrong_skips_bom_check_fails_agenda :
    ¬ AgendaFollowsTheFile (runWith partsSkipBomCheck) feed := by
  intro h
  have := (h alwaysOneTask 1 almostBom almostBom (.undo bomReceipt) 0
    ⟨tasksOf alwaysOneTask 1 almostBom, today, [], [], 0⟩ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).1
  revert this
  decide +kernel

def partsWriteThenCheck : Parts := { unsafeFile := fun _ written => written }

theorem wrong_write_then_check_fails_unchanged :
    ¬ UnchangedUnlessWritten (runWith partsWriteThenCheck) := fun h =>
  absurd ((h parse 1 gluedTag (.act (storedAt gluedTag 0) today .removeInvalid)).2
    (by decide +kernel)) (by decide +kernel)

def partsSkipDueCheck : Parts := { act := actOn false true }

def partsOnlyAtTheEnd : Parts :=
  { plans := fun text r old new a => (plans text r old new a).take 1 }

theorem wrong_skips_due_check_fails_act_verdict :
    ¬ ActVerdictIsExact (runWith partsSkipDueCheck) := by
  intro h
  have := (h parse 1 dueOverflow (storedAt dueOverflow 0) today .done).2.2.2.1 .repeatPastMax
  revert this
  decide +kernel

theorem wrong_only_counts_now_fails_act_verdict :
    ¬ ActVerdictIsExact (runWith (locatesWith locateOnlyCountsNow)) := by
  intro h
  have := (h parse 1 oneGymLeft (storedAt three 21) today .done).2.2.1
  revert this
  decide +kernel

theorem wrong_finds_nothing_fails_act_verdict :
    ¬ ActVerdictIsExact (runWith (locatesWith locateNothing)) := by
  intro h
  have := (h parse 1 three (storedAt three 21) today .done).2.1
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

theorem wrong_finds_nothing_fails_writes :
    ¬ WritesWhenTheParserSeesOnlyTheEdit (runWith (locatesWith locateNothing)) := fun h =>
  absurd (h parse 1 three (storedAt three 21) today .done (entryAt three 21)
    (newTask three 21 .done) (firstPlan three 21 .done) (by decide +kernel) (by decide +kernel)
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

def partsForgetBelow : Parts :=
  { receipt := fun text next e edits => ⟨next ++ [122], e.offset, e.task, invert text 0 0 edits⟩ }

def searchPlace (rc : Receipt) (text : Bytes) : Option Nat :=
  match nearest rc.offset ((entriesOf parse 1 text).filter (fun e =>
      e.line == lineAt rc.text rc.offset)) with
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

theorem wrong_forgets_below_fails_undo_file :
    ¬ UndoRestoresTheFile (runWith partsForgetBelow) := by
  intro h
  have := h parse 1 three (storedAt three 0) today .done
    (writtenBy (runWith partsForgetBelow) three (.act (storedAt three 0) today .done))
    (by decide +kernel)
  revert this
  dsimp only
  decide +kernel

theorem wrong_forgets_below_cannot_undo_after_a_change_above :
    (let first := runWith partsForgetBelow parse 1 three (.act (storedAt three 0) today .done);
      (undo first.file first).file = three ∧
        (undo (b "# Week\n" ++ first.file) first).verdict = .aborted .notFound ∧
        (undo (b "# Week\n" ++ first.file) (act three (storedAt three 0) .done)).file =
          b "# Week\n" ++ three) := by
  decide +kernel

theorem wrong_undo_by_search_fails_own_line :
    ¬ UndoRestoresOnlyItsOwnLine (runWith partsUndoBySearch) := by
  intro h
  have := h parse parse 1 1 gymLater (b "- [x] Gym\n- [ ] Run\n- [x] Gym 5\n")
    (storedAt gymLater 20) today .done (writtenOf gymDone.verdict) (by decide +kernel)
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

theorem wrong_rename_fails_undo_verdict : ¬ UndoVerdictIsExact (runWith partsRename) := by
  intro h
  have := (h hidesALetter 1 (b "- [ ] Pay rent @sched(2026-12-08)\n$\n")
    (writtenOf (act payRent (storedAt payRent 0) .deferDay).verdict).receipt).2.2.2.2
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
  fun h => absurd (h parse 1 (bodyOf rent) (.act (storedAt (bodyOf rent) 8) today .cancel)
    (by decide +kernel))
    (by decide +kernel)

def formatUnpadded (x : Date) : Bytes := b s!"{x.y}-{x.m}-{x.d}"

def parseLoose (arg : Bytes) : Option Date :=
  (parseDate arg).or (parseDate (arg.take 5 ++ [48] ++ arg.drop 5))

theorem wrong_unpadded_fails_round_trip : ¬ DatesRoundTrip parseDate formatUnpadded := fun h =>
  absurd (h.1 (d 2026 1 5) (by decide +kernel)) (by decide +kernel)

theorem wrong_loose_parse_fails_round_trip : ¬ DatesRoundTrip parseLoose formatDate := fun h =>
  absurd (h.2 (b "2026-1-05") (d 2026 1 5) (by decide +kernel)) (by decide +kernel)

end AnthologyWriteback.Examples
