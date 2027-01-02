import AnthologyAgenda.WrongFacts
import AnthologyWriteback.HelperFacts
import AnthologyWriteback.Witnesses
import AnthologyWriteback.RunFacts

namespace AnthologyWriteback.Examples

open Anthology AnthologyAgenda AnthologyWriteback
open AnthologyParse (Span)
open AnthologyAgenda.Examples (plainRow)

theorem wrong_keeps_the_bom_fails_splits : ¬ SplitsOffTheBom bomOf (fun file => file) := fun h =>
  absurd (h []).2.2 (by decide)

theorem wrong_never_sees_a_bom_fails_splits : ¬ SplitsOffTheBom (fun _ => []) (fun file => file) :=
  fun h => absurd (h []).2.1 (by decide)

theorem wrong_loses_the_bom_fails_splits : ¬ SplitsOffTheBom (fun _ => []) bodyOf := fun h =>
  absurd (h []).2.1 (by decide)

theorem wrong_accepts_every_byte_fails_encoded : ¬ IsEncodedText (fun _ => true) := fun h =>
  absurd ((utf8_is_encoded_text [255]).2 ((h [255]).1 rfl)) (by decide +kernel)

theorem wrong_accepts_only_ascii_fails_encoded :
    ¬ IsEncodedText (fun file => file.all (fun c => decide (c < 128))) := fun h =>
  absurd ((h [195, 169]).2 ⟨['é'], by decide +kernel⟩) (by decide)

def linesAtNewlines (text : Bytes) : List Bytes :=
  text.foldr (fun c acc => if c == 10 then [] :: acc else (c :: acc.headD []) :: acc.drop 1) [[]]

def linesWithoutBlanks (text : Bytes) : List Bytes := (linesOf text).filter (fun line => !line.isEmpty)

theorem noEnding (line : Bytes) (h : line.all (fun c => !isEol c) = true) : NoLineEnding line :=
  (noLineEnding_iff line).1 h

theorem wrong_lines_at_newlines_fails_lines : ¬ LinesEndAtLineEndings linesAtNewlines := fun h =>
  absurd (((h [97] (noEnding _ (by decide))).2 [98]).2) (by decide)

theorem wrong_lines_without_blanks_fails_lines : ¬ LinesEndAtLineEndings linesWithoutBlanks :=
  fun h => absurd (h [] (noEnding _ (by decide))).1 (by decide)

theorem wrong_counts_one_copy_fails_counts :
    ¬ CountsWholeLines (fun text line => if (linesOf text).contains line then 1 else 0) := fun h =>
  absurd ((h [97] [97] (noEnding _ (by decide))).2 [97]).1 (by decide)

theorem wrong_line_to_the_end_fails_whole_line :
    ¬ IsTheWholeLine lineStart (fun text pos => text.drop (lineStart text pos)) := fun h =>
  absurd ((h [97, 10, 98] 0).1 (by decide)).1 (by decide)

theorem wrong_line_from_the_click_fails_whole_line :
    ¬ IsTheWholeLine (fun _ pos => pos) (fun text pos => slice text ⟨pos, lineStop text pos⟩) :=
  fun h => absurd ((h [97, 98] 1).1 (by decide)).1 (by decide)

theorem wrong_every_line_is_first_fails_numbers : ¬ NumbersLinesFromTheTop (fun _ _ => 0) := fun h =>
  absurd (h [97, 10, 98] [97, 10] [98] (by decide)).1 (by decide)

theorem wrong_counts_raw_bytes_fails_numbers :
    ¬ NumbersLinesFromTheTop (fun file offset => (file.take offset).countP isEol) := fun h =>
  absurd (h (bom ++ [10, 98]) [10] [98] (by decide)).1 (by decide)

theorem wrong_stores_no_lines_fails_stores :
    ¬ StoresWhatWasSeen (fun file offset => { storedAt file offset with seen := ⟨file, []⟩ }) :=
  fun h => absurd (h [97] [] [97] rfl (Or.inl rfl)).2.1 (by decide)

theorem wrong_stores_the_first_line_fails_stores :
    ¬ StoresWhatWasSeen (fun file offset => { storedAt file offset with line := lineAt (bodyOf file) 0 }) :=
  fun h => absurd (h [97, 10, 98] [97, 10] [98] (by decide) (Or.inr (by decide))).2.2.2 (by decide)

theorem wrong_slice_one_short_fails_cuts :
    ¬ CutsOutTheSpan (fun text s => (text.drop s.start).take (s.stop - s.start - 1)) := fun h =>
  absurd (h [] [97] []) (by decide)

def spliceInOrder (text : Bytes) (edits : List Splice) : Bytes :=
  edits.foldl (fun now e => now.take e.span.start ++ e.put ++ now.drop e.span.stop) text

theorem wrong_splice_in_order_fails_last_first : ¬ AppliesTheLastEditFirst spliceInOrder := fun h =>
  absurd ((h [97, 98, 99]).2 ⟨⟨0, 1⟩, []⟩ [⟨⟨2, 3⟩, [120]⟩] (by decide) (by decide) (by decide))
    (by decide)

theorem wrong_splice_first_only_fails_last_first :
    ¬ AppliesTheLastEditFirst (fun text edits => splice text (edits.take 1)) := fun h =>
  absurd ((h [97, 98, 99]).2 ⟨⟨0, 1⟩, []⟩ [⟨⟨2, 3⟩, [120]⟩] (by decide) (by decide) (by decide))
    (by decide)

theorem wrong_forgets_images_fails_lists_marks :
    ¬ ListsEveryMark (fun text p => marksIn text { p with marks := p.marks.filter (·.kind != .image) }) :=
  fun h => absurd ((h [] []).2 ⟨.image, []⟩ []) (by decide)

theorem wrong_forgets_mark_text_fails_lists_marks :
    ¬ ListsEveryMark (fun text p => (marksIn text p).map (fun m => (m.1, []))) := fun h =>
  absurd ((h [97] []).2 ⟨.link, [⟨0, 1⟩]⟩ []) (by decide)

def rentLineOnly : Bytes :=
  b "- [ ] Rent @sched(2026-12-01) @due(2026-12-03) @every(1m) !high\n"

def rentSyntax : TaskSyntax := ((parse rentLineOnly).tasks).headD ⟨⟨0, 0⟩, .open_, [], []⟩

def rentEntry : Entry := entryOf 1 rentLineOnly rentSyntax

def changesRead (f : Task → Task) : ReadFn := fun parse path text =>
  (entriesOf parse path text).map (fun e => { e with task := f e.task })

theorem changesRead_rent (f : Task → Task) :
    { rentEntry with task := f rentEntry.task } ∈ changesRead f parse 1 rentLineOnly :=
  List.mem_map.2 ⟨rentEntry, by decide +kernel, rfl⟩

theorem wrong_drops_dates_fails_reads_every_task :
    ¬ ReadsEveryTask (changesRead (fun t => { t with sched := none, due := none })) := by
  intro h
  have first := ((h parse 1 rentLineOnly).2 _ (changesRead_rent _)).2.2.1.2 []
    (rentSyntax.tokens.headD ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩) (rentSyntax.tokens.drop 1) (d 2026 12 1)
    (by decide +kernel) (by simp) (by decide +kernel)
  cases first

theorem wrong_drops_priority_fails_reads_every_task :
    ¬ ReadsEveryTask (changesRead (fun t => { t with prio := .none_ })) := by
  intro h
  have prio := ((h parse 1 rentLineOnly).2 _ (changesRead_rent _)).2.2.2.2.2.2.1
  revert prio
  decide +kernel

theorem wrong_skips_a_task_fails_reads_every_task :
    ¬ ReadsEveryTask (fun parse path text => (entriesOf parse path text).drop 1) := fun h =>
  absurd (h parse 1 rentLineOnly).1 (by decide +kernel)

theorem rentLineOnly_is_text :
    rentLineOnly = (rentLineOnly.map (fun c => Char.ofNat c.toNat)).flatMap String.utf8EncodeChar := by
  decide +kernel

theorem wrong_lists_no_dates_fails_lists_tasks :
    ¬ ListsTheTasksOfValidNotes (fun parse path file =>
      (tasksOf parse path file).map (fun t => { t with sched := none, due := none })) := fun h =>
  absurd (((h parse 1 rentLineOnly).2 _ rentLineOnly_is_text).2
    ({ rentEntry.task with sched := none, due := none }, rentEntry) (by decide +kernel))
    (by decide +kernel)

theorem wrong_lists_invalid_notes_fails_lists_tasks :
    ¬ ListsTheTasksOfValidNotes (fun parse path file => (entriesOf parse path (bodyOf file)).map (·.task)) :=
  fun h => absurd ((h parse 1 twoTasksNotUtf8).1 (fun text =>
    absurd ((utf8_is_encoded_text twoTasksNotUtf8).2 text) (by decide +kernel))) (by decide +kernel)

theorem wrong_reports_only_success_fails_reports :
    ¬ ReportsEveryResolve (fun op => (reported op).filter (·.2)) := fun h =>
  absurd ((h (.resolve 0 .fail) 0 false).2 ⟨.fail, rfl, by simp⟩) (by simp [reported])

theorem wrong_silent_refresh_fails_tells :
    ¬ TellsWhatHappened (fun parse path _ id r => feed parse path r.base id r) := by
  intro h
  obtain ⟨o, _, _, _, changed⟩ := h parse 1 [97] 0 (stopped [] .notFound)
  have := congrArg List.length (changed (by decide))
  simp [feed, stopped] at this

theorem wrong_other_note_is_wiped_fails_leaves_others :
    ¬ LeavesOtherNotesAlone (fun parse path held id r =>
      .file (path + 1) [] :: feed parse path held id r) := by
  intro h
  have := (h parse 1 [] 0 (stopped [] .notFound)
    ⟨[{ rentEntry.task with loc := ⟨2, 0⟩ }], d 2026 12 7, [], [], 0⟩ (by simp)
    (by simp [stopped])).1.1
  revert this
  decide +kernel

theorem wrong_nothing_is_elsewhere_fails_about : ¬ IsAboutAnotherNote (fun _ _ _ => false) := fun h =>
  absurd ((h (some 1) [] (.act ⟨2, 0⟩ .done)).2 (Or.inr (Or.inl ⟨_, _, rfl, by decide⟩))) (by decide)

theorem wrong_a_deleted_note_keeps_its_path_fails_about :
    ¬ IsAboutAnotherNote (fun path tickets op => path.isSome && aboutOther path tickets op) := fun h =>
  absurd ((h none [] (.file 1 [])).2 (Or.inl ⟨1, [], rfl, by simp, by decide⟩)) (by decide)

theorem wrong_refusals_are_written_fails_tells :
    ¬ TellsWhatWasWritten (fun v => !(v matches .aborted _)) := by
  intro h
  obtain ⟨w, same⟩ := (h (.refused .notOnAgenda)).1 rfl
  cases same

theorem wrong_an_unchanged_note_with_a_waiting_action_needs_a_reload :
    ¬ SameAgenda (specStep twins (.file 2 (twins.disk.filter (fun t => t.loc.path == 2)))) twins := by
  decide +kernel

theorem wrong_any_failure_is_elsewhere_fails_leaves_this :
    ¬ LeavesThisNoteAlone (fun path tickets op =>
      (op matches .resolve _ .fail) || aboutOther path tickets op) := by
  intro h
  have := (h 1 ⟨[], d 2026 12 7, [⟨0, ⟨1, 0⟩, .done, d 2026 12 7, 0⟩], [(0, 1)], 1⟩ (.resolve 0 .fail)
    (by decide) (by decide) rfl).1.2
  revert this
  decide

def afterToken : Token := ⟨⟨0, 10⟩, ⟨1, 6⟩, ⟨7, 9⟩⟩

theorem wrong_forgets_after_fails_meaning :
    ¬ TokensMeanWhatTheySay (fun text t => (meaning text t).filter (fun m => !m.isRepeat)) := fun h =>
  absurd (((h (b "@after(1w)") afterToken).2.2.2.1 (by decide +kernel)).1 ⟨1, .week⟩
    (by decide +kernel)) (by decide +kernel)

theorem wrong_month_before_year_fails_format :
    ¬ WritesYearMonthDay (fun x => formatDate ⟨x.y, x.d, x.m⟩) := by
  intro h
  obtain ⟨a1, a2, a3, a4, e, f, g, i, small, write, _, month, _⟩ := h (d 2026 1 2) (by decide)
  have wrote : formatDate ⟨2026, 2, 1⟩ = b "2026-02-01" := by decide +kernel
  have at5 : some 48 = some (digitByte e) := congrArg (fun l => l[5]?) (wrote.symm.trans write)
  have at6 : some 50 = some (digitByte f) := congrArg (fun l => l[6]?) (wrote.symm.trans write)
  have tens : ∀ x : Fin 10, digitByte x = 48 → (x : Nat) = 0 := by decide
  have ones : ∀ x : Fin 10, digitByte x = 50 → (x : Nat) = 2 := by decide
  have he := tens ⟨e, small.2.2.2.2.1⟩ (Option.some.inj at5).symm
  have hf := ones ⟨f, small.2.2.2.2.2.1⟩ (Option.some.inj at6).symm
  simp only [d] at month he hf
  omega

theorem wrong_no_years_fails_interval :
    ¬ ReadsCountAndUnit (fun arg => (parseInterval arg).filter (fun i => decide (i.unit ≠ .year))) :=
  fun h => absurd ((h.1 (b "10y") 10 .year).2 ⟨by decide, by decide, by decide +kernel⟩)
    (by decide +kernel)

theorem wrong_leading_zero_fails_interval :
    ¬ ReadsCountAndUnit (fun arg => parseInterval (arg.dropWhile (· == 48))) := fun h =>
  absurd ((h.1 (b "01w") 1 .week).1 (by decide +kernel)).2.2 (by decide +kernel)

theorem wrong_length_fails_titles_apart : ¬ TellsTitlesApart List.length := fun h =>
  absurd (h [97] [98] rfl) (by decide)

theorem wrong_no_leading_one_fails_titles_apart :
    ¬ TellsTitlesApart (fun title => title.foldl (fun n c => n * 256 + c.toNat) 0) := fun h =>
  absurd (h [] [0] (by decide)) (by decide)

theorem wrong_flag_drops_the_rule_fails_flag :
    ¬ ChangesOnlyTheFlag (fun t => { reflag t with rule := none }) := fun h =>
  absurd (h rentEntry.task).1 (by decide +kernel)

theorem wrong_flag_never_set_fails_flag :
    ¬ ChangesOnlyTheFlag (fun t => { t with pastMax := false }) := fun h =>
  absurd ((h { rentEntry.task with sched := some maxDate }).2.2
    ⟨.every ⟨1, .month⟩, by decide +kernel, maxDate, by decide +kernel, by decide +kernel⟩) (by decide)

theorem wrong_marks_the_bracket_fails_marks :
    ¬ MarksTheBox (fun r c => ⟨⟨r.checkbox.start, r.checkbox.start + 1⟩, [c]⟩) := fun h =>
  absurd (h [] [] ⟨⟨0, 3⟩, .open_, [], []⟩ 120 rfl).1 (by decide)

theorem wrong_adds_due_fails_sched_token :
    ¬ AddsASchedToken (fun x => [32, 64] ++ dueName ++ [40] ++ formatDate x ++ [41]) := fun h =>
  absurd (h (d 2026 12 7) [] [] (by decide +kernel)).2.1 (by decide +kernel)

theorem wrong_reads_day_before_month_fails_read_date :
    ¬ ReadsYearMonthDay (fun arg => (parseDate arg).map (fun x => ⟨x.y, x.d, x.m⟩)) := by
  intro h
  have read := (h (b "2026-01-02") ⟨2026, 2, 1⟩).1 (by decide +kernel)
  have right := (reads_year_month_day (b "2026-01-02") ⟨2026, 1, 2⟩).1 (by decide +kernel)
  obtain ⟨_, a, b', c, e, f, g, i, j, small, text, date⟩ := read
  have again := (reads_year_month_day (b "2026-01-02") ⟨2026, 2, 1⟩).2
    ⟨by decide, a, b', c, e, f, g, i, j, small, text, date⟩
  rw [(reads_year_month_day (b "2026-01-02") ⟨2026, 1, 2⟩).2 right] at again
  revert again
  decide

theorem wrong_stays_put_fails_moves : ¬ MovesTheEdit (fun _ _ s => s) := fun h =>
  absurd (h 0 1 0 [] 0) (by decide)

theorem wrong_anywhere_fails_inside : ¬ StaysInsideTheLine (fun _ _ _ => true) := fun h =>
  absurd ((h [] 0 []).1.1 rfl).1 (by decide)

theorem wrong_nowhere_fails_inside : ¬ StaysInsideTheLine (fun _ _ _ => false) := fun h =>
  absurd ((h [97, 98] 0 [⟨⟨1, 2⟩, []⟩]).1.2 ⟨by decide, by
    simp only [List.mem_singleton, forall_eq]
    exact ⟨by decide, by decide, by decide, noEnding _ (by decide)⟩, by decide⟩) (by decide)

theorem wrong_refuses_tokens_fails_token_text : ¬ ChecksTheTokenText (fun _ _ => false) := fun h =>
  absurd ((h [64, 97, 40, 41] (tokenFrom 0 [97] [])).2
    ⟨[], [97], [], [], rfl, rfl, by decide, by decide, noEnding _ (by decide), by decide⟩) (by decide)

theorem wrong_refuses_long_arguments_fails_token_text :
    ¬ ChecksTheTokenText (fun text t => tokenOk text t && decide (t.arg.stop - t.arg.start < 3)) :=
  fun h => absurd ((h [64, 97, 40, 98, 98, 98, 41] (tokenFrom 0 [97] [98, 98, 98])).2
    ⟨[], [97], [98, 98, 98], [], rfl, rfl, by decide, by decide, noEnding _ (by decide), by decide⟩)
    (by decide)

theorem wrong_refuses_lines_fails_open_task_line : ¬ ChecksAnOpenTaskLine (fun _ _ => false) :=
  fun h => absurd ((h [91, 32, 93] ⟨⟨0, 3⟩, .open_, [], []⟩).2
    ⟨⟨[], [], rfl, rfl⟩, by simp, by decide⟩) (by decide)

theorem wrong_accepts_closed_lines_fails_open_task_line :
    ¬ ChecksAnOpenTaskLine (fun _ r => r.tokens.isEmpty) := by
  intro h
  obtain ⟨⟨before, after, text, _⟩, _⟩ := (h [] ⟨⟨0, 3⟩, .open_, [], []⟩).1 rfl
  simp at text

theorem wrong_only_newlines_fails_line_ending : ¬ IsALineEnding (· == 10) := fun h =>
  absurd ((h 13).2 (Or.inr rfl)) (by decide)

theorem wrong_question_marks_are_blank_fails_space_or_tab :
    ¬ IsASpaceOrATab (fun c => c == 32 || c == 9 || c == 63) := fun h =>
  absurd ((h 63).1 rfl) (by decide)

theorem wrong_tabs_are_not_blank_fails_space_or_tab : ¬ IsASpaceOrATab (· == 32) := fun h =>
  absurd ((h 9).2 (Or.inr rfl)) (by decide)

theorem wrong_stops_at_the_end_fails_stops_after_the_line :
    ¬ StopsAfterTheLine (fun text _ => text.length) := fun h =>
  absurd (h [97, 10, 98] 0) (by decide)

theorem wrong_start_past_the_end_fails_whole_line :
    ¬ IsTheWholeLine (fun text pos => if pos ≤ text.length then lineStart text pos else pos) lineAt :=
  fun h => absurd ((h [97] 5).2 (by decide)).1 (by decide)

theorem wrong_one_byte_more_fails_bytes_of_the_span : ¬ ReadsTheBytesOfTheSpan (fun text s =>
    (text.drop s.start).take (s.stop + 1 - s.start)) := fun h =>
  absurd (h [97, 98] ⟨0, 1⟩ 1) (by decide)

theorem wrong_wrapped_lines_count_fails_on_the_line : ¬ KeepsWhatIsOnTheLine
    (fun text r => r.lineStop text) (fun _ r => r.tokens) (fun text r => r.linePriorities text) :=
  fun h => absurd ((h [91, 32, 93, 10, 64, 97, 40, 41]
    ⟨⟨0, 3⟩, .open_, [tokenFrom 4 [97] []], []⟩).2.2.1 (tokenFrom 4 [97] [])) (by decide)

theorem wrong_the_line_stops_at_the_end_fails_on_the_line : ¬ KeepsWhatIsOnTheLine
    (fun text _ => text.length) (fun text r => r.lineTokens text) (fun text r => r.linePriorities text) :=
  fun h => absurd (h [91, 32, 93, 10, 97] ⟨⟨0, 3⟩, .open_, [], []⟩).1 (by decide)

theorem wrong_wrapped_priorities_count_fails_on_the_line : ¬ KeepsWhatIsOnTheLine
    (fun text r => r.lineStop text) (fun text r => r.lineTokens text) (fun _ r => r.priorities) :=
  fun h => absurd ((h [91, 32, 93, 10, 33] ⟨⟨0, 3⟩, .open_, [], [(⟨4, 5⟩, .high)]⟩).2.2.2.2
    (⟨4, 5⟩, .high)) (by decide)

theorem wrong_the_note_is_the_offset_fails_where_the_task_is :
    ¬ IsWhereTheTaskIs (·.task.loc.path) := fun h =>
  absurd (h 1 2 (plainRow 0 0 0) []) (by decide)

theorem wrong_loses_the_title_fails_reads_every_task :
    ¬ ReadsEveryTask (changesRead (fun t => { t with text := 0 })) := by
  intro h
  have text := ((h parse 1 rentLineOnly).2 _ (changesRead_rent _)).2.2.2.2.2.2.2.2.2.2.1
  revert text
  decide +kernel

theorem wrong_negative_counts_fails_interval : ¬ ReadsCountAndUnit (fun arg =>
    if arg = b "-1w" then some ⟨-1, .week⟩ else parseInterval arg) := fun h =>
  absurd (h.2 (b "-1w") ⟨-1, .week⟩ (by decide +kernel)) (by decide)

theorem wrong_after_is_100000_years_fails_written_interval :
    ¬ ReturnsTheWrittenInterval (fun
      | .every i => i
      | .after _ => ⟨100000, .year⟩) := fun h =>
  absurd (h.1 ⟨1, .week⟩).2 (by decide)

theorem wrong_after_counts_one_fails_written_interval :
    ¬ ReturnsTheWrittenInterval (fun
      | .every i => i
      | .after i => { i with count := 1 }) := fun h =>
  absurd (h.1 ⟨9000, .year⟩).2 (by decide)

theorem wrong_whole_box_fails_marks : ¬ MarksTheBox (fun r c => ⟨r.checkbox, [91, c, 93]⟩) := fun h =>
  absurd (h [] [] ⟨⟨0, 3⟩, .open_, [], []⟩ 120 rfl).2.1 (by decide)

theorem wrong_shows_the_tokens_fails_visible_words :
    ¬ ShowsTheVisibleWords (fun text r => tidy false false (slice text ⟨r.checkbox.stop, r.lineStop text⟩)) :=
  fun h => absurd (h rentLineOnly rentSyntax) (by decide +kernel)

theorem wrong_takes_the_first_match_fails_only_match : ¬ FindsTheOnlyMatch (fun _ entries s =>
    ((entries.find? (fun e => e.line == s.line)).map .found).getD .notFound) := fun h =>
  absurd ((h threeMoved (entries threeMoved) (storedAt three 11) _ rfl).2.2 (by decide +kernel)
    (by decide +kernel)) (by decide +kernel)

def gymReceipt : Receipt := ⟨three, 11, plainRow 1 11 0, []⟩

theorem wrong_same_offset_fails_where_the_line_stands :
    ¬ FindsWhereTheLineStands (fun rc _ => some rc.offset) := fun h =>
  absurd ((h gymReceipt []).1 11 rfl) (by decide +kernel)

theorem wrong_only_above_fails_where_the_line_stands : ¬ FindsWhereTheLineStands (fun rc text =>
    if text.take rc.offset = rc.text.take rc.offset then rc.place text else none) := fun h =>
  absurd ((h gymReceipt (b "# Week\n" ++ three)).2 (by decide +kernel) 18) (by decide +kernel)

def twoEdits : List Splice := [⟨⟨0, 0⟩, [120]⟩, ⟨⟨2, 3⟩, [121]⟩]

theorem twoEdits_in_order : InOrderWithin [97, 98, 99] twoEdits := by
  unfold InOrderWithin
  decide

theorem wrong_only_the_first_edit_fails_covers :
    ¬ CoversEveryEdit (fun edits => hull (edits.take 1)) := fun h =>
  absurd (h [97, 98, 99] ⟨⟨0, 0⟩, [120]⟩ ⟨⟨2, 3⟩, [121]⟩ twoEdits twoEdits_in_order rfl rfl).2.1
    (by decide)

theorem wrong_old_positions_fails_puts_back : ¬ PutsBackWhatWasThere (fun text edits =>
    edits.map (fun e => ⟨⟨e.span.start, e.span.start + e.put.length⟩, slice text e.span⟩)) := fun h =>
  absurd (h [97, 98, 99] twoEdits twoEdits_in_order).1 (by decide)

def entryNumber (file : Bytes) (n : Nat) : Entry :=
  ((entries file)[n]?).getD ⟨⟨plainRow 0 0 0, []⟩, ⟨⟨0, 0⟩, .open_, [], []⟩⟩

def deferredPlan : Task := { (entryNumber three 0).task with sched := some (d 2026 12 8) }

theorem wrong_checkbox_first_fails_permitted :
    ¬ PlansThePermittedEdits (fun text r old new a => (plans text r old new a).reverse) := fun h =>
  absurd (h parse 1 three (entryNumber three 0) (by decide +kernel) (by decide +kernel) today .deferDay
    deferredPlan (by decide +kernel)) (by decide +kernel)

theorem wrong_writes_unsafe_edits_fails_carries_out :
    ¬ CarriesOutTheRequest (runWith { unsafeFile := fun _ next => next }) := by
  intro h
  have r := (((h parse 1 linkedDate).2.1 (by decide +kernel) (storedAt linkedDate 0) today
    .deferDay).2.2 (entryNumber linkedDate 0) (by decide +kernel)).2
    { (entryNumber linkedDate 0).task with sched := some (d 2026 12 8) } (by decide +kernel)
  exact absurd (r.2 (by decide +kernel)) (by decide +kernel)

theorem wrong_reports_no_edit_fails_carries_out :
    ¬ CarriesOutTheRequest (runWith { report := fun _ _ => ⟨0, 0, 0⟩ }) := by
  intro h
  have r := (((h parse 1 three).2.1 (by decide +kernel) (storedAt three 0) today .cancel).2.2
    (entryNumber three 0) (by decide +kernel)).2
    { (entryNumber three 0).task with status := .cancelled } (by decide +kernel)
  exact absurd (r.1 [] [⟨⟨3, 4⟩, [45]⟩] [] (by decide +kernel) (by simp) (by decide +kernel))
    (by decide +kernel)

theorem wrong_half_a_mark_fails_byte_order_mark : ¬ IsTheByteOrderMark [239, 187] := fun h =>
  absurd (show [239, 187] = String.utf8EncodeChar (Char.ofNat 0xFEFF) from h) (by decide)

theorem wrong_nine_is_no_digit_fails_decimal_digit : ¬ IsADecimalDigit (fun c => isDigit c && c != 57) :=
  fun h => absurd (h 57) (by decide)

theorem wrong_reads_backwards_fails_decimal_value :
    ¬ ReadsTheDecimalValue (fun digits => number digits.reverse) := fun h =>
  absurd (h.2 [49] 2 (by decide)) (by decide)

theorem wrong_the_word_due_fails_word_sched : ¬ IsTheWordSched dueName := fun h =>
  absurd (show dueName = "sched".toList.map (fun c => UInt8.ofNat c.toNat) from h) (by decide)

theorem wrong_the_word_sched_fails_word_due : ¬ IsTheWord "due" schedName := by decide

theorem wrong_the_word_after_fails_word_every : ¬ IsTheWord "every" afterName := by decide

theorem wrong_the_word_every_fails_word_after : ¬ IsTheWord "after" everyName := by decide

theorem wrong_sixteen_bits_fails_thirty_two : ¬ FitsInThirtyTwoBits 65535 := fun h =>
  absurd ((h 65536).2 (by decide)) (by decide)

theorem wrong_no_z_fails_small_letter : ¬ IsASmallLetter (fun c => lowercase c && c != 122) :=
  fun h => absurd ((h 122).2 ⟨25, by decide, by decide⟩) (by decide)

theorem wrong_unit_first_fails_count_and_unit :
    ¬ WritesCountAndUnit (fun i => (formatInterval i).reverse) := fun h =>
  absurd (h 2 .week (by decide) (by decide)) (by decide +kernel)

def twoTokens (name arg : Bytes) : Bytes × TaskSyntax :=
  let one := [64] ++ name ++ [40] ++ arg ++ [41]
  ([91, 32, 93] ++ one ++ one,
    ⟨⟨0, 3⟩, .open_, [tokenFrom 3 name arg, tokenFrom (3 + one.length) name arg], []⟩)

theorem wrong_only_the_first_sched_fails_tokens_that_say :
    ¬ ListsTheTokensThatSay Meaning.sched (fun text r => (schedTokens text r).take 1) := fun h =>
  let two := twoTokens schedName (formatDate today)
  absurd ((h two.1 two.2).2 (tokenFrom 21 schedName (formatDate today)) today) (by decide +kernel)

theorem wrong_only_the_first_due_fails_tokens_that_say :
    ¬ ListsTheTokensThatSay Meaning.due (fun text r => (dueTokens text r).take 1) := fun h =>
  let two := twoTokens dueName (formatDate today)
  absurd ((h two.1 two.2).2 (tokenFrom 19 dueName (formatDate today)) today) (by decide +kernel)

theorem wrong_only_the_first_repeat_fails_tokens_that_say :
    ¬ ListsTheTokensThatSay Meaning.repeats (fun text r => (repeatTokens text r).take 1) := fun h =>
  let two := twoTokens everyName (b "1w")
  absurd ((h two.1 two.2).2 (tokenFrom 13 everyName (b "1w")) (.every ⟨1, .week⟩)) (by decide +kernel)

theorem wrong_only_the_first_invalid_fails_invalid_tokens :
    ¬ ListsTheInvalidTokens (fun text r => (invalidTokens text r).take 1) := fun h =>
  let two := twoTokens dueName (b "x")
  absurd ((h two.1 two.2).2 (tokenFrom 10 dueName (b "x"))) (by decide +kernel)

theorem wrong_an_abort_empties_the_file_fails_as_it_is :
    ¬ LeavesTheFileAsItIs (fun file why => ⟨file, [], .aborted why⟩) := fun h =>
  absurd (h [97] .notFound).2.1 (by decide)

end AnthologyWriteback.Examples
